#!/bin/sh
# Install Tautic for the current user. Nothing else has to be installed first.
#
#   curl -fsSL https://tautic-lang.github.io/tautic/install.sh | sh
#
# Options after `| sh -s --`:
#   --version X.Y.Z    install this release instead of the latest one
#   --no-modify-path   leave shell profiles alone
#   --uninstall        remove Tautic
#
# TAUTIC_HOME selects the directory (default ~/.tautic).
# TAUTIC_RELEASES selects a mirror of the GitHub releases page.
set -eu

fail() {
  printf 'tautic: %s\n' "$*" >&2
  exit 1
}

fetch() {
  if command -v curl >/dev/null 2>&1; then
    curl -fsSL --retry 3 -o "$2" "$1"
  elif command -v wget >/dev/null 2>&1; then
    wget -q -O "$2" "$1"
  else
    fail 'curl or wget is required'
  fi
}

target() {
  os=$(uname -s)
  arch=$(uname -m)
  case $os in
    Linux) os=linux ;;
    Darwin) os=macos ;;
    *) fail "no package for $os. On Windows use install.ps1" ;;
  esac
  case $arch in
    x86_64 | amd64) arch=x64 ;;
    aarch64 | arm64) arch=arm64 ;;
    *) fail "no package for $arch processors" ;;
  esac
  # A shell running under Rosetta reports x86_64 on Apple silicon.
  if [ "$os" = macos ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || true)" = 1 ]; then
    arch=arm64
  fi
  if [ "$os" = linux ] && [ -n "$(find /lib -maxdepth 1 -name 'ld-musl-*' 2>/dev/null)" ]; then
    fail 'the bundled Java needs glibc, but this system uses musl (Alpine). Install JDK 25 and use tautic-cli from the releases page'
  fi
  echo "$os-$arch"
}

checksum() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d ' ' -f 1
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | cut -d ' ' -f 1
  else
    fail 'sha256sum or shasum is required'
  fi
}

# Print the profile that the login shell reads.
profile() {
  case ${SHELL:-} in
    */zsh) echo "${ZDOTDIR:-$HOME}/.zshrc" ;;
    */bash)
      if [ "$(uname -s)" = Darwin ]; then echo "$HOME/.bash_profile"; else echo "$HOME/.bashrc"; fi ;;
    */fish) echo "${XDG_CONFIG_HOME:-$HOME/.config}/fish/conf.d/tautic.fish" ;;
    *) echo "$HOME/.profile" ;;
  esac
}

add_to_path() {
  file=$(profile)
  case $file in
    *.fish) line="fish_add_path \"$home/bin\"" ;;
    *) line="export PATH=\"$home/bin:\$PATH\"" ;;
  esac
  if [ -f "$file" ] && grep -Fq "$line" "$file"; then return; fi
  mkdir -p "$(dirname "$file")"
  printf '\n# Tautic\n%s\n' "$line" >>"$file"
  echo "Added $home/bin to PATH in $file."
}

uninstall() {
  # Only delete what the installer creates.
  [ -d "${home:?}/versions" ] || fail "no installation in $home"
  rm -rf "${home:?}/versions" "${home:?}/toolchain" "${home:?}/proofs"
  rm -f "${home:?}/bin/tautic"
  rmdir "${home:?}/bin" 2>/dev/null || true
  echo "Removed Tautic from $home. You can delete the PATH line in $(profile)."
}

main() {
  releases=${TAUTIC_RELEASES:-https://github.com/tautic-lang/tautic/releases}
  home=${TAUTIC_HOME:-${HOME:?}/.tautic}
  case $home in /?*) ;; *) fail 'TAUTIC_HOME must be an absolute path' ;; esac
  version=
  modify_path=yes
  while [ $# -gt 0 ]; do
    case $1 in
      --version)
        [ $# -ge 2 ] || fail '--version needs a value'
        version=${2#v}
        shift ;;
      --no-modify-path) modify_path=no ;;
      --uninstall) uninstall; return ;;
      *) fail "unknown option $1" ;;
    esac
    shift
  done

  target=$(target)
  tmp=$(mktemp -d)
  trap 'rm -rf "${tmp:?}"' EXIT
  trap 'exit 1' HUP INT TERM

  if [ -n "$version" ]; then from=$releases/download/v$version; else from=$releases/latest/download; fi
  fetch "$from/SHA256SUMS" "$tmp/SHA256SUMS" || fail "cannot download $from/SHA256SUMS"
  entry=$(awk -v end="-$target.tar.gz" '
    /^[0-9a-f]+ [ *]tautic-/ {
      name = substr($2, 1, 1) == "*" ? substr($2, 2) : $2
      if (length(name) > length(end) && substr(name, length(name) - length(end) + 1) == end)
        print $1, name
    }' "$tmp/SHA256SUMS")
  [ -n "$entry" ] || fail "this release has no package for $target"
  expected=${entry%% *}
  archive=${entry#* }
  version=${archive#tautic-}
  version=${version%"-$target.tar.gz"}
  case $version in '' | *[!0-9A-Za-z.-]*) fail "unexpected version $version" ;; esac

  echo "Installing Tautic $version ($target) in $home"
  # Name the version, so that a release published meanwhile cannot mix files.
  fetch "$releases/download/v$version/$archive" "$tmp/$archive" || fail "cannot download $archive"
  [ "$(checksum "$tmp/$archive")" = "$expected" ] || fail "checksum mismatch for $archive"

  mkdir -p "$home/versions" "$home/bin"
  # Extract next to the destination, so that the final rename is atomic.
  staging=$(mktemp -d "$home/versions/.new-XXXXXX")
  trap 'rm -rf "${tmp:?}" "${staging:?}"' EXIT
  tar -xzf "$tmp/$archive" -C "$staging"
  "$staging/tautic-$version/bin/tautic" version >/dev/null || fail 'the downloaded Tautic does not start on this system'
  rm -rf "${home:?}/versions/${version:?}"
  mv "$staging/tautic-$version" "$home/versions/$version"
  ln -sf "../versions/$version/bin/tautic" "$home/bin/tautic"
  for old in "${home:?}/versions"/*; do
    if [ "$old" != "$home/versions/$version" ]; then rm -rf "${old:?}"; fi
  done

  "$home/bin/tautic" doctor
  case :$PATH: in
    *":$home/bin:"*) ;;
    *)
      if [ "$modify_path" = yes ]; then add_to_path; fi
      # shellcheck disable=SC2016 # The user's shell expands $PATH.
      printf '\nOpen a new terminal, or run this now:\n  export PATH="%s/bin:$PATH"\n' "$home" ;;
  esac
  printf '\nCreate your first program:\n  tautic init hello\n  cd hello\n  tautic run\n'
}

# The whole script is read before anything runs, even if the download stops halfway.
main "$@"
