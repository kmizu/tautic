# Install Tautic for the current user. Nothing else has to be installed first.
#
#   irm https://tautic-lang.github.io/tautic/install.ps1 | iex
#
# Settings are environment variables, because `iex` cannot pass arguments:
#   TAUTIC_VERSION         install this release instead of the latest one
#   TAUTIC_NO_MODIFY_PATH  set to 1 to leave the user PATH alone
#   TAUTIC_HOME            directory (default %USERPROFILE%\.tautic)
#   TAUTIC_RELEASES        mirror of the GitHub releases page
#
# To uninstall, delete the directory and its entry in the user PATH.

& {
  Set-StrictMode -Version 2
  $ErrorActionPreference = 'Stop'
  # The progress bar slows downloads down considerably in Windows PowerShell.
  $ProgressPreference = 'SilentlyContinue'
  [Net.ServicePointManager]::SecurityProtocol =
    [Net.ServicePointManager]::SecurityProtocol -bor [Net.SecurityProtocolType]::Tls12

  $releases = if ($env:TAUTIC_RELEASES) { $env:TAUTIC_RELEASES } else { 'https://github.com/tautic-lang/tautic/releases' }
  $root = if ($env:TAUTIC_HOME) { $env:TAUTIC_HOME } else { Join-Path $env:USERPROFILE '.tautic' }
  if (-not [IO.Path]::IsPathRooted($root)) { throw 'TAUTIC_HOME must be an absolute path' }
  if (-not [Environment]::Is64BitOperatingSystem) { throw 'Tautic needs 64-bit Windows' }
  # Windows on Arm runs the x64 package under emulation.
  $target = 'windows-x64'

  $from = "$releases/latest/download"
  if ($env:TAUTIC_VERSION) { $from = "$releases/download/v" + $env:TAUTIC_VERSION.TrimStart('v') }

  $versions = Join-Path $root 'versions'
  $bin = Join-Path $root 'bin'
  [void](New-Item -ItemType Directory -Force $versions, $bin)
  $staging = Join-Path $versions ('.new-' + [Guid]::NewGuid().ToString('N').Substring(0, 8))
  [void](New-Item -ItemType Directory $staging)
  try {
    $sums = Join-Path $staging 'SHA256SUMS'
    Invoke-WebRequest -UseBasicParsing "$from/SHA256SUMS" -OutFile $sums
    $found = Get-Content $sums |
      Select-String "^([0-9a-f]{64}) [ *](tautic-([0-9A-Za-z.-]+)-$target\.zip)$" |
      Select-Object -First 1
    if (-not $found) { throw "This release has no package for $target" }
    $expected, $archive, $version = $found.Matches[0].Groups[1..3] | ForEach-Object { $_.Value }

    Write-Host "Installing Tautic $version ($target) in $root"
    # Name the version, so that a release published meanwhile cannot mix files.
    $zip = Join-Path $staging $archive
    Invoke-WebRequest -UseBasicParsing "$releases/download/v$version/$archive" -OutFile $zip
    # Windows PowerShell cannot load Get-FileHash when it is started from PowerShell 7.
    $stream = [IO.File]::OpenRead($zip)
    try { $digest = [Security.Cryptography.SHA256]::Create().ComputeHash($stream) }
    finally { $stream.Close() }
    if ([BitConverter]::ToString($digest).Replace('-', '') -ne $expected) { throw "Checksum mismatch for $archive" }

    Add-Type -AssemblyName System.IO.Compression.FileSystem
    [IO.Compression.ZipFile]::ExtractToDirectory($zip, $staging)
    $unpacked = Join-Path $staging "tautic-$version"
    # Releases up to 0.1.12 contain Java. It only uses its cached classes if the JAR files have the original time.
    Get-ChildItem (Join-Path $unpacked 'lib\*.jar') -ErrorAction SilentlyContinue |
      ForEach-Object { $_.LastWriteTimeUtc = [DateTime]::new(2000, 1, 1, 0, 0, 0, [DateTimeKind]::Utc) }
    $program = if (Test-Path (Join-Path $unpacked 'bin\tautic.exe')) { 'tautic.exe' } else { 'tautic.cmd' }
    [void](& (Join-Path $unpacked "bin\$program") version)
    if ($LASTEXITCODE) { throw 'The downloaded Tautic does not start on this system' }

    $installed = Join-Path $versions $version
    if (Test-Path $installed) {
      try { Remove-Item -Recurse -Force $installed }
      catch { throw "Tautic $version is in use. Close editors that run it and try again" }
    }
    Move-Item $unpacked $installed
  }
  finally {
    Remove-Item -Recurse -Force $staging -ErrorAction SilentlyContinue
  }

  # The path is relative, so that the file stays ASCII whatever the user name is.
  $launcher = "@`"%~dp0..\versions\$version\bin\$program`" %*`r`n"
  [IO.File]::WriteAllText((Join-Path $bin 'tautic.cmd'), $launcher, [Text.Encoding]::ASCII)
  # An editor may still be running the previous version. The next update removes it.
  Get-ChildItem $versions -Directory -Force | Where-Object { $_.Name -ne $version } |
    ForEach-Object { Remove-Item -Recurse -Force $_.FullName -ErrorAction SilentlyContinue }

  & (Join-Path $bin 'tautic.cmd') doctor

  if (($env:Path -split ';') -notcontains $bin) {
    if ($env:TAUTIC_NO_MODIFY_PATH -ne '1') {
      # Read the raw value: expanding it would freeze entries such as %JAVA_HOME%\bin.
      $key = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey('Environment')
      try {
        $path = [string]$key.GetValue('Path', '', 'DoNotExpandEnvironmentNames')
        if (($path -split ';') -notcontains $bin) {
          $value = if ($path) { "$bin;$path" } else { $bin }
          $key.SetValue('Path', $value, [Microsoft.Win32.RegistryValueKind]::ExpandString)
          # Setting any variable through .NET tells running programs to reload PATH.
          [Environment]::SetEnvironmentVariable('TAUTIC_INSTALLER', $null, 'User')
          Write-Host "Added $bin to the user PATH."
        }
      }
      finally { $key.Close() }
    }
    $env:Path = "$bin;$env:Path"
  }
  Write-Host "`nCreate your first program:`n  tautic init hello`n  cd hello`n  tautic run"
}
