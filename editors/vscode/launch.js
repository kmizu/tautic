const { spawn } = require('node:child_process');

const onPath = name => {
  const paths = require('node:path');
  return (process.env.PATH || '').split(paths.delimiter)
    .filter(dir => paths.isAbsolute(dir))
    .map(dir => paths.join(dir, name))
    .find(file => require('node:fs').statSync(file, { throwIfNoEntry: false })?.isFile());
};

// Use the same CLI for language services, terminal tasks and debug builds, which write `output`.
function invocation(path, file, mode = 'lsp', output) {
  const action = { test: 'test', debug: 'compile' }[mode] || 'run';
  const build = output ? ['--backend', 'llvm', '--debug', '-o'] : [];
  const args = file ? [action, file, ...build, ...(output ? [output] : [])] : mode === 'doctor' ? ['doctor'] : ['lsp'];
  const windows = process.platform === 'win32';
  const paths = require('node:path');
  const fs = require('node:fs');
  let cli = path || (windows ? onPath('tautic.cmd') || onPath('tautic.exe') : onPath('tautic'));
  if (!cli) {
    // Editors started from the desktop do not see PATH changes made in shell profiles.
    const home = process.env.TAUTIC_HOME || paths.join(require('node:os').homedir(), '.tautic');
    const installed = paths.join(home, 'bin', windows ? 'tautic.cmd' : 'tautic');
    if (fs.existsSync(installed)) cli = installed;
  }
  if (!cli) {
    const root = paths.join(__dirname, 'runtime');
    if (!fs.existsSync(paths.join(root, 'lib'))) throw Error('No bundled runtime. Set tautic.executablePath.');
    const java = onPath(windows ? 'java.exe' : 'java');
    if (!java) throw Error('Install Tautic (https://tautic-lang.github.io/tautic/) or JDK 25 and restart VS Code.');
    return { command: java, args: ['--enable-native-access=ALL-UNNAMED', '-Dstdout.encoding=UTF-8', '-Dstderr.encoding=UTF-8',
      '-cp', paths.join(root, 'lib', '*'), 'tautic.Main', ...args],
      env: { TAUTIC_STDLIB: paths.join(root, 'stdlib') }
    };
  }
  if (/["\r\n]/.test(cli)) throw Error('Expected a launcher path without quotes');
  // Expand the quoted path once, with delayed expansion disabled.
  if (windows && /\.(cmd|bat)$/i.test(cli)) {
    if (!paths.isAbsolute(cli)) {
      const found = onPath(cli);
      if (!found) throw Error('Cannot find ' + cli + ' on PATH');
      cli = found;
    }
    // Keep paths out of the command string, including spaces and metacharacters.
    if ([file, output].some(f => f && /["\r\n]/.test(f))) throw Error('Invalid Tautic file path');
    return {
      command: process.env.ComSpec || 'cmd.exe',
      args: ['/d', '/v:off', '/c', '%TAUTIC_CLI%', ...(file ? [action, '%TAUTIC_FILE%', ...build, ...(output ? ['%TAUTIC_OUTPUT%'] : [])] : args)],
      env: { TAUTIC_CLI: '"' + cli + '"', ...(file ? { TAUTIC_FILE: '"' + file + '"' } : {}),
        ...(output ? { TAUTIC_OUTPUT: '"' + output + '"' } : {}) }
    };
  }
  return { command: cli, args, env: {} };
}

exports.invocation = invocation;
exports.onPath = onPath;
exports.launch = function launch(path) {
  const { command, args, env } = invocation(path);
  return spawn(command, args, { windowsHide: true, env: { ...process.env, ...env } });
};
