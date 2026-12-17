const { spawn } = require('node:child_process');

exports.launch = function launch(path) {
  const windows = process.platform === 'win32';
  const paths = require('node:path');
  const fs = require('node:fs');
  const onPath = name => (process.env.PATH || '').split(paths.delimiter)
    .filter(dir => paths.isAbsolute(dir))
    .map(dir => paths.join(dir, name))
    .find(file => fs.statSync(file, { throwIfNoEntry: false })?.isFile());
  let cli = path || (windows ? onPath('tautic.cmd') || onPath('tautic.exe') : onPath('tautic'));
  if (!cli) {
    const root = paths.join(paths.basename(__dirname) === 'dist' ? paths.dirname(__dirname) : __dirname, 'runtime');
    if (!fs.existsSync(paths.join(root, 'lib'))) throw Error('No bundled runtime. Set tautic.executablePath.');
    const java = onPath(windows ? 'java.exe' : 'java');
    if (!java) throw Error('Install JDK 25 on PATH and restart VS Code.');
    return spawn(java, ['-Dstdout.encoding=UTF-8', '-Dstderr.encoding=UTF-8',
      '-cp', paths.join(root, 'lib', '*'), 'tautic.Main', 'lsp'], {
      windowsHide: true, env: { ...process.env, TAUTIC_STDLIB: paths.join(root, 'stdlib') }
    });
  }
  if (/["\r\n]/.test(cli)) throw Error('Expected a launcher path without quotes');
  // Expand the quoted path once, with delayed expansion disabled.
  if (windows && /\.(cmd|bat)$/i.test(cli)) {
    if (!paths.isAbsolute(cli)) {
      const found = onPath(cli);
      if (!found) throw Error('Cannot find ' + cli + ' on PATH');
      cli = found;
    }
    return spawn(process.env.ComSpec || 'cmd.exe', ['/d', '/v:off', '/s', '/c', '""%TAUTIC_CLI%" lsp"'], {
      windowsHide: true, windowsVerbatimArguments: true, env: { ...process.env, TAUTIC_CLI: cli }
    });
  }
  return spawn(cli, ['lsp'], { windowsHide: true });
};
