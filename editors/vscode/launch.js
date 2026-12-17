const { spawn } = require('node:child_process');

exports.launch = function launch(path) {
  const windows = process.platform === 'win32';
  let cli = path || (windows ? 'tautic.cmd' : 'tautic');
  if (/["\r\n]/.test(cli)) throw Error('Expected a launcher path without quotes');
  // Expand the quoted path once, with delayed expansion disabled.
  if (windows && /\.(cmd|bat)$/i.test(cli)) {
    const paths = require('node:path');
    if (!paths.isAbsolute(cli)) {
      const fs = require('node:fs');
      const found = process.env.PATH.split(paths.delimiter)
        .filter(dir => paths.isAbsolute(dir))
        .map(dir => paths.join(dir, cli))
        .find(file => fs.statSync(file, { throwIfNoEntry: false })?.isFile());
      if (!found) throw Error('Cannot find ' + cli + ' on PATH');
      cli = found;
    }
    return spawn(process.env.ComSpec || 'cmd.exe', ['/d', '/v:off', '/s', '/c', '""%TAUTIC_CLI%" lsp"'], {
      windowsHide: true, windowsVerbatimArguments: true, env: { ...process.env, TAUTIC_CLI: cli }
    });
  }
  return spawn(cli, ['lsp'], { windowsHide: true });
};
