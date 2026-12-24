const vscode = require('vscode');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const { promisify } = require('node:util');
const execFile = promisify(require('node:child_process').execFile);
const { invocation, onPath } = require('./launch');

const quoted = text => '"' + text.replace(/\\/g, '\\\\').replace(/"/g, '\\"') + '"';
const isFile = file => fs.statSync(file, { throwIfNoEntry: false })?.isFile();

// LLVM calls the adapter lldb-dap since version 18 and lldb-vscode before that.
async function findAdapter() {
  const chosen = vscode.workspace.getConfiguration('tautic').get('lldbDapPath', '').trim();
  if (chosen) {
    if (!isFile(chosen)) throw Error('tautic.lldbDapPath is not a file: ' + chosen);
    return chosen;
  }
  const exe = process.platform === 'win32' ? '.exe' : '';
  const versions = Array.from({ length: 15 }, (_, i) => 'lldb-dap-' + (30 - i));
  for (const name of ['lldb-dap', ...versions, 'lldb-vscode']) {
    const found = onPath(name + exe);
    if (found) return found;
  }
  if (process.platform === 'darwin') {
    try { return (await execFile('xcrun', ['-f', 'lldb-dap'])).stdout.trim(); } catch { /* No Xcode tools. */ }
  }
  const usual = [path.join(process.env.ProgramFiles || 'C:\\Program Files', 'LLVM', 'bin', 'lldb-dap.exe'),
    '/opt/homebrew/opt/llvm/bin/lldb-dap', '/usr/local/opt/llvm/bin/lldb-dap'].find(isFile);
  if (usual) return usual;
  throw Error('Cannot find lldb-dap. Install LLDB 18 or later, or set tautic.lldbDapPath.');
}

function formatter() {
  return [path.join(__dirname, 'tautic_lldb.py'), path.join(__dirname, '../lldb/tautic_lldb.py')].find(isFile);
}

exports.install = context => {
  const log = vscode.window.createOutputChannel('Tautic Debug');

  // Each source has its own directory, so that two programs with one name do not collide.
  async function compile(source) {
    const id = require('node:crypto').createHash('sha256').update(source).digest('hex').slice(0, 16);
    const folder = path.join((context.storageUri || context.globalStorageUri).fsPath, 'debug', id);
    fs.mkdirSync(folder, { recursive: true });
    const output = path.join(folder, path.basename(source, '.taut') + (process.platform === 'win32' ? '.exe' : ''));
    const cli = vscode.workspace.getConfiguration('tautic', vscode.Uri.file(source)).get('executablePath', '').trim();
    const { command, args, env } = invocation(cli, source, 'debug', output);
    try {
      await execFile(command, args, { cwd: path.dirname(source), env: { ...process.env, ...env }, windowsHide: true, maxBuffer: 1 << 26 });
      return output;
    } catch (e) {
      log.clear();
      log.appendLine([e.stdout, e.stderr].filter(Boolean).join('\n') || e.message);
      log.show(true);
      throw Error('The program does not compile for debugging. See the Tautic Debug output.');
    }
  }

  const provider = {
    provideDebugConfigurations: () => [{ type: 'tautic', request: 'launch', name: 'Debug Tautic file', program: '${file}' }],
    resolveDebugConfiguration(folder, config) {
      // F5 without a launch.json gives an empty configuration.
      if (config.type || config.request || config.name) return config;
      const doc = vscode.window.activeTextEditor?.document;
      if (doc?.languageId !== 'tautic') return config;
      return { type: 'tautic', request: 'launch', name: 'Debug Tautic file', program: doc.uri.fsPath };
    },
    async resolveDebugConfigurationWithSubstitutedVariables(folder, config) {
      try {
        if (!vscode.workspace.isTrusted) throw Error('Debugging runs the program. Trust this workspace first.');
        const source = config.program;
        if (!source || !path.isAbsolute(source) || !source.endsWith('.taut') || !isFile(source))
          throw Error('"program" must be the absolute path of a .taut file with def main.');
        for (const doc of vscode.workspace.textDocuments)
          if (doc.isDirty && doc.languageId === 'tautic' && !doc.isUntitled && !(await doc.save())) return undefined;
        await findAdapter();
        const program = await vscode.window.withProgress(
          { location: vscode.ProgressLocation.Notification, title: 'Compiling ' + path.basename(source) + ' for debugging' },
          () => compile(source));
        const cwd = config.cwd || folder?.uri.fsPath || path.dirname(source);
        const input = config.stdin ? ['settings set target.input-path ' + quoted(path.resolve(cwd, config.stdin))] : [];
        return {
          ...config, program, cwd,
          initCommands: ['command script import ' + quoted(formatter()), ...input, ...(config.initCommands || [])],
          preRunCommands: [...(config.stopOnPanic === false ? [] : ['breakpoint set --name taut_panic']), ...(config.preRunCommands || [])]
        };
      } catch (e) {
        vscode.window.showErrorMessage('Cannot debug Tautic. ' + e.message);
        return undefined;
      }
    }
  };
  context.subscriptions.push(log,
    vscode.debug.registerDebugConfigurationProvider('tautic', provider),
    vscode.debug.registerDebugAdapterDescriptorFactory('tautic', {
      createDebugAdapterDescriptor: async () => new vscode.DebugAdapterExecutable(await findAdapter(), [], { cwd: os.tmpdir() })
    }),
    vscode.commands.registerCommand('tautic.debug', async () => {
      const doc = vscode.window.activeTextEditor?.document;
      if (doc?.languageId !== 'tautic' || doc.uri.scheme !== 'file')
        return vscode.window.showWarningMessage('Open a saved .taut file first.');
      return vscode.debug.startDebugging(vscode.workspace.getWorkspaceFolder(doc.uri),
        { type: 'tautic', request: 'launch', name: 'Debug ' + path.basename(doc.uri.fsPath), program: doc.uri.fsPath });
    }));
};
