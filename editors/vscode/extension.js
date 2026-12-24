const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');
const { launch, invocation } = require('./launch');
let client, refresh, watcher;

async function runFile(mode = 'run') {
  const doc = vscode.window.activeTextEditor?.document;
  if (!vscode.workspace.isTrusted || doc?.languageId !== 'tautic' || doc.uri.scheme !== 'file')
    return vscode.window.showWarningMessage('Open a saved .taut file in a trusted workspace.');
  if (doc.isDirty && !(await doc.save())) return;
  const folder = vscode.workspace.getWorkspaceFolder(doc.uri);
  const cli = vscode.workspace.getConfiguration('tautic', doc.uri).get('executablePath', '').trim();
  const { command, args, env } = invocation(cli, doc.uri.fsPath, mode);
  const cwd = folder?.uri.fsPath || require('node:path').dirname(doc.uri.fsPath);
  const task = new vscode.Task({ type: 'tautic', file: doc.uri.fsPath, mode },
    folder || vscode.TaskScope.Global, (mode === 'test' ? 'Test ' : 'Run ') + require('node:path').basename(doc.uri.fsPath),
    'Tautic', new vscode.ProcessExecution(command, args, { cwd, env }));
  task.presentationOptions = { reveal: vscode.TaskRevealKind.Always, focus: true, clear: true };
  return vscode.tasks.executeTask(task);
}

async function restart() {
  if (client) await client.stop();
  const cli = vscode.workspace.getConfiguration('tautic').get('executablePath', '').trim();
  client = new LanguageClient('tautic', 'Tautic', async () => launch(cli), {
    documentSelector: [{ scheme: 'file', language: 'tautic' }],
    initializationOptions: { ownership: vscode.workspace.getConfiguration('tautic').get('ownership') },
    synchronize: { fileEvents: watcher, configurationSection: 'tautic' }
  });
  await client.start();
  refresh();
}

exports.activate = async context => {
  const health = vscode.window.createOutputChannel('Tautic Doctor');
  context.subscriptions.push(health, vscode.commands.registerCommand('tautic.doctor', async () => {
    health.clear();
    health.show(true);
    const cli = vscode.workspace.getConfiguration('tautic').get('executablePath', '').trim();
    try {
      const { command, args, env } = invocation(cli, undefined, 'doctor');
      health.appendLine('Launcher: ' + command);
      const exec = require('node:util').promisify(require('node:child_process').execFile);
      const result = await exec(command, args, {
        env: { ...process.env, ...env }, windowsHide: true, timeout: 45000
      });
      health.appendLine(result.stdout);
      return result.stdout;
    } catch (e) {
      health.appendLine(e.stdout || e.stderr || e.message);
      return undefined;
    }
  }));
  const view = require('./infoview').install(context, () => client);
  refresh = view.refresh;
  require('./debug').install(context);
  watcher = vscode.workspace.createFileSystemWatcher('**/*.taut');
  context.subscriptions.push(watcher);
  context.subscriptions.push(vscode.commands.registerCommand('tautic.test', async () => {
    try { return await runFile('test'); }
    catch (err) { vscode.window.showErrorMessage('Cannot test Tautic. ' + err.message); }
  }));
  context.subscriptions.push(vscode.commands.registerCommand('tautic.run', async () => {
    try { return await runFile(); }
    catch (err) { vscode.window.showErrorMessage('Cannot run Tautic. ' + err.message); }
  }));
  context.subscriptions.push(vscode.commands.registerCommand('tautic.restart', restart));
  try {
    await restart();
  } catch (err) {
    vscode.window.showErrorMessage('Cannot start tautic lsp. ' + err.message);
  }
  if (context.extensionMode === vscode.ExtensionMode.Test) return view;
};
exports.deactivate = () => client?.stop();
