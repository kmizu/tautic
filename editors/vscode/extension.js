const vscode = require('vscode');
const { LanguageClient } = require('vscode-languageclient/node');
const { launch } = require('./launch');
let client, refresh;

async function restart() {
  if (client) await client.stop();
  const cli = vscode.workspace.getConfiguration('tautic').get('executablePath', '').trim();
  client = new LanguageClient('tautic', 'Tautic', async () => launch(cli), {
    documentSelector: [{ scheme: 'file', language: 'tautic' }]
  });
  await client.start();
  refresh();
}

exports.activate = async context => {
  const view = require('./infoview').install(context, () => client);
  refresh = view.refresh;
  context.subscriptions.push(vscode.commands.registerCommand('tautic.restart', restart));
  try {
    await restart();
  } catch (err) {
    vscode.window.showErrorMessage('Cannot start tautic lsp. Set tautic.executablePath and restart the server. ' + err.message);
  }
  if (context.extensionMode === vscode.ExtensionMode.Test) return view;
};
exports.deactivate = () => client?.stop();
