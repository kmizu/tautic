// Run inside an isolated VS Code extension host.
const vscode = require('vscode');
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
exports.run = async () => {
  const root = path.resolve(__dirname, '../..');
  const report = path.join(root,'target/vscode-smoke.txt');
  try {
    const doc = await vscode.workspace.openTextDocument(path.join(root,'target/vscode-smoke/work/Example.taut'));
    assert.equal(doc.languageId,'tautic');
    await vscode.extensions.getExtension('kmizu.tautic').activate();
    const pos = doc.positionAt(doc.getText().indexOf('abs('));
    const cmd = (key,...args) => vscode.commands.executeCommand('vscode.execute'+key,doc.uri,...args);
    const symbols = await cmd('DocumentSymbolProvider');
    assert(symbols?.length,'document symbols');
    const items = await cmd('CompletionItemProvider',pos);
    assert(items.items.length > 0,'completion');
    const hover = await cmd('HoverProvider',pos);
    assert(hover?.length,'hover');
    const edit = new vscode.WorkspaceEdit();
    edit.insert(doc.uri,new vscode.Position(0,0),'def broken = }');
    await vscode.workspace.applyEdit(edit);
    for (let i=0;i<80 && !vscode.languages.getDiagnostics(doc.uri).length;i++)
      await new Promise(resolve=>setTimeout(resolve,100));
    assert(vscode.languages.getDiagnostics(doc.uri).length,'diagnostics');
    fs.writeFileSync(report,'PASS symbols, completion, hover, diagnostics');
  } catch(e) {
    fs.writeFileSync(report,String(e.stack));
    throw e;
  }
};
