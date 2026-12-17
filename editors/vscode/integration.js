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
    const view = await vscode.extensions.getExtension('kmizu.tautic').activate();
    const pos = doc.positionAt(doc.getText().indexOf('abs('));
    const cmd = (key,...args) => vscode.commands.executeCommand('vscode.execute'+key,doc.uri,...args);
    const symbols = await cmd('DocumentSymbolProvider');
    assert(symbols?.length,'document symbols');
    const items = await cmd('CompletionItemProvider',pos);
    assert(items.items.length > 0,'completion');
    const hover = await cmd('HoverProvider',pos);
    assert(hover?.length,'hover');
    const editor = await vscode.window.showTextDocument(doc);
    const proof = doc.positionAt(doc.getText().indexOf('refl'));
    editor.selection = new vscode.Selection(proof,proof);
    const proofHover = await cmd('HoverProvider',proof);
    assert(proofHover.some(h => h.contents.some(c => c.value?.includes('Tautic InfoView'))), 'proof hover');
    await vscode.commands.executeCommand('tautic.infoView');
    async function waitForText(text) {
      for (let i=0;i<100 && !view.html().includes(text);i++)
        await new Promise(resolve => setTimeout(resolve,100));
      assert(view.html().includes(text), view.html().slice(-650));
    }
    await waitForText('Before tactic');
    assert(view.html().includes('⊢'));
    await vscode.commands.executeCommand('tautic.toggleInfoViewPin');
    const frozen = view.html();
    const after = proof.translate(0,4);
    editor.selection = new vscode.Selection(after,after);
    await new Promise(resolve => setTimeout(resolve,300));
    assert.equal(view.html(), frozen);
    await vscode.commands.executeCommand('tautic.toggleInfoViewPin');
    await waitForText('No open goals');
    assert(vscode.window.tabGroups.all.some(g => g.tabs.some(t => t.label === 'Tautic InfoView')), 'InfoView tab');
    const edit = new vscode.WorkspaceEdit();
    edit.insert(doc.uri,new vscode.Position(0,0),'def broken = }');
    await vscode.workspace.applyEdit(edit);
    for (let i=0;i<80 && !vscode.languages.getDiagnostics(doc.uri).length;i++)
      await new Promise(resolve=>setTimeout(resolve,100));
    assert(vscode.languages.getDiagnostics(doc.uri).length,'diagnostics');
    await waitForText('Diagnostic');
    const runFile = path.join(path.dirname(doc.fileName), 'Run example.taut');
    fs.copyFileSync(path.join(root, 'examples/HelloApp.taut'), runFile);
    const program = await vscode.workspace.openTextDocument(runFile);
    await vscode.window.showTextDocument(program);
    const done = new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(Error('Run task timed out')), 60000);
      const sub = vscode.tasks.onDidEndTaskProcess(e => {
        if (e.execution.task.definition.type !== 'tautic') return;
        clearTimeout(timer);
        sub.dispose();
        resolve(e.exitCode);
      });
    });
    await vscode.commands.executeCommand('tautic.run');
    assert.equal(await done, 0, 'Run Current File');
    fs.writeFileSync(report,'PASS run, symbols, completion, hover, proof hover, InfoView rendering, pin, cursor and edit updates, diagnostics');
  } catch(e) {
    fs.writeFileSync(report,String(e.stack));
    throw e;
  }
};
