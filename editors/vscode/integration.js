// Run inside an isolated VS Code extension host.
const vscode = require('vscode');
const assert = require('node:assert/strict');
const path = require('node:path');
const fs = require('node:fs');
exports.run = async () => {
  const root = path.resolve(__dirname, '../..');
  const sandbox = process.env.TAUTIC_VSIX_TEST;
  const report = path.join(sandbox || path.join(root, 'target'), 'vscode-smoke.txt');
  const folder = sandbox ? vscode.workspace.workspaceFolders[0].uri.fsPath : path.join(root, 'target/vscode-smoke/work');
  const work = fs.mkdtempSync(path.join(folder, 'session-'));
  try {
    const example = path.join(work, 'Example.taut');
    fs.copyFileSync(path.join(root, 'examples/ScalaStyle.taut'), example);
    const doc = await vscode.workspace.openTextDocument(example);
    assert.equal(doc.languageId,'tautic');
    const extension = vscode.extensions.getExtension('kmizu.tautic');
    if (sandbox) {
      assert.equal(fs.realpathSync(path.dirname(extension.extensionPath)),
        fs.realpathSync(path.join(sandbox, 'extensions')));
      assert(fs.existsSync(path.join(extension.extensionPath, 'dist/runtime/stdlib.image')));
    }
    const view = await extension.activate();
    assert.equal(Boolean(view), !sandbox || process.env.TAUTIC_TEST_MODE === '1');
    const pos = doc.positionAt(doc.getText().indexOf('abs('));
    const cmd = (key,...args) => vscode.commands.executeCommand('vscode.execute'+key,doc.uri,...args);
    // VS Code cancels this request when another extension registers a provider in the meantime,
    // as built-in ones do while a slow machine is still starting.
    const codeActions = async (...args) => {
      for (let attempt = 1;; attempt++) {
        try { return await vscode.commands.executeCommand('vscode.executeCodeActionProvider', ...args); }
        catch (e) { if (e.message !== 'Canceled' || attempt === 5) throw e; }
      }
    };
    const symbols = await cmd('DocumentSymbolProvider');
    assert(symbols?.length,'document symbols');
    const call = doc.positionAt(doc.getText().lastIndexOf('abs('));
    assert(!call.isEqual(pos), 'test fixture needs an abs call');
    const help = await cmd('SignatureHelpProvider', call.translate(0, 4));
    assert.equal(help?.signatures[0]?.label, 'abs(n: BigInt): BigInt');
    assert.equal(help.activeParameter, 0);
    const definitions = await cmd('DefinitionProvider', call);
    assert.equal(definitions?.length, 1, 'definition count');
    assert.equal(definitions[0].uri.toString(), doc.uri.toString());
    assert(definitions[0].range.start.isEqual(pos), 'jump to abs declaration');
    assert.equal(doc.getText(definitions[0].range), 'abs');
    const refs = await cmd('ReferenceProvider', pos);
    assert(refs.some(r => r.uri.toString() === doc.uri.toString() && r.range.start.isEqual(call)), 'proof reference');
    const marks = await cmd('DocumentHighlights', call);
    assert(marks.some(h => h.range.start.isEqual(pos)), 'declaration highlight');
    assert(marks.some(h => h.range.start.isEqual(call)), 'reference highlight');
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
    if (view) await waitForText('Before tactic');
    if (view) {
      assert(view.html().includes('⊢'));
      assert(view.html().includes('class="nd-tree"'), 'proof diagram');
      assert(view.html().includes('aria-current="step"'), 'selected inference');
    }
    await vscode.commands.executeCommand('tautic.toggleInfoViewPin');
    const frozen = view?.html();
    const after = proof.translate(0,4);
    editor.selection = new vscode.Selection(after,after);
    await new Promise(resolve => setTimeout(resolve,300));
    if (view) assert.equal(view.html(), frozen);
    await vscode.commands.executeCommand('tautic.toggleInfoViewPin');
    if (view) await waitForText('No open goals');
    assert(vscode.window.tabGroups.all.some(g => g.tabs.some(t => t.label === 'Tautic InfoView')), 'InfoView tab');
    const edit = new vscode.WorkspaceEdit();
    edit.insert(doc.uri,new vscode.Position(0,0),'def broken = }');
    await vscode.workspace.applyEdit(edit);
    for (let i=0;i<80 && !vscode.languages.getDiagnostics(doc.uri).length;i++)
      await new Promise(resolve=>setTimeout(resolve,100));
    assert(vscode.languages.getDiagnostics(doc.uri).length,'diagnostics');
    if (view) await waitForText('Diagnostic');
    const library = path.join(work, 'Arithmetic.taut');
    const consumer = path.join(work, 'Consumer.taut');
    const source = 'object Arithmetic { export def inc(n: BigInt): BigInt = { n + 1z } }';
    const usage = 'import Arithmetic.*\ndef answer: BigInt = { inc(41z) }';
    fs.writeFileSync(library, source);
    fs.writeFileSync(consumer, usage);
    const lib = await vscode.workspace.openTextDocument(library);
    await vscode.window.showTextDocument(lib);
    const cursor = lib.positionAt(source.indexOf('inc'));
    const found = await vscode.commands.executeCommand('vscode.executeWorkspaceSymbolProvider', 'answer');
    assert(found.some(s => s.name === 'answer' && s.location.uri.fsPath === consumer), 'closed file workspace symbol');
    const references = await vscode.commands.executeCommand('vscode.executeReferenceProvider', lib.uri, cursor);
    assert(references.some(r => r.uri.fsPath === consumer), 'closed consumer reference');
    const rename = await vscode.commands.executeCommand('vscode.executeDocumentRenameProvider', lib.uri, cursor, 'increment');
    assert.equal(rename.size, 2, 'workspace rename');
    assert.equal(fs.readFileSync(consumer, 'utf8'), usage, 'preview must not write to disk');
    assert(await vscode.workspace.applyEdit(rename));
    assert.equal(lib.getText(), source.replace('inc', 'increment'));
    const caller = await vscode.workspace.openTextDocument(consumer);
    assert.equal(caller.getText(), usage.replace('inc', 'increment'));
    await vscode.window.showTextDocument(caller);
    async function replaceInLibrary(oldName, nextName, expectedMessage) {
      const start = lib.getText().indexOf(oldName);
      assert(start >= 0);
      const update = new vscode.WorkspaceEdit();
      update.replace(lib.uri, new vscode.Range(lib.positionAt(start), lib.positionAt(start + oldName.length)), nextName);
      assert(await vscode.workspace.applyEdit(update));
      assert(lib.isDirty);
      for (let i = 0; i < 150; i++) {
        const errors = vscode.languages.getDiagnostics(caller.uri).filter(d => d.severity === vscode.DiagnosticSeverity.Error);
        if (!expectedMessage && errors.length === 0) return;
        const match = errors.find(d => d.message.includes(expectedMessage));
        if (match) return match;
        await new Promise(resolve => setTimeout(resolve, 100));
      }
      assert.fail('Importer diagnostics did not refresh after editing ' + oldName);
    }
    await replaceInLibrary('increment', 'temporarilyMissing', 'increment');
    await replaceInLibrary('temporarilyMissing', 'increment');
    const failure = await replaceInLibrary('1z', 'unknownValue', 'unknownValue');
    const origin = failure.relatedInformation?.[0]?.location;
    assert.equal(origin?.uri.fsPath, lib.fileName, 'import diagnostic target');
    assert.equal(lib.getText(origin.range), 'unknownValue', 'import diagnostic selection');
    await replaceInLibrary('unknownValue', '1z');
    const unfinished = path.join(work, 'Unfinished.taut');
    fs.writeFileSync(unfinished, 'import Arithmetic.*\ndef pending = { increment(');
    const incomplete = await vscode.workspace.openTextDocument(unfinished);
    await vscode.window.showTextDocument(incomplete);
    const hint = await vscode.commands.executeCommand('vscode.executeSignatureHelpProvider',
      incomplete.uri, incomplete.positionAt(incomplete.getText().length), '(');
    assert.equal(hint?.signatures[0]?.label, 'increment(n: BigInt): BigInt');
    const owners = path.join(work, 'Owners.taut');
    const pairs = 'object Owners {\n  import Prelude.*\n  import String.*\n  def twice(name: String): Pair[String, String] = { Pair(name, name) }\n  def size(name: String): BigInt = { name.length }\n}';
    fs.writeFileSync(owners, pairs);
    const owned = await vscode.workspace.openTextDocument(owners);
    await vscode.window.showTextDocument(owned);
    const all = new vscode.Range(0, 0, owned.lineCount, 0);
    const moved = async count => {
      for (let i = 0; i < 100; i++) {
        const errors = vscode.languages.getDiagnostics(owned.uri).filter(d => d.code === 'E120');
        if (errors.length === count) return errors;
        await new Promise(resolve => setTimeout(resolve, 100));
      }
      assert.fail('Expected ' + count + ' ownership diagnostics');
    };
    assert.equal((await moved(1))[0].severity, vscode.DiagnosticSeverity.Information);
    const ownershipHints = async () => (await vscode.commands.executeCommand('vscode.executeInlayHintProvider', owned.uri, all))
      .map(h => h.label).filter(label => ['own', 'borrow', 'once'].includes(label));
    assert.deepEqual(await ownershipHints(), ['own', 'borrow']);
    const settings = vscode.workspace.getConfiguration('tautic');
    const target = vscode.ConfigurationTarget.Workspace;
    await settings.update('ownership.diagnostics', 'off', target);
    await moved(0);
    await settings.update('ownership.diagnostics', undefined, target);
    await moved(1);
    const copies = await codeActions( owned.uri, all, 'quickfix');
    const copy = copies.find(f => f.title.startsWith('Pass a copy'));
    assert(copy, 'clone quick fix');
    assert(await vscode.workspace.applyEdit(copy.edit));
    await moved(0);
    const dot = owned.positionAt(owned.getText().indexOf('name.length') + 'name.'.length);
    const members = await vscode.commands.executeCommand('vscode.executeCompletionItemProvider', owned.uri, dot, '.');
    assert(members.items.some(i => (i.label.label ?? i.label) === 'length'), 'member completion');
    const proofFile = path.join(work, 'Proof edit.taut');
    fs.writeFileSync(proofFile, 'property keep(P: Prop, h: P): P = ?answer');
    const pending = await vscode.workspace.openTextDocument(proofFile);
    await vscode.window.showTextDocument(pending);
    const hole = pending.positionAt(pending.getText().indexOf('?answer'));
    const fixes = await codeActions(
      pending.uri, new vscode.Range(hole, hole), 'quickfix');
    const preferred = fixes.filter(f => f.isPreferred && f.edit);
    assert.equal(preferred.length, 1, 'one checked proof edit');
    assert(vscode.languages.getDiagnostics(pending.uri).some(d => d.code === 'HOLE'));
    assert(await vscode.workspace.applyEdit(preferred[0].edit));
    assert(pending.getText().includes('by {'));
    assert(!pending.getText().includes('?answer'));
    for (let i = 0; i < 100 && vscode.languages.getDiagnostics(pending.uri).length; i++)
      await new Promise(resolve => setTimeout(resolve, 100));
    assert.equal(vscode.languages.getDiagnostics(pending.uri).length, 0, 'proof rechecked after quick fix');
    const runFile = path.join(path.dirname(doc.fileName), 'Run example.taut');
    fs.copyFileSync(path.join(root, 'examples/HelloApp.taut'), runFile);
    const program = await vscode.workspace.openTextDocument(runFile);
    await vscode.window.showTextDocument(program);
    const taskExit = () => new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(Error('Tautic task timed out')), 60000);
      const sub = vscode.tasks.onDidEndTaskProcess(e => {
        if (e.execution.task.definition.type !== 'tautic') return;
        clearTimeout(timer);
        sub.dispose();
        resolve(e.exitCode);
      });
    });
    const done = taskExit();
    await vscode.commands.executeCommand('tautic.run');
    assert.equal(await done, 0, 'Run Current File');
    fs.writeFileSync(runFile.replace(/\.taut$/, '.test.json'), JSON.stringify([
      {name: 'receipt', args: ['Alice'], stdout: 'Hello, Alice! Total = $1320\n'}
    ]));
    const tested = taskExit();
    await vscode.commands.executeCommand('tautic.test');
    assert.equal(await tested, 0, 'Test Current File');
    const reportText = await vscode.commands.executeCommand('tautic.doctor');
    assert.match(reportText, /\[OK\] stdlib/);
    if (sandbox) {
      const actual = reportText.match(/^\[OK\] stdlib: (.+)$/m)[1].trim();
      const expected = path.join(extension.extensionPath, 'dist/runtime/stdlib/Prelude.taut');
      assert.equal(path.relative(fs.realpathSync.native(expected), fs.realpathSync.native(actual)), '', reportText);
    }
    // The debugger has not been tried on Windows yet.
    if (process.platform !== 'win32') {
      const debugFile = path.join(work, 'Debugging.taut');
      fs.copyFileSync(path.join(root, 'tests/programs/Debugging.taut'), debugFile);
      const debugged = await vscode.workspace.openTextDocument(debugFile);
      await vscode.window.showTextDocument(debugged);
      const line = debugged.positionAt(debugged.getText().indexOf('age + total')).line;
      const point = new vscode.SourceBreakpoint(new vscode.Location(debugged.uri, new vscode.Position(line, 0)));
      vscode.debug.addBreakpoints([point]);
      const stops = [];
      let wake = () => {}, output = '';
      const tracker = vscode.debug.registerDebugAdapterTrackerFactory('tautic', { createDebugAdapterTracker: () => ({
        onDidSendMessage: m => {
          if (m.type !== 'event') return;
          if (m.event === 'output') output += m.body.output;
          if (['stopped', 'terminated'].includes(m.event)) { stops.push(m); wake(); }
        }
      }) });
      const next = async () => {
        const timer = setTimeout(() => wake(), 60000);
        while (!stops.length) await new Promise(resolve => { wake = resolve; }).then(() => assert(stops.length, 'debugger timed out ' + output));
        clearTimeout(timer);
        return stops.shift();
      };
      await vscode.commands.executeCommand('tautic.debug');
      const stop = await next();
      assert.equal(stop.event, 'stopped', output);
      const session = vscode.debug.activeDebugSession;
      const { threadId } = stop.body;
      const top = async () => (await session.customRequest('stackTrace', { threadId, startFrame: 0, levels: 2 })).stackFrames;
      const [frame, caller] = await top();
      assert.deepEqual([frame.name, frame.line, caller.name], ['total', line + 1, 'main']);
      const [locals] = (await session.customRequest('scopes', { frameId: frame.id })).scopes;
      const { variables } = await session.customRequest('variables', { variablesReference: locals.variablesReference });
      assert.deepEqual(variables.map(v => v.name + ' = ' + v.value),
        ['users = [User("a!", 11), User("b!", 21)]', 'u = User("a!", 11)', 'rest = [User("b!", 21)]', 'age = 11']);
      vscode.debug.removeBreakpoints([point]);
      await session.customRequest('stepOut', { threadId });
      assert.equal((await next()).event, 'stopped');
      assert.equal((await top())[0].name, 'main');
      await session.customRequest('continue', { threadId });
      assert.equal((await next()).event, 'terminated');
      assert(output.includes('32'), output);
      const asking = path.join(work, 'Ask.taut');
      fs.writeFileSync(asking, 'object Ask {\n  import Prelude.*\n  import String.*\n  import AppIO.*\n  def main: AppIO[Unit] = { do { name <- readLine; printLine("Hello " ++ name) } }\n}');
      fs.writeFileSync(path.join(work, 'input.txt'), 'Bob\n');
      assert(await vscode.debug.startDebugging(undefined, { type: 'tautic', request: 'launch', name: 'Ask', program: asking, stdin: 'input.txt' }));
      assert.equal((await next()).event, 'terminated');
      assert(output.includes('Hello Bob'), output);
      tracker.dispose();
    }
    fs.writeFileSync(report,'PASS run, workspace symbols, live imports, workspace rename, definitions, references, highlights, symbols, completion, member completion, ownership' + (process.platform === 'win32' ? '' : ', debugger') + ', signature help, hover, proof hover, proof quick fix, InfoView tab, linked diagnostics' + (view ? ', rendering, pin, cursor and edit updates' : ''));
  } catch(e) {
    fs.writeFileSync(report,String(e.stack));
    throw e;
  }
};
