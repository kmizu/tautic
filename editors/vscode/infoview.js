const vscode = require('vscode');
const path = require('node:path');
const { randomBytes } = require('node:crypto');
const diagram = require('../derivation.cjs');

const escape = value => String(value).replace(/[&<>"]/g, ch =>
  ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[ch]);

function render(info, location, pos, ticket) {
  const nonce = randomBytes(18).toString('base64');
  const goals = info?.goals || [];
  const suggestions = info?.suggestions || [];
  const status = !info ? 'Move the cursor into a by block, a proof hole or a declaration.'
    : info.contents ? 'Declaration' : info.phase;
  const count = info?.goals ? goals.length + ' open' +
    (info.remaining == null ? '' : ' → ' + info.remaining + ' remaining') : '';
  const goalCards = goals.map((g, i) => `<details ${i === 0 ? 'open' : ''}>
      <summary>${i + 1} · ${escape(g.label)} <small>${escape(g.goalShape)}</small></summary>
      <dl>${g.hypotheses.map(h => `<dt>${escape(h.name)}</dt><dd>${escape(h.type)}</dd>`).join('')}</dl>
      <pre class="target">⊢ ${escape(g.target)}</pre>
      ${g.target !== g.normalizedTarget ? `<details><summary>Normalized target</summary><pre>${escape(g.normalizedTarget)}</pre></details>` : ''}
    </details>`).join('');
  return `<!doctype html><html><head><meta charset="utf-8">
    <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'nonce-${nonce}'">
    <style>
      body{padding:0 16px 24px;color:var(--vscode-editor-foreground);line-height:1.55}
      header{position:sticky;top:0;background:var(--vscode-editor-background);padding:14px 0 10px;border-bottom:1px solid var(--vscode-panel-border)}
      header div,small{color:var(--vscode-descriptionForeground)}
      small{float:right}details{margin:12px 0}summary{cursor:pointer;font-weight:600}
      dl{display:grid;grid-template-columns:fit-content(40%) 1fr;gap:3px 12px}
      pre,dl,code{font-family:var(--vscode-editor-font-family);font-size:var(--vscode-editor-font-size);white-space:pre-wrap;overflow-wrap:anywhere}
      dt,code{color:var(--vscode-textLink-foreground)}dd{margin:0}
      .target{background:var(--vscode-textCodeBlock-background);padding:10px;border-left:3px solid var(--vscode-focusBorder)}
      .error{color:var(--vscode-errorForeground)}.pending{color:var(--vscode-editorWarning-foreground)}
      h3{font-size:1em;margin-top:20px}
      ${diagram.css}
    </style></head><body>
    <header><div>${escape(location)}</div><small>${count}</small><strong>${escape(status)}</strong></header>
    ${diagram.render(info, pos)}
    ${info?.provisional ? '<p class="pending">Provisional · hole or sorry</p>' : ''}
    ${info?.contents ? '<pre>'+escape(info.contents.value)+'</pre>' : ''}
    ${info?.goals && !goals.length ? '<p>No open goals in this tactic state.</p>' : ''}
    ${goalCards}
    ${info?.diagnostic ? '<pre class="error">'+escape(info.diagnostic)+'</pre>' : ''}
    ${suggestions.length ? '<h3>Suggested tactics</h3>' : ''}
    ${suggestions.map(s => `<p><code>${escape(s.tactic)}</code><br>${escape(s.rationale)}</p>`).join('')}
    <script nonce="${nonce}">
      const client = acquireVsCodeApi();
      (${diagram.mount.toString()})(document.body,
        (node, after) => client.postMessage({ticket:${Number(ticket)},node,after}),
        client.getState() || {}, prefs => client.setState(prefs));
    </script></body></html>`;
}

exports.install = function install(context, getClient) {
  let panel, timer, navigation, pinned = false, generation = 0;
  function schedule() {
    if (pinned || !vscode.window.activeTextEditor) return;
    clearTimeout(timer);
    const ticket = ++generation;
    if (!panel) return;
    const editor = vscode.window.activeTextEditor;
    const doc = editor.document;
    if (doc.languageId !== 'tautic' || doc.uri.scheme !== 'file') {
      panel.webview.html = render(null, 'Open a Tautic file');
      return;
    }
    const pos = editor.selection.active;
    const version = doc.version;
    const location = path.basename(doc.fileName) + ' · ' + (pos.line + 1) + ':' + (pos.character + 1);
    timer = setTimeout(async () => {
      let info;
      try {
        const client = getClient();
        if (!client?.isRunning()) throw Error('Start the Tautic language server.');
        if (!client.initializeResult?.capabilities.experimental?.tauticInfoView)
          throw Error('Update the Tautic CLI to a version with InfoView support.');
        info = await client.sendRequest('tautic/infoview', {
          textDocument: { uri: doc.uri.toString() },
          position: { line: pos.line, character: pos.character }
        });
      } catch (err) {
        info = { phase: 'InfoView unavailable', diagnostic: err.message };
      }
      if (panel && ticket === generation && doc.version === version && !doc.isClosed) {
        navigation = {editor, doc, version, tree: info?.derivation};
        panel.webview.html = render(info, location, pos, ticket);
      }
    }, 100);
  }
  const open = vscode.commands.registerCommand('tautic.infoView', () => {
    if (!panel) {
      panel = vscode.window.createWebviewPanel('tautic.infoView', 'Tautic InfoView',
        { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true }, { localResourceRoots: [], enableScripts: true });
      panel.webview.onDidReceiveMessage(async msg => {
        if (pinned || msg?.ticket !== generation || !Number.isInteger(msg.node)) return;
        const {editor, doc, version, tree} = navigation || {};
        const span = tree?.[msg.node]?.span;
        if (!span || doc.isClosed || doc.version !== version || !vscode.window.visibleTextEditors.includes(editor)) return;
        const pos = msg.after ? new vscode.Position(span.endLine - 1, span.endCol - 1)
          : new vscode.Position(span.startLine - 1, span.startCol - 1);
        await vscode.window.showTextDocument(doc, editor.viewColumn);
        if (doc.isClosed || doc.version !== version) return;
        editor.selection = new vscode.Selection(pos, pos);
        editor.revealRange(editor.selection, vscode.TextEditorRevealType.InCenterIfOutsideViewport);
      });
      panel.onDidDispose(() => { panel = undefined; pinned = false; clearTimeout(timer); ++generation; });
    } else panel.reveal(undefined, true);
    schedule();
  });
  const pin = vscode.commands.registerCommand('tautic.toggleInfoViewPin', () => {
    if (!panel || !panel.webview.html) return;
    pinned = !pinned;
    panel.title = pinned ? 'Tautic InfoView · Pinned snapshot' : 'Tautic InfoView';
    clearTimeout(timer);
    ++generation;
    if (!pinned) schedule();
  });
  context.subscriptions.push(open, pin,
    vscode.window.onDidChangeActiveTextEditor(schedule),
    vscode.window.onDidChangeTextEditorSelection(e => { if (e.textEditor === vscode.window.activeTextEditor) schedule(); }),
    vscode.workspace.onDidChangeTextDocument(e => { if (e.document === vscode.window.activeTextEditor?.document) schedule(); }),
    { dispose: () => panel?.dispose() });
  return { refresh: schedule, html: () => panel?.webview.html || '' };
};
