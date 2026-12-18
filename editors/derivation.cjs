// Both clients render the same proof obligations. The only HTML originating
// in the source document is escaped text. Navigation uses numeric node ids.
const escape = (s) =>
  String(s).replace(
    /[&<>"']/g,
    (c) =>
      ({
        '&': '&amp;',
        '<': '&lt;',
        '>': '&gt;',
        '"': '&quot;',
        "'": '&#39;',
      })[c],
  );

function render(view, pos, ja = false) {
  const nodes = view?.derivation;
  if (!nodes?.length) return '';
  const tr = (en, jp) => (ja ? jp : en);
  const children = nodes.map(() => []);
  const steps = [];
  const past = (l, c) => l < pos.line + 1 || (l === pos.line + 1 && c <= pos.character + 1);
  nodes.forEach((n, i) => {
    if (n.parent >= 0) children[n.parent].push(i);
    if (n.span) steps.push(i);
  });
  steps.sort(
    (a, b) =>
      nodes[a].span.startLine - nodes[b].span.startLine ||
      nodes[a].span.startCol - nodes[b].span.startCol,
  );
  const selected =
    view.phase === 'After tactic'
      ? steps.findLast((i) => {
          const s = nodes[i].span;
          return past(s.endLine, s.endCol);
        })
      : view.selected;
  const current = steps.indexOf(selected);
  const next = steps.find((i) => !past(nodes[i].span.startLine, nodes[i].span.startCol));
  const previous = steps
    .slice()
    .reverse()
    .find((i) => {
      const s = nodes[i].span;
      return i !== selected && past(s.startLine, s.startCol);
    });
  const action = (id, title, label, end = false) =>
    `<button type="button" title="${title}" aria-label="${title}" ${id == null ? 'disabled' : 'data-node="' + id + '"'} ${end ? 'data-end' : ''}>${label}</button>`;
  const html = [];
  // Parents precede their children. Assemble bottom-up without call-stack recursion.
  for (let i = nodes.length - 1; i >= 0; --i) {
    const n = nodes[i],
      s = n.span;
    const invalid = n.status === 'failed' || n.status === 'provisional';
    const done = s && past(s.endLine, s.endCol);
    const state = invalid ? 'issue' : !s ? 'open' : done ? 'done' : i === selected ? 'now' : 'later';
    const mark = { failed: '× ', provisional: '? ', open: '○ ' }[n.status] || (done ? '✓ ' : '');
    const rule = escape((n.symbol ? n.symbol + '  ' : '') + (n.rule || tr('open', '未解決')));
    const assumptions = (n.introduced || [])
      .map((t) => '<span class="nd-context">[' + escape(t) + ']</span>')
      .join('');
    const tag = s ? 'button' : 'div';
    const attrs = s
      ? `type="button" data-node="${i}" title="L${s.startLine} · ${escape(n.label)} · ${escape(n.target)}"`
      : '';
    const branch =
      /^case /.test(n.label) && n.label !== nodes[n.parent]?.label ? escape(n.label) + ' · ' : '';
    html[i] = `<div class="nd-tree">
      <div class="nd-premises">${children[i].map((j) => html[j]).join('')}</div>
      <${tag} ${attrs} class="nd-step ${state}" ${i === selected ? 'aria-current="step"' : ''}>
        <span class="nd-rule">${branch}${mark}${rule}</span>
        ${assumptions ? '<span class="nd-assumptions">'+assumptions+'</span>' : ''}<span class="nd-formula">${escape(n.target)}</span>
      </${tag}></div>`;
  }
  return `<section class="nd">
    <div class="nd-tools">
      <b>${tr('Proof tree', '証明図')} · ${escape(nodes[0].label)}</b>
      <span>${current < 0 ? '–' : current + 1} / ${steps.length}</span>
      ${action(previous, tr('Previous tactic', '前の手へ'), '←')}
      ${action(view.selected < 0 ? null : view.selected, tr('After tactic', '適用後'), tr('After', '適用後'), true)}
      ${action(next, tr('Next tactic', '次の手へ'), '→')}
      <button type="button" data-zoom="-1" aria-label="${tr('Zoom out', '縮小')}">−</button>
      <button type="button" data-zoom="1" aria-label="${tr('Zoom in', '拡大')}">＋</button>
      <button type="button" data-expand aria-pressed="false" aria-label="${tr('Expand tree', '証明図を広げる')}">⛶</button>
    </div>
    <div class="nd-scroll" tabindex="0"><div class="nd-paper">${html[0]}</div></div>
  </section>`;
}

const css = `
.nd{--accent:var(--vscode-textLink-foreground,#006039);--border:var(--vscode-panel-border,#cfdbd5);--soft:var(--vscode-descriptionForeground,#63726d);font:13px/1.4 system-ui;margin:0 0 14px;border-bottom:1px solid var(--border)}
.nd button{color:inherit;background:none;border:0;cursor:pointer;font:inherit;padding:0}
.nd button:disabled{opacity:.35;cursor:default}
.nd-tools{display:flex;align-items:center;gap:3px;padding:5px 0;color:var(--soft)}
.nd-tools b{color:var(--accent);margin-right:auto;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;max-width:45%}
.nd-assumptions{display:flex;gap:.8em;flex-wrap:wrap;justify-content:center;max-width:24em}
.nd-paper > .nd-tree{width:max-content;margin:auto}
.nd-tools button{padding:4px 7px;min-width:25px}
.nd-tools span{font-variant-numeric:tabular-nums}
.nd-scroll{max-height:clamp(165px,33vh,420px);overflow:auto;scrollbar-width:thin;background:radial-gradient(circle,color-mix(in srgb,var(--soft) 14%,transparent) .7px,transparent .9px) 0 0/14px 14px}
.nd-paper{width:max-content;min-width:100%;box-sizing:border-box;padding:16px 12px 20px;font-size:var(--nd-size,15px)}
.nd-tree{display:flex;flex-direction:column;align-items:stretch;min-width:0}
.nd-premises{display:flex;align-items:end;justify-content:center;gap:1.25em}
.nd .nd-step{display:flex;align-items:center;flex-direction:column;padding:0 .25em .3em;color:inherit}
.nd-rule{display:flex;align-items:center;width:100%;font: .74em/1.5 var(--vscode-editor-font-family,ui-monospace,monospace);color:var(--soft);white-space:pre}
.nd-rule:before,.nd-rule:after{content:"";height:1px;background:currentColor;flex:1;margin:0 .48em;min-width:1em}
.nd-formula,.nd-context{font:1.05em/1.35 Georgia,"Cambria Math",serif;max-width:25em;white-space:pre-wrap;overflow-wrap:anywhere;text-align:center}
.nd-context{font-size:.86em;color:var(--accent);font-style:italic}
.nd-formula{display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}
.nd-context{max-height:2.7em;overflow:hidden}
.nd.wide{position:fixed;inset:4vh 3vw;background:var(--vscode-editor-background,#fcfdfc);z-index:1000;border:1px solid var(--border);padding:0 16px;box-shadow:0 0 0 100vmax #12292666;display:flex;flex-direction:column}
.nd.wide .nd-scroll{max-height:none;flex:1;display:grid;align-items:safe center}
.nd.wide .nd-formula,.nd.wide .nd-context{display:block;max-height:none}
.nd-tools{flex-wrap:wrap}
.nd .later{color:var(--soft)}
.nd .done .nd-rule,.nd .now .nd-rule{color:var(--accent)}
.nd .issue,.nd .issue .nd-rule{color:var(--vscode-errorForeground,#b23120)}
.nd .open{color:var(--vscode-editorWarning-foreground,#935500)}
.nd button:hover:enabled,.nd [aria-current]{background:color-mix(in srgb,var(--accent) 10%,transparent)}
.nd [aria-current]{outline:1px solid var(--accent);outline-offset:1px}
.nd [aria-current] .nd-formula{font-weight:600}
`;

// Keep this function self-contained for the VS Code webview.
function mount(root, navigate, prefs, save) {
  const pane = root.querySelector('.nd-scroll');
  if (!pane) return;
  function focus() {
    const el =
      pane.querySelector('[aria-current]') || pane.querySelector('.nd-paper > .nd-tree > .nd-step');
    if (!el) return;
    const rect = el.getBoundingClientRect(),
      box = pane.getBoundingClientRect();
    pane.scrollLeft += rect.left - box.left + (rect.width - box.width) / 2;
    pane.scrollTop += rect.bottom - box.bottom + 20;
  }
  function scale() {
    const wide = !!prefs.wide;
    const expand = root.querySelector('[data-expand]');
    expand.textContent = wide ? '✕' : '⛶';
    expand.setAttribute('aria-pressed', String(wide));
    root.querySelector('.nd').classList.toggle('wide', wide);
    root.style.setProperty('--nd-size', (prefs.size || 15) + 'px');
    if (wide && !root.contains(document.activeElement)) expand.focus({ preventScroll: true });
    focus();
  }
  root.onclick = (e) => {
    const b = e.target.closest('button');
    if (!b) return;
    if (b.hasAttribute('data-node')) navigate(Number(b.dataset.node), b.hasAttribute('data-end'));
    if (b.dataset.zoom || b.hasAttribute('data-expand')) {
      if (b.dataset.zoom)
        prefs.size = Math.max(10, Math.min(26, (prefs.size || 15) + Number(b.dataset.zoom) * 2));
      else prefs.wide = !prefs.wide;
      save(prefs);
      scale();
    }
  };
  root.onkeydown = (e) => {
    if (e.key === 'Escape' && prefs.wide) {
      prefs.wide = false;
      save(prefs);
      scale();
    }
  };
  scale();
}
module.exports = { render, css, mount };
