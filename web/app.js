import { basicSetup } from 'codemirror';
import { EditorView, keymap } from '@codemirror/view';
import { EditorState } from '@codemirror/state';
import { indentWithTab } from '@codemirror/commands';
import { StreamLanguage, HighlightStyle, syntaxHighlighting } from '@codemirror/language';
import { tags } from '@lezer/highlight';
import { setDiagnostics } from '@codemirror/lint';
import { inputs } from './inputs.mjs';

const $ = (id) => document.getElementById(id);
const add = (parent, tag, text, cls = '') => {
  const node = document.createElement(tag);
  node.textContent = text;
  node.className = cls;
  return parent.appendChild(node);
};
const syntax = StreamLanguage.define({
  token(s) {
    if (s.eatSpace()) return null;
    if (s.match('//')) {
      s.skipToEnd();
      return 'comment';
    }
    if (s.match(/^s?"(?:\\.|[^"\\])*"?/)) return 'string';
    if (s.match(/^\d[\d_]*z?/)) return 'number';
    if (
      s.match(
        /^(?:object|import|def|val|enum|case|class|property|theorem|requires|ensures|by|if|else|match|do|yield|parallel|prefix|infix|and|or|not)\b/,
      )
    )
      return 'keyword';
    if (
      s.match(
        /^(?:refl|reflexivity|intro|exact|auto|simp|omega|trivial|apply|induction|unfold|rewrite|decide|assumption|cases)\b/,
      )
    )
      return 'special';
    if (s.match(/^[A-Z]\w*/)) return 'typeName';
    if (s.match(/^\w+/)) return 'variableName';
    s.next();
    return null;
  },
  tokenTable: { special: tags.macroName },
});
const colors = HighlightStyle.define([
  { tag: tags.keyword, color: '#6632be', fontWeight: '600' },
  { tag: tags.typeName, color: '#005aa9' },
  { tag: tags.macroName, color: '#007861', fontWeight: '600' },
  { tag: tags.comment, color: '#65748a' },
  { tag: tags.number, color: '#b34709' },
  { tag: tags.string, color: '#01735b' },
]);
let worker,
  sources,
  file,
  revision = 0,
  timer,
  report,
  running = false,
  ready = false;
let checking = false,
  queued = null;
const buffers = Object.create(null);
const environments = new Map();
const cursor = () => editor.state.selection.main.head;
const doc = () => editor.state.doc;
const content = () => doc().toString();
const extensions = [
  basicSetup,
  syntax,
  syntaxHighlighting(colors),
  EditorView.contentAttributes.of({ 'aria-label': 'Tautic ソース' }),
  keymap.of([
    indentWithTab,
    {
      key: 'Mod-Enter',
      run: () => {
        execute('run');
        return true;
      },
    },
  ]),
  EditorView.updateListener.of((update) => {
    if (update.docChanged) {
      buffers[file] = content();
      try {
        if (file.startsWith('local/')) {
          $('saved').textContent = 'このタブ内のみ';
        } else {
          localStorage.setItem('tautic:' + file, content());
          $('saved').textContent = 'このブラウザに保存済み';
        }
      } catch {
        $('saved').textContent = '保存できません';
      }
      schedule();
    }
    if (update.selectionSet || update.docChanged) inspect();
  }),
];
const editor = new EditorView({ parent: $('editor'), extensions });
function selectFile(name, reset = false) {
  if (file) {
    environments.set(file, { args: $('args').value, files: $('files').value, stdin: $('stdin').value });
  }
  if (reset) environments.delete(name);
  const env = environments.get(name) ?? inputs(name);
  for (const key of ['args', 'files', 'stdin']) $(key).value = env[key];
  file = name;
  $('examples').value = name;
  let source = buffers[name] ?? sources[name];
  try {
    if (reset) {
      source = sources[name];
      delete buffers[name];
      localStorage.removeItem('tautic:' + name);
    } else if (!name.startsWith('local/') && !(name in buffers))
      source = localStorage.getItem('tautic:' + name) ?? source;
  } catch {}
  if (source !== sources[name]) buffers[name] = source;
  $('saved').textContent = '';
  editor.setState(EditorState.create({ doc: source, extensions }));
  schedule(true);
}
function status(text, state = '') {
  $('status').textContent = text;
  $('status').dataset.state = state;
}
function controls() {
  const blocked = running || !report?.axiomFree || report.holes.length > 0;
  $('run').disabled = $('binary').disabled = blocked;
  $('stop').disabled = !worker || !(running || checking);
}
function schedule(open = false) {
  clearTimeout(timer);
  queued = null;
  const id = ++revision;
  report = null;
  running = false;
  for (const key of ['steps', 'goals', 'diagnostics', 'counter', 'metrics', 'out'])
    $(key).replaceChildren();
  controls();
  status('検査中…');
  timer = setTimeout(
    () => {
      if (!ready) return;
      const request = { type: 'check', id, file, source: content(), buffers, open };
      if (checking) queued = request;
      else {
        checking = true;
        controls();
        worker.postMessage(request);
      }
    },
    open ? 0 : 400,
  );
  inspect();
}
function offset(line, col) {
  const l = doc().line(Math.min(doc().lines, line));
  return Math.min(l.to, l.from + col - 1);
}
const start = (s) => offset(s.startLine, s.startCol);
const end = (s) => offset(s.endLine, s.endCol);
const range = (s) => ({ from: start(s), to: end(s) });
const steps = () =>
  [...(report?.steps || []), ...(report?.holes || [])]
    .filter((s) => s.file === file)
    .sort((a, b) => start(a) - start(b))
    .filter((s, i, xs) => !i || start(xs[i - 1]) !== start(s));
const active = () => steps().findIndex((s) => start(s) <= cursor() && cursor() < end(s));
function go(s) {
  if (!s) return;
  editor.dispatch({ selection: { anchor: start(s) }, scrollIntoView: true });
  editor.focus();
}
function inspect() {
  const pos = cursor(),
    line = doc().lineAt(pos),
    col = pos - line.from;
  $('position').textContent = 'Ln ' + line.number + '   Col ' + (col + 1);
  const all = steps(),
    index = active();
  $('counter').textContent = (index < 0 ? '–' : index + 1) + ' / ' + all.length;
  $('prev').disabled = !all.some((s) => start(s) < pos);
  $('next').disabled = !all.some((s) => start(s) > pos);
  Array.from($('steps').children).forEach((btn, i) => {
    btn.classList.toggle('current', i === index);
    if (i === index) $('steps').scrollLeft = btn.offsetLeft - $('steps').offsetLeft - 24;
  });
  if (report) worker.postMessage({ type: 'info', id: revision, pos, line: line.number - 1, col });
}
function goals(view) {
  const pane = $('goals');
  pane.replaceChildren();
  if (!view?.goals) {
    add(
      pane,
      'p',
      view?.diagnostic ||
        (steps().length
          ? '証明ステップを選ぶと、仮定と目標が表示されます。'
          : '証明ブロックや未解決の穴にカーソルを置いてください。'),
    );
    return;
  }
  const phase = {
    'Before tactic': '適用前',
    'After tactic': '適用後',
    'Initial goal': '初期目標',
    'Failed tactic': '適用失敗',
    Hole: '未解決の穴',
  };
  add(
    pane,
    'h3',
    (phase[view.phase] || view.phase) +
      '   ·   ' +
      view.goals.length +
      ' 目標' +
      (view.remaining != null ? '  →  残り ' + view.remaining : '') +
      (view.provisional ? '（暫定）' : ''),
  );
  if (!view.goals.length) add(pane, 'p', '✓ すべての目標を解決');
  for (const g of view.goals) {
    add(pane, 'strong', g.label);
    for (const h of g.hypotheses) add(pane, 'pre', h.name + ' : ' + h.type);
    add(pane, 'pre', '⊢ ' + g.target, 'target');
    if (g.target !== g.normalizedTarget) {
      const d = add(pane, 'details', '');
      d.open = true;
      add(d, 'summary', '簡約後');
      add(d, 'pre', g.normalizedTarget);
    }
  }
  if (view.diagnostic) add(pane, 'pre', view.diagnostic, 'error');
  const step = steps()[active()];
  if (step && view.remaining != null) {
    const after = add(pane, 'button', '適用後を見る →', 'tip');
    after.onclick = () => editor.dispatch({ selection: { anchor: end(step) }, scrollIntoView: true });
  }
  if (step && view.suggestions.length) {
    add(pane, 'h3', view.phase === 'Hole' ? '穴を埋める' : 'タクティクを置き換える');
    for (const tip of view.suggestions) {
      const b = add(pane, 'button', tip.tactic, 'tip');
      b.title = tip.rationale;
      const insert = report.steps.includes(step) ? tip.tactic : 'by { ' + tip.tactic + ' }';
      b.onclick = () =>
        editor.dispatch({ changes: { ...range(step), insert }, selection: { anchor: start(step) } });
    }
  }
}
function checked(result, open) {
  report = result;
  controls();
  const err = result.error;
  const issues = err
    ? [err]
    : (result.holes || []).map((span) => ({ span, message: '未解決の穴', code: '?' }));
  const diagnostics = [];
  for (const { span, code, message, hint } of issues) {
    const text =
      code +
      '  ' +
      span.file +
      '  ' +
      span.startLine +
      ':' +
      span.startCol +
      '  ' +
      message +
      (hint ? '\n' + hint : '');
    const b = add($('diagnostics'), 'button', text, 'error');
    if (span.file === file && span.startLine > 0) {
      b.onclick = () => go(span);
      diagnostics.push({ ...range(span), severity: 'error', message: text });
    }
  }
  editor.dispatch(setDiagnostics(editor.state, diagnostics));
  status(
    issues.length ? '要修正' : result.axiomFree ? '✓ 検証済み' : '公理あり',
    issues.length || !result.axiomFree ? 'bad' : 'ok',
  );
  for (const s of steps())
    add($('steps'), 'button', doc().sliceString(start(s), end(s))).onclick = () => go(s);
  $('out').textContent =
    directives() ||
    (issues.length
      ? ''
      : !result.axiomFree
        ? '公理や sorry が残っているため実行できません。'
        : '実行すると main の結果がここに表示されます。');
  if (open && steps().length)
    editor.dispatch({ selection: { anchor: start(steps()[0]) }, scrollIntoView: true });
  inspect();
}
function directives() {
  return (report?.directives || []).map((d) => '#' + d.directive + '  ' + d.output).join('\n');
}
function download(name, data) {
  const url = URL.createObjectURL(new Blob([data]));
  const a = document.createElement('a');
  a.href = url;
  a.download = name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(url), 1000);
}
function execute(type) {
  if ($('run').disabled) return;
  try {
    const files = type === 'run' ? JSON.parse($('files').value) : {};
    if (
      !files ||
      Array.isArray(files) ||
      typeof files !== 'object' ||
      Object.values(files).some((x) => typeof x !== 'string')
    )
      throw new Error('仮想ファイルにはファイル名とテキストの組を指定してください。');
    worker.postMessage({
      type,
      id: revision,
      files,
      stdin: $('stdin').value.split('\n'),
      args: $('args').value.trim().split(/\s+/).filter(Boolean),
    });
    running = true;
    controls();
    $('out').textContent = 'コンパイル中…';
  } catch (e) {
    $('out').textContent = e.message;
  }
}
function boot(paused = false) {
  const whenBooted = revision;
  worker?.terminate();
  ready = false;
  checking = false;
  queued = null;
  worker = new Worker('./worker.mjs', { type: 'module' });
  worker.onerror = (event) => {
    ready = false;
    running = false;
    checking = false;
    report = null;
    controls();
    $('stop').disabled = false;
    status('読み込み失敗', 'bad');
    $('out').textContent = event.message;
  };
  worker.onmessage = ({ data: m }) => {
    if (m.ready) {
      ready = true;
      if (!paused || revision !== whenBooted) schedule(true);
      else {
        paused = false;
        status('停止中');
        $('out').textContent = '停止しました。編集すると検査を再開します。';
        controls();
      }
      return;
    }
    if (m.type === 'check') {
      checking = false;
      if (queued && queued.id === revision) {
        checking = true;
        worker.postMessage(queued);
      }
      queued = null;
    }
    if (m.id !== revision) return;
    if (m.error) {
      running = false;
      controls();
      if (m.type === 'check') status('検査失敗', 'bad');
      $('out').textContent = m.error;
    } else if (m.type === 'check') checked(m.report, m.open);
    else if (m.type === 'info') {
      if (m.pos === cursor()) goals(m.view);
    } else {
      running = false;
      controls();
      if (m.bytes) {
        download(
          file
            .split('/')
            .pop()
            .replace(/\.taut$/, '.wasm'),
          m.bytes,
        );
        $('out').textContent = 'Wasm を保存しました。';
        const a = add($('out'), 'a', '実行用 ES モジュールも保存');
        a.href = './wasm.mjs';
        a.download = file
          .split('/')
          .pop()
          .replace(/\.taut$/, '.mjs');
      } else {
        $('metrics').textContent = m.size.toLocaleString() + ' bytes';
        $('out').textContent =
          [directives(), m.output, m.output && m.value ? '戻り値  ' + m.value : m.value]
            .filter(Boolean)
            .join('\n') ||
          (m.main ? '実行完了' : 'main がありません。def main または #eval を追加してください。');
        $('files').value = JSON.stringify(m.files);
      }
    }
  };
  worker.postMessage({ type: 'init', files: sources });
}
$('open').onclick = () => $('local').click();
$('local').onchange = async (event) => {
  const items = [...event.target.files].filter((f) => f.name.endsWith('.taut'));
  if (!items.length) return;
  let group = $('user-files');
  if (!group) {
    group = add($('examples'), 'optgroup', '');
    group.id = 'user-files';
    group.label = '開いたファイル';
  }
  for (const item of items) {
    const path = 'local/' + item.name;
    if (!(path in sources)) add(group, 'option', item.name).value = path;
    sources[path] = await item.text();
    buffers[path] = sources[path];
  }
  event.target.value = '';
  selectFile('local/' + items[0].name);
};
$('run').onclick = () => execute('run');
$('binary').onclick = () => execute('download');
$('save').onclick = () => download(file.split('/').pop(), content());
$('reset').onclick = () => selectFile(file, true);
$('examples').onchange = (e) => selectFile(e.target.value);
$('prev').onclick = () =>
  go(
    steps()
      .reverse()
      .find((s) => start(s) < cursor()),
  );
$('next').onclick = () => go(steps().find((s) => start(s) > cursor()));
$('stop').onclick = () => {
  clearTimeout(timer);
  revision++;
  report = null;
  running = false;
  controls();
  status('再起動中…');
  boot(true);
};
async function init() {
  sources = await (await fetch('./sources.json')).json();
  for (const [label, dir] of [
    ['はじめに', ''],
    ['サンプル', 'examples'],
    ['標準ライブラリ', 'stdlib'],
  ]) {
    const group = add($('examples'), 'optgroup', '');
    group.label = label;
    for (const path of Object.keys(sources).filter((n) =>
      dir ? n.startsWith(dir + '/') : !n.includes('/'),
    ))
      add(group, 'option', path.split('/').pop()).value = path;
  }
  for (const key of ['examples', 'open', 'save', 'reset']) $(key).disabled = false;
  selectFile('Welcome.taut');
  boot();
}
init().catch((e) => {
  status('起動失敗', 'bad');
  $('out').textContent = e.message;
});
