const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const tm = require('vscode-textmate');
const onig = require('vscode-oniguruma');
const { Parser, Language, Query } = require('web-tree-sitter');

async function test() {
  await onig.loadWASM(fs.readFileSync(require.resolve('vscode-oniguruma/release/onig.wasm')));
  const registry = new tm.Registry({
    onigLib: Promise.resolve({
      createOnigScanner: patterns => new onig.OnigScanner(patterns),
      createOnigString: s => new onig.OnigString(s)
    }),
    loadGrammar: async () => require('./tautic.tmLanguage.json')
  });
  const tmGrammar = await registry.loadGrammar('source.tautic');
  const sample = 'def abs(n: BigInt): BigInt = { if (n < 0) 0 - n else n } // done';
  const scopes = tmGrammar.tokenizeLine(sample).tokens.flatMap(t => t.scopes);
  for (const name of ['entity.name.function','entity.name.type','keyword.control','constant.numeric','comment.line.double-slash'])
    assert(scopes.includes(name + '.tautic'), name);
  await Parser.init();
  const lang = await Language.load(path.resolve(__dirname, '../../target/tautic.wasm'));
  const parser = new Parser();
  parser.setLanguage(lang);
  const query = name => new Query(lang, fs.readFileSync(path.join(__dirname, '../zed/languages/tautic/',name+'.scm'),'utf8'));
  const highlight = query('highlights');
  for (const [word, keyword] of [['object', true], ['module', false], ['objectName', false]]) {
    const token = tmGrammar.tokenizeLine(word).tokens[0];
    assert.equal(token.scopes.includes('keyword.control.tautic'), keyword, word);
    const tree = parser.parse(word);
    assert.equal(highlight.captures(tree.rootNode).some(c => c.name === 'keyword'), keyword, word);
    tree.delete();
  }
  const runs = query('runnables');
  const main = parser.parse('object Demo { def main = { 1 } def other = { main } } // def main');
  assert.deepEqual(runs.captures(main.rootNode).filter(c => c.name === 'run').map(c => c.node.text), ['main']);
  main.delete();
  query('indents');
  query('brackets');
  const tags = highlight.captures(parser.parse(sample).rootNode).map(c => c.name);
  for (const tag of ['keyword','type','number','comment']) assert(tags.includes(tag),tag);
  for (const dir of ['examples', 'stdlib']) {
    const root = path.resolve(__dirname, '../..', dir);
    const files = fs.readdirSync(root, { recursive: true }).filter(f => f.endsWith('.taut'));
    assert(files.length);
    for (const file of files) {
      const tree = parser.parse(fs.readFileSync(path.join(root, file), 'utf8'));
      assert(!tree.rootNode.hasError, file);
      tree.delete();
    }
    console.log(dir, files.length);
  }
  console.log('TextMate and Zed Wasm grammar checks passed');
}
test().catch(e => { console.error(e); process.exitCode=1; });
