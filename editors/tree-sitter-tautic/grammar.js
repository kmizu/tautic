// An editor grammar. Operator precedence is module-specific and belongs to tautic lsp.
module.exports = grammar({
  name: 'tautic',
  extras: $ => [/\s/, $.line_comment, $.block_comment],
  word: $ => $.identifier,
  rules: {
    source_file: $ => repeat($._item),
    _item: $ => choice($.block, $.arguments, $.brackets, $.keyword, $.operator,
      $.type_name, $.identifier, $.string, $.number, $.hole, $.directive, $.punctuation),
    block: $ => seq('{', repeat($._item), '}'),
    arguments: $ => seq('(', repeat($._item), ')'),
    brackets: $ => seq('[', repeat($._item), ']'),
    keyword: _ => choice('object', 'import', 'export', 'enum', 'case', 'def', 'val', 'property', 'axiom', 'inductive', 'partial', 'private', 'mutual', 'trait', 'given', 'using', 'match', 'if', 'else', 'by', 'do', 'yield', 'parallel', 'job', 'own', 'termination_by', 'decreasing_by', 'calc', 'prefix', 'infix', 'alias', 'left', 'right', 'none', 'borrow', 'move', 'using', 'extends', 'type', 'structure', 'verify', 'requires', 'ensures', 'machine', 'foreign', 'state', 'invariant', 'transition', 'init', 'true', 'false', 'and', 'or', 'not'),
    identifier: _ => /[a-z_][a-zA-Z_0-9]*/,
    type_name: _ => /[A-Z][a-zA-Z_0-9]*/,
    number: _ => /[0-9]+[zn]?/,
    directive: _ => /#[a-zA-Z_]+/,
    hole: _ => /\?[a-zA-Z_0-9]*/,
    string: _ => /"([^"\\\n]|\\.)*"/,
    line_comment: _ => token(prec(3, /\/\/[^\n]*/)),
    // An address such as http://example.com does not start a line comment here.
    block_comment: $ => seq(token(prec(3, '/*')), repeat(choice($.block_comment, /[^*/]+/, '*', '/', token.immediate(prec(4, '//')))), '*/'),
    punctuation: _ => /[.,;]/,
    operator: _ => token(prec(-1, /[^\sA-Za-z_0-9"'.,;(){}\[\]]+/))
  }
});
