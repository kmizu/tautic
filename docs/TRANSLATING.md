# Translating the documentation

The English pages in `docs/` are the source. Each language has a directory such as `docs/fr/`, and [languages.json](languages.json) lists the languages. `TUTORIAL.md` and `GETTING_STARTED.md` are required in every language. A page without a translation is shown in English on the documentation site.

Hold off on translating `LANGUAGE.md` into further languages until the syntax settles (step 7 of the roadmap).

## When an English page changes

CI warns when a translation is older than its English page and names the sections that changed. The site shows readers the same warning. A pull request can still be merged, so a change to the English text does not have to wait for every language.

To update a translation:

```bash
# What changed in English since this page was translated?
python3 scripts/check_translations.py --diff docs/fr/TUTORIAL.md

# After updating the translation, record it as matching the English page
python3 scripts/check_translations.py --accept docs/fr/TUTORIAL.md
```

`--accept` stores a hash of each English section in `docs/fr/translations.json`. Run it only after comparing the text, because the checker cannot judge the wording. Before a release, `python3 scripts/check_translations.py --strict` fails if any page is out of date.

## What the checker enforces

- Program blocks match the English page. Only comments may be translated.
- Shell blocks are copied from the English page. A page may add PowerShell versions.
- Links resolve. Link to `../CONTRACTS.md` while a page has no translation, and to `CONTRACTS.md` once it does.
- Every language defines the same interface text in `docs/assets/i18n/`.

## Adding a language

1. Add its code and its own name to `docs/languages.json`.
2. Translate `docs/assets/i18n/en.json`. Put the titles and descriptions of translated pages under `chapters`.
3. Translate the two required pages, then run `--accept` on them.
4. Add a column to the terms below and a link to the top of both READMEs.

## Previewing the site

```bash
npm ci --prefix scripts/docs-fonts --ignore-scripts
npm run build --prefix scripts/docs-fonts
python3 scripts/site_version.py
python3 -m http.server --directory docs
```

The first two commands copy the web fonts to `docs/assets/fonts/`, which is not committed. Without them the page falls back to system fonts. The third writes the version in `build.sbt` to `docs/version.json`, which the header shows and which is not committed either. A language that needs its own font is listed in `loadFont` in `docs/assets/site.js` and in `docs/assets/site.css`.

## Style

- Write what a programmer would say in that language. Rewrite a sentence rather than follow English word order.
- Keep keywords, error codes, commands, file names and program output as they are.
- Address the reader the same way throughout: `Sie` in German, `vous` in French, `tú` in Spanish, `você` in Portuguese.
- In Chinese and Korean, avoid bold text that ends in a bracket or code directly before a letter. GitHub does not render it.

## Terms

| English | 日本語 | 简体中文 | 한국어 | Español | Français | Deutsch | Português |
| --- | --- | --- | --- | --- | --- | --- | --- |
| property | 性質 | 性质 | 성질 | propiedad | propriété | Eigenschaft | propriedade |
| proof | 証明 | 证明 | 증명 | demostración | preuve | Beweis | prova |
| trusted kernel | 信頼カーネル | 可信内核 | 신뢰 커널 | núcleo de confianza | noyau de confiance | vertrauenswürdiger Kernel | núcleo confiável |
| axiom | 公理 | 公理 | 공리 | axioma | axiome | Axiom | axioma |
| contract | 契約 | 契约 | 계약 | contrato | contrat | Vertrag | contrato |
| precondition | 事前条件 | 前置条件 | 사전 조건 | precondición | précondition | Vorbedingung | precondição |
| postcondition | 事後条件 | 后置条件 | 사후 조건 | postcondición | postcondition | Nachbedingung | pós-condição |
| invariant | 不変条件 | 不变量 | 불변 조건 | invariante | invariant | Invariante | invariante |
| state machine | 状態機械 | 状态机 | 상태 기계 | máquina de estados | machine à états | Zustandsautomat | máquina de estados |
| counterexample | 反例 | 反例 | 반례 | contraejemplo | contre-exemple | Gegenbeispiel | contraexemplo |
| tactic | タクティク | 策略 | 전술 | táctica | tactique | Taktik | tática |
| goal | ゴール | 目标 | 목표 | objetivo | but | Ziel | objetivo |
| hole (`?todo`) | ホール | 洞 | 구멍 | hueco | trou | Lücke | lacuna |
| refinement type | 篩型 | 精化类型 | 정제 타입 | tipo de refinamiento | type raffiné | Verfeinerungstyp | tipo de refinamento |
| extraction | 抽出 | 提取 | 추출 | extracción | extraction | Extraktion | extração |
| erase | 消去する | 擦除 | 지우다 | borrar | effacer | entfernen | apagar |
