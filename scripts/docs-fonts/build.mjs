// Copies the fonts of the documentation site to docs/assets/fonts, so that readers
// do not depend on a font service. Without them the site uses system fonts.
import { cp, mkdir, rm } from "node:fs/promises";

const source = new URL("node_modules/@fontsource-variable/", import.meta.url);
const target = new URL("../../docs/assets/fonts/", import.meta.url);

await rm(target, { recursive: true, force: true });
for (const font of ["inter", "jetbrains-mono", "noto-sans-jp", "noto-sans-kr", "noto-sans-sc"]) {
  await mkdir(new URL(`${font}/`, target), { recursive: true });
  for (const item of ["index.css", "files", "LICENSE"]) {
    await cp(new URL(`${font}/${item}`, source), new URL(`${font}/${item}`, target), { recursive: true });
  }
}
