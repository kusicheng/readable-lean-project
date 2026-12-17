// Run against the same JS that ships in the VSIX, with the real local compiler.
'use strict';
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const [modulePath, compiler, work] = process.argv.slice(2).map(p => path.resolve(p));
const { compile } = require(modulePath);

async function main() {
    fs.mkdirSync(work, { recursive: true });
    const input = path.join(work, 'Example & sum.lean');
    fs.copyFileSync(path.join(__dirname, '../../proofs/Development.lean'), input);
    assert.throws(() => compile('./untrusted', 'explain', input), /absolute/);
    const result = await compile(compiler, 'paper', input, undefined, true);
    assert.equal(result.status, 'complete');
    assert.equal(fs.readFileSync(result.pdf).subarray(0, 5).toString(), '%PDF-');
    assert.match(fs.readFileSync(result.tex, 'utf8'), /\\begin\{proof\}/);
    fs.copyFileSync(path.join(__dirname, '../fixtures/EqualityDecisions.lean'), input);
    assert.equal((await compile(compiler, 'explain', input)).status, 'partial');
    fs.writeFileSync(input, 'theorem bad : False := True.intro\n');
    await assert.rejects(compile(compiler, 'explain', input), /Lean could not export/);
    console.log('VS Code launcher passed PDF, partial narration and invalid-file checks.');
}
main().catch(error => { console.error(error); process.exitCode = 1; });
