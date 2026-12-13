import assert from "node:assert/strict";
import { resolve } from "node:path";

// Run with Bun and a Yukon checkout that supports schema v3. Use the v2 manifest
// from the revision before the migration, for example via git show REV:benchmark.json.
const [yukonCheckout, oldManifest] = process.argv.slice(2);
if (!yukonCheckout || !oldManifest) {
  throw new Error("Usage: bun .yukon/test_indexed_manifest.ts <yukon-checkout> <v2-benchmark.json>");
}
const {
  indexedResultIndex,
  parseRepositoryBenchmarkManifest,
  resolveIndexedBenchmarkTrack,
  selectBenchmarkManifest,
} = await import(resolve(yukonCheckout, "src/benchmark/manifest.ts"));

const oldRaw = await Bun.file(oldManifest).json();
const v2 = parseRepositoryBenchmarkManifest(oldRaw);
const v3 = parseRepositoryBenchmarkManifest(await Bun.file(new URL("../benchmark.json", import.meta.url)).json());
assert.equal(v2.schemaVersion, 2);
assert.equal(v3.schemaVersion, 3);
assert.equal(v3.name, v2.name);
assert.equal(v2.tracks.length, 1023);
assert.deepEqual(v3.indexedTracks.index, { min: 2, max: 1024, resultField: "metrics.n" });
console.log(`Parsed schema v3: ${v3.name} (indices 2–1024, result field metrics.n)`);

for (let n = 2; n <= 1024; n++) {
  const trackName = `dim-${n}`;
  const raw = oldRaw.tracks[n - 2];
  assert.equal(raw.name, trackName);
  const old = selectBenchmarkManifest(v2, { trackName });
  const resolved = resolveIndexedBenchmarkTrack(v3, trackName);
  const current = selectBenchmarkManifest(v3, { trackName });
  assert.deepEqual(current, resolved.manifest);
  assert.equal(resolved.index, n);
  assert.equal(resolved.trackKey, trackName);
  assert.deepEqual(current, { ...old, schemaVersion: 3 }, trackName);
  for (const [key, value] of Object.entries(raw)) {
    assert.deepEqual(current[key], key === "name" ? `${v3.name}/${trackName}` : value, `${trackName}: ${key}`);
  }
  assert.equal(indexedResultIndex(v3.indexedTracks, { n }), n);
  if ([2, 400, 1024].includes(n)) {
    console.log(`Resolved ${trackName}: n=${current.paretoPolicies.scoring.n}, ${current.scorePath}`);
  }
}
for (const n of [1, 1025]) {
  try {
    resolveIndexedBenchmarkTrack(v3, `dim-${n}`);
    assert.fail(`Unexpectedly resolved dim-${n}`);
  } catch (error) {
    assert.match(error.message, /expected dim-\$\{index\} with an index from 2 to 1024/);
    console.log(`Rejected dim-${n}: ${error.message}`);
  }
  assert.equal(indexedResultIndex(v3.indexedTracks, { n }), null);
}
console.log("All 1,023 tracks match v2 field-for-field apart from schemaVersion.");
