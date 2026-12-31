# Disk notes

Date: 2026-12-31. Taken over from the previous chat after its disk filled up.

## Cleanup

At takeover there was no `.lake` build folder, `node_modules`, `.venv` cache,
`.tmp*` folder or `.cache` folder in this checkout. The Lean target was built
locally for the check (`lean/.lake`, about 7.5 GiB); that `.lake` folder was
deleted again before finishing. No source, `report/` file or
`state/ledger.jsonl` was deleted. Free space on `/workspace` after cleanup is
13 GiB.

## Top five space users

Command: `du -sh * .[!.]* | sort -h | tail -20` (after the final `.lake`
deletion).

| Rank | Path | Size |
|---:|---|---:|
| 1 | `report/` | 120K |
| 2 | `hive_mind/` | 84K |
| 3 | `.github/` | 80K |
| 4 | `docs/` | 76K |
| 5 | `lean/` | 72K |

Next users: `tools/` 68K, `relay/` 36K, `state/` 24K, `sources.md` 20K,
`gap-map.md` 8K, and small root files.
