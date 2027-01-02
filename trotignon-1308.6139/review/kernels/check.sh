#!/bin/bash
set -euo pipefail
tag=$1
case "$tag" in
 nano) cmd=(nanoda_bin proof.json);;
 leche) cmd=(con-leche --verified --jobs=2 --progress=60s proof.ndjson);;
 *) exit 2;;
esac
{ date -u; date +%s; lean --version; printf '%q ' "${cmd[@]}"; echo; sha256sum "$(command -v "${cmd[0]}")" proof.ndjson proof.json; } > "$tag.start"
rc=0
"${cmd[@]}" >"$tag.log" 2>&1 || rc=$?
{ date -u; date +%s; echo "$tag exit=$rc"; sha256sum "$tag.log" proof.ndjson; } > "$tag.done"
cat "$tag.done"
exit "$rc"
