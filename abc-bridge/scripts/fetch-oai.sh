#!/usr/bin/env bash
# Fetch, at a pinned commit, exactly the files of OpenAI's `openai/math` repository that
# the Lean proofs of `OAI.NumberTheory.ABC.abc` and
# `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` import (their transitive import
# closure inside `OAI`, listed in `oai-files.txt`), into `vendor/openai-math`.
#
# The fetch is shallow and sparse: the full `lean/OAI` tree is about 2.6 GB and 235k files,
# the closure is 586 Lean files. Nothing outside `oai-files.txt` is checked out.
set -euo pipefail

cd "$(dirname "$0")/.."

OAI_REPO="https://github.com/openai/math.git"
OAI_COMMIT="25d68c071b4859f800ddbe07a3d51f37830104d2"
DEST="vendor/openai-math"

if [ -d "$DEST/.git" ]; then
  have="$(git -C "$DEST" rev-parse HEAD 2>/dev/null || true)"
  if [ "$have" = "$OAI_COMMIT" ]; then
    echo "openai/math already checked out at $OAI_COMMIT"
    exit 0
  fi
  echo "error: $DEST exists at '$have', expected $OAI_COMMIT; remove it and rerun" >&2
  exit 1
fi

git init -q "$DEST"
git -C "$DEST" remote add origin "$OAI_REPO"
git -C "$DEST" config core.sparseCheckout true
git -C "$DEST" config core.sparseCheckoutCone false
cp oai-files.txt "$DEST/.git/info/sparse-checkout"
GIT_LFS_SKIP_SMUDGE=1 git -C "$DEST" fetch -q --depth 1 --filter=blob:none origin "$OAI_COMMIT"
GIT_LFS_SKIP_SMUDGE=1 git -C "$DEST" checkout -q FETCH_HEAD

missing=0
while IFS= read -r f; do
  if [ ! -f "$DEST$f" ]; then
    echo "error: missing $f" >&2
    missing=1
  fi
done < oai-files.txt
[ "$missing" -eq 0 ]

echo "openai/math $OAI_COMMIT: $(find "$DEST/lean/OAI" -name '*.lean' | wc -l) Lean files checked out"
