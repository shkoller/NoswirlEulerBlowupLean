#!/usr/bin/env bash
set -euo pipefail
export MATHLIB_NO_CACHE_ON_UPDATE=1
# Fetch the upstream build cache for exactly the mathlib imports used here.
awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' EulerBlowup/*.lean EulerBlowup/*/*.lean |
  LC_ALL=C sort -u | xargs lake exe cache get
