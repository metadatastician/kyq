#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# SPDX-FileCopyrightText: 2026 Jonathan D.A. Jewell
# Install kyq into a throwaway prefix and exercise the installed binary from
# outside the checkout. Nothing is installed system-wide and the user's Cargo
# bin directory is not touched.
# Usage: bash scripts/smoke-prefix-install.sh [PREFIX]
#   PREFIX  directory to install into (default: a new temporary directory,
#           removed on exit). A given PREFIX is kept and must not exist yet.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
if [[ $# -ge 1 ]]; then
  prefix=$1
  [[ ! -e $prefix ]] || { echo "prefix already exists: $prefix" >&2; exit 2; }
  mkdir -p -- "$prefix"
else
  prefix=$(mktemp -d)
  trap 'rm -rf -- "$prefix"' EXIT
fi
work=$(mktemp -d)
trap 'cd /; rm -rf -- "$work"; [[ $# -ge 1 ]] || rm -rf -- "$prefix"' EXIT

cargo install --locked --path "$root" --root "$prefix" --force >/dev/null
kyq="$prefix/bin/kyq"
[[ -x $kyq ]] || { echo "no executable at $kyq" >&2; exit 1; }

fail() { echo "FAIL: $*" >&2; exit 1; }
cd "$work"   # outside the checkout

version=$("$kyq" --version)
[[ $version == "kyq "* ]] || fail "unexpected --version: $version"

"$kyq" --capabilities | grep -q '"' || fail "--capabilities is not JSON-like output"

out=$(printf '{"b":1,"a":2}' | "$kyq" canon --from json -)
[[ $out == '{"a":2,"b":1}' ]] || fail "canon bytes: $out"

# Invalid input must be refused with exit 2 and no stdout.
set +e
printf '{"a":1,"a":2}' | "$kyq" validate --from json - >out.txt 2>err.txt
status=$?
set -e
[[ $status -eq 2 ]] || fail "duplicate key exit status $status, want 2"
[[ ! -s out.txt ]] || fail "invalid input wrote to stdout"
grep -q 'duplicate object key' err.txt || fail "no duplicate-key diagnostic"

# The prefix holds only what was installed there.
[[ -z $(find "$prefix" -type f ! -path "$prefix/bin/kyq" ! -name '.crates*' ! -name '.package-cache*') ]] ||
  fail "unexpected files in the prefix"

echo "isolated-prefix install OK: $version"
