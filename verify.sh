#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 checks.py
lake exe cache get
lake --wfail build
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for target in Check Audit ProofPath; do
    echo "Running $target.lean"
    if ! lake env lean -DwarningAsError=true "$target.lean" >"$tmp/$target" 2>&1; then
        cat "$tmp/$target" >&2
        exit 1
    fi
done
tail -n 1 "$tmp/Audit"
echo "Replaying project modules"
if ! lake env leanchecker -v Saddle >"$tmp/kernel" 2>&1; then
    cat "$tmp/kernel" >&2
    exit 1
fi
python3 checks.py "$tmp/kernel" "$tmp/ProofPath"
