#!/bin/bash
# The heavy replay of the release on the built tree of the released commit (paranoid.yml after each release, this script by hand):
# `lake comparator --config config.json --paranoid`, the statements of the theorem and of its witness against the
# challenge, their axioms, then the export of the solution (the closure of the two theorems) checked by
# leanchecker-paranoid, lean4lean, nanoda, con-leche, con-ron and Lean's kernel.
# Outputs next to this script, in code/replay/:
#   comparator-paranoid.json   the report of lake comparator (--json), every path under the package root written
#                              from it, the home directory as ~
#   comparator-paranoid.txt    the versions, the judgement of each step and of each kernel, the time each kernel
#                              ran (from 2 s samples of the processes of the cgroup), the exports found under TMPDIR
#                              (none with Lean v4.37.0-rc1, which writes them elsewhere), the memory peak, the machine
# Usage: code/replay/replay.sh, from any directory, after `lake build`; run it under a memory cap
#        (con-ron runs one thread per available CPU, at most 16, and its memory grows with them).
set -u
here=$(cd "$(dirname "$0")" && pwd); pkg=$(cd "$here/../.." && pwd); cd "$pkg" || exit 1
out=$here
# config.json names nanoda by its command, nanoda_bin, which lake comparator looks up on PATH; the toolchain ships it
# in its bin directory, which elan does not put on PATH.
PATH="$(lean --print-prefix)/bin:$PATH"
tmp=$(mktemp -d "$pkg/.lake/replay.XXXXXX")
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
kernels='leanchecker-paranoid|lean4lean|nanoda_bin|con-leche|con-ron|leanchecker|leanexport'
( while :; do
    t=$(date +%s)
    for p in $(cat "$cg/cgroup.procs" 2> /dev/null); do
      c=$(cat "/proc/$p/comm" 2> /dev/null) || continue
      a=$(tr '\0' ' ' < "/proc/$p/cmdline" 2> /dev/null | awk '{print $1}'); a=${a##*/}
      [[ $a =~ ^($kernels)$ ]] && echo "$t proc $a"
      [[ $c =~ ^($kernels)$ ]] && [ "$a" != "$c" ] && echo "$t proc $c"
    done
    find "$tmp" -type f -name '*.ndjson' -printf "$t file %s %f\n" 2> /dev/null
    echo "$t mem $(( $(cat "$cg/memory.current") / 1048576 ))"
    sleep 2
  done ) > "$tmp/samples" &
sampler=$!
t0=$(date +%s)
rc=0
TMPDIR=$tmp lake comparator --config config.json --paranoid --json > "$tmp/report.json" 2> "$tmp/stderr" || rc=$?
t1=$(date +%s)
kill "$sampler"; wait "$sampler" 2> /dev/null
jq --arg pkg "$pkg" --arg home "$HOME" 'walk(if type == "string" then gsub($pkg; ".") | gsub($home; "~") else . end)' \
  "$tmp/report.json" > "$out/comparator-paranoid.json" || cp "$tmp/report.json" "$out/comparator-paranoid.json"
{
  echo "lake comparator --config config.json --paranoid --json: exit $rc, $((t1 - t0)) s"
  echo "$(lean --version)"; echo "$(lake --version)"
  echo "machine: $(sed -n 's/^model name\s*: //p' /proc/cpuinfo | head -1), $(nproc) logical CPUs, cgroup CPU limit $(cat "$cg/cpu.max" 2> /dev/null), memory limit $(cat "$cg/memory.max" 2> /dev/null)"
  echo "judgement: $(jq -r '.judgement // "none"' "$tmp/report.json" 2> /dev/null)"
  jq -r '(.report | to_entries[] | select(.value | type == "object" and has("judgement")) | "step \(.key): \(.value.judgement)"),
    (.report.kernel_reports // {} | to_entries[] | "kernel \(.key): \(.value.judgement)")' "$tmp/report.json" 2> /dev/null
  echo "time each process ran (first and last 2 s sample in which it was alive):"
  awk '$2 == "proc" { if (!($3 in a)) a[$3] = $1; b[$3] = $1 } END { for (k in a) printf "  %s: %d s (from %d s to %d s)\n", k, b[k] - a[k] + 2, a[k] - t0, b[k] - t0 + 2 }' t0="$t0" "$tmp/samples" | sort -t'(' -k2 -n
  echo "exports (largest size seen):"
  awk '$2 == "file" { if ($3 > s[$4]) s[$4] = $3 } END { for (f in s) printf "  %s: %d bytes\n", f, s[f] }' "$tmp/samples"
  echo "memory of the cgroup, largest sample: $(awk '$2 == "mem" && $3 > m { m = $3 } END { print m + 0 }' "$tmp/samples") MiB; memory.peak $(( $(cat "$cg/memory.peak" 2> /dev/null || echo 0) / 1048576 )) MiB"
  [ -s "$tmp/stderr" ] && { echo "stderr:"; sed "s#$pkg#.#g; s#$HOME#~#g" "$tmp/stderr"; }
} > "$out/comparator-paranoid.txt"
cat "$out/comparator-paranoid.txt"
rm -r "$tmp"
exit $rc
