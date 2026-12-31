#!/usr/bin/env bash
# Run from the directory containing ./census. Merge only complete runs.
set -euo pipefail
if [[ $# -lt 2 || $# -gt 3 || ! $1 =~ ^[1-9][0-9]*$ || ! $2 =~ ^(tilt|edge|med)$ || ! ${3:-1} =~ ^[1-9][0-9]*$ ]]; then
  echo 'Usage: bash run_census.sh m tilt|edge|med [jobs]' >&2
  exit 2
fi
m=$1
type=$2
jobs=${3:-4}
n=$((2*m))
mkdir -p out
dir=$(mktemp -d "out/census.XXXXXXXX")
seq 0 $((n-1)) | xargs -P "$jobs" -I{} sh -c '
  ./census "$1" "$2" "$3" "$4" > "$5/$3.part" 2> "$5/$3.log"
' _ "$m" "$type" {} "$n" "$dir"
for ((i=0; i<n; i++)); do
  test -f "$dir/$i.part" && test -s "$dir/$i.log" || exit 1
done
awk -v m="$m" -v t="$type" -v n="$n" '
  /^m=/ {for(i=1;i<=NF;i++){split($i,a,"="); if(a[1]!="m" && a[1]!="type" && a[1]!="part" && a[2]!="") s[a[1]]+=a[2]}; parts++}
  END{if(parts!=n) exit 1; printf "m=%s type=%s parts=%d total=%d singular=%d nonsingular=%d big=%d dropGen=%d dropPartner=%d dropRank=%d tinyNonzero=%d\n",
      m,t,parts,s["total"],s["singular"],s["nonsingular"],s["big"],s["dropGen"],s["dropPartner"],s["dropRank"],s["tinyNonzero"]}' "$dir"/*.log > "$dir/stats"
LC_ALL=C cat "$dir"/*.part > "$dir/all"
mv "$dir/all" "out/c${m}_${type}.txt"
tee -a summary.log < "$dir/stats"
rm -- "$dir"/*.part "$dir"/*.log "$dir/stats"
rmdir "$dir"
