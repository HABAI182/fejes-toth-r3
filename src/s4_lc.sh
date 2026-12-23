#!/bin/bash
# Fast parallel dev check: type-check the given FejesToth modules concurrently with bare `lean` (no oleans written; imports come from the
# last `lake build`).  Modules in one call must not import each other.  The authoritative check remains `lake build FejesToth`.
R=D:/AutoMath/fejes_toth; cd $R; P="$R/.lake/build/lib/lean"
for d in .lake/packages/*; do P="$P;$R/$d/.lake/build/lib/lean"; done
export LEAN_PATH="$P"; B=$(ls -d ~/.elan/toolchains/*v4.36.0*/bin/lean.exe | head -1); T=$(mktemp -d)
for m in "$@"; do ( s=$(date +%s); f=FejesToth/$m.lean; [ -f "$f" ] || f=$m
 timeout ${LT:-110} "$B" -M4096 -j4 -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 $f > $T/$(basename $m).log 2>&1; c=$?
 echo "== $m exit $c $(( $(date +%s)-s ))s" > $T/$(basename $m).out; head -c ${LCN:-7000} $T/$(basename $m).log >> $T/$(basename $m).out ) & done; wait; cat $T/*.out; rm -r $T
