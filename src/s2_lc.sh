#!/bin/bash
# Fast dev check: compile given FejesToth modules in parallel with bare `lean` (same options as lakefile.toml).
# Modules in one call must not import each other.  The authoritative check remains `lake build FejesToth`.
R=D:/AutoMath/fejes_toth; cd $R; P="$R/.lake/dev"
for d in .lake/packages/*; do P="$P;$R/$d/.lake/build/lib/lean"; done
export LEAN_PATH="$P"; mkdir -p .lake/dev/FejesToth
B=$(ls -d ~/.elan/toolchains/*v4.36.0*/bin/lean.exe | head -1)
for m in "$@"; do
 ( s=$(date +%s); "$B" -M4096 -j4 -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false -DmaxSynthPendingDepth=3 \
   -o .lake/dev/FejesToth/$m.olean -i .lake/dev/FejesToth/$m.ilean FejesToth/$m.lean > .lake/dev/$m.log 2>&1; c=$?
   echo "== $m exit $c $(( $(date +%s)-s ))s"; head -c ${LCN:-6000} .lake/dev/$m.log ) &
done; wait
