#!/bin/bash
# Serialised (flock), parallel, memory-capped build; extra args go to make
# (e.g. `tools/capped_make.sh model`, `tools/capped_make.sh src/Foo.vos`).
# make itself is not capped (it only schedules); every coqc it runs goes
# through tools/capped.sh, so each file gets 4 GB / 10 min and all of them
# together at most 10 GB.  Parallelism: JOBS (default 4).
cd "$(dirname "$0")/.." || exit 1
eval $(opam env --switch=rocq-euclid --set-switch)
exec flock /tmp/euclidrocq-make.lock \
  make -j"${JOBS:-4}" COQC="$PWD/tools/capped.sh coqc" "$@"
