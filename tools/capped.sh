#!/bin/bash
# Run a command with a 4 GB RAM cap (no swap) and a 10-minute timeout.
# Use for every coqc in this project (see docs/HANDOFF.md §8, memory box).
eval $(opam env --switch=rocq-euclid --set-switch)
exec systemd-run --user --scope -q -p MemoryMax=4G -p MemorySwapMax=0 timeout 600 "$@"
