#!/bin/bash
# Run one command (normally a single coqc) under the project's memory caps:
#   - this command: 4 GB RAM, no swap, 10-minute timeout;
#   - all capped commands together: 10 GB (systemd slice euclidrocq.slice),
#     so parallel builds (tools/capped_make.sh, -j) cannot exceed it.
# Use for every coqc in this project (CLAUDE.md, hard rule 1).
eval $(opam env --switch=rocq-euclid --set-switch)
systemctl --user set-property --runtime euclidrocq.slice MemoryMax=10G MemorySwapMax=0 2>/dev/null
exec systemd-run --user --scope -q --slice=euclidrocq.slice \
  -p MemoryMax=4G -p MemorySwapMax=0 timeout 600 "$@"
