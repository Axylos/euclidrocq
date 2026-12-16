#!/bin/bash
# Serialised (flock) and memory-capped full build; extra args go to make
# (e.g. `tools/capped_make.sh model`).  Use when agents share the tree.
cd "$(dirname "$0")/.." && exec flock /tmp/euclidrocq-make.lock tools/capped.sh make "$@"
