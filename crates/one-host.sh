#!/usr/bin/env bash
# one-host.sh RUSTC ARGUMENTS...: rustc, except that `-vV` names the same host on every computer. Only build.sh uses it, for modules that have the same hash everywhere.
if [ "${*:2}" = -vV ]; then "$@" | sed 's/^host: .*/host: x86_64-unknown-linux-gnu/'; exit "${PIPESTATUS[0]}"; fi
exec "$@"
