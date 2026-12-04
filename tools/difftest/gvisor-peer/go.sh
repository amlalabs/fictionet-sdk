#!/usr/bin/env bash
# Runs the go command on this module with every cache under
# $GVISOR_PEER_CACHE (default: the workspace's target/), never in
# ~/.cache or ~/go.
#
#   ./go.sh build -o ../../target/gvisor-peer/gvisor-peer .
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cache="${GVISOR_PEER_CACHE:-$(cd "$here/../.." && pwd)/target}"
export GOCACHE="$cache/go-cache"
export GOMODCACHE="$cache/go-mod"
export GOPATH="$cache/go-path"
export GOFLAGS=-modcacherw
export GOTOOLCHAIN=local
cd "$here"
exec go "$@"
