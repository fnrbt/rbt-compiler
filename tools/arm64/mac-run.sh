#!/usr/bin/env bash
# Build and run on the arm64 Mac (host alias "mac").
#   tools/arm64/mac-run.sh <slot> [command...]
# Syncs this worktree to mac:~/rbt-port/<slot> (one slot per agent/user, so
# parallel runs never share a tree), swaps in the Mac NuGet.Config (local feed
# for Rbt.Unicode.Core: the private feed is not reachable from the Mac), builds
# test-cps under a Mac-wide lock (one build at a time: 16 GB RAM), then runs
# the command (default: the test-cps suite) WITHOUT the lock.
set -euo pipefail
slot="${1:?usage: mac-run.sh <slot> [command...]}"; shift || true
here="$(cd "$(dirname "$0")/../.." && pwd)"
remote="rbt-port/$slot"
ssh mac "mkdir -p ~/$remote"
rsync -a --delete --exclude bin --exclude obj --exclude .git --exclude NuGet.Config "$here/" "mac:$remote/"
ssh mac "cp ~/rbt-port/NuGet.mac.config ~/$remote/NuGet.Config"
build='~/.dotnet/dotnet build test-cps/Test.fsproj -c Release -nologo -clp:ErrorsOnly'
ssh mac "cd ~/$remote && until mkdir ~/rbt-port/.buildlock 2>/dev/null; do find ~/rbt-port/.buildlock -maxdepth 0 -mmin +20 -exec rmdir {} \\; 2>/dev/null; sleep 3; done; trap 'rmdir ~/rbt-port/.buildlock' EXIT; $build"
if [ $# -eq 0 ]; then
  ssh mac "cd ~/$remote && ~/.dotnet/dotnet test-cps/bin/Release/net10.0/Test.dll"
else
  ssh mac "cd ~/$remote && $*"
fi
