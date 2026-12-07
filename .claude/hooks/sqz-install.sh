#!/bin/sh
# SessionStart: install the pinned sqz in cloud sessions, in the background so the session
# starts at once. Until it finishes, sqz-post.sh leaves output unchanged. Local machines
# are left alone: install there with the same cargo command if wanted.
# cargo checks the crate's checksum against the crates.io index; --locked pins its deps.
[ "$CLAUDE_CODE_REMOTE" = "true" ] || exit 0
version=2.2.0
sqz --version 2>/dev/null | grep -q "$version" && exit 0
command -v cargo >/dev/null 2>&1 || exit 0
cd "$HOME" || exit 0
log="${TMPDIR:-/tmp}/sqz-install.log"
if command -v setsid >/dev/null 2>&1; then
  setsid -f cargo install sqz-cli --version "$version" --locked --quiet >"$log" 2>&1 </dev/null
else
  nohup cargo install sqz-cli --version "$version" --locked --quiet >"$log" 2>&1 </dev/null &
fi
exit 0
