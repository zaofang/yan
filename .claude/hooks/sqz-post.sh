#!/bin/sh
# PostToolUse (Bash): shrink a successful test, build or CI-log command's output with sqz.
# Claude Code runs PostToolUse only when a command exits 0, so failing output is never
# changed. Pipes and ';' are skipped: there an exit 0 does not mean every part passed.
# Fails open: without sqz or jq, or if sqz errors, the output stays as it is.
command -v sqz >/dev/null 2>&1 || exit 0
command -v jq >/dev/null 2>&1 || exit 0
input=$(cat)
cmd=$(printf '%s' "$input" | jq -r '.tool_input.command // empty' 2>/dev/null) || exit 0
nl='
'
case "$cmd" in
  *'|'* | *';'* | *"$nl"* | *'`'* | *'$('*) exit 0 ;;
esac
case "$cmd" in
  'cargo build'* | 'cargo check'* | 'cargo clippy'* | 'cargo test'* | 'cargo nextest'* | \
  'cargo doc'* | 'cargo fmt'* | 'pytest'* | 'uv run pytest'* | 'uv run python -m pytest'* | \
  'uv run ruff'* | 'uv run mypy'* | 'gh run view '* | 'git status'* | 'git log'*) ;;
  *) exit 0 ;;
esac
out=$(printf '%s' "$input" | SQZ_NO_DEDUP=1 sqz hook claude-post 2>/dev/null) || exit 0
[ -n "$out" ] && printf '%s\n' "$out"
exit 0
