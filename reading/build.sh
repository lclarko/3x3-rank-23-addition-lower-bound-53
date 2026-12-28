#!/bin/sh
# Build a copy. Tectonic's offline mode uses an already populated cache.
set -eu
umask 077
if [ "$#" != 1 ]; then
    echo "Usage: sh reading/build.sh NEW_DIRECTORY" >&2
    exit 2
fi
case "${TECTONIC_CACHE_DIR:-}" in
    /*) test -d "$TECTONIC_CACHE_DIR" || exit 2 ;;
    *) echo "Set TECTONIC_CACHE_DIR to an absolute path to a populated TeX cache." >&2; exit 2 ;;
esac
base=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
mkdir "$1"
cp "$base/manuscript.tex" "$1/"
cd "$1"
export SOURCE_DATE_EPOCH=1798372800 FORCE_SOURCE_DATE=1 TZ=UTC
export TMPDIR="$PWD" TEMP="$PWD" TMP="$PWD" XDG_CACHE_HOME="$PWD/cache"
if ! tectonic --untrusted --only-cached --keep-logs --keep-intermediates manuscript.tex >build.log 2>&1; then
    cat build.log >&2
    exit 1
fi
test -s manuscript.pdf
if grep -iE 'Overfull|Missing character|undefined references|Citation .* undefined|LaTeX Error' manuscript.log; then
    echo 'Inspect manuscript.log for unresolved typesetting issues.' >&2
    exit 1
fi
echo "Built $PWD/manuscript.pdf"
