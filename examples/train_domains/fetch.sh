#!/bin/sh
# Extract only the pinned archive. Never install a package or run its scripts.
set -eu
dest=${1:?usage: fetch.sh ARCHIVE_DIR [OFFLINE_DEB_DIR]}
mkdir -p "$dest"
work=$(mktemp -d "${TMPDIR:-/tmp}/oxidise-corpus.XXXXXXXX")
trap 'rm -f "$work/package.deb" "$work/data.tar" "$work/library.a"; rmdir "$work"' EXIT
while read -r split label project uri sum member; do
    if [ -n "${2:-}" ]; then
        base=${uri##*/}
        cp "$2/${base%%_*}.deb" "$work/package.deb"
    else
        curl --fail --silent --show-error --location --retry 2 \
            "https://deb.debian.org/debian/$uri" -o "$work/package.deb" </dev/null
    fi
    actual=$(shasum -a 256 < "$work/package.deb")
    if [ "${actual%% *}" != "$sum" ]; then
        echo "Package checksum mismatch for $project" >&2
        exit 1
    fi
    bsdtar -xOf "$work/package.deb" 'data.tar.*' > "$work/data.tar"
    bsdtar -xOf "$work/data.tar" "$member" > "$work/library.a"
    test -s "$work/library.a"
    cp "$work/library.a" "$dest/$project.a"
done < "$(dirname "$0")/sources.tsv"
