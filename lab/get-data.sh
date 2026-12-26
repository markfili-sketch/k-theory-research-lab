#!/bin/sh
# Downloads the four public networks of EXP-009 from SNAP (Stanford) and checks them.
set -eu
cd "$(dirname "$0")"
mkdir -p data
while read -r sum name; do
  curl -sSfL -o "data/$name.txt.gz" "https://snap.stanford.edu/data/$name.txt.gz"
  echo "$sum  data/$name.txt.gz" | sha256sum -c -
  gzip -df "data/$name.txt.gz"
done <<'LIST'
4b47acdb80197b085fe63c819c357ae488131ee904ed93d1b219a68b0f9e245f email-Eu-core
7d3e53626e14b8b09fb3b396bece9d481ad606bd64ceab066349ff57d4ada7fc wiki-Vote
cb3019062be21e55b03f19a73e88edf34693bafb68ae581621cc7a037fa604a9 p2p-Gnutella08
44b7bf7b2238dc1fae8f50146b769b803ed7455e1fd7a598daebce319803397e p2p-Gnutella04
LIST
