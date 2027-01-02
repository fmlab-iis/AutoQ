#!/bin/bash
# =============================================================================
# Installs the three tools compared in the paper into benchmarks/CAV27/tools/ (ignored by git):
#   QisMC 1.0.0                    https://doi.org/10.5281/zenodo.22895081
#   symQV, commit c914a34          https://github.com/fabianbauermarquart/symQV
#   AutoQ 2.0, commit 23af539f     https://github.com/fmlab-iis/AutoQ (branch main)
#   dReal 4.21.06.2 (for symQV)    https://github.com/dreal/dreal4
# No root is needed, except once for the system packages named in the check below. AutoQ 2.0
# needs the packages with which this repository is built (install-dependencies.sh).
#
# Usage:  bash CAV27_compare_setup.sh
# A tool that is already installed is skipped; remove its folder in tools/ to reinstall it.
# =============================================================================
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
mkdir -p tools
cd tools
TOOLS="$PWD"
PACKAGES="g++ make curl git libnlopt0 coinor-libclp1 liblapack3 libgmpxx4ldbl"

for c in g++ make curl git dpkg-deb; do
    command -v "$c" > /dev/null || { echo "[!] $c not found. Run: sudo apt-get install $PACKAGES"; exit 1; }
done

fetch() {   # fetch URL FILE SHA256
    curl -fL --retry 3 -o "$2" "$1"
    echo "$3  $2" | sha256sum -c --quiet || { echo "[!] Wrong checksum: $2"; exit 1; }
}

if ! command -v uv > /dev/null; then   # provides Python 3.11 and 3.10
    [ -x uv/uv ] || curl -LsSf https://astral.sh/uv/install.sh | env UV_UNMANAGED_INSTALL="$TOOLS/uv" sh
    export PATH="$TOOLS/uv:$PATH"
fi

if [ ! -f qismc/.installed ]; then
    echo "=== QisMC"
    rm -rf qismc boost_1_81_0
    fetch https://zenodo.org/api/records/22895081/files/QisMC-artifact-v1.0.0.tar.gz/content qismc.tgz \
        c5f0cb89a4be6b2df4326371c01a617a750a2072f002c19b97fafeb5db11be5c
    fetch https://archives.boost.io/release/1.81.0/source/boost_1_81_0.tar.gz boost.tgz \
        205666dea9f6a7cfed87c7a6dfbeb52a2c1b9de55712c9c1a87735d7181452b6
    tar xzf qismc.tgz
    tar xzf boost.tgz boost_1_81_0/boost
    mv QisMC-artifact-v1.0.0 qismc
    rm qismc.tgz boost.tgz
    # Recent g++ versions need <cstdint>, which QisMC does not include. Its source is unchanged.
    printf '#!/bin/sh\nexec g++ -include cstdint "$@"\n' > cxx
    chmod +x cxx
    (cd qismc && BOOST_PATH="$TOOLS/boost_1_81_0" CXX="$TOOLS/cxx" ./init.sh)
    touch qismc/.installed
fi

if [ ! -f dreal/.installed ]; then
    echo "=== dReal"
    rm -rf dreal
    fetch https://github.com/dreal/dreal4/releases/download/4.21.06.2/dreal_4.21.06.2_amd64.deb dreal.deb \
        c1798357bd967bf84b06fdaf7e962e102ff6703b3dee546fdc02862a1ecc09f1
    fetch "https://ppa.launchpadcontent.net/dreal/dreal/ubuntu/pool/main/libi/libibex-dev/libibex-dev_2.7.4.20210826124156.git26eeeaae51b0f1518cbab9751c872b83801dbec8~20.04_amd64.deb" ibex.deb \
        36325592c83d2fa1ece60b8bfea20d0b1ec21d88fd436af24dad6c0a484493b5
    dpkg-deb -x dreal.deb dreal
    dpkg-deb -x ibex.deb dreal
    rm dreal.deb ibex.deb
    missing=$(LD_LIBRARY_PATH="$TOOLS/dreal/opt/libibex/2.7.4/lib" ldd dreal/opt/dreal/4.21.06.2/bin/dreal | grep "not found" || true)
    if [ -n "$missing" ]; then
        echo "$missing"
        echo "[!] dReal needs system libraries. Run: sudo apt-get install $PACKAGES"
        exit 1
    fi
    touch dreal/.installed
fi

if [ ! -f symqv/.installed ]; then
    echo "=== symQV"
    rm -rf symqv
    git clone -q https://github.com/fabianbauermarquart/symQV symqv
    git -C symqv checkout -q c914a34
    uv venv --python 3.10 symqv/.venv
    uv pip install --python symqv/.venv/bin/python numpy==1.23.5 scipy==1.15.3 pyparsing==3.0.9 z3-solver==4.11.2.0 setuptools==79.0.1
    touch symqv/.installed
fi

if [ ! -f autoq2/.installed ]; then
    echo "=== AutoQ 2.0"
    rm -rf autoq2
    git clone -q https://github.com/fmlab-iis/AutoQ autoq2
    git -C autoq2 checkout -q 23af539ff7c284e66fde692dd3a2dfe285212bbe
    make -C autoq2 release
    touch autoq2/.installed
fi

echo "[✓] Installed in $TOOLS. Next: bash CAV27_compare.sh"
