FROM ubuntu:24.04

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git python3 zstd build-essential \
    && rm -rf /var/lib/apt/lists/*

RUN curl -fsSL --retry 3 \
      https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst \
      -o /tmp/lean.tar.zst \
    && echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /tmp/lean.tar.zst" | sha256sum -c - \
    && mkdir /opt/lean \
    && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
    && rm /tmp/lean.tar.zst
ENV PATH="/opt/lean/bin:${PATH}"

WORKDIR /workspace
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY LICENSE THIRD_PARTY_NOTICES.md ./
COPY theorem/ theorem/
COPY tests/ tests/
COPY .yukon/comparator-riscv.json .yukon/
COPY .yukon/export.py .yukon/export-primitives.txt .yukon/artifact.py .yukon/generate_artifact.py .yukon/tracks.py /opt/
COPY .yukon/RiscvReference.lean.in /opt/

# Fixed sources and trusted setup fixtures only. Editable submissions never enter this image.
RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0" \
    && python3 /opt/generate_artifact.py --placeholder --output /workspace/.yukon/generated/RiscvArtifact.lean \
    && mkdir -p /workspace/.yukon/reference-generated \
    && cp /opt/RiscvReference.lean.in /workspace/.yukon/reference-generated/RiscvReference.lean \
    && lake exe cache get Mathlib \
    && lake build +Mathlib:olean +Challenge:olean +ContractTests:olean +RiscvMachineTests:olean +RiscvReference:olean \
    && mkdir -p submission/dim-2 \
    && chmod -R a+rX /workspace/.lake /workspace/.yukon
RUN for dependency in /workspace/.lake/packages/*; do \
      git config --system --add safe.directory "$dependency"; \
    done
