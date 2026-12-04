FROM ubuntu:24.04

RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates curl git python3 zstd build-essential \
    && rm -rf /var/lib/apt/lists/*

RUN curl -fsSL --retry 3 \
      https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst \
      -o /tmp/lean.tar.zst \
    && echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  /tmp/lean.tar.zst" | sha256sum -c - \
    && mkdir /opt/lean \
    && tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean \
    && rm /tmp/lean.tar.zst
ENV PATH="/opt/lean/bin:${PATH}"

RUN git init /opt/lean4export \
    && cd /opt/lean4export \
    && git remote add origin https://github.com/leanprover/lean4export \
    && git fetch --depth 1 origin 15f6055e299ad5b89345e533cc2192f4cc00f659 \
    && git checkout --detach FETCH_HEAD \
    && echo leanprover/lean4:v4.33.1 > lean-toolchain \
    && lake build lean4export

WORKDIR /workspace
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY LICENSE THIRD_PARTY_NOTICES.md ./
COPY theorem/ theorem/
COPY incumbent/ incumbent/
COPY tests/ tests/
COPY .yukon/comparator-riscv.json .yukon/
COPY .yukon/export.py .yukon/export-primitives.txt .yukon/artifact.py .yukon/generate_artifact.py .yukon/tracks.py /opt/
COPY .yukon/RiscvReference.lean.in /opt/

# Fixed sources and trusted setup fixtures only. Editable submissions never enter this image.
RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1" \
    && python3 /opt/generate_artifact.py --track dim-2 --placeholder --output /workspace/.yukon/generated/dim-2/RiscvArtifact.lean \
    && mkdir -p /workspace/.yukon/reference-generated/dim-2 \
    && cp /opt/RiscvReference.lean.in /workspace/.yukon/reference-generated/dim-2/RiscvReference.lean \
    && lake exe cache get Mathlib \
    && lake build +Mathlib:olean +Challenge:olean +ContractTests:olean +RiscvMachineTests:olean +RiscvReference:olean \
    && mkdir -p submissions/dim-2 \
    && chmod -R a+rX /workspace/.lake /workspace/.yukon
RUN for dependency in /workspace/.lake/packages/*; do \
      git config --system --add safe.directory "$dependency"; \
    done
