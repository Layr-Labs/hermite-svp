FROM ubuntu:24.04
LABEL org.opencontainers.image.source="https://github.com/Layr-Labs/hermite-svp"

# A mirror can rotate packages between update and install. Refresh both on retry.
RUN for delay in 0 10 30; do \
        sleep "$delay"; rm -rf /var/lib/apt/lists/*; \
        if apt-get -o APT::Update::Error-Mode=any update && \
           apt-get install -y --no-install-recommends ca-certificates curl git python3 zstd build-essential; then \
            rm -rf /var/lib/apt/lists/*; exit 0; \
        fi; \
    done; exit 1

# The host verifies this same archive independently before extracting Comparator.
RUN curl -fsSL --retry 4 --retry-all-errors --connect-timeout 30 \
      https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst \
      -o /opt/lean.tar.zst \
    && echo "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /opt/lean.tar.zst" | sha256sum -c - \
    && mkdir /opt/lean \
    && tar --zstd -xf /opt/lean.tar.zst --strip-components=1 -C /opt/lean
ENV PATH="/opt/lean/bin:${PATH}"

WORKDIR /workspace
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY LICENSE THIRD_PARTY_NOTICES.md ./
COPY theorem/ theorem/
COPY tests/ tests/
COPY .yukon/comparator-riscv.json .yukon/
COPY .yukon/export.py .yukon/export-primitives.txt .yukon/artifact.py .yukon/generate_artifact.py .yukon/tracks.py /opt/
COPY .yukon/RiscvReference.lean.in /opt/

# Snapshot only trusted modules. The placeholder image and reference do not exist yet.
RUN test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0" \
    && lake exe cache get Mathlib \
    && lake build +Mathlib:olean +Challenge:olean ChallengeHelpers \
    && cp -R .lake/build /opt/trusted-build \
    && chmod -R a+rX /opt/trusted-build

# These fixtures exercise the image during setup only.
RUN python3 /opt/generate_artifact.py --placeholder --output /workspace/.yukon/generated/RiscvArtifact.lean \
    && mkdir -p /workspace/.yukon/reference-generated \
    && cp /opt/RiscvReference.lean.in /workspace/.yukon/reference-generated/RiscvReference.lean \
    && lake build +ContractTests:olean +RiscvMachineTests:olean +RiscvReference:olean \
    && mkdir -p submission/dim-2 \
    && chmod -R a+rX /workspace/.lake /workspace/.yukon
RUN for dependency in /workspace/.lake/packages/*; do \
      git config --system --add safe.directory "$dependency"; \
    done
