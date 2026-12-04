"""Canonical dimension selectors and verifier paths shared by the Yukon tracks."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Track:
    dimension: int
    main = "RiscvMain"
    artifact = "RiscvArtifact"
    reference = "RiscvReference"
    template = ".yukon/RiscvReference.lean.in"
    comparator = ".yukon/comparator-riscv.json"

    @property
    def name(self):
        return f"dim-{self.dimension}"

    @property
    def source(self):
        return f"submissions/{self.name}"

    @property
    def state(self):
        return f".yukon/{self.name}"

    @property
    def score(self):
        return f"{self.state}/{self.name}-score.json"

    @property
    def generated(self):
        return f".yukon/generated/{self.name}"

    @property
    def reference_generated(self):
        return f".yukon/reference-generated/{self.name}"


TRACKS = {track.name: track for track in map(Track, range(2, 1025))}
# All Docker runs use the package's default Lake configuration. Mount the selected
# track's immutable snapshot in the same slots, regardless of its dimension.
DOCKER_TRACK = TRACKS["dim-2"]


def get_track(name):
    if name not in TRACKS:
        raise ValueError(f"Unknown track {name!r}. Expected dim-2 through dim-1024.")
    return TRACKS[name]
