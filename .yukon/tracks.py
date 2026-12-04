"""Fixed paths and module names for the RISC-V benchmark."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Track:
    name: str
    main: str
    artifact: str
    reference: str

    @property
    def source(self):
        return f"submission-{self.name}"

    @property
    def state(self):
        return f".yukon/{self.name}"

    @property
    def generated(self):
        return f".yukon/generated/{self.name}"

    @property
    def reference_generated(self):
        return f".yukon/reference-generated/{self.name}"

    @property
    def template(self):
        return f".yukon/{self.reference}.lean.in"

    @property
    def comparator(self):
        return f".yukon/comparator-{self.name}.json"


RISCV = Track("riscv", "RiscvMain", "RiscvArtifact", "RiscvReference")
TRACKS = {RISCV.name: RISCV}


def get_track(name):
    if name not in TRACKS:
        raise ValueError(f"Unknown track {name!r}. Choose riscv.")
    return TRACKS[name]
