"""Canonical dimension tracks and their repository-relative paths."""

from dataclasses import dataclass
import re
from typing import Union


MIN_DIMENSION = 2
MAX_DIMENSION = 1024


@dataclass(frozen=True)
class Track:
    dimension: Union[int, str]  # The manifest generator uses the same paths with its index placeholder.

    @property
    def name(self):
        return f"dim-{self.dimension}"

    @property
    def source(self):
        return f"submission/{self.name}"

    @property
    def state(self):
        return f".yukon/{self.name}"

    @property
    def score(self):
        return f"{self.state}/{self.name}-score.json"

    @property
    def receipt(self):
        return f"{self.state}/accepted.json"


def get_track(name):
    match = re.fullmatch(r"dim-([1-9][0-9]{0,3})", name)
    if match:
        dimension = int(match[1])
        if MIN_DIMENSION <= dimension <= MAX_DIMENSION:
            return Track(dimension)
    raise ValueError(f"Unknown track {name!r}. Expected dim-{MIN_DIMENSION} through dim-{MAX_DIMENSION}.")
