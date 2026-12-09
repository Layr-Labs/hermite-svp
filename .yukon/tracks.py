"""Canonical dimension tracks and their repository-relative paths."""

from dataclasses import dataclass


@dataclass(frozen=True)
class Track:
    dimension: int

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


TRACKS = {track.name: track for track in map(Track, range(2, 1025))}


def get_track(name):
    try:
        return TRACKS[name]
    except KeyError as error:
        raise ValueError(f"Unknown track {name!r}. Expected dim-2 through dim-1024.") from error
