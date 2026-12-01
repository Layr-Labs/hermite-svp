# Starter submission

This is an unproved template. The `2/1` claim is not an established runtime bound,
and the one-state machine halts without producing an answer.

Replace `programs.json` with your transition table, set `claim.json` and the
matching numerator/denominator in `Main.lean`, and prove the certificate.
Supporting modules may live under `Candidate/`.

Generate the local artifact after each program change:

```sh
python3 .yukon/generate_artifact.py
lake build Main
```

The equality theorem must bind your certified `program` to
`HermiteSVP.Artifact.program`. Official verification reconstructs this value
independently and checks both the equality and the certificate.

Use submission notes for the algorithm, exact bound, verification command and
result, and provenance of reused work. Remove private data before posting.
