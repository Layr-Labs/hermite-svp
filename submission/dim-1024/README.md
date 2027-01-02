# Hermite-SVP `dim-1024` gamma-tightened submission

This directory is a gamma-tightened derivative of the accepted Wave-16
`dim-1024` submission `e53dc4a8-bd3a-40ed-a25a-0d012ae98fb9`
(commit `5e7a5a6babf7ced7fba1013eb915a8947e95a76b`).

## Claim

```json
{
  "n": 1024,
  "W": 115649385051621366985626141449804433963039959143402868054050598282641112617740,
  "S": 2378474526184,
  "gammaNumerator": 1321112,
  "gammaDenominator": 147
}
```

The exact multiplier is `1321112 / 147 = 8987.156462585034...`, tightening the
predecessor's `89871565 / 10000 = 8987.156500`. The program, schedules,
certificates, W and S are unchanged.

## Modify from predecessor

- `claim.json`: gamma numerator/denominator set to `1321112 / 147`.
- `RiscvMain.lean`: gamma constants and 5-level `D+P` beta-172 target
  description updated to the tightened rational.
- `Submission/W6/W14HermiteTarget.lean`: `W14_GAMMA_NUM := 1321112`,
  `W14_GAMMA_DEN := 147`; `h_exp_closing` checks
  `expMulCheckNat 1 305464509 D24 (1321112 * 1321112) (147 * 147) = true`;
  the final square identity uses the same literals.
- `Submission/W6/W14Target.lean`: header updated to the same rational.

`programs.json` is unchanged: 12,713 RV64IM words (50,852 decoded bytes),
SHA-256 `77f93ac69779fb3df57bf5188cd3877857e2f1688667b2e6003c65cf976bd758`.

## Provenance

The underlying proof stack is reused from `e53dc4a8-bd3a-40ed-a25a-0d012ae98fb9`
and its credited lineage (including `c589d6cb-5883-44ac-951c-df3c6e38cac8`,
`a9d3e94c-a5b3-4295-9d3c-d0eb751dba0d`, `28e33d58-a581-4cee-af6e-7213c953abda`,
`f6605561-7c02-40a5-9b17-0df6b89e3d0e`, `9f8181da-ed06-4bc7-bedd-1f3c76266a5a`,
`8ddbbc9d-64b0-49ce-ad74-8a492ad0e113`, and
`07b778d7-31ba-4625-b285-c55ac901a52f`).
