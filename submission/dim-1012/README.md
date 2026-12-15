# Exact integer LLL at delta 99/100 through dimension 1024

The entry theorem in RiscvMain.lean binds a fixed RV64IM image to a deterministic prefix certificate. The cutoff is encoded in this statement and in claim.json. The 64 suffix in internal module names is inherited from the original implementation.

```json
{
  "n": 1024,
  "W": 103509136716849086601379600387,
  "S": 1199986755648,
  "gammaNumerator": 2779634406731076061283386075274436,
  "gammaDenominator": 1
}
```

This version extends the dimension 64 LLL candidate from Yukon v3 submission f908997e-e58b-436f-8b7c-6cab13f88468, originally submitted as bdb8d9ca-88fe-48d9-8d2b-4da5ade074e8 on v2. It specializes the mathematical bounds, cell capacities, addressed memory, iteration fuel and I/O. It uses capacity bounds for all machine calls. The immediate predecessor at this cutoff is c31ad3bf-c75d-410f-aa32-3d97986bda74. This image compares the scaled Gram data at delta 99/100. The proof uses the new potential decrease, updated loop fuel, and integer rounding of the classical length envelope. The vendored library files below retain the earlier versions and notices.



## Delivered dependency provenance

The proof sources below are copied byte-for-byte, retaining their original copyright notices. This appendix records the vendored adaptations. The full Apache-2.0 license is retained in `Submission/Vendor/License.lean`.

```json
{
  "packages": [
    {
      "package": "hex-lll-theory",
      "revision": "536b47408ad334646b9d3d0c0acf68be4f8c15d4",
      "localChanges": "M lake-manifest.json\n M lakefile.toml\n M lean-toolchain\n?? LllSeed.lean"
    },
    {
      "package": "HexArith",
      "revision": "5ae42d0127e49eb3973ae01a5304a7adb2a9ee65",
      "localChanges": ""
    },
    {
      "package": "HexBareiss",
      "revision": "92185d7aa38c681038abf00fdef743883b41dad7",
      "localChanges": ""
    },
    {
      "package": "HexBareissTheory",
      "revision": "0078752e81911e8870bab692ee9ed55ca0bbf63e",
      "localChanges": ""
    },
    {
      "package": "HexBasic",
      "revision": "f3ec4bd78149d07b4fd2372010563334f285b37e",
      "localChanges": ""
    },
    {
      "package": "HexDeterminant",
      "revision": "63ac605db0f09621b7f783537761609ddbc1a8c7",
      "localChanges": ""
    },
    {
      "package": "HexDeterminantTheory",
      "revision": "c9d56208c93b0f4801060b2c5a5788c4e66fe323",
      "localChanges": "M HexDeterminantTheory/DesnanotJacobi.lean"
    },
    {
      "package": "HexGramSchmidt",
      "revision": "c1e79db744e3352b9bd55b4a77479cae2f0ac399",
      "localChanges": ""
    },
    {
      "package": "HexGramSchmidtTheory",
      "revision": "6c0769069c0ef28ec06b7be4dd7a33652d9600f4",
      "localChanges": "M HexGramSchmidtTheory/Basic.lean"
    },
    {
      "package": "HexLLL",
      "revision": "70f0eaecf3f70fc842d8ea0a82b29a10b3820aa0",
      "localChanges": ""
    },
    {
      "package": "HexMatrix",
      "revision": "9ddb48e6f3749621903c6f47217293fd32770b94",
      "localChanges": ""
    },
    {
      "package": "HexMatrixTheory",
      "revision": "44a33e5bd613c41c788e50edd3a22775ef3f1201",
      "localChanges": "M HexMatrixTheory/Literal.lean"
    },
    {
      "package": "HexRowReduce",
      "revision": "69a52b120d8b51925bae4513f8aaf552fcc4170d",
      "localChanges": ""
    },
    {
      "package": "HexRowReduceTheory",
      "revision": "d1dbd7aed66892bef9f50c04bd14aa9ee7e34ad2",
      "localChanges": ""
    }
  ],
  "adaptations": [
    "Rebase pinned dependency imports under Submission.Vendor, including public/meta/import-all forms; preserve original namespaces.",
    "Restore autoImplicit true locally after imports for original Hex source compatibility.",
    "Replace HexLLL umbrella imports with Native and Reduced; omit unused checker import and foreign-reducer theorems after native correctness.",
    "Remove unchecked implemented_by attributes from HexBasic kernel loops and lean_int_div_exact extern attribute; retain pure definitions.",
    "Expose existing private update correctness/independence and entry-update lemmas needed by state and machine refinement.",
    "Increase finite tactic heartbeat limits in the long integer GS correspondence and row-add proofs; theorem statements unchanged.",
    "Retain package-local preexisting Lean4.36 compatibility fixes shown in source package localChanges and original source hashes.",
    "Preserve copyright headers and include Apache2 text in comment-only Submission/Vendor/License.lean."
  ],
  "modules": {
    "HexArith.ExactDiv": {
      "upstreamSourceSha256": "2d04d055fe4977d4e8de4801fb08194f4d011ccebc6d3d2143c4dcc294a2aef2",
      "initialVendoredSha256": "825aa23efc46d0081e4c44f7740ca611584c849c57a4aef6d845cfb40bcefcc5",
      "currentSourceSha256": "825aa23efc46d0081e4c44f7740ca611584c849c57a4aef6d845cfb40bcefcc5"
    },
    "HexBareiss.Bareiss": {
      "upstreamSourceSha256": "4a5e021df694cce75ec41301144ddd6851fe1fe8e79efb44e3aa2bb4b11cbd16",
      "initialVendoredSha256": "06b4825e37b65e1391207f52a86aa10131e71d558a458d7190b4254d49213a0e",
      "currentSourceSha256": "06b4825e37b65e1391207f52a86aa10131e71d558a458d7190b4254d49213a0e"
    },
    "HexBareiss.BorderedMinor": {
      "upstreamSourceSha256": "9bec40077a29ed25119c9d50483d1b3b87631da086bd8b665c7aba624d0cd992",
      "initialVendoredSha256": "8be119fce33c936272ea37aff057ca8ed23e28fc1e8cdc6992ca5ccb93786b48",
      "currentSourceSha256": "8be119fce33c936272ea37aff057ca8ed23e28fc1e8cdc6992ca5ccb93786b48"
    },
    "HexBareiss.Kernel": {
      "upstreamSourceSha256": "aa8465ece53850c9eff0107f4f9151da1d2b0e0ca2ab06290c76db370eccf327",
      "initialVendoredSha256": "0f210a9b6a74684a94737280382d64f0ca24f2db2d272b08ff81e491aaa838a7",
      "currentSourceSha256": "0f210a9b6a74684a94737280382d64f0ca24f2db2d272b08ff81e491aaa838a7"
    },
    "HexBareissTheory": {
      "upstreamSourceSha256": "5030fa1e6e27c5e35f51564357ae1fa2e8baeeaaf93e166beb157a2ddfb16ecd",
      "initialVendoredSha256": "c61a926342c5250b6b9fa49cffa8671b91a9717fa0f98c1b7939a1a72135389a",
      "currentSourceSha256": "c61a926342c5250b6b9fa49cffa8671b91a9717fa0f98c1b7939a1a72135389a"
    },
    "HexBareissTheory.Bareiss": {
      "upstreamSourceSha256": "73c5bbc61b4321c724c8cb3528a69b0a16690102da99924e7cd97e11dd11912d",
      "initialVendoredSha256": "fef8a6b7175b60eaa1d13cf14a7937f56421ca9b55ba2ff523fab744e21cd0e7",
      "currentSourceSha256": "fef8a6b7175b60eaa1d13cf14a7937f56421ca9b55ba2ff523fab744e21cd0e7"
    },
    "HexBareissTheory.Kernel": {
      "upstreamSourceSha256": "3ed26fc57855cdf0a98a6f9bfad1056d171fa2112f7975bc0cab6a585fc425fe",
      "initialVendoredSha256": "ee2d2f1d7d5264aa547a40e59acdf5229323db41ecd02bec8be985fb7d821b77",
      "currentSourceSha256": "ee2d2f1d7d5264aa547a40e59acdf5229323db41ecd02bec8be985fb7d821b77"
    },
    "HexBareissTheory.Tactic": {
      "upstreamSourceSha256": "999d80fcde29b1515fc845f2632d68ab4f465c518349da4faf1740d3ada2c6a8",
      "initialVendoredSha256": "008d9b32d5eaa4c2becabea81fb448cfa97860f1b4a82326a8a9c23fee8d4099",
      "currentSourceSha256": "008d9b32d5eaa4c2becabea81fb448cfa97860f1b4a82326a8a9c23fee8d4099"
    },
    "HexBasic": {
      "upstreamSourceSha256": "b5ed4f5d882a321547f15e3b55386ee37bbffe2f05280f88f5ff98b6a7b74edb",
      "initialVendoredSha256": "0f0faa4a0dc5b506d0648e74825ff7cc224bf3698869b9e7a718921af340354a",
      "currentSourceSha256": "0f0faa4a0dc5b506d0648e74825ff7cc224bf3698869b9e7a718921af340354a"
    },
    "HexBasic.ArrayDecEq": {
      "upstreamSourceSha256": "6ebc4dcb2e7f26ff9731b83cf9b0d16b6b293f1f44558ba516726ccdb3820af9",
      "initialVendoredSha256": "6a8b93ab229dc0982cd2e2c1c86e2f77ee5a3deac37b6ec8cbe0682de2322cc6",
      "currentSourceSha256": "6a8b93ab229dc0982cd2e2c1c86e2f77ee5a3deac37b6ec8cbe0682de2322cc6"
    },
    "HexBasic.ExactDiv": {
      "upstreamSourceSha256": "e8e697aa71caf065431996b5c37b29448dbdcef322a0eff4334972503f1ea9be",
      "initialVendoredSha256": "5450dfd382864df7c5b359df46154adbc167e798daadae6e69d2f3599947653e",
      "currentSourceSha256": "5450dfd382864df7c5b359df46154adbc167e798daadae6e69d2f3599947653e"
    },
    "HexBasic.ExtTreeMap": {
      "upstreamSourceSha256": "64007c2b6a28ea63f228f04f417e6e0b0239ba781164f37e2ff99bf287f695eb",
      "initialVendoredSha256": "4a033bf20c9e872157734ff39befd073e609e660301fc78d0cbf66d99946768b",
      "currentSourceSha256": "4a033bf20c9e872157734ff39befd073e609e660301fc78d0cbf66d99946768b"
    },
    "HexBasic.Fold": {
      "upstreamSourceSha256": "2b18666881681f513dbc6dd745309ae6a2397f0a28038793fc8b6c8fca356aad",
      "initialVendoredSha256": "7908dcde7a01842264082a559536d25d636515593610d4bac4fce34a881a43ce",
      "currentSourceSha256": "7908dcde7a01842264082a559536d25d636515593610d4bac4fce34a881a43ce"
    },
    "HexBasic.Kernel": {
      "upstreamSourceSha256": "3f0972eefab4bb966a5786a691c146195c82b2ed6a6f833387ad298da8372411",
      "initialVendoredSha256": "6c9bb3fdd813a22ae9c83a8aedebe17d21d81005ce22d12f2d24f821768c572c",
      "currentSourceSha256": "6c9bb3fdd813a22ae9c83a8aedebe17d21d81005ce22d12f2d24f821768c572c"
    },
    "HexBasic.List": {
      "upstreamSourceSha256": "8a58906b3a24dc8d7a643ab63f7cefd2f0d482b88a7cc7767e151d9df19e54b7",
      "initialVendoredSha256": "559f51a53acc047a6a8bea4714545e05969c0cb8f3c1c248c0c76025fcd65d64",
      "currentSourceSha256": "559f51a53acc047a6a8bea4714545e05969c0cb8f3c1c248c0c76025fcd65d64"
    },
    "HexBasic.List.Nodup": {
      "upstreamSourceSha256": "d1676ed161d5783d8b554b7fb6c7af1ae28e52979c7dcadfb538c353b00d15fd",
      "initialVendoredSha256": "25a9059a4f1db8d27032cd1582811693fae9c8513f50154d64b6f1be1555aca9",
      "currentSourceSha256": "25a9059a4f1db8d27032cd1582811693fae9c8513f50154d64b6f1be1555aca9"
    },
    "HexBasic.ListShim": {
      "upstreamSourceSha256": "d46b7ef8cb3509bc39beb44f9b20f861e0405148fa216730b63ca50bf11678f5",
      "initialVendoredSha256": "6b3e2e315c145713d500bb5439badeb12db82c62f875ed5170b034f1204ab45a",
      "currentSourceSha256": "6b3e2e315c145713d500bb5439badeb12db82c62f875ed5170b034f1204ab45a"
    },
    "HexBasic.OfFn": {
      "upstreamSourceSha256": "63cd87f7e128845c403e44d17b97a26c504637fda9ce34839b1f0ea4148ac7eb",
      "initialVendoredSha256": "e4e8aa974fa3b722d3a923f39f224a000bc51cee053db85fcaaea75acb72df14",
      "currentSourceSha256": "e4e8aa974fa3b722d3a923f39f224a000bc51cee053db85fcaaea75acb72df14"
    },
    "HexBasic.Rand": {
      "upstreamSourceSha256": "f248f72b683384ebd8fa08898883c70928d96060eb821163243158785be54b0e",
      "initialVendoredSha256": "cbcaedbdaf0260a180a8598d7bd0fdf87afcef0a019375b6f0c7f3e2b43418c5",
      "currentSourceSha256": "cbcaedbdaf0260a180a8598d7bd0fdf87afcef0a019375b6f0c7f3e2b43418c5"
    },
    "HexBasic.Sort": {
      "upstreamSourceSha256": "f572d565e4791b6810731c56b74ca3489b80bf64d7c7b139c7c815594e347709",
      "initialVendoredSha256": "a549897f1de3bbc16bc4634cd7b931fa9edaff939c3ffe5b820cac434dcb3ecb",
      "currentSourceSha256": "a549897f1de3bbc16bc4634cd7b931fa9edaff939c3ffe5b820cac434dcb3ecb"
    },
    "HexBasic.Vector.Modify": {
      "upstreamSourceSha256": "f0131e4ac7f097328fca0cc2df3b3aa66289d51836f7544caf104dee0a7f5db4",
      "initialVendoredSha256": "6761dd5f567a6d29389a5b84cb3267969ee5bd342570d4294f78ac1519a76b0d",
      "currentSourceSha256": "6761dd5f567a6d29389a5b84cb3267969ee5bd342570d4294f78ac1519a76b0d"
    },
    "HexDeterminant": {
      "upstreamSourceSha256": "b3421e3990bff4c3193dc2d3e393dcce922dd5a2ac6d7917f3d374912269e58f",
      "initialVendoredSha256": "225d11d6b885f7ab022f2662ee3e58853f223f293ae0b318c7392e9b4cb72d5d",
      "currentSourceSha256": "225d11d6b885f7ab022f2662ee3e58853f223f293ae0b318c7392e9b4cb72d5d"
    },
    "HexDeterminant.Adjugate": {
      "upstreamSourceSha256": "1a2bffada16e9a0ec57a58ed41e974562761ab43eb71c307cabb624d8b14e231",
      "initialVendoredSha256": "03dfa4d1cbb3216b0015241f97e7029b85a52717a20a031a69af07e6d5b6a23a",
      "currentSourceSha256": "03dfa4d1cbb3216b0015241f97e7029b85a52717a20a031a69af07e6d5b6a23a"
    },
    "HexDeterminant.CauchyBinet": {
      "upstreamSourceSha256": "ff00e4c17e71cf1568e5c0218933719366771204ee294127ed95768f97d5e775",
      "initialVendoredSha256": "e2d5a70ca6b67c8f927d7c10552e43383d46e9d2efcde1836c823563cfcf0fe6",
      "currentSourceSha256": "e2d5a70ca6b67c8f927d7c10552e43383d46e9d2efcde1836c823563cfcf0fe6"
    },
    "HexDeterminant.ColumnLinear": {
      "upstreamSourceSha256": "0bcaf662d3df8f88b73edd9704f10ce3a6a49e07510321c8dc3597f43470e4f6",
      "initialVendoredSha256": "02b3f662d0539f134ffc47fa0361f0a88862152cffd5ae0a0d5f9cff9b56b2ea",
      "currentSourceSha256": "02b3f662d0539f134ffc47fa0361f0a88862152cffd5ae0a0d5f9cff9b56b2ea"
    },
    "HexDeterminant.Enumeration": {
      "upstreamSourceSha256": "d274d59fd3a41c4c24e42fe71db0f890785da88ea81842abc514f24d7e037153",
      "initialVendoredSha256": "e72dea04764155f3d5a1c31c53e01ed62486d126d08d36e02a1d163024b1a695",
      "currentSourceSha256": "e72dea04764155f3d5a1c31c53e01ed62486d126d08d36e02a1d163024b1a695"
    },
    "HexDeterminant.Gram": {
      "upstreamSourceSha256": "4cc1b2b2a9291f0a1c59d399da60d9c97e126749752d52a0011ea825d6a53a22",
      "initialVendoredSha256": "b2af438a737823a51745c2bbcb01ef16f5785128eaef60cf5122015aaa5ce812",
      "currentSourceSha256": "b2af438a737823a51745c2bbcb01ef16f5785128eaef60cf5122015aaa5ce812"
    },
    "HexDeterminant.Laplace": {
      "upstreamSourceSha256": "950d50944f621a6be51726c78f1df30b95760cd2aaae82c274fe6a35c34b37a0",
      "initialVendoredSha256": "72b5b6ddf2b5b62cdebbc4ddb0a2f38b5fea5ed48cb70adac2733a15426f860a",
      "currentSourceSha256": "72b5b6ddf2b5b62cdebbc4ddb0a2f38b5fea5ed48cb70adac2733a15426f860a"
    },
    "HexDeterminant.LastRow": {
      "upstreamSourceSha256": "5a9ec9ba42bc7f3c193f6372e7d1d6052b9877b90ef4891d7602ba653eb7a098",
      "initialVendoredSha256": "75e31971b67a6eeda035443f7de38cc9fda32b037f5dd6295385f0e3e7bc4ff3",
      "currentSourceSha256": "75e31971b67a6eeda035443f7de38cc9fda32b037f5dd6295385f0e3e7bc4ff3"
    },
    "HexDeterminant.Leibniz": {
      "upstreamSourceSha256": "36a21b9463e049417d73453aa563a3f302e87d60ba62ec690eedb7d5ba22e3a4",
      "initialVendoredSha256": "6bbe541509b04aeb7d5978566618a35626dc0e63e0e5f6bc91d7341dfa8f77c5",
      "currentSourceSha256": "6bbe541509b04aeb7d5978566618a35626dc0e63e0e5f6bc91d7341dfa8f77c5"
    },
    "HexDeterminant.Minor": {
      "upstreamSourceSha256": "632c40130027c3a66a1f67daab15ea8b0b8b6e55cbf63ce54e18d5daae70c1cd",
      "initialVendoredSha256": "3efe46feb1642e857eb78b2f74ab8e4a6ab9ada8b32341e9298fde21787b654e",
      "currentSourceSha256": "3efe46feb1642e857eb78b2f74ab8e4a6ab9ada8b32341e9298fde21787b654e"
    },
    "HexDeterminant.Permutation": {
      "upstreamSourceSha256": "84231ee35889e3681a2737b83a2679cc81108425a8231a09cb11615dc24c4d01",
      "initialVendoredSha256": "2f0778521b8554ec1e37933f806ea10f140efbd9e8972efa73d4627525b80b23",
      "currentSourceSha256": "2f0778521b8554ec1e37933f806ea10f140efbd9e8972efa73d4627525b80b23"
    },
    "HexDeterminant.Plucker": {
      "upstreamSourceSha256": "dc466f45565336af09ce582e07369f12180e2fb69bb9174069cec9f02cc4e5e7",
      "initialVendoredSha256": "75511f2fa0e0b9531f9ca93b877dcb0854ca27170079a5e4d07f6075ea5cf8c3",
      "currentSourceSha256": "75511f2fa0e0b9531f9ca93b877dcb0854ca27170079a5e4d07f6075ea5cf8c3"
    },
    "HexDeterminant.RowOps": {
      "upstreamSourceSha256": "50fb5b40222276d58a1d49979e43cd7edb3bf2cecf9a00e6df28a351defa73c1",
      "initialVendoredSha256": "232c611cb84dc6c046cc16c50a6c00c593aea9dffb0c41f9a16c9f7fd0cc9906",
      "currentSourceSha256": "232c611cb84dc6c046cc16c50a6c00c593aea9dffb0c41f9a16c9f7fd0cc9906"
    },
    "HexDeterminant.Triangular": {
      "upstreamSourceSha256": "dce85455404730ae76ed8b5381ced78f0f004c10194d2a2860a789a826ea2128",
      "initialVendoredSha256": "4fb926c98e39b20d2e53c2db6d568e8fda05809c6897ccf3993d9d0ece36f8d0",
      "currentSourceSha256": "4fb926c98e39b20d2e53c2db6d568e8fda05809c6897ccf3993d9d0ece36f8d0"
    },
    "HexDeterminantTheory.Core": {
      "upstreamSourceSha256": "565258d6aa633dbee5370e03e3e0b1f033d3e44b570450eab5a78d67caaa884c",
      "initialVendoredSha256": "d57a2d655d2dc5924a78a8fb9a6899aa17a5e1acf6a1cab68297dd8ed8563ef8",
      "currentSourceSha256": "d57a2d655d2dc5924a78a8fb9a6899aa17a5e1acf6a1cab68297dd8ed8563ef8"
    },
    "HexDeterminantTheory.CorePlucker": {
      "upstreamSourceSha256": "26dc02804f5da61c2d7d6d0fac66a47376d5e13f9e9b9901363bfb0fb4901821",
      "initialVendoredSha256": "b0161377f9cd415250b9ae099f0597bb0ec8214ba7b299aee5bfc97c330c139c",
      "currentSourceSha256": "b0161377f9cd415250b9ae099f0597bb0ec8214ba7b299aee5bfc97c330c139c"
    },
    "HexDeterminantTheory.CoreTransport": {
      "upstreamSourceSha256": "2423ad92361bf4e72bcc5886742ff61bba7529b73ad079c14b71729998b81681",
      "initialVendoredSha256": "caaad5f46d035710d572ef9c0270c7a8819e153ae3af64dcc2418f0c9437cb93",
      "currentSourceSha256": "caaad5f46d035710d572ef9c0270c7a8819e153ae3af64dcc2418f0c9437cb93"
    },
    "HexDeterminantTheory.DesnanotJacobi": {
      "upstreamSourceSha256": "312a0bffb2dcff88c47ef8abec6bc5a8120ad97d00cd32c49e9c8265c70fe598",
      "initialVendoredSha256": "8ec306616a234d15e5df1cf55dd78a12ed3a448b0e154118d9e5acaa4c5f89e7",
      "currentSourceSha256": "8ec306616a234d15e5df1cf55dd78a12ed3a448b0e154118d9e5acaa4c5f89e7"
    },
    "HexGramSchmidt": {
      "upstreamSourceSha256": "08c62b44e69bbc323c2e952bab80588d6d48e74729739f3abd0ee41a1e044416",
      "initialVendoredSha256": "53ec15a33f8671baabcc99c734e332e3a57773519575507340eee2f478110b3c",
      "currentSourceSha256": "53ec15a33f8671baabcc99c734e332e3a57773519575507340eee2f478110b3c"
    },
    "HexGramSchmidt.Basic": {
      "upstreamSourceSha256": "6111d414dc4fe885e579e1b71606b9bb53c34434ed4decfe49d1f1847c771dec",
      "initialVendoredSha256": "e550381a56ccbb9476f43945259ebab1860aa78dfa22f8de6b48cc857b9f0281",
      "currentSourceSha256": "e550381a56ccbb9476f43945259ebab1860aa78dfa22f8de6b48cc857b9f0281"
    },
    "HexGramSchmidt.Basic.IntCast": {
      "upstreamSourceSha256": "c7599b8013cf874aea20b9944c98e5c54f80423cfa344a9b7c58e0f2093f408d",
      "initialVendoredSha256": "da59307fa38583ee7fe520e267dcf543c936b5a2196b264443d28ed543ee7e11",
      "currentSourceSha256": "da59307fa38583ee7fe520e267dcf543c936b5a2196b264443d28ed543ee7e11"
    },
    "HexGramSchmidt.Basic.Kernel": {
      "upstreamSourceSha256": "f7f93250bc1ecd4e59778d60a6b61f82ca37d71e8e3d14e4c2ba9ae1d276157d",
      "initialVendoredSha256": "c17ba1890a672d12211f1be9ba13ca931bbc4ecc91c4a8193bd20291e5f2fc00",
      "currentSourceSha256": "c17ba1890a672d12211f1be9ba13ca931bbc4ecc91c4a8193bd20291e5f2fc00"
    },
    "HexGramSchmidt.Basic.Linearity": {
      "upstreamSourceSha256": "89805da3c106ec522bf21535a4d3ee92b0bb0c7de1c7c2ec61675ff29c5042f4",
      "initialVendoredSha256": "3638823191ce49927faf6222a7395e957030d524edc4d1e4723238f1cd7b01d3",
      "currentSourceSha256": "3638823191ce49927faf6222a7395e957030d524edc4d1e4723238f1cd7b01d3"
    },
    "HexGramSchmidt.Basic.Rat": {
      "upstreamSourceSha256": "906edcc2bb9fbabe3498ffca76dfc7f12d8d1ee460d71c9d7e2e0a1c67e6d160",
      "initialVendoredSha256": "9afe7e4cd07cbc88aa53c5c3247a0ac692aa84237a0d1fd3cda291169e5e57a5",
      "currentSourceSha256": "9afe7e4cd07cbc88aa53c5c3247a0ac692aa84237a0d1fd3cda291169e5e57a5"
    },
    "HexGramSchmidt.Int": {
      "upstreamSourceSha256": "4f94688dffddad1b1318fb18b1ad7ff49f3165359f7c2c69daba764208b82ea9",
      "initialVendoredSha256": "695477ae02bc8c3a0b3bfd63d70a0f4dacc009e655a7ba9ba387e23ef97cf789",
      "currentSourceSha256": "695477ae02bc8c3a0b3bfd63d70a0f4dacc009e655a7ba9ba387e23ef97cf789"
    },
    "HexGramSchmidt.Int.Canonical": {
      "upstreamSourceSha256": "928a32fc4c0e4fc51c870232482d54aa2f2f17cd44245d87e8f3eb18eef48962",
      "initialVendoredSha256": "e401b9d5755c48cd1700eea6ec162954e095e49236d5fc04d9b313c16a210f3c",
      "currentSourceSha256": "e401b9d5755c48cd1700eea6ec162954e095e49236d5fc04d9b313c16a210f3c"
    },
    "HexGramSchmidt.Int.Combination": {
      "upstreamSourceSha256": "f3eafb126112e36a779ec19a69434d4c36934dbec66cc534ecbd1b9e0b16cfa4",
      "initialVendoredSha256": "8b687b017ff8a117bcecceff6c3f1b9cc980354d7fb8fcaf59825c9c1f4fbea1",
      "currentSourceSha256": "8b687b017ff8a117bcecceff6c3f1b9cc980354d7fb8fcaf59825c9c1f4fbea1"
    },
    "HexGramSchmidt.Int.Core": {
      "upstreamSourceSha256": "62d24ec4e483b41dcbffaa62bad2bfd0f429e55d35877f1319392f81aec27c01",
      "initialVendoredSha256": "dd7fc0f532929d98099c30c39a3744ca3827cc2efea0ec306abf581127688c0c",
      "currentSourceSha256": "dd7fc0f532929d98099c30c39a3744ca3827cc2efea0ec306abf581127688c0c"
    },
    "HexGramSchmidt.Int.Correspondence": {
      "upstreamSourceSha256": "a8297878a4e5ab89a1d19f49204247881098668a83215e24c602bacc8dd5d80d",
      "initialVendoredSha256": "dcdfedd083e28e6d06f872b81ba55d644e80dd71a59d7f8ae3a7e258988cb5f4",
      "currentSourceSha256": "dcdfedd083e28e6d06f872b81ba55d644e80dd71a59d7f8ae3a7e258988cb5f4"
    },
    "HexGramSchmidt.Int.Invariant": {
      "upstreamSourceSha256": "0f6f8205a674db74fc8081d19c36fd52923cf05bc0e83f572a94a768f61f80ac",
      "initialVendoredSha256": "bb6073b7a7f8d0a21de8c729129b271e5ce8da180806b6b32745495e3c6c24eb",
      "currentSourceSha256": "bb6073b7a7f8d0a21de8c729129b271e5ce8da180806b6b32745495e3c6c24eb"
    },
    "HexGramSchmidt.Int.Scaled": {
      "upstreamSourceSha256": "5937066a40014b8d87a3e3fa6776f7a16dee3d9a263ca37ae9664a72dc74981a",
      "initialVendoredSha256": "ee60ac0a5cd483591ac8c6fef5d2acd6149432c1f940dd210492a1278f4c4cd5",
      "currentSourceSha256": "ee60ac0a5cd483591ac8c6fef5d2acd6149432c1f940dd210492a1278f4c4cd5"
    },
    "HexGramSchmidt.Update": {
      "upstreamSourceSha256": "195536d49c055024608db52f1a9c615755f830ddc02ae5f0b2b550b5ae8bec69",
      "initialVendoredSha256": "8fedcbb0cc0852baa69af17aa0789534b1e28a12e5b5bb8dc81a51af029f8d18",
      "currentSourceSha256": "8fedcbb0cc0852baa69af17aa0789534b1e28a12e5b5bb8dc81a51af029f8d18"
    },
    "HexGramSchmidtTheory.Int": {
      "upstreamSourceSha256": "e09f70be8bd3a89d08ff3c8cfd84a9584940527b28a1cd72157f2897c5457fed",
      "initialVendoredSha256": "d441ee12d66ff477770aeda35c79f8a21d22efbac21af262067fb09dd08556f6",
      "currentSourceSha256": "d441ee12d66ff477770aeda35c79f8a21d22efbac21af262067fb09dd08556f6"
    },
    "HexGramSchmidtTheory.Int.Augmented": {
      "upstreamSourceSha256": "2f47ead06cb1907f619ece1bd0c1c4d01827222f2d39c7fa2675463b554a3c8b",
      "initialVendoredSha256": "e4173852a11aa7e19bedc343fcbfd3f56d13f5b347dbc08e1525163109bbcb1c",
      "currentSourceSha256": "e4173852a11aa7e19bedc343fcbfd3f56d13f5b347dbc08e1525163109bbcb1c"
    },
    "HexGramSchmidtTheory.Int.GramDet": {
      "upstreamSourceSha256": "ec36f2eabd0ac60786cd8571475876488643f932d8a1651f6e1c0ad81d026832",
      "initialVendoredSha256": "299d3bb2e33d4185d9e7c6ac7b8bc2170e282b6c8e175d4fe9c6d408fcff3d22",
      "currentSourceSha256": "299d3bb2e33d4185d9e7c6ac7b8bc2170e282b6c8e175d4fe9c6d408fcff3d22"
    },
    "HexGramSchmidtTheory.Int.RowAdd": {
      "upstreamSourceSha256": "9913e8caa9cb27597577d4f414efa35a903222b9439d89694554ba9ef959e143",
      "initialVendoredSha256": "2e4088d0d526859ae9270bd8b24ba3e0862b489f576d51d276c74336be4227f3",
      "currentSourceSha256": "2e4088d0d526859ae9270bd8b24ba3e0862b489f576d51d276c74336be4227f3"
    },
    "HexGramSchmidtTheory.Int.Swap": {
      "upstreamSourceSha256": "2111852f66a222adfd15eccc2a4dd0cbcca19dd67dfbd52e311a06e992277a0b",
      "initialVendoredSha256": "b4ae73be4d2bc69cfa00503c078253626ff13bd4f157246c662afbc8265d3840",
      "currentSourceSha256": "b4ae73be4d2bc69cfa00503c078253626ff13bd4f157246c662afbc8265d3840"
    },
    "HexGramSchmidtTheory.Update": {
      "upstreamSourceSha256": "b48b1eb83f86af6a9fbc7acb4cd99545f77d07ce2338f65c121845491fed9853",
      "initialVendoredSha256": "6c746c9aa4423d012eb324c6ac0a6d81ffa2c5e6b855cd59f0db0399336df9ab",
      "currentSourceSha256": "6c746c9aa4423d012eb324c6ac0a6d81ffa2c5e6b855cd59f0db0399336df9ab"
    },
    "HexLLL.Lattice": {
      "upstreamSourceSha256": "becbcbd73f7d5e434baf50451e6787852dcbab6c0f31d2186d2d402a0058aed3",
      "initialVendoredSha256": "76bd9a694a268f2addc26d283a76974cd60cdacc9f2b93656711b0c1ed103f48",
      "currentSourceSha256": "76bd9a694a268f2addc26d283a76974cd60cdacc9f2b93656711b0c1ed103f48"
    },
    "HexLLL.Native": {
      "upstreamSourceSha256": "4ec3d53d1f86e1b912f2ef0e36ab0e32cbec8cd9c0bf8167518711dfbe3c94c7",
      "initialVendoredSha256": "b95cf34ce8468d9481d87f46725b980fd8892837df3032ccaf3de6220b3eb730",
      "currentSourceSha256": "b95cf34ce8468d9481d87f46725b980fd8892837df3032ccaf3de6220b3eb730"
    },
    "HexLLL.Reduced": {
      "upstreamSourceSha256": "e246b504c004ec1996cf5e85d47538f18c1517dec359590b18edaceebced1d82",
      "initialVendoredSha256": "14f1f88d5bab3a98306fc42d222e9c8f7663eae71d8012984f08fb6c93a783e0",
      "currentSourceSha256": "14f1f88d5bab3a98306fc42d222e9c8f7663eae71d8012984f08fb6c93a783e0"
    },
    "HexLLLTheory.Reduction": {
      "upstreamSourceSha256": "07a51b6ce69f8e70c251c57e5215f4fabc6a6c6a5e8f42e38be7b0ff91045971",
      "initialVendoredSha256": "767cbe3bf8773698360c3f291747d98080460da45a4d1b16b383cf1fd2e78c89",
      "currentSourceSha256": "767cbe3bf8773698360c3f291747d98080460da45a4d1b16b383cf1fd2e78c89"
    },
    "HexLLLTheory.ReductionInvariant": {
      "upstreamSourceSha256": "0ad85d194e1b48439fb5f8b2ce34fa75ccd9000681a475d7d7d76236ec5a7027",
      "initialVendoredSha256": "b1469ba1027310df876a4c7c4d7010eb49972f9bf3af805922ade353949dcc36",
      "currentSourceSha256": "b1469ba1027310df876a4c7c4d7010eb49972f9bf3af805922ade353949dcc36"
    },
    "HexLLLTheory.State": {
      "upstreamSourceSha256": "f5764df032387290f75a1e44647544439b2e863791431ef76e221f3a5f104a67",
      "initialVendoredSha256": "c6855233db8d26ae4f14f54f4a92b7a4b2c133083df0c9a4db78dd2dbc7c09be",
      "currentSourceSha256": "c6855233db8d26ae4f14f54f4a92b7a4b2c133083df0c9a4db78dd2dbc7c09be"
    },
    "HexMatrix": {
      "upstreamSourceSha256": "02a009b12c9c7c865ad1d5138d8407f1e00ab4c29d8c34e18b9ce07f23507d3d",
      "initialVendoredSha256": "a3ff3982d0f7bfeb67662c19f4cd179c4ae36cde19774399eb95c3c1911591e5",
      "currentSourceSha256": "a3ff3982d0f7bfeb67662c19f4cd179c4ae36cde19774399eb95c3c1911591e5"
    },
    "HexMatrix.Basic": {
      "upstreamSourceSha256": "2e5999bb94720060b1a9ba66012c71af7ed7a9e1cae684e13dd99057c9d713c3",
      "initialVendoredSha256": "f62aff2fc14fffa499c68a90c205d2f714c220965b88d8aabd199e9640afe331",
      "currentSourceSha256": "f62aff2fc14fffa499c68a90c205d2f714c220965b88d8aabd199e9640afe331"
    },
    "HexMatrix.Block": {
      "upstreamSourceSha256": "66e7e9dc517d2d9c9ea00b05d6efcd8b56daa7f8cae740a32ca7fd8d19afae35",
      "initialVendoredSha256": "e49b72c5b92a8ce389dffca76b022a54f8bf52724d0664b8f051d6cbe40da2f7",
      "currentSourceSha256": "e49b72c5b92a8ce389dffca76b022a54f8bf52724d0664b8f051d6cbe40da2f7"
    },
    "HexMatrix.Certificate": {
      "upstreamSourceSha256": "6068533fde70aa1c7e35760319972b3ace0a8f90a678cf518abcc9fc939818c2",
      "initialVendoredSha256": "78c6721ed70eff62ad165e0ab907ba484dccea0fdec623eb5e3a77fa0e91398e",
      "currentSourceSha256": "78c6721ed70eff62ad165e0ab907ba484dccea0fdec623eb5e3a77fa0e91398e"
    },
    "HexMatrix.Diagonal": {
      "upstreamSourceSha256": "f019bb42e85e2d3b722ab3e189764ee549ad541daf5c79e94ef3463873ec5293",
      "initialVendoredSha256": "b993fa58311c136867fe89751528a7a477e07fe6541d4031714ef9f51afb063e",
      "currentSourceSha256": "b993fa58311c136867fe89751528a7a477e07fe6541d4031714ef9f51afb063e"
    },
    "HexMatrix.DotProduct": {
      "upstreamSourceSha256": "2f4bcc12e01f3a2707d6b7f2e4ca7f597fdeb459611647a54adbeac0340f97fa",
      "initialVendoredSha256": "c9aa250c24405e13413b848c43fa8d79bc7f586660a4f4752cff172686684911",
      "currentSourceSha256": "c9aa250c24405e13413b848c43fa8d79bc7f586660a4f4752cff172686684911"
    },
    "HexMatrix.Elementary": {
      "upstreamSourceSha256": "dbca8fb4fa217d539121c1004e64d21d59aede229787a679df88582b020881d9",
      "initialVendoredSha256": "b6d9d6663373083f1662554e99efc46e20dfd0e0594c1a4f969e826138ffc875",
      "currentSourceSha256": "b6d9d6663373083f1662554e99efc46e20dfd0e0594c1a4f969e826138ffc875"
    },
    "HexMatrix.ElementaryAlgebra": {
      "upstreamSourceSha256": "ae90a41a0663b895a28e9225e569df137cafded9335a7e84e6a6d51cca9d9c7d",
      "initialVendoredSha256": "4f762fde3269bc7dea5d3dd3ac7194dfaea8ee21302d84e8e7c9e6c4d3ff6a9e",
      "currentSourceSha256": "4f762fde3269bc7dea5d3dd3ac7194dfaea8ee21302d84e8e7c9e6c4d3ff6a9e"
    },
    "HexMatrix.Gram": {
      "upstreamSourceSha256": "b5ff954525f555a62e7ee153bee777da875c89b9039bc7d7e9c7610303043e30",
      "initialVendoredSha256": "0a0559e22a0415b0b5e8e757cf4fecf904ded943ccd7a9fd9ab136c62bf93bae",
      "currentSourceSha256": "0a0559e22a0415b0b5e8e757cf4fecf904ded943ccd7a9fd9ab136c62bf93bae"
    },
    "HexMatrix.Lattice": {
      "upstreamSourceSha256": "c1bf513604e7b537282d54fcc0dfbea9a8f81e3726d23c9d1fe0a32f4ea39b1e",
      "initialVendoredSha256": "fb17b9c39b552c296055a834f2e87230ad79df31f373896aa0fa6ece95386bb1",
      "currentSourceSha256": "fb17b9c39b552c296055a834f2e87230ad79df31f373896aa0fa6ece95386bb1"
    },
    "HexMatrix.Lists": {
      "upstreamSourceSha256": "cf563e5ed5860a6a9366636a798f455fbd78c748bddd194232273ebd2c081c5d",
      "initialVendoredSha256": "8684f6d7daed19edb1eb73980fb4cc81ff42b23bdb499e7c41980463057f5cf3",
      "currentSourceSha256": "8684f6d7daed19edb1eb73980fb4cc81ff42b23bdb499e7c41980463057f5cf3"
    },
    "HexMatrix.MatrixAlgebra": {
      "upstreamSourceSha256": "fd22838a18c560e1becb14f04e534c8471a8dfe2e3a127c84510e0961a90201f",
      "initialVendoredSha256": "9e258109a62e50a8ca91adf1374e9e55cf719fcd914bad7a130623de01cea2e1",
      "currentSourceSha256": "9e258109a62e50a8ca91adf1374e9e55cf719fcd914bad7a130623de01cea2e1"
    },
    "HexMatrix.Notation": {
      "upstreamSourceSha256": "2e8c17ab502092dc7602f693ff2b4d79e025ba7a3afbb504c1e1d1929923bd0f",
      "initialVendoredSha256": "e3eea98411f8d27d9638105ba9354754a4467f683b1fa70407dd3938256a46aa",
      "currentSourceSha256": "e3eea98411f8d27d9638105ba9354754a4467f683b1fa70407dd3938256a46aa"
    },
    "HexMatrix.Packed": {
      "upstreamSourceSha256": "5e65290be61b593fa3e35df77e5a8d0ddbf6fdc22825c9fe738cff1931c4433e",
      "initialVendoredSha256": "155f912fd13821437806a12ee0f6d58602a7fd2c50b1234bdabc289cb7415b91",
      "currentSourceSha256": "155f912fd13821437806a12ee0f6d58602a7fd2c50b1234bdabc289cb7415b91"
    },
    "HexMatrix.Pad": {
      "upstreamSourceSha256": "0f8f79aea0f8fc46ddbaf0f9c362f30875200dbe9a2391ef83bbb9210a4741d2",
      "initialVendoredSha256": "51d2367d6b1b10a5b389437925fc3a42341b67c9f849088f74820d4cb2828357",
      "currentSourceSha256": "51d2367d6b1b10a5b389437925fc3a42341b67c9f849088f74820d4cb2828357"
    },
    "HexMatrix.Region": {
      "upstreamSourceSha256": "484915f4a0eeb13e541cef289292f5ef57040a65d6c06ca8cd75119ae65de529",
      "initialVendoredSha256": "c9093f69da3ea0523522e4e4ce4b35db2ee705a619b0b7f0443ab9f787a94c89",
      "currentSourceSha256": "c9093f69da3ea0523522e4e4ce4b35db2ee705a619b0b7f0443ab9f787a94c89"
    },
    "HexMatrix.Scaled": {
      "upstreamSourceSha256": "2fa3ff61245baf288f62084eddf093db5429c7fac1b319c6540111ddb9db62e1",
      "initialVendoredSha256": "d271ebff3f548a9b5c1b2bbc0950c0c09cbecbc02f8602ffe7a80ab35ffc8054",
      "currentSourceSha256": "d271ebff3f548a9b5c1b2bbc0950c0c09cbecbc02f8602ffe7a80ab35ffc8054"
    },
    "HexMatrix.Strassen": {
      "upstreamSourceSha256": "7d957ca56a34da95bbb390fc9957ffdfa2997f4453352ef32cd6a7654b1d3a1f",
      "initialVendoredSha256": "60f8d576e27577faec14f7df135377afda505c4c0db49c4c305ddb0a39e8e918",
      "currentSourceSha256": "60f8d576e27577faec14f7df135377afda505c4c0db49c4c305ddb0a39e8e918"
    },
    "HexMatrix.Submatrix": {
      "upstreamSourceSha256": "63fcb59c82fe5affeb9482e681324803a54ba68965e79bbd77a66e06c1aafbaf",
      "initialVendoredSha256": "390201afcf8d32d99f59d53aeecf8d67805d0e44c81b6db0a9e260b75d71b264",
      "currentSourceSha256": "390201afcf8d32d99f59d53aeecf8d67805d0e44c81b6db0a9e260b75d71b264"
    },
    "HexMatrix.Vector.Insert": {
      "upstreamSourceSha256": "8e8987345a632357a3fd8b83ee0ed7ba308e075c6f6b3eee20bb02216431fc12",
      "initialVendoredSha256": "2c0796997ac66e6e9fe2b19aed7655df9891fb73478cb1726f014be326f2ec91",
      "currentSourceSha256": "2c0796997ac66e6e9fe2b19aed7655df9891fb73478cb1726f014be326f2ec91"
    },
    "HexMatrix.Winograd": {
      "upstreamSourceSha256": "adaa13dad552aa547d3ecfbad1335f5a3ba5aed36d793109d5a9bdd022522ae4",
      "initialVendoredSha256": "be8c466be0db44be0e2c1623a25fca34c01f3d54ef10715a37ecbdf2a12e9fad",
      "currentSourceSha256": "be8c466be0db44be0e2c1623a25fca34c01f3d54ef10715a37ecbdf2a12e9fad"
    },
    "HexMatrixTheory.Basic": {
      "upstreamSourceSha256": "5ad1b6fa79bee8bd16c630028ff52f8056a0593ef4a204f3b1bea7108f3fc176",
      "initialVendoredSha256": "d82e207d3cd318c94512a7d8569f9d54804262f5b57bf30a282e485a45f6cc05",
      "currentSourceSha256": "d82e207d3cd318c94512a7d8569f9d54804262f5b57bf30a282e485a45f6cc05"
    },
    "HexMatrixTheory.Literal": {
      "upstreamSourceSha256": "af627a774ea15170de9b18e231e5ed5e82e1b80f3bb2e2cdb2c5f42b5da56d59",
      "initialVendoredSha256": "f73dbc299fbb2383ab805553bded2589901d0a41aff214fab9144932aa42fe9d",
      "currentSourceSha256": "f73dbc299fbb2383ab805553bded2589901d0a41aff214fab9144932aa42fe9d"
    },
    "HexMatrixTheory.Packed": {
      "upstreamSourceSha256": "57de62e432762ef1b9999703fdf81623203a2d84ca33864310f5f1ad7230378d",
      "initialVendoredSha256": "ac67e4d0a343cbb878725ab9dd917b747343cfebc322430af8795db61430462a",
      "currentSourceSha256": "ac67e4d0a343cbb878725ab9dd917b747343cfebc322430af8795db61430462a"
    },
    "HexMatrixTheory.Submatrix": {
      "upstreamSourceSha256": "a08d550839785282a5083c03124d639a72f42d102ecb0a27c90e7eb29dce8a3f",
      "initialVendoredSha256": "582326f238f5ea80ff83940928c6ecbf23745c72f54201b3bfcfcb7e88ec5e7f",
      "currentSourceSha256": "582326f238f5ea80ff83940928c6ecbf23745c72f54201b3bfcfcb7e88ec5e7f"
    },
    "HexMatrixTheory.Vector": {
      "upstreamSourceSha256": "a0c8b6e7c7dce3ad1080436e9dc34c5bfcc3c13fccc727792e9f83ef0aa7c491",
      "initialVendoredSha256": "b40697c40e4e25cf16897b8971e493c7d1a3b11b3f0baf582ba2e1dd151b06d2",
      "currentSourceSha256": "b40697c40e4e25cf16897b8971e493c7d1a3b11b3f0baf582ba2e1dd151b06d2"
    },
    "HexRowReduce": {
      "upstreamSourceSha256": "0fd3a17f41b41c95ded9fc3d9e5a4e93d6cac7459ce497cb4b06c8359a1f85ed",
      "initialVendoredSha256": "352b2579ebc83879b50319c970db2c80bedc18eefaf0306235952dab0f5fab5a",
      "currentSourceSha256": "352b2579ebc83879b50319c970db2c80bedc18eefaf0306235952dab0f5fab5a"
    },
    "HexRowReduce.Api": {
      "upstreamSourceSha256": "4bd60e5a0b5bb95702459b7d019d4bc5243135ce80329f6161dd70eabd8264bb",
      "initialVendoredSha256": "9621f73b0993a0f8b5b30aa90c4321dcd0fd261cafaa230310937aef1439a21c",
      "currentSourceSha256": "9621f73b0993a0f8b5b30aa90c4321dcd0fd261cafaa230310937aef1439a21c"
    },
    "HexRowReduce.Inverse": {
      "upstreamSourceSha256": "78d35ec2bb92eb2df15e343d5973ed6e3b183f1696ed1a0f791824590d16ceb8",
      "initialVendoredSha256": "7c9113595852c42063416199bbbc0828050c020d6b65d1c5f532f5b4324474fa",
      "currentSourceSha256": "7c9113595852c42063416199bbbc0828050c020d6b65d1c5f532f5b4324474fa"
    },
    "HexRowReduce.Kernel": {
      "upstreamSourceSha256": "6857dee3aaabd088460386cac8b474ed598c07245cf8a5c0d93a7c8809c2715f",
      "initialVendoredSha256": "5a3f8d03f0f8accb3a6cdb6809a3e26209171aa45dc85a21a0f5cc906d47ffca",
      "currentSourceSha256": "5a3f8d03f0f8accb3a6cdb6809a3e26209171aa45dc85a21a0f5cc906d47ffca"
    },
    "HexRowReduce.Loop": {
      "upstreamSourceSha256": "9fd6163b40b840447302553bc6d9bfaca010a69a9245fc484f83bae8c47802c0",
      "initialVendoredSha256": "e850c2583f41f53cd81f703247edecdbbcb1fb7201eb8b376bee0edf5c4985ef",
      "currentSourceSha256": "e850c2583f41f53cd81f703247edecdbbcb1fb7201eb8b376bee0edf5c4985ef"
    },
    "HexRowReduce.Nullspace": {
      "upstreamSourceSha256": "0953f8ab82ea4916d3f0d4947c1f584983193b7026b6af6c31065e4a6473e0c7",
      "initialVendoredSha256": "3fdcaef4b5e8a1624b225f9cc88e2eb3f95430f0931a5c64a06e242290ca7f20",
      "currentSourceSha256": "3fdcaef4b5e8a1624b225f9cc88e2eb3f95430f0931a5c64a06e242290ca7f20"
    },
    "HexRowReduce.Pivot": {
      "upstreamSourceSha256": "bc0e6b4b6ad04e4e0495ba5787406737afe42e99f7196c7a0a44b51cf1c355e3",
      "initialVendoredSha256": "d63a55b336c31c79780e7b0e74e0fa0447657815e6fda959c55bbed624faa5c2",
      "currentSourceSha256": "d63a55b336c31c79780e7b0e74e0fa0447657815e6fda959c55bbed624faa5c2"
    },
    "HexRowReduce.RowEchelon": {
      "upstreamSourceSha256": "065c06ee60d7e038666b7a8811dd5a2408d5b7f0ef09ec2c77e8816602b2e5d1",
      "initialVendoredSha256": "df98b00da3f467fdedc3721a5de2045c37a7114201e4cf66166d732265797475",
      "currentSourceSha256": "df98b00da3f467fdedc3721a5de2045c37a7114201e4cf66166d732265797475"
    },
    "HexRowReduce.RowEchelon.Contracts": {
      "upstreamSourceSha256": "01a161bbd8e64f8820f26e444942b98b90e0e3934894fbb925dc425809dfab50",
      "initialVendoredSha256": "2bdde5315dfc1f3e7d186cbc01e8fcdc4fe6d3344150336691b844f8450a57b4",
      "currentSourceSha256": "2bdde5315dfc1f3e7d186cbc01e8fcdc4fe6d3344150336691b844f8450a57b4"
    },
    "HexRowReduce.RowEchelon.Elementary": {
      "upstreamSourceSha256": "259be162fce1b0a82765f4cd01edd339e7866d7a398dcc71a994f1fac4bdf090",
      "initialVendoredSha256": "4002810fad9f4fd278de3c11ff5adfe5105119d7571dc0ff7a3396ee75c30cad",
      "currentSourceSha256": "4002810fad9f4fd278de3c11ff5adfe5105119d7571dc0ff7a3396ee75c30cad"
    },
    "HexRowReduce.Solve": {
      "upstreamSourceSha256": "27ecd9602eff30769b6f59dbbc29bbd064e65ab169075c50800b21d33b6e59dd",
      "initialVendoredSha256": "03c9c7150d43eef7b39feb98e82f2bca4f1ca335709c40caac47ff96397d7a33",
      "currentSourceSha256": "03c9c7150d43eef7b39feb98e82f2bca4f1ca335709c40caac47ff96397d7a33"
    },
    "HexRowReduce.Span": {
      "upstreamSourceSha256": "a7eb4ed673fff9c62df21a4ea64bd8b46473d3fbf780855ab6a406e0ae8f00a6",
      "initialVendoredSha256": "d7364976978d14101f47db407a5621f36a75dd2dc4f5119ce888f94f9dcced80",
      "currentSourceSha256": "d7364976978d14101f47db407a5621f36a75dd2dc4f5119ce888f94f9dcced80"
    },
    "HexRowReduce.Witness": {
      "upstreamSourceSha256": "39ab732602e5a6d82ca28d7a1de7c0a439d64147bb31cd907f9b2c2da15706f4",
      "initialVendoredSha256": "399c4c594c7736b423ee3c72d4b7d231d9dc2f33b69b387fecdcb873fab1d39f",
      "currentSourceSha256": "399c4c594c7736b423ee3c72d4b7d231d9dc2f33b69b387fecdcb873fab1d39f"
    },
    "HexRowReduceTheory.RankSpanNullspace": {
      "upstreamSourceSha256": "41e5969431794f832ebf45e51bea29aeb25608a950daef43538fbc2af1abd006",
      "initialVendoredSha256": "4ab63241fe121ffd77f61f03ad2c9792446fe8b4e71029469563819cabc48e39",
      "currentSourceSha256": "4ab63241fe121ffd77f61f03ad2c9792446fe8b4e71029469563819cabc48e39"
    }
  }
}
```
