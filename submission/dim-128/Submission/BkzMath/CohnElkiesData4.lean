import Submission.BkzMath.CohnElkiesPacked

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.CohnElkiesData

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesFast

private def ceCert_39 : CeCertSlimI :=
  ceSlim% 39 586 16 32 36 "lID3xKgui/f1VNjqbFB/7WhAbGGs0k6GAFk8WoOgQe,-nvO5SmOsoEaqOaUVkW3KwJk/+swl/rdpbnm5mGzrG,-1HXMZfZWQHAuyzVtNmTsODVLUJUF4S3CUm3hUkRgq,2ky95i249otgqC1sDg7H1U6JnODoP4fo1B4O03h+,3OxF21ZvbMwyLWj71meU8f6qO/Ivq/21b/9HYH+,-6mfGBu0VrMPwO8PDT+j9l+WwknR5TLZg/gI996,-5p6SmUCxAqL+7flXifW9CjKGvBdTV2Sl7mNfe,bcCZjqgEvDhHUByya5nKg1XWBsB0EwOJMOpa,5qSmPcG/NI7RSx8k1phH8AyeN9RXyhkhlaZ,-er+TB80YzucRABcW0iqmXo79aRbObpkNmU,-41joKUv6LL2peIiACs2rdLzmR5VFCnh97,eHqo0YSbbiu+PGb7ktGgtK84bUTeIsyJ,29uD9PVAyDFD97k8Qg2eCJt2ewuNmTQ,-cc/LzFjO70a8vEDgf7SFUQQb3ZKg/C,-I5hQIsrErRvZ53Tz3Ry6beoSKv97,8xzFU383rPoWYFYLqjsGliMzLGV7,-4SZiNj41g+RaNnHTj+QbsjbcRv,-53ObjxuUn61mn3nr3qigG1az5d,iUulAAdyh1l75sYlIEU7WilJ,2ASoIiURb5055gNIryBMH5Pq,-g7L0ehN4bxMEB5AHYuLOfl,-17IxyS9basB6wPIi3mlCgM,9kSOmVw12+6hGESKKsLW,qtPIXlyNA+s9Bv4G5sz,-4boZgGpbXYoQU6N+Wa,-83DVQVy3R0u7wCXma,1u7HOCxLmemFw+kG,1YpTivvc0eYP767,-pPgrabdIVkEZ3,-lgliA/1cxuOw,4ZGxzUx9q6a,22UkTZ4bxv,-yo9i+LSa,29WumTj"
    (⟨18446744073709551616, (ceList% "-j4qUgHb,1oIWxxk8,1Zo7I+sM,-aJtFu6CZ,-3BvFx0d+,ooZ8ofhE,1o6I/J3l,-nLymNYu3,2iWt4cCn,aXmfab52,-2ktIt0ux,-2fDocvKl,It0D2Td,9oocJpU,-40fuPbA,1evsHO,400000"), (ceList% "-igwo15P,-UGMQsJa,4/IdWqDe,3s2y7E8c,-i3w6/qdr,-3fZgdpUk,q6iigBvZ,-/1hRNXW,-hIOrGgf6,2WqnRae8,5F80+NZS,-1rF8q6vQ,-JRBOLHE,eTssDuD,13JN4Kf,-tFHkxv,0"), (ceList% "2LhGbS22Hw0000000000000000000000000000000000000000000000000,29WumIXxlE0000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-1wlvvT,-2bDvSn4,-ad0rFR6,12slMgh6,g1JCS9C,-4fyPOhHW,1sHTUcKz,5+et9xr3,-3HqB9x0Z,-3ale1awr,2Tieyy4j,jhi4auX,-N/pvhqQ,9JUQHdc,2u1Kl4I,-VPoOdc,400000"), (ceList% "42IM9f,3Sn6uaW,-hma1AlX,-m6CY6yR,2neKJe9d,-nV+EfVH,-5EEioVdW,2UL9WIrI,52lHUvZ0,-3HKrmJsJ,-1tZBU9qu,1ItElswI,-7Lh/kzm,-eu7I4My,4sd96yv,-nT44hG,0"), (ceList% "1O3rqCjXF800000000000000000000000000000000000000000000000000000,1F4cJhweCg00000000000000000000000000000000000000000000000000000")⟩)
    (⟨68719476736, (ceList% "iKdR,4nj1R,-9CGYw,-4daA/G,-gcPUlb,-kKrxTx,ahkCMh,XJo5Ak,18z2146,FGx88N,9OJVlL,-1evMAl,-1cNXTY,-eU7zp,-R6Cd,1000"), (ceList% "-13p6,4V6dZ,Y88Uv,2FuSu3,-42eWPQ,-wNfL+1,-1015VwY,-QTBSjr,-57WQRH,pLZaw4,lTwT88,892Tah,1rB3UW,5f3Z5,-cM1J,0"), (ceList% "F0HNao+No00000000000000000000000000000000000000000000000000000,aX/haW2ilw00000000000000000000000000000000000000000000000000000,bP2Q+lax8w00000000000000000000000000000000000000000000000000000,23NNvAPzs800000000000000000000000000000000000000000000000000000")⟩)

theorem ceBound_39
    (R : _root_.Matrix (Fin 39) (Fin 39) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 39, 0 < R i i) :
    ∃ v : Fin 39 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 39, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((578702 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 39, R i i ^ 2) ^ ((1 : ℝ) / (39 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_39 578702 100000 (by decide) R hupper hdiag

private def ceCert_40 : CeCertSlimI :=
  ceSlim% 40 641 16 29 37 "177JQ8gJWg9hktnz+9ejClsI3/rm4+f000000000000,-2ILoLEYPTBHEybOLNOxX137BB6EOd4O00000000000,-2FdLinymIud99HVdU2k50cOk1ku3QnI0000000000,cXYWOHs/VI6NlA8HLhIKQxOva1PI710000000000,-2LFCphkC9o402cNKe59KrEIr1v/E3w000000000,-qrku6wRRYPymJPS+5nCSsVaYNf7w4000000000,ihpHi22HbObfBqZs6o4N/0fIPbUq000000000,w+xrz6P9XwyJEibSVnw5Tb7Rtvv000000000,-AVUsqXsNiVhpPTv5sBIMdzwBIdg00000000,-r1nGU4MWy5AVE9NLLuIkvEfxUu00000000,L7sabytcKWGkvzc+fJRLiYSPT00000000,dIEp0rm6buifLd7sFNm5fHLuw0000000,-IADtvX2Pl4tg1duTyShl5xZ80000000,-1iKbkG4M4Xe4fJ9dfp06Hugg000000,xcicy6GC2Hln5LY1+PPGhDy000000,-5dNcniGT542Xw2L9ubPKum000000,-k8ydlwzRSkoKYsVS/nY4fw00000,6idHg0giSFuoZrPMbDbVK00000,a51w3ZthtxA15WzohJmF00000,-4CqG/zXoiXJBqgZZ0jcM0000,-4bMywpnBjRE+BwFt7x00000,2yYvOqNQaeMuWAui9a0000,1raqQwV2L2dbwX6tz0000,-17LxH4swXh/WExQ2M000,-oUKpeSzVEd24FHO000,pAGszxy52QlSZIw00,58YTwZHS0T4IHE00,-7g4gmptUCag3a00,-Jyavh0AlpDV00,1BhiYspOFVnG0,2OCRUZZ6+N0,-fnmqDcECm0,99mBzdUo,1k97ElW/"
    (⟨18446744073709551616, (ceList% "-JJJXtrM,1m1QINbe,6z4liB/Q,-aabJ+g72,-hLcv1MEw,kvhu+qRH,jOZJypZ5,-i9JRVWYA,-9Ydk7mYY,8lzeoPaQ,26z4MNC6,-20nPHniR,-5mMYocS,e5frN40,-1k1eqBW,-rq78U7,400000"), (ceList% "-iHNn4f4,-2AknolqX,518hQLK+,cHZ4dETq,-f/pce6Np,-kQeC6P41,kOFImnxr,ffTkRyk/,-dpI/Os1w,-59sTh/2a,4wgl+yHy,EUCFNGM,-Lyg2sLe,1izBfuK,2WeT7yu,-p0KF5D,0"), (ceList% "1vvMqLJD2M0000000000000000000000000000000000000000000000000,3h7cLSd8H00000000000000000000000000000000000000000000000000000")⟩)
    (⟨75557863725914323419136, (ceList% "-2jFw6Uc,-9PC0niO,1Lt10Lmo,4VDM92KD,-lBDwu9SG,-aD4s9bfY,115Y1rjTs,-67MNCHyT,-1bWbLzSwU,rJthOukW,B9FhI01A,-l1VahCvQ,-5W9ddxw+,5yAZoFq0,-mvt5O56,-nrX57Eh,4000000"), (ceList% "2Z8y/TE,-8cwyx1T,-21RP6Pbl,6RqTqWa+,9aX3MwgI,-F8vDcUUI,-3zmNPBP+,1enG6euVo,-lboMVsq7,-Z14RLyr/,rIQVYDkc,iHGGF5Xd,-bXp0cFss,-/m/oJQO,1DszpfQ+,-fX3IZHI,0"), (ceList% "2UuzpYZ/Wo000000000000000000000000000000000000000000000000000000,2ukFungC7U000000000000000000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "21T,2z7F,p1up,EmLq,-4EDHR,-jTibj,-qzsJ/,-3o/eD,oAYSg,nDS9m,7rsZ5,-l0B3,-zujD,-32Pc,CH+,400"), (ceList% "-7GR,-1eGo,bq7o,2i38j,6XS39,2R4YE,-lxwoC,-FRGzj,-s0E1k,-174so,7lNlV,33Af8,donO,-5pX+,-JvE,0"), (ceList% "61uUAEm+g0000000000000000000000000000000000000000000000000000000,1nU1Ag4BWI0000000000000000000000000000000000000000000000000000000,x9rH2mLhK0000000000000000000000000000000000000000000000000000000,2x1oKBGFD8000000000000000000000000000000000000000000000000000000")⟩)

theorem ceBound_40
    (R : _root_.Matrix (Fin 40) (Fin 40) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 40, 0 < R i i) :
    ∃ v : Fin 40 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 40, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((590095 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 40, R i i ^ 2) ^ ((1 : ℝ) / (40 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_40 590095 100000 (by decide) R hupper hdiag

private def ceCert_41 : CeCertSlimI :=
  ceSlim% 41 535 16 33 45 "gnAg9Vy2DAWbOFfanQ/VPDyRR/z2n2nrjLh+Lj45J5,oMTt9TrcdSIywNUG+b2VouR3H5+uJbXHiv8msSd9h,-15UjQ7/RZgalGLorArvcirvyevT30AGIc23WyExVd,-1NIa/QP5Ibgys/RfI4pqCz8xfPNJTBFMfk4jg9l0,2qeneBaOoXaeJksdMg82sPPTi5SmX6rtrNM9Ph2,4w8MdUUOQtBWgzoQSzWcy1ZRxgsnG7YeE6jKTU,-3bImxNYEwDnI5NaLFCXL2WD3j2ySVZjH9BVPj,-7AOFRTGzIhNwLd1usQOO5BzAb9fNJPGQ54Bw,2El/EuWhiW7xoFH9/7lw8nkFkq4NeTLES4D,9vasT/kjPfwHC6XQfov/TT/kli10MCJsf0,-Tvlx5LPPNXElGq67RbomabpLXx04vCx/,-9bC+W1kuWaYnaFuirN9cTPhqYbT85IWG,-+7iPYQGSDgTg0jEefjnUcT+uTbJYEH,76cHjT9W6jBs7eypCdA5lUp6BFgd9Z,1/JwATzeonL4SFhk6BJkRMymUYW0W,-4poGTo6HHqzYQdTOyHrZTNiTbukM,-201N19/74qwzRSbbc0P95eF2MyU,2bLb2yYQ+1VcGpCnvisBu65gE3,1s7vfehS8ObqWmqL3PbMPPkml,-Ro1aoDCJLsjJjKUhr5p2KRo,-P3FnMmocLlqacu717SHkaT,eg24iUiKiYF35/9yINONv,msMe9HjJZaiX8Q6yOC9V,-1pC9ooAKnXiKtRc9gJS,-7Fs5DJpTOkzS/Z66+s,-S2cZXXPAT90WwtQZ,1XL6dbS1HjCtYxm5,yjQhi801TNn5ig,-jXRXpuRqOZAw1,-9CK9CcihDZyV,1cCkOrE6SZM,1p0Q/3gWyl,fJeKvsIO,+SHRoC"
    (⟨18446744073709551616, (ceList% "aZSuGqG,1jBM4Jy,-39/P3rH9,3a8HAMYn,amOC1L4r,-dVh47UOj,-aAm+Sy64,knEERyBf,TdX8O6m,-c1QVGCTl,3EDf9Ej1,2jc9FS7A,-1pLjtRgm,6SC95YQ,4Haqh4L,-1594G0s,400000"), (ceList% "-7096/J/,Xl4l71/,-HLxuxSR,-6svtcH0J,84ZbilRp,c8wXtoz+,-j925FE6D,-6ifro4aL,hB4qwe69,-2xLSYOk1,-6dtr/Ei5,2KBLc46z,mo+aJNx,-tg5EVgF,6BWasxq,-uO1hQk,0"), (ceList% "oOfim5iGq00000000000000000000000000000000000000000000000000,2JxdpcrIco0000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-34eFGy,-4wZpvF,2m6c8Nx,-1EfsK4s,-i86lEdZ,hS0jN3K,O8HNfLw,-TMUoUj6,-T3yicjY,18VGMuKM,hgtcpLk,-DSjr5Ll,57m07Uc,6VOittE,-23TCyGW,-6PYJD7,400000"), (ceList% "2AjtyF,-sfWsNS,9CbCdU,7vZ9QFw,-6WxEj13,-y6YuQPP,zleU21C,XmcZCND,-16rlz9Jv,-C0RLsVg,YPozFaO,1k00lZq,-j/DSKJ0,4uvG3as,1pSxSri,-rj1DK0,0"), (ceList% "eLJRF4uQS0000000000000000000000000000000000000000000000000000000,isrr+9anI0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_41
    (R : _root_.Matrix (Fin 41) (Fin 41) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 41, 0 < R i i) :
    ∃ v : Fin 41 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 41, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((602837 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 41, R i i ^ 2) ^ ((1 : ℝ) / (41 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_41 602837 100000 (by decide) R hupper hdiag

private def ceCert_42 : CeCertSlimI :=
  ceSlim% 42 591 16 31 39 "aOFSKBIoo/TBjYhXdOUBy6DImuJD4axw0000000000,-OoI3SVlnTkRDYt5QKJj5AL1WNtUcjY0000000000,-US211q9MhLbELa9PjmSyw8Yq5RLi840000000000,cgz4yW3DUf8MJXzcPAiQbNFbyknSyw000000000,2kBwTn5rTk3hxpIp4mAx5u4zSuVWLI000000000,-AWx54sPJ/1rhN4fjrtF0NQ9U1EBn000000000,-414AXQRG7U3r4QxLBGvNm9jESBKg000000000,10SJq5HXFlbCVXuChNCf6YD5pfRw00000000,5dbwkJZdLf9Xl1tDMInr5EUVoVi00000000,-1deIA73gycmPUTzJ0IOTEYzbPt00000000,-5nqUAUuHWh2sKXiJq+MNCaJV+00000000,14Qoj2pha71atPRccx3Vh/pA40000000,4ACL6wBC7FnmPz7pkRF+byEis000000,-KyY3e/Gra4CLlDzYun3T/ng000000,-3iq/v0dqiadIzj15HzHhIeK000000,nV5C+wr7/1nmoZCqXgM67M00000,21CtyKNrQyG+Nlx3PH/Fu600000,-8iTkbTPyKcZUfWk3Y3QT00000,-14LD1XQFT0guIuGKM9pUM0000,YBzkEovkLr1k53sZ5E0000,vvRmjw5INjX4JC1wmtw000,1djKzFGbK/53p864a0000,-cp3LmAQKFqpyOfznc000,-17HmK94B55tmYx1S000,49b4+F5OOv9T2vJw00,Cl44p+DmARwlVM00,-19mb2VN5erCfGI00,-eCtd+397hDXp00,g5Trxkf/xT1M0,49KWrk81JL50,-2ye+J5kADSw,-PFTOgrZ/o,eNQYtrgJ,5VCd4g3"
    (⟨18446744073709551616, (ceList% "4kaBHES,-Xd5GqRf,TymXUEZ,5AgiEbxm,-5OHE0RPT,-a2wipkYo,b38vMzfM,6X0LtgX6,-9gGz9+F/,-1gK5YlFJ,3Cmf1guC,-uKrUC2m,-zl5Mz+n,bhaMgpp,DBwYyC,-DnD7rf,400000"), (ceList% "e25tfMa,-4zKSarW,-2TJ8kT6a,2DjByIj8,8oYRNxaf,-8TV3GOBT,-9fUIjU43,be0PH5CS,3Np1XlBS,-6sn0+/rR,40QQE/P,1DUL2ia5,-mSV67DS,-7F66AHB,3jHdHeZ,-kKr84q,0"), (ceList% "5OTXJZ5/fw0000000000000000000000000000000000000000000000000,24s583oC300000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "32KW4r,-NscDZf,1SCdgMB,897GS5d,-n4x7Mqn,-kwj6mJl,17ltMETE,apdboR3,-1pgpqHp8,hjikbf4,Mlf5+oU,-kdMgvfM,-8/8seJU,6eFHTc9,-hAVAJe,-p7sN1X,400000"), (ceList% "2btWii,-dKvQS3,-38rCOPR,8I4jsqU,fF6IYvi,-JKHAkbe,-jV3DhHP,1nSYSFUB,-4Qj9xfw,-19r1JF9+,n7j3k5Z,p0kYsys,-c+LaZ/u,-1MuzIf6,1+eVsx6,-iOAIDk,0"), (ceList% "10u2WkMw9o000000000000000000000000000000000000000000000000000000,/4LEBw79U000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_42
    (R : _root_.Matrix (Fin 42) (Fin 42) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 42, 0 < R i i) :
    ∃ v : Fin 42 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 42, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((613538 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 42, R i i ^ 2) ^ ((1 : ℝ) / (42 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_42 613538 100000 (by decide) R hupper hdiag

private def ceCert_43 : CeCertSlimI :=
  ceSlim% 43 571 16 33 43 "+np+iCP2PZTKd+KWgvMHuagh87txukdGO3HXKL6BAU,ZrEZ8KSMFZ4P56BDjK5AR+J4Y28uqA2+T74uAgVo9,-4AvC7wr/wsKXUA5H8J+QpUOH15WNDEk407oCr+xn9,-4c0YXyC19jAHhUFitDE8D2xnYPmYMlFNNKgFxIg3,b30mB0QT9ds2ZOKu4lhV/zu4jHqfGCry/ve3IKD,ajmPjh1QeC2MF53AF28+NDbsYKPIs3jprlmOaL,-hk3iyHk9El5H5nPdvVtxaLg0o/DtSnygEgauG,-hebfAlOM8/xMuobK5vrUHmS+5HDJ/NOT87bL,jMrpkuZZ3VMwsKa9eOcek/aS410/+xxHT4c,lQxiOMq+//wWkg2XOwK4iWs8/h9l3a71wF,-h5O1qEcUBCE6EgGCDEMZSGxwg8p87pTns,-lQ7UDiCQT2buRuWNyWe4FebtdoXjeoAH,bts6XvKvoCLIXoYT0yJW+fYOlX+JaLB,hPvghu6ziOPojNfkahR8uAjoARv+nv,-5QToNY1nRvlxfLk5od4mdvgjFQPu9,-c1lMLH5asHU2CTvfdihZ3xpQrMSd,23Tmm3BfY66EhjuhPyu8C3FgV++,6ODsiH7i9U/6BqkEGsRu/ZwLQ8,-iFmpHKCsDOZrYbrsTxY3uYRo,-3dxtQCitZT5HKDbsIT5WKkRz,-doZIXxbiJ1e0/4u7gfD1uD,1hl+VrLo3ge9g14UdN813T,d1JV3bwg3jl1EQG9A9id,-qAeVYNiqKQjTWTMmfra,-6wWNLLRLjX5xfs1cL9,729rT5R4gsjQdHV7I,2gAAhAFPANWwb/zM,-1srtCEjL9zDRNJJ,-zktqRlWZMJKX3,e0qVp1ZUv4Ss,5FfXe/mh+DF,-1nNSTdOoPB,-r3/l5WlI,6hXV/sr"
    (⟨18446744073709551616, (ceList% "-1eRB9jW,-yvL3yIY,1IO30IN+,2eDBTSTT,-7C6uwWaz,-1XegG/yw,bO8QEpnr,-1plq74xH,-7/UFxPIV,2DfOzMyN,2kWnlUB4,-1aVEOUmt,-clda2+a,buD0mFX,-Ss9jZt,-rh9CvU,400000"), (ceList% "aoD4YAc,-qluvvoV,-1tInzN2r,44aHevRt,2A7ny0Yg,-apoc46WY,-aoGFopv,aNIDl9+s,-2BiODBta,-4XS4LLjV,1+D9vLkh,TpgEOhp,-wGlpLk0,-Ha6ec8,2tBMXrs,-kXxjGA,0"), (ceList% "1Cg7+qTY7M00000000000000000000000000000000000000000000000000,hlCCqaR/O00000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "4sjRKF,-xEuFMZ,-zyv5dK,962IvmT,-4eaElYS,-E0cEX/W,v7yCPXc,11/Vy3Ae,-122Lw0u1,-D3lyyEv,VbZ3BG7,-MV05SP,-i9FdpwB,5KK1FeX,LP4wSE,-zx2oI6,400000"), (ceList% "1Wckrs,eK1kF5,-2S29JS4,b1GhiW,m1a6tlD,-dU+GN3z,-Vp1iFJA,P0upvqn,WHDjMnN,-1541DVg+,-g1bumPT,BnszViB,-6LI4R1b,-5Jbgcvl,2wJEc5j,-iaw3Du,0"), (ceList% "nbX0BsH6p0000000000000000000000000000000000000000000000000000000,qjTeGTx2H0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_43
    (R : _root_.Matrix (Fin 43) (Fin 43) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 43, 0 < R i i) :
    ∃ v : Fin 43 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 43, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((626106 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 43, R i i ^ 2) ^ ((1 : ℝ) / (43 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_43 626106 100000 (by decide) R hupper hdiag

private def ceCert_44 : CeCertSlimI :=
  ceSlim% 44 614 16 31 40 "1qtRA8/tqnyvppYI6QSNsLugQ9ay1YM+00000000000,-5p/hhcWBg9thcqeJGr5vpOXGFK8bnKo0000000000,-77U8OZFUfUKf5Af8/ZxscpVFFCa0g0C0000000000,1mpOq11KcHmvbgrstBkhPmD0uJ0GHGE000000000,hPQx3z7ZJJ7E0vRk1467zF/cwXvPog000000000,-3Yvj7dMEDui6DrG+fWlNiTWiXCMtW000000000,-tusok8LZBk+ke3y7G0eo7FpLDvIZ000000000,6EYR7QWh/pi4639ERXr/d99EbhBk00000000,Ay2hsjtSqqVyj26PIdGVrGpBMTQ00000000,-7yuDRGuoDKJ11HVbH8LPXCmq9e00000000,-A16Phk+J71AKNTih4CCe2Gp1eM0000000,6n9NLogfNwcOgAl0UVcHpXID0g000000,tmcE4dmswPgudjwkIHGdmHmVo000000,-42QWwobHykdW1WAM5RI4TDqA000000,-kbLvaLaRqk3zlSQSU/QmJQz000000,1WMRrkCzzObhmcT57ahqmtw00000,bUQjrv5SnH668ljyIecCI000000,-B2kU3Ix2jXYT46+Rao3f00000,-61VcP3pcE00UvcW5YplYw0000,z3pIvdm4QrkfCrKIMa0000,2EX74ZltS6VdX8/2Mke0000,8357UuduG7J+HzXZJg000,-/pKsDwUti83ecf8B8000,-68/anSLPTld8pqla000,kbuqVt937HjNCs9000,2/JtxePwCO8a3T800,-5iP/U2r7Z+KM6Q00,-147tPomu1MR+RU0,15/jt6eSGf5/80,i0VaJ6A6al70,-ait992mqq20,-3fs1nOjAzY,T2kWCf9K,lsRmgr3"
    (⟨18446744073709551616, (ceList% "4okcmb9,-1i9sq38F,1G6MMsrE,6UQzix7e,-8UnbJv2M,-b5EkURXI,eYR35D8q,6xB3tXEy,-bfJrqRSP,-AlvwRge,3Ytn3N5x,-ItRhEN2,-yMCi02i,cd51R6R,qqjkHQ,-CA2GEI,400000"), (ceList% "l1QouhD,-gGx9h+L,-3NIx0rVg,4pvbWZXa,9QHEoiT3,-cKb90qOw,-9uV8k1sD,emQkDVPY,30ThGQm0,-7sqYjZwM,wL3x8jS,1IvCh3oz,-rfSkyKH,-70tZsH7,3l7vtA0,-laAxY7,0"), (ceList% "kHnAOGJmi00000000000000000000000000000000000000000000000000,7xwBhgzw2g0000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "2LN1La,-KAdfeM,2a/WRLF,6EBu/Bc,-n+OkTb3,-dkB/6/g,16eej/RQ,-1s2e/kI,-1j/BA7ie,oZsIHX4,Hjd+EoE,-lHIg+rD,-7nZulHl,658gA0J,-oHmIBc,-nLx+vj,400000"), (ceList% "2vwoU4,-jiWPYj,-2MmJfMb,9pexcB5,bQMv5YE,-K8TpVVl,-9AmyxOv,1ks+Qy5l,-fBIuoQv,-13uXVXxs,riePYR2,lLuSBxu,-db3PfLw,-1eD0f7D,1TXnQGZ,-iKruNU,0"), (ceList% "8ypSPOeQF0000000000000000000000000000000000000000000000000000000,8gOZsvweW0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_44
    (R : _root_.Matrix (Fin 44) (Fin 44) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 44, 0 < R i i) :
    ∃ v : Fin 44 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 44, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((637035 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 44, R i i ^ 2) ^ ((1 : ℝ) / (44 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_44 637035 100000 (by decide) R hupper hdiag

private def ceCert_45 : CeCertSlimI :=
  ceSlim% 45 609 16 33 42 "3BDWzzUkgzFV5iaTFXevA1sk9hZbzzKNZSIjugtCssq,1E/QuIGtHPlK85lvPR7RWbk6saksODdjKwgd2ic8eH,-ho2AwMK1vt9/QuG3jofkzuj4BuurosQjRtgVTNofl,-5WBa8XDPZ4CBAh5xQKSwsjqJ6WwAZA0K/mKKkbcs,GwI+k18kxAAWhHvJRsd6s1cRgCJnRZWZOt9ErVy,dhfcgMwZb08gpC6osNjm8NlN3+v5cefRMFQlbR,-14BTcTRqMedWrNXIdsdxDVUXqQkymF5iiFuI8M,-lsCQ/n94/mJvERkF7WvjrctGsWotDm6PvmK0,1iiu7nUzFZzNT8FZ8ntZezdbQWvdbJSZAX/I,rA6kyltiVvUq5KprZYFaAR9ptyY3z61DVM,-1dFM1oJhp4H1wk/CbTe6H6y90lVlf6q5Ui,-sFkBYshB3dlK8GNkfCw50fb7QPq+3yvu,XO7r/wCkwld4dp4hJ0dfH33RRPeZv+a,oI9lI3qGd79Y/WBnJS15fQnFzTF+SG,-Chv8prpbwhPu617T9p2pnGfc0O1XN,-hNQ01JZ7moWJJsw+bcEpi9FWo4k9,kEX1/oadt9gAGHmOQSOv1mx0mSn,aR2T7TV9reDWJskU2ead3NhJ9X,-9q8B7BfGaZ/7XGwXZYa+tvXGe,-5BIKKfE6tcSwWK7KHHBUaa5t,3DUWv33ibrjBC4kP3hTM9e3,2t3iUe6LABsbUspXHO6ORA,-1aGJrjhiTFM9XR0vv3lmf,-Wauag7aV6gC73zUwNdP,jLvEdGDEhiOZzQZV53,hZS60mjH6QC5h9Kfv,-48Oa6qHs1xyP/3mX,-4vJh1CPw1JRP5yx,Fusgk0K+i0VP9,UaWaXhbmQDAt,-4ja0sYAHz4d,-7J98dYlBht,e3Sak3je,CSSF4zk"
    (⟨4503599627370496, (ceList% "TOtCR,-xxaD62,10ktGI5,2RXZeCb,-5ni2twn,-4uZcgoa,9t6zc8J,27CHs8N,-7skbwk+,CRg8Ni,2IyPsAo,-LSOY+Y,-nq4lcA,b1zd5I,-3VTDm,-xAWSI,40000"), (ceList% "8q7A1U,-cCkCUB,-1zLv19q,2GQJSMg,44aEJDM,-7SDZuoj,-3Cdbqa2,9gJLjPm,rbI2l6,-50S6/6+,Wk7URv,1aN6Uw6,-qeO2Kl,-4mieRr,2ZlJsE,-lHMPQ,0"), (ceList% "pqxv3BFiC000000000000000000000000000000000000000000000000000,1HhkHjj6A000000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "2XbBCi,-xsHyEb,H1Ea7z,6UBQstP,-cBuGWNR,-nhFAYc+,K/bqimc,pNaf5Ef,-160orRra,-Ryrru7,Jvb1i7g,-ddqQJpN,-aGPqu4R,5M7oS4Q,-KRd7p,-rcmE54,400000"), (ceList% "28lNGK,-1id8w2,-2q/YmIZ,45Wh0eA,eS7mv3Q,-rqeUAfU,-sncSIWB,/mQk58l,eyX/2rh,-/5j5RQf,9QOVr+B,pYYVCTE,-apkmY1J,-2EiGhmr,21Mpcyl,-iohXuo,0"), (ceList% "17GBseddpc0000000000000000000000000000000000000000000000000000000,1aUzTzfJzk0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_45
    (R : _root_.Matrix (Fin 45) (Fin 45) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 45, 0 < R i i) :
    ∃ v : Fin 45 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 45, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((649504 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 45, R i i ^ 2) ^ ((1 : ℝ) / (45 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_45 649504 100000 (by decide) R hupper hdiag

private def ceCert_46 : CeCertSlimI :=
  ceSlim% 46 653 16 33 40 "9+i9DuAbwQc5gfNPFMJi7w5U6DXlqS82w0000000000,-5axAk9V5lfV8OstjkFjgdvmpbTHTTDOM0000000000,-KzyE1plUgUzPNSvJRsM2IWhTk14oCCK0000000000,uxozAfavCeIEMVg7t/bViH0QrCjlV/w000000000,1FmfnOShPYYz/ZqIKuAIU14LjySld3E000000000,-1bUCtlnsGqCD/Z+fv/aS3X2ue0daRO000000000,-2tr3QxzWB9Jmz6sfOGj/5FjkvHKpaw00000000,1TUptuml/cpi+/g9+kQU5kxskhc2M00000000,2Mc0BlAAJFG8byXgsUBbofeDol7w00000000,-29dAScEozvrZ4UIKhxZWN53XxbX00000000,-2tGI/iUl89jHk4AoeJIglZA0x/M0000000,1WJKIX+Pi/xxU4JLXkMwLUAY9D0000000,1Rq6giREp1aXN5ODPGLXJmjNNM000000,-1p4K4qzGfiMW7oObK4mi3yk9Y000000,-1aummM4TaFE2hbdVe4nqKOuS000000,RUN6uUXJP9h5/akg+xz7R5g00000,ES6kiRJuYa1vrqLgBFym0c00000,-rv7k+iIfxTxvHEoDjjtKW00000,-jvt0BD81qDiudMNMT7C8o0000,bVTRl0qnd3vdsD2fcxRg0000,86MiTJmlytGWFEiQbKA0000,-4mDS6zIc+3CTMbdj+E0000,-2WNNzNOIYZ0hVkbROs000,1l4eAC0hL52ILeMA4000,Vy8U+LNKdqcu9JFw00,-kYg6j9K3efBZBz000,-eNg4mrniRR6RSN00,3WDGF30ncEMuAM0,32lhYEO+ocR0Q0,-tdHoexh4vxC0,-sWJH4rWJ1Ig,Izok0w39E,2vzFhsNbi,mo+oDVj"
    (⟨18446744073709551616, (ceList% "KwY1l0,-1eu5h38Y,2ew8Qi5D,6vUZ76uY,-aljp47gY,-awqOfrxT,gEdseWlx,6cGlNaUq,-cjOcengz,-tzx/mNs,4l6Iu7vm,-LejY83L,-DfOzFWA,c/Hfbd7,HczNX6,-GcwLY8,400000"), (ceList% "lF5tcCG,-taOwO+v,-3Bgo5QZK,5mmX0Htz,9c2uVbBW,-erqkFHvE,-8XmXsCjr,fT89FKDT,2RLEKqM+,-8af9qgIp,zo7v/Wm,1TZnWOwT,-sx4AfF5,-8aiNasL,3z/NUN6,-lhApPB,0"), (ceList% "1EH46jC6TE00000000000000000000000000000000000000000000000000,ZPXWpTp+W00000000000000000000000000000000000000000000000000000")⟩)
    (⟨75557863725914323419136, (ceList% "ryVs1O,-t15Bz7l,6k/EDPhl,-8jDV+B74,-CsjUdKlF,SAwNzFTF,177TZ595n,-1FoyN3Vo6,-NjhBK0wA,1oi1AE5+s,7XduuDHy,-xY2ctSOm,3UJ+oKwo,5lIVeZPl,-1ds/yjHK,-ed9Q3u2,4000000"), (ceList% "3tDfYQP,-1xQab+3/,XgIU6bq,jT77015z,-oC3K++Zj,-WJWE4mdX,1jFAT0N7x,10/+poCjy,-1Hjl8zwz4,-pJbV49sk,ZHL26jgU,-1749r3FV,-fu2sE+da,2s/kYLfw,1jfJvJ5w,-jkkwdf/,0"), (ceList% "9uDzCaKVRw000000000000000000000000000000000000000000000000000000,8DZzycaX00000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_46
    (R : _root_.Matrix (Fin 46) (Fin 46) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 46, 0 < R i i) :
    ∃ v : Fin 46 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 46, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((661118 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 46, R i i ^ 2) ^ ((1 : ℝ) / (46 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_46 661118 100000 (by decide) R hupper hdiag

private def ceCert_47 : CeCertSlimI :=
  ceSlim% 47 647 16 32 41 "ch++Yd6lzR4IL79dY0nYO3bkuASxrpDabV9vqBvwiU6,-90vDQUNOQDXY7LyHGBhPDnu4u4XdgqpXKVJ6PETC9,-Wgtf72Zfuc1VwD4o5gbFGJQ+Tp8tQdHHMC6BVasr2,7fwbWjWKr2kR/HNS7n1oad5ZVe752v2cvxx21zy8,29pImSdvv7fDLZ9o9UlIR8it95JmaAXNdDODBSdK,-l27Y+tt/byw/TytN2KSDDtiR78AxJjxs2MtGSg,-3mvAePTlsfw/RNInaQG0klLLhL/09Uba4vbM8E,xnM2KdqP2zIi7usL4DMGN7n7ajaEq41oQWLJ,3WiwoqIhZ+ySufVv3h+7+WVTpomhOTq3wRkK,-yFHP6ZfMGraGA8HyXbpwxf/OIgcbPpzIgP,-3DXxIGqbYU1Trn7SJbJ/3k48HfTiw9JC59,pTdttOvjF3YNzscHliG2ghuHagIxNtL6,2Ndasv3ULG4EROcGKeZkcX6oMbFBGgm4,-dFcwoXdagDdqTSK6nwuR/+jsevQPKJ,-1O3pwffs2GR1iJLd0ssuX5N1p0r2kt,4s6f5xS3TFWveQOd7trbnRY1Tzow,+Krk6dq2wBvLbDVh+UkaKIya/zt,8Qmu9zbH/VLwLWrMg9GOnx3XW,-tG35GtYR8xEmNVLIRWctruJDq,-1kgSHBCvdB+BSC/ePn4FWTCS,c4S1eD5nn7hCZvSjhT1K1QU,13YSTmyVPUzRQ5jON5a9d0,-4dn5BetshsCjItKBJsVNE,-zudX5+HvjdNMKDs6aLL,1fqPbbKhEEXp4HzHfUt,e2UgkqGxvDERV0G8p,-jk1nNvIAnmfeAwZf,-4iYKZI6nlhRPeMC,3JHN2Bw1HH9NUt,10xbW3s2z5nO3,-wM1KAqjYff+,-aASHHnUcrt,2AMhDQMHr,10pQswEK"
    (⟨18446744073709551616, (ceList% "2pGGKFk,-1bROftWK,22gzxfml,5S5RsChL,-9HH6oU4o,-8zkKNzgS,fh4zXraX,46EOhqvm,-aSqvfEmw,rwJIXH7,3Cb5rmCf,-RVPWI4l,-ttEA04Z,c7SE26n,8bFDM8,-AbIy8F,400000"), (ceList% "kBWouhp,-qpJ/SH2,-3nXfGmC6,53nAu8x+,7/IZ8Fjq,-dntOoizv,-6K957g9R,eeaNwmmf,1gkC5gYz,-6/Ph6d3o,+5h+zpt,1wlY9epQ,-t2Rp8JT,-5zYopVp,39HCE7S,-l8CCm/,0"), (ceList% "2GWl48kC0E00000000000000000000000000000000000000000000000000,10pQsvgSeY00000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "2NuL4I,-MMYd7Y,2HtafIV,5II3NSj,-qmwPWAD,-7iOPdKb,18biPlKT,-cw/hWY5,-1hnunYpL,wGZ/yoj,DgoAx/a,-nma2wzh,-5UU/Xsr,5+xNXfl,-v/zwiH,-mnsOIt,400000"), (ceList% "3hT8Q4,-rdazgA,-2Fuwe8Q,aNU0puV,8/h1hK8,-MWricwq,-mNJdAl,1kaaTeBI,-q4Y9Wwd,-/llNX1n,vH9UUoj,iVp2a3/,-dveSioW,-JWQMYj,1Ot7jGX,-iOkizt,0"), (ceList% "XcmESfdpU0000000000000000000000000000000000000000000000000000000,U2jpVttJE0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_47
    (R : _root_.Matrix (Fin 47) (Fin 47) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 47, 0 < R i i) :
    ∃ v : Fin 47 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 47, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((672248 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 47, R i i ^ 2) ^ ((1 : ℝ) / (47 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_47 672248 100000 (by decide) R hupper hdiag

private def ceCert_48 : CeCertSlimI :=
  ceSlim% 48 608 16 35 47 "7bNZogSSxElyzDIk/2JvMi2Rd9Ombs6200000000000,bvnZZEmEMRwLXTmefaDXSvjgNhg1WQDE0000000000,-od3MvWhRtuYJofcd+b/pb/rM3cML6ok0000000000,-JJF5ZSsUq919E3VBQ9e5Vg5og+bXPL0000000000,E4VmWWEhNu3I3H1NUY3xeNPAdnlBv0000000000,1wNajd23zgBiVrVzeTkEMDBBaTmNxc000000000,-zIwYUoBXgXoemeAqR0aoSJtirqas000000000,-27qQhpC4afMFxdFm/sSpBS0nrtKD000000000,aGAfqcl+wdCo0dRNIaYF3cc7YdM00000000,2bGlYKKg1HH6bswWpiKU3mZm0L5M0000000,iTBn+p/CRHCHtPrcNNCkZvFNR00000000,-1Kw1OAPzq0Ct54+2RbQOlgNH3E0000000,-yZuD20zy/rnBbhh81A2EewiN0000000,14MycS1e9P6OjY5lEPbQ95EMM000000,ylE9YC5oX53H4ygpRJF1F5o000000,-xrggc7ub/bRsPpYMNDZDf+000000,-o58+5C/zmqnFMxQN6NZF2000000,ci/zvIduq5Md4m5BZjrsq00000,d55NTLZ99qthpBa5MCZi00000,-2+7HLLjw8RWiKWmlb+tM0000,-5CRazgbXafWxBz+CZ6M0000,91R/1uIyFKSuqanC10000,1Vqxh/h7WNCYtpZm40000,hCxrraB/rZZTmCro000,-v9kGFyWBaZb8FZE000,-9M5oPP2mOVrq4pE00,5yF0/CSra7xmLY00,2/lMSFJ476erK00,-tXWbW/p9FeGw0,-ziQ7pA+gI8c0,-2MKNypj3DO0,3flRJO/Baw,+L0x0cU0,5FZ3xlB"
    (⟨4503599627370496, (ceList% "8qvATl,-7FsPX2,-23eX8Ro,395aHTq,5oXzkKr,-aJwAYIB,-3n9k5T5,de+N5kQ,-2jcdq9B,-6FsaAjN,33vHUUE,+EWR5K,-UUj2/v,74L6Io,2Rqydf,-SevUS,40000"), (ceList% "-4sXt8q,GzrFCc,-UTe5dH,-3Kq8CBq,6RKwqIZ,5cE6YxQ,-dyS0Mi8,-pouCPB,aGdpS/g,-3k7RoRX,-39JH1Dm,1UL4Ibx,3vmXvT,-gIMdTg,4hf+0n,-lFPeP,0"), (ceList% "hUnTh286q000000000000000000000000000000000000000000000000000,1IRtaY7Ptw00000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-48ST4z,5OwUXh,1+IS4pK,-3w0z1n6,-c6NeKK8,lm2V5Y6,rO/Xayk,-Nh+0JCr,-ppV6jbq,Q4Vs+Is,5uCepKo,-pcW4t6y,3lMlcn4,4IIlQ4S,-1fcoP+r,-bVRHXF,400000"), (ceList% "1lOkfH,-rF5atY,U6ApCf,5C2imt8,-aci7bFe,-kQ738CH,zNsg7d8,u7yQtX+,-Tp8WRwg,-foRCu1p,EjWGZK/,-1fJYw0W,-cEUs0xg,2ym/PjW,1eoBHuB,-lLcRRy,0"), (ceList% "62hD/idSwg0000000000000000000000000000000000000000000000000000000,6+3SxRTZlM0000000000000000000000000000000000000000000000000000000")⟩)
    (⟨1, (ceList% ""), (ceList% ""), (ceList% "")⟩)

theorem ceBound_48
    (R : _root_.Matrix (Fin 48) (Fin 48) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 48, 0 < R i i) :
    ∃ v : Fin 48 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 48, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((685538 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 48, R i i ^ 2) ^ ((1 : ℝ) / (48 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_48 685538 100000 (by decide) R hupper hdiag

private def ceCert_49 : CeCertSlimI :=
  ceSlim% 49 705 16 35 40 "jR2IoyRhoxfefzhT9woYWmGohUV98nto8LUS98mHz8m,-jwzA+qhHqIifEuHAaG3eze20OB0WDsFL8/F7iOF2i7,-1fCw6N4wZY8ED1R4/iyTV+Y+KUg8/GoNrj4YEI13LK,1vchmUs6HnIiRaFKjjlHvv5+AgAsG2GIHqHw8CLie,2jBeANoUHzkPmueHOVDZzhuGc9RAwQRvbrk2AKYh,-3i7HBF7aYMuR/5luL/eaOuOZ/oh9dp2+TtbaBXH,-2JW4+J9kpI9NlomDNs9yUzOEhWejniJdeLYalX,4H1vS7kcVVt1XwvkRZ66n8aYj/NOVzRxsmOps,2i3cMgIVYkUaPQLX37css+u/zl+K6dJcQSLg,-4TDV0cnRcu96gf4VbJbHdJKZNonev2m0xPt,-1rWJuND1FyAs1WPmk2+PHnp26mkmfJgtEI,3/cWD4H5yyKzVpHKgSPofTBNZ3VYPKD5r,HnbVrj8WwJbbd4D5oaJqKv55reZQYgS,-2GDzDORFUV2FvbM1piKrik3uFnLEc4H,-ec5mt89i6m4MBimxW/BF7h0Y4bb77,1vtvtM/5H1ayZu+fK1t25ZWa8SiRI,1SA7OqwCcMv0Ur9JV+h24J/7Egy,-Jg4Aq55bTaSfoTmpTxs2u4VVCI,1kz/KxWpG0lACAu1kJwS54LZ3,iiqTAmeF4lwwsZC7Disqd5D9,-1fcK2T+tzduMZNIEThNTuaZ,-6hU9xqbsNdx0VbFN6lXet+,DMZWa3mLc+8J9afQV2cW,1Q4yyIB0kCIz4/y0044Q,-eAqbTrXgalpf6fPmck,-rtvXdLCR3pzhZCExi,4606tZTF3LN8Cr7D,55CKJVay7nTQJ7S,-TVX8wHZbRO2Cz,-GvyYoxMkooxj,8l1UHtHycaY,31aZXqmsz9,-J02VKqfN,2o+LlCR"
    (⟨4503599627370496, (ceList% "-9bxvQY,2bYWhiQ,-2exIpba,-cCNIAiY,buJGYIm,nvPvLTx,-igAUR2f,-iYn5ClW,dvolTOy,6+m8Wzj,-52qVsxJ,-11AAX5x,VfpjuK,1fMFDI,-3QijgG,a+bxj,40000"), (ceList% "-BOYfDK,kr17MV,6NlAGZd,-5wYKVMn,-j66ol0+,fEY3iqj,mz4uW4O,-hsCLugn,-cAQkTeR,9gbnEMe,3bZaZ+u,-2nR6Adn,-hMAqzN,giQaiZ,-afC5/,-qHM/Y,0"), (ceList% "FO9XSBNYQ00000000000000000000000000000000000000000000000000,J/ZmD391O00000000000000000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-2BfuYF,-3eIZIMQ,-2wHqO06,159nxvgg,-My5Op32,-3zkewqel,3q2g4Bhv,3YlKPTHh,-4NQakWEr,-1n6nGDsQ,2N0fcmB1,-eKTKisX,-DeS8rQg,b4pQCiT,1BSEdQF,-QZL7TK,400000"), (ceList% "3uW+FW,3kJpKr4,-kQ4N2Yk,4mhdjMs,2aGqEebC,-1+E+HNm6,-48DqoPvR,4HHhwcCW,2QKWEEa2,-47+LPi8t,-ms22+T8,1v3rjwtQ,-gVlyYcT,-akPLsNs,3Oq0ZH7,-kzxmIc,0"), (ceList% "14o5fOg040000000000000000000000000000000000000000000000000000000,WXgnqXtII000000000000000000000000000000000000000000000000000000")⟩)
    (⟨68719476736, (ceList% "j8Xu,4GziJ,-eU4RI,-58lUIx,-i81DIb,-i54667,oX3Por,1h1AxF4,1moWu2D,IhkCXH,7+n+V1,-2vWcIO,-1xWVYm,-hveW/,-ZWcG,1000"), (ceList% "-1UHa,5mbwu,12OdS5,2ycI9V,-7eO+JA,-G29SYO,-18RlKRo,-NH0HDW,8HdJA1,CcFTz1,rqlN/X,9smntY,1B9zRL,5IUri,-bPQx,0"), (ceList% "lRYb0Hyot000000000000000000000000000000000000000000000000000000,773YQNEAC0000000000000000000000000000000000000000000000000000000,7w0bkZqn2w000000000000000000000000000000000000000000000000000000,1g0bLLwxQc000000000000000000000000000000000000000000000000000000")⟩)

theorem ceBound_49
    (R : _root_.Matrix (Fin 49) (Fin 49) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 49, 0 < R i i) :
    ∃ v : Fin 49 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 49, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((696731 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 49, R i i ^ 2) ^ ((1 : ℝ) / (49 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_49 696731 100000 (by decide) R hupper hdiag

end HermiteSVP.Bkz.CohnElkiesData
