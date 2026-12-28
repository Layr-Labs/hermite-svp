import Submission.BkzMath.CohnElkiesPacked

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.CohnElkiesData

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesFast

private def ceCert_16 : CeCertSlimI :=
  ceSlim% 16 306 16 16 18 "g0oTiJ+dGFd9mcqNeMKHw0000000,-lWklNRmuAzNrxYu+Q0yww000000,-2HUZEpEKLKftCriscjKT0000000,6miKCk4Crw8zPqyk+B3E000000,aZlBan8Th/2RyD/3DKK000000,-xiNIIvc+uly07l/Sc0w00000,-rVHuKGSKE2nhzWXmQE00000,1QjqsVYXOBYhP4shiK00000,M2u80CSUF5+MaW7B00000,-4mCJxo6CmuA2zeDdE0000,-X7lr1gb3EX4ex/k0000,8hzDmw8t1g9qmfkg000,KYMAkdfMKzPIqg000,-ceDeqWxSoFVPZk000,-a+CP2V6PtfDi000,fcfsxudQdpAH000,-sRxOt9rNssI00,-eUCWkvBFm3W00,TDmXqNjb3w0,cw/D8S3if80,-G7wBAMVz0,-7mzyyd2zg,gqxG+r4,3jd9qUp"
    (⟨17592186044416, (ceList% "n8jHr,2l1Rzd,-293rBJ,-5v2p+/,3lr1ul,3Bx0Ix,-2852SB,-J6hXZ,xn5lz,-zIDn,-1+jCz,g000"), (ceList% "-Qn9L0,O/+W+,420Iig,-38cOFO,-532p+e,34LKru,1ZAGjr,-1bys3v,-9UWAD,9CSh7,-1c1lX,0"), (ceList% "2bRvsHL83U00000000000000000000000000000,qpF7HiR7i00000000000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "7MMu,e19NA,dkcQH,-1m1LsE,58PkB,1FK880,-B/9+8,-Ama+2,keluq,SJUP,-1TJgn,g000"), (ceList% "-8FVk,-86tKQ,DTizI,6GPIy,-1Ml+BY,sRRp+,1b+0Uk,-wv62g,-beBpe,7Azc1,-+TMb,0"), (ceList% "7tXzi7cDqw00000000000000000000000000000000,6co+654fX000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-3z8K,-fTef,20hMb,d8PFI,rrIYA,ozOJN,5ZPkg,-5je08,-49lRg,-11/FW,-58q4,400"), (ceList% "-2bM3,-RStV,-4pq65,-6CmXv,4Tsuc,oucZz,saZ7j,eS5+C,3vXTX,d2dA,-1Gxp,0"), (ceList% "sVW51Pr6j00000000000000000000000000000000,3Po0WKPibE00000000000000000000000000000000")⟩)

theorem ceBound_16
    (R : _root_.Matrix (Fin 16) (Fin 16) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 16, 0 < R i i) :
    ∃ v : Fin 16 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 16, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((302870 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 16, R i i ^ 2) ^ ((1 : ℝ) / (16 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_16 302870 100000 (by decide) R hupper hdiag

private def ceCert_17 : CeCertSlimI :=
  ceSlim% 17 319 16 16 18 "xGVkoFnQuXckzDd++b56fX0uUwbx,-Kur3tyfIe6TB8JDbrSTIwXn+/c8,-5mRq+Pgd5VNsBEMEGMJmvjvyTEq,coqCojOyjdNKCdZLUWOBRb3x14,kZC/wOo3SBF23Q0nBL7aHkha+,-+z1GeyRy47sA6BTKOKpIYojV,-P2zl2s+v3j3m73C/VZe4vZc,3hnPaU3iRix8ip4VjoV+/Hs,1jqbX7VordHmA/g56VjxpZ,-7AdUaEinnn7ATUwbPxM1P,-1v1/pdZV9E20W5cbNgyg,dSVu2uIJ5QEqawaBWac,11gIesd1aBjIFO7u+n,-jPChXoMasEA1g+GFz,-cjAeaAXqVDc8sm,o4cBy8HKVhSpflI,-14BfDjdGLwWXnQ,-ndOCen1hitSto,1E37RV/miHrb,iDnIxBPXcGI,-1l0FUQdBip,-atqVvu+MX,Hl2iS5C,4qCQNJ9"
    (⟨17592186044416, (ceList% "wmQiE,2H3TjB,-2UXApW,-5Y4cqx,49MsSF,3EFuxX,-2qcpOq,-FyYSV,yKJHF,-12Emv,-1XX10,g000"), (ceList% "-+tspQ,19v3VQ,4tUnV/,-4399zY,-5hIm2A,3G4dN7,1X7YMD,-1i5rcX,-8nyEq,9CI5g,-1cMA2,0"), (ceList% "2N/GOXDUR800000000000000000000000000000,zkSxpdBV000000000000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "eIaj,hibnk,9UT0h,-1x0kNI,iH+YO,1JgUry,-Lj8uM,-xWMPG,ldcX4,lKJI,-1PPE0,g000"), (ceList% "-bR4w,-856mf,KHLa0,-38Guq,-1VabKK,H6qXi,1bsFcl,-AD6U5,-9QTXx,7tWR6,-/iG/,0"), (ceList% "an+Akp50d000000000000000000000000000000000,8iplxumEI000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2RrX,-gyaz,1auWo,9uS49,laOBu,kasz9,67AoO,-3eRKV,-2Yxod,-MpxK,-3Lig,400"), (ceList% "-1iIg,-C+ph,-3uBaj,-5ZcHf,1U5Mv,h6D6Z,l33sB,bwpqG,2R6Ji,cyM+,-12qi,0"), (ceList% "1EoAsPTD+Q00000000000000000000000000000000,eac5Z90mj000000000000000000000000000000000")⟩)

theorem ceBound_17
    (R : _root_.Matrix (Fin 17) (Fin 17) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 17, 0 < R i i) :
    ∃ v : Fin 17 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 17, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((315335 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 17, R i i ^ 2) ^ ((1 : ℝ) / (17 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_17 315335 100000 (by decide) R hupper hdiag

private def ceCert_18 : CeCertSlimI :=
  ceSlim% 18 331 16 17 18 "14BHyQkr4stFSBO3BZhhw20000000,-1rjTsC/FUrcBiDUMdcXSR0000000,-atX7KXOAGUXHDS6aDNYyw000000,mQ82+2qxDGFK6S1zr+iQ000000,E5K6gx5szAZyUyR9m1L000000,-1L/8mvObnsI73jDfZlb000000,-1v+qhfmJweutGjX+X9U00000,5ISTfdoBU6cQajrMMG00000,2sZ7CIxStMBA8hNVWo0000,-cU8BuzF9E9skRI0GE0000,-2VU62gejUcE6tOSm0000,n7dqGXrYYLf9OIm0000,2g+etm69kYamaKO000,-wsXQRv4fbvmn89000,-GMsm4OpKD8jfw00,BWQ8QbsgjIFPo00,-13hJsPorZ9qSw0,-z5xtitIjWH200,229JTsFUMMI0,ruUzKRBMII0,-1Nbm4Tqmmg,-ffLspCtPg,VL+jmMu,66S/KLB"
    (⟨17592186044416, (ceList% "lzsCE,1D2+sr,-27R/DP,-3RCfGX,3ePdbg,2vKijS,-1ZpMEZ,-taYK7,tHGuE,-1lwkz,-1NRYg,g000"), (ceList% "-AQGV6,R2tU5,2NhvyA,-33BODA,-3wd/2Z,2WAHs0,1mZRBV,-14vXCU,-5ChWE,8r4RB,-18vRw,0"), (ceList% "e8MQqMMpo000000000000000000000000000000,350T4O3mx000000000000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "dh0+,klfj6,7fhoW,-1HcvT3,tguN4,1N64Us,-SfIDG,-ww73S,lXTA5,14YB,-1NFoZ,g000"), (ceList% "-awR5,-8fSv7,R0JsC,-b4IKm,-21uyR5,S5m6A,1bNVDj,-DF73n,-8ZvI2,7qMPz,-/rwV,0"), (ceList% "ePlmZFOBGw00000000000000000000000000000000,btA84XHC0000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-3H7J,-iCDf,1XrI6,dq211,s9xZC,o+JaQ,5QGEB,-5wCFX,-4dpKi,-12wgF,-5c0H,400"), (ceList% "-1X2i,-RGwc,-4yPEv,-6Vykn,52wHM,piFnF,sU8Fs,f6ucw,3zyyI,d+Ij,-1x2p,0"), (ceList% "1NlConMUr000000000000000000000000000000000,g64B1PaOi000000000000000000000000000000000")⟩)

theorem ceBound_18
    (R : _root_.Matrix (Fin 18) (Fin 18) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 18, 0 < R i i) :
    ∃ v : Fin 18 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 18, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((327745 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 18, R i i ^ 2) ^ ((1 : ℝ) / (18 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_18 327745 100000 (by decide) R hupper hdiag

private def ceCert_19 : CeCertSlimI :=
  ceSlim% 19 343 16 19 21 "2KbUELRNGIeJMAekUrjhlwlxJl0YAaIpB,-3z8WOo7WStu2O7Y2iOWI+NRFHm3xXHa6,-pxJ0elD4TOh9M28QPRBxRIvqI0ADg9P,RnYvRKGh5iDajrnZFOVVnR2tJfSrQD,1wbg0ql3VKl870czht3+RoEOm6A6dA,-3+PHALJGbo7rdvvK+zDW4wbi293wW,-3AvC6nIQw52mYhWYkYUGBQBud8FY,cE77Z3iVWTVM1Gf5i6t2KCI3N7s,5VAUJ8oPhyyDZdqzAJY6mVpeOq,-rZpvXNGvXmL8EsXZucGe3+0+8,-7iBZgd5JxiQPgKvznsynNVaM,MY0e1uFaCP/gEDDH/LNzCwm,6q9RUJuQZvdRib1LviZpsi,-13TndytfjLD8KB7Ods0/t8,-3hNujYsAcv8xZ2u5bTuL,1eDsJCYiCDPP6lO+vHW0,-C2p/6j8U/znuQqdlo,-1aUSDXRjw7QHMTQAKv,3o6DoRcflZxfwMU+,Z1tg+qWX4rlJhe1,-3Zrrk+AL3H5Ots,-EuJdT6n7rWOae,363SECZQcc6s,mTo+lrX99Wb,-1sUSRaByBq,-9hkmUrTOX,orMAtdN,2SzfZUN"
    (⟨4503599627370496, (ceList% "9XGm72,-YesdZX,-ZzpfW8,42aEyF+,1nIGAmc,-544NhVD,-aNXjLx,2AtlgWG,-s/6gD5,-v8gllz,aFuQkO,IKQXL,-EqM5s,40000"), (ceList% "hH9iq8,Ah1Nrk,-2lE2EDE,-1qZr1S7,51sLSZ9,PbEvrR,-43lP9tG,kHpKwr,1jgXBqi,-l0eVXl,-7y5gLY,3nuhrI,-ld7wQ,0"), (ceList% "2incTNjoTM000000000000000000000000000000000000,AWGipgmaK000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "Abzp9,-Ri0rcA,-j3XQ+m3,rJ0j6jG,Z7Lvv/w,-1fvSQDjA,-HHUK0T4,18RCR7VE,-1TZAibY,-m69iIyh,6BPEXk1,WacUkp,-C2HlH/,400000"), (ceList% "46L6wl,61pOZLT,-6+VXQKh,-FLTN1iR,S5wuP8X,YDoHmx7,-1nEeTfNr,-hyiT37P,L7giY1o,-8ce8atI,-6JEW8SE,2KuAw57,-i884Fa,0"), (ceList% "9S6+GZaPuw000000000000000000000000000000000000000,8Cz4g3Rf00000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1HmK,-okja,-Yg25,3N2Jj,l0uSB,C4e2X,vvhkx,8EY//,-4q6uJ,-3Vknv,-10v8o,-5gCg,400"), (ceList% "tbZ,-cZC8,-2GX8r,-9K6kN,-ciMaN,47YsB,rjp++,uicJd,fBS4h,3KZK3,gvNv,-1th4,0"), (ceList% "65RaLKJAew000000000000000000000000000000000000000,ZUwOoNYw40000000000000000000000000000000000000000,QazRIGxOw0000000000000000000000000000000000000000,agybOJDn+w000000000000000000000000000000000000000")⟩)

theorem ceBound_19
    (R : _root_.Matrix (Fin 19) (Fin 19) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 19, 0 < R i i) :
    ∃ v : Fin 19 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 19, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((339822 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 19, R i i ^ 2) ^ ((1 : ℝ) / (19 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_19 339822 100000 (by decide) R hupper hdiag

private def ceCert_20 : CeCertSlimI :=
  ceSlim% 20 356 16 20 22 "2STbkMQOXwdrNVfB1GtDerAiw00000000,-3NzuWzmSgsE/qGzXXCtL1tQw00000000,-pyu6mxGpBHR3jMAmVoCpEOI00000000,QPB1+cipwjdhhhypsC6Aha00000000,1rXSFuAgAnv0VBPVVPOm7Yg0000000,-3OJe9TdWjHHoD1WSX1Y6v80000000,-3frjZ6lsG4fTb32/JlXBu0000000,buiG0spoKqjo5Nc20bUgY000000,50VvXcxrTxERTLrGQEYs000000,-osVQ4MfeoNfoQIVFWf9000000,-5AS6Vf1Ww5vE87CZaog00000,Fl7jZZ3ZkJZX/LZ9ZU00000,466ol6etEduJGvzyZ00000,-TN+wgBeGoWWSqyc9M0000,-14m/4ra/FjxOaA2U0000,/BRcuEnEgr+V96Yw000,-265zoTQrD9AUL0M000,-X/x2kxfKeLq62c000,443DLGpqER3bi000,NfdDyLYgg50Qw00,-4eI9v9r8Xu1g00,-x5mnnSIyICW00,37zljCSrfx00,iBPpY4uovz0,-1yymISZfO0,-7nug7cFYU,ua8WMhA,21ZoRvP"
    (⟨4503599627370496, (ceList% "5iZ+/L,-DrnxoO,-v8Tq3H,2Nq91ww,EqF50y,-3GgbQov,87JTZL,1YpjO9/,-rL+/rS,-owh7O2,9tgDsN,xoTuD,-BTxOB,40000"), (ceList% "beV/hQ,jwynr1,-1AdNZFm,-JwhSnZ,3ywBTJw,g1drp+,-2/+SOlU,pTHkll,10tPk/z,-iQuKc7,-60mRh6,2/vppG,-jYvby,0"), (ceList% "5UEm7r7/b0000000000000000000000000000000000000,1E+KTC1gF8000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-5uXMv,-Yn+A2e,-c1mQDgo,my5liLM,C9cFeIa,-/30+ywR,-oSEmrJz,VvALGed,-5m64gls,-hwgOV7n,62yx5TQ,HNm728,-zlp59F,400000"), (ceList% "3AmZBU,3S+vDwH,-6cJtHKb,-qgARCIt,HgGMwnE,AFd7/Vl,-15g/1rQV,-79sooVl,BkMfHeQ,-8iIC9AX,-5jqu7RE,2qyagZC,-h6zNDr,0"), (ceList% "oiLPYRQSe0000000000000000000000000000000000000000,lwiyEjujb0000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-19+/,-i9Xf,-QY6p,2ffAl,eLnLM,s0OP/,oa7EC,7thz/,-2IK75,-2LhgY,-KHfT,-3PEM,400"), (ceList% "rNv,-7N7R,-1TJNf,-7faEA,-9WZVy,1qDqR,iPck5,lYfn7,bDZ1k,2U5ob,e8rI,-WYf,0"), (ceList% "cbRlFCESw0000000000000000000000000000000000000000,1+GNW5FjTc0000000000000000000000000000000000000000,1Awm/iyGJ40000000000000000000000000000000000000000,j1WA9tsuK0000000000000000000000000000000000000000")⟩)

theorem ceBound_20
    (R : _root_.Matrix (Fin 20) (Fin 20) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 20, 0 < R i i) :
    ∃ v : Fin 20 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 20, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((352077 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 20, R i i ^ 2) ^ ((1 : ℝ) / (20 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_20 352077 100000 (by decide) R hupper hdiag

private def ceCert_21 : CeCertSlimI :=
  ceSlim% 21 368 16 20 22 "bDNNkrwOI8KWggm976Pk4nHwmB7qBF40q,-ePX09RiofE7BU8phC9Hgh2c+AS+9dFhi,-1A42IhZLwwZ9T+8+19zQUqDNAoR4jd/X,345vMlqoFXkQymIjQgPduEGVqQxeCgc,5wxn86PAE+xmBMlEFRK0+SeYQkHaiC,-dFBYrM7FvLvNSrqG+uxxIYtqjlnI3,-cdYjZkjoWLkjxlwCjK2Uqwq4nbPr,DUPuTB2g1o8MBqHDWG8DJwvqEqn,iTnfTA+S8BXkqFI+Ew9XiUO6sw,-1inX2inM7Kmk0T4ZQeq37EmuYw,-lwq8S9ifHbi2Yc7CSG27guZI,26Jdfp+6UeZk81BlfqF1ktjo,hzIjH+6qzgbPrvAGHD1+OY,-2MbC3vc57yrJZPXNXw5Y3P,-8xuTEbVTwlU1En8cOGWZ,31pylmzsJEfLdujFQvnG,-IZ7hcR+jWv9P/LjAF,-2LV3IVtBRpbh743XK3,6LM+mlg7qPaRiDFB,29IlgWdbfHx9A6uw,-7bTB6Oqa144Iqy,-1oBhcIiNyNGMIm,4vDuD+Wm1gxd,L+2aH7o9yDC,-1J+nvuxA7b,-iISkwP8kq,nNUU7Ty,58HKo2P"
    (⟨18446744073709551616, (ceList% "5z2bCqL,-MO2B+up,-p7mESHA,3fkTbHF9,kdFCwuX,-42bmfrCj,s5kZORk,20fiT0FJ,-yodFT0t,-nhNMyV/,9UWsXy2,lGWQgN,-AHDClA,400000"), (ceList% "eiXeA0q,j53dYW4,-1UyEpO2k,-wTsC7gv,40VgRH99,-7s484cK,-3cQTU+hN,Dp64B7C,10b8ajwO,-l4Nj8yM,-5oxla2W,2ZAn05k,-kdlL08,0"), (ceList% "ezvKFKZWl0000000000000000000000000000000000000,49wxrwbe1w000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-TUj,-1d0Wr8,-dVIEAi,r6JnvS,Fq5QSR,-17Rv+eJ,-onA3+7,+7McqJ,-70+QN1,-hYcF2H,6mnHt1,ERxO0,-zgar1,40000"), (ceList% "3lhkV,4EOH+C,-7K2REo,-twh+UP,OzIDBM,C50zwL,-1cPcKSJ,-5lMXHD,DleJ+S,-9d/DPs,-5ikzVK,2t27eE,-hnECL,0"), (ceList% "/hjuhfRHE0000000000000000000000000000000000000000,SoPTDoFDI0000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1CQh,-pFn1,-17XIV,3vHCd,lnKG6,Df0py,wqKDn,8Q3XW,-4wzw6,-3Yf67,-10Sul,-5iHu,400"), (ceList% "Exb,-b1m5,-2Hbc7,-a9r/F,-d8/Ll,3S6h4,rZ8S1,v0wud,fUUhc,3P5Dd,hjI6,-1lA6,0"), (ceList% "o1lAujJ/z0000000000000000000000000000000000000000,42T/TD6uS00000000000000000000000000000000000000000,3rvArGXEXo0000000000000000000000000000000000000000,GU1STUvpu0000000000000000000000000000000000000000")⟩)

theorem ceBound_21
    (R : _root_.Matrix (Fin 21) (Fin 21) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 21, 0 < R i i) :
    ∃ v : Fin 21 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 21, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((364288 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 21, R i i ^ 2) ^ ((1 : ℝ) / (21 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_21 364288 100000 (by decide) R hupper hdiag

private def ceCert_22 : CeCertSlimI :=
  ceSlim% 22 380 16 20 22 "ngejOMqYLahWAjy3zsnHzC6Aw00000000,-tdQaMuKjHObfTsUEVH9vwi5g00000000,-30/R2yNznSIHbqgpPlpb3bp200000000,5L00nWu9EGr4T2Rh78GXi5g00000000,amtQhk0PeVjKiPLKtizE/Ew0000000,-oNhpNdLenRh+OX7ocOYS7E0000000,-mpSwvwewABOzWjhflvFEzg000000,15W64tXxMG7vPYcfv3KG+M000000,y3WAi9cBh/CJPEw4zokS000000,-2bVVkpESJGFEbRjDsgPG000000,-CSfJ42sPaDW5aB+ij1800000,3tOvh2eoDGvEI+73Lj000000,wCv2xM7G4dfyabI1d00000,-4pHb7ihqKmRe1N0oi00000,-h/gmzjM6ekBbdo9o0000,4GTjzJjdOXxBKgal0000,2ZVLCJMy5yrltEg000,-46tq3+J9/HhvzAw000,6QsIj+C+7Wdum000,34/NTpX/U/Lfxw00,-8iguQwrcApP800,-1Vxv/RCMHDfk00,5eJGXWTHwUw0,+CERv7rs5o0,-1ZLL1aUkEw,-nm3PbRvYg,qlUJm28,62ZFBrb"
    (⟨4503599627370496, (ceList% "5EdKni,-+992GT,-g9irtq,3UI3ePR,-5gHcRb,-4zIJTd2,Pioefn,27sU677,-FVU0mS,-mEmOME,auc02K,bTPQq,-z/yNo,40000"), (ceList% "iN16D2,hVWxG6,-2kZd0tH,-fVvtjH,4GKD2p3,-zNSikN,-3vZ95mU,SQ/1wi,11t64sG,-nJggB0,-4XoaQV,2+LxgR,-kCJ+R,0"), (ceList% "gzkA4Km5X0000000000000000000000000000000000000,4UBy27cpaM000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-odcN,-1VUnII,-fT3Zjw,z6dF7N,Gw3Kaf,-1kSxdeX,-jPjNXn,13A4StM,-ayNIkr,-hZ2nFO,6Plkg9,xBH7f,-yK9eh,40000"), (ceList% "4gqPT,5FumNd,-aM9oDQ,-w2cAj6,+kXGCF,zJZR2g,-1n1B6CU,-gZpKR,FbnmGs,-aQsLHu,-52L2dE,2um9c3,-hHKQO,0"), (ceList% "1cK2d0hkl00000000000000000000000000000000000000000,1020pX2iWg0000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1AMi,-ppW2,-17jvm,3yO6W,lvgMY,Dhie1,weGZQ,8AJcJ,-4Dx4Q,-3ZooA,-10Wfp,-5jKZ,400"), (ceList% "EtT,-aRcG,-2Go6v,-a77cR,-c+eYw,4eQD0,smgwh,vbq5b,fWj+v,3Pkad,hCUb,-1hou,0"), (ceList% "L86oipn8a0000000000000000000000000000000000000000,86Ph1SSuq00000000000000000000000000000000000000000,6UdmqAlbCw0000000000000000000000000000000000000000,1lKThYpRu40000000000000000000000000000000000000000")⟩)

theorem ceBound_22
    (R : _root_.Matrix (Fin 22) (Fin 22) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 22, 0 < R i i) :
    ∃ v : Fin 22 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 22, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((376472 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 22, R i i ^ 2) ^ ((1 : ℝ) / (22 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_22 376472 100000 (by decide) R hupper hdiag

private def ceCert_23 : CeCertSlimI :=
  ceSlim% 23 392 16 20 22 "JuvClb5KuJ84r3s51iuv3fJgfr0XEtw1h,-SWhYtg5xOW7zrJKalKcansPSzMjuM8Xt,-5ItAo2TVdkkKx5bX2K1M31EQFHKHw3l1,aeSfJ/KljCZAOvJ2cBWXG9eITBuok98,jdU+lEFi4sOeiE2uX19P0sfO25BeIM,-GYXIlpPaO6LEdhzSe1f3n9NgEO2FJ,-F9af+TG5aRIAEbhhtdbcsJbjz5/i,1RI2rcraqnsh7T+ZNBI3WHkCr6mh,/1d1g9FxVmNHdeDh9NO+W/QLKf,-3BwpLqlJVG8gEjiIIii1uijTFw,-1a2ZNmib0aRLOvDY3fxPecJN7,5yeQ8+/jrLRTKyav7ypjFMe8,14LVzLDtJOGcEvzkx59mZAU,-6SXJb6me2EU9cScmbiFSj0,-Qa+fLVdF5alVaZB+Fzqv,79cvldvtkc2860ZSIbNl,uM9x8OuIqOr6rgMjKO,-6bTYkfWcmXujKyZpig,-bav7I82uaiICJD2D,4zDvjDMrOb3gIFJQ,Pc7O1Bpm/RSeQ,-2LQ9Kgt0DW3V8V,1DHya5czOs+w,1nyZN4OIsmH1,-WkmumqVY2,-vzTz1fb3u,dZfYRMR,7Nef45K"
    (⟨4503599627370496, (ceList% "5pDIyc,-19EZo/8,-3GOLMz,4p1N8Xe,-zRojB1,-4W6/tSV,1buyUtb,29W/wdJ,-MG4x5T,-lp/DEK,aTN2AN,2rLYH,-zc9Ep,40000"), (ceList% "mSVkzb,f2YvIV,-2IxV5sq,64KdD2,596SJIq,-13e9O4R,-3GEPYAh,15Utw/F,10Kux8g,-pTgOM/,-4pjOFF,2ZJ8K7,-kQcxv,0"), (ceList% "l4i3b1NkO0000000000000000000000000000000000000,6hFOZTaYgw000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-d42Y,-2AtmAX,-hpKmwj,G9saxc,Gt3b1i,-1vkgz89,-fda/5s,17jR89u,-dq/dV9,-hO1SE+,76vR6i,sd40D,-yiFZj,40000"), (ceList% "3upeM,6ykHRQ,-dxhbyQ,-xC2PND,18jtfha,wDuCZF,-1uQz4xg,4dZaST,GeWjJN,-b/PoEm,-4Q2wHB,2u3eWf,-hMOHp,0"), (ceList% "1Bntn7qkNI0000000000000000000000000000000000000000,1ihGRCZ4rs0000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2x2o,-D+rV,-1A/Eg,6DML3,zAArS,ZA6B1,L6qqz,9svej,-99F6N,-6AsYb,-1C4BG,-8d0e,400"), (ceList% "Zjp,-iF24,-4lSUX,-fOU9d,-ig0ED,boMcv,MB2Di,NODs4,o949s,5qlh4,kk4L,-2pGu,0"), (ceList% "yTVHt4N0Y0000000000000000000000000000000000000000,6drkwzYBGg0000000000000000000000000000000000000000,5Km15OAjRM0000000000000000000000000000000000000000,19K4M8Rj1M0000000000000000000000000000000000000000")⟩)

theorem ceBound_23
    (R : _root_.Matrix (Fin 23) (Fin 23) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 23, 0 < R i i) :
    ∃ v : Fin 23 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 23, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((388609 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 23, R i i ^ 2) ^ ((1 : ℝ) / (23 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_23 388609 100000 (by decide) R hupper hdiag

private def ceCert_24 : CeCertSlimI :=
  ceSlim% 24 405 16 21 23 "1pCVmk1nI8mDzFRvxnKuRWWmA000000000,-1KDq5ziNfx0fBJmJrG5iTNpF000000000,-aLICnvJpxbUWj5DbtgbpKvog00000000,jop9+FNNsltlZNEqJSdb69200000000,yuFxm2EP7rPLPrJi9F+ZMEw0000000,-1ezf5vls71mwgJ9bWloHPb30000000,-15tCs8lhQCg57ROy/SXUR60000000,3ffWnl43DlFbNfVEpqKpeg000000,1xwwwGpRGULHL4APZXz5k000000,-66Hi4uceNH9sSQTWm5tZw00000,-1AhiT8veNu9rF4SmmsC000000,96XpROkvoYXPOwlTM4A00000,19qJ/QtXgqAmKvLdPW00000,-aYaFOX/RL2dO30qbtE0000,-u96Ul9ear+kUuHE80000,b2ozdWLbqelGjdLW0000,-4SsENXZG9i8bcew000,-9ik9nYoAwlNz60A000,iqFfPxRRSVn98000,6GKzJUyM03kkn000,-hkMBV76jhfEw00,-3XUMEmAa1a86g0,bKzFX2pR5C00,1XFagtqIx8M0,-4SAwnqhwT0,-I2n7el8YM,14SiO55Y,au19ybV"
    (⟨4503599627370496, (ceList% "2s/Sk8,-MltrGD,6yvrIp,31sjIx2,-HsdwU/,-3zfS3Te,15OXXwM,1EsycZo,-GG93Ab,-gKBeEs,9FgnRM,-4gr9q,-wY2PR,40000"), (ceList% "eGYcOJ,6a23nt,-1PHk7eQ,iTjn3z,3E1izMK,-12xidt9,-2JU9X1b,+9PLHs,O7nYFC,-mIxyUv,-3qtImv,2GEnR3,-jUbxz,0"), (ceList% "1vjbeX+G7E0000000000000000000000000000000000000,vAHDX5LJ20000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-LYRP,-1+VBrd,-aUgVAL,vShtfD,pr+0d7,-19rvLKU,-4Qe+S0,U3wwUi,-dR+v+Y,-eaB68J,6tOxqA,hTP1V,-vXq1b,40000"), (ceList% "3kz1v,4eeq2D,-ajJBmz,-kULMtH,S+U1GZ,hfkA0F,-19LpXIA,8CQg9B,xC8Owb,-bfyHkh,-3QtRDx,2eQXTZ,-h6wBc,0"), (ceList% "6+D6IRyWM00000000000000000000000000000000000000000,5MaUPzriL00000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1x3b,-qzVO,-1gvCt,3sCRf,ma2tH,Ezlfv,wUPSl,8oB7A,-4VAG6,-42NnE,-11pLU,-5kRY,400"), (ceList% "NfD,-9olc,-2Is0f,-ayc25,-dzO5k,4y+Zx,tz16j,w6lsP,gcmNx,3Ryym,h/K8,-1b48,0"), (ceList% "2BedO5eV3o0000000000000000000000000000000000000000,ubK/u/FKh00000000000000000000000000000000000000000,pOJgACYbI00000000000000000000000000000000000000000,4Z/O0RUkS00000000000000000000000000000000000000000")⟩)

theorem ceBound_24
    (R : _root_.Matrix (Fin 24) (Fin 24) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 24, 0 < R i i) :
    ∃ v : Fin 24 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 24, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((400727 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 24, R i i ^ 2) ^ ((1 : ℝ) / (24 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_24 400727 100000 (by decide) R hupper hdiag

private def ceCert_25 : CeCertSlimI :=
  ceSlim% 25 417 16 21 23 "2FQ2AQNaHSEvYrIvl0Elwx+bEBzLgPy3qP,-3df5LqExN5fLPnnIegj/iaVgcQdrRPy9G,-jJ6Ja1KFbFFlRmOxo8/13io7LOCe6F0R,ylis0IU8mrS8roJwqoL2oDBZZE9nDX6,+fI6AInz9hRaTP+FPAIzywvPeFkkv5,-2708Sdfe/QaqKsG9Jf+djgUK0QUFAA,-1Yp9EDI8nsR3czmpuXTrysKUlATrI,5orF04xuH0p8JxPz3o70XHHBDt/5,2MMNNv94twS/x8QLICKyZTiEGTh,-9QYvg2XoolArLqBZM2g/OPjNkw,-2+u0fnJWEu1O/VvE3NXFquf2L,e9wKcJtv7fa2qgqkwQaSstoZ,2v2rM4GY5mvpoPHs2GIr3/4,-gpXcaFO7bDhINVZkJlKrfl,-1CnlLFrHV0ZvxdvG9J0Fq,fZGQsqWO9B1xozcEz2qI,LxqL3O4U0NCW2OVE8+,-c+ieZbvqm0tcE6ZPH5,-daUuagVzKXQoAiKX,8+JZLoTV3K0d6vnn,-3zceVU/MluS4H1,-56YySkLlrK/IKv,7Y+k4v0+0Dv+,2q06hrGajaaF,-5iiAH3zN3/,-Qi1zVmcLO,1MuHeRwv,bs+xT/v"
    (⟨4503599627370496, (ceList% "21q3Fr,-Yio1pE,jT6TDa,3A3nASf,-1ah5Kkv,-3Zn49tV,1u19aul,1Jg5Hz2,-NN2DHF,-g0Ab8z,acf5Fl,-c/hpJ,-wsOzb,40000"), (ceList% "j0GR9I,2XlSRa,-2cq4Mmz,FkfH36,49tPSTY,-1x+1Eu+,-2XNVuLW,1dx9hEb,OFeuVu,-paWBb4,-30OV4m,2IXMpX,-km9K5,0"), (ceList% "1CFgTLEeEg0000000000000000000000000000000000000,yyzHqBf8a0000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-1rHC7,-30eQIF,-bYeVli,EEgvbO,n3Okgd,-1lwjc7G,2rCToW,X+hm0W,-hJurRS,-dP0XSJ,6TdLql,a1xv4,-vhmQW,40000"), (ceList% "4cAR8,55Lwnz,-d+bvoJ,-l4gn5n,12UIQGU,bbk6ts,-1ipluwW,e/c9Sr,yx3G4J,-cQ8iA4,-3vAd70,2f7Rsx,-hoE/+,0"), (ceList% "7SU4O16wuM0000000000000000000000000000000000000000,6iN0cDHTG00000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1vBy,-pG2e,-1bfoV,3C0mP,m7UQI,E59pN,wd7tD,7YFPn,-51ktO,-43cMd,-11kTc,-5lMi,400"), (ceList% "JiZ,-9M1b,-2Gri+,-aiJVe,-c+uYb,5cKiF,tRxh3,w2Sn2,g6C4/,3Qme6,idvS,-16Wj,0"), (ceList% "4YqjFoJ4V00000000000000000000000000000000000000000,V+Gv1c1wg00000000000000000000000000000000000000000,NsS8/a32m00000000000000000000000000000000000000000,9wQcjjUY9w0000000000000000000000000000000000000000")⟩)

theorem ceBound_25
    (R : _root_.Matrix (Fin 25) (Fin 25) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 25, 0 < R i i) :
    ∃ v : Fin 25 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 25, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((412810 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 25, R i i ^ 2) ^ ((1 : ℝ) / (25 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_25 412810 100000 (by decide) R hupper hdiag

private def ceCert_26 : CeCertSlimI :=
  ceSlim% 26 429 16 21 24 "1GOuPq3WCRo1hzHgAYoed24qag00000000,-1/T9WRNhBeQWSATuDXl1HYhEo00000000,-b/omZJ8wKxnpfSm4qI3c942G00000000,krQZZX/uJcoUoPrtz8LBw7c00000000,APY2H/pAoVhqRTY0S3epCXi0000000,-1eaqHZspfdirMarpLCt7r5n0000000,-17rzOlAvvuHsuLLDkx1IY/w000000,31UQOXcVf+TMv37n96lsTE000000,1y7DLoALYKLN3aLf6mJtg000000,-5p1FQajpvnKbWFWQBx8S000000,-1BpIJE8+gN3a4eP3rG7g00000,7As3JzAcsPzyNSDa1gM00000,1fqNj/kl8TzNjAT9Qjg0000,-8AmO+eNmJMp0wnIWt00000,-IUAZl7bFN/BimEvu0000,88biE7KqnMy/2DoI0000,f6k2EvoBMnWf9aE000,-6rYiQr1bPIQXj2c000,yQ7flmro47x6000,4kUawBTuTlc6E000,-5G34fPBOKgjr00,-2oROy1CxFC5Hg0,5hb1X/4wDd80,15wmsGDy0yo0,-2NS9XHaxVM,-mRp1OsJbg,Q9fg9Gu,4PMu8o3"
    (⟨4503599627370496, (ceList% "17sB4K,-16D/hVT,z0JFGX,3/0zOG0,-1EURqEq,-4ey1PyK,1Pj/BNL,1KGmKfn,-TcfSeM,-f1emw6,av/jYL,-k9/e6,-vSMSL,40000"), (ceList% "mZkLCi,-1Asv9C,-2wz1pMm,11slNlK,4xx6Z3Q,-1/upFZV,-33tII/K,1q9D4Og,NUNWLd,-qTaMKj,-2D52QV,2Ixtlm,-ky/aF,0"), (ceList% "FB1cGXbdS0000000000000000000000000000000000000,ew9RwVeGj0000000000000000000000000000000000000000")⟩)
    (⟨18446744073709551616, (ceList% "-1aw/B4,-2i54SrU,-7MZgb1k,v0xKZxA,dz+3iA5,-12ZfVaIR,6BQFIEY,MboHLHf,-gKmrBLg,-bgquS9q,6hqT2Fs,3Ab1MO,-tr53A3,400000"), (ceList% "2R3UcY,3sUKSp4,-aBWTelj,-dn/Ioix,PzUINWA,3G3ZSHi,-11n3dJW/,fLPryWS,s7VqbiK,-bOifUl4,-2RpHf2g,23jCcR+,-gRJ2Eo,0"), (ceList% "aev2L+2sow0000000000000000000000000000000000000000,8lCX9NfX3w0000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1tZX,-pTvr,-1cVoA,3F2Ai,msvn8,Esv3K,wauLO,7Fi1q,-5dnaB,-45WCJ,-11wNn,-5mfe,400"), (ceList% "LiL,-9oGH,-2HeNo,-ap03g,-cZU34,5Glyp,uwiIk,wqghK,gaWyT,3Qh7C,ikyM,-13xP,0"), (ceList% "2+hJL4333M0000000000000000000000000000000000000000,A3uUa15n+00000000000000000000000000000000000000000,uRKStS+ct00000000000000000000000000000000000000000,5VPU+gidew0000000000000000000000000000000000000000")⟩)

theorem ceBound_26
    (R : _root_.Matrix (Fin 26) (Fin 26) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 26, 0 < R i i) :
    ∃ v : Fin 26 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 26, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((424867 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 26, R i i ^ 2) ^ ((1 : ℝ) / (26 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_26 424867 100000 (by decide) R hupper hdiag

private def ceCert_27 : CeCertSlimI :=
  ceSlim% 27 441 16 22 23 "9g5xd1xaOzTGpac4THzvRU3ranHmTpzIei,-aG4zVUfcsJWtE0p/DAycCXyakumYra+4T,-10txqwzHbUJssGJyj2qA85p3Z5g9XwrgJ,1Ejq70uwCXZogJLOTD9BqFmui6AkaUJ0,32rxkbedfgasFh6nXK1pHR1oY5z1Ah8,-63QZXrsba57yhFrosnDAIr7DEFY5i0,-5QPtmWgl0877wO3bvzvwJD8S0v0g+,eA/rI2U7pxQ3voo/OWebbVPFLFnB,7YScnMpHWSycVAZ1tYsxjPcPgIh,-pewxuzJ30T+uAzI2VU/ixScl3l,-8d3dPKuzESg7zwUCN4/EHHgQw,ywMJ7iVeQoJeP4g8Y+LFFON0,6zp/v1qD//G+NIQBrZkNPPM,-Cagh0So5o3M00c3YaQNED/,-43mzwGJzbR6LtU12BnlkH,znEtj5cReHlX5xnizML5,1RTWMb1CtNM9ctAYF8I,-rnO/QU7V8FhoE1i1wO,-xLH9Ez/mRkhCamVW,hXiljHN+5F2n9R4g,-4cMlWHLtGf2dQT,-9EpY9EO9Z//5Tf,dg7nJaFhflI/,4fwnM1WHVWat,-8x0Sk0Kev4,-1mv0lBwQ2L,2GwSq8+W,hzK5sWC"
    (⟨18446744073709551616, (ceList% "1fB2Qz,-KYXiD2F,w8obrhk,2Nx+HEAJ,-1sYMqIZk,-35k3tNJq,1AHGI3p2,1jTx7Pmd,-MmmBQlC,-bshMxtk,9pwPOmI,-pH1nT+,-tLxDYH,400000"), (ceList% "f2+JIjl,-4dZ0RWz,-1JjJCxio,XkCE9U0,3dTZduoE,-1LkzMrMy,-2hnvzEmP,1eOh11cv,CqJle0j,-nOyhZ2N,-1TyoUN0,2sP6Rd9,-jTLmLw,0"), (ceList% "7V8h8fgXL00000000000000000000000000000000000000,2VYoFX8xxM0000000000000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "-1yn8o,-4M9N/I,-ddVctz,T0PxdV,g/j6UH,-1DkE0aN,faTXS1,10CChdD,-nzdadt,-c+cAS0,7oicXz,-1yOe+,-ueKBi,40000"), (ceList% "40qbo,6DhfYa,-kf4lsF,-kcf2CK,1l9Nr1j,-MIrPP,-1u53iP6,pvvhyq,zbYkpQ,-f4CYeR,-2+VwRI,2f4bom,-hM70F,0"), (ceList% "cGvzUGHOc00000000000000000000000000000000000000000,9FuuBhjii00000000000000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2md5,-F6Fl,-1OdTm,6ALHf,AXZ7L,/LyMa,LPNmP,8Lh47,-9LYCt,-6Ks8O,-1DhWg,-8mDJ,400"), (ceList% "1a2K,-fV9F,-4mUqr,-gp83g,-iPM9T,cOB45,PpWMV,PJkEc,oMmvR,5zm+C,m+cN,-1+lS,0"), (ceList% "6cIv3Ny1100000000000000000000000000000000000000000,1dofpHmNmI00000000000000000000000000000000000000000,17SXqmJB0k00000000000000000000000000000000000000000,ecNZ2WoE1w0000000000000000000000000000000000000000")⟩)

theorem ceBound_27
    (R : _root_.Matrix (Fin 27) (Fin 27) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 27, 0 < R i i) :
    ∃ v : Fin 27 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 27, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((436905 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 27, R i i ^ 2) ^ ((1 : ℝ) / (27 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_27 436905 100000 (by decide) R hupper hdiag

end HermiteSVP.Bkz.CohnElkiesData
