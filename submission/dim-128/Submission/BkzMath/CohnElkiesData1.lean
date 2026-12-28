import Submission.BkzMath.CohnElkiesPacked

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace HermiteSVP.Bkz.CohnElkiesData

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesFast

private def ceCert_2 : CeCertSlimI :=
  ceSlim% 2 133 16 8 11 "ZDef4uH7zyp080000,-3Ljml224UcrC+0000,-oJc/dg+dPEXbw000,5eYRpLAR/gM5g000,-8cuuwg5xNj2g000,-svfE/K27i20000,1dF9oXsJFLSg00,1I4rsz40hl800,-4mFEs6cuFs00,7RRRaeJ6b00,wlrY3ukfI0,vtskN5j80,-1MKe3JIjw,1uF1stRM,4jlfD7G,bYi2Ot"
    (⟨268435456, (ceList% "3grC,Yn8,-8TI2,-1ESd,4cq+,-9eJ,-r+2,400"), (ceList% "/dn,85yc,2tpa,-6Vvr,-rQg,1CW/,-if+,0"), (ceList% "juAFtanv4000000000000000,bYaI0bWBLw0000000000000000")⟩)
    (⟨268435456, (ceList% "4jm,hRD,-G71,-BvB,17vk,-34w,-h+U,400"), (ceList% "1yG,hZ0,w9N,-17oE,-jA8,MOM,-bSK,0"), (ceList% "kdfrtWqpI000000000000000000,m99L5N9AE000000000000000000")⟩)
    (⟨268435456, (ceList% "8kl,z7z,5jk,-15/9,-GUw,5K5,400"), (ceList% "1aA,CFb,1NlF,1i+f,-6jI,-c6D,0"), (ceList% "dYUH8iLWR000000000000000000,1w+fSzcLtA000000000000000000,1yDAco9TFo000000000000000000,qgy8GauWW000000000000000000")⟩)

theorem ceBound_2
    (R : _root_.Matrix (Fin 2) (Fin 2) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 2, 0 < R i i) :
    ∃ v : Fin 2 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 2, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((115758 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 2, R i i ^ 2) ^ ((1 : ℝ) / (2 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_2 115758 100000 (by decide) R hupper hdiag

private def ceCert_3 : CeCertSlimI :=
  ceSlim% 3 134 16 8 10 "4iYFh82pR/zfG5Dy0H,-7/BSNlF7Nac91lZ2Y,-23MFvtB6/Z3/Tzce1,evTbKL3O1ioEoklA,8uySSHhZ7sNr2ah,-1SxTCMovD9ypmuZ,-4sU80PtT+RLCa,a6SvJ04hUr/xw,-1DikW0JIChIS,-s8wSxMprn+C,eBY+FC4eUy,2u/UAW+hah,-FN5WOb/2,-34h/c6Eq,1f7jIZF,g9jVJ2"
    (⟨268435456, (ceList% "589j,38c0,-abG0,-1X0l,4CQs,-gFT,-rlH,400"), (ceList% "nA8,a4SK,3uYv,-8cGL,-zqt,1IzD,-hMO,0"), (ceList% "dMp2JHnblw00000000000000,g9bxEw9i700000000000000000")⟩)
    (⟨268435456, (ceList% "2Dn,WpU,-1mK/,-1uN3,1TH5,3dz,-mZU,400"), (ceList% "13K,NcT,1EVN,-239g,-PYr,13t5,-cSC,0"), (ceList% "7s4hAWJ+L000000000000000000,7aPOjA0zp000000000000000000")⟩)
    (⟨268435456, (ceList% "19Wl,632b,5H59,-8YMD,-gO8E,-84CP,-YbT,400"), (ceList% "bPX,5H5u,lWh6,tRGn,fpGQ,1BBi,-u1K,0"), (ceList% "IUdRgXajS00000000000000000,3ERaMJU7/E00000000000000000")⟩)

theorem ceBound_3
    (R : _root_.Matrix (Fin 3) (Fin 3) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 3, 0 < R i i) :
    ∃ v : Fin 3 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 3, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((130605 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 3, R i i ^ 2) ^ ((1 : ℝ) / (3 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_3 130605 100000 (by decide) R hupper hdiag

private def ceCert_4 : CeCertSlimI :=
  ceSlim% 4 148 16 8 10 "g1kJfEQ7Rcvk300000,-s4b22maajxUT00000,-6LkwkZBY5Qc2o0000,Eeb/6tOYxiN50000,ys8GRLHwB8ew000,-54uOrRdy6NI0000,-1j4F342eENc000,rOp3ccseiLg00,-b2uUxQsgo00,-1opoD7nHCs00,eKK9RqdJ00,5e40vA7dg0,-RPpljk00,-7N8wX0B0,27win1w,puk2XX"
    (⟨268435456, (ceList% "7pvp,2Er/,-cPkr,-OP2,525v,-uK2,-p++,400"), (ceList% "1ixu,dyr3,2fyO,-9SGK,-1tD,1Iw2,-hYD,0"), (ceList% "f2cPk75ih000000000000000,pu7A2sqbp00000000000000000")⟩)
    (⟨268435456, (ceList% "2un,15W7,-1Uej,-1khl,275d,-4zb,-m0y,400"), (ceList% "1rP,1bjH,1LDQ,-2Cnp,-FfO,13nB,-cTI,0"), (ceList% "cX9vRpGdH000000000000000000,bjWhXDjQ6w00000000000000000")⟩)
    (⟨268435456, (ceList% "1DaH,7/Mm,5Nkd,-fTo1,-pQ3j,-ch2m,-1BAK,400"), (ceList% "qiY,8UII,wrPB,GXBV,lYst,2tpi,-BDo,0"), (ceList% "1fwhSVStYQ00000000000000000,6xIEC5kGBM00000000000000000")⟩)

theorem ceBound_4
    (R : _root_.Matrix (Fin 4) (Fin 4) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 4, 0 < R i i) :
    ∃ v : Fin 4 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 4, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((145078 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 4, R i i ^ 2) ^ ((1 : ℝ) / (4 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_4 145078 100000 (by decide) R hupper hdiag

private def ceCert_5 : CeCertSlimI :=
  ceSlim% 5 165 16 11 13 "6wlqa30ePFRe2YXwv+JYAz,-dd1m7bogdIb0Wg0mHF24h,-2kVZ+CzFTWLeQZwQu82p4,dqrEEbyPpNS/RMXIax/d,8u1SaaDBy3b2XMqxNzf,-1C/VT4VZfTZWeDdfZPC,-k6PgC0iwDTb9FJzp,8xuOeqD+8wrkW0Xt9,-2sKQKtwmtXQbwcdD,-rfdy5G1WFl+zQLP,e1x4g0dDyOv5Nq,1nvF9LM8fV/am3,-HLjwSP/8U+hQ,-2r4yVB3BsSv1,1D28ORUH7L9,6cGFRcD48e,-23vUYBuXW,-3gmlCjBV,1Cn6WtU,cElaWU"
    (⟨68719476736, (ceList% "-+/la,-42No3,2D4Wb,6QM/S,-3nxV+,-2V1cp,1Bi+/,7u/y,-8+Vc,1000"), (ceList% "1a8Hh,-1O57l,-6arKz,3vSLA,5qcwg,-2EGVZ,-+v7U,EINd,-52zM,0"), (ceList% "1KU4gIKc0g000000000000000000000,5e/Aagagxw00000000000000000000000")⟩)
    (⟨68719476736, (ceList% "-13uU,-p32U,-foHq,1N4ja,-lq5V,-1y0Yn,LK7/,8Nwl,-7N6/,1000"), (ceList% "wyb,6wP7,-10lVZ,-1v3Y,22JoJ,-KdAl,-KVKk,sgTq,-3ZPl,0"), (ceList% "1TIobK2plw000000000000000000000000,1Z7y0qjjjs000000000000000000000000")⟩)
    (⟨268435456, (ceList% "bM2,4ehT,hBaE,nJk8,5jls,-a9Wn,-63tv,-EU9,400"), (ceList% "-wJ1,-2A2a,2b7A,nht8,z0j9,iN5V,2z+4,-kRX,0"), (ceList% "1b1TSniVIk000000000000000000000000,8BKPnez1vw000000000000000000000000,ayoB0xounw000000000000000000000000,2zEq61mhSg000000000000000000000000")⟩)

theorem ceBound_5
    (R : _root_.Matrix (Fin 5) (Fin 5) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 5, 0 < R i i) :
    ∃ v : Fin 5 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 5, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((159228 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 5, R i i ^ 2) ^ ((1 : ℝ) / (5 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_5 159228 100000 (by decide) R hupper hdiag

private def ceCert_6 : CeCertSlimI :=
  ceSlim% 6 178 16 11 13 "3t/SPoGT2KGjbKBH000000,-6yka/3JbZfuoQGEM00000,-18tlQlSIS8Gb4thK00000,5HYsXZwcfJO4pX600000,4VAyrOSOsgZnGm00000,-GyJbGdW5A+F+R00000,-84kLnhouUMpHx0000,3uds9/FPYseBMg000,-snyOmn5cfGlE000,-b8Slwc/P/YuA000,3hyWSH1Ei0fw00,v4wBDqjZCPE00,-afnVyqq5ss00,-SrdxtRPwn00,mLVGlHzsk0,1KE+hMcSz0,-tjwteBFg,-1dNmxur0,oJlmg5,2G1XnQ"
    (⟨68719476736, (ceList% "-1JkEN,-5eZWY,4JSLi,7Mrrw,-4WzvU,-2Oaxi,1QbJ7,3ARk,-8Ln7,1000"), (ceList% "1zUm5,-3dYPN,-7nEnU,5M/Qa,5LK7B,-3pFB5,-RDoA,FmvD,-5bJX,0"), (ceList% "iWEkDAS8L000000000000000000000,16tLLfpeWc00000000000000000000000")⟩)
    (⟨68719476736, (ceList% "-1li7,-AKEL,-5XxT,2c1cc,-NQOQ,-1AgW8,UFKg,68r/,-7zp9,1000"), (ceList% "kp8,3Z23,-1mztl,ntyA,2kKzU,-13gqT,-GUKH,sGPk,-4444,0"), (ceList% "r82YlkqI/000000000000000000000000,qkmWZOa1l000000000000000000000000")⟩)
    (⟨268435456, (ceList% "x6a,6CCX,l5I/,l02v,-3Ib4,-gRTC,-8gPh,-+tc,400"), (ceList% "-xOF,-/FA,aV8k,CRop,KJ0A,mP2G,3jf3,-gzH,0"), (ceList% "kzWR9NMsR000000000000000000000000,2mO3FCQnGU000000000000000000000000,2TedxC9Ujg000000000000000000000000,OVrkyyC3Q000000000000000000000000")⟩)

theorem ceBound_6
    (R : _root_.Matrix (Fin 6) (Fin 6) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 6, 0 < R i i) :
    ∃ v : Fin 6 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 6, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((173085 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 6, R i i ^ 2) ^ ((1 : ℝ) / (6 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_6 173085 100000 (by decide) R hupper hdiag

private def ceCert_7 : CeCertSlimI :=
  ceSlim% 7 191 16 11 13 "Z4HXMyHxL85TiPQ/i+ksmJ,-1I6f/zdLubr1Y+/+UxV62+,-ijh7b8ipGlx0AiOZhxAXC,1heE8oztBYzE/+TG3yMvf,1kpiRhM6BPWAd11l3ce6,-9eKE7PdFTDu+Gmfw4fu,-2X9oqXL4IdwIiHMspG,Lv3bknSI6/uEiipmN,-14lpVX3w+d5eb6tA,-2nzuLr3orr9NlwIF,oZNjTiERQ5UxE+,6h3gCHSauagIGN,-1ugpDHeQLZTGg,-b5vTiCioT5U+,3GXKGyueHvT,kjxErDG1/y,-5srgYzyqi,-h/+Ls/R4,5MZQS9o,qGT1px"
    (⟨68719476736, (ceList% "-2hQ7X,-5Y88q,6eonw,82Fis,-5OoI+,-2BH5k,1USbI,1HEP,-8AHz,1000"), (ceList% "1T1ra,-4gNBI,-7TvIi,7g6N4,5Izxj,-3MBMZ,-KPod,E8jc,-50x7,0"), (ceList% "2y0UiXJwwg000000000000000000000,b3nxZKimU000000000000000000000000")⟩)
    (⟨68719476736, (ceList% "-1kLV,-IPS3,5Csc,2m0dN,-17gj6,-1tE9H,XQqZ,47wI,-7hpw,1000"), (ceList% "ke/,c5Q,-1ysRg,KBYl,2mtTD,-1fpov,-BbwE,rlpy,-3VWA,0"), (ceList% "4yw4f0LIhM000000000000000000000000,48cBv1fyXg000000000000000000000000")⟩)
    (⟨268435456, (ceList% "xjL,c71f,VRY0,1BFoF,WQH7,-ohSM,-ESDK,-ex40,-1iRQ,400"), (ceList% "-1mXz,-7PTN,2l8i,1aaVc,2o9jI,1+UpW,INy9,45yi,-wFE,0"), (ceList% "1oafswBwyw000000000000000000000000,8mK1eaL8Hw000000000000000000000000")⟩)

theorem ceBound_7
    (R : _root_.Matrix (Fin 7) (Fin 7) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 7, 0 < R i i) :
    ∃ v : Fin 7 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 7, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((186721 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 7, R i i ^ 2) ^ ((1 : ℝ) / (7 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_7 186721 100000 (by decide) R hupper hdiag

private def ceCert_8 : CeCertSlimI :=
  ceSlim% 8 205 16 12 14 "fg63ZJOtAL+IK9EW000000,-ry4ULPrla4b1KSgw00000,-491bJJ9NMR1s9H7g00000,hxiV1hRDGAWPvjw00000,j2BsoddIROWxNi00000,-1WnLnOdYC7H/iws0000,-JxROSuews4bDM0000,9metfsyVkMi6f0000,ilI7XhJ1y+Sg000,-sUD0dvOH5HSg000,3vnyYCxQUey000,19EI6V7Vvv0w00,-e2SMPEAyXE00,-22y1rwtWixg0,wgKbJRBzE0,3tWfQVFBI0,-N0bQ8600,-3irQiLtg,ROAWhg,3MX7hP"
    (⟨68719476736, (ceList% "-1t3Kf,-3g+Wu,4CjQc,4L2js,-4wvxJ,-1AFvA,1xQI9,-1hOH,-7AzY,1000"), (ceList% "ZmhK,-2Z67O,-4oFcu,5yJ72,3uEzW,-2/q83,-s4QM,wOHn,-4xoI,0"), (ceList% "1vD0yZ3yUQ000000000000000000000,89Ah7P0It000000000000000000000000")⟩)
    (⟨68719476736, (ceList% "-16Ud,-uaEv,dgsK,1CtiQ,-12x/J,-10iN2,P7W8,1LgK,-6xy8,1000"), (ceList% "5f1,-3C9h,-125Rg,MHcL,1ExH+,-15zFX,-ptew,mUWO,-3zZW,0"), (ceList% "2C3mg8UP1U000000000000000000000000,2osBMw8rr0000000000000000000000000")⟩)
    (⟨268435456, (ceList% "pIY,6DSh,obGb,rcPr,-1jg9,-iGsm,-9qVW,-15Qf,400"), (ceList% "-Ei9,-2fL9,8wrr,ErhS,QqS+,pW/0,3tqo,-nqy,0"), (ceList% "1gSiNA7+Ak000000000000000000000000,9JlZ8fWdr0000000000000000000000000,bOF66lQAFw000000000000000000000000,3c3hLYAhNg000000000000000000000000")⟩)

theorem ceBound_8
    (R : _root_.Matrix (Fin 8) (Fin 8) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 8, 0 < R i i) :
    ∃ v : Fin 8 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 8, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((200155 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 8, R i i ^ 2) ^ ((1 : ℝ) / (8 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_8 200155 100000 (by decide) R hupper hdiag

private def ceCert_9 : CeCertSlimI :=
  ceSlim% 9 217 16 12 14 "1lW0PSJyYRqxVrf6KJ6JLXu,-2e1BdhG78R8wxnY2eKk0Pl,-lXL5GBy794KU7VmneNoiN,1hPPPmIGzjSDAH1StAzTF,1FOnKwF1KFM0UA8YAVLn,-8GDRauGHGKDoM7J0r6g,-4GDAjivEKsbWeIcCbd,FaNMlXlMLhhWypROw,5Y3fd7vyynj7YYnL,-1YajPCklu5VZRlur,4rnwLrBeuWA/bw,4KHJlAaPUV0YRm,-BO8zWekegqOO,-8bASygjd4up2,1B9m1vDFJOl,d3IQpyaY4p,-2737FcpEp,-cI3t68vk,1Qud+bU,cFmpNJ"
    (⟨68719476736, (ceList% "-1Ug3P,-3x8Y0,5NgAn,4EXeb,-5av+1,-1lqM8,1B9Kh,-3E7q,-7h7P,1000"), (ceList% "14x31,-3N0Ut,-4pJJ8,6HxWg,3fW9z,-3h3Wd,-laLK,vZxy,-4uhZ,0"), (ceList% "4zv5TscmYg000000000000000000000,ro8xsYntd000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "-eHP0,-8/lTq,4HXil,rR20P,-jpIV8,-fUsZD,dp1yc,fyRf,-1DzHU,g000"), (ceList% "Ntf,-1nisF,-iIwRu,ff27o,rjiBK,-jaL6r,-61tfW,5JoC1,-Ur0m,0"), (ceList% "99SCGeaG30000000000000000000000000,807+AI41g0000000000000000000000000")⟩)
    (⟨268435456, (ceList% "DNP,feY4,18+IW,1Zikj,12BNO,-B58F,-RP2x,-iTXY,-1Phe,400"), (ceList% "-1Gwp,-9Af6,5bwW,1zB+W,35njo,2xmU/,UERf,5yfI,-yi0,0"), (ceList% "1br9F37TRc000000000000000000000000,7Ix9JAfjhw000000000000000000000000")⟩)

theorem ceBound_9
    (R : _root_.Matrix (Fin 9) (Fin 9) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 9, 0 < R i i) :
    ∃ v : Fin 9 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 9, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((213423 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 9, R i i ^ 2) ^ ((1 : ℝ) / (9 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_9 213423 100000 (by decide) R hupper hdiag

private def ceCert_10 : CeCertSlimI :=
  ceSlim% 10 230 16 12 14 "gru0YxSUej856af6Ow00000,-pTJT142gZ+kbQAudg00000,-3VNCCT3dhMWH9i2J800000,d9TJBoCfZvBy804u00000,iFjYth+JSvAxFwUU0000,-1m2KhEjT4g5s/Dd80000,-QMFyoCzYtk+t9n0000,69RTb5Qlqs881/w000,1mh4O68WOMOvdk000,-i5VBwgW+iTtiA000,-13IUKUucwiyew00,H5iXH6AcNUzg00,-1SdmAAFy/4b00,-19zYvdOP+fzg0,8QFjBhUVSg0,1L8zacnQ1G0,-ds8J0avMM,-1GXPG1QCo,cqvSqNI,1wgmtLT"
    (⟨68719476736, (ceList% "-2nOG9,-3IdWZ,71JYW,4pJdB,-5PzEp,-14drx,1E8uL,-5V0c,-700Q,1000"), (ceList% "1akfB,-4GLYd,-4gyxn,7SfsB,2WLIy,-3yoDy,-eeiM,vkBz,-4t3/,0"), (ceList% "wd+wIL3HU0000000000000000000000,3goltvpuoE000000000000000000000000")⟩)
    (⟨68719476736, (ceList% "-Rnu,-FsT9,rLKJ,1Qcmm,-1rtYB,-Xho+,TQMc,-ksC,-6jHQ,1000"), (ceList% "DB,-8RhR,-1hpfZ,1dGL7,1JB6O,-1kCG6,-ldqU,mttc,-3vsh,0"), (ceList% "19mT8nu5ec0000000000000000000000000,YW25MTPl80000000000000000000000000")⟩)
    (⟨268435456, (ceList% "MA5,kEZ0,1ASNn,2IFlE,1ogZH,-U1zq,-1cJk+,-qJZV,-2FyK,400"), (ceList% "-2ic0,-dxCs,6OGc,2bx7k,4jQXj,3vRm+,1dQQe,7ynx,-JRA,0"), (ceList% "7uKcvlVZ0g000000000000000000000000,OKn8C1I4K0000000000000000000000000")⟩)

theorem ceBound_10
    (R : _root_.Matrix (Fin 10) (Fin 10) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 10, 0 < R i i) :
    ∃ v : Fin 10 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 10, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((226548 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 10, R i i ^ 2) ^ ((1 : ℝ) / (10 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_10 226548 100000 (by decide) R hupper hdiag

private def ceCert_11 : CeCertSlimI :=
  ceSlim% 11 243 16 15 17 "gLAvLqCPMkFtrGyxcmPSYmr3qYG,-pXZrpuORqarqdfWlfrgh/VF+lB,-3JxQsN0c5PRonfk7uBW30sfiKC,bMtygJOFVUhAGDS25vC8/DT+4,hnPzWpIFSKbd7wzOrn8btiBZ,-19/q4RzH9lEoGZYGzpW316v1,-NhXqH2CGNquUEfYlnvimyT,52cxlGwcLvMWw2nHPsI90T,1jg0E/tiK4sWNNJJxmKAK,-enO1+GgvhOhIurWPK25I,-1cw6reC0UJYL/EeWCsP,wDhCuY2x64b8wznsz8,-WAuygu0VbTT+oUUO,-TAD/5Wyrxkl0Z54H,6f4c24HKE+hslmU,1iqKQdfKsvSXrXt,-c7YSbQpn/lXT+,-1s03Rb10Zpzy0,fplqk9JuucZ,1wOlBVPfttU,-cDNQJJfxs,-Zvf77xx0,7tfUggi,I/Aefu"
    (⟨17592186044416, (ceList% "lQWh,1SNpI7,eUYxm,-5jQMaP,jxEYs,4sQAvv,-12xCZ5,-1fO4aB,vblEb,2NfiY,-2pTc6,g000"), (ceList% "-B1ssq,-ig13C,3CAnp9,2irF2,-5z52/F,SZIQC,2NAVbt,-RFMOE,-ngWDb,bw6kC,-1fiA7,0"), (ceList% "9m3QFw87ww0000000000000000000000000000,1hB1RIvNbY0000000000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "5xy5,6YbCo,neMfT,-WYwdC,-D/duD,1B1112,-3+c9n,-NkdsG,hmqEU,37h2a,-2b4Qa,g000"), (ceList% "-aBZ7,-8v3Zs,ngAX8,AwLIE,-1r7x42,-kpabp,1kq7HH,-hPbcO,-iDpAn,8IT1e,-11DeU,0"), (ceList% "ny/sy8nkl00000000000000000000000000000000,mHsSr/O9k00000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-21jT,-9rnB,VRrl,6wfRC,eAj/m,eDNgJ,5qQA/,-1xAwP,-1Up+M,-x5sF,-2zrf,400"), (ceList% "-1kE7,-tz1d,-2rpG4,-4euLh,yuEJ,aDWM5,d+MKU,841QJ,26qcb,akzo,-KPQ,0"), (ceList% "1Q5dzfsFWs0000000000000000000000000000000,c/SGxCBzww0000000000000000000000000000000")⟩)

theorem ceBound_11
    (R : _root_.Matrix (Fin 11) (Fin 11) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 11, 0 < R i i) :
    ∃ v : Fin 11 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 11, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((239456 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 11, R i i ^ 2) ^ ((1 : ℝ) / (11 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_11 239456 100000 (by decide) R hupper hdiag

private def ceCert_12 : CeCertSlimI :=
  ceSlim% 12 256 16 15 17 "kpBWLGrAUhPmO7J/cMxY0000000,-vaZJHbz5f5tvBUJuGVG0000000,-4f7Sa2EmN2fGytWBihhw000000,cH9OO6PyKKwiLSKbkR2000000,jbPHSznJfKaVTbMTEc000000,-1cLitnxA6oZGBTB4hBM00000,-QHeH4+dH8pU4KdHjg00000,4/62BOHICyWybpg0D00000,1qjFcsApSeEAnGzEw0000,-dKJGT5VhBylx+yqE0000,-1s2ob3/HJ37XAto0000,u1mMxFF/JX1C838000,4NDk7Y5g3Dz6w000,-NSaMoJ/FsHClE000,2NkBI47C7uJw000,165NiGbU2OzPQ00,-5UIwZBCm3GC00,-1b0RIaARcvww0,7+Rm8DrPug0,1amex+z8zw0,-6+7sHQBMw,-L7HVLQKg,4byNrJc,tjanHN"
    (⟨17592186044416, (ceList% "5VPQo,2ne6ms,-lC7T0,-6gHrOX,1bUSZn,4O9gwc,-1tTyWv,-1cHxNn,xTK2f,1Yigx,-2lEGP,g000"), (ceList% "-MX6DQ,-4o8kR,4pKzAL,-PDiT0,-6fRXnJ,1BX5TU,2RRm8h,-10I0y8,-kP4P1,bryTW,-1g2SC,0"), (ceList% "5I0HvVDKP00000000000000000000000000000,R7WsISqPk0000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "2imaF,2ujjIN,65GofJ,-iKmcgm,-8cfoaN,suKVcO,-3xCZGr,-cmlmlv,4OtpuC,FI2sp,-y7fOl,40000"), (ceList% "-3hwZ3,-2sZcJ1,7SMN7V,8uCfmb,-rgB7gX,-2gdpFI,mwfh7S,-5RRTbe,-4nzRCp,2aXBlG,-gwQob,0"), (ceList% "g67BYfZi900000000000000000000000000000000,eNbtn5fIgw0000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-1YPh,-8mGc,/ixT,6FEgU,exYYP,egr+d,52zbn,-1GECb,-1V4Le,-wYUG,-2Aah,400"), (ceList% "-1nlS,-tDRi,-2oGuE,-3+f+X,14uO2,b5WIw,e6TDq,81xzG,25rYW,aANk,-G8g,0"), (ceList% "2b5pzHQRKE0000000000000000000000000000000,fXrXWoXQB00000000000000000000000000000000")⟩)

theorem ceBound_12
    (R : _root_.Matrix (Fin 12) (Fin 12) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 12, 0 < R i i) :
    ∃ v : Fin 12 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 12, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((252314 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 12, R i i ^ 2) ^ ((1 : ℝ) / (12 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_12 252314 100000 (by decide) R hupper hdiag

private def ceCert_13 : CeCertSlimI :=
  ceSlim% 13 268 16 15 17 "4/RNhm1ncy2Cyz3cdDNnQeB4OmP,-7bWAX3NtQHlCJ9uD2QXn+vo9CR,-/4Ojz9sMzr+LdKNsQqy+yY00P,2IwcXtpBpUTT3nEBwZJ8hOwua,4uugZG9pMKmmTd7cevw7uz3A,-fR7+Yh0yUFe09bcz5ifoslu,-cHCF423EQtJ6dIqagO1bFE,/Nbn+k8D/VGNVNE1M8eiz,nNodW62kLX0usxNoYfp2,-2Hhq1NuYga4Cc2gBly4j,-v99zCkwWKT7Rk7BBvG,5ILEOodlC/Tk/wnWld,nHTlXeUM3YfzsXcA,-9fZ5Nxv3pfIVkUe4,3wP16ehKJzfVU/,cQsveAfahS25w7,-BLi83s4KGMEV,-dKIt8dHmoQd8,10ubjricPAL,cVmr1MD78W,-O/W5KQ+6,-820V7jpL,m5yG7E,4t/eTb"
    (⟨17592186044416, (ceList% "bJcvo,2MDnfn,-YNQnH,-6Wt+OE,20PBCU,4WZtoO,-1PFDUZ,-18exg/,ztj1x,1hHCM,-2hsWr,g000"), (ceList% "-XbmpX,bzi5Z,4/nUuF,-1FvBsN,-6Gah/F,2eNN86,2Qq6yo,-18ytiG,-iuC8V,bdA7/,-1fDKU,0"), (ceList% "R78vTDdai0000000000000000000000000000,86y9wDQlc0000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "1VCV5,36/uUR,6nHsRV,-lRiaiM,-6QVdpE,uLAsCJ,-5gCnVC,-clG3s8,53TDFo,B3sqM,-xNnlB,40000"), (ceList% "-2xAaB,-2Mv8lk,9xc1PQ,7Zawo6,-uCxMep,-bKLF5,nsT8yH,-6KUGoF,-4cDnv0,2ahy5y,-grgoB,0"), (ceList% "2ztDuYuRVE0000000000000000000000000000000,2g9NYNDkwg0000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2Q3D,-7WBO,1/nIu,ba7V1,mxtol,kmUlU,5HaWx,-3IBZ+,-3ej+B,-Sc+I,-4sVs,400"), (ceList% "-2r4j,-LJWT,-3z8Ec,-4YT6y,4oIJB,jTGfv,mXSuv,cskM7,38+pM,fCXu,-/bO,0"), (ceList% "ddojmqdFl0000000000000000000000000000000,1AMj1XvMWo0000000000000000000000000000000")⟩)

theorem ceBound_13
    (R : _root_.Matrix (Fin 13) (Fin 13) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 13, 0 < R i i) :
    ∃ v : Fin 13 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 13, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((265073 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 13, R i i ^ 2) ^ ((1 : ℝ) / (13 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_13 265073 100000 (by decide) R hupper hdiag

private def ceCert_14 : CeCertSlimI :=
  ceSlim% 14 281 16 15 17 "3oTLPsDBs9HoTFhPF1fQw0000000,-4R6oTmlzPLBpjRiEzz4K0000000,-Ekk2ViOs8TWMR2e/wuLM000000,1EYK+6smzjI3QdabsOYE000000,2K8rw+yqaHtkLBEsArd000000,-9hS9XG4iRWTeqkdgHV000000,-7gsrgl7nCmLDS0zQkQ00000,zXFdIl8riFGm3hNQc00000,cEEVqySIKvrNuogB00000,-1tuJSOC1xeomdQXD00000,-eMDk19bdjir2ILyw000,2/N0+5KxigDOHAVM000,8p8MGs1HWanjNg000,-4JK8JMJJy3cs3c000,74/sLdvoypUug00,6kQ1PsYukwxdw00,-pgUzN0d7M3000,-6EI1yynMW2p00,Bmqltl+pAA0,66cJzC+tAK0,-wWJAvjhJw,-3Q0KcIaWM,jjgu97g,1/W5RIH"
    (⟨17592186044416, (ceList% "ijyVP,3aXeAg,-1zXyfg,-7yeAsD,2N2neo,53hr+Z,-25Hit2,-14WDQE,AHhQz,QcOv,-2eU2G,g000"), (ceList% "-1674QA,stTDd,5AxahD,-2sYZE7,-72uTgS,2OilL7,2PClW6,-1eRmBf,-gPX2G,b4xRL,-1f9e/,0"), (ceList% "mqtBW7vn900000000000000000000000000000,3DWt1pKYF00000000000000000000000000000000")⟩)
    (⟨17592186044416, (ceList% "amw/,f7xnR,nB6wn,-1yBlVy,-fD1Kg,1/CRdI,-ulQAF,-KS2GD,l9acI,1P65l,-22+B2,g000"), (ceList% "-a/z3,-bxfWJ,IDka6,otYYG,-24p0ZD,cwp8x,1tAopk,-v1eXZ,-f9Kjz,8qaOd,-10+cR,0"), (ceList% "1cd7QTBvNo00000000000000000000000000000000,10udQiwVjY00000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2POS,-7dr9,274zf,btXtX,mFh4G,jXZiF,595ou,-3W76C,-3fupc,-S4v2,-4uM9,400"), (ceList% "-2sHT,-Mp2E,-3z4bl,-4GMlA,5bCPs,kHEGw,neZ5V,cskC7,38Zna,gmRC,-RfQ,0"), (ceList% "8v2LJWtDR00000000000000000000000000000000,13mVd5T9pw00000000000000000000000000000000")⟩)

theorem ceBound_14
    (R : _root_.Matrix (Fin 14) (Fin 14) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 14, 0 < R i i) :
    ∃ v : Fin 14 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 14, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((277750 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 14, R i i ^ 2) ^ ((1 : ℝ) / (14 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_14 277750 100000 (by decide) R hupper hdiag

private def ceCert_15 : CeCertSlimI :=
  ceSlim% 15 294 16 16 17 "7xAXFrqe9n33/JOBC1EIEtYy/+tt,-aEU/gP5tBJn6ewE9oiU/hOWYcE8,-1kBb3OdOi8kWfMZuFspzTR9Pz0I,3iYEQwQrFHdSdzS7T+hP1WjsYO,5s7GWe7t3xo+AG/zbw2l3QMRK,-hV0zBhU2g4Q3LK63JLyQWVaT,-dMpTo2/chTUuOA2Z+9hqSHX,11neop+uTahi4Cul8JGED9b,meBVPNc9J2BdeAszw4uw8,-2yvTY578tlX9c2wnT25sp,-neuY2uf7t7l3N6warPp,51QJKV1NGAUTcCkC8Z8,4eLQ0zTyhwmmb7BUX,-7HT48zWAH7yXdPAg+,ATq/Xrd+qhnkHdl,9UX0t0h4M4E+/wi,-1gcVOUjrnGCYfp,-9YCBYjvqVB+Cu,1Fz1jcnFXBNo,8H4ymu4mpIE,-1gLyMqvd2p,-5dwaKuLuD,BARpJoW,2sZFhqy"
    (⟨17592186044416, (ceList% "fCmo4,22/q39,-1uvSGu,-59x6z3,2zeK5f,3EmGc5,-1S78b5,-O+Kht,wjjw1,aEgu,-23Na0,g000"), (ceList% "-I5ZCa,vCRPR,3HE4Eq,-2h/ju4,-4XCPWu,2wbSzP,24mY56,-15bik7,-cjSeC,9OlXC,-1bm8Q,0"), (ceList% "1HPTMu9I0E00000000000000000000000000000,jDJ7ktMuF00000000000000000000000000000000")⟩)
    (⟨4503599627370496, (ceList% "3SjDK,53LNRR,5h6c1c,-tADFcY,mOg36,ynSe9N,-b0PxJ3,-bbE3Xe,5L07zX,hJ3uH,-vGNTC,40000"), (ceList% "-34Nkv,-37onq6,e4Gz4u,3nU56B,-BBxpEZ,818szJ,nZP3jH,-9oVXCR,-3nAjdC,26bo7Q,-gyde4,0"), (ceList% "1xB44u/U+400000000000000000000000000000000,1f7xMq9WlA00000000000000000000000000000000")⟩)
    (⟨268435456, (ceList% "-2xGM,-2o3k,2rJMk,bPW+t,m59+N,ioxTC,3Tay4,-4kO0S,-3hhst,-RKzw,-4wme,400"), (ceList% "-2Jb/,-MHXE,-3kMj6,-3DCDs,6ZDqP,lVEzg,nm4pT,cegwe,34ZXs,gUpj,-Fi1,0"), (ceList% "ievnbvQ9y00000000000000000000000000000000,2jsYTwDhGM00000000000000000000000000000000")⟩)

theorem ceBound_15
    (R : _root_.Matrix (Fin 15) (Fin 15) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin 15, 0 < R i i) :
    ∃ v : Fin 15 → ℤ, v ≠ 0 ∧
      ∑ i : Fin 15, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((290346 : ℝ) / (100000 : ℝ)) * (∏ i : Fin 15, R i i ^ 2) ^ ((1 : ℝ) / (15 : ℝ)) :=
  checkCeCertSlimI_sound ceCert_15 290346 100000 (by decide) R hupper hdiag

end HermiteSVP.Bkz.CohnElkiesData
