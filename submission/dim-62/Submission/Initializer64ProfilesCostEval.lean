import Submission.Initializer64ProfilesCost
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.Initializer64Profiles
private def sigmaSum (n : Nat) := ∑p∈Finset.range n,sigmaCore (p+1)
private def cellSum (n : Nat) := ∑j∈Finset.range n,cellCore j
private def outerSum (n : Nat) := ∑i∈Finset.range n,cellSum (i+1)
private theorem sigmaSum_0 : sigmaSum 0=0 := rfl
private theorem sigmaCore_1 : sigmaCore 1=2616 := rfl
private theorem sigmaSum_1 : sigmaSum 1=2616 := by
  rw [show 1=(0:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 0+sigmaCore 1=2616
  rw [sigmaSum_0,sigmaCore_1]
private theorem sigmaCore_2 : sigmaCore 2=5834 := rfl
private theorem sigmaSum_2 : sigmaSum 2=8450 := by
  rw [show 2=(1:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 1+sigmaCore 2=8450
  rw [sigmaSum_1,sigmaCore_2]
private theorem sigmaCore_3 : sigmaCore 3=11226 := rfl
private theorem sigmaSum_3 : sigmaSum 3=19676 := by
  rw [show 3=(2:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 2+sigmaCore 3=19676
  rw [sigmaSum_2,sigmaCore_3]
private theorem sigmaCore_4 : sigmaCore 4=19250 := rfl
private theorem sigmaSum_4 : sigmaSum 4=38926 := by
  rw [show 4=(3:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 3+sigmaCore 4=38926
  rw [sigmaSum_3,sigmaCore_4]
private theorem sigmaCore_5 : sigmaCore 5=31316 := rfl
private theorem sigmaSum_5 : sigmaSum 5=70242 := by
  rw [show 5=(4:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 4+sigmaCore 5=70242
  rw [sigmaSum_4,sigmaCore_5]
private theorem sigmaCore_6 : sigmaCore 6=48376 := rfl
private theorem sigmaSum_6 : sigmaSum 6=118618 := by
  rw [show 6=(5:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 5+sigmaCore 6=118618
  rw [sigmaSum_5,sigmaCore_6]
private theorem sigmaCore_7 : sigmaCore 7=68820 := rfl
private theorem sigmaSum_7 : sigmaSum 7=187438 := by
  rw [show 7=(6:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 6+sigmaCore 7=187438
  rw [sigmaSum_6,sigmaCore_7]
private theorem sigmaCore_8 : sigmaCore 8=93856 := rfl
private theorem sigmaSum_8 : sigmaSum 8=281294 := by
  rw [show 8=(7:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 7+sigmaCore 8=281294
  rw [sigmaSum_7,sigmaCore_8]
private theorem sigmaCore_9 : sigmaCore 9=124700 := rfl
private theorem sigmaSum_9 : sigmaSum 9=405994 := by
  rw [show 9=(8:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 8+sigmaCore 9=405994
  rw [sigmaSum_8,sigmaCore_9]
private theorem sigmaCore_10 : sigmaCore 10=164296 := rfl
private theorem sigmaSum_10 : sigmaSum 10=570290 := by
  rw [show 10=(9:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 9+sigmaCore 10=570290
  rw [sigmaSum_9,sigmaCore_10]
private theorem sigmaCore_11 : sigmaCore 11=214538 := rfl
private theorem sigmaSum_11 : sigmaSum 11=784828 := by
  rw [show 11=(10:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 10+sigmaCore 11=784828
  rw [sigmaSum_10,sigmaCore_11]
private theorem sigmaCore_12 : sigmaCore 12=267164 := rfl
private theorem sigmaSum_12 : sigmaSum 12=1051992 := by
  rw [show 12=(11:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 11+sigmaCore 12=1051992
  rw [sigmaSum_11,sigmaCore_12]
private theorem sigmaCore_13 : sigmaCore 13=328118 := rfl
private theorem sigmaSum_13 : sigmaSum 13=1380110 := by
  rw [show 13=(12:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 12+sigmaCore 13=1380110
  rw [sigmaSum_12,sigmaCore_13]
private theorem sigmaCore_14 : sigmaCore 14=397918 := rfl
private theorem sigmaSum_14 : sigmaSum 14=1778028 := by
  rw [show 14=(13:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 13+sigmaCore 14=1778028
  rw [sigmaSum_13,sigmaCore_14]
private theorem sigmaCore_15 : sigmaCore 15=481404 := rfl
private theorem sigmaSum_15 : sigmaSum 15=2259432 := by
  rw [show 15=(14:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 14+sigmaCore 15=2259432
  rw [sigmaSum_14,sigmaCore_15]
private theorem sigmaCore_16 : sigmaCore 16=580384 := rfl
private theorem sigmaSum_16 : sigmaSum 16=2839816 := by
  rw [show 16=(15:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 15+sigmaCore 16=2839816
  rw [sigmaSum_15,sigmaCore_16]
private theorem sigmaCore_17 : sigmaCore 17=680416 := rfl
private theorem sigmaSum_17 : sigmaSum 17=3520232 := by
  rw [show 17=(16:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 16+sigmaCore 17=3520232
  rw [sigmaSum_16,sigmaCore_17]
private theorem sigmaCore_18 : sigmaCore 18=792388 := rfl
private theorem sigmaSum_18 : sigmaSum 18=4312620 := by
  rw [show 18=(17:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 17+sigmaCore 18=4312620
  rw [sigmaSum_17,sigmaCore_18]
private theorem sigmaCore_19 : sigmaCore 19=916264 := rfl
private theorem sigmaSum_19 : sigmaSum 19=5228884 := by
  rw [show 19=(18:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 18+sigmaCore 19=5228884
  rw [sigmaSum_18,sigmaCore_19]
private theorem sigmaCore_20 : sigmaCore 20=1052012 := rfl
private theorem sigmaSum_20 : sigmaSum 20=6280896 := by
  rw [show 20=(19:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 19+sigmaCore 20=6280896
  rw [sigmaSum_19,sigmaCore_20]
private theorem sigmaCore_21 : sigmaCore 21=1208644 := rfl
private theorem sigmaSum_21 : sigmaSum 21=7489540 := by
  rw [show 21=(20:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 20+sigmaCore 21=7489540
  rw [sigmaSum_20,sigmaCore_21]
private theorem sigmaCore_22 : sigmaCore 22=1388688 := rfl
private theorem sigmaSum_22 : sigmaSum 22=8878228 := by
  rw [show 22=(21:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 21+sigmaCore 22=8878228
  rw [sigmaSum_21,sigmaCore_22]
private theorem sigmaCore_23 : sigmaCore 23=1567166 := rfl
private theorem sigmaSum_23 : sigmaSum 23=10445394 := by
  rw [show 23=(22:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 22+sigmaCore 23=10445394
  rw [sigmaSum_22,sigmaCore_23]
private theorem sigmaCore_24 : sigmaCore 24=1758916 := rfl
private theorem sigmaSum_24 : sigmaSum 24=12204310 := by
  rw [show 24=(23:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 23+sigmaCore 24=12204310
  rw [sigmaSum_23,sigmaCore_24]
private theorem sigmaCore_25 : sigmaCore 25=1966274 := rfl
private theorem sigmaSum_25 : sigmaSum 25=14170584 := by
  rw [show 25=(24:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 24+sigmaCore 25=14170584
  rw [sigmaSum_24,sigmaCore_25]
private theorem sigmaCore_26 : sigmaCore 26=2202166 := rfl
private theorem sigmaSum_26 : sigmaSum 26=16372750 := by
  rw [show 26=(25:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 25+sigmaCore 26=16372750
  rw [sigmaSum_25,sigmaCore_26]
private theorem sigmaCore_27 : sigmaCore 27=2470972 := rfl
private theorem sigmaSum_27 : sigmaSum 27=18843722 := by
  rw [show 27=(26:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 26+sigmaCore 27=18843722
  rw [sigmaSum_26,sigmaCore_27]
private theorem sigmaCore_28 : sigmaCore 28=2730352 := rfl
private theorem sigmaSum_28 : sigmaSum 28=21574074 := by
  rw [show 28=(27:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 27+sigmaCore 28=21574074
  rw [sigmaSum_27,sigmaCore_28]
private theorem sigmaCore_29 : sigmaCore 29=3007860 := rfl
private theorem sigmaSum_29 : sigmaSum 29=24581934 := by
  rw [show 29=(28:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 28+sigmaCore 29=24581934
  rw [sigmaSum_28,sigmaCore_29]
private theorem sigmaCore_30 : sigmaCore 30=3303944 := rfl
private theorem sigmaSum_30 : sigmaSum 30=27885878 := by
  rw [show 30=(29:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 29+sigmaCore 30=27885878
  rw [sigmaSum_29,sigmaCore_30]
private theorem sigmaCore_31 : sigmaCore 31=3635456 := rfl
private theorem sigmaSum_31 : sigmaSum 31=31521334 := by
  rw [show 31=(30:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 30+sigmaCore 31=31521334
  rw [sigmaSum_30,sigmaCore_31]
private theorem sigmaCore_32 : sigmaCore 32=4006480 := rfl
private theorem sigmaSum_32 : sigmaSum 32=35527814 := by
  rw [show 32=(31:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 31+sigmaCore 32=35527814
  rw [sigmaSum_31,sigmaCore_32]
private theorem sigmaCore_33 : sigmaCore 33=4362056 := rfl
private theorem sigmaSum_33 : sigmaSum 33=39889870 := by
  rw [show 33=(32:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 32+sigmaCore 33=39889870
  rw [sigmaSum_32,sigmaCore_33]
private theorem sigmaCore_34 : sigmaCore 34=4739862 := rfl
private theorem sigmaSum_34 : sigmaSum 34=44629732 := by
  rw [show 34=(33:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 33+sigmaCore 34=44629732
  rw [sigmaSum_33,sigmaCore_34]
private theorem sigmaCore_35 : sigmaCore 35=5139302 := rfl
private theorem sigmaSum_35 : sigmaSum 35=49769034 := by
  rw [show 35=(34:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 34+sigmaCore 35=49769034
  rw [sigmaSum_34,sigmaCore_35]
private theorem sigmaCore_36 : sigmaCore 36=5559854 := rfl
private theorem sigmaSum_36 : sigmaSum 36=55328888 := by
  rw [show 36=(35:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 35+sigmaCore 36=55328888
  rw [sigmaSum_35,sigmaCore_36]
private theorem sigmaCore_37 : sigmaCore 37=6025972 := rfl
private theorem sigmaSum_37 : sigmaSum 37=61354860 := by
  rw [show 37=(36:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 36+sigmaCore 37=61354860
  rw [sigmaSum_36,sigmaCore_37]
private theorem sigmaCore_38 : sigmaCore 38=6542880 := rfl
private theorem sigmaSum_38 : sigmaSum 38=67897740 := by
  rw [show 38=(37:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 37+sigmaCore 38=67897740
  rw [sigmaSum_37,sigmaCore_38]
private theorem sigmaCore_39 : sigmaCore 39=7036472 := rfl
private theorem sigmaSum_39 : sigmaSum 39=74934212 := by
  rw [show 39=(38:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 38+sigmaCore 39=74934212
  rw [sigmaSum_38,sigmaCore_39]
private theorem sigmaCore_40 : sigmaCore 40=7552016 := rfl
private theorem sigmaSum_40 : sigmaSum 40=82486228 := by
  rw [show 40=(39:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 39+sigmaCore 40=82486228
  rw [sigmaSum_39,sigmaCore_40]
private theorem sigmaCore_41 : sigmaCore 41=8092968 := rfl
private theorem sigmaSum_41 : sigmaSum 41=90579196 := by
  rw [show 41=(40:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 40+sigmaCore 41=90579196
  rw [sigmaSum_40,sigmaCore_41]
private theorem sigmaCore_42 : sigmaCore 42=8690076 := rfl
private theorem sigmaSum_42 : sigmaSum 42=99269272 := by
  rw [show 42=(41:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 41+sigmaCore 42=99269272
  rw [sigmaSum_41,sigmaCore_42]
private theorem sigmaCore_43 : sigmaCore 43=9351326 := rfl
private theorem sigmaSum_43 : sigmaSum 43=108620598 := by
  rw [show 43=(42:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 42+sigmaCore 43=108620598
  rw [sigmaSum_42,sigmaCore_43]
private theorem sigmaCore_44 : sigmaCore 44=9974540 := rfl
private theorem sigmaSum_44 : sigmaSum 44=118595138 := by
  rw [show 44=(43:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 43+sigmaCore 44=118595138
  rw [sigmaSum_43,sigmaCore_44]
private theorem sigmaCore_45 : sigmaCore 45=10625682 := rfl
private theorem sigmaSum_45 : sigmaSum 45=129220820 := by
  rw [show 45=(44:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 44+sigmaCore 45=129220820
  rw [sigmaSum_44,sigmaCore_45]
private theorem sigmaCore_46 : sigmaCore 46=11305130 := rfl
private theorem sigmaSum_46 : sigmaSum 46=140525950 := by
  rw [show 46=(45:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 45+sigmaCore 46=140525950
  rw [sigmaSum_45,sigmaCore_46]
private theorem sigmaCore_47 : sigmaCore 47=12049588 := rfl
private theorem sigmaSum_47 : sigmaSum 47=152575538 := by
  rw [show 47=(46:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 46+sigmaCore 47=152575538
  rw [sigmaSum_46,sigmaCore_47]
private theorem sigmaCore_48 : sigmaCore 48=12866536 := rfl
private theorem sigmaSum_48 : sigmaSum 48=165442074 := by
  rw [show 48=(47:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 47+sigmaCore 48=165442074
  rw [sigmaSum_47,sigmaCore_48]
private theorem sigmaCore_49 : sigmaCore 49=13634736 := rfl
private theorem sigmaSum_49 : sigmaSum 49=179076810 := by
  rw [show 49=(48:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 48+sigmaCore 49=179076810
  rw [sigmaSum_48,sigmaCore_49]
private theorem sigmaCore_50 : sigmaCore 50=14435456 := rfl
private theorem sigmaSum_50 : sigmaSum 50=193512266 := by
  rw [show 50=(49:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 49+sigmaCore 50=193512266
  rw [sigmaSum_49,sigmaCore_50]
private theorem sigmaCore_51 : sigmaCore 51=15267540 := rfl
private theorem sigmaSum_51 : sigmaSum 51=208779806 := by
  rw [show 51=(50:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 50+sigmaCore 51=208779806
  rw [sigmaSum_50,sigmaCore_51]
private theorem sigmaCore_52 : sigmaCore 52=16129976 := rfl
private theorem sigmaSum_52 : sigmaSum 52=224909782 := by
  rw [show 52=(51:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 51+sigmaCore 52=224909782
  rw [sigmaSum_51,sigmaCore_52]
private theorem sigmaCore_53 : sigmaCore 53=17070500 := rfl
private theorem sigmaSum_53 : sigmaSum 53=241980282 := by
  rw [show 53=(52:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 52+sigmaCore 53=241980282
  rw [sigmaSum_52,sigmaCore_53]
private theorem sigmaCore_54 : sigmaCore 54=18098152 := rfl
private theorem sigmaSum_54 : sigmaSum 54=260078434 := by
  rw [show 54=(53:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 53+sigmaCore 54=260078434
  rw [sigmaSum_53,sigmaCore_54]
private theorem sigmaCore_55 : sigmaCore 55=19063938 := rfl
private theorem sigmaSum_55 : sigmaSum 55=279142372 := by
  rw [show 55=(54:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 54+sigmaCore 55=279142372
  rw [sigmaSum_54,sigmaCore_55]
private theorem sigmaCore_56 : sigmaCore 56=20060356 := rfl
private theorem sigmaSum_56 : sigmaSum 56=299202728 := by
  rw [show 56=(55:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 55+sigmaCore 56=299202728
  rw [sigmaSum_55,sigmaCore_56]
private theorem sigmaCore_57 : sigmaCore 57=21091982 := rfl
private theorem sigmaSum_57 : sigmaSum 57=320294710 := by
  rw [show 57=(56:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 56+sigmaCore 57=320294710
  rw [sigmaSum_56,sigmaCore_57]
private theorem sigmaCore_58 : sigmaCore 58=22215226 := rfl
private theorem sigmaSum_58 : sigmaSum 58=342509936 := by
  rw [show 58=(57:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 57+sigmaCore 58=342509936
  rw [sigmaSum_57,sigmaCore_58]
private theorem sigmaCore_59 : sigmaCore 59=23442800 := rfl
private theorem sigmaSum_59 : sigmaSum 59=365952736 := by
  rw [show 59=(58:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 58+sigmaCore 59=365952736
  rw [sigmaSum_58,sigmaCore_59]
private theorem sigmaCore_60 : sigmaCore 60=24586928 := rfl
private theorem sigmaSum_60 : sigmaSum 60=390539664 := by
  rw [show 60=(59:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 59+sigmaCore 60=390539664
  rw [sigmaSum_59,sigmaCore_60]
private theorem sigmaCore_61 : sigmaCore 61=25768784 := rfl
private theorem sigmaSum_61 : sigmaSum 61=416308448 := by
  rw [show 61=(60:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 60+sigmaCore 61=416308448
  rw [sigmaSum_60,sigmaCore_61]
private theorem sigmaCore_62 : sigmaCore 62=26988676 := rfl
private theorem sigmaSum_62 : sigmaSum 62=443297124 := by
  rw [show 62=(61:Nat)+1 from rfl,sigmaSum,Finset.sum_range_succ]
  change sigmaSum 61+sigmaCore 62=443297124
  rw [sigmaSum_61,sigmaCore_62]
private theorem cellCore_0 : cellCore 0=0 := rfl
private theorem cellCore_1 : cellCore 1=252 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 0+14*TargetBudget.determinantDigits 1*3=252
  rw [sigmaSum_0]
  rfl
private theorem cellCore_2 : cellCore 2=2952 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 1+14*TargetBudget.determinantDigits 2*3=2952
  rw [sigmaSum_1]
  rfl
private theorem cellCore_3 : cellCore 3=8870 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 2+14*TargetBudget.determinantDigits 3*3=8870
  rw [sigmaSum_2]
  rfl
private theorem cellCore_4 : cellCore 4=20180 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 3+14*TargetBudget.determinantDigits 4*3=20180
  rw [sigmaSum_3]
  rfl
private theorem cellCore_5 : cellCore 5=39514 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 4+14*TargetBudget.determinantDigits 5*3=39514
  rw [sigmaSum_4]
  rfl
private theorem cellCore_6 : cellCore 6=70956 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 5+14*TargetBudget.determinantDigits 6*3=70956
  rw [sigmaSum_5]
  rfl
private theorem cellCore_7 : cellCore 7=119416 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 6+14*TargetBudget.determinantDigits 7*3=119416
  rw [sigmaSum_6]
  rfl
private theorem cellCore_8 : cellCore 8=188320 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 7+14*TargetBudget.determinantDigits 8*3=188320
  rw [sigmaSum_7]
  rfl
private theorem cellCore_9 : cellCore 9=282260 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 8+14*TargetBudget.determinantDigits 9*3=282260
  rw [sigmaSum_8]
  rfl
private theorem cellCore_10 : cellCore 10=407044 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 9+14*TargetBudget.determinantDigits 10*3=407044
  rw [sigmaSum_9]
  rfl
private theorem cellCore_11 : cellCore 11=571466 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 10+14*TargetBudget.determinantDigits 11*3=571466
  rw [sigmaSum_10]
  rfl
private theorem cellCore_12 : cellCore 12=786088 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 11+14*TargetBudget.determinantDigits 12*3=786088
  rw [sigmaSum_11]
  rfl
private theorem cellCore_13 : cellCore 13=1053336 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 12+14*TargetBudget.determinantDigits 13*3=1053336
  rw [sigmaSum_12]
  rfl
private theorem cellCore_14 : cellCore 14=1381538 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 13+14*TargetBudget.determinantDigits 14*3=1381538
  rw [sigmaSum_13]
  rfl
private theorem cellCore_15 : cellCore 15=1779540 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 14+14*TargetBudget.determinantDigits 15*3=1779540
  rw [sigmaSum_14]
  rfl
private theorem cellCore_16 : cellCore 16=2261070 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 15+14*TargetBudget.determinantDigits 16*3=2261070
  rw [sigmaSum_15]
  rfl
private theorem cellCore_17 : cellCore 17=2841538 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 16+14*TargetBudget.determinantDigits 17*3=2841538
  rw [sigmaSum_16]
  rfl
private theorem cellCore_18 : cellCore 18=3522038 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 17+14*TargetBudget.determinantDigits 18*3=3522038
  rw [sigmaSum_17]
  rfl
private theorem cellCore_19 : cellCore 19=4314510 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 18+14*TargetBudget.determinantDigits 19*3=4314510
  rw [sigmaSum_18]
  rfl
private theorem cellCore_20 : cellCore 20=5230858 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 19+14*TargetBudget.determinantDigits 20*3=5230858
  rw [sigmaSum_19]
  rfl
private theorem cellCore_21 : cellCore 21=6282954 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 20+14*TargetBudget.determinantDigits 21*3=6282954
  rw [sigmaSum_20]
  rfl
private theorem cellCore_22 : cellCore 22=7491724 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 21+14*TargetBudget.determinantDigits 22*3=7491724
  rw [sigmaSum_21]
  rfl
private theorem cellCore_23 : cellCore 23=8880496 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 22+14*TargetBudget.determinantDigits 23*3=8880496
  rw [sigmaSum_22]
  rfl
private theorem cellCore_24 : cellCore 24=10447746 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 23+14*TargetBudget.determinantDigits 24*3=10447746
  rw [sigmaSum_23]
  rfl
private theorem cellCore_25 : cellCore 25=12206746 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 24+14*TargetBudget.determinantDigits 25*3=12206746
  rw [sigmaSum_24]
  rfl
private theorem cellCore_26 : cellCore 26=14173104 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 25+14*TargetBudget.determinantDigits 26*3=14173104
  rw [sigmaSum_25]
  rfl
private theorem cellCore_27 : cellCore 27=16375396 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 26+14*TargetBudget.determinantDigits 27*3=16375396
  rw [sigmaSum_26]
  rfl
private theorem cellCore_28 : cellCore 28=18846452 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 27+14*TargetBudget.determinantDigits 28*3=18846452
  rw [sigmaSum_27]
  rfl
private theorem cellCore_29 : cellCore 29=21576888 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 28+14*TargetBudget.determinantDigits 29*3=21576888
  rw [sigmaSum_28]
  rfl
private theorem cellCore_30 : cellCore 30=24584832 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 29+14*TargetBudget.determinantDigits 30*3=24584832
  rw [sigmaSum_29]
  rfl
private theorem cellCore_31 : cellCore 31=27888860 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 30+14*TargetBudget.determinantDigits 31*3=27888860
  rw [sigmaSum_30]
  rfl
private theorem cellCore_32 : cellCore 32=31524442 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 31+14*TargetBudget.determinantDigits 32*3=31524442
  rw [sigmaSum_31]
  rfl
private theorem cellCore_33 : cellCore 33=35531006 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 32+14*TargetBudget.determinantDigits 33*3=35531006
  rw [sigmaSum_32]
  rfl
private theorem cellCore_34 : cellCore 34=39893146 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 33+14*TargetBudget.determinantDigits 34*3=39893146
  rw [sigmaSum_33]
  rfl
private theorem cellCore_35 : cellCore 35=44633092 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 34+14*TargetBudget.determinantDigits 35*3=44633092
  rw [sigmaSum_34]
  rfl
private theorem cellCore_36 : cellCore 36=49772478 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 35+14*TargetBudget.determinantDigits 36*3=49772478
  rw [sigmaSum_35]
  rfl
private theorem cellCore_37 : cellCore 37=55332416 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 36+14*TargetBudget.determinantDigits 37*3=55332416
  rw [sigmaSum_36]
  rfl
private theorem cellCore_38 : cellCore 38=61358514 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 37+14*TargetBudget.determinantDigits 38*3=61358514
  rw [sigmaSum_37]
  rfl
private theorem cellCore_39 : cellCore 39=67901478 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 38+14*TargetBudget.determinantDigits 39*3=67901478
  rw [sigmaSum_38]
  rfl
private theorem cellCore_40 : cellCore 40=74938034 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 39+14*TargetBudget.determinantDigits 40*3=74938034
  rw [sigmaSum_39]
  rfl
private theorem cellCore_41 : cellCore 41=82490134 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 40+14*TargetBudget.determinantDigits 41*3=82490134
  rw [sigmaSum_40]
  rfl
private theorem cellCore_42 : cellCore 42=90583186 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 41+14*TargetBudget.determinantDigits 42*3=90583186
  rw [sigmaSum_41]
  rfl
private theorem cellCore_43 : cellCore 43=99273388 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 42+14*TargetBudget.determinantDigits 43*3=99273388
  rw [sigmaSum_42]
  rfl
private theorem cellCore_44 : cellCore 44=108624798 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 43+14*TargetBudget.determinantDigits 44*3=108624798
  rw [sigmaSum_43]
  rfl
private theorem cellCore_45 : cellCore 45=118599422 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 44+14*TargetBudget.determinantDigits 45*3=118599422
  rw [sigmaSum_44]
  rfl
private theorem cellCore_46 : cellCore 46=129225188 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 45+14*TargetBudget.determinantDigits 46*3=129225188
  rw [sigmaSum_45]
  rfl
private theorem cellCore_47 : cellCore 47=140530402 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 46+14*TargetBudget.determinantDigits 47*3=140530402
  rw [sigmaSum_46]
  rfl
private theorem cellCore_48 : cellCore 48=152580116 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 47+14*TargetBudget.determinantDigits 48*3=152580116
  rw [sigmaSum_47]
  rfl
private theorem cellCore_49 : cellCore 49=165446736 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 48+14*TargetBudget.determinantDigits 49*3=165446736
  rw [sigmaSum_48]
  rfl
private theorem cellCore_50 : cellCore 50=179081556 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 49+14*TargetBudget.determinantDigits 50*3=179081556
  rw [sigmaSum_49]
  rfl
private theorem cellCore_51 : cellCore 51=193517096 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 50+14*TargetBudget.determinantDigits 51*3=193517096
  rw [sigmaSum_50]
  rfl
private theorem cellCore_52 : cellCore 52=208784720 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 51+14*TargetBudget.determinantDigits 52*3=208784720
  rw [sigmaSum_51]
  rfl
private theorem cellCore_53 : cellCore 53=224914780 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 52+14*TargetBudget.determinantDigits 53*3=224914780
  rw [sigmaSum_52]
  rfl
private theorem cellCore_54 : cellCore 54=241985406 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 53+14*TargetBudget.determinantDigits 54*3=241985406
  rw [sigmaSum_53]
  rfl
private theorem cellCore_55 : cellCore 55=260083642 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 54+14*TargetBudget.determinantDigits 55*3=260083642
  rw [sigmaSum_54]
  rfl
private theorem cellCore_56 : cellCore 56=279147664 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 55+14*TargetBudget.determinantDigits 56*3=279147664
  rw [sigmaSum_55]
  rfl
private theorem cellCore_57 : cellCore 57=299208104 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 56+14*TargetBudget.determinantDigits 57*3=299208104
  rw [sigmaSum_56]
  rfl
private theorem cellCore_58 : cellCore 58=320300170 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 57+14*TargetBudget.determinantDigits 58*3=320300170
  rw [sigmaSum_57]
  rfl
private theorem cellCore_59 : cellCore 59=342515522 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 58+14*TargetBudget.determinantDigits 59*3=342515522
  rw [sigmaSum_58]
  rfl
private theorem cellCore_60 : cellCore 60=365958406 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 59+14*TargetBudget.determinantDigits 60*3=365958406
  rw [sigmaSum_59]
  rfl
private theorem cellCore_61 : cellCore 61=390545418 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 60+14*TargetBudget.determinantDigits 61*3=390545418
  rw [sigmaSum_60]
  rfl
private theorem cellCore_62 : cellCore 62=416314286 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 61+14*TargetBudget.determinantDigits 62*3=416314286
  rw [sigmaSum_61]
  rfl
private theorem cellCore_63 : cellCore 63=443303046 := by
  change 14*TargetBudget.determinantDigits 1^2+sigmaSum 62+14*TargetBudget.determinantDigits 63*3=443303046
  rw [sigmaSum_62]
  rfl
private theorem cellSum_0 : cellSum 0=0 := rfl
private theorem outerSum_0 : outerSum 0=0 := rfl
private theorem cellSum_1 : cellSum 1=0 := by
  rw [show 1=(0:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 0+cellCore 0=0
  rw [cellSum_0,cellCore_0]
private theorem outerSum_1 : outerSum 1=0 := by
  rw [show 1=(0:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 0+cellSum 1=0
  rw [outerSum_0,cellSum_1]
private theorem cellSum_2 : cellSum 2=252 := by
  rw [show 2=(1:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 1+cellCore 1=252
  rw [cellSum_1,cellCore_1]
private theorem outerSum_2 : outerSum 2=252 := by
  rw [show 2=(1:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 1+cellSum 2=252
  rw [outerSum_1,cellSum_2]
private theorem cellSum_3 : cellSum 3=3204 := by
  rw [show 3=(2:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 2+cellCore 2=3204
  rw [cellSum_2,cellCore_2]
private theorem outerSum_3 : outerSum 3=3456 := by
  rw [show 3=(2:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 2+cellSum 3=3456
  rw [outerSum_2,cellSum_3]
private theorem cellSum_4 : cellSum 4=12074 := by
  rw [show 4=(3:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 3+cellCore 3=12074
  rw [cellSum_3,cellCore_3]
private theorem outerSum_4 : outerSum 4=15530 := by
  rw [show 4=(3:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 3+cellSum 4=15530
  rw [outerSum_3,cellSum_4]
private theorem cellSum_5 : cellSum 5=32254 := by
  rw [show 5=(4:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 4+cellCore 4=32254
  rw [cellSum_4,cellCore_4]
private theorem outerSum_5 : outerSum 5=47784 := by
  rw [show 5=(4:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 4+cellSum 5=47784
  rw [outerSum_4,cellSum_5]
private theorem cellSum_6 : cellSum 6=71768 := by
  rw [show 6=(5:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 5+cellCore 5=71768
  rw [cellSum_5,cellCore_5]
private theorem outerSum_6 : outerSum 6=119552 := by
  rw [show 6=(5:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 5+cellSum 6=119552
  rw [outerSum_5,cellSum_6]
private theorem cellSum_7 : cellSum 7=142724 := by
  rw [show 7=(6:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 6+cellCore 6=142724
  rw [cellSum_6,cellCore_6]
private theorem outerSum_7 : outerSum 7=262276 := by
  rw [show 7=(6:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 6+cellSum 7=262276
  rw [outerSum_6,cellSum_7]
private theorem cellSum_8 : cellSum 8=262140 := by
  rw [show 8=(7:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 7+cellCore 7=262140
  rw [cellSum_7,cellCore_7]
private theorem outerSum_8 : outerSum 8=524416 := by
  rw [show 8=(7:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 7+cellSum 8=524416
  rw [outerSum_7,cellSum_8]
private theorem cellSum_9 : cellSum 9=450460 := by
  rw [show 9=(8:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 8+cellCore 8=450460
  rw [cellSum_8,cellCore_8]
private theorem outerSum_9 : outerSum 9=974876 := by
  rw [show 9=(8:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 8+cellSum 9=974876
  rw [outerSum_8,cellSum_9]
private theorem cellSum_10 : cellSum 10=732720 := by
  rw [show 10=(9:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 9+cellCore 9=732720
  rw [cellSum_9,cellCore_9]
private theorem outerSum_10 : outerSum 10=1707596 := by
  rw [show 10=(9:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 9+cellSum 10=1707596
  rw [outerSum_9,cellSum_10]
private theorem cellSum_11 : cellSum 11=1139764 := by
  rw [show 11=(10:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 10+cellCore 10=1139764
  rw [cellSum_10,cellCore_10]
private theorem outerSum_11 : outerSum 11=2847360 := by
  rw [show 11=(10:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 10+cellSum 11=2847360
  rw [outerSum_10,cellSum_11]
private theorem cellSum_12 : cellSum 12=1711230 := by
  rw [show 12=(11:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 11+cellCore 11=1711230
  rw [cellSum_11,cellCore_11]
private theorem outerSum_12 : outerSum 12=4558590 := by
  rw [show 12=(11:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 11+cellSum 12=4558590
  rw [outerSum_11,cellSum_12]
private theorem cellSum_13 : cellSum 13=2497318 := by
  rw [show 13=(12:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 12+cellCore 12=2497318
  rw [cellSum_12,cellCore_12]
private theorem outerSum_13 : outerSum 13=7055908 := by
  rw [show 13=(12:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 12+cellSum 13=7055908
  rw [outerSum_12,cellSum_13]
private theorem cellSum_14 : cellSum 14=3550654 := by
  rw [show 14=(13:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 13+cellCore 13=3550654
  rw [cellSum_13,cellCore_13]
private theorem outerSum_14 : outerSum 14=10606562 := by
  rw [show 14=(13:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 13+cellSum 14=10606562
  rw [outerSum_13,cellSum_14]
private theorem cellSum_15 : cellSum 15=4932192 := by
  rw [show 15=(14:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 14+cellCore 14=4932192
  rw [cellSum_14,cellCore_14]
private theorem outerSum_15 : outerSum 15=15538754 := by
  rw [show 15=(14:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 14+cellSum 15=15538754
  rw [outerSum_14,cellSum_15]
private theorem cellSum_16 : cellSum 16=6711732 := by
  rw [show 16=(15:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 15+cellCore 15=6711732
  rw [cellSum_15,cellCore_15]
private theorem outerSum_16 : outerSum 16=22250486 := by
  rw [show 16=(15:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 15+cellSum 16=22250486
  rw [outerSum_15,cellSum_16]
private theorem cellSum_17 : cellSum 17=8972802 := by
  rw [show 17=(16:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 16+cellCore 16=8972802
  rw [cellSum_16,cellCore_16]
private theorem outerSum_17 : outerSum 17=31223288 := by
  rw [show 17=(16:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 16+cellSum 17=31223288
  rw [outerSum_16,cellSum_17]
private theorem cellSum_18 : cellSum 18=11814340 := by
  rw [show 18=(17:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 17+cellCore 17=11814340
  rw [cellSum_17,cellCore_17]
private theorem outerSum_18 : outerSum 18=43037628 := by
  rw [show 18=(17:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 17+cellSum 18=43037628
  rw [outerSum_17,cellSum_18]
private theorem cellSum_19 : cellSum 19=15336378 := by
  rw [show 19=(18:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 18+cellCore 18=15336378
  rw [cellSum_18,cellCore_18]
private theorem outerSum_19 : outerSum 19=58374006 := by
  rw [show 19=(18:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 18+cellSum 19=58374006
  rw [outerSum_18,cellSum_19]
private theorem cellSum_20 : cellSum 20=19650888 := by
  rw [show 20=(19:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 19+cellCore 19=19650888
  rw [cellSum_19,cellCore_19]
private theorem outerSum_20 : outerSum 20=78024894 := by
  rw [show 20=(19:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 19+cellSum 20=78024894
  rw [outerSum_19,cellSum_20]
private theorem cellSum_21 : cellSum 21=24881746 := by
  rw [show 21=(20:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 20+cellCore 20=24881746
  rw [cellSum_20,cellCore_20]
private theorem outerSum_21 : outerSum 21=102906640 := by
  rw [show 21=(20:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 20+cellSum 21=102906640
  rw [outerSum_20,cellSum_21]
private theorem cellSum_22 : cellSum 22=31164700 := by
  rw [show 22=(21:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 21+cellCore 21=31164700
  rw [cellSum_21,cellCore_21]
private theorem outerSum_22 : outerSum 22=134071340 := by
  rw [show 22=(21:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 21+cellSum 22=134071340
  rw [outerSum_21,cellSum_22]
private theorem cellSum_23 : cellSum 23=38656424 := by
  rw [show 23=(22:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 22+cellCore 22=38656424
  rw [cellSum_22,cellCore_22]
private theorem outerSum_23 : outerSum 23=172727764 := by
  rw [show 23=(22:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 22+cellSum 23=172727764
  rw [outerSum_22,cellSum_23]
private theorem cellSum_24 : cellSum 24=47536920 := by
  rw [show 24=(23:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 23+cellCore 23=47536920
  rw [cellSum_23,cellCore_23]
private theorem outerSum_24 : outerSum 24=220264684 := by
  rw [show 24=(23:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 23+cellSum 24=220264684
  rw [outerSum_23,cellSum_24]
private theorem cellSum_25 : cellSum 25=57984666 := by
  rw [show 25=(24:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 24+cellCore 24=57984666
  rw [cellSum_24,cellCore_24]
private theorem outerSum_25 : outerSum 25=278249350 := by
  rw [show 25=(24:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 24+cellSum 25=278249350
  rw [outerSum_24,cellSum_25]
private theorem cellSum_26 : cellSum 26=70191412 := by
  rw [show 26=(25:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 25+cellCore 25=70191412
  rw [cellSum_25,cellCore_25]
private theorem outerSum_26 : outerSum 26=348440762 := by
  rw [show 26=(25:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 25+cellSum 26=348440762
  rw [outerSum_25,cellSum_26]
private theorem cellSum_27 : cellSum 27=84364516 := by
  rw [show 27=(26:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 26+cellCore 26=84364516
  rw [cellSum_26,cellCore_26]
private theorem outerSum_27 : outerSum 27=432805278 := by
  rw [show 27=(26:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 26+cellSum 27=432805278
  rw [outerSum_26,cellSum_27]
private theorem cellSum_28 : cellSum 28=100739912 := by
  rw [show 28=(27:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 27+cellCore 27=100739912
  rw [cellSum_27,cellCore_27]
private theorem outerSum_28 : outerSum 28=533545190 := by
  rw [show 28=(27:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 27+cellSum 28=533545190
  rw [outerSum_27,cellSum_28]
private theorem cellSum_29 : cellSum 29=119586364 := by
  rw [show 29=(28:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 28+cellCore 28=119586364
  rw [cellSum_28,cellCore_28]
private theorem outerSum_29 : outerSum 29=653131554 := by
  rw [show 29=(28:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 28+cellSum 29=653131554
  rw [outerSum_28,cellSum_29]
private theorem cellSum_30 : cellSum 30=141163252 := by
  rw [show 30=(29:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 29+cellCore 29=141163252
  rw [cellSum_29,cellCore_29]
private theorem outerSum_30 : outerSum 30=794294806 := by
  rw [show 30=(29:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 29+cellSum 30=794294806
  rw [outerSum_29,cellSum_30]
private theorem cellSum_31 : cellSum 31=165748084 := by
  rw [show 31=(30:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 30+cellCore 30=165748084
  rw [cellSum_30,cellCore_30]
private theorem outerSum_31 : outerSum 31=960042890 := by
  rw [show 31=(30:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 30+cellSum 31=960042890
  rw [outerSum_30,cellSum_31]
private theorem cellSum_32 : cellSum 32=193636944 := by
  rw [show 32=(31:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 31+cellCore 31=193636944
  rw [cellSum_31,cellCore_31]
private theorem outerSum_32 : outerSum 32=1153679834 := by
  rw [show 32=(31:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 31+cellSum 32=1153679834
  rw [outerSum_31,cellSum_32]
private theorem cellSum_33 : cellSum 33=225161386 := by
  rw [show 33=(32:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 32+cellCore 32=225161386
  rw [cellSum_32,cellCore_32]
private theorem outerSum_33 : outerSum 33=1378841220 := by
  rw [show 33=(32:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 32+cellSum 33=1378841220
  rw [outerSum_32,cellSum_33]
private theorem cellSum_34 : cellSum 34=260692392 := by
  rw [show 34=(33:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 33+cellCore 33=260692392
  rw [cellSum_33,cellCore_33]
private theorem outerSum_34 : outerSum 34=1639533612 := by
  rw [show 34=(33:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 33+cellSum 34=1639533612
  rw [outerSum_33,cellSum_34]
private theorem cellSum_35 : cellSum 35=300585538 := by
  rw [show 35=(34:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 34+cellCore 34=300585538
  rw [cellSum_34,cellCore_34]
private theorem outerSum_35 : outerSum 35=1940119150 := by
  rw [show 35=(34:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 34+cellSum 35=1940119150
  rw [outerSum_34,cellSum_35]
private theorem cellSum_36 : cellSum 36=345218630 := by
  rw [show 36=(35:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 35+cellCore 35=345218630
  rw [cellSum_35,cellCore_35]
private theorem outerSum_36 : outerSum 36=2285337780 := by
  rw [show 36=(35:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 35+cellSum 36=2285337780
  rw [outerSum_35,cellSum_36]
private theorem cellSum_37 : cellSum 37=394991108 := by
  rw [show 37=(36:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 36+cellCore 36=394991108
  rw [cellSum_36,cellCore_36]
private theorem outerSum_37 : outerSum 37=2680328888 := by
  rw [show 37=(36:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 36+cellSum 37=2680328888
  rw [outerSum_36,cellSum_37]
private theorem cellSum_38 : cellSum 38=450323524 := by
  rw [show 38=(37:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 37+cellCore 37=450323524
  rw [cellSum_37,cellCore_37]
private theorem outerSum_38 : outerSum 38=3130652412 := by
  rw [show 38=(37:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 37+cellSum 38=3130652412
  rw [outerSum_37,cellSum_38]
private theorem cellSum_39 : cellSum 39=511682038 := by
  rw [show 39=(38:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 38+cellCore 38=511682038
  rw [cellSum_38,cellCore_38]
private theorem outerSum_39 : outerSum 39=3642334450 := by
  rw [show 39=(38:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 38+cellSum 39=3642334450
  rw [outerSum_38,cellSum_39]
private theorem cellSum_40 : cellSum 40=579583516 := by
  rw [show 40=(39:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 39+cellCore 39=579583516
  rw [cellSum_39,cellCore_39]
private theorem outerSum_40 : outerSum 40=4221917966 := by
  rw [show 40=(39:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 39+cellSum 40=4221917966
  rw [outerSum_39,cellSum_40]
private theorem cellSum_41 : cellSum 41=654521550 := by
  rw [show 41=(40:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 40+cellCore 40=654521550
  rw [cellSum_40,cellCore_40]
private theorem outerSum_41 : outerSum 41=4876439516 := by
  rw [show 41=(40:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 40+cellSum 41=4876439516
  rw [outerSum_40,cellSum_41]
private theorem cellSum_42 : cellSum 42=737011684 := by
  rw [show 42=(41:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 41+cellCore 41=737011684
  rw [cellSum_41,cellCore_41]
private theorem outerSum_42 : outerSum 42=5613451200 := by
  rw [show 42=(41:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 41+cellSum 42=5613451200
  rw [outerSum_41,cellSum_42]
private theorem cellSum_43 : cellSum 43=827594870 := by
  rw [show 43=(42:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 42+cellCore 42=827594870
  rw [cellSum_42,cellCore_42]
private theorem outerSum_43 : outerSum 43=6441046070 := by
  rw [show 43=(42:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 42+cellSum 43=6441046070
  rw [outerSum_42,cellSum_43]
private theorem cellSum_44 : cellSum 44=926868258 := by
  rw [show 44=(43:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 43+cellCore 43=926868258
  rw [cellSum_43,cellCore_43]
private theorem outerSum_44 : outerSum 44=7367914328 := by
  rw [show 44=(43:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 43+cellSum 44=7367914328
  rw [outerSum_43,cellSum_44]
private theorem cellSum_45 : cellSum 45=1035493056 := by
  rw [show 45=(44:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 44+cellCore 44=1035493056
  rw [cellSum_44,cellCore_44]
private theorem outerSum_45 : outerSum 45=8403407384 := by
  rw [show 45=(44:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 44+cellSum 45=8403407384
  rw [outerSum_44,cellSum_45]
private theorem cellSum_46 : cellSum 46=1154092478 := by
  rw [show 46=(45:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 45+cellCore 45=1154092478
  rw [cellSum_45,cellCore_45]
private theorem outerSum_46 : outerSum 46=9557499862 := by
  rw [show 46=(45:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 45+cellSum 46=9557499862
  rw [outerSum_45,cellSum_46]
private theorem cellSum_47 : cellSum 47=1283317666 := by
  rw [show 47=(46:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 46+cellCore 46=1283317666
  rw [cellSum_46,cellCore_46]
private theorem outerSum_47 : outerSum 47=10840817528 := by
  rw [show 47=(46:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 46+cellSum 47=10840817528
  rw [outerSum_46,cellSum_47]
private theorem cellSum_48 : cellSum 48=1423848068 := by
  rw [show 48=(47:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 47+cellCore 47=1423848068
  rw [cellSum_47,cellCore_47]
private theorem outerSum_48 : outerSum 48=12264665596 := by
  rw [show 48=(47:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 47+cellSum 48=12264665596
  rw [outerSum_47,cellSum_48]
private theorem cellSum_49 : cellSum 49=1576428184 := by
  rw [show 49=(48:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 48+cellCore 48=1576428184
  rw [cellSum_48,cellCore_48]
private theorem outerSum_49 : outerSum 49=13841093780 := by
  rw [show 49=(48:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 48+cellSum 49=13841093780
  rw [outerSum_48,cellSum_49]
private theorem cellSum_50 : cellSum 50=1741874920 := by
  rw [show 50=(49:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 49+cellCore 49=1741874920
  rw [cellSum_49,cellCore_49]
private theorem outerSum_50 : outerSum 50=15582968700 := by
  rw [show 50=(49:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 49+cellSum 50=15582968700
  rw [outerSum_49,cellSum_50]
private theorem cellSum_51 : cellSum 51=1920956476 := by
  rw [show 51=(50:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 50+cellCore 50=1920956476
  rw [cellSum_50,cellCore_50]
private theorem outerSum_51 : outerSum 51=17503925176 := by
  rw [show 51=(50:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 50+cellSum 51=17503925176
  rw [outerSum_50,cellSum_51]
private theorem cellSum_52 : cellSum 52=2114473572 := by
  rw [show 52=(51:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 51+cellCore 51=2114473572
  rw [cellSum_51,cellCore_51]
private theorem outerSum_52 : outerSum 52=19618398748 := by
  rw [show 52=(51:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 51+cellSum 52=19618398748
  rw [outerSum_51,cellSum_52]
private theorem cellSum_53 : cellSum 53=2323258292 := by
  rw [show 53=(52:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 52+cellCore 52=2323258292
  rw [cellSum_52,cellCore_52]
private theorem outerSum_53 : outerSum 53=21941657040 := by
  rw [show 53=(52:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 52+cellSum 53=21941657040
  rw [outerSum_52,cellSum_53]
private theorem cellSum_54 : cellSum 54=2548173072 := by
  rw [show 54=(53:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 53+cellCore 53=2548173072
  rw [cellSum_53,cellCore_53]
private theorem outerSum_54 : outerSum 54=24489830112 := by
  rw [show 54=(53:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 53+cellSum 54=24489830112
  rw [outerSum_53,cellSum_54]
private theorem cellSum_55 : cellSum 55=2790158478 := by
  rw [show 55=(54:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 54+cellCore 54=2790158478
  rw [cellSum_54,cellCore_54]
private theorem outerSum_55 : outerSum 55=27279988590 := by
  rw [show 55=(54:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 54+cellSum 55=27279988590
  rw [outerSum_54,cellSum_55]
private theorem cellSum_56 : cellSum 56=3050242120 := by
  rw [show 56=(55:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 55+cellCore 55=3050242120
  rw [cellSum_55,cellCore_55]
private theorem outerSum_56 : outerSum 56=30330230710 := by
  rw [show 56=(55:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 55+cellSum 56=30330230710
  rw [outerSum_55,cellSum_56]
private theorem cellSum_57 : cellSum 57=3329389784 := by
  rw [show 57=(56:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 56+cellCore 56=3329389784
  rw [cellSum_56,cellCore_56]
private theorem outerSum_57 : outerSum 57=33659620494 := by
  rw [show 57=(56:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 56+cellSum 57=33659620494
  rw [outerSum_56,cellSum_57]
private theorem cellSum_58 : cellSum 58=3628597888 := by
  rw [show 58=(57:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 57+cellCore 57=3628597888
  rw [cellSum_57,cellCore_57]
private theorem outerSum_58 : outerSum 58=37288218382 := by
  rw [show 58=(57:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 57+cellSum 58=37288218382
  rw [outerSum_57,cellSum_58]
private theorem cellSum_59 : cellSum 59=3948898058 := by
  rw [show 59=(58:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 58+cellCore 58=3948898058
  rw [cellSum_58,cellCore_58]
private theorem outerSum_59 : outerSum 59=41237116440 := by
  rw [show 59=(58:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 58+cellSum 59=41237116440
  rw [outerSum_58,cellSum_59]
private theorem cellSum_60 : cellSum 60=4291413580 := by
  rw [show 60=(59:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 59+cellCore 59=4291413580
  rw [cellSum_59,cellCore_59]
private theorem outerSum_60 : outerSum 60=45528530020 := by
  rw [show 60=(59:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 59+cellSum 60=45528530020
  rw [outerSum_59,cellSum_60]
private theorem cellSum_61 : cellSum 61=4657371986 := by
  rw [show 61=(60:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 60+cellCore 60=4657371986
  rw [cellSum_60,cellCore_60]
private theorem outerSum_61 : outerSum 61=50185902006 := by
  rw [show 61=(60:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 60+cellSum 61=50185902006
  rw [outerSum_60,cellSum_61]
private theorem cellSum_62 : cellSum 62=5047917404 := by
  rw [show 62=(61:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 61+cellCore 61=5047917404
  rw [cellSum_61,cellCore_61]
private theorem outerSum_62 : outerSum 62=55233819410 := by
  rw [show 62=(61:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 61+cellSum 62=55233819410
  rw [outerSum_61,cellSum_62]
private theorem cellSum_63 : cellSum 63=5464231690 := by
  rw [show 63=(62:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 62+cellCore 62=5464231690
  rw [cellSum_62,cellCore_62]
private theorem outerSum_63 : outerSum 63=60698051100 := by
  rw [show 63=(62:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 62+cellSum 63=60698051100
  rw [outerSum_62,cellSum_63]
private theorem cellSum_64 : cellSum 64=5907534736 := by
  rw [show 64=(63:Nat)+1 from rfl,cellSum,Finset.sum_range_succ]
  change cellSum 63+cellCore 63=5907534736
  rw [cellSum_63,cellCore_63]
private theorem outerSum_64 : outerSum 64=66605585836 := by
  rw [show 64=(63:Nat)+1 from rfl,outerSum,Finset.sum_range_succ]
  change outerSum 63+cellSum 64=66605585836
  rw [outerSum_63,cellSum_64]
theorem totalCore_64 : totalCore 64=66609255852 := by
  change 14*64^3+outerSum 64=66609255852
  rw [outerSum_64]
  rfl
theorem plan_core_bound (n : Nat) (small : n≤64) :
    coreCost (plan n)≤14*TargetBudget.initializerPairs+TargetBudget.initializerDivision+41664*(30*141+100) := by
  rw [plan_core]
  have bound := totalCore_mono n 64 small
  rw [totalCore_64] at bound
  have counts := TargetBudget.initializer_counts
  rw [counts.1,counts.2]
  omega
end HermiteSVP.Lll.Initializer64Profiles
