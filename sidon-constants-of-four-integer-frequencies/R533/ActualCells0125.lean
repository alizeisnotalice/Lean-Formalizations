module
public import R533.ActualVertices0125

@[expose] public section
namespace R533.Actual

theorem cell0125_0:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (15109689/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_39 (show ((2833443/2000000:ℚ):ℝ)≤((15109689/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_40 (show ((69944197/50000000:ℚ):ℝ)≤((15109689/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_46 (show ((15109689/10000000:ℚ):ℝ)≤((15109689/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_47 (show ((148632959/100000000:ℚ):ℝ)≤((15109689/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_1:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (148632959/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_40 (show ((69944197/50000000:ℚ):ℝ)≤((148632959/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_41 (show ((133306889/100000000:ℚ):ℝ)≤((148632959/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_47 (show ((148632959/100000000:ℚ):ℝ)≤((148632959/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_48 (show ((145211067/100000000:ℚ):ℝ)≤((148632959/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_2:closedDualRectangle freq0125 (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152956523/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_46 (show ((15109689/10000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_47 (show ((148632959/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_51 (show ((152956523/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_52 (show ((75988967/50000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_3:closedDualRectangle freq0125 (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75988967/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_47 (show ((148632959/100000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_48 (show ((145211067/100000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_52 (show ((75988967/50000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_53 (show ((144725787/100000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_4:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_0 using 1 <;> norm_num
  · convert cell0125_1 using 1 <;> norm_num
  · convert cell0125_2 using 1 <;> norm_num
  · convert cell0125_3 using 1 <;> norm_num

theorem cell0125_5:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (145211067/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_41 (show ((133306889/100000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_42 (show ((60890987/50000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_48 (show ((145211067/100000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_49 (show ((33491141/25000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_6:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (33491141/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_42 (show ((60890987/50000000:ℚ):ℝ)≤((33491141/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_43 (show ((100000017/100000000:ℚ):ℝ)≤((33491141/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_49 (show ((33491141/25000000:ℚ):ℝ)≤((33491141/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_50 (show ((126840023/100000000:ℚ):ℝ)≤((33491141/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_7:closedDualRectangle freq0125 (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (145211067/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_48 (show ((145211067/100000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_49 (show ((33491141/25000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_53 (show ((144725787/100000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_54 (show ((28320149/20000000:ℚ):ℝ)≤((145211067/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_8:closedDualRectangle freq0125 (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (28320149/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_49 (show ((33491141/25000000:ℚ):ℝ)≤((28320149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_50 (show ((126840023/100000000:ℚ):ℝ)≤((28320149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_54 (show ((28320149/20000000:ℚ):ℝ)≤((28320149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_55 (show ((70671511/50000000:ℚ):ℝ)≤((28320149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_9:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_5 using 1 <;> norm_num
  · convert cell0125_6 using 1 <;> norm_num
  · convert cell0125_7 using 1 <;> norm_num
  · convert cell0125_8 using 1 <;> norm_num

theorem cell0125_10:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152956523/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_51 (show ((152956523/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_52 (show ((75988967/50000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_60 (show ((148603149/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_61 (show ((147220673/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_11:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75988967/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_52 (show ((75988967/50000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_53 (show ((144725787/100000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_61 (show ((147220673/100000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_62 (show ((72669073/50000000:ℚ):ℝ)≤((75988967/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_12:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (148603149/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_60 (show ((148603149/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_61 (show ((147220673/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_69 (show ((70227417/50000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_70 (show ((140230091/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_13:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (147220673/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_61 (show ((147220673/100000000:ℚ):ℝ)≤((147220673/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_62 (show ((72669073/50000000:ℚ):ℝ)≤((147220673/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_70 (show ((140230091/100000000:ℚ):ℝ)≤((147220673/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_71 (show ((35416453/25000000:ℚ):ℝ)≤((147220673/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_14:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_10 using 1 <;> norm_num
  · convert cell0125_11 using 1 <;> norm_num
  · convert cell0125_12 using 1 <;> norm_num
  · convert cell0125_13 using 1 <;> norm_num

theorem cell0125_15:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73468889/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_53 (show ((144725787/100000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_54 (show ((28320149/20000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_62 (show ((72669073/50000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_63 (show ((73468889/50000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_16:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (147000993/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_54 (show ((28320149/20000000:ℚ):ℝ)≤((147000993/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_55 (show ((70671511/50000000:ℚ):ℝ)≤((147000993/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_63 (show ((73468889/50000000:ℚ):ℝ)≤((147000993/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_64 (show ((147000993/100000000:ℚ):ℝ)≤((147000993/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_17:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73468889/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_62 (show ((72669073/50000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_63 (show ((73468889/50000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_71 (show ((35416453/25000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_72 (show ((146124767/100000000:ℚ):ℝ)≤((73468889/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_18:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (37636471/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_63 (show ((73468889/50000000:ℚ):ℝ)≤((37636471/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_64 (show ((147000993/100000000:ℚ):ℝ)≤((37636471/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_72 (show ((146124767/100000000:ℚ):ℝ)≤((37636471/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_73 (show ((37636471/25000000:ℚ):ℝ)≤((37636471/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_19:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_15 using 1 <;> norm_num
  · convert cell0125_16 using 1 <;> norm_num
  · convert cell0125_17 using 1 <;> norm_num
  · convert cell0125_18 using 1 <;> norm_num

theorem cell0125_20:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0125_4 using 1 <;> norm_num
  · convert cell0125_9 using 1 <;> norm_num
  · convert cell0125_14 using 1 <;> norm_num
  · convert cell0125_19 using 1 <;> norm_num

theorem cell0125_21:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (70671511/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_43 (show ((100000017/100000000:ℚ):ℝ)≤((70671511/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_44 (show ((133306889/100000000:ℚ):ℝ)≤((70671511/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_55 (show ((70671511/50000000:ℚ):ℝ)≤((70671511/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_57 (show ((33469477/25000000:ℚ):ℝ)≤((70671511/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_22:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (2833443/2000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_44 (show ((133306889/100000000:ℚ):ℝ)≤((2833443/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_45 (show ((2833443/2000000:ℚ):ℝ)≤((2833443/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_57 (show ((33469477/25000000:ℚ):ℝ)≤((2833443/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_59 (show ((7785457/6250000:ℚ):ℝ)≤((2833443/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_23:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (3704197/2500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_55 (show ((70671511/50000000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_56 (show ((68650209/50000000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_64 (show ((147000993/100000000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_65 (show ((3704197/2500000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_24:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (3704197/2500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_56 (show ((68650209/50000000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_57 (show ((33469477/25000000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_65 (show ((3704197/2500000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_66 (show ((9087067/6250000:ℚ):ℝ)≤((3704197/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_25:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153885509/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_64 (show ((147000993/100000000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_65 (show ((3704197/2500000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_73 (show ((37636471/25000000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_74 (show ((153885509/100000000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_26:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153885509/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_65 (show ((3704197/2500000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_66 (show ((9087067/6250000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_74 (show ((153885509/100000000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_75 (show ((7530569/5000000:ℚ):ℝ)≤((153885509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_27:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_23 using 1 <;> norm_num
  · convert cell0125_24 using 1 <;> norm_num
  · convert cell0125_25 using 1 <;> norm_num
  · convert cell0125_26 using 1 <;> norm_num

theorem cell0125_28:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9087067/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_57 (show ((33469477/25000000:ℚ):ℝ)≤((9087067/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_58 (show ((3248977/2500000:ℚ):ℝ)≤((9087067/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_66 (show ((9087067/6250000:ℚ):ℝ)≤((9087067/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_67 (show ((139744453/100000000:ℚ):ℝ)≤((9087067/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_29:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (139744453/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_58 (show ((3248977/2500000:ℚ):ℝ)≤((139744453/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_59 (show ((7785457/6250000:ℚ):ℝ)≤((139744453/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_67 (show ((139744453/100000000:ℚ):ℝ)≤((139744453/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_68 (show ((16768411/12500000:ℚ):ℝ)≤((139744453/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_30:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (7530569/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_66 (show ((9087067/6250000:ℚ):ℝ)≤((7530569/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_67 (show ((139744453/100000000:ℚ):ℝ)≤((7530569/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_75 (show ((7530569/5000000:ℚ):ℝ)≤((7530569/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_76 (show ((2885071/2000000:ℚ):ℝ)≤((7530569/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_31:closedDualRectangle freq0125 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (2885071/2000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_67 (show ((139744453/100000000:ℚ):ℝ)≤((2885071/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_68 (show ((16768411/12500000:ℚ):ℝ)≤((2885071/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_76 (show ((2885071/2000000:ℚ):ℝ)≤((2885071/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_77 (show ((141248461/100000000:ℚ):ℝ)≤((2885071/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_32:closedDualRectangle freq0125 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_28 using 1 <;> norm_num
  · convert cell0125_29 using 1 <;> norm_num
  · convert cell0125_30 using 1 <;> norm_num
  · convert cell0125_31 using 1 <;> norm_num

theorem cell0125_33:closedDualRectangle freq0125 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0125_21 using 1 <;> norm_num
  · convert cell0125_22 using 1 <;> norm_num
  · convert cell0125_27 using 1 <;> norm_num
  · convert cell0125_32 using 1 <;> norm_num

theorem cell0125_34:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (147816313/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_0 (show ((2833443/2000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_1 (show ((147816313/100000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_9 (show ((64063919/50000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_10 (show ((65410231/50000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_35:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (147816313/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_1 (show ((147816313/100000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_2 (show ((29391149/20000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_10 (show ((65410231/50000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_11 (show ((33469729/25000000:ℚ):ℝ)≤((147816313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_36:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (65410231/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_9 (show ((64063919/50000000:ℚ):ℝ)≤((65410231/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_10 (show ((65410231/50000000:ℚ):ℝ)≤((65410231/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_18 (show ((7785457/6250000:ℚ):ℝ)≤((65410231/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_19 (show ((120307129/100000000:ℚ):ℝ)≤((65410231/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_37:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (33469729/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_10 (show ((65410231/50000000:ℚ):ℝ)≤((33469729/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_11 (show ((33469729/25000000:ℚ):ℝ)≤((33469729/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_19 (show ((120307129/100000000:ℚ):ℝ)≤((33469729/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_20 (show ((118065569/100000000:ℚ):ℝ)≤((33469729/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_38:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_34 using 1 <;> norm_num
  · convert cell0125_35 using 1 <;> norm_num
  · convert cell0125_36 using 1 <;> norm_num
  · convert cell0125_37 using 1 <;> norm_num

theorem cell0125_39:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (29391149/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_2 (show ((29391149/20000000:ℚ):ℝ)≤((29391149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_3 (show ((73181839/50000000:ℚ):ℝ)≤((29391149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_11 (show ((33469729/25000000:ℚ):ℝ)≤((29391149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_12 (show ((34240631/25000000:ℚ):ℝ)≤((29391149/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_40:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73181839/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_3 (show ((73181839/50000000:ℚ):ℝ)≤((73181839/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_4 (show ((28352959/20000000:ℚ):ℝ)≤((73181839/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_12 (show ((34240631/25000000:ℚ):ℝ)≤((73181839/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_13 (show ((28448701/20000000:ℚ):ℝ)≤((73181839/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_41:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (34240631/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_11 (show ((33469729/25000000:ℚ):ℝ)≤((34240631/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_12 (show ((34240631/25000000:ℚ):ℝ)≤((34240631/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_20 (show ((118065569/100000000:ℚ):ℝ)≤((34240631/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_21 (show ((4854937/4000000:ℚ):ℝ)≤((34240631/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_42:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (28448701/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_12 (show ((34240631/25000000:ℚ):ℝ)≤((28448701/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_13 (show ((28448701/20000000:ℚ):ℝ)≤((28448701/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_21 (show ((4854937/4000000:ℚ):ℝ)≤((28448701/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_22 (show ((133140629/100000000:ℚ):ℝ)≤((28448701/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_43:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_39 using 1 <;> norm_num
  · convert cell0125_40 using 1 <;> norm_num
  · convert cell0125_41 using 1 <;> norm_num
  · convert cell0125_42 using 1 <;> norm_num

theorem cell0125_44:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (141248461/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_18 (show ((7785457/6250000:ℚ):ℝ)≤((141248461/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_20 (show ((118065569/100000000:ℚ):ℝ)≤((141248461/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_32 (show ((141248461/100000000:ℚ):ℝ)≤((141248461/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_33 (show ((25111599/20000000:ℚ):ℝ)≤((141248461/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_45:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (133140629/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_20 (show ((118065569/100000000:ℚ):ℝ)≤((133140629/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_22 (show ((133140629/100000000:ℚ):ℝ)≤((133140629/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_33 (show ((25111599/20000000:ℚ):ℝ)≤((133140629/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_34 (show ((24193343/20000000:ℚ):ℝ)≤((133140629/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_46:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0125_38 using 1 <;> norm_num
  · convert cell0125_43 using 1 <;> norm_num
  · convert cell0125_44 using 1 <;> norm_num
  · convert cell0125_45 using 1 <;> norm_num

theorem cell0125_47:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75347547/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_4 (show ((28352959/20000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_5 (show ((73181839/50000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_13 (show ((28448701/20000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_14 (show ((75347547/50000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_48:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (77131089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_5 (show ((73181839/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_6 (show ((29391149/20000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_14 (show ((75347547/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_15 (show ((77131089/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_49:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75347547/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_13 (show ((28448701/20000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_14 (show ((75347547/50000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_22 (show ((133140629/100000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_23 (show ((72195931/50000000:ℚ):ℝ)≤((75347547/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_50:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (77131089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_14 (show ((75347547/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_15 (show ((77131089/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_23 (show ((72195931/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_24 (show ((73933621/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_51:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_47 using 1 <;> norm_num
  · convert cell0125_48 using 1 <;> norm_num
  · convert cell0125_49 using 1 <;> norm_num
  · convert cell0125_50 using 1 <;> norm_num

theorem cell0125_52:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (77131089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_6 (show ((29391149/20000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_7 (show ((147816313/100000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_15 (show ((77131089/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_16 (show ((15316571/10000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_53:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (15316571/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_7 (show ((147816313/100000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_8 (show ((144871483/100000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_16 (show ((15316571/10000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_17 (show ((15109689/10000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_54:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (77131089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_15 (show ((77131089/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_16 (show ((15316571/10000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_24 (show ((73933621/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_25 (show ((75844031/50000000:ℚ):ℝ)≤((77131089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_55:closedDualRectangle freq0125 (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (15316571/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_16 (show ((15316571/10000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_17 (show ((15109689/10000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_25 (show ((75844031/50000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_26 (show ((152956523/100000000:ℚ):ℝ)≤((15316571/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_56:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_52 using 1 <;> norm_num
  · convert cell0125_53 using 1 <;> norm_num
  · convert cell0125_54 using 1 <;> norm_num
  · convert cell0125_55 using 1 <;> norm_num

theorem cell0125_57:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (72195931/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_22 (show ((133140629/100000000:ℚ):ℝ)≤((72195931/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_23 (show ((72195931/50000000:ℚ):ℝ)≤((72195931/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_27 (show ((62384569/50000000:ℚ):ℝ)≤((72195931/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_28 (show ((136383581/100000000:ℚ):ℝ)≤((72195931/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_58:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73933621/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_23 (show ((72195931/50000000:ℚ):ℝ)≤((73933621/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_24 (show ((73933621/50000000:ℚ):ℝ)≤((73933621/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_28 (show ((136383581/100000000:ℚ):ℝ)≤((73933621/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_29 (show ((71587441/50000000:ℚ):ℝ)≤((73933621/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_59:closedDualRectangle freq0125 (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (136383581/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_27 (show ((62384569/50000000:ℚ):ℝ)≤((136383581/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_28 (show ((136383581/100000000:ℚ):ℝ)≤((136383581/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_34 (show ((24193343/20000000:ℚ):ℝ)≤((136383581/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_35 (show ((25765911/20000000:ℚ):ℝ)≤((136383581/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_60:closedDualRectangle freq0125 (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (71587441/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_28 (show ((136383581/100000000:ℚ):ℝ)≤((71587441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_29 (show ((71587441/50000000:ℚ):ℝ)≤((71587441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_35 (show ((25765911/20000000:ℚ):ℝ)≤((71587441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_36 (show ((135118223/100000000:ℚ):ℝ)≤((71587441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_61:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_57 using 1 <;> norm_num
  · convert cell0125_58 using 1 <;> norm_num
  · convert cell0125_59 using 1 <;> norm_num
  · convert cell0125_60 using 1 <;> norm_num

theorem cell0125_62:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75844031/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_24 (show ((73933621/50000000:ℚ):ℝ)≤((75844031/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_25 (show ((75844031/50000000:ℚ):ℝ)≤((75844031/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_29 (show ((71587441/50000000:ℚ):ℝ)≤((75844031/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_30 (show ((147622769/100000000:ℚ):ℝ)≤((75844031/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_63:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152956523/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_25 (show ((75844031/50000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_26 (show ((152956523/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_30 (show ((147622769/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_31 (show ((148603149/100000000:ℚ):ℝ)≤((152956523/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_64:closedDualRectangle freq0125 (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (147622769/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_29 (show ((71587441/50000000:ℚ):ℝ)≤((147622769/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_30 (show ((147622769/100000000:ℚ):ℝ)≤((147622769/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_36 (show ((135118223/100000000:ℚ):ℝ)≤((147622769/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_37 (show ((139501731/100000000:ℚ):ℝ)≤((147622769/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_65:closedDualRectangle freq0125 (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0125 freq0125_injective (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (148603149/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0125_30 (show ((147622769/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_31 (show ((148603149/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_37 (show ((139501731/100000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0125_38 (show ((70227417/50000000:ℚ):ℝ)≤((148603149/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0125_66:closedDualRectangle freq0125 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0125_62 using 1 <;> norm_num
  · convert cell0125_63 using 1 <;> norm_num
  · convert cell0125_64 using 1 <;> norm_num
  · convert cell0125_65 using 1 <;> norm_num

theorem cell0125_67:closedDualRectangle freq0125 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0125 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0125_51 using 1 <;> norm_num
  · convert cell0125_56 using 1 <;> norm_num
  · convert cell0125_61 using 1 <;> norm_num
  · convert cell0125_66 using 1 <;> norm_num

theorem actual_dual_cover_0125:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0125 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0125 (1617/1000:ℚ) cell0125_20 cell0125_33 cell0125_46 cell0125_67
end R533.Actual
