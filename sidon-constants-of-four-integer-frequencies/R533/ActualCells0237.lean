module
public import R533.ActualVertices0237

@[expose] public section
namespace R533.Actual

theorem cell0237_0:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (5136609/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_42 (show ((61324807/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_43 (show ((5136609/4000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_49 (show ((24150989/20000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_50 (show ((61557763/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_1:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (5136609/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_43 (show ((5136609/4000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_44 (show ((121422807/100000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_50 (show ((61557763/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_51 (show ((24844483/20000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_2:closedDualRectangle freq0237 (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (61557763/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_49 (show ((24150989/20000000:ℚ):ℝ)≤((61557763/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_50 (show ((61557763/50000000:ℚ):ℝ)≤((61557763/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_55 (show ((717293/625000:ℚ):ℝ)≤((61557763/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_56 (show ((119690187/100000000:ℚ):ℝ)≤((61557763/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_3:closedDualRectangle freq0237 (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (24844483/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_50 (show ((61557763/50000000:ℚ):ℝ)≤((24844483/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_51 (show ((24844483/20000000:ℚ):ℝ)≤((24844483/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_56 (show ((119690187/100000000:ℚ):ℝ)≤((24844483/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_57 (show ((122047743/100000000:ℚ):ℝ)≤((24844483/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_4:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_0 using 1 <;> norm_num
  · convert cell0237_1 using 1 <;> norm_num
  · convert cell0237_2 using 1 <;> norm_num
  · convert cell0237_3 using 1 <;> norm_num

theorem cell0237_5:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (122047743/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_44 (show ((121422807/100000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_45 (show ((4000001/4000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_57 (show ((122047743/100000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_59 (show ((121964541/100000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_6:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ) (122047743/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_55 (show ((717293/625000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_57 (show ((122047743/100000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_71 (show ((119714031/100000000:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_72 (show ((475448/390625:ℚ):ℝ)≤((122047743/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_7:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (65022837/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_57 (show ((122047743/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_58 (show ((128454179/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_64 (show ((127305063/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_65 (show ((65022837/50000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_8:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (65022837/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_58 (show ((128454179/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_59 (show ((121964541/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_65 (show ((65022837/50000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_66 (show ((2572087/2000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_9:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (65022837/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_64 (show ((127305063/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_65 (show ((65022837/50000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_72 (show ((475448/390625:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_73 (show ((129338393/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_10:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (65022837/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_65 (show ((65022837/50000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_66 (show ((2572087/2000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_73 (show ((129338393/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_74 (show ((124345543/100000000:ℚ):ℝ)≤((65022837/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_11:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_7 using 1 <;> norm_num
  · convert cell0237_8 using 1 <;> norm_num
  · convert cell0237_9 using 1 <;> norm_num
  · convert cell0237_10 using 1 <;> norm_num

theorem cell0237_12:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0237_4 using 1 <;> norm_num
  · convert cell0237_5 using 1 <;> norm_num
  · convert cell0237_6 using 1 <;> norm_num
  · convert cell0237_11 using 1 <;> norm_num

theorem cell0237_13:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ) (24435759/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_45 (show ((4000001/4000000:ℚ):ℝ)≤((24435759/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_46 (show ((121422807/100000000:ℚ):ℝ)≤((24435759/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_59 (show ((121964541/100000000:ℚ):ℝ)≤((24435759/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_61 (show ((24435759/20000000:ℚ):ℝ)≤((24435759/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_14:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (5136609/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_46 (show ((121422807/100000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_47 (show ((5136609/4000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_52 (show ((62905071/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_53 (show ((127472737/100000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_15:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (5136609/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_47 (show ((5136609/4000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_48 (show ((61324807/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_53 (show ((127472737/100000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_54 (show ((63831959/50000000:ℚ):ℝ)≤((5136609/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_16:closedDualRectangle freq0237 (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (6465199/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_52 (show ((62905071/50000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_53 (show ((127472737/100000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_61 (show ((24435759/20000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_62 (show ((6465199/5000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_17:closedDualRectangle freq0237 (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (6465199/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_53 (show ((127472737/100000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_54 (show ((63831959/50000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_62 (show ((6465199/5000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_63 (show ((62643533/50000000:ℚ):ℝ)≤((6465199/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_18:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_14 using 1 <;> norm_num
  · convert cell0237_15 using 1 <;> norm_num
  · convert cell0237_16 using 1 <;> norm_num
  · convert cell0237_17 using 1 <;> norm_num

theorem cell0237_19:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (2572087/2000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_59 (show ((121964541/100000000:ℚ):ℝ)≤((2572087/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_60 (show ((12528431/10000000:ℚ):ℝ)≤((2572087/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_66 (show ((2572087/2000000:ℚ):ℝ)≤((2572087/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_67 (show ((63832701/50000000:ℚ):ℝ)≤((2572087/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_20:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32476511/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_60 (show ((12528431/10000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_61 (show ((24435759/20000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_67 (show ((63832701/50000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_68 (show ((32476511/25000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_21:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (128788293/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_66 (show ((2572087/2000000:ℚ):ℝ)≤((128788293/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_67 (show ((63832701/50000000:ℚ):ℝ)≤((128788293/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_74 (show ((124345543/100000000:ℚ):ℝ)≤((128788293/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_75 (show ((128788293/100000000:ℚ):ℝ)≤((128788293/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_22:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32476511/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_67 (show ((63832701/50000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_68 (show ((32476511/25000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_75 (show ((128788293/100000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_76 (show ((25959547/20000000:ℚ):ℝ)≤((32476511/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_23:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_19 using 1 <;> norm_num
  · convert cell0237_20 using 1 <;> norm_num
  · convert cell0237_21 using 1 <;> norm_num
  · convert cell0237_22 using 1 <;> norm_num

theorem cell0237_24:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (32493119/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_61 (show ((24435759/20000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_62 (show ((6465199/5000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_68 (show ((32476511/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_69 (show ((32493119/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_25:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32493119/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_62 (show ((6465199/5000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_63 (show ((62643533/50000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_69 (show ((32493119/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_70 (show ((64864301/50000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_26:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (32493119/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_68 (show ((32476511/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_69 (show ((32493119/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_76 (show ((25959547/20000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_77 (show ((129880849/100000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_27:closedDualRectangle freq0237 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32493119/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_69 (show ((32493119/25000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_70 (show ((64864301/50000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_77 (show ((129880849/100000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_78 (show ((12842087/10000000:ℚ):ℝ)≤((32493119/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_28:closedDualRectangle freq0237 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_24 using 1 <;> norm_num
  · convert cell0237_25 using 1 <;> norm_num
  · convert cell0237_26 using 1 <;> norm_num
  · convert cell0237_27 using 1 <;> norm_num

theorem cell0237_29:closedDualRectangle freq0237 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0237_13 using 1 <;> norm_num
  · convert cell0237_18 using 1 <;> norm_num
  · convert cell0237_23 using 1 <;> norm_num
  · convert cell0237_28 using 1 <;> norm_num

theorem cell0237_30:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (12862619/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_0 (show ((61324807/50000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_1 (show ((5033869/4000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_9 (show ((63831959/50000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_10 (show ((12862619/10000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_31:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32710201/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_1 (show ((5033869/4000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_2 (show ((121199929/100000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_10 (show ((12862619/10000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_11 (show ((32710201/25000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_32:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (12862619/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_9 (show ((63831959/50000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_10 (show ((12862619/10000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_18 (show ((62643533/50000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_19 (show ((31844473/25000000:ℚ):ℝ)≤((12862619/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_33:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (32710201/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_10 (show ((12862619/10000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_11 (show ((32710201/25000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_19 (show ((31844473/25000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_20 (show ((60964507/50000000:ℚ):ℝ)≤((32710201/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_34:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_30 using 1 <;> norm_num
  · convert cell0237_31 using 1 <;> norm_num
  · convert cell0237_32 using 1 <;> norm_num
  · convert cell0237_33 using 1 <;> norm_num

theorem cell0237_35:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (65552247/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_2 (show ((121199929/100000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_3 (show ((128347939/100000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_11 (show ((32710201/25000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_12 (show ((65552247/50000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_36:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (132313371/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_3 (show ((128347939/100000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_4 (show ((132313371/100000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_12 (show ((65552247/50000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_13 (show ((65167451/50000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_37:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (65552247/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_11 (show ((32710201/25000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_12 (show ((65552247/50000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_20 (show ((60964507/50000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_21 (show ((126763583/100000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_38:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (65552247/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_12 (show ((65552247/50000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_13 (show ((65167451/50000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_21 (show ((126763583/100000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_22 (show ((124106367/100000000:ℚ):ℝ)≤((65552247/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_39:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_35 using 1 <;> norm_num
  · convert cell0237_36 using 1 <;> norm_num
  · convert cell0237_37 using 1 <;> norm_num
  · convert cell0237_38 using 1 <;> norm_num

theorem cell0237_40:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (64864301/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_18 (show ((62643533/50000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_19 (show ((31844473/25000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_27 (show ((64864301/50000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_28 (show ((496581/390625:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_41:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (31844473/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_19 (show ((31844473/25000000:ℚ):ℝ)≤((31844473/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_20 (show ((60964507/50000000:ℚ):ℝ)≤((31844473/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_28 (show ((496581/390625:ℚ):ℝ)≤((31844473/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_29 (show ((15295001/12500000:ℚ):ℝ)≤((31844473/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_42:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (64864301/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_27 (show ((64864301/50000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_28 (show ((496581/390625:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_34 (show ((12842087/10000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_35 (show ((63000487/50000000:ℚ):ℝ)≤((64864301/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_43:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (496581/390625:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_28 (show ((496581/390625:ℚ):ℝ)≤((496581/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_29 (show ((15295001/12500000:ℚ):ℝ)≤((496581/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_35 (show ((63000487/50000000:ℚ):ℝ)≤((496581/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_36 (show ((60727911/50000000:ℚ):ℝ)≤((496581/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_44:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_40 using 1 <;> norm_num
  · convert cell0237_41 using 1 <;> norm_num
  · convert cell0237_42 using 1 <;> norm_num
  · convert cell0237_43 using 1 <;> norm_num

theorem cell0237_45:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (126763583/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_20 (show ((60964507/50000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_21 (show ((126763583/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_29 (show ((15295001/12500000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_30 (show ((120940819/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_46:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (126763583/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_21 (show ((126763583/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_22 (show ((124106367/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_30 (show ((120940819/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_31 (show ((124916773/100000000:ℚ):ℝ)≤((126763583/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_47:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (15295001/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_29 (show ((15295001/12500000:ℚ):ℝ)≤((15295001/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_30 (show ((120940819/100000000:ℚ):ℝ)≤((15295001/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_36 (show ((60727911/50000000:ℚ):ℝ)≤((15295001/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_37 (show ((57703067/50000000:ℚ):ℝ)≤((15295001/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_48:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (124916773/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_30 (show ((120940819/100000000:ℚ):ℝ)≤((124916773/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_31 (show ((124916773/100000000:ℚ):ℝ)≤((124916773/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_37 (show ((57703067/50000000:ℚ):ℝ)≤((124916773/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_38 (show ((60446741/50000000:ℚ):ℝ)≤((124916773/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_49:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_45 using 1 <;> norm_num
  · convert cell0237_46 using 1 <;> norm_num
  · convert cell0237_47 using 1 <;> norm_num
  · convert cell0237_48 using 1 <;> norm_num

theorem cell0237_50:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0237_34 using 1 <;> norm_num
  · convert cell0237_39 using 1 <;> norm_num
  · convert cell0237_44 using 1 <;> norm_num
  · convert cell0237_49 using 1 <;> norm_num

theorem cell0237_51:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (132313371/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_4 (show ((132313371/100000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_5 (show ((128347939/100000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_13 (show ((65167451/50000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_14 (show ((6264841/5000000:ℚ):ℝ)≤((132313371/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_52:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (128347939/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_5 (show ((128347939/100000000:ℚ):ℝ)≤((128347939/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_6 (show ((121199929/100000000:ℚ):ℝ)≤((128347939/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_14 (show ((6264841/5000000:ℚ):ℝ)≤((128347939/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_15 (show ((119692479/100000000:ℚ):ℝ)≤((128347939/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_53:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (65167451/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_13 (show ((65167451/50000000:ℚ):ℝ)≤((65167451/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_14 (show ((6264841/5000000:ℚ):ℝ)≤((65167451/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_22 (show ((124106367/100000000:ℚ):ℝ)≤((65167451/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_23 (show ((31505497/25000000:ℚ):ℝ)≤((65167451/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_54:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (31505497/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_14 (show ((6264841/5000000:ℚ):ℝ)≤((31505497/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_15 (show ((119692479/100000000:ℚ):ℝ)≤((31505497/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_23 (show ((31505497/25000000:ℚ):ℝ)≤((31505497/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_24 (show ((11848147/10000000:ℚ):ℝ)≤((31505497/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_55:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_51 using 1 <;> norm_num
  · convert cell0237_52 using 1 <;> norm_num
  · convert cell0237_53 using 1 <;> norm_num
  · convert cell0237_54 using 1 <;> norm_num

theorem cell0237_56:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (5033869/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_6 (show ((121199929/100000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_7 (show ((5033869/4000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_15 (show ((119692479/100000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_16 (show ((119019529/100000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_57:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (5033869/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_7 (show ((5033869/4000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_8 (show ((61324807/50000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_16 (show ((119019529/100000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_17 (show ((24150989/20000000:ℚ):ℝ)≤((5033869/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_58:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (119692479/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_15 (show ((119692479/100000000:ℚ):ℝ)≤((119692479/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_16 (show ((119019529/100000000:ℚ):ℝ)≤((119692479/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_24 (show ((11848147/10000000:ℚ):ℝ)≤((119692479/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_25 (show ((6988723/6250000:ℚ):ℝ)≤((119692479/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_59:closedDualRectangle freq0237 (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (24150989/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_16 (show ((119019529/100000000:ℚ):ℝ)≤((24150989/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_17 (show ((24150989/20000000:ℚ):ℝ)≤((24150989/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_25 (show ((6988723/6250000:ℚ):ℝ)≤((24150989/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_26 (show ((717293/625000:ℚ):ℝ)≤((24150989/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_60:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_56 using 1 <;> norm_num
  · convert cell0237_57 using 1 <;> norm_num
  · convert cell0237_58 using 1 <;> norm_num
  · convert cell0237_59 using 1 <;> norm_num

theorem cell0237_61:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (126239433/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_22 (show ((124106367/100000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_23 (show ((31505497/25000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_31 (show ((124916773/100000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_32 (show ((126239433/100000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_62:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (126239433/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_23 (show ((31505497/25000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_24 (show ((11848147/10000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_32 (show ((126239433/100000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_33 (show ((61582443/50000000:ℚ):ℝ)≤((126239433/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_63:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (126584113/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_31 (show ((124916773/100000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_32 (show ((126239433/100000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_38 (show ((60446741/50000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_39 (show ((126584113/100000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_64:closedDualRectangle freq0237 (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (126584113/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_32 (show ((126239433/100000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_33 (show ((61582443/50000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_39 (show ((126584113/100000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_40 (show ((24407301/20000000:ℚ):ℝ)≤((126584113/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_65:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0237_61 using 1 <;> norm_num
  · convert cell0237_62 using 1 <;> norm_num
  · convert cell0237_63 using 1 <;> norm_num
  · convert cell0237_64 using 1 <;> norm_num

theorem cell0237_66:closedDualRectangle freq0237 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0237 freq0237_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (24407301/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0237_24 (show ((11848147/10000000:ℚ):ℝ)≤((24407301/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_26 (show ((717293/625000:ℚ):ℝ)≤((24407301/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_40 (show ((24407301/20000000:ℚ):ℝ)≤((24407301/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0237_41 (show ((119714031/100000000:ℚ):ℝ)≤((24407301/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0237_67:closedDualRectangle freq0237 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0237 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0237_55 using 1 <;> norm_num
  · convert cell0237_60 using 1 <;> norm_num
  · convert cell0237_65 using 1 <;> norm_num
  · convert cell0237_66 using 1 <;> norm_num

theorem actual_dual_cover_0237:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0237 i:ℤ)) (normalDualTarget s t v) ((7/5:ℚ):ℝ):=
  certifiedRectangle_cover freq0237 (7/5:ℚ) cell0237_12 cell0237_29 cell0237_50 cell0237_67
end R533.Actual
