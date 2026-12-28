module
public import R533.ActualVertices0235

@[expose] public section
namespace R533.Actual

theorem cell0235_0:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (35563487/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_42 (show ((35563487/25000000:ℚ):ℝ)≤((35563487/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_43 (show ((135753511/100000000:ℚ):ℝ)≤((35563487/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_51 (show ((120634453/100000000:ℚ):ℝ)≤((35563487/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_52 (show ((115756983/100000000:ℚ):ℝ)≤((35563487/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_1:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136293653/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_43 (show ((135753511/100000000:ℚ):ℝ)≤((136293653/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_44 (show ((100000021/100000000:ℚ):ℝ)≤((136293653/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_52 (show ((115756983/100000000:ℚ):ℝ)≤((136293653/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_53 (show ((136293653/100000000:ℚ):ℝ)≤((136293653/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_2:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (30507871/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_51 (show ((120634453/100000000:ℚ):ℝ)≤((30507871/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_52 (show ((115756983/100000000:ℚ):ℝ)≤((30507871/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_63 (show ((28867519/25000000:ℚ):ℝ)≤((30507871/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_64 (show ((30507871/25000000:ℚ):ℝ)≤((30507871/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_3:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (35798977/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_52 (show ((115756983/100000000:ℚ):ℝ)≤((35798977/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_53 (show ((136293653/100000000:ℚ):ℝ)≤((35798977/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_64 (show ((30507871/25000000:ℚ):ℝ)≤((35798977/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_65 (show ((35798977/25000000:ℚ):ℝ)≤((35798977/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_4:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0235_0 using 1 <;> norm_num
  · convert cell0235_1 using 1 <;> norm_num
  · convert cell0235_2 using 1 <;> norm_num
  · convert cell0235_3 using 1 <;> norm_num

theorem cell0235_5:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (70516493/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_44 (show ((100000021/100000000:ℚ):ℝ)≤((70516493/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_45 (show ((135753511/100000000:ℚ):ℝ)≤((70516493/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_53 (show ((136293653/100000000:ℚ):ℝ)≤((70516493/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_55 (show ((70516493/50000000:ℚ):ℝ)≤((70516493/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_6:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (146242197/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_45 (show ((135753511/100000000:ℚ):ℝ)≤((146242197/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_46 (show ((4457781/3125000:ℚ):ℝ)≤((146242197/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_48 (show ((140115429/100000000:ℚ):ℝ)≤((146242197/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_49 (show ((146242197/100000000:ℚ):ℝ)≤((146242197/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_7:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150724663/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_46 (show ((4457781/3125000:ℚ):ℝ)≤((150724663/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_47 (show ((35563487/25000000:ℚ):ℝ)≤((150724663/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_49 (show ((146242197/100000000:ℚ):ℝ)≤((150724663/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_50 (show ((150724663/100000000:ℚ):ℝ)≤((150724663/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_8:closedDualRectangle freq0235 (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (18798299/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_48 (show ((140115429/100000000:ℚ):ℝ)≤((18798299/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_49 (show ((146242197/100000000:ℚ):ℝ)≤((18798299/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_55 (show ((70516493/50000000:ℚ):ℝ)≤((18798299/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_56 (show ((18798299/12500000:ℚ):ℝ)≤((18798299/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_9:closedDualRectangle freq0235 (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9690217/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_49 (show ((146242197/100000000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_50 (show ((150724663/100000000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_56 (show ((18798299/12500000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_57 (show ((9690217/6250000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_10:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_6 using 1 <;> norm_num
  · convert cell0235_7 using 1 <;> norm_num
  · convert cell0235_8 using 1 <;> norm_num
  · convert cell0235_9 using 1 <;> norm_num

theorem cell0235_11:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73105461/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_53 (show ((136293653/100000000:ℚ):ℝ)≤((73105461/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_54 (show ((35116807/25000000:ℚ):ℝ)≤((73105461/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_58 (show ((142234103/100000000:ℚ):ℝ)≤((73105461/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_59 (show ((73105461/50000000:ℚ):ℝ)≤((73105461/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_12:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (74768241/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_54 (show ((35116807/25000000:ℚ):ℝ)≤((74768241/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_55 (show ((70516493/50000000:ℚ):ℝ)≤((74768241/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_59 (show ((73105461/50000000:ℚ):ℝ)≤((74768241/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_60 (show ((74768241/50000000:ℚ):ℝ)≤((74768241/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_13:closedDualRectangle freq0235 (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (149204319/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_58 (show ((142234103/100000000:ℚ):ℝ)≤((149204319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_59 (show ((73105461/50000000:ℚ):ℝ)≤((149204319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_65 (show ((35798977/25000000:ℚ):ℝ)≤((149204319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_66 (show ((149204319/100000000:ℚ):ℝ)≤((149204319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_14:closedDualRectangle freq0235 (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (1541823/1000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_59 (show ((73105461/50000000:ℚ):ℝ)≤((1541823/1000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_60 (show ((74768241/50000000:ℚ):ℝ)≤((1541823/1000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_66 (show ((149204319/100000000:ℚ):ℝ)≤((1541823/1000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_67 (show ((1541823/1000000:ℚ):ℝ)≤((1541823/1000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_15:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_11 using 1 <;> norm_num
  · convert cell0235_12 using 1 <;> norm_num
  · convert cell0235_13 using 1 <;> norm_num
  · convert cell0235_14 using 1 <;> norm_num

theorem cell0235_16:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9459533/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_55 (show ((70516493/50000000:ℚ):ℝ)≤((9459533/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_56 (show ((18798299/12500000:ℚ):ℝ)≤((9459533/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_60 (show ((74768241/50000000:ℚ):ℝ)≤((9459533/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_61 (show ((9459533/6250000:ℚ):ℝ)≤((9459533/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_17:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9690217/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_56 (show ((18798299/12500000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_57 (show ((9690217/6250000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_61 (show ((9459533/6250000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_62 (show ((154154063/100000000:ℚ):ℝ)≤((9690217/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_18:closedDualRectangle freq0235 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (3109371/2000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_60 (show ((74768241/50000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_61 (show ((9459533/6250000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_67 (show ((1541823/1000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_68 (show ((3109371/2000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_19:closedDualRectangle freq0235 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (3109371/2000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_61 (show ((9459533/6250000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_62 (show ((154154063/100000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_68 (show ((3109371/2000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_69 (show ((154535083/100000000:ℚ):ℝ)≤((3109371/2000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_20:closedDualRectangle freq0235 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_16 using 1 <;> norm_num
  · convert cell0235_17 using 1 <;> norm_num
  · convert cell0235_18 using 1 <;> norm_num
  · convert cell0235_19 using 1 <;> norm_num

theorem cell0235_21:closedDualRectangle freq0235 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0235_5 using 1 <;> norm_num
  · convert cell0235_10 using 1 <;> norm_num
  · convert cell0235_15 using 1 <;> norm_num
  · convert cell0235_20 using 1 <;> norm_num

theorem cell0235_22:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152952529/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_0 (show ((35563487/25000000:ℚ):ℝ)≤((152952529/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_1 (show ((149774511/100000000:ℚ):ℝ)≤((152952529/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_9 (show ((150724663/100000000:ℚ):ℝ)≤((152952529/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_10 (show ((152952529/100000000:ℚ):ℝ)≤((152952529/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_23:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (154292321/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_1 (show ((149774511/100000000:ℚ):ℝ)≤((154292321/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_2 (show ((36691647/25000000:ℚ):ℝ)≤((154292321/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_10 (show ((152952529/100000000:ℚ):ℝ)≤((154292321/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_11 (show ((154292321/100000000:ℚ):ℝ)≤((154292321/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_24:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (155087399/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_9 (show ((150724663/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_10 (show ((152952529/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_18 (show ((9690217/6250000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_19 (show ((155087399/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_25:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (155087399/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_10 (show ((152952529/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_11 (show ((154292321/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_19 (show ((155087399/100000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_20 (show ((77043083/50000000:ℚ):ℝ)≤((155087399/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_26:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_22 using 1 <;> norm_num
  · convert cell0235_23 using 1 <;> norm_num
  · convert cell0235_24 using 1 <;> norm_num
  · convert cell0235_25 using 1 <;> norm_num

theorem cell0235_27:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (7745261/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_2 (show ((36691647/25000000:ℚ):ℝ)≤((7745261/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_3 (show ((30368699/20000000:ℚ):ℝ)≤((7745261/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_11 (show ((154292321/100000000:ℚ):ℝ)≤((7745261/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_12 (show ((7745261/5000000:ℚ):ℝ)≤((7745261/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_28:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (155792009/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_3 (show ((30368699/20000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_4 (show ((155792009/100000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_12 (show ((7745261/5000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_13 (show ((153933383/100000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_29:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (31158399/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_11 (show ((154292321/100000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_12 (show ((7745261/5000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_20 (show ((77043083/50000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_21 (show ((31158399/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_30:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (31158399/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_12 (show ((7745261/5000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_13 (show ((153933383/100000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_21 (show ((31158399/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_22 (show ((29761927/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_31:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_27 using 1 <;> norm_num
  · convert cell0235_28 using 1 <;> norm_num
  · convert cell0235_29 using 1 <;> norm_num
  · convert cell0235_30 using 1 <;> norm_num

theorem cell0235_32:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (38885741/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_18 (show ((9690217/6250000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_19 (show ((155087399/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_27 (show ((154154063/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_28 (show ((38885741/25000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_33:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (38885741/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_19 (show ((155087399/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_20 (show ((77043083/50000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_28 (show ((38885741/25000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_29 (show ((15461443/10000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_34:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (38885741/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_27 (show ((154154063/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_28 (show ((38885741/25000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_34 (show ((154535083/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_35 (show ((154510711/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_35:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (38885741/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_28 (show ((38885741/25000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_29 (show ((15461443/10000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_35 (show ((154510711/100000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_36 (show ((76676901/50000000:ℚ):ℝ)≤((38885741/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_36:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_32 using 1 <;> norm_num
  · convert cell0235_33 using 1 <;> norm_num
  · convert cell0235_34 using 1 <;> norm_num
  · convert cell0235_35 using 1 <;> norm_num

theorem cell0235_37:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (31158399/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_20 (show ((77043083/50000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_21 (show ((31158399/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_29 (show ((15461443/10000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_30 (show ((151801333/100000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_38:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (31158399/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_21 (show ((31158399/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_22 (show ((29761927/20000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_30 (show ((151801333/100000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_31 (show ((36846919/25000000:ℚ):ℝ)≤((31158399/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_39:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (15461443/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_29 (show ((15461443/10000000:ℚ):ℝ)≤((15461443/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_30 (show ((151801333/100000000:ℚ):ℝ)≤((15461443/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_36 (show ((76676901/50000000:ℚ):ℝ)≤((15461443/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_37 (show ((148341783/100000000:ℚ):ℝ)≤((15461443/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_40:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (151801333/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_30 (show ((151801333/100000000:ℚ):ℝ)≤((151801333/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_31 (show ((36846919/25000000:ℚ):ℝ)≤((151801333/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_37 (show ((148341783/100000000:ℚ):ℝ)≤((151801333/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_38 (show ((140790071/100000000:ℚ):ℝ)≤((151801333/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_41:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_37 using 1 <;> norm_num
  · convert cell0235_38 using 1 <;> norm_num
  · convert cell0235_39 using 1 <;> norm_num
  · convert cell0235_40 using 1 <;> norm_num

theorem cell0235_42:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0235_26 using 1 <;> norm_num
  · convert cell0235_31 using 1 <;> norm_num
  · convert cell0235_36 using 1 <;> norm_num
  · convert cell0235_41 using 1 <;> norm_num

theorem cell0235_43:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (155792009/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_4 (show ((155792009/100000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_5 (show ((30368699/20000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_13 (show ((153933383/100000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_14 (show ((76012113/50000000:ℚ):ℝ)≤((155792009/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_44:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76012113/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_5 (show ((30368699/20000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_6 (show ((36691647/25000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_14 (show ((76012113/50000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_15 (show ((143517319/100000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_45:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153933383/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_13 (show ((153933383/100000000:ℚ):ℝ)≤((153933383/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_14 (show ((76012113/50000000:ℚ):ℝ)≤((153933383/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_22 (show ((29761927/20000000:ℚ):ℝ)≤((153933383/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_23 (show ((146940657/100000000:ℚ):ℝ)≤((153933383/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_46:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76012113/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_14 (show ((76012113/50000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_15 (show ((143517319/100000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_23 (show ((146940657/100000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_24 (show ((140220709/100000000:ℚ):ℝ)≤((76012113/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_47:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_43 using 1 <;> norm_num
  · convert cell0235_44 using 1 <;> norm_num
  · convert cell0235_45 using 1 <;> norm_num
  · convert cell0235_46 using 1 <;> norm_num

theorem cell0235_48:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (149774511/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_6 (show ((36691647/25000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_7 (show ((149774511/100000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_15 (show ((143517319/100000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_16 (show ((69042489/50000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_49:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (149774511/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_7 (show ((149774511/100000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_8 (show ((146838917/100000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_16 (show ((69042489/50000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_17 (show ((134965979/100000000:ℚ):ℝ)≤((149774511/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_50:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (143517319/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_15 (show ((143517319/100000000:ℚ):ℝ)≤((143517319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_16 (show ((69042489/50000000:ℚ):ℝ)≤((143517319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_24 (show ((140220709/100000000:ℚ):ℝ)≤((143517319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_25 (show ((32486769/25000000:ℚ):ℝ)≤((143517319/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_51:closedDualRectangle freq0235 (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (69042489/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_16 (show ((69042489/50000000:ℚ):ℝ)≤((69042489/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_17 (show ((134965979/100000000:ℚ):ℝ)≤((69042489/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_25 (show ((32486769/25000000:ℚ):ℝ)≤((69042489/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_26 (show ((120634453/100000000:ℚ):ℝ)≤((69042489/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_52:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_48 using 1 <;> norm_num
  · convert cell0235_49 using 1 <;> norm_num
  · convert cell0235_50 using 1 <;> norm_num
  · convert cell0235_51 using 1 <;> norm_num

theorem cell0235_53:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (29761927/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_22 (show ((29761927/20000000:ℚ):ℝ)≤((29761927/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_23 (show ((146940657/100000000:ℚ):ℝ)≤((29761927/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_31 (show ((36846919/25000000:ℚ):ℝ)≤((29761927/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_32 (show ((17521153/12500000:ℚ):ℝ)≤((29761927/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_54:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (146940657/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_23 (show ((146940657/100000000:ℚ):ℝ)≤((146940657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_24 (show ((140220709/100000000:ℚ):ℝ)≤((146940657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_32 (show ((17521153/12500000:ℚ):ℝ)≤((146940657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_33 (show ((134638391/100000000:ℚ):ℝ)≤((146940657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_55:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (36846919/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_31 (show ((36846919/25000000:ℚ):ℝ)≤((36846919/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_32 (show ((17521153/12500000:ℚ):ℝ)≤((36846919/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_38 (show ((140790071/100000000:ℚ):ℝ)≤((36846919/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_39 (show ((6815707/5000000:ℚ):ℝ)≤((36846919/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_56:closedDualRectangle freq0235 (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (17521153/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_32 (show ((17521153/12500000:ℚ):ℝ)≤((17521153/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_33 (show ((134638391/100000000:ℚ):ℝ)≤((17521153/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_39 (show ((6815707/5000000:ℚ):ℝ)≤((17521153/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_40 (show ((130684817/100000000:ℚ):ℝ)≤((17521153/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_57:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0235_53 using 1 <;> norm_num
  · convert cell0235_54 using 1 <;> norm_num
  · convert cell0235_55 using 1 <;> norm_num
  · convert cell0235_56 using 1 <;> norm_num

theorem cell0235_58:closedDualRectangle freq0235 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0235 freq0235_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (140220709/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0235_24 (show ((140220709/100000000:ℚ):ℝ)≤((140220709/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_26 (show ((120634453/100000000:ℚ):ℝ)≤((140220709/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_40 (show ((130684817/100000000:ℚ):ℝ)≤((140220709/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0235_41 (show ((28867519/25000000:ℚ):ℝ)≤((140220709/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0235_59:closedDualRectangle freq0235 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0235 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0235_47 using 1 <;> norm_num
  · convert cell0235_52 using 1 <;> norm_num
  · convert cell0235_57 using 1 <;> norm_num
  · convert cell0235_58 using 1 <;> norm_num

theorem actual_dual_cover_0235:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0235 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0235 (1617/1000:ℚ) cell0235_4 cell0235_21 cell0235_42 cell0235_59
end R533.Actual
