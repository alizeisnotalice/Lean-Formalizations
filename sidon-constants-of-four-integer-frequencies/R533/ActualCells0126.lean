module
public import R533.ActualVertices0126

@[expose] public section
namespace R533.Actual

theorem cell0126_0:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150567329/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_32 (show ((34503143/25000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_33 (show ((138362783/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_39 (show ((7486491/5000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_40 (show ((150567329/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_1:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150567329/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_33 (show ((138362783/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_34 (show ((134073907/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_40 (show ((150567329/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_41 (show ((146440641/100000000:ℚ):ℝ)≤((150567329/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_2:closedDualRectangle freq0126 (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76294801/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_39 (show ((7486491/5000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_40 (show ((150567329/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_44 (show ((73276409/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_45 (show ((76294801/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_3:closedDualRectangle freq0126 (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76294801/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_40 (show ((150567329/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_41 (show ((146440641/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_45 (show ((76294801/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_46 (show ((150722569/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_4:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_0 using 1 <;> norm_num
  · convert cell0126_1 using 1 <;> norm_num
  · convert cell0126_2 using 1 <;> norm_num
  · convert cell0126_3 using 1 <;> norm_num

theorem cell0126_5:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (146440641/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_34 (show ((134073907/100000000:ℚ):ℝ)≤((146440641/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_35 (show ((121661013/100000000:ℚ):ℝ)≤((146440641/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_41 (show ((146440641/100000000:ℚ):ℝ)≤((146440641/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_42 (show ((68361349/50000000:ℚ):ℝ)≤((146440641/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_6:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (68361349/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_35 (show ((121661013/100000000:ℚ):ℝ)≤((68361349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_36 (show ((100000019/100000000:ℚ):ℝ)≤((68361349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_42 (show ((68361349/50000000:ℚ):ℝ)≤((68361349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_43 (show ((125527939/100000000:ℚ):ℝ)≤((68361349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_7:closedDualRectangle freq0126 (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150722569/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_41 (show ((146440641/100000000:ℚ):ℝ)≤((150722569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_42 (show ((68361349/50000000:ℚ):ℝ)≤((150722569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_46 (show ((150722569/100000000:ℚ):ℝ)≤((150722569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_47 (show ((36819941/25000000:ℚ):ℝ)≤((150722569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_8:closedDualRectangle freq0126 (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (36819941/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_42 (show ((68361349/50000000:ℚ):ℝ)≤((36819941/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_43 (show ((125527939/100000000:ℚ):ℝ)≤((36819941/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_47 (show ((36819941/25000000:ℚ):ℝ)≤((36819941/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_48 (show ((136076973/100000000:ℚ):ℝ)≤((36819941/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_9:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_5 using 1 <;> norm_num
  · convert cell0126_6 using 1 <;> norm_num
  · convert cell0126_7 using 1 <;> norm_num
  · convert cell0126_8 using 1 <;> norm_num

theorem cell0126_10:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76294801/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_44 (show ((73276409/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_45 (show ((76294801/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_53 (show ((145548389/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_54 (show ((148643903/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_11:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (76294801/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_45 (show ((76294801/50000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_46 (show ((150722569/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_54 (show ((148643903/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_55 (show ((152463729/100000000:ℚ):ℝ)≤((76294801/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_12:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (148643903/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_53 (show ((145548389/100000000:ℚ):ℝ)≤((148643903/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_54 (show ((148643903/100000000:ℚ):ℝ)≤((148643903/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_62 (show ((138428593/100000000:ℚ):ℝ)≤((148643903/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_63 (show ((72467933/50000000:ℚ):ℝ)≤((148643903/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_13:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152463729/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_54 (show ((148643903/100000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_55 (show ((152463729/100000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_63 (show ((72467933/50000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_64 (show ((75142789/50000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_14:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_10 using 1 <;> norm_num
  · convert cell0126_11 using 1 <;> norm_num
  · convert cell0126_12 using 1 <;> norm_num
  · convert cell0126_13 using 1 <;> norm_num

theorem cell0126_15:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152463729/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_46 (show ((150722569/100000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_47 (show ((36819941/25000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_55 (show ((152463729/100000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_56 (show ((9409261/6250000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_16:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9409261/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_47 (show ((36819941/25000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_48 (show ((136076973/100000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_56 (show ((9409261/6250000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_57 (show ((7174099/5000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_17:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152463729/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_55 (show ((152463729/100000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_56 (show ((9409261/6250000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_64 (show ((75142789/50000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_65 (show ((74878109/50000000:ℚ):ℝ)≤((152463729/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_18:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (9409261/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_56 (show ((9409261/6250000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_57 (show ((7174099/5000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_65 (show ((74878109/50000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_66 (show ((71109857/50000000:ℚ):ℝ)≤((9409261/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_19:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_15 using 1 <;> norm_num
  · convert cell0126_16 using 1 <;> norm_num
  · convert cell0126_17 using 1 <;> norm_num
  · convert cell0126_18 using 1 <;> norm_num

theorem cell0126_20:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0126_4 using 1 <;> norm_num
  · convert cell0126_9 using 1 <;> norm_num
  · convert cell0126_14 using 1 <;> norm_num
  · convert cell0126_19 using 1 <;> norm_num

theorem cell0126_21:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136076973/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_36 (show ((100000019/100000000:ℚ):ℝ)≤((136076973/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_37 (show ((134073907/100000000:ℚ):ℝ)≤((136076973/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_48 (show ((136076973/100000000:ℚ):ℝ)≤((136076973/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_50 (show ((33238731/25000000:ℚ):ℝ)≤((136076973/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_22:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (34503143/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_37 (show ((134073907/100000000:ℚ):ℝ)≤((34503143/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_38 (show ((34503143/25000000:ℚ):ℝ)≤((34503143/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_50 (show ((33238731/25000000:ℚ):ℝ)≤((34503143/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_52 (show ((118512687/100000000:ℚ):ℝ)≤((34503143/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_23:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (5798059/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_48 (show ((136076973/100000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_49 (show ((135059369/100000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_57 (show ((7174099/5000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_58 (show ((5798059/4000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_24:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (5798059/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_49 (show ((135059369/100000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_50 (show ((33238731/25000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_58 (show ((5798059/4000000:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_59 (show ((566177/390625:ℚ):ℝ)≤((5798059/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_25:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (74878109/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_57 (show ((7174099/5000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_58 (show ((5798059/4000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_66 (show ((71109857/50000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_67 (show ((74878109/50000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_26:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (74878109/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_58 (show ((5798059/4000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_59 (show ((566177/390625:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_67 (show ((74878109/50000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_68 (show ((29255169/20000000:ℚ):ℝ)≤((74878109/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_27:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_23 using 1 <;> norm_num
  · convert cell0126_24 using 1 <;> norm_num
  · convert cell0126_25 using 1 <;> norm_num
  · convert cell0126_26 using 1 <;> norm_num

theorem cell0126_28:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (566177/390625:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_50 (show ((33238731/25000000:ℚ):ℝ)≤((566177/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_51 (show ((63470837/50000000:ℚ):ℝ)≤((566177/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_59 (show ((566177/390625:ℚ):ℝ)≤((566177/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_60 (show ((69417969/50000000:ℚ):ℝ)≤((566177/390625:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_29:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (69417969/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_51 (show ((63470837/50000000:ℚ):ℝ)≤((69417969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_52 (show ((118512687/100000000:ℚ):ℝ)≤((69417969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_60 (show ((69417969/50000000:ℚ):ℝ)≤((69417969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_61 (show ((65122057/50000000:ℚ):ℝ)≤((69417969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_30:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (29255169/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_59 (show ((566177/390625:ℚ):ℝ)≤((29255169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_60 (show ((69417969/50000000:ℚ):ℝ)≤((29255169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_68 (show ((29255169/20000000:ℚ):ℝ)≤((29255169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_69 (show ((72467933/50000000:ℚ):ℝ)≤((29255169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_31:closedDualRectangle freq0126 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (72467933/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_60 (show ((69417969/50000000:ℚ):ℝ)≤((72467933/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_61 (show ((65122057/50000000:ℚ):ℝ)≤((72467933/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_69 (show ((72467933/50000000:ℚ):ℝ)≤((72467933/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_70 (show ((138428593/100000000:ℚ):ℝ)≤((72467933/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_32:closedDualRectangle freq0126 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_28 using 1 <;> norm_num
  · convert cell0126_29 using 1 <;> norm_num
  · convert cell0126_30 using 1 <;> norm_num
  · convert cell0126_31 using 1 <;> norm_num

theorem cell0126_33:closedDualRectangle freq0126 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0126_21 using 1 <;> norm_num
  · convert cell0126_22 using 1 <;> norm_num
  · convert cell0126_27 using 1 <;> norm_num
  · convert cell0126_32 using 1 <;> norm_num

theorem cell0126_34:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (70197079/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_0 (show ((34503143/25000000:ℚ):ℝ)≤((70197079/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_1 (show ((70197079/50000000:ℚ):ℝ)≤((70197079/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_15 (show ((118512687/100000000:ℚ):ℝ)≤((70197079/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_16 (show ((110826339/100000000:ℚ):ℝ)≤((70197079/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_35:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (149823979/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_1 (show ((70197079/50000000:ℚ):ℝ)≤((149823979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_2 (show ((149823979/100000000:ℚ):ℝ)≤((149823979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_8 (show ((65000271/50000000:ℚ):ℝ)≤((149823979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_9 (show ((70008349/50000000:ℚ):ℝ)≤((149823979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_36:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75730761/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_2 (show ((149823979/100000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_3 (show ((75730761/50000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_9 (show ((70008349/50000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_10 (show ((149249827/100000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_37:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (70008349/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_8 (show ((65000271/50000000:ℚ):ℝ)≤((70008349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_9 (show ((70008349/50000000:ℚ):ℝ)≤((70008349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_16 (show ((110826339/100000000:ℚ):ℝ)≤((70008349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_17 (show ((12801869/10000000:ℚ):ℝ)≤((70008349/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_38:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (149249827/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_9 (show ((70008349/50000000:ℚ):ℝ)≤((149249827/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_10 (show ((149249827/100000000:ℚ):ℝ)≤((149249827/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_17 (show ((12801869/10000000:ℚ):ℝ)≤((149249827/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_18 (show ((35020099/25000000:ℚ):ℝ)≤((149249827/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_39:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_35 using 1 <;> norm_num
  · convert cell0126_36 using 1 <;> norm_num
  · convert cell0126_37 using 1 <;> norm_num
  · convert cell0126_38 using 1 <;> norm_num

theorem cell0126_40:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (138428593/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_15 (show ((118512687/100000000:ℚ):ℝ)≤((138428593/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_16 (show ((110826339/100000000:ℚ):ℝ)≤((138428593/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_26 (show ((138428593/100000000:ℚ):ℝ)≤((138428593/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_27 (show ((125480643/100000000:ℚ):ℝ)≤((138428593/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_41:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (35020099/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_16 (show ((110826339/100000000:ℚ):ℝ)≤((35020099/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_18 (show ((35020099/25000000:ℚ):ℝ)≤((35020099/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_27 (show ((125480643/100000000:ℚ):ℝ)≤((35020099/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_28 (show ((14433759/12500000:ℚ):ℝ)≤((35020099/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_42:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0126_34 using 1 <;> norm_num
  · convert cell0126_39 using 1 <;> norm_num
  · convert cell0126_40 using 1 <;> norm_num
  · convert cell0126_41 using 1 <;> norm_num

theorem cell0126_43:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75730761/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_3 (show ((75730761/50000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_4 (show ((149823979/100000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_10 (show ((149249827/100000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_11 (show ((150674143/100000000:ℚ):ℝ)≤((75730761/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_44:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150674143/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_4 (show ((149823979/100000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_5 (show ((70197079/50000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_11 (show ((150674143/100000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_12 (show ((14672009/10000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_45:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150674143/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_10 (show ((149249827/100000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_11 (show ((150674143/100000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_18 (show ((35020099/25000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_19 (show ((28430493/20000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_46:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150674143/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_11 (show ((150674143/100000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_12 (show ((14672009/10000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_19 (show ((28430493/20000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_20 (show ((70471309/50000000:ℚ):ℝ)≤((150674143/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_47:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_43 using 1 <;> norm_num
  · convert cell0126_44 using 1 <;> norm_num
  · convert cell0126_45 using 1 <;> norm_num
  · convert cell0126_46 using 1 <;> norm_num

theorem cell0126_48:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73383361/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_5 (show ((70197079/50000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_6 (show ((34615491/25000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_12 (show ((14672009/10000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_13 (show ((73383361/50000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_49:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (7486491/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_6 (show ((34615491/25000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_7 (show ((34503143/25000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_13 (show ((73383361/50000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_14 (show ((7486491/5000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_50:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73383361/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_12 (show ((14672009/10000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_13 (show ((73383361/50000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_20 (show ((70471309/50000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_21 (show ((145120619/100000000:ℚ):ℝ)≤((73383361/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_51:closedDualRectangle freq0126 (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (7486491/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_13 (show ((73383361/50000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_14 (show ((7486491/5000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_21 (show ((145120619/100000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_22 (show ((73276409/50000000:ℚ):ℝ)≤((7486491/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_52:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_48 using 1 <;> norm_num
  · convert cell0126_49 using 1 <;> norm_num
  · convert cell0126_50 using 1 <;> norm_num
  · convert cell0126_51 using 1 <;> norm_num

theorem cell0126_53:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (70471309/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_18 (show ((35020099/25000000:ℚ):ℝ)≤((70471309/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_20 (show ((70471309/50000000:ℚ):ℝ)≤((70471309/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_28 (show ((14433759/12500000:ℚ):ℝ)≤((70471309/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_29 (show ((125480643/100000000:ℚ):ℝ)≤((70471309/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_54:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (145120619/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_20 (show ((70471309/50000000:ℚ):ℝ)≤((145120619/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_21 (show ((145120619/100000000:ℚ):ℝ)≤((145120619/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_23 (show ((66732447/50000000:ℚ):ℝ)≤((145120619/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_24 (show ((139779509/100000000:ℚ):ℝ)≤((145120619/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_55:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73276409/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_21 (show ((145120619/100000000:ℚ):ℝ)≤((73276409/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_22 (show ((73276409/50000000:ℚ):ℝ)≤((73276409/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_24 (show ((139779509/100000000:ℚ):ℝ)≤((73276409/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_25 (show ((145548389/100000000:ℚ):ℝ)≤((73276409/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_56:closedDualRectangle freq0126 (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (139779509/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_23 (show ((66732447/50000000:ℚ):ℝ)≤((139779509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_24 (show ((139779509/100000000:ℚ):ℝ)≤((139779509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_29 (show ((125480643/100000000:ℚ):ℝ)≤((139779509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_30 (show ((3295609/2500000:ℚ):ℝ)≤((139779509/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_57:closedDualRectangle freq0126 (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0126 freq0126_injective (-1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (145548389/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0126_24 (show ((139779509/100000000:ℚ):ℝ)≤((145548389/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_25 (show ((145548389/100000000:ℚ):ℝ)≤((145548389/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_30 (show ((3295609/2500000:ℚ):ℝ)≤((145548389/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0126_31 (show ((138428593/100000000:ℚ):ℝ)≤((145548389/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0126_58:closedDualRectangle freq0126 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0126_54 using 1 <;> norm_num
  · convert cell0126_55 using 1 <;> norm_num
  · convert cell0126_56 using 1 <;> norm_num
  · convert cell0126_57 using 1 <;> norm_num

theorem cell0126_59:closedDualRectangle freq0126 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0126 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0126_47 using 1 <;> norm_num
  · convert cell0126_52 using 1 <;> norm_num
  · convert cell0126_53 using 1 <;> norm_num
  · convert cell0126_58 using 1 <;> norm_num

theorem actual_dual_cover_0126:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0126 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0126 (1617/1000:ℚ) cell0126_20 cell0126_33 cell0126_42 cell0126_59
end R533.Actual
