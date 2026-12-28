module
public import R533.ActualVertices0138

@[expose] public section
namespace R533.Actual

theorem cell0138_0:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (128275159/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_29 (show ((60611661/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_30 (show ((24823687/20000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_36 (show ((62254171/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_37 (show ((128275159/100000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_1:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_30 (show ((24823687/20000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_31 (show ((120338867/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_37 (show ((128275159/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_38 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_2:closedDualRectangle freq0138 (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (128275159/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_36 (show ((62254171/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_37 (show ((128275159/100000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_41 (show ((59808883/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_42 (show ((24908697/20000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_3:closedDualRectangle freq0138 (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_37 (show ((128275159/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_38 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_42 (show ((24908697/20000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_43 (show ((983913/800000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_4:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_0 using 1 <;> norm_num
  · convert cell0138_1 using 1 <;> norm_num
  · convert cell0138_2 using 1 <;> norm_num
  · convert cell0138_3 using 1 <;> norm_num

theorem cell0138_5:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_31 (show ((120338867/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_32 (show ((116903217/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_38 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_39 (show ((12434937/10000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_6:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (12434937/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_32 (show ((116903217/100000000:ℚ):ℝ)≤((12434937/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_33 (show ((4000001/4000000:ℚ):ℝ)≤((12434937/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_39 (show ((12434937/10000000:ℚ):ℝ)≤((12434937/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_40 (show ((7306451/6250000:ℚ):ℝ)≤((12434937/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_7:closedDualRectangle freq0138 (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_38 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_39 (show ((12434937/10000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_43 (show ((983913/800000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_44 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_8:closedDualRectangle freq0138 (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_39 (show ((12434937/10000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_40 (show ((7306451/6250000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_44 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_45 (show ((7620241/6250000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_9:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_5 using 1 <;> norm_num
  · convert cell0138_6 using 1 <;> norm_num
  · convert cell0138_7 using 1 <;> norm_num
  · convert cell0138_8 using 1 <;> norm_num

theorem cell0138_10:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (24908697/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_41 (show ((59808883/50000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_42 (show ((24908697/20000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_49 (show ((111494193/100000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_50 (show ((14569697/12500000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_11:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (24908697/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_42 (show ((24908697/20000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_43 (show ((983913/800000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_50 (show ((14569697/12500000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_51 (show ((24908697/20000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_12:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (14569697/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_49 (show ((111494193/100000000:ℚ):ℝ)≤((14569697/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_50 (show ((14569697/12500000:ℚ):ℝ)≤((14569697/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_57 (show ((4000001/4000000:ℚ):ℝ)≤((14569697/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_58 (show ((55747097/50000000:ℚ):ℝ)≤((14569697/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_13:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (24908697/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_50 (show ((14569697/12500000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_51 (show ((24908697/20000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_58 (show ((55747097/50000000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_59 (show ((14952221/12500000:ℚ):ℝ)≤((24908697/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_14:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_10 using 1 <;> norm_num
  · convert cell0138_11 using 1 <;> norm_num
  · convert cell0138_12 using 1 <;> norm_num
  · convert cell0138_13 using 1 <;> norm_num

theorem cell0138_15:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_43 (show ((983913/800000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_44 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_51 (show ((24908697/20000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_52 (show ((128275159/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_16:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (64638661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_44 (show ((64638661/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_45 (show ((7620241/6250000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_52 (show ((128275159/100000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_53 (show ((62059217/50000000:ℚ):ℝ)≤((64638661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_17:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (128275159/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_51 (show ((24908697/20000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_52 (show ((128275159/100000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_59 (show ((14952221/12500000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_60 (show ((15563543/12500000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_18:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (128275159/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_52 (show ((128275159/100000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_53 (show ((62059217/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_60 (show ((15563543/12500000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_61 (show ((60611661/50000000:ℚ):ℝ)≤((128275159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_19:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_15 using 1 <;> norm_num
  · convert cell0138_16 using 1 <;> norm_num
  · convert cell0138_17 using 1 <;> norm_num
  · convert cell0138_18 using 1 <;> norm_num

theorem cell0138_20:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0138_4 using 1 <;> norm_num
  · convert cell0138_9 using 1 <;> norm_num
  · convert cell0138_14 using 1 <;> norm_num
  · convert cell0138_19 using 1 <;> norm_num

theorem cell0138_21:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ) (7620241/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_33 (show ((4000001/4000000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_34 (show ((120338867/100000000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_45 (show ((7620241/6250000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_46 (show ((121363313/100000000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_22:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (121363313/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_34 (show ((120338867/100000000:ℚ):ℝ)≤((121363313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_35 (show ((60611661/50000000:ℚ):ℝ)≤((121363313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_46 (show ((121363313/100000000:ℚ):ℝ)≤((121363313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_48 (show ((120323417/100000000:ℚ):ℝ)≤((121363313/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_23:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ) (7620241/6250000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_45 (show ((7620241/6250000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_46 (show ((121363313/100000000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_61 (show ((60611661/50000000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_62 (show ((3785063/3125000:ℚ):ℝ)≤((7620241/6250000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_24:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (129616819/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_46 (show ((121363313/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_47 (show ((63296027/50000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_54 (show ((25318411/20000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_55 (show ((129616819/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_25:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (129616819/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_47 (show ((63296027/50000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_48 (show ((120323417/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_55 (show ((129616819/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_56 (show ((64017549/50000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_26:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (129616819/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_54 (show ((25318411/20000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_55 (show ((129616819/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_62 (show ((3785063/3125000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_63 (show ((128035099/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_27:closedDualRectangle freq0138 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (129616819/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_55 (show ((129616819/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_56 (show ((64017549/50000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_63 (show ((128035099/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_64 (show ((124990439/100000000:ℚ):ℝ)≤((129616819/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_28:closedDualRectangle freq0138 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_24 using 1 <;> norm_num
  · convert cell0138_25 using 1 <;> norm_num
  · convert cell0138_26 using 1 <;> norm_num
  · convert cell0138_27 using 1 <;> norm_num

theorem cell0138_29:closedDualRectangle freq0138 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0138_21 using 1 <;> norm_num
  · convert cell0138_22 using 1 <;> norm_num
  · convert cell0138_23 using 1 <;> norm_num
  · convert cell0138_28 using 1 <;> norm_num

theorem cell0138_30:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ) (60611661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_0 (show ((60611661/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_1 (show ((119944007/100000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_12 (show ((120323417/100000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_14 (show ((13632909/12500000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_31:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (5073393/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_1 (show ((119944007/100000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_2 (show ((5073393/4000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_7 (show ((110644651/100000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_8 (show ((117098147/100000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_32:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (5073393/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_2 (show ((5073393/4000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_3 (show ((124990439/100000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_8 (show ((117098147/100000000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_9 (show ((15854353/12500000:ℚ):ℝ)≤((5073393/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_33:closedDualRectangle freq0138 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (7/5:ℚ) (117098147/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_7 (show ((110644651/100000000:ℚ):ℝ)≤((117098147/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_8 (show ((117098147/100000000:ℚ):ℝ)≤((117098147/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_14 (show ((13632909/12500000:ℚ):ℝ)≤((117098147/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_15 (show ((110644651/100000000:ℚ):ℝ)≤((117098147/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_34:closedDualRectangle freq0138 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (15854353/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_8 (show ((117098147/100000000:ℚ):ℝ)≤((15854353/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_9 (show ((15854353/12500000:ℚ):ℝ)≤((15854353/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_15 (show ((110644651/100000000:ℚ):ℝ)≤((15854353/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_16 (show ((59972003/50000000:ℚ):ℝ)≤((15854353/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_35:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_31 using 1 <;> norm_num
  · convert cell0138_32 using 1 <;> norm_num
  · convert cell0138_33 using 1 <;> norm_num
  · convert cell0138_34 using 1 <;> norm_num

theorem cell0138_36:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (64017549/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_12 (show ((120323417/100000000:ℚ):ℝ)≤((64017549/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_13 (show ((59980979/50000000:ℚ):ℝ)≤((64017549/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_20 (show ((64017549/50000000:ℚ):ℝ)≤((64017549/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_21 (show ((3116847/2500000:ℚ):ℝ)≤((64017549/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_37:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (3116847/2500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_13 (show ((59980979/50000000:ℚ):ℝ)≤((3116847/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_14 (show ((13632909/12500000:ℚ):ℝ)≤((3116847/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_21 (show ((3116847/2500000:ℚ):ℝ)≤((3116847/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_22 (show ((119961959/100000000:ℚ):ℝ)≤((3116847/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_38:closedDualRectangle freq0138 (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (7/5:ℚ) (128035099/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_20 (show ((64017549/50000000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_21 (show ((3116847/2500000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_23 (show ((124990439/100000000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_24 (show ((128035099/100000000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_39:closedDualRectangle freq0138 (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (7/5:ℚ) (128035099/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_21 (show ((3116847/2500000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_22 (show ((119961959/100000000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_24 (show ((128035099/100000000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_25 (show ((3785063/3125000:ℚ):ℝ)≤((128035099/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_40:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_36 using 1 <;> norm_num
  · convert cell0138_37 using 1 <;> norm_num
  · convert cell0138_38 using 1 <;> norm_num
  · convert cell0138_39 using 1 <;> norm_num

theorem cell0138_41:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (60611661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_14 (show ((13632909/12500000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_16 (show ((59972003/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_25 (show ((3785063/3125000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_26 (show ((60611661/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_42:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0138_30 using 1 <;> norm_num
  · convert cell0138_35 using 1 <;> norm_num
  · convert cell0138_40 using 1 <;> norm_num
  · convert cell0138_41 using 1 <;> norm_num

theorem cell0138_43:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (63837089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_3 (show ((124990439/100000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_4 (show ((5073393/4000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_9 (show ((15854353/12500000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_10 (show ((63837089/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_44:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (63837089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_4 (show ((5073393/4000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_5 (show ((119944007/100000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_10 (show ((63837089/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_11 (show ((122139479/100000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_45:closedDualRectangle freq0138 (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (0:ℚ) (1/4:ℚ) (7/5:ℚ) (63837089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_9 (show ((15854353/12500000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_10 (show ((63837089/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_16 (show ((59972003/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_17 (show ((61069739/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_46:closedDualRectangle freq0138 (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/4:ℚ) (1/4:ℚ) (1/4:ℚ) (7/5:ℚ) (63837089/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_10 (show ((63837089/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_11 (show ((122139479/100000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_17 (show ((61069739/50000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_18 (show ((23884107/20000000:ℚ):ℝ)≤((63837089/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_47:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ)
  · convert cell0138_43 using 1 <;> norm_num
  · convert cell0138_44 using 1 <;> norm_num
  · convert cell0138_45 using 1 <;> norm_num
  · convert cell0138_46 using 1 <;> norm_num

theorem cell0138_48:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (60611661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_5 (show ((119944007/100000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_6 (show ((60611661/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_18 (show ((23884107/20000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_19 (show ((59808883/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_49:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (7/5:ℚ) (60611661/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_16 (show ((59972003/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_18 (show ((23884107/20000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_26 (show ((60611661/50000000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_27 (show ((14952221/12500000:ℚ):ℝ)≤((60611661/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_50:closedDualRectangle freq0138 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_leaf freq0138 freq0138_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (7/5:ℚ) (14952221/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0138_18 (show ((23884107/20000000:ℚ):ℝ)≤((14952221/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_19 (show ((59808883/50000000:ℚ):ℝ)≤((14952221/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_27 (show ((14952221/12500000:ℚ):ℝ)≤((14952221/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0138_28 (show ((4000001/4000000:ℚ):ℝ)≤((14952221/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0138_51:closedDualRectangle freq0138 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ):=by
  apply certifiedRectangle_split freq0138 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (7/5:ℚ)
  · convert cell0138_47 using 1 <;> norm_num
  · convert cell0138_48 using 1 <;> norm_num
  · convert cell0138_49 using 1 <;> norm_num
  · convert cell0138_50 using 1 <;> norm_num

theorem actual_dual_cover_0138:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0138 i:ℤ)) (normalDualTarget s t v) ((7/5:ℚ):ℝ):=
  certifiedRectangle_cover freq0138 (7/5:ℚ) cell0138_20 cell0138_29 cell0138_42 cell0138_51
end R533.Actual
