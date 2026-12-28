module
public import R533.ActualVertices0136

@[expose] public section
namespace R533.Actual

theorem cell0136_0:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (5672761/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_15 (show ((70734783/50000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_16 (show ((8504811/6250000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_20 (show ((5672761/4000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_21 (show ((4278313/3125000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_1:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (4278313/3125000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_16 (show ((8504811/6250000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_17 (show ((100000021/100000000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_21 (show ((4278313/3125000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_22 (show ((116906013/100000000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_2:closedDualRectangle freq0136 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (5672761/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_20 (show ((5672761/4000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_21 (show ((4278313/3125000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_25 (show ((70734783/50000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_26 (show ((8504811/6250000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_3:closedDualRectangle freq0136 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (4278313/3125000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_21 (show ((4278313/3125000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_22 (show ((116906013/100000000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_26 (show ((8504811/6250000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_27 (show ((57735039/50000000:ℚ):ℝ)≤((4278313/3125000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_4:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0136 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0136_0 using 1 <;> norm_num
  · convert cell0136_1 using 1 <;> norm_num
  · convert cell0136_2 using 1 <;> norm_num
  · convert cell0136_3 using 1 <;> norm_num

theorem cell0136_5:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136076979/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_17 (show ((100000021/100000000:ℚ):ℝ)≤((136076979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_18 (show ((136076979/100000000:ℚ):ℝ)≤((136076979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_22 (show ((116906013/100000000:ℚ):ℝ)≤((136076979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_23 (show ((68038489/50000000:ℚ):ℝ)≤((136076979/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_6:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (141469569/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_18 (show ((136076979/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_19 (show ((28293913/20000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_23 (show ((68038489/50000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_24 (show ((141469569/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_7:closedDualRectangle freq0136 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (17424141/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_22 (show ((116906013/100000000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_23 (show ((68038489/50000000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_27 (show ((57735039/50000000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_28 (show ((17424141/12500000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_8:closedDualRectangle freq0136 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (71428467/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_23 (show ((68038489/50000000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_24 (show ((141469569/100000000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_28 (show ((17424141/12500000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_29 (show ((71428467/50000000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_9:closedDualRectangle freq0136 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0136 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0136_5 using 1 <;> norm_num
  · convert cell0136_6 using 1 <;> norm_num
  · convert cell0136_7 using 1 <;> norm_num
  · convert cell0136_8 using 1 <;> norm_num

theorem cell0136_10:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (141469569/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_0 (show ((28293913/20000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_1 (show ((136299117/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_5 (show ((141469569/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_6 (show ((8504811/6250000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_11:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136299117/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_1 (show ((136299117/100000000:ℚ):ℝ)≤((136299117/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_2 (show ((115470071/100000000:ℚ):ℝ)≤((136299117/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_6 (show ((8504811/6250000:ℚ):ℝ)≤((136299117/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_7 (show ((104752107/100000000:ℚ):ℝ)≤((136299117/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_12:closedDualRectangle freq0136 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (71428467/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_5 (show ((141469569/100000000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_6 (show ((8504811/6250000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_10 (show ((71428467/50000000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_11 (show ((17424141/12500000:ℚ):ℝ)≤((71428467/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_13:closedDualRectangle freq0136 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (17424141/12500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_6 (show ((8504811/6250000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_7 (show ((104752107/100000000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_11 (show ((17424141/12500000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_12 (show ((57735039/50000000:ℚ):ℝ)≤((17424141/12500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_14:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0136 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0136_10 using 1 <;> norm_num
  · convert cell0136_11 using 1 <;> norm_num
  · convert cell0136_12 using 1 <;> norm_num
  · convert cell0136_13 using 1 <;> norm_num

theorem cell0136_15:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136906017/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_2 (show ((115470071/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_3 (show ((34074779/25000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_7 (show ((104752107/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_8 (show ((136906017/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_16:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (5672761/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_3 (show ((34074779/25000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_4 (show ((70734783/50000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_8 (show ((136906017/100000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_9 (show ((5672761/4000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_17:closedDualRectangle freq0136 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (136906017/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_7 (show ((104752107/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_8 (show ((136906017/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_12 (show ((57735039/50000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_13 (show ((136076979/100000000:ℚ):ℝ)≤((136906017/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_18:closedDualRectangle freq0136 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0136 freq0136_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (5672761/4000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0136_8 (show ((136906017/100000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_9 (show ((5672761/4000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_13 (show ((136076979/100000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0136_14 (show ((70734783/50000000:ℚ):ℝ)≤((5672761/4000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0136_19:closedDualRectangle freq0136 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0136 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0136_15 using 1 <;> norm_num
  · convert cell0136_16 using 1 <;> norm_num
  · convert cell0136_17 using 1 <;> norm_num
  · convert cell0136_18 using 1 <;> norm_num

theorem actual_dual_cover_0136:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0136 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0136 (1617/1000:ℚ) cell0136_4 cell0136_9 cell0136_14 cell0136_19
end R533.Actual
