module
public import R533.ActualVertices0236

@[expose] public section
namespace R533.Actual

theorem cell0236_0:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (142172893/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_15 (show ((142172893/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_16 (show ((136076979/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_20 (show ((141469569/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_21 (show ((68758383/50000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_1:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (68758383/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_16 (show ((136076979/100000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_17 (show ((100000023/100000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_21 (show ((68758383/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_22 (show ((58453007/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_2:closedDualRectangle freq0236 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (141469569/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_20 (show ((141469569/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_21 (show ((68758383/50000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_25 (show ((1105231/781250:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_26 (show ((6803849/5000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_3:closedDualRectangle freq0236 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (68758383/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_21 (show ((68758383/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_22 (show ((58453007/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_26 (show ((6803849/5000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_27 (show ((57735039/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_4:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0236 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0236_0 using 1 <;> norm_num
  · convert cell0236_1 using 1 <;> norm_num
  · convert cell0236_2 using 1 <;> norm_num
  · convert cell0236_3 using 1 <;> norm_num

theorem cell0236_5:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (6803849/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_17 (show ((100000023/100000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_18 (show ((136076979/100000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_22 (show ((58453007/50000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_23 (show ((6803849/5000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_6:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (142172889/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_18 (show ((136076979/100000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_19 (show ((142172889/100000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_23 (show ((6803849/5000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_24 (show ((1105231/781250:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_7:closedDualRectangle freq0236 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (34969329/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_22 (show ((58453007/50000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_23 (show ((6803849/5000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_27 (show ((57735039/50000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_28 (show ((34969329/25000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_8:closedDualRectangle freq0236 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (1105231/781250:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_23 (show ((6803849/5000000:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_24 (show ((1105231/781250:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_28 (show ((34969329/25000000:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_29 (show ((1105231/781250:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_9:closedDualRectangle freq0236 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0236 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0236_5 using 1 <;> norm_num
  · convert cell0236_6 using 1 <;> norm_num
  · convert cell0236_7 using 1 <;> norm_num
  · convert cell0236_8 using 1 <;> norm_num

theorem cell0236_10:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (142172889/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_0 (show ((142172889/100000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_1 (show ((136076979/100000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_5 (show ((1105231/781250:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_6 (show ((68758383/50000000:ℚ):ℝ)≤((142172889/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_11:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (68758383/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_1 (show ((136076979/100000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_2 (show ((100000023/100000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_6 (show ((68758383/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_7 (show ((58453007/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_12:closedDualRectangle freq0236 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ) (1105231/781250:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_5 (show ((1105231/781250:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_6 (show ((68758383/50000000:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_10 (show ((1105231/781250:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_11 (show ((136076979/100000000:ℚ):ℝ)≤((1105231/781250:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_13:closedDualRectangle freq0236 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (68758383/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_6 (show ((68758383/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_7 (show ((58453007/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_11 (show ((136076979/100000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_12 (show ((57735039/50000000:ℚ):ℝ)≤((68758383/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_14:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0236 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0236_10 using 1 <;> norm_num
  · convert cell0236_11 using 1 <;> norm_num
  · convert cell0236_12 using 1 <;> norm_num
  · convert cell0236_13 using 1 <;> norm_num

theorem cell0236_15:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (6803849/5000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_2 (show ((100000023/100000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_3 (show ((136076979/100000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_7 (show ((58453007/50000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_8 (show ((6803849/5000000:ℚ):ℝ)≤((6803849/5000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_16:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (142172893/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_3 (show ((136076979/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_4 (show ((142172893/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_8 (show ((6803849/5000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_9 (show ((141469569/100000000:ℚ):ℝ)≤((142172893/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_17:closedDualRectangle freq0236 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (34969329/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_7 (show ((58453007/50000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_8 (show ((6803849/5000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_12 (show ((57735039/50000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_13 (show ((34969329/25000000:ℚ):ℝ)≤((34969329/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_18:closedDualRectangle freq0236 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0236 freq0236_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (141469569/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0236_8 (show ((6803849/5000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_9 (show ((141469569/100000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_13 (show ((34969329/25000000:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0236_14 (show ((1105231/781250:ℚ):ℝ)≤((141469569/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0236_19:closedDualRectangle freq0236 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0236 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0236_15 using 1 <;> norm_num
  · convert cell0236_16 using 1 <;> norm_num
  · convert cell0236_17 using 1 <;> norm_num
  · convert cell0236_18 using 1 <;> norm_num

theorem actual_dual_cover_0236:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0236 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0236 (1617/1000:ℚ) cell0236_4 cell0236_9 cell0236_14 cell0236_19
end R533.Actual
