module
public import R533.ActualVertices0135

@[expose] public section
namespace R533.Actual

theorem cell0135_0:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73460643/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_36 (show ((73460643/50000000:ℚ):ℝ)≤((73460643/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_37 (show ((731313/500000:ℚ):ℝ)≤((73460643/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_43 (show ((72986943/50000000:ℚ):ℝ)≤((73460643/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_44 (show ((14657177/10000000:ℚ):ℝ)≤((73460643/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_1:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (14657177/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_37 (show ((731313/500000:ℚ):ℝ)≤((14657177/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_38 (show ((14079037/10000000:ℚ):ℝ)≤((14657177/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_44 (show ((14657177/10000000:ℚ):ℝ)≤((14657177/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_45 (show ((35801851/25000000:ℚ):ℝ)≤((14657177/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_2:closedDualRectangle freq0135 (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73365561/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_43 (show ((72986943/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_44 (show ((14657177/10000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_49 (show ((3572109/2500000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_50 (show ((73365561/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_3:closedDualRectangle freq0135 (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73365561/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_44 (show ((14657177/10000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_45 (show ((35801851/25000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_50 (show ((73365561/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_51 (show ((143722353/100000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_4:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_0 using 1 <;> norm_num
  · convert cell0135_1 using 1 <;> norm_num
  · convert cell0135_2 using 1 <;> norm_num
  · convert cell0135_3 using 1 <;> norm_num

theorem cell0135_5:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (143722353/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_38 (show ((14079037/10000000:ℚ):ℝ)≤((143722353/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_39 (show ((100000019/100000000:ℚ):ℝ)≤((143722353/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_51 (show ((143722353/100000000:ℚ):ℝ)≤((143722353/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_53 (show ((65557591/50000000:ℚ):ℝ)≤((143722353/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_6:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73365561/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_49 (show ((3572109/2500000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_50 (show ((73365561/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_57 (show ((70934917/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_58 (show ((73357923/50000000:ℚ):ℝ)≤((73365561/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_7:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (37126771/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_50 (show ((73365561/50000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_51 (show ((143722353/100000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_58 (show ((73357923/50000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_59 (show ((37126771/25000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_8:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73357923/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_57 (show ((70934917/50000000:ℚ):ℝ)≤((73357923/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_58 (show ((73357923/50000000:ℚ):ℝ)≤((73357923/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_65 (show ((70114161/50000000:ℚ):ℝ)≤((73357923/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_66 (show ((145193813/100000000:ℚ):ℝ)≤((73357923/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_9:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (37126771/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_58 (show ((73357923/50000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_59 (show ((37126771/25000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_66 (show ((145193813/100000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_67 (show ((29639521/20000000:ℚ):ℝ)≤((37126771/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_10:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_6 using 1 <;> norm_num
  · convert cell0135_7 using 1 <;> norm_num
  · convert cell0135_8 using 1 <;> norm_num
  · convert cell0135_9 using 1 <;> norm_num

theorem cell0135_11:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (74960879/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_51 (show ((143722353/100000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_52 (show ((28628677/20000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_59 (show ((37126771/25000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_60 (show ((74960879/50000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_12:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (74960879/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_52 (show ((28628677/20000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_53 (show ((65557591/50000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_60 (show ((74960879/50000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_61 (show ((69784971/50000000:ℚ):ℝ)≤((74960879/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_13:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152335191/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_59 (show ((37126771/25000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_60 (show ((74960879/50000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_67 (show ((29639521/20000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_68 (show ((152335191/100000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_14:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152335191/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_60 (show ((74960879/50000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_61 (show ((69784971/50000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_68 (show ((152335191/100000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_69 (show ((28129363/20000000:ℚ):ℝ)≤((152335191/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_15:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_11 using 1 <;> norm_num
  · convert cell0135_12 using 1 <;> norm_num
  · convert cell0135_13 using 1 <;> norm_num
  · convert cell0135_14 using 1 <;> norm_num

theorem cell0135_16:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0135_4 using 1 <;> norm_num
  · convert cell0135_5 using 1 <;> norm_num
  · convert cell0135_10 using 1 <;> norm_num
  · convert cell0135_15 using 1 <;> norm_num

theorem cell0135_17:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (14079037/10000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_39 (show ((100000019/100000000:ℚ):ℝ)≤((14079037/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_40 (show ((14079037/10000000:ℚ):ℝ)≤((14079037/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_53 (show ((65557591/50000000:ℚ):ℝ)≤((14079037/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_54 (show ((16578291/12500000:ℚ):ℝ)≤((14079037/10000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_18:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73923891/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_40 (show ((14079037/10000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_41 (show ((146262603/100000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_46 (show ((137351833/100000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_47 (show ((73923891/50000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_19:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152879021/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_41 (show ((146262603/100000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_42 (show ((73460643/50000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_47 (show ((73923891/50000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_48 (show ((152879021/100000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_20:closedDualRectangle freq0135 (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (73923891/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_46 (show ((137351833/100000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_47 (show ((73923891/50000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_54 (show ((16578291/12500000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_55 (show ((28815923/20000000:ℚ):ℝ)≤((73923891/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_21:closedDualRectangle freq0135 (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (152879021/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_47 (show ((73923891/50000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_48 (show ((152879021/100000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_55 (show ((28815923/20000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_56 (show ((146294657/100000000:ℚ):ℝ)≤((152879021/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_22:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_18 using 1 <;> norm_num
  · convert cell0135_19 using 1 <;> norm_num
  · convert cell0135_20 using 1 <;> norm_num
  · convert cell0135_21 using 1 <;> norm_num

theorem cell0135_23:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (28129363/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_53 (show ((65557591/50000000:ℚ):ℝ)≤((28129363/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_54 (show ((16578291/12500000:ℚ):ℝ)≤((28129363/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_69 (show ((28129363/20000000:ℚ):ℝ)≤((28129363/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_70 (show ((62051141/50000000:ℚ):ℝ)≤((28129363/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_24:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (28815923/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_54 (show ((16578291/12500000:ℚ):ℝ)≤((28815923/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_55 (show ((28815923/20000000:ℚ):ℝ)≤((28815923/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_62 (show ((31999473/25000000:ℚ):ℝ)≤((28815923/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_63 (show ((137581669/100000000:ℚ):ℝ)≤((28815923/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_25:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (1/2:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (146294657/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_55 (show ((28815923/20000000:ℚ):ℝ)≤((146294657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_56 (show ((146294657/100000000:ℚ):ℝ)≤((146294657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_63 (show ((137581669/100000000:ℚ):ℝ)≤((146294657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_64 (show ((144657459/100000000:ℚ):ℝ)≤((146294657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_26:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (137581669/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_62 (show ((31999473/25000000:ℚ):ℝ)≤((137581669/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_63 (show ((137581669/100000000:ℚ):ℝ)≤((137581669/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_70 (show ((62051141/50000000:ℚ):ℝ)≤((137581669/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_71 (show ((32949539/25000000:ℚ):ℝ)≤((137581669/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_27:closedDualRectangle freq0135 (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (1:ℚ) (3/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (144657459/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_63 (show ((137581669/100000000:ℚ):ℝ)≤((144657459/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_64 (show ((144657459/100000000:ℚ):ℝ)≤((144657459/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_71 (show ((32949539/25000000:ℚ):ℝ)≤((144657459/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_72 (show ((28133003/20000000:ℚ):ℝ)≤((144657459/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_28:closedDualRectangle freq0135 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_24 using 1 <;> norm_num
  · convert cell0135_25 using 1 <;> norm_num
  · convert cell0135_26 using 1 <;> norm_num
  · convert cell0135_27 using 1 <;> norm_num

theorem cell0135_29:closedDualRectangle freq0135 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0135_17 using 1 <;> norm_num
  · convert cell0135_22 using 1 <;> norm_num
  · convert cell0135_23 using 1 <;> norm_num
  · convert cell0135_28 using 1 <;> norm_num

theorem cell0135_30:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153096911/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_0 (show ((73460643/50000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_1 (show ((75426861/50000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_8 (show ((152879021/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_9 (show ((153096911/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_31:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153096911/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_1 (show ((75426861/50000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_2 (show ((142688777/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_9 (show ((153096911/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_10 (show ((150756657/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_32:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153096911/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_8 (show ((152879021/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_9 (show ((153096911/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_16 (show ((146294657/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_17 (show ((151783547/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_33:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (153096911/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_9 (show ((153096911/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_10 (show ((150756657/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_17 (show ((151783547/100000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_18 (show ((75998969/50000000:ℚ):ℝ)≤((153096911/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_34:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (0:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_30 using 1 <;> norm_num
  · convert cell0135_31 using 1 <;> norm_num
  · convert cell0135_32 using 1 <;> norm_num
  · convert cell0135_33 using 1 <;> norm_num

theorem cell0135_35:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (150756657/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_2 (show ((142688777/100000000:ℚ):ℝ)≤((150756657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_3 (show ((67260203/50000000:ℚ):ℝ)≤((150756657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_10 (show ((150756657/100000000:ℚ):ℝ)≤((150756657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_11 (show ((35578313/25000000:ℚ):ℝ)≤((150756657/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_36:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (35578313/25000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_3 (show ((67260203/50000000:ℚ):ℝ)≤((35578313/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_4 (show ((124758269/100000000:ℚ):ℝ)≤((35578313/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_11 (show ((35578313/25000000:ℚ):ℝ)≤((35578313/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_12 (show ((123898937/100000000:ℚ):ℝ)≤((35578313/25000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_37:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75998969/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_10 (show ((150756657/100000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_11 (show ((35578313/25000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_18 (show ((75998969/50000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_19 (show ((29110169/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_38:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (29110169/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_11 (show ((35578313/25000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_12 (show ((123898937/100000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_19 (show ((29110169/20000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_20 (show ((129805871/100000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_39:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (0:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_35 using 1 <;> norm_num
  · convert cell0135_36 using 1 <;> norm_num
  · convert cell0135_37 using 1 <;> norm_num
  · convert cell0135_38 using 1 <;> norm_num

theorem cell0135_40:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (151783547/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_16 (show ((146294657/100000000:ℚ):ℝ)≤((151783547/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_17 (show ((151783547/100000000:ℚ):ℝ)≤((151783547/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_24 (show ((144657459/100000000:ℚ):ℝ)≤((151783547/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_25 (show ((30034757/20000000:ℚ):ℝ)≤((151783547/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_41:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75998969/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_17 (show ((151783547/100000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_18 (show ((75998969/50000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_25 (show ((30034757/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_26 (show ((30182203/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_42:closedDualRectangle freq0135 (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1:ℚ) (1/4:ℚ) (1617/1000:ℚ) (30034757/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_24 (show ((144657459/100000000:ℚ):ℝ)≤((30034757/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_25 (show ((30034757/20000000:ℚ):ℝ)≤((30034757/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_29 (show ((28133003/20000000:ℚ):ℝ)≤((30034757/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_30 (show ((146181337/100000000:ℚ):ℝ)≤((30034757/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_43:closedDualRectangle freq0135 (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (30182203/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_25 (show ((30034757/20000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_26 (show ((30182203/20000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_30 (show ((146181337/100000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_31 (show ((18364821/12500000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_44:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (1/2:ℚ) (-1:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_40 using 1 <;> norm_num
  · convert cell0135_41 using 1 <;> norm_num
  · convert cell0135_42 using 1 <;> norm_num
  · convert cell0135_43 using 1 <;> norm_num

theorem cell0135_45:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75998969/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_18 (show ((75998969/50000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_19 (show ((29110169/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_26 (show ((30182203/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_27 (show ((28913229/20000000:ℚ):ℝ)≤((75998969/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_46:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (29110169/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_19 (show ((29110169/20000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_20 (show ((129805871/100000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_27 (show ((28913229/20000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_28 (show ((132006773/100000000:ℚ):ℝ)≤((29110169/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_47:closedDualRectangle freq0135 (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (30182203/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_26 (show ((30182203/20000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_27 (show ((28913229/20000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_31 (show ((18364821/12500000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_32 (show ((72638441/50000000:ℚ):ℝ)≤((30182203/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_48:closedDualRectangle freq0135 (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (3/4:ℚ) (-1/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (72638441/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_27 (show ((28913229/20000000:ℚ):ℝ)≤((72638441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_28 (show ((132006773/100000000:ℚ):ℝ)≤((72638441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_32 (show ((72638441/50000000:ℚ):ℝ)≤((72638441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_33 (show ((134108159/100000000:ℚ):ℝ)≤((72638441/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_49:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (1/2:ℚ) (-1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_45 using 1 <;> norm_num
  · convert cell0135_46 using 1 <;> norm_num
  · convert cell0135_47 using 1 <;> norm_num
  · convert cell0135_48 using 1 <;> norm_num

theorem cell0135_50:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (0:ℚ) (-1:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0135_34 using 1 <;> norm_num
  · convert cell0135_39 using 1 <;> norm_num
  · convert cell0135_44 using 1 <;> norm_num
  · convert cell0135_49 using 1 <;> norm_num

theorem cell0135_51:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (142688777/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_4 (show ((124758269/100000000:ℚ):ℝ)≤((142688777/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_5 (show ((142688777/100000000:ℚ):ℝ)≤((142688777/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_20 (show ((129805871/100000000:ℚ):ℝ)≤((142688777/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_21 (show ((61521293/50000000:ℚ):ℝ)≤((142688777/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_52:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75426861/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_5 (show ((142688777/100000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_6 (show ((75426861/50000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_13 (show ((136154559/100000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_14 (show ((28453217/20000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_53:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (0:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (75426861/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_6 (show ((75426861/50000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_7 (show ((73460643/50000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_14 (show ((28453217/20000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_15 (show ((72986943/50000000:ℚ):ℝ)≤((75426861/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_54:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (1/2:ℚ) (1/4:ℚ) (1617/1000:ℚ) (28453217/20000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_13 (show ((136154559/100000000:ℚ):ℝ)≤((28453217/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_14 (show ((28453217/20000000:ℚ):ℝ)≤((28453217/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_21 (show ((61521293/50000000:ℚ):ℝ)≤((28453217/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_22 (show ((1077863/800000:ℚ):ℝ)≤((28453217/20000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_55:closedDualRectangle freq0135 (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/4:ℚ) (3/4:ℚ) (1/4:ℚ) (1617/1000:ℚ) (72986943/50000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_14 (show ((28453217/20000000:ℚ):ℝ)≤((72986943/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_15 (show ((72986943/50000000:ℚ):ℝ)≤((72986943/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_22 (show ((1077863/800000:ℚ):ℝ)≤((72986943/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_23 (show ((3572109/2500000:ℚ):ℝ)≤((72986943/50000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_56:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (0:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ)
  · convert cell0135_52 using 1 <;> norm_num
  · convert cell0135_53 using 1 <;> norm_num
  · convert cell0135_54 using 1 <;> norm_num
  · convert cell0135_55 using 1 <;> norm_num

theorem cell0135_57:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (0:ℚ) (1/2:ℚ) (1617/1000:ℚ) (134108159/100000000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_20 (show ((129805871/100000000:ℚ):ℝ)≤((134108159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_21 (show ((61521293/50000000:ℚ):ℝ)≤((134108159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_33 (show ((134108159/100000000:ℚ):ℝ)≤((134108159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_34 (show ((115831131/100000000:ℚ):ℝ)≤((134108159/100000000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_58:closedDualRectangle freq0135 (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_leaf freq0135 freq0135_injective (-1:ℚ) (1/2:ℚ) (1/2:ℚ) (1/2:ℚ) (1617/1000:ℚ) (3572109/2500000:ℚ) (by norm_num) (by norm_num) (by decide +kernel)
  · convert dualBound_mono v0135_21 (show ((61521293/50000000:ℚ):ℝ)≤((3572109/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_23 (show ((3572109/2500000:ℚ):ℝ)≤((3572109/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_34 (show ((115831131/100000000:ℚ):ℝ)≤((3572109/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num
  · convert dualBound_mono v0135_35 (show ((70114161/50000000:ℚ):ℝ)≤((3572109/2500000:ℚ):ℝ) by norm_num) using 1 <;> norm_num

theorem cell0135_59:closedDualRectangle freq0135 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ):=by
  apply certifiedRectangle_split freq0135 (-1:ℚ) (0:ℚ) (0:ℚ) (1:ℚ) (1617/1000:ℚ)
  · convert cell0135_51 using 1 <;> norm_num
  · convert cell0135_56 using 1 <;> norm_num
  · convert cell0135_57 using 1 <;> norm_num
  · convert cell0135_58 using 1 <;> norm_num

theorem actual_dual_cover_0135:∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
    dualBound (fun i=>(freq0135 i:ℤ)) (normalDualTarget s t v) ((1617/1000:ℚ):ℝ):=
  certifiedRectangle_cover freq0135 (1617/1000:ℚ) cell0135_16 cell0135_29 cell0135_50 cell0135_59
end R533.Actual
