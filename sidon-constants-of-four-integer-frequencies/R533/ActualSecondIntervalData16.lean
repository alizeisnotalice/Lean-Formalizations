module
public import R533.ActualSecondIntervalData15

@[expose] public section
namespace R533.Actual
noncomputable def iv1600:ℝ:=(-1:ℝ)*iv78
theorem iv1600_bound:realBounds iv1600 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1600
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1601:ℝ:=(-1:ℝ)*iv88
theorem iv1601_bound:realBounds iv1601 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv1601
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1602:ℝ:=iv1600*iv152
theorem iv1602_bound:realBounds iv1602 (56497425084297031/200000000000000000:ℝ) (70621781355373959/250000000000000000:ℝ):=by
  unfold iv1602
  exact realBounds_mul iv1600_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1603:ℝ:=iv1601*iv155
theorem iv1603_bound:realBounds iv1603 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1603
  exact realBounds_mul iv1601_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1604:ℝ:=-iv1603
theorem iv1604_bound:realBounds iv1604 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1604
  exact realBounds_neg iv1603_bound (by norm_num) (by norm_num)

noncomputable def iv1605:ℝ:=iv1602+iv1604
theorem iv1605_bound:realBounds iv1605 (-216504552684186727/500000000000000000:ℝ) (-433009105368346347/1000000000000000000:ℝ):=by
  unfold iv1605
  exact realBounds_add iv1602_bound iv1604_bound (by norm_num) (by norm_num)

noncomputable def iv1606:ℝ:=iv1600*iv155
theorem iv1606_bound:realBounds iv1606 (209478350902696379/500000000000000000:ℝ) (418956701805403319/1000000000000000000:ℝ):=by
  unfold iv1606
  exact realBounds_mul iv1600_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1607:ℝ:=iv1601*iv152
theorem iv1607_bound:realBounds iv1607 (120608211191484271/250000000000000000:ℝ) (1507602639893607/3125000000000000:ℝ):=by
  unfold iv1607
  exact realBounds_mul iv1601_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1608:ℝ:=iv1606+iv1607
theorem iv1608_bound:realBounds iv1608 (450694773285664921/500000000000000000:ℝ) (901389546571357559/1000000000000000000:ℝ):=by
  unfold iv1608
  exact realBounds_add iv1606_bound iv1607_bound (by norm_num) (by norm_num)

noncomputable def iv1609:ℝ:=iv1598+iv1605
theorem iv1609_bound:realBounds iv1609 (-275934266506258219/500000000000000000:ℝ) (-68983566626548961/125000000000000000:ℝ):=by
  unfold iv1609
  exact realBounds_add iv1598_bound iv1605_bound (by norm_num) (by norm_num)

noncomputable def iv1610:ℝ:=iv1599+iv1608
theorem iv1610_bound:realBounds iv1610 (1195680389915829287/500000000000000000:ℝ) (1195680389915892139/500000000000000000:ℝ):=by
  unfold iv1610
  exact realBounds_add iv1599_bound iv1608_bound (by norm_num) (by norm_num)

noncomputable def iv1611:ℝ:=-iv656
theorem iv1611_bound:realBounds iv1611 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1611
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1612:ℝ:=iv1609*iv655
theorem iv1612_bound:realBounds iv1612 (5126872972510919059/1000000000000000000:ℝ) (2563436486256248389/500000000000000000:ℝ):=by
  unfold iv1612
  exact realBounds_mul iv1609_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1613:ℝ:=iv1610*iv1611
theorem iv1613_bound:realBounds iv1613 (-454451/500000000000000000:ℝ) (454451/500000000000000000:ℝ):=by
  unfold iv1613
  exact realBounds_mul iv1610_bound iv1611_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1614:ℝ:=-iv1613
theorem iv1614_bound:realBounds iv1614 (-454451/500000000000000000:ℝ) (454451/500000000000000000:ℝ):=by
  unfold iv1614
  exact realBounds_neg iv1613_bound (by norm_num) (by norm_num)

noncomputable def iv1615:ℝ:=iv1612+iv1614
theorem iv1615_bound:realBounds iv1615 (5126872972510010157/1000000000000000000:ℝ) (64085912156417571/12500000000000000:ℝ):=by
  unfold iv1615
  exact realBounds_add iv1612_bound iv1614_bound (by norm_num) (by norm_num)

noncomputable def iv1616:ℝ:=iv1609*iv1611
theorem iv1616_bound:realBounds iv1616 (-209753/1000000000000000000:ℝ) (209753/1000000000000000000:ℝ):=by
  unfold iv1616
  exact realBounds_mul iv1609_bound iv1611_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1617:ℝ:=iv1610*iv655
theorem iv1617_bound:realBounds iv1617 (-11107901806541232427/500000000000000000:ℝ) (-4443160722615896473/200000000000000000:ℝ):=by
  unfold iv1617
  exact realBounds_mul iv1610_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1618:ℝ:=iv1616+iv1617
theorem iv1618_bound:realBounds iv1618 (-22215803613082674607/1000000000000000000:ℝ) (-5553950903269818153/250000000000000000:ℝ):=by
  unfold iv1618
  exact realBounds_add iv1616_bound iv1617_bound (by norm_num) (by norm_num)

noncomputable def iv1619:ℝ:=iv655*iv655
theorem iv1619_bound:realBounds iv1619 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1619
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1620:ℝ:=iv656*iv656
theorem iv1620_bound:realBounds iv1620 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1620
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1621:ℝ:=iv1619+iv1620
theorem iv1621_bound:realBounds iv1621 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1621
  exact realBounds_add iv1619_bound iv1620_bound (by norm_num) (by norm_num)

noncomputable def iv1622:ℝ:=1/iv1621
theorem iv1622_bound:realBounds iv1622 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1622
  exact realBounds_inv iv1621_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1623:ℝ:=iv1615*iv1622
theorem iv1623_bound:realBounds iv1623 (59404412662868421/1000000000000000000:ℝ) (14851103165729369/250000000000000000:ℝ):=by
  unfold iv1623
  exact realBounds_mul iv1615_bound iv1622_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1624:ℝ:=iv655*iv655
theorem iv1624_bound:realBounds iv1624 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1624
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1625:ℝ:=iv656*iv656
theorem iv1625_bound:realBounds iv1625 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1625
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1626:ℝ:=iv1624+iv1625
theorem iv1626_bound:realBounds iv1626 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1626
  exact realBounds_add iv1624_bound iv1625_bound (by norm_num) (by norm_num)

noncomputable def iv1627:ℝ:=1/iv1626
theorem iv1627_bound:realBounds iv1627 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1627
  exact realBounds_inv iv1626_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1628:ℝ:=iv1618*iv1627
theorem iv1628_bound:realBounds iv1628 (-257411637180258899/1000000000000000000:ℝ) (-128705818590088701/500000000000000000:ℝ):=by
  unfold iv1628
  exact realBounds_mul iv1618_bound iv1627_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1629:ℝ:=iv78*iv131
theorem iv1629_bound:realBounds iv1629 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv1629
  exact realBounds_mul iv78_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1630:ℝ:=iv88*iv134
theorem iv1630_bound:realBounds iv1630 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv1630
  exact realBounds_mul iv88_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1631:ℝ:=-iv1630
theorem iv1631_bound:realBounds iv1631 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv1631
  exact realBounds_neg iv1630_bound (by norm_num) (by norm_num)

noncomputable def iv1632:ℝ:=iv1629+iv1631
theorem iv1632_bound:realBounds iv1632 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv1632
  exact realBounds_add iv1629_bound iv1631_bound (by norm_num) (by norm_num)

noncomputable def iv1633:ℝ:=iv78*iv134
theorem iv1633_bound:realBounds iv1633 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv1633
  exact realBounds_mul iv78_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1634:ℝ:=iv88*iv131
theorem iv1634_bound:realBounds iv1634 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv1634
  exact realBounds_mul iv88_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1635:ℝ:=iv1633+iv1634
theorem iv1635_bound:realBounds iv1635 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv1635
  exact realBounds_add iv1633_bound iv1634_bound (by norm_num) (by norm_num)

noncomputable def iv1636:ℝ:=(-1:ℝ)*iv78
theorem iv1636_bound:realBounds iv1636 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1636
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1637:ℝ:=(-1:ℝ)*iv98
theorem iv1637_bound:realBounds iv1637 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1637
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1638:ℝ:=iv1636*iv117
theorem iv1638_bound:realBounds iv1638 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv1638
  exact realBounds_mul iv1636_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1639:ℝ:=iv1637*iv120
theorem iv1639_bound:realBounds iv1639 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv1639
  exact realBounds_mul iv1637_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1640:ℝ:=-iv1639
theorem iv1640_bound:realBounds iv1640 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv1640
  exact realBounds_neg iv1639_bound (by norm_num) (by norm_num)

noncomputable def iv1641:ℝ:=iv1638+iv1640
theorem iv1641_bound:realBounds iv1641 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv1641
  exact realBounds_add iv1638_bound iv1640_bound (by norm_num) (by norm_num)

noncomputable def iv1642:ℝ:=iv1636*iv120
theorem iv1642_bound:realBounds iv1642 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv1642
  exact realBounds_mul iv1636_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1643:ℝ:=iv1637*iv117
theorem iv1643_bound:realBounds iv1643 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv1643
  exact realBounds_mul iv1637_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1644:ℝ:=iv1642+iv1643
theorem iv1644_bound:realBounds iv1644 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv1644
  exact realBounds_add iv1642_bound iv1643_bound (by norm_num) (by norm_num)

noncomputable def iv1645:ℝ:=iv1632+iv1641
theorem iv1645_bound:realBounds iv1645 (-6969/1000000000000000000:ℝ) (6969/1000000000000000000:ℝ):=by
  unfold iv1645
  exact realBounds_add iv1632_bound iv1641_bound (by norm_num) (by norm_num)

noncomputable def iv1646:ℝ:=iv1635+iv1644
theorem iv1646_bound:realBounds iv1646 (-862946293800171541/500000000000000000:ℝ) (-1348353584062757/781250000000000:ℝ):=by
  unfold iv1646
  exact realBounds_add iv1635_bound iv1644_bound (by norm_num) (by norm_num)

noncomputable def iv1647:ℝ:=(-1:ℝ)*iv74
theorem iv1647_bound:realBounds iv1647 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1647
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1648:ℝ:=(-1:ℝ)*iv84
theorem iv1648_bound:realBounds iv1648 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1648
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1649:ℝ:=iv1647*iv131
theorem iv1649_bound:realBounds iv1649 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1649
  exact realBounds_mul iv1647_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1650:ℝ:=iv1648*iv134
theorem iv1650_bound:realBounds iv1650 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1650
  exact realBounds_mul iv1648_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1651:ℝ:=-iv1650
theorem iv1651_bound:realBounds iv1651 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1651
  exact realBounds_neg iv1650_bound (by norm_num) (by norm_num)

noncomputable def iv1652:ℝ:=iv1649+iv1651
theorem iv1652_bound:realBounds iv1652 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1652
  exact realBounds_add iv1649_bound iv1651_bound (by norm_num) (by norm_num)

noncomputable def iv1653:ℝ:=iv1647*iv134
theorem iv1653_bound:realBounds iv1653 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1653
  exact realBounds_mul iv1647_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1654:ℝ:=iv1648*iv131
theorem iv1654_bound:realBounds iv1654 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1654
  exact realBounds_mul iv1648_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1655:ℝ:=iv1653+iv1654
theorem iv1655_bound:realBounds iv1655 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv1655
  exact realBounds_add iv1653_bound iv1654_bound (by norm_num) (by norm_num)

noncomputable def iv1656:ℝ:=iv1645+iv1652
theorem iv1656_bound:realBounds iv1656 (-868593679945313599/1000000000000000000:ℝ) (-434296839972645613/500000000000000000:ℝ):=by
  unfold iv1656
  exact realBounds_add iv1645_bound iv1652_bound (by norm_num) (by norm_num)

noncomputable def iv1657:ℝ:=iv1646+iv1655
theorem iv1657_bound:realBounds iv1657 (-2221417581076032063/1000000000000000000:ℝ) (-2221417581076009771/1000000000000000000:ℝ):=by
  unfold iv1657
  exact realBounds_add iv1646_bound iv1655_bound (by norm_num) (by norm_num)

noncomputable def iv1658:ℝ:=iv78*iv110
theorem iv1658_bound:realBounds iv1658 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1658
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1659:ℝ:=iv98*iv113
theorem iv1659_bound:realBounds iv1659 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1659
  exact realBounds_mul iv98_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1660:ℝ:=-iv1659
theorem iv1660_bound:realBounds iv1660 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1660
  exact realBounds_neg iv1659_bound (by norm_num) (by norm_num)

noncomputable def iv1661:ℝ:=iv1658+iv1660
theorem iv1661_bound:realBounds iv1661 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1661
  exact realBounds_add iv1658_bound iv1660_bound (by norm_num) (by norm_num)

noncomputable def iv1662:ℝ:=iv78*iv113
theorem iv1662_bound:realBounds iv1662 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1662
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1663:ℝ:=iv98*iv110
theorem iv1663_bound:realBounds iv1663 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1663
  exact realBounds_mul iv98_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1664:ℝ:=iv1662+iv1663
theorem iv1664_bound:realBounds iv1664 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv1664
  exact realBounds_add iv1662_bound iv1663_bound (by norm_num) (by norm_num)

noncomputable def iv1665:ℝ:=iv1656+iv1661
theorem iv1665_bound:realBounds iv1665 (-139323634573807267/100000000000000000:ℝ) (-696618172869019889/500000000000000000:ℝ):=by
  unfold iv1665
  exact realBounds_add iv1656_bound iv1661_bound (by norm_num) (by norm_num)

noncomputable def iv1666:ℝ:=iv1657+iv1664
theorem iv1666_bound:realBounds iv1666 (-3072740124669165039/1000000000000000000:ℝ) (-614548024933826443/200000000000000000:ℝ):=by
  unfold iv1666
  exact realBounds_add iv1657_bound iv1664_bound (by norm_num) (by norm_num)

noncomputable def iv1667:ℝ:=iv74*iv117
theorem iv1667_bound:realBounds iv1667 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv1667
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1668:ℝ:=iv84*iv120
theorem iv1668_bound:realBounds iv1668 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1668
  exact realBounds_mul iv84_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1669:ℝ:=-iv1668
theorem iv1669_bound:realBounds iv1669 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1669
  exact realBounds_neg iv1668_bound (by norm_num) (by norm_num)

noncomputable def iv1670:ℝ:=iv1667+iv1669
theorem iv1670_bound:realBounds iv1670 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv1670
  exact realBounds_add iv1667_bound iv1669_bound (by norm_num) (by norm_num)

noncomputable def iv1671:ℝ:=iv74*iv120
theorem iv1671_bound:realBounds iv1671 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1671
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1672:ℝ:=iv84*iv117
theorem iv1672_bound:realBounds iv1672 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv1672
  exact realBounds_mul iv84_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1673:ℝ:=iv1671+iv1672
theorem iv1673_bound:realBounds iv1673 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv1673
  exact realBounds_add iv1671_bound iv1672_bound (by norm_num) (by norm_num)

noncomputable def iv1674:ℝ:=iv1665+iv1670
theorem iv1674_bound:realBounds iv1674 (-1422894669632825289/1000000000000000000:ℝ) (-711447334816391981/500000000000000000:ℝ):=by
  unfold iv1674
  exact realBounds_add iv1665_bound iv1670_bound (by norm_num) (by norm_num)

noncomputable def iv1675:ℝ:=iv1666+iv1673
theorem iv1675_bound:realBounds iv1675 (-4072300219822909341/1000000000000000000:ℝ) (-4072300219822868347/1000000000000000000:ℝ):=by
  unfold iv1675
  exact realBounds_add iv1666_bound iv1673_bound (by norm_num) (by norm_num)

noncomputable def iv1676:ℝ:=(-1:ℝ)*iv78
theorem iv1676_bound:realBounds iv1676 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1676
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1677:ℝ:=(-1:ℝ)*iv88
theorem iv1677_bound:realBounds iv1677 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv1677
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1678:ℝ:=iv1676*iv110
theorem iv1678_bound:realBounds iv1678 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv1678
  exact realBounds_mul iv1676_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1679:ℝ:=iv1677*iv113
theorem iv1679_bound:realBounds iv1679 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1679
  exact realBounds_mul iv1677_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1680:ℝ:=-iv1679
theorem iv1680_bound:realBounds iv1680 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1680
  exact realBounds_neg iv1679_bound (by norm_num) (by norm_num)

noncomputable def iv1681:ℝ:=iv1678+iv1680
theorem iv1681_bound:realBounds iv1681 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv1681
  exact realBounds_add iv1678_bound iv1680_bound (by norm_num) (by norm_num)

noncomputable def iv1682:ℝ:=iv1676*iv113
theorem iv1682_bound:realBounds iv1682 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv1682
  exact realBounds_mul iv1676_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1683:ℝ:=iv1677*iv110
theorem iv1683_bound:realBounds iv1683 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1683
  exact realBounds_mul iv1677_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1684:ℝ:=iv1682+iv1683
theorem iv1684_bound:realBounds iv1684 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv1684
  exact realBounds_add iv1682_bound iv1683_bound (by norm_num) (by norm_num)

noncomputable def iv1685:ℝ:=iv1674+iv1681
theorem iv1685_bound:realBounds iv1685 (-2422056414767995319/1000000000000000000:ℝ) (-2422056414767943473/1000000000000000000:ℝ):=by
  unfold iv1685
  exact realBounds_add iv1674_bound iv1681_bound (by norm_num) (by norm_num)

noncomputable def iv1686:ℝ:=iv1675+iv1684
theorem iv1686_bound:realBounds iv1686 (-1007840899340669221/250000000000000000:ℝ) (-2015681798681312679/500000000000000000:ℝ):=by
  unfold iv1686
  exact realBounds_add iv1675_bound iv1684_bound (by norm_num) (by norm_num)

noncomputable def iv1687:ℝ:=iv1685*(-1:ℝ)
theorem iv1687_bound:realBounds iv1687 (2422056414767943473/1000000000000000000:ℝ) (2422056414767995319/1000000000000000000:ℝ):=by
  unfold iv1687
  exact realBounds_mul iv1685_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1688:ℝ:=iv1686*(-1:ℝ)
theorem iv1688_bound:realBounds iv1688 (2015681798681312679/500000000000000000:ℝ) (1007840899340669221/250000000000000000:ℝ):=by
  unfold iv1688
  exact realBounds_mul iv1686_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1689:ℝ:=-iv656
theorem iv1689_bound:realBounds iv1689 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1689
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1690:ℝ:=iv1687*iv655
theorem iv1690_bound:realBounds iv1690 (-22500966857070143919/1000000000000000000:ℝ) (-562524171426695607/25000000000000000:ℝ):=by
  unfold iv1690
  exact realBounds_mul iv1687_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1691:ℝ:=iv1688*iv1689
theorem iv1691_bound:realBounds iv1691 (-1532229/1000000000000000000:ℝ) (1532229/1000000000000000000:ℝ):=by
  unfold iv1691
  exact realBounds_mul iv1688_bound iv1689_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1692:ℝ:=-iv1691
theorem iv1692_bound:realBounds iv1692 (-1532229/1000000000000000000:ℝ) (1532229/1000000000000000000:ℝ):=by
  unfold iv1692
  exact realBounds_neg iv1691_bound (by norm_num) (by norm_num)

noncomputable def iv1693:ℝ:=iv1690+iv1692
theorem iv1693_bound:realBounds iv1693 (-5625241714267919037/250000000000000000:ℝ) (-22500966857066292051/1000000000000000000:ℝ):=by
  unfold iv1693
  exact realBounds_add iv1690_bound iv1692_bound (by norm_num) (by norm_num)

noncomputable def iv1694:ℝ:=iv1687*iv1689
theorem iv1694_bound:realBounds iv1694 (-115071/125000000000000000:ℝ) (115071/125000000000000000:ℝ):=by
  unfold iv1694
  exact realBounds_mul iv1687_bound iv1689_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1695:ℝ:=iv1688*iv655
theorem iv1695_bound:realBounds iv1695 (-9362868071525243323/250000000000000000:ℝ) (-9362868071524358849/250000000000000000:ℝ):=by
  unfold iv1695
  exact realBounds_mul iv1688_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1696:ℝ:=iv1694+iv1695
theorem iv1696_bound:realBounds iv1696 (-1872573614305094693/50000000000000000:ℝ) (-9362868071524128707/250000000000000000:ℝ):=by
  unfold iv1696
  exact realBounds_add iv1694_bound iv1695_bound (by norm_num) (by norm_num)

noncomputable def iv1697:ℝ:=iv655*iv655
theorem iv1697_bound:realBounds iv1697 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1697
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1698:ℝ:=iv656*iv656
theorem iv1698_bound:realBounds iv1698 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1698
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1699:ℝ:=iv1697+iv1698
theorem iv1699_bound:realBounds iv1699 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1699
  exact realBounds_add iv1697_bound iv1698_bound (by norm_num) (by norm_num)

end R533.Actual
