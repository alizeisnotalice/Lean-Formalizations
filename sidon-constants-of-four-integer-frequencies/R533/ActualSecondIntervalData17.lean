module
public import R533.ActualSecondIntervalData16

@[expose] public section
namespace R533.Actual
noncomputable def iv1700:ℝ:=1/iv1699
theorem iv1700_bound:realBounds iv1700 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1700
  exact realBounds_inv iv1699_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1701:ℝ:=iv1693*iv1700
theorem iv1701_bound:realBounds iv1701 (-52143157345941831/200000000000000000:ℝ) (-260715786729604153/1000000000000000000:ℝ):=by
  unfold iv1701
  exact realBounds_mul iv1693_bound iv1700_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1702:ℝ:=iv655*iv655
theorem iv1702_bound:realBounds iv1702 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1702
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1703:ℝ:=iv656*iv656
theorem iv1703_bound:realBounds iv1703 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1703
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1704:ℝ:=iv1702+iv1703
theorem iv1704_bound:realBounds iv1704 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1704
  exact realBounds_add iv1702_bound iv1703_bound (by norm_num) (by norm_num)

noncomputable def iv1705:ℝ:=1/iv1704
theorem iv1705_bound:realBounds iv1705 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1705
  exact realBounds_inv iv1704_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1706:ℝ:=iv1696*iv1705
theorem iv1706_bound:realBounds iv1706 (-433945355472057563/1000000000000000000:ℝ) (-216972677735962151/500000000000000000:ℝ):=by
  unfold iv1706
  exact realBounds_mul iv1696_bound iv1705_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1707:ℝ:=iv74*iv117
theorem iv1707_bound:realBounds iv1707 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv1707
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1708:ℝ:=iv84*iv120
theorem iv1708_bound:realBounds iv1708 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1708
  exact realBounds_mul iv84_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1709:ℝ:=-iv1708
theorem iv1709_bound:realBounds iv1709 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1709
  exact realBounds_neg iv1708_bound (by norm_num) (by norm_num)

noncomputable def iv1710:ℝ:=iv1707+iv1709
theorem iv1710_bound:realBounds iv1710 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv1710
  exact realBounds_add iv1707_bound iv1709_bound (by norm_num) (by norm_num)

noncomputable def iv1711:ℝ:=iv74*iv120
theorem iv1711_bound:realBounds iv1711 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1711
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1712:ℝ:=iv84*iv117
theorem iv1712_bound:realBounds iv1712 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv1712
  exact realBounds_mul iv84_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1713:ℝ:=iv1711+iv1712
theorem iv1713_bound:realBounds iv1713 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv1713
  exact realBounds_add iv1711_bound iv1712_bound (by norm_num) (by norm_num)

noncomputable def iv1714:ℝ:=iv1710*iv194
theorem iv1714_bound:realBounds iv1714 (3316115885850097/200000000000000000:ℝ) (4145144857313943/250000000000000000:ℝ):=by
  unfold iv1714
  exact realBounds_mul iv1710_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1715:ℝ:=iv1713*iv197
theorem iv1715_bound:realBounds iv1715 (-414383540243855673/500000000000000000:ℝ) (-20719177012192163/25000000000000000:ℝ):=by
  unfold iv1715
  exact realBounds_mul iv1713_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1716:ℝ:=-iv1715
theorem iv1716_bound:realBounds iv1716 (20719177012192163/25000000000000000:ℝ) (414383540243855673/500000000000000000:ℝ):=by
  unfold iv1716
  exact realBounds_neg iv1715_bound (by norm_num) (by norm_num)

noncomputable def iv1717:ℝ:=iv1714+iv1716
theorem iv1717_bound:realBounds iv1717 (169069531983387401/200000000000000000:ℝ) (422673829958483559/500000000000000000:ℝ):=by
  unfold iv1717
  exact realBounds_add iv1714_bound iv1716_bound (by norm_num) (by norm_num)

noncomputable def iv1718:ℝ:=iv1710*iv197
theorem iv1718_bound:realBounds iv1718 (-24590660056944733/1000000000000000000:ℝ) (-24590660056937203/1000000000000000000:ℝ):=by
  unfold iv1718
  exact realBounds_mul iv1710_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1719:ℝ:=iv1713*iv194
theorem iv1719_bound:realBounds iv1719 (558807220894323149/1000000000000000000:ℝ) (55880722089434693/100000000000000000:ℝ):=by
  unfold iv1719
  exact realBounds_mul iv1713_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1720:ℝ:=iv1718+iv1719
theorem iv1720_bound:realBounds iv1720 (33388535052336151/62500000000000000:ℝ) (534216560837409727/1000000000000000000:ℝ):=by
  unfold iv1720
  exact realBounds_add iv1718_bound iv1719_bound (by norm_num) (by norm_num)

noncomputable def iv1721:ℝ:=(-1:ℝ)*iv74
theorem iv1721_bound:realBounds iv1721 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1721
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1722:ℝ:=(-1:ℝ)*iv84
theorem iv1722_bound:realBounds iv1722 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1722
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1723:ℝ:=iv1721*iv124
theorem iv1723_bound:realBounds iv1723 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv1723
  exact realBounds_mul iv1721_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1724:ℝ:=iv1722*iv127
theorem iv1724_bound:realBounds iv1724 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1724
  exact realBounds_mul iv1722_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1725:ℝ:=-iv1724
theorem iv1725_bound:realBounds iv1725 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1725
  exact realBounds_neg iv1724_bound (by norm_num) (by norm_num)

noncomputable def iv1726:ℝ:=iv1723+iv1725
theorem iv1726_bound:realBounds iv1726 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv1726
  exact realBounds_add iv1723_bound iv1725_bound (by norm_num) (by norm_num)

noncomputable def iv1727:ℝ:=iv1721*iv127
theorem iv1727_bound:realBounds iv1727 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv1727
  exact realBounds_mul iv1721_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1728:ℝ:=iv1722*iv124
theorem iv1728_bound:realBounds iv1728 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv1728
  exact realBounds_mul iv1722_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1729:ℝ:=iv1727+iv1728
theorem iv1729_bound:realBounds iv1729 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv1729
  exact realBounds_add iv1727_bound iv1728_bound (by norm_num) (by norm_num)

noncomputable def iv1730:ℝ:=iv1726*iv173
theorem iv1730_bound:realBounds iv1730 (-223326898090542411/500000000000000000:ℝ) (-446653796181068867/1000000000000000000:ℝ):=by
  unfold iv1730
  exact realBounds_mul iv1726_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1731:ℝ:=iv1729*iv176
theorem iv1731_bound:realBounds iv1731 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv1731
  exact realBounds_mul iv1729_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1732:ℝ:=-iv1731
theorem iv1732_bound:realBounds iv1732 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv1732
  exact realBounds_neg iv1731_bound (by norm_num) (by norm_num)

noncomputable def iv1733:ℝ:=iv1730+iv1732
theorem iv1733_bound:realBounds iv1733 (-7091831897469193/1000000000000000000:ℝ) (-7091831897437767/1000000000000000000:ℝ):=by
  unfold iv1733
  exact realBounds_add iv1730_bound iv1732_bound (by norm_num) (by norm_num)

noncomputable def iv1734:ℝ:=iv1726*iv176
theorem iv1734_bound:realBounds iv1734 (-146324758646714141/200000000000000000:ℝ) (-731623793233551419/1000000000000000000:ℝ):=by
  unfold iv1734
  exact realBounds_mul iv1726_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1735:ℝ:=iv1729*iv173
theorem iv1735_bound:realBounds iv1735 (-268351059410419291/1000000000000000000:ℝ) (-134175529705203667/500000000000000000:ℝ):=by
  unfold iv1735
  exact realBounds_mul iv1729_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1736:ℝ:=iv1734+iv1735
theorem iv1736_bound:realBounds iv1736 (-249993713160997499/250000000000000000:ℝ) (-999974852643958753/1000000000000000000:ℝ):=by
  unfold iv1736
  exact realBounds_add iv1734_bound iv1735_bound (by norm_num) (by norm_num)

noncomputable def iv1737:ℝ:=iv1717+iv1733
theorem iv1737_bound:realBounds iv1737 (209563957004866953/250000000000000000:ℝ) (838255828019529351/1000000000000000000:ℝ):=by
  unfold iv1737
  exact realBounds_add iv1717_bound iv1733_bound (by norm_num) (by norm_num)

noncomputable def iv1738:ℝ:=iv1720+iv1736
theorem iv1738_bound:realBounds iv1738 (-23287914590330579/50000000000000000:ℝ) (-232879145903274513/500000000000000000:ℝ):=by
  unfold iv1738
  exact realBounds_add iv1720_bound iv1736_bound (by norm_num) (by norm_num)

noncomputable def iv1739:ℝ:=(-1:ℝ)*iv78
theorem iv1739_bound:realBounds iv1739 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1739
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1740:ℝ:=(-1:ℝ)*iv88
theorem iv1740_bound:realBounds iv1740 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv1740
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1741:ℝ:=iv1739*iv110
theorem iv1741_bound:realBounds iv1741 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv1741
  exact realBounds_mul iv1739_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1742:ℝ:=iv1740*iv113
theorem iv1742_bound:realBounds iv1742 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1742
  exact realBounds_mul iv1740_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1743:ℝ:=-iv1742
theorem iv1743_bound:realBounds iv1743 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1743
  exact realBounds_neg iv1742_bound (by norm_num) (by norm_num)

noncomputable def iv1744:ℝ:=iv1741+iv1743
theorem iv1744_bound:realBounds iv1744 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv1744
  exact realBounds_add iv1741_bound iv1743_bound (by norm_num) (by norm_num)

noncomputable def iv1745:ℝ:=iv1739*iv113
theorem iv1745_bound:realBounds iv1745 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv1745
  exact realBounds_mul iv1739_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1746:ℝ:=iv1740*iv110
theorem iv1746_bound:realBounds iv1746 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1746
  exact realBounds_mul iv1740_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1747:ℝ:=iv1745+iv1746
theorem iv1747_bound:realBounds iv1747 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv1747
  exact realBounds_add iv1745_bound iv1746_bound (by norm_num) (by norm_num)

noncomputable def iv1748:ℝ:=iv1744*iv194
theorem iv1748_bound:realBounds iv1748 (279292261030601599/500000000000000000:ℝ) (111716904412245657/200000000000000000:ℝ):=by
  unfold iv1748
  exact realBounds_mul iv1744_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1749:ℝ:=iv1747*iv197
theorem iv1749_bound:realBounds iv1749 (16970928134228597/500000000000000000:ℝ) (33941856268466667/1000000000000000000:ℝ):=by
  unfold iv1749
  exact realBounds_mul iv1747_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1750:ℝ:=-iv1749
theorem iv1750_bound:realBounds iv1750 (-33941856268466667/1000000000000000000:ℝ) (-16970928134228597/500000000000000000:ℝ):=by
  unfold iv1750
  exact realBounds_neg iv1749_bound (by norm_num) (by norm_num)

noncomputable def iv1751:ℝ:=iv1748+iv1750
theorem iv1751_bound:realBounds iv1751 (524642665792736531/1000000000000000000:ℝ) (524642665792771091/1000000000000000000:ℝ):=by
  unfold iv1751
  exact realBounds_add iv1748_bound iv1750_bound (by norm_num) (by norm_num)

noncomputable def iv1752:ℝ:=iv1744*iv197
theorem iv1752_bound:realBounds iv1752 (-828436795811975821/1000000000000000000:ℝ) (-165687359162389811/200000000000000000:ℝ):=by
  unfold iv1752
  exact realBounds_mul iv1744_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1753:ℝ:=iv1747*iv194
theorem iv1753_bound:realBounds iv1753 (-2288574778116861/100000000000000000:ℝ) (-11442873890580967/500000000000000000:ℝ):=by
  unfold iv1753
  exact realBounds_mul iv1747_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1754:ℝ:=iv1752+iv1753
theorem iv1754_bound:realBounds iv1754 (-851322543593144431/1000000000000000000:ℝ) (-851322543593110989/1000000000000000000:ℝ):=by
  unfold iv1754
  exact realBounds_add iv1752_bound iv1753_bound (by norm_num) (by norm_num)

noncomputable def iv1755:ℝ:=iv1737+iv1751
theorem iv1755_bound:realBounds iv1755 (1362898493812204343/1000000000000000000:ℝ) (681449246906150221/500000000000000000:ℝ):=by
  unfold iv1755
  exact realBounds_add iv1737_bound iv1751_bound (by norm_num) (by norm_num)

noncomputable def iv1756:ℝ:=iv1738+iv1754
theorem iv1756_bound:realBounds iv1756 (-1317080835399756011/1000000000000000000:ℝ) (-263416167079932003/200000000000000000:ℝ):=by
  unfold iv1756
  exact realBounds_add iv1738_bound iv1754_bound (by norm_num) (by norm_num)

noncomputable def iv1757:ℝ:=iv78*iv124
theorem iv1757_bound:realBounds iv1757 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1757
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1758:ℝ:=iv88*iv127
theorem iv1758_bound:realBounds iv1758 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1758
  exact realBounds_mul iv88_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1759:ℝ:=-iv1758
theorem iv1759_bound:realBounds iv1759 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1759
  exact realBounds_neg iv1758_bound (by norm_num) (by norm_num)

noncomputable def iv1760:ℝ:=iv1757+iv1759
theorem iv1760_bound:realBounds iv1760 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1760
  exact realBounds_add iv1757_bound iv1759_bound (by norm_num) (by norm_num)

noncomputable def iv1761:ℝ:=iv78*iv127
theorem iv1761_bound:realBounds iv1761 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv1761
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1762:ℝ:=iv88*iv124
theorem iv1762_bound:realBounds iv1762 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv1762
  exact realBounds_mul iv88_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1763:ℝ:=iv1761+iv1762
theorem iv1763_bound:realBounds iv1763 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv1763
  exact realBounds_add iv1761_bound iv1762_bound (by norm_num) (by norm_num)

noncomputable def iv1764:ℝ:=iv1760*iv152
theorem iv1764_bound:realBounds iv1764 (146651567752484009/500000000000000000:ℝ) (18331445969061499/62500000000000000:ℝ):=by
  unfold iv1764
  exact realBounds_mul iv1760_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1765:ℝ:=iv1763*iv155
theorem iv1765_bound:realBounds iv1765 (-705858609630200823/1000000000000000000:ℝ) (-141171721926035343/200000000000000000:ℝ):=by
  unfold iv1765
  exact realBounds_mul iv1763_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1766:ℝ:=-iv1765
theorem iv1766_bound:realBounds iv1766 (141171721926035343/200000000000000000:ℝ) (705858609630200823/1000000000000000000:ℝ):=by
  unfold iv1766
  exact realBounds_neg iv1765_bound (by norm_num) (by norm_num)

noncomputable def iv1767:ℝ:=iv1764+iv1766
theorem iv1767_bound:realBounds iv1767 (999161745135144733/1000000000000000000:ℝ) (999161745135184807/1000000000000000000:ℝ):=by
  unfold iv1767
  exact realBounds_add iv1764_bound iv1766_bound (by norm_num) (by norm_num)

noncomputable def iv1768:ℝ:=iv1760*iv155
theorem iv1768_bound:realBounds iv1768 (434997928125030201/1000000000000000000:ℝ) (217498964062524199/500000000000000000:ℝ):=by
  unfold iv1768
  exact realBounds_mul iv1760_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1769:ℝ:=iv1763*iv152
theorem iv1769_bound:realBounds iv1769 (-118983637646322037/250000000000000000:ℝ) (-59491818823158237/125000000000000000:ℝ):=by
  unfold iv1769
  exact realBounds_mul iv1763_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1770:ℝ:=iv1768+iv1769
theorem iv1770_bound:realBounds iv1770 (-40936622460257947/1000000000000000000:ℝ) (-20468311230108749/500000000000000000:ℝ):=by
  unfold iv1770
  exact realBounds_add iv1768_bound iv1769_bound (by norm_num) (by norm_num)

noncomputable def iv1771:ℝ:=iv1755+iv1767
theorem iv1771_bound:realBounds iv1771 (590515059736837269/250000000000000000:ℝ) (2362060238947485249/1000000000000000000:ℝ):=by
  unfold iv1771
  exact realBounds_add iv1755_bound iv1767_bound (by norm_num) (by norm_num)

noncomputable def iv1772:ℝ:=iv1756+iv1770
theorem iv1772_bound:realBounds iv1772 (-679008728930006979/500000000000000000:ℝ) (-1358017457859877513/1000000000000000000:ℝ):=by
  unfold iv1772
  exact realBounds_add iv1756_bound iv1770_bound (by norm_num) (by norm_num)

noncomputable def iv1773:ℝ:=iv74*iv110
theorem iv1773_bound:realBounds iv1773 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv1773
  exact realBounds_mul iv74_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1774:ℝ:=iv93*iv113
theorem iv1774_bound:realBounds iv1774 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1774
  exact realBounds_mul iv93_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1775:ℝ:=-iv1774
theorem iv1775_bound:realBounds iv1775 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1775
  exact realBounds_neg iv1774_bound (by norm_num) (by norm_num)

noncomputable def iv1776:ℝ:=iv1773+iv1775
theorem iv1776_bound:realBounds iv1776 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv1776
  exact realBounds_add iv1773_bound iv1775_bound (by norm_num) (by norm_num)

noncomputable def iv1777:ℝ:=iv74*iv113
theorem iv1777_bound:realBounds iv1777 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv1777
  exact realBounds_mul iv74_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1778:ℝ:=iv93*iv110
theorem iv1778_bound:realBounds iv1778 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv1778
  exact realBounds_mul iv93_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1779:ℝ:=iv1777+iv1778
theorem iv1779_bound:realBounds iv1779 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv1779
  exact realBounds_add iv1777_bound iv1778_bound (by norm_num) (by norm_num)

noncomputable def iv1780:ℝ:=iv1776*iv173
theorem iv1780_bound:realBounds iv1780 (446653796181068867/1000000000000000000:ℝ) (223326898090542411/500000000000000000:ℝ):=by
  unfold iv1780
  exact realBounds_mul iv1776_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1781:ℝ:=iv1779*iv176
theorem iv1781_bound:realBounds iv1781 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv1781
  exact realBounds_mul iv1779_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1782:ℝ:=-iv1781
theorem iv1782_bound:realBounds iv1782 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv1782
  exact realBounds_neg iv1781_bound (by norm_num) (by norm_num)

noncomputable def iv1783:ℝ:=iv1780+iv1782
theorem iv1783_bound:realBounds iv1783 (55388485029042781/62500000000000000:ℝ) (443107880232357961/500000000000000000:ℝ):=by
  unfold iv1783
  exact realBounds_add iv1780_bound iv1782_bound (by norm_num) (by norm_num)

noncomputable def iv1784:ℝ:=iv1776*iv176
theorem iv1784_bound:realBounds iv1784 (731623793233551419/1000000000000000000:ℝ) (146324758646714141/200000000000000000:ℝ):=by
  unfold iv1784
  exact realBounds_mul iv1776_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1785:ℝ:=iv1779*iv173
theorem iv1785_bound:realBounds iv1785 (-268351059410419291/1000000000000000000:ℝ) (-134175529705203667/500000000000000000:ℝ):=by
  unfold iv1785
  exact realBounds_mul iv1779_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1786:ℝ:=iv1784+iv1785
theorem iv1786_bound:realBounds iv1786 (14477272931972879/31250000000000000:ℝ) (463272733823163371/1000000000000000000:ℝ):=by
  unfold iv1786
  exact realBounds_add iv1784_bound iv1785_bound (by norm_num) (by norm_num)

noncomputable def iv1787:ℝ:=iv1771+iv1783
theorem iv1787_bound:realBounds iv1787 (812068999853008393/250000000000000000:ℝ) (3248275999412201171/1000000000000000000:ℝ):=by
  unfold iv1787
  exact realBounds_add iv1771_bound iv1783_bound (by norm_num) (by norm_num)

noncomputable def iv1788:ℝ:=iv1772+iv1786
theorem iv1788_bound:realBounds iv1788 (-89474472403688183/100000000000000000:ℝ) (-447372362018357071/500000000000000000:ℝ):=by
  unfold iv1788
  exact realBounds_add iv1772_bound iv1786_bound (by norm_num) (by norm_num)

noncomputable def iv1789:ℝ:=(-1:ℝ)*iv74
theorem iv1789_bound:realBounds iv1789 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1789
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1790:ℝ:=(-1:ℝ)*iv93
theorem iv1790_bound:realBounds iv1790 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1790
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1791:ℝ:=iv1789*iv117
theorem iv1791_bound:realBounds iv1791 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1791
  exact realBounds_mul iv1789_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1792:ℝ:=iv1790*iv120
theorem iv1792_bound:realBounds iv1792 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1792
  exact realBounds_mul iv1790_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1793:ℝ:=-iv1792
theorem iv1793_bound:realBounds iv1793 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1793
  exact realBounds_neg iv1792_bound (by norm_num) (by norm_num)

noncomputable def iv1794:ℝ:=iv1791+iv1793
theorem iv1794_bound:realBounds iv1794 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1794
  exact realBounds_add iv1791_bound iv1793_bound (by norm_num) (by norm_num)

noncomputable def iv1795:ℝ:=iv1789*iv120
theorem iv1795_bound:realBounds iv1795 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv1795
  exact realBounds_mul iv1789_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1796:ℝ:=iv1790*iv117
theorem iv1796_bound:realBounds iv1796 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv1796
  exact realBounds_mul iv1790_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1797:ℝ:=iv1795+iv1796
theorem iv1797_bound:realBounds iv1797 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv1797
  exact realBounds_add iv1795_bound iv1796_bound (by norm_num) (by norm_num)

noncomputable def iv1798:ℝ:=iv1794*iv152
theorem iv1798_bound:realBounds iv1798 (97118006757153013/200000000000000000:ℝ) (121397508446446619/250000000000000000:ℝ):=by
  unfold iv1798
  exact realBounds_mul iv1794_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1799:ℝ:=iv1797*iv155
theorem iv1799_bound:realBounds iv1799 (-102713884873618397/250000000000000000:ℝ) (-51356942436807233/125000000000000000:ℝ):=by
  unfold iv1799
  exact realBounds_mul iv1797_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
