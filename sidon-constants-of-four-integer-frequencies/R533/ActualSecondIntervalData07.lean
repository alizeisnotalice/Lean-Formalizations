module
public import R533.ActualSecondIntervalData06

@[expose] public section
namespace R533.Actual
noncomputable def iv700:ℝ:=-iv699
theorem iv700_bound:realBounds iv700 (-84587616897586421/200000000000000000:ℝ) (-422938084487919863/1000000000000000000:ℝ):=by
  unfold iv700
  exact realBounds_neg iv699_bound (by norm_num) (by norm_num)

noncomputable def iv701:ℝ:=iv698+iv700
theorem iv701_bound:realBounds iv701 (29658323894735147/1000000000000000000:ℝ) (14829161947380829/500000000000000000:ℝ):=by
  unfold iv701
  exact realBounds_add iv698_bound iv700_bound (by norm_num) (by norm_num)

noncomputable def iv702:ℝ:=iv694*iv218
theorem iv702_bound:realBounds iv702 (-741357856881572449/1000000000000000000:ℝ) (-46334866055097251/62500000000000000:ℝ):=by
  unfold iv702
  exact realBounds_mul iv694_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv703:ℝ:=iv697*iv215
theorem iv703_bound:realBounds iv703 (-64550559568045233/250000000000000000:ℝ) (-258202238272171041/1000000000000000000:ℝ):=by
  unfold iv703
  exact realBounds_mul iv697_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv704:ℝ:=iv702+iv703
theorem iv704_bound:realBounds iv704 (-999560095153753381/1000000000000000000:ℝ) (-999560095153727057/1000000000000000000:ℝ):=by
  unfold iv704
  exact realBounds_add iv702_bound iv703_bound (by norm_num) (by norm_num)

noncomputable def iv705:ℝ:=iv687+iv701
theorem iv705_bound:realBounds iv705 (-856592935199484607/1000000000000000000:ℝ) (-856592935199393561/1000000000000000000:ℝ):=by
  unfold iv705
  exact realBounds_add iv687_bound iv701_bound (by norm_num) (by norm_num)

noncomputable def iv706:ℝ:=iv688+iv704
theorem iv706_bound:realBounds iv706 (-2792337071570297087/1000000000000000000:ℝ) (-2792337071570205601/1000000000000000000:ℝ):=by
  unfold iv706
  exact realBounds_add iv688_bound iv704_bound (by norm_num) (by norm_num)

noncomputable def iv707:ℝ:=iv74*iv131
theorem iv707_bound:realBounds iv707 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv707
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv708:ℝ:=iv93*iv134
theorem iv708_bound:realBounds iv708 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv708
  exact realBounds_mul iv93_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv709:ℝ:=-iv708
theorem iv709_bound:realBounds iv709 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv709
  exact realBounds_neg iv708_bound (by norm_num) (by norm_num)

noncomputable def iv710:ℝ:=iv707+iv709
theorem iv710_bound:realBounds iv710 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv710
  exact realBounds_add iv707_bound iv709_bound (by norm_num) (by norm_num)

noncomputable def iv711:ℝ:=iv74*iv134
theorem iv711_bound:realBounds iv711 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv711
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv712:ℝ:=iv93*iv131
theorem iv712_bound:realBounds iv712 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv712
  exact realBounds_mul iv93_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv713:ℝ:=iv711+iv712
theorem iv713_bound:realBounds iv713 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv713
  exact realBounds_add iv711_bound iv712_bound (by norm_num) (by norm_num)

noncomputable def iv714:ℝ:=iv710*iv173
theorem iv714_bound:realBounds iv714 (15454004770396693/1000000000000000000:ℝ) (7727002385200713/500000000000000000:ℝ):=by
  unfold iv714
  exact realBounds_mul iv710_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv715:ℝ:=iv713*iv176
theorem iv715_bound:realBounds iv715 (-853139675174912153/1000000000000000000:ℝ) (-426569837587447277/500000000000000000:ℝ):=by
  unfold iv715
  exact realBounds_mul iv713_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv716:ℝ:=-iv715
theorem iv716_bound:realBounds iv716 (426569837587447277/500000000000000000:ℝ) (853139675174912153/1000000000000000000:ℝ):=by
  unfold iv716
  exact realBounds_neg iv715_bound (by norm_num) (by norm_num)

noncomputable def iv717:ℝ:=iv714+iv716
theorem iv717_bound:realBounds iv717 (868593679945291247/1000000000000000000:ℝ) (868593679945313579/1000000000000000000:ℝ):=by
  unfold iv717
  exact realBounds_add iv714_bound iv716_bound (by norm_num) (by norm_num)

noncomputable def iv718:ℝ:=iv710*iv176
theorem iv718_bound:realBounds iv718 (3164228561202993/125000000000000000:ℝ) (1265691424481573/50000000000000000:ℝ):=by
  unfold iv718
  exact realBounds_mul iv710_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv719:ℝ:=iv713*iv173
theorem iv719_bound:realBounds iv719 (-520838821965320409/1000000000000000000:ℝ) (-52083882196530479/100000000000000000:ℝ):=by
  unfold iv719
  exact realBounds_mul iv713_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv720:ℝ:=iv718+iv719
theorem iv720_bound:realBounds iv720 (-99104998695139293/200000000000000000:ℝ) (-49552499347567333/100000000000000000:ℝ):=by
  unfold iv720
  exact realBounds_add iv718_bound iv719_bound (by norm_num) (by norm_num)

noncomputable def iv721:ℝ:=iv705+iv717
theorem iv721_bound:realBounds iv721 (150009309322583/12500000000000000:ℝ) (6000372372960009/500000000000000000:ℝ):=by
  unfold iv721
  exact realBounds_add iv705_bound iv717_bound (by norm_num) (by norm_num)

noncomputable def iv722:ℝ:=iv706+iv720
theorem iv722_bound:realBounds iv722 (-205491379065374597/62500000000000000:ℝ) (-3287862065045878931/1000000000000000000:ℝ):=by
  unfold iv722
  exact realBounds_add iv706_bound iv720_bound (by norm_num) (by norm_num)

noncomputable def iv723:ℝ:=iv78*iv117
theorem iv723_bound:realBounds iv723 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv723
  exact realBounds_mul iv78_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv724:ℝ:=iv98*iv120
theorem iv724_bound:realBounds iv724 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv724
  exact realBounds_mul iv98_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv725:ℝ:=-iv724
theorem iv725_bound:realBounds iv725 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv725
  exact realBounds_neg iv724_bound (by norm_num) (by norm_num)

noncomputable def iv726:ℝ:=iv723+iv725
theorem iv726_bound:realBounds iv726 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv726
  exact realBounds_add iv723_bound iv725_bound (by norm_num) (by norm_num)

noncomputable def iv727:ℝ:=iv78*iv120
theorem iv727_bound:realBounds iv727 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv727
  exact realBounds_mul iv78_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv728:ℝ:=iv98*iv117
theorem iv728_bound:realBounds iv728 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv728
  exact realBounds_mul iv98_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv729:ℝ:=iv727+iv728
theorem iv729_bound:realBounds iv729 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv729
  exact realBounds_add iv727_bound iv728_bound (by norm_num) (by norm_num)

noncomputable def iv730:ℝ:=iv726*iv194
theorem iv730_bound:realBounds iv730 (-282487125421497301/1000000000000000000:ℝ) (-282487125421483691/1000000000000000000:ℝ):=by
  unfold iv730
  exact realBounds_mul iv726_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv731:ℝ:=iv729*iv197
theorem iv731_bound:realBounds iv731 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv731
  exact realBounds_mul iv729_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv732:ℝ:=-iv731
theorem iv732_bound:realBounds iv732 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv732
  exact realBounds_neg iv731_bound (by norm_num) (by norm_num)

noncomputable def iv733:ℝ:=iv730+iv732
theorem iv733_bound:realBounds iv733 (-997983356211358417/1000000000000000000:ℝ) (-997983356211323367/1000000000000000000:ℝ):=by
  unfold iv733
  exact realBounds_add iv730_bound iv732_bound (by norm_num) (by norm_num)

noncomputable def iv734:ℝ:=iv726*iv197
theorem iv734_bound:realBounds iv734 (209478350902695293/500000000000000000:ℝ) (418956701805405491/1000000000000000000:ℝ):=by
  unfold iv734
  exact realBounds_mul iv726_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv735:ℝ:=iv729*iv194
theorem iv735_bound:realBounds iv735 (-48243284476595593/100000000000000000:ℝ) (-241216422382967697/500000000000000000:ℝ):=by
  unfold iv735
  exact realBounds_mul iv729_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv736:ℝ:=iv734+iv735
theorem iv736_bound:realBounds iv736 (-1983629467517667/31250000000000000:ℝ) (-63476142960529903/1000000000000000000:ℝ):=by
  unfold iv736
  exact realBounds_add iv734_bound iv735_bound (by norm_num) (by norm_num)

noncomputable def iv737:ℝ:=iv721+iv733
theorem iv737_bound:realBounds iv737 (-985982611465551777/1000000000000000000:ℝ) (-985982611465403349/1000000000000000000:ℝ):=by
  unfold iv737
  exact realBounds_add iv721_bound iv733_bound (by norm_num) (by norm_num)

noncomputable def iv738:ℝ:=iv722+iv736
theorem iv738_bound:realBounds iv738 (-209458638000409931/62500000000000000:ℝ) (-1675669104003204417/500000000000000000:ℝ):=by
  unfold iv738
  exact realBounds_add iv722_bound iv736_bound (by norm_num) (by norm_num)

noncomputable def iv739:ℝ:=(-1:ℝ)*iv78
theorem iv739_bound:realBounds iv739 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv739
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv740:ℝ:=(-1:ℝ)*iv98
theorem iv740_bound:realBounds iv740 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv740
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv741:ℝ:=iv739*iv124
theorem iv741_bound:realBounds iv741 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv741
  exact realBounds_mul iv739_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv742:ℝ:=iv740*iv127
theorem iv742_bound:realBounds iv742 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv742
  exact realBounds_mul iv740_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv743:ℝ:=-iv742
theorem iv743_bound:realBounds iv743 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv743
  exact realBounds_neg iv742_bound (by norm_num) (by norm_num)

noncomputable def iv744:ℝ:=iv741+iv743
theorem iv744_bound:realBounds iv744 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv744
  exact realBounds_add iv741_bound iv743_bound (by norm_num) (by norm_num)

noncomputable def iv745:ℝ:=iv739*iv127
theorem iv745_bound:realBounds iv745 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv745
  exact realBounds_mul iv739_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv746:ℝ:=iv740*iv124
theorem iv746_bound:realBounds iv746 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv746
  exact realBounds_mul iv740_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv747:ℝ:=iv745+iv746
theorem iv747_bound:realBounds iv747 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv747
  exact realBounds_add iv745_bound iv746_bound (by norm_num) (by norm_num)

noncomputable def iv748:ℝ:=iv744*iv173
theorem iv748_bound:realBounds iv748 (130157813625241499/250000000000000000:ℝ) (104126250900196567/200000000000000000:ℝ):=by
  unfold iv748
  exact realBounds_mul iv744_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv749:ℝ:=iv747*iv176
theorem iv749_bound:realBounds iv749 (3494002707571921/100000000000000000:ℝ) (8735006768932159/250000000000000000:ℝ):=by
  unfold iv749
  exact realBounds_mul iv747_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv750:ℝ:=-iv749
theorem iv750_bound:realBounds iv750 (-8735006768932159/250000000000000000:ℝ) (-3494002707571921/100000000000000000:ℝ):=by
  unfold iv750
  exact realBounds_neg iv749_bound (by norm_num) (by norm_num)

noncomputable def iv751:ℝ:=iv748+iv750
theorem iv751_bound:realBounds iv751 (6071140342815467/12500000000000000:ℝ) (3885529819402109/8000000000000000:ℝ):=by
  unfold iv751
  exact realBounds_add iv748_bound iv750_bound (by norm_num) (by norm_num)

noncomputable def iv752:ℝ:=iv744*iv176
theorem iv752_bound:realBounds iv752 (852799677402772507/1000000000000000000:ℝ) (852799677402792107/1000000000000000000:ℝ):=by
  unfold iv752
  exact realBounds_mul iv744_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv753:ℝ:=iv747*iv173
theorem iv753_bound:realBounds iv753 (21330765724642699/1000000000000000000:ℝ) (21330765724648653/1000000000000000000:ℝ):=by
  unfold iv753
  exact realBounds_mul iv747_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv754:ℝ:=iv752+iv753
theorem iv754_bound:realBounds iv754 (437065221563707603/500000000000000000:ℝ) (21853261078186019/25000000000000000:ℝ):=by
  unfold iv754
  exact realBounds_add iv752_bound iv753_bound (by norm_num) (by norm_num)

noncomputable def iv755:ℝ:=iv737+iv751
theorem iv755_bound:realBounds iv755 (-500291384040314417/1000000000000000000:ℝ) (-125072846010034931/250000000000000000:ℝ):=by
  unfold iv755
  exact realBounds_add iv737_bound iv751_bound (by norm_num) (by norm_num)

noncomputable def iv756:ℝ:=iv738+iv754
theorem iv756_bound:realBounds iv756 (-247720776487914369/100000000000000000:ℝ) (-1238603882439484037/500000000000000000:ℝ):=by
  unfold iv756
  exact realBounds_add iv738_bound iv754_bound (by norm_num) (by norm_num)

noncomputable def iv757:ℝ:=-iv656
theorem iv757_bound:realBounds iv757 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv757
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv758:ℝ:=iv755*iv655
theorem iv758_bound:realBounds iv758 (2323859961008032163/500000000000000000:ℝ) (4647719922018066877/1000000000000000000:ℝ):=by
  unfold iv758
  exact realBounds_mul iv755_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv759:ℝ:=iv756*iv757
theorem iv759_bound:realBounds iv759 (-94153/100000000000000000:ℝ) (94153/100000000000000000:ℝ):=by
  unfold iv759
  exact realBounds_mul iv756_bound iv757_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv760:ℝ:=-iv759
theorem iv760_bound:realBounds iv760 (-94153/100000000000000000:ℝ) (94153/100000000000000000:ℝ):=by
  unfold iv760
  exact realBounds_neg iv759_bound (by norm_num) (by norm_num)

noncomputable def iv761:ℝ:=iv758+iv760
theorem iv761_bound:realBounds iv761 (1161929980503780699/250000000000000000:ℝ) (4647719922019008407/1000000000000000000:ℝ):=by
  unfold iv761
  exact realBounds_add iv758_bound iv760_bound (by norm_num) (by norm_num)

noncomputable def iv762:ℝ:=iv755*iv757
theorem iv762_bound:realBounds iv762 (-3803/20000000000000000:ℝ) (3803/20000000000000000:ℝ):=by
  unfold iv762
  exact realBounds_mul iv755_bound iv757_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv763:ℝ:=iv756*iv655
theorem iv763_bound:realBounds iv763 (11506662164380906091/500000000000000000:ℝ) (23013324328765323499/1000000000000000000:ℝ):=by
  unfold iv763
  exact realBounds_mul iv756_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv764:ℝ:=iv762+iv763
theorem iv764_bound:realBounds iv764 (1438332770547601377/62500000000000000:ℝ) (23013324328765513649/1000000000000000000:ℝ):=by
  unfold iv764
  exact realBounds_add iv762_bound iv763_bound (by norm_num) (by norm_num)

noncomputable def iv765:ℝ:=iv655*iv655
theorem iv765_bound:realBounds iv765 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv765
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv766:ℝ:=iv656*iv656
theorem iv766_bound:realBounds iv766 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv766
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv767:ℝ:=iv765+iv766
theorem iv767_bound:realBounds iv767 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv767
  exact realBounds_add iv765_bound iv766_bound (by norm_num) (by norm_num)

noncomputable def iv768:ℝ:=1/iv767
theorem iv768_bound:realBounds iv768 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv768
  exact realBounds_inv iv767_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv769:ℝ:=iv761*iv768
theorem iv769_bound:realBounds iv769 (53852528367530549/1000000000000000000:ℝ) (17232809077627/320000000000000:ℝ):=by
  unfold iv769
  exact realBounds_mul iv761_bound iv768_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv770:ℝ:=iv655*iv655
theorem iv770_bound:realBounds iv770 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv770
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv771:ℝ:=iv656*iv656
theorem iv771_bound:realBounds iv771 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv771
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv772:ℝ:=iv770+iv771
theorem iv772_bound:realBounds iv772 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv772
  exact realBounds_add iv770_bound iv771_bound (by norm_num) (by norm_num)

noncomputable def iv773:ℝ:=1/iv772
theorem iv773_bound:realBounds iv773 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv773
  exact realBounds_inv iv772_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv774:ℝ:=iv764*iv773
theorem iv774_bound:realBounds iv774 (53330481269984911/200000000000000000:ℝ) (53330481270002647/200000000000000000:ℝ):=by
  unfold iv774
  exact realBounds_mul iv764_bound iv773_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv775:ℝ:=iv124*iv215
theorem iv775_bound:realBounds iv775 (-61166350745708993/250000000000000000:ℝ) (-244665402982827539/1000000000000000000:ℝ):=by
  unfold iv775
  exact realBounds_mul iv124_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv776:ℝ:=iv127*iv218
theorem iv776_bound:realBounds iv776 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv776
  exact realBounds_mul iv127_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv777:ℝ:=-iv776
theorem iv777_bound:realBounds iv777 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv777
  exact realBounds_neg iv776_bound (by norm_num) (by norm_num)

noncomputable def iv778:ℝ:=iv775+iv777
theorem iv778_bound:realBounds iv778 (-39929630705900807/40000000000000000:ℝ) (-249560191911874153/250000000000000000:ℝ):=by
  unfold iv778
  exact realBounds_add iv775_bound iv777_bound (by norm_num) (by norm_num)

noncomputable def iv779:ℝ:=iv124*iv218
theorem iv779_bound:realBounds iv779 (400764600533576923/1000000000000000000:ℝ) (80152920106717397/200000000000000000:ℝ):=by
  unfold iv779
  exact realBounds_mul iv124_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv780:ℝ:=iv127*iv215
theorem iv780_bound:realBounds iv780 (-115013788660564761/250000000000000000:ℝ) (-460055154642245501/1000000000000000000:ℝ):=by
  unfold iv780
  exact realBounds_mul iv127_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv781:ℝ:=iv779+iv780
theorem iv781_bound:realBounds iv781 (-59290554108682121/1000000000000000000:ℝ) (-14822638527164629/250000000000000000:ℝ):=by
  unfold iv781
  exact realBounds_add iv779_bound iv780_bound (by norm_num) (by norm_num)

noncomputable def iv782:ℝ:=(-1:ℝ)*iv131
theorem iv782_bound:realBounds iv782 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv782
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv783:ℝ:=(-1:ℝ)*iv134
theorem iv783_bound:realBounds iv783 (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=by
  unfold iv783
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv784:ℝ:=iv782*iv194
theorem iv784_bound:realBounds iv784 (-273574119711680813/1000000000000000000:ℝ) (-34196764963958681/125000000000000000:ℝ):=by
  unfold iv784
  exact realBounds_mul iv782_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv785:ℝ:=iv783*iv197
theorem iv785_bound:realBounds iv785 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv785
  exact realBounds_mul iv783_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv786:ℝ:=-iv785
theorem iv786_bound:realBounds iv786 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv786
  exact realBounds_neg iv785_bound (by norm_num) (by norm_num)

noncomputable def iv787:ℝ:=iv784+iv786
theorem iv787_bound:realBounds iv787 (-996648385883111143/1000000000000000000:ℝ) (-996648385883080699/1000000000000000000:ℝ):=by
  unfold iv787
  exact realBounds_add iv784_bound iv786_bound (by norm_num) (by norm_num)

noncomputable def iv788:ℝ:=iv782*iv197
theorem iv788_bound:realBounds iv788 (101434455395712503/250000000000000000:ℝ) (81147564316572351/200000000000000000:ℝ):=by
  unfold iv788
  exact realBounds_mul iv782_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv789:ℝ:=iv783*iv194
theorem iv789_bound:realBounds iv789 (-243771217928743199/500000000000000000:ℝ) (-48754243585746739/100000000000000000:ℝ):=by
  unfold iv789
  exact realBounds_mul iv783_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv790:ℝ:=iv788+iv789
theorem iv790_bound:realBounds iv790 (-40902307137318193/500000000000000000:ℝ) (-16360922854921127/200000000000000000:ℝ):=by
  unfold iv790
  exact realBounds_add iv788_bound iv789_bound (by norm_num) (by norm_num)

noncomputable def iv791:ℝ:=iv778+iv787
theorem iv791_bound:realBounds iv791 (-997444576765315659/500000000000000000:ℝ) (-1994889153530577311/1000000000000000000:ℝ):=by
  unfold iv791
  exact realBounds_add iv778_bound iv787_bound (by norm_num) (by norm_num)

noncomputable def iv792:ℝ:=iv781+iv790
theorem iv792_bound:realBounds iv792 (-141095168383318507/1000000000000000000:ℝ) (-141095168383264151/1000000000000000000:ℝ):=by
  unfold iv792
  exact realBounds_add iv781_bound iv790_bound (by norm_num) (by norm_num)

noncomputable def iv793:ℝ:=(-1:ℝ)*iv117
theorem iv793_bound:realBounds iv793 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv793
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv794:ℝ:=(-1:ℝ)*iv120
theorem iv794_bound:realBounds iv794 (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=by
  unfold iv794
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv795:ℝ:=iv793*iv215
theorem iv795_bound:realBounds iv795 (-50997201504585221/200000000000000000:ℝ) (-254986007522918717/1000000000000000000:ℝ):=by
  unfold iv795
  exact realBounds_mul iv793_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv796:ℝ:=iv794*iv218
theorem iv796_bound:realBounds iv796 (-744338619489820533/1000000000000000000:ℝ) (-372169309744903917/500000000000000000:ℝ):=by
  unfold iv796
  exact realBounds_mul iv794_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv797:ℝ:=-iv796
theorem iv797_bound:realBounds iv797 (372169309744903917/500000000000000000:ℝ) (744338619489820533/1000000000000000000:ℝ):=by
  unfold iv797
  exact realBounds_neg iv796_bound (by norm_num) (by norm_num)

noncomputable def iv798:ℝ:=iv795+iv797
theorem iv798_bound:realBounds iv798 (489352611966881729/1000000000000000000:ℝ) (61169076495862727/125000000000000000:ℝ):=by
  unfold iv798
  exact realBounds_add iv795_bound iv797_bound (by norm_num) (by norm_num)

noncomputable def iv799:ℝ:=iv793*iv218
theorem iv799_bound:realBounds iv799 (83533972683294809/200000000000000000:ℝ) (417669863416482237/1000000000000000000:ℝ):=by
  unfold iv799
  exact realBounds_mul iv793_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
