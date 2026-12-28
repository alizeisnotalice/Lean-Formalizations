module
public import R533.ActualSecondIntervalData05

@[expose] public section
namespace R533.Actual
noncomputable def iv600:ℝ:=iv592*iv197
theorem iv600_bound:realBounds iv600 (165687359162389811/200000000000000000:ℝ) (828436795811975821/1000000000000000000:ℝ):=by
  unfold iv600
  exact realBounds_mul iv592_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv601:ℝ:=iv595*iv194
theorem iv601_bound:realBounds iv601 (11442873890580967/500000000000000000:ℝ) (2288574778116861/100000000000000000:ℝ):=by
  unfold iv601
  exact realBounds_mul iv595_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv602:ℝ:=iv600+iv601
theorem iv602_bound:realBounds iv602 (851322543593110989/1000000000000000000:ℝ) (851322543593144431/1000000000000000000:ℝ):=by
  unfold iv602
  exact realBounds_add iv600_bound iv601_bound (by norm_num) (by norm_num)

noncomputable def iv603:ℝ:=iv587+iv599
theorem iv603_bound:realBounds iv603 (-6508202834585390511/1000000000000000000:ℝ) (-1627050708646185073/250000000000000000:ℝ):=by
  unfold iv603
  exact realBounds_add iv587_bound iv599_bound (by norm_num) (by norm_num)

noncomputable def iv604:ℝ:=iv588+iv602
theorem iv604_bound:realBounds iv604 (21637249016475811/25000000000000000:ℝ) (865489960659684129/1000000000000000000:ℝ):=by
  unfold iv604
  exact realBounds_add iv588_bound iv602_bound (by norm_num) (by norm_num)

noncomputable def iv605:ℝ:=(-1:ℝ)*iv78
theorem iv605_bound:realBounds iv605 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv605
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv606:ℝ:=(-1:ℝ)*iv88
theorem iv606_bound:realBounds iv606 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv606
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv607:ℝ:=iv605*iv124
theorem iv607_bound:realBounds iv607 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv607
  exact realBounds_mul iv605_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv608:ℝ:=iv606*iv127
theorem iv608_bound:realBounds iv608 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv608
  exact realBounds_mul iv606_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv609:ℝ:=-iv608
theorem iv609_bound:realBounds iv609 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv609
  exact realBounds_neg iv608_bound (by norm_num) (by norm_num)

noncomputable def iv610:ℝ:=iv607+iv609
theorem iv610_bound:realBounds iv610 (65580333224093569/125000000000000000:ℝ) (524642665792759071/1000000000000000000:ℝ):=by
  unfold iv610
  exact realBounds_add iv607_bound iv609_bound (by norm_num) (by norm_num)

noncomputable def iv611:ℝ:=iv605*iv127
theorem iv611_bound:realBounds iv611 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv611
  exact realBounds_mul iv605_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv612:ℝ:=iv606*iv124
theorem iv612_bound:realBounds iv612 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv612
  exact realBounds_mul iv606_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv613:ℝ:=iv611+iv612
theorem iv613_bound:realBounds iv613 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv613
  exact realBounds_add iv611_bound iv612_bound (by norm_num) (by norm_num)

noncomputable def iv614:ℝ:=iv610*iv152
theorem iv614_bound:realBounds iv614 (-18331445969061499/62500000000000000:ℝ) (-146651567752484009/500000000000000000:ℝ):=by
  unfold iv614
  exact realBounds_mul iv610_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv615:ℝ:=iv613*iv155
theorem iv615_bound:realBounds iv615 (141171721926035343/200000000000000000:ℝ) (705858609630200823/1000000000000000000:ℝ):=by
  unfold iv615
  exact realBounds_mul iv613_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv616:ℝ:=-iv615
theorem iv616_bound:realBounds iv616 (-705858609630200823/1000000000000000000:ℝ) (-141171721926035343/200000000000000000:ℝ):=by
  unfold iv616
  exact realBounds_neg iv615_bound (by norm_num) (by norm_num)

noncomputable def iv617:ℝ:=iv614+iv616
theorem iv617_bound:realBounds iv617 (-999161745135184807/1000000000000000000:ℝ) (-999161745135144733/1000000000000000000:ℝ):=by
  unfold iv617
  exact realBounds_add iv614_bound iv616_bound (by norm_num) (by norm_num)

noncomputable def iv618:ℝ:=iv610*iv155
theorem iv618_bound:realBounds iv618 (-217498964062524199/500000000000000000:ℝ) (-434997928125030201/1000000000000000000:ℝ):=by
  unfold iv618
  exact realBounds_mul iv610_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv619:ℝ:=iv613*iv152
theorem iv619_bound:realBounds iv619 (59491818823158237/125000000000000000:ℝ) (118983637646322037/250000000000000000:ℝ):=by
  unfold iv619
  exact realBounds_mul iv613_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv620:ℝ:=iv618+iv619
theorem iv620_bound:realBounds iv620 (20468311230108749/500000000000000000:ℝ) (40936622460257947/1000000000000000000:ℝ):=by
  unfold iv620
  exact realBounds_add iv618_bound iv619_bound (by norm_num) (by norm_num)

noncomputable def iv621:ℝ:=iv603+iv617
theorem iv621_bound:realBounds iv621 (-3753682289860287659/500000000000000000:ℝ) (-300294583188795401/40000000000000000:ℝ):=by
  unfold iv621
  exact realBounds_add iv603_bound iv617_bound (by norm_num) (by norm_num)

noncomputable def iv622:ℝ:=iv604+iv620
theorem iv622_bound:realBounds iv622 (453213291559624969/500000000000000000:ℝ) (226606645779985519/250000000000000000:ℝ):=by
  unfold iv622
  exact realBounds_add iv604_bound iv620_bound (by norm_num) (by norm_num)

noncomputable def iv623:ℝ:=(-1:ℝ)*iv74
theorem iv623_bound:realBounds iv623 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv623
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv624:ℝ:=(-1:ℝ)*iv93
theorem iv624_bound:realBounds iv624 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv624
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv625:ℝ:=iv623*iv110
theorem iv625_bound:realBounds iv625 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv625
  exact realBounds_mul iv623_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv626:ℝ:=iv624*iv113
theorem iv626_bound:realBounds iv626 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv626
  exact realBounds_mul iv624_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv627:ℝ:=-iv626
theorem iv627_bound:realBounds iv627 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv627
  exact realBounds_neg iv626_bound (by norm_num) (by norm_num)

noncomputable def iv628:ℝ:=iv625+iv627
theorem iv628_bound:realBounds iv628 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv628
  exact realBounds_add iv625_bound iv627_bound (by norm_num) (by norm_num)

noncomputable def iv629:ℝ:=iv623*iv113
theorem iv629_bound:realBounds iv629 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv629
  exact realBounds_mul iv623_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv630:ℝ:=iv624*iv110
theorem iv630_bound:realBounds iv630 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv630
  exact realBounds_mul iv624_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv631:ℝ:=iv629+iv630
theorem iv631_bound:realBounds iv631 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv631
  exact realBounds_add iv629_bound iv630_bound (by norm_num) (by norm_num)

noncomputable def iv632:ℝ:=iv628*iv173
theorem iv632_bound:realBounds iv632 (-223326898090542411/500000000000000000:ℝ) (-446653796181068867/1000000000000000000:ℝ):=by
  unfold iv632
  exact realBounds_mul iv628_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv633:ℝ:=iv631*iv176
theorem iv633_bound:realBounds iv633 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv633
  exact realBounds_mul iv631_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv634:ℝ:=-iv633
theorem iv634_bound:realBounds iv634 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv634
  exact realBounds_neg iv633_bound (by norm_num) (by norm_num)

noncomputable def iv635:ℝ:=iv632+iv634
theorem iv635_bound:realBounds iv635 (-443107880232357961/500000000000000000:ℝ) (-55388485029042781/62500000000000000:ℝ):=by
  unfold iv635
  exact realBounds_add iv632_bound iv634_bound (by norm_num) (by norm_num)

noncomputable def iv636:ℝ:=iv628*iv176
theorem iv636_bound:realBounds iv636 (-146324758646714141/200000000000000000:ℝ) (-731623793233551419/1000000000000000000:ℝ):=by
  unfold iv636
  exact realBounds_mul iv628_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv637:ℝ:=iv631*iv173
theorem iv637_bound:realBounds iv637 (134175529705203667/500000000000000000:ℝ) (268351059410419291/1000000000000000000:ℝ):=by
  unfold iv637
  exact realBounds_mul iv631_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv638:ℝ:=iv636+iv637
theorem iv638_bound:realBounds iv638 (-463272733823163371/1000000000000000000:ℝ) (-14477272931972879/31250000000000000:ℝ):=by
  unfold iv638
  exact realBounds_add iv636_bound iv637_bound (by norm_num) (by norm_num)

noncomputable def iv639:ℝ:=iv621+iv635
theorem iv639_bound:realBounds iv639 (-209839508504632281/25000000000000000:ℝ) (-8393580340184569521/1000000000000000000:ℝ):=by
  unfold iv639
  exact realBounds_add iv621_bound iv635_bound (by norm_num) (by norm_num)

noncomputable def iv640:ℝ:=iv622+iv638
theorem iv640_bound:realBounds iv640 (443153849296086567/1000000000000000000:ℝ) (110788462324202487/250000000000000000:ℝ):=by
  unfold iv640
  exact realBounds_add iv622_bound iv638_bound (by norm_num) (by norm_num)

noncomputable def iv641:ℝ:=iv74*iv117
theorem iv641_bound:realBounds iv641 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv641
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv642:ℝ:=iv93*iv120
theorem iv642_bound:realBounds iv642 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv642
  exact realBounds_mul iv93_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv643:ℝ:=-iv642
theorem iv643_bound:realBounds iv643 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv643
  exact realBounds_neg iv642_bound (by norm_num) (by norm_num)

noncomputable def iv644:ℝ:=iv641+iv643
theorem iv644_bound:realBounds iv644 (173718735989059639/200000000000000000:ℝ) (86859367994530663/100000000000000000:ℝ):=by
  unfold iv644
  exact realBounds_add iv641_bound iv643_bound (by norm_num) (by norm_num)

noncomputable def iv645:ℝ:=iv74*iv120
theorem iv645_bound:realBounds iv645 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv645
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv646:ℝ:=iv93*iv117
theorem iv646_bound:realBounds iv646 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv646
  exact realBounds_mul iv93_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv647:ℝ:=iv645+iv646
theorem iv647_bound:realBounds iv647 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv647
  exact realBounds_add iv645_bound iv646_bound (by norm_num) (by norm_num)

noncomputable def iv648:ℝ:=iv644*iv152
theorem iv648_bound:realBounds iv648 (-121397508446446619/250000000000000000:ℝ) (-97118006757153013/200000000000000000:ℝ):=by
  unfold iv648
  exact realBounds_mul iv644_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv649:ℝ:=iv647*iv155
theorem iv649_bound:realBounds iv649 (51356942436807233/125000000000000000:ℝ) (102713884873618397/250000000000000000:ℝ):=by
  unfold iv649
  exact realBounds_mul iv647_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv650:ℝ:=-iv649
theorem iv650_bound:realBounds iv650 (-102713884873618397/250000000000000000:ℝ) (-51356942436807233/125000000000000000:ℝ):=by
  unfold iv650
  exact realBounds_neg iv649_bound (by norm_num) (by norm_num)

noncomputable def iv651:ℝ:=iv648+iv650
theorem iv651_bound:realBounds iv651 (-28013924165008127/31250000000000000:ℝ) (-896445573280222929/1000000000000000000:ℝ):=by
  unfold iv651
  exact realBounds_add iv648_bound iv650_bound (by norm_num) (by norm_num)

noncomputable def iv652:ℝ:=iv644*iv155
theorem iv652_bound:realBounds iv652 (-720178658340323163/1000000000000000000:ℝ) (-720178658340300483/1000000000000000000:ℝ):=by
  unfold iv652
  exact realBounds_mul iv644_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv653:ℝ:=iv647*iv152
theorem iv653_bound:realBounds iv653 (277024809043856519/1000000000000000000:ℝ) (69256202260967653/250000000000000000:ℝ):=by
  unfold iv653
  exact realBounds_mul iv647_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv654:ℝ:=iv652+iv653
theorem iv654_bound:realBounds iv654 (-110788462324116661/250000000000000000:ℝ) (-443153849296429871/1000000000000000000:ℝ):=by
  unfold iv654
  exact realBounds_add iv652_bound iv653_bound (by norm_num) (by norm_num)

noncomputable def iv655:ℝ:=iv639+iv651
theorem iv655_bound:realBounds iv655 (-1161253239183193913/125000000000000000:ℝ) (-185800518269295849/20000000000000000:ℝ):=by
  unfold iv655
  exact realBounds_add iv639_bound iv651_bound (by norm_num) (by norm_num)

noncomputable def iv656:ℝ:=iv640+iv654
theorem iv656_bound:realBounds iv656 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv656
  exact realBounds_add iv640_bound iv654_bound (by norm_num) (by norm_num)

noncomputable def iv657:ℝ:=iv78*iv124
theorem iv657_bound:realBounds iv657 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv657
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv658:ℝ:=iv88*iv127
theorem iv658_bound:realBounds iv658 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv658
  exact realBounds_mul iv88_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv659:ℝ:=-iv658
theorem iv659_bound:realBounds iv659 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv659
  exact realBounds_neg iv658_bound (by norm_num) (by norm_num)

noncomputable def iv660:ℝ:=iv657+iv659
theorem iv660_bound:realBounds iv660 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv660
  exact realBounds_add iv657_bound iv659_bound (by norm_num) (by norm_num)

noncomputable def iv661:ℝ:=iv78*iv127
theorem iv661_bound:realBounds iv661 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv661
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv662:ℝ:=iv88*iv124
theorem iv662_bound:realBounds iv662 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv662
  exact realBounds_mul iv88_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv663:ℝ:=iv661+iv662
theorem iv663_bound:realBounds iv663 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv663
  exact realBounds_add iv661_bound iv662_bound (by norm_num) (by norm_num)

noncomputable def iv664:ℝ:=iv660*iv215
theorem iv664_bound:realBounds iv664 (136687263391704689/500000000000000000:ℝ) (273374526783420823/1000000000000000000:ℝ):=by
  unfold iv664
  exact realBounds_mul iv660_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv665:ℝ:=iv663*iv218
theorem iv665_bound:realBounds iv665 (726616680509233667/1000000000000000000:ℝ) (726616680509251707/1000000000000000000:ℝ):=by
  unfold iv665
  exact realBounds_mul iv663_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv666:ℝ:=-iv665
theorem iv666_bound:realBounds iv666 (-726616680509251707/1000000000000000000:ℝ) (-726616680509233667/1000000000000000000:ℝ):=by
  unfold iv666
  exact realBounds_neg iv665_bound (by norm_num) (by norm_num)

noncomputable def iv667:ℝ:=iv664+iv666
theorem iv667_bound:realBounds iv667 (-453242153725842329/1000000000000000000:ℝ) (-113310538431453211/250000000000000000:ℝ):=by
  unfold iv667
  exact realBounds_add iv664_bound iv666_bound (by norm_num) (by norm_num)

noncomputable def iv668:ℝ:=iv660*iv218
theorem iv668_bound:realBounds iv668 (-447790458670210557/1000000000000000000:ℝ) (-447790458670196001/1000000000000000000:ℝ):=by
  unfold iv668
  exact realBounds_mul iv660_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv669:ℝ:=iv663*iv215
theorem iv669_bound:realBounds iv669 (-27724810698435733/62500000000000000:ℝ) (-443596971174956563/1000000000000000000:ℝ):=by
  unfold iv669
  exact realBounds_mul iv663_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv670:ℝ:=iv668+iv669
theorem iv670_bound:realBounds iv670 (-178277485969036457/200000000000000000:ℝ) (-222846857461288141/250000000000000000:ℝ):=by
  unfold iv670
  exact realBounds_add iv668_bound iv669_bound (by norm_num) (by norm_num)

noncomputable def iv671:ℝ:=(-1:ℝ)*iv78
theorem iv671_bound:realBounds iv671 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv671
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv672:ℝ:=(-1:ℝ)*iv88
theorem iv672_bound:realBounds iv672 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv672
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv673:ℝ:=iv671*iv131
theorem iv673_bound:realBounds iv673 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv673
  exact realBounds_mul iv671_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv674:ℝ:=iv672*iv134
theorem iv674_bound:realBounds iv674 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv674
  exact realBounds_mul iv672_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv675:ℝ:=-iv674
theorem iv675_bound:realBounds iv675 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv675
  exact realBounds_neg iv674_bound (by norm_num) (by norm_num)

noncomputable def iv676:ℝ:=iv673+iv675
theorem iv676_bound:realBounds iv676 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv676
  exact realBounds_add iv673_bound iv675_bound (by norm_num) (by norm_num)

noncomputable def iv677:ℝ:=iv671*iv134
theorem iv677_bound:realBounds iv677 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv677
  exact realBounds_mul iv671_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv678:ℝ:=iv672*iv131
theorem iv678_bound:realBounds iv678 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv678
  exact realBounds_mul iv672_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv679:ℝ:=iv677+iv678
theorem iv679_bound:realBounds iv679 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv679
  exact realBounds_add iv677_bound iv678_bound (by norm_num) (by norm_num)

noncomputable def iv680:ℝ:=iv676*iv194
theorem iv680_bound:realBounds iv680 (282487125421483691/1000000000000000000:ℝ) (282487125421497301/1000000000000000000:ℝ):=by
  unfold iv680
  exact realBounds_mul iv676_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv681:ℝ:=iv679*iv197
theorem iv681_bound:realBounds iv681 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv681
  exact realBounds_mul iv679_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv682:ℝ:=-iv681
theorem iv682_bound:realBounds iv682 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv682
  exact realBounds_neg iv681_bound (by norm_num) (by norm_num)

noncomputable def iv683:ℝ:=iv680+iv682
theorem iv683_bound:realBounds iv683 (-17320364214735097/40000000000000000:ℝ) (-3464072842946739/8000000000000000:ℝ):=by
  unfold iv683
  exact realBounds_add iv680_bound iv682_bound (by norm_num) (by norm_num)

noncomputable def iv684:ℝ:=iv676*iv197
theorem iv684_bound:realBounds iv684 (-418956701805405491/1000000000000000000:ℝ) (-209478350902695293/500000000000000000:ℝ):=by
  unfold iv684
  exact realBounds_mul iv676_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv685:ℝ:=iv679*iv194
theorem iv685_bound:realBounds iv685 (-48243284476595593/100000000000000000:ℝ) (-241216422382967697/500000000000000000:ℝ):=by
  unfold iv685
  exact realBounds_mul iv679_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv686:ℝ:=iv684+iv685
theorem iv686_bound:realBounds iv686 (-901389546571361421/1000000000000000000:ℝ) (-45069477328566299/50000000000000000:ℝ):=by
  unfold iv686
  exact realBounds_add iv684_bound iv685_bound (by norm_num) (by norm_num)

noncomputable def iv687:ℝ:=iv667+iv683
theorem iv687_bound:realBounds iv687 (-443125629547109877/500000000000000000:ℝ) (-886251259094155219/1000000000000000000:ℝ):=by
  unfold iv687
  exact realBounds_add iv667_bound iv683_bound (by norm_num) (by norm_num)

noncomputable def iv688:ℝ:=iv670+iv686
theorem iv688_bound:realBounds iv688 (-896388488208271853/500000000000000000:ℝ) (-112048561026029909/62500000000000000:ℝ):=by
  unfold iv688
  exact realBounds_add iv670_bound iv686_bound (by norm_num) (by norm_num)

noncomputable def iv689:ℝ:=(-1:ℝ)*iv74
theorem iv689_bound:realBounds iv689 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv689
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv690:ℝ:=(-1:ℝ)*iv93
theorem iv690_bound:realBounds iv690 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv690
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv691:ℝ:=iv689*iv117
theorem iv691_bound:realBounds iv691 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv691
  exact realBounds_mul iv689_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv692:ℝ:=iv690*iv120
theorem iv692_bound:realBounds iv692 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv692
  exact realBounds_mul iv690_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv693:ℝ:=-iv692
theorem iv693_bound:realBounds iv693 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv693
  exact realBounds_neg iv692_bound (by norm_num) (by norm_num)

noncomputable def iv694:ℝ:=iv691+iv693
theorem iv694_bound:realBounds iv694 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv694
  exact realBounds_add iv691_bound iv693_bound (by norm_num) (by norm_num)

noncomputable def iv695:ℝ:=iv689*iv120
theorem iv695_bound:realBounds iv695 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv695
  exact realBounds_mul iv689_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv696:ℝ:=iv690*iv117
theorem iv696_bound:realBounds iv696 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv696
  exact realBounds_mul iv690_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv697:ℝ:=iv695+iv696
theorem iv697_bound:realBounds iv697 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv697
  exact realBounds_add iv695_bound iv696_bound (by norm_num) (by norm_num)

noncomputable def iv698:ℝ:=iv694*iv215
theorem iv698_bound:realBounds iv698 (113149102095666813/250000000000000000:ℝ) (452596408382681521/1000000000000000000:ℝ):=by
  unfold iv698
  exact realBounds_mul iv694_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv699:ℝ:=iv697*iv218
theorem iv699_bound:realBounds iv699 (422938084487919863/1000000000000000000:ℝ) (84587616897586421/200000000000000000:ℝ):=by
  unfold iv699
  exact realBounds_mul iv697_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
