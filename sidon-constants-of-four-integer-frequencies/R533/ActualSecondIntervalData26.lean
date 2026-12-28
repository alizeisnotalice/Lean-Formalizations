module
public import R533.ActualSecondIntervalData25

@[expose] public section
namespace R533.Actual
noncomputable def iv2600:ℝ:=iv2526*iv2098
theorem iv2600_bound:realBounds iv2600 (-9281909563708937/1000000000000000000:ℝ) (-4640954781827999/500000000000000000:ℝ):=by
  unfold iv2600
  exact realBounds_mul iv2526_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2601:ℝ:=iv2599+iv2600
theorem iv2601_bound:realBounds iv2601 (-66949209587441/500000000000000000:ℝ) (-133898418706621/1000000000000000000:ℝ):=by
  unfold iv2601
  exact realBounds_add iv2599_bound iv2600_bound (by norm_num) (by norm_num)

noncomputable def iv2602:ℝ:=iv2544*iv2102
theorem iv2602_bound:realBounds iv2602 (792114332410351/250000000000000000:ℝ) (1584228665026663/500000000000000000:ℝ):=by
  unfold iv2602
  exact realBounds_mul iv2544_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2603:ℝ:=iv2601+iv2602
theorem iv2603_bound:realBounds iv2603 (1517279455233261/500000000000000000:ℝ) (606911782269341/200000000000000000:ℝ):=by
  unfold iv2603
  exact realBounds_add iv2601_bound iv2602_bound (by norm_num) (by norm_num)

noncomputable def iv2604:ℝ:=iv2562*iv2106
theorem iv2604_bound:realBounds iv2604 (-447096557650123789/1000000000000000000:ℝ) (-447096557647291219/1000000000000000000:ℝ):=by
  unfold iv2604
  exact realBounds_mul iv2562_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2605:ℝ:=iv2603+iv2604
theorem iv2605_bound:realBounds iv2605 (-444061998739657267/1000000000000000000:ℝ) (-222030999367972257/500000000000000000:ℝ):=by
  unfold iv2605
  exact realBounds_add iv2603_bound iv2604_bound (by norm_num) (by norm_num)

noncomputable def ivRB2Im0:ℝ:=iv2598
theorem ivRB2Im0_bound:realBounds ivRB2Im0 (-13506520550462051/31250000000000000:ℝ) (-108052164402898721/250000000000000000:ℝ):=iv2598_bound

noncomputable def ivRB2Im1:ℝ:=iv2605
theorem ivRB2Im1_bound:realBounds ivRB2Im1 (-444061998739657267/1000000000000000000:ℝ) (-222030999367972257/500000000000000000:ℝ):=iv2605_bound

noncomputable def iv2608:ℝ:=iv2598*iv2598
theorem iv2608_bound:realBounds iv2608 (23350540464302107/125000000000000000:ℝ) (37360864743434999/200000000000000000:ℝ):=by
  unfold iv2608
  exact realBounds_mul iv2598_bound iv2598_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2609:ℝ:=iv2605*iv2605
theorem iv2609_bound:realBounds iv2609 (197191058721361987/1000000000000000000:ℝ) (197191058724659373/1000000000000000000:ℝ):=by
  unfold iv2609
  exact realBounds_mul iv2605_bound iv2605_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2610:ℝ:=iv2608+iv2609
theorem iv2610_bound:realBounds iv2610 (383995382435778843/1000000000000000000:ℝ) (2999963925326831/7812500000000000:ℝ):=by
  unfold iv2610
  exact realBounds_add iv2608_bound iv2609_bound (by norm_num) (by norm_num)

noncomputable def iv2611:ℝ:=iv2610*(10000:ℝ)
theorem iv2611_bound:realBounds iv2611 (383995382435778843/100000000000000:ℝ) (2999963925326831/781250000000:ℝ):=by
  unfold iv2611
  exact realBounds_mul iv2610_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB2Im_norm_bound_raw:iv2611 < (3969:ℝ):=realBounds_lt iv2611_bound (by norm_num)

noncomputable def iv2613:ℝ:=iv2503*iv2503
theorem iv2613_bound:realBounds iv2613 (266559503845842607/250000000000000000:ℝ) (1066238015395036537/1000000000000000000:ℝ):=by
  unfold iv2613
  exact realBounds_mul iv2503_bound iv2503_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2614:ℝ:=iv2508*iv2508
theorem iv2614_bound:realBounds iv2614 (456841797867277/250000000000000000:ℝ) (913683595817517/500000000000000000:ℝ):=by
  unfold iv2614
  exact realBounds_mul iv2508_bound iv2508_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2615:ℝ:=iv2613+iv2614
theorem iv2615_bound:realBounds iv2615 (66754086410927471/62500000000000000:ℝ) (1068065382586671571/1000000000000000000:ℝ):=by
  unfold iv2615
  exact realBounds_add iv2613_bound iv2614_bound (by norm_num) (by norm_num)

noncomputable def iv2616:ℝ:=Real.sqrt iv2615
theorem iv2616_bound:realBounds iv2616 (1033472487575184333/1000000000000000000:ℝ) (1033472487580908741/1000000000000000000:ℝ):=by
  unfold iv2616
  exact realBounds_sqrt iv2615_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2617:ℝ:=iv2092*iv2092
theorem iv2617_bound:realBounds iv2617 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2617
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2618:ℝ:=iv2094*iv2094
theorem iv2618_bound:realBounds iv2618 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2618
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2619:ℝ:=iv2617+iv2618
theorem iv2619_bound:realBounds iv2619 (20017/200000:ℝ) (20017/200000:ℝ):=by
  unfold iv2619
  exact realBounds_add iv2617_bound iv2618_bound (by norm_num) (by norm_num)

noncomputable def iv2620:ℝ:=iv2616*iv2619
theorem iv2620_bound:realBounds iv2620 (103435093918962323/1000000000000000000:ℝ) (25858773479883813/250000000000000000:ℝ):=by
  unfold iv2620
  exact realBounds_mul iv2616_bound iv2619_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2621:ℝ:=iv2521*iv2521
theorem iv2621_bound:realBounds iv2621 (22570038429719529/200000000000000000:ℝ) (902801537210007/8000000000000000:ℝ):=by
  unfold iv2621
  exact realBounds_mul iv2521_bound iv2521_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2622:ℝ:=iv2526*iv2526
theorem iv2622_bound:realBounds iv2622 (1758241737712014127/1000000000000000000:ℝ) (175824173773206969/100000000000000000:ℝ):=by
  unfold iv2622
  exact realBounds_mul iv2526_bound iv2526_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2623:ℝ:=iv2621+iv2622
theorem iv2623_bound:realBounds iv2623 (467772982465152943/250000000000000000:ℝ) (374218385976664113/200000000000000000:ℝ):=by
  unfold iv2623
  exact realBounds_add iv2621_bound iv2622_bound (by norm_num) (by norm_num)

noncomputable def iv2624:ℝ:=Real.sqrt iv2623
theorem iv2624_bound:realBounds iv2624 (683939311975231427/500000000000000000:ℝ) (1367878623958763589/1000000000000000000:ℝ):=by
  unfold iv2624
  exact realBounds_sqrt iv2623_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2625:ℝ:=iv2096*iv2096
theorem iv2625_bound:realBounds iv2625 (104329/1000000:ℝ) (104329/1000000:ℝ):=by
  unfold iv2625
  exact realBounds_mul iv2096_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2626:ℝ:=iv2098*iv2098
theorem iv2626_bound:realBounds iv2626 (49/1000000:ℝ) (49/1000000:ℝ):=by
  unfold iv2626
  exact realBounds_mul iv2098_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2627:ℝ:=iv2625+iv2626
theorem iv2627_bound:realBounds iv2627 (52189/500000:ℝ) (52189/500000:ℝ):=by
  unfold iv2627
  exact realBounds_add iv2625_bound iv2626_bound (by norm_num) (by norm_num)

noncomputable def iv2628:ℝ:=iv2624*iv2627
theorem iv2628_bound:realBounds iv2628 (142776435010701411/1000000000000000000:ℝ) (71388217505783913/500000000000000000:ℝ):=by
  unfold iv2628
  exact realBounds_mul iv2624_bound iv2627_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2629:ℝ:=iv2620+iv2628
theorem iv2629_bound:realBounds iv2629 (123105764464831867/500000000000000000:ℝ) (123105764465551539/500000000000000000:ℝ):=by
  unfold iv2629
  exact realBounds_add iv2620_bound iv2628_bound (by norm_num) (by norm_num)

noncomputable def iv2630:ℝ:=iv2539*iv2539
theorem iv2630_bound:realBounds iv2630 (1007053727871016113/1000000000000000000:ℝ) (251763431970509797/250000000000000000:ℝ):=by
  unfold iv2630
  exact realBounds_mul iv2539_bound iv2539_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2631:ℝ:=iv2544*iv2544
theorem iv2631_bound:realBounds iv2631 (193119456943643/1000000000000000000:ℝ) (193119456993857/1000000000000000000:ℝ):=by
  unfold iv2631
  exact realBounds_mul iv2544_bound iv2544_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2632:ℝ:=iv2630+iv2631
theorem iv2632_bound:realBounds iv2632 (251811711831989939/250000000000000000:ℝ) (201449369467806609/200000000000000000:ℝ):=by
  unfold iv2632
  exact realBounds_add iv2630_bound iv2631_bound (by norm_num) (by norm_num)

noncomputable def iv2633:ℝ:=Real.sqrt iv2632
theorem iv2633_bound:realBounds iv2633 (3136302758573717/3125000000000000:ℝ) (250904220687276533/250000000000000000:ℝ):=by
  unfold iv2633
  exact realBounds_sqrt iv2632_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2634:ℝ:=iv2100*iv2100
theorem iv2634_bound:realBounds iv2634 (14641/1000000:ℝ) (14641/1000000:ℝ):=by
  unfold iv2634
  exact realBounds_mul iv2100_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2635:ℝ:=iv2102*iv2102
theorem iv2635_bound:realBounds iv2635 (3249/62500:ℝ) (3249/62500:ℝ):=by
  unfold iv2635
  exact realBounds_mul iv2102_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2636:ℝ:=iv2634+iv2635
theorem iv2636_bound:realBounds iv2636 (533/8000:ℝ) (533/8000:ℝ):=by
  unfold iv2636
  exact realBounds_add iv2634_bound iv2635_bound (by norm_num) (by norm_num)

noncomputable def iv2637:ℝ:=iv2633*iv2636
theorem iv2637_bound:realBounds iv2637 (33432987406395823/500000000000000000:ℝ) (66865974813159197/1000000000000000000:ℝ):=by
  unfold iv2637
  exact realBounds_mul iv2633_bound iv2636_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2638:ℝ:=iv2629+iv2637
theorem iv2638_bound:realBounds iv2638 (15653875187122769/50000000000000000:ℝ) (12523100149770491/40000000000000000:ℝ):=by
  unfold iv2638
  exact realBounds_add iv2629_bound iv2637_bound (by norm_num) (by norm_num)

noncomputable def iv2639:ℝ:=iv2557*iv2557
theorem iv2639_bound:realBounds iv2639 (1863222757229627053/1000000000000000000:ℝ) (931611378626928453/500000000000000000:ℝ):=by
  unfold iv2639
  exact realBounds_mul iv2557_bound iv2557_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2640:ℝ:=iv2562*iv2562
theorem iv2640_bound:realBounds iv2640 (367117230229674197/200000000000000000:ℝ) (183558615117162961/100000000000000000:ℝ):=by
  unfold iv2640
  exact realBounds_mul iv2562_bound iv2562_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2641:ℝ:=iv2639+iv2640
theorem iv2641_bound:realBounds iv2641 (1849404454188999019/500000000000000000:ℝ) (924702227106371629/250000000000000000:ℝ):=by
  unfold iv2641
  exact realBounds_add iv2639_bound iv2640_bound (by norm_num) (by norm_num)

noncomputable def iv2642:ℝ:=Real.sqrt iv2641
theorem iv2642_bound:realBounds iv2642 (120201798232603637/62500000000000000:ℝ) (961614385867002111/500000000000000000:ℝ):=by
  unfold iv2642
  exact realBounds_sqrt iv2641_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2643:ℝ:=iv2104*iv2104
theorem iv2643_bound:realBounds iv2643 (81/1000000:ℝ) (81/1000000:ℝ):=by
  unfold iv2643
  exact realBounds_mul iv2104_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2644:ℝ:=iv2106*iv2106
theorem iv2644_bound:realBounds iv2644 (1089/10000:ℝ) (1089/10000:ℝ):=by
  unfold iv2644
  exact realBounds_mul iv2106_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2645:ℝ:=iv2643+iv2644
theorem iv2645_bound:realBounds iv2645 (108981/1000000:ℝ) (108981/1000000:ℝ):=by
  unfold iv2645
  exact realBounds_add iv2643_bound iv2644_bound (by norm_num) (by norm_num)

noncomputable def iv2646:ℝ:=iv2642*iv2645
theorem iv2646_bound:realBounds iv2646 (209595394770998031/1000000000000000000:ℝ) (41919078954468703/200000000000000000:ℝ):=by
  unfold iv2646
  exact realBounds_mul iv2642_bound iv2645_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2647:ℝ:=iv2638+iv2646
theorem iv2647_bound:realBounds iv2647 (522672898513453411/1000000000000000000:ℝ) (52267289851660579/100000000000000000:ℝ):=by
  unfold iv2647
  exact realBounds_add iv2638_bound iv2646_bound (by norm_num) (by norm_num)

noncomputable def iv2648:ℝ:=iv2647*(100:ℝ)
theorem iv2648_bound:realBounds iv2648 (522672898513453411/10000000000000000:ℝ) (52267289851660579/1000000000000000:ℝ):=by
  unfold iv2648
  exact realBounds_mul iv2647_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivRQuad2:ℝ:=iv2648
theorem ivRQuad2_bound:realBounds ivRQuad2 (522672898513453411/10000000000000000:ℝ) (52267289851660579/1000000000000000:ℝ):=iv2648_bound

theorem ivRQuad2_bound_raw:iv2648 < (54:ℝ):=realBounds_lt iv2648_bound (by norm_num)

noncomputable def iv2651:ℝ:=iv1975*(-1:ℝ)
theorem iv2651_bound:realBounds iv2651 (5940441266286749/100000000000000000:ℝ) (59404412662918407/1000000000000000000:ℝ):=by
  unfold iv2651
  exact realBounds_mul iv1975_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2652:ℝ:=iv1980*(-1:ℝ)
theorem iv2652_bound:realBounds iv2652 (-123707059191708797/500000000000000000:ℝ) (-3865845599739627/15625000000000000:ℝ):=by
  unfold iv2652
  exact realBounds_mul iv1980_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2653:ℝ:=iv2051*(-1:ℝ)
theorem iv2653_bound:realBounds iv2653 (-13035789336484909/50000000000000000:ℝ) (-32589473341201891/125000000000000000:ℝ):=by
  unfold iv2653
  exact realBounds_mul iv2051_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2654:ℝ:=iv2056*(-1:ℝ)
theorem iv2654_bound:realBounds iv2654 (76330678916542661/500000000000000000:ℝ) (38165339458287657/250000000000000000:ℝ):=by
  unfold iv2654
  exact realBounds_mul iv2056_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2655:ℝ:=iv1821+iv1897
theorem iv2655_bound:realBounds iv2655 (764047474192227699/1000000000000000000:ℝ) (382023737096237267/500000000000000000:ℝ):=by
  unfold iv2655
  exact realBounds_add iv1821_bound iv1897_bound (by norm_num) (by norm_num)

noncomputable def iv2656:ℝ:=iv2655+iv2651
theorem iv2656_bound:realBounds iv2656 (823451886855095189/1000000000000000000:ℝ) (823451886855392941/1000000000000000000:ℝ):=by
  unfold iv2656
  exact realBounds_add iv2655_bound iv2651_bound (by norm_num) (by norm_num)

noncomputable def iv2657:ℝ:=iv2656+iv2653
theorem iv2657_bound:realBounds iv2657 (562736100125397009/1000000000000000000:ℝ) (562736100125777813/1000000000000000000:ℝ):=by
  unfold iv2657
  exact realBounds_add iv2656_bound iv2653_bound (by norm_num) (by norm_num)

noncomputable def iv2658:ℝ:=iv1826+iv1902
theorem iv2658_bound:realBounds iv2658 (12977256625880081/100000000000000000:ℝ) (64886283129480019/500000000000000000:ℝ):=by
  unfold iv2658
  exact realBounds_add iv1826_bound iv1902_bound (by norm_num) (by norm_num)

noncomputable def iv2659:ℝ:=iv2658+iv2652
theorem iv2659_bound:realBounds iv2659 (-7352597007788549/62500000000000000:ℝ) (-11764155212437609/100000000000000000:ℝ):=by
  unfold iv2659
  exact realBounds_add iv2658_bound iv2652_bound (by norm_num) (by norm_num)

noncomputable def iv2660:ℝ:=iv2659+iv2654
theorem iv2660_bound:realBounds iv2660 (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=by
  unfold iv2660
  exact realBounds_add iv2659_bound iv2654_bound (by norm_num) (by norm_num)

noncomputable def ivWeight3Re:ℝ:=iv2657
theorem ivWeight3Re_bound:realBounds ivWeight3Re (562736100125397009/1000000000000000000:ℝ) (562736100125777813/1000000000000000000:ℝ):=iv2657_bound

noncomputable def ivWeight3Im:ℝ:=iv2660
theorem ivWeight3Im_bound:realBounds ivWeight3Im (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=iv2660_bound

noncomputable def iv2663:ℝ:=-iv2660
theorem iv2663_bound:realBounds iv2663 (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=by
  unfold iv2663
  exact realBounds_neg iv2660_bound (by norm_num) (by norm_num)

noncomputable def iv2664:ℝ:=iv1821*iv2657
theorem iv2664_bound:realBounds iv2664 (251063288267208823/1000000000000000000:ℝ) (125531644133727453/500000000000000000:ℝ):=by
  unfold iv2664
  exact realBounds_mul iv1821_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2665:ℝ:=iv1826*iv2663
theorem iv2665_bound:realBounds iv2665 (17023229903149/10000000000000000:ℝ) (851161495166121/500000000000000000:ℝ):=by
  unfold iv2665
  exact realBounds_mul iv1826_bound iv2663_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2666:ℝ:=-iv2665
theorem iv2666_bound:realBounds iv2666 (-851161495166121/500000000000000000:ℝ) (-17023229903149/10000000000000000:ℝ):=by
  unfold iv2666
  exact realBounds_neg iv2665_bound (by norm_num) (by norm_num)

noncomputable def iv2667:ℝ:=iv2664+iv2666
theorem iv2667_bound:realBounds iv2667 (249360965276876581/1000000000000000000:ℝ) (124680482638570003/500000000000000000:ℝ):=by
  unfold iv2667
  exact realBounds_add iv2664_bound iv2666_bound (by norm_num) (by norm_num)

noncomputable def iv2668:ℝ:=iv1821*iv2663
theorem iv2668_bound:realBounds iv2668 (-15623997774031509/1000000000000000000:ℝ) (-7811998886945123/500000000000000000:ℝ):=by
  unfold iv2668
  exact realBounds_mul iv1821_bound iv2663_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2669:ℝ:=iv1826*iv2657
theorem iv2669_bound:realBounds iv2669 (-13677383145703637/500000000000000000:ℝ) (-27354766291349127/1000000000000000000:ℝ):=by
  unfold iv2669
  exact realBounds_mul iv1826_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2670:ℝ:=iv2668+iv2669
theorem iv2670_bound:realBounds iv2670 (-42978764065438783/1000000000000000000:ℝ) (-42978764065239373/1000000000000000000:ℝ):=by
  unfold iv2670
  exact realBounds_add iv2668_bound iv2669_bound (by norm_num) (by norm_num)

noncomputable def iv2671:ℝ:=iv2657*iv2657
theorem iv2671_bound:realBounds iv2671 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2671
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2672:ℝ:=iv2660*iv2660
theorem iv2672_bound:realBounds iv2672 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2672
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2673:ℝ:=iv2671+iv2672
theorem iv2673_bound:realBounds iv2673 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2673
  exact realBounds_add iv2671_bound iv2672_bound (by norm_num) (by norm_num)

noncomputable def iv2674:ℝ:=1/iv2673
theorem iv2674_bound:realBounds iv2674 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2674
  exact realBounds_inv iv2673_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2675:ℝ:=iv2667*iv2674
theorem iv2675_bound:realBounds iv2675 (392202413816443067/500000000000000000:ℝ) (784404827634825187/1000000000000000000:ℝ):=by
  unfold iv2675
  exact realBounds_mul iv2667_bound iv2674_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2676:ℝ:=iv2657*iv2657
theorem iv2676_bound:realBounds iv2676 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2676
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2677:ℝ:=iv2660*iv2660
theorem iv2677_bound:realBounds iv2677 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2677
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2678:ℝ:=iv2676+iv2677
theorem iv2678_bound:realBounds iv2678 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2678
  exact realBounds_add iv2676_bound iv2677_bound (by norm_num) (by norm_num)

noncomputable def iv2679:ℝ:=1/iv2678
theorem iv2679_bound:realBounds iv2679 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2679
  exact realBounds_inv iv2678_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2680:ℝ:=iv2670*iv2679
theorem iv2680_bound:realBounds iv2680 (-135196581314320571/1000000000000000000:ℝ) (-135196581313501909/1000000000000000000:ℝ):=by
  unfold iv2680
  exact realBounds_mul iv2670_bound iv2679_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2681:ℝ:=-iv2660
theorem iv2681_bound:realBounds iv2681 (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=by
  unfold iv2681
  exact realBounds_neg iv2660_bound (by norm_num) (by norm_num)

noncomputable def iv2682:ℝ:=iv1897*iv2657
theorem iv2682_bound:realBounds iv2682 (178893807670385309/1000000000000000000:ℝ) (44723451917642271/250000000000000000:ℝ):=by
  unfold iv2682
  exact realBounds_mul iv1897_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2683:ℝ:=iv1902*iv2681
theorem iv2683_bound:realBounds iv2683 (-3123466523523813/500000000000000000:ℝ) (-624693304698993/100000000000000000:ℝ):=by
  unfold iv2683
  exact realBounds_mul iv1902_bound iv2681_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2684:ℝ:=-iv2683
theorem iv2684_bound:realBounds iv2684 (624693304698993/100000000000000000:ℝ) (3123466523523813/500000000000000000:ℝ):=by
  unfold iv2684
  exact realBounds_neg iv2683_bound (by norm_num) (by norm_num)

noncomputable def iv2685:ℝ:=iv2682+iv2684
theorem iv2685_bound:realBounds iv2685 (185140740717375239/1000000000000000000:ℝ) (18514074071761671/100000000000000000:ℝ):=by
  unfold iv2685
  exact realBounds_add iv2682_bound iv2684_bound (by norm_num) (by norm_num)

noncomputable def iv2686:ℝ:=iv1897*iv2681
theorem iv2686_bound:realBounds iv2686 (-5566398162234439/500000000000000000:ℝ) (-11132796324367697/1000000000000000000:ℝ):=by
  unfold iv2686
  exact realBounds_mul iv1897_bound iv2681_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2687:ℝ:=iv1902*iv2657
theorem iv2687_bound:realBounds iv2687 (25095618532782753/250000000000000000:ℝ) (10038247413124891/100000000000000000:ℝ):=by
  unfold iv2687
  exact realBounds_mul iv1902_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2688:ℝ:=iv2686+iv2687
theorem iv2688_bound:realBounds iv2688 (44624838903331067/500000000000000000:ℝ) (89249677806881213/1000000000000000000:ℝ):=by
  unfold iv2688
  exact realBounds_add iv2686_bound iv2687_bound (by norm_num) (by norm_num)

noncomputable def iv2689:ℝ:=iv2657*iv2657
theorem iv2689_bound:realBounds iv2689 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2689
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2690:ℝ:=iv2660*iv2660
theorem iv2690_bound:realBounds iv2690 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2690
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2691:ℝ:=iv2689+iv2690
theorem iv2691_bound:realBounds iv2691 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2691
  exact realBounds_add iv2689_bound iv2690_bound (by norm_num) (by norm_num)

noncomputable def iv2692:ℝ:=1/iv2691
theorem iv2692_bound:realBounds iv2692 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2692
  exact realBounds_inv iv2691_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2693:ℝ:=iv2685*iv2692
theorem iv2693_bound:realBounds iv2693 (72798729067813141/125000000000000000:ℝ) (145597458136022287/250000000000000000:ℝ):=by
  unfold iv2693
  exact realBounds_mul iv2685_bound iv2692_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2694:ℝ:=iv2657*iv2657
theorem iv2694_bound:realBounds iv2694 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2694
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2695:ℝ:=iv2660*iv2660
theorem iv2695_bound:realBounds iv2695 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2695
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2696:ℝ:=iv2694+iv2695
theorem iv2696_bound:realBounds iv2696 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2696
  exact realBounds_add iv2694_bound iv2695_bound (by norm_num) (by norm_num)

noncomputable def iv2697:ℝ:=1/iv2696
theorem iv2697_bound:realBounds iv2697 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2697
  exact realBounds_inv iv2696_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2698:ℝ:=iv2688*iv2697
theorem iv2698_bound:realBounds iv2698 (70187286589234777/250000000000000000:ℝ) (140374573179012843/500000000000000000:ℝ):=by
  unfold iv2698
  exact realBounds_mul iv2688_bound iv2697_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2699:ℝ:=-iv2660
theorem iv2699_bound:realBounds iv2699 (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=by
  unfold iv2699
  exact realBounds_neg iv2660_bound (by norm_num) (by norm_num)

end R533.Actual
