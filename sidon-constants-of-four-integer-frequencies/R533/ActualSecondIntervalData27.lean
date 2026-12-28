module
public import R533.ActualSecondIntervalData26

@[expose] public section
namespace R533.Actual
noncomputable def iv2700:ℝ:=iv2651*iv2657
theorem iv2700_bound:realBounds iv2700 (33429007512141801/1000000000000000000:ℝ) (33429007512193077/1000000000000000000:ℝ):=by
  unfold iv2700
  exact realBounds_mul iv2651_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2701:ℝ:=iv2652*iv2699
theorem iv2701_bound:realBounds iv2701 (1732878871063293/200000000000000000:ℝ) (8664394355395027/1000000000000000000:ℝ):=by
  unfold iv2701
  exact realBounds_mul iv2652_bound iv2699_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2702:ℝ:=-iv2701
theorem iv2702_bound:realBounds iv2702 (-8664394355395027/1000000000000000000:ℝ) (-1732878871063293/200000000000000000:ℝ):=by
  unfold iv2702
  exact realBounds_neg iv2701_bound (by norm_num) (by norm_num)

noncomputable def iv2703:ℝ:=iv2700+iv2702
theorem iv2703_bound:realBounds iv2703 (12382306578373387/500000000000000000:ℝ) (6191153289219153/250000000000000000:ℝ):=by
  unfold iv2703
  exact realBounds_add iv2700_bound iv2702_bound (by norm_num) (by norm_num)

noncomputable def iv2704:ℝ:=iv2651*iv2699
theorem iv2704_bound:realBounds iv2704 (-2080330989699269/1000000000000000000:ℝ) (-2080330989679307/1000000000000000000:ℝ):=by
  unfold iv2704
  exact realBounds_mul iv2651_bound iv2699_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2705:ℝ:=iv2652*iv2657
theorem iv2705_bound:realBounds iv2705 (-139228856095141929/1000000000000000000:ℝ) (-34807214023750467/250000000000000000:ℝ):=by
  unfold iv2705
  exact realBounds_mul iv2652_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2706:ℝ:=iv2704+iv2705
theorem iv2706_bound:realBounds iv2706 (-70654593542420599/500000000000000000:ℝ) (-5652367483387247/40000000000000000:ℝ):=by
  unfold iv2706
  exact realBounds_add iv2704_bound iv2705_bound (by norm_num) (by norm_num)

noncomputable def iv2707:ℝ:=iv2657*iv2657
theorem iv2707_bound:realBounds iv2707 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2707
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2708:ℝ:=iv2660*iv2660
theorem iv2708_bound:realBounds iv2708 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2708
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2709:ℝ:=iv2707+iv2708
theorem iv2709_bound:realBounds iv2709 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2709
  exact realBounds_add iv2707_bound iv2708_bound (by norm_num) (by norm_num)

noncomputable def iv2710:ℝ:=1/iv2709
theorem iv2710_bound:realBounds iv2710 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2710
  exact realBounds_inv iv2709_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2711:ℝ:=iv2703*iv2710
theorem iv2711_bound:realBounds iv2711 (77901054373302091/1000000000000000000:ℝ) (15580210874764159/200000000000000000:ℝ):=by
  unfold iv2711
  exact realBounds_mul iv2703_bound iv2710_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2712:ℝ:=iv2657*iv2657
theorem iv2712_bound:realBounds iv2712 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2712
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2713:ℝ:=iv2660*iv2660
theorem iv2713_bound:realBounds iv2713 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2713
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2714:ℝ:=iv2712+iv2713
theorem iv2714_bound:realBounds iv2714 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2714
  exact realBounds_add iv2712_bound iv2713_bound (by norm_num) (by norm_num)

noncomputable def iv2715:ℝ:=1/iv2714
theorem iv2715_bound:realBounds iv2715 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2715
  exact realBounds_inv iv2714_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2716:ℝ:=iv2706*iv2715
theorem iv2716_bound:realBounds iv2716 (-222255332576432797/500000000000000000:ℝ) (-111127666287933241/250000000000000000:ℝ):=by
  unfold iv2716
  exact realBounds_mul iv2706_bound iv2715_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2717:ℝ:=-iv2660
theorem iv2717_bound:realBounds iv2717 (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=by
  unfold iv2717
  exact realBounds_neg iv2660_bound (by norm_num) (by norm_num)

noncomputable def iv2718:ℝ:=iv2653*iv2657
theorem iv2718_bound:realBounds iv2718 (-14671418506549437/100000000000000000:ℝ) (-146714185065348351/1000000000000000000:ℝ):=by
  unfold iv2718
  exact realBounds_mul iv2653_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2719:ℝ:=iv2654*iv2717
theorem iv2719_bound:realBounds iv2719 (-5346171090554641/1000000000000000000:ℝ) (-5346171090505639/1000000000000000000:ℝ):=by
  unfold iv2719
  exact realBounds_mul iv2654_bound iv2717_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2720:ℝ:=-iv2719
theorem iv2720_bound:realBounds iv2720 (5346171090505639/1000000000000000000:ℝ) (5346171090554641/1000000000000000000:ℝ):=by
  unfold iv2720
  exact realBounds_neg iv2719_bound (by norm_num) (by norm_num)

noncomputable def iv2721:ℝ:=iv2718+iv2720
theorem iv2721_bound:realBounds iv2721 (-141368013974988731/1000000000000000000:ℝ) (-14136801397479371/100000000000000000:ℝ):=by
  unfold iv2721
  exact realBounds_add iv2718_bound iv2720_bound (by norm_num) (by norm_num)

noncomputable def iv2722:ℝ:=iv2653*iv2717
theorem iv2722_bound:realBounds iv2722 (9130216196401641/1000000000000000000:ℝ) (913021619648433/100000000000000000:ℝ):=by
  unfold iv2722
  exact realBounds_mul iv2653_bound iv2717_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2723:ℝ:=iv2654*iv2657
theorem iv2723_bound:realBounds iv2723 (42954028573419081/500000000000000000:ℝ) (85908057146933047/1000000000000000000:ℝ):=by
  unfold iv2723
  exact realBounds_mul iv2654_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2724:ℝ:=iv2722+iv2723
theorem iv2724_bound:realBounds iv2724 (95038273343239803/1000000000000000000:ℝ) (95038273343417377/1000000000000000000:ℝ):=by
  unfold iv2724
  exact realBounds_add iv2722_bound iv2723_bound (by norm_num) (by norm_num)

noncomputable def iv2725:ℝ:=iv2657*iv2657
theorem iv2725_bound:realBounds iv2725 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2725
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2726:ℝ:=iv2660*iv2660
theorem iv2726_bound:realBounds iv2726 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2726
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2727:ℝ:=iv2725+iv2726
theorem iv2727_bound:realBounds iv2727 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2727
  exact realBounds_add iv2725_bound iv2726_bound (by norm_num) (by norm_num)

noncomputable def iv2728:ℝ:=1/iv2727
theorem iv2728_bound:realBounds iv2728 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2728
  exact realBounds_inv iv2727_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2729:ℝ:=iv2721*iv2728
theorem iv2729_bound:realBounds iv2729 (-222347857275667867/500000000000000000:ℝ) (-444695714550092751/1000000000000000000:ℝ):=by
  unfold iv2729
  exact realBounds_mul iv2721_bound iv2728_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2730:ℝ:=iv2657*iv2657
theorem iv2730_bound:realBounds iv2730 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2730
  exact realBounds_mul iv2657_bound iv2657_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2731:ℝ:=iv2660*iv2660
theorem iv2731_bound:realBounds iv2731 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2731
  exact realBounds_mul iv2660_bound iv2660_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2732:ℝ:=iv2730+iv2731
theorem iv2732_bound:realBounds iv2732 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2732
  exact realBounds_add iv2730_bound iv2731_bound (by norm_num) (by norm_num)

noncomputable def iv2733:ℝ:=1/iv2732
theorem iv2733_bound:realBounds iv2733 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2733
  exact realBounds_inv iv2732_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2734:ℝ:=iv2724*iv2733
theorem iv2734_bound:realBounds iv2734 (298958100108237221/1000000000000000000:ℝ) (37369762513652377/125000000000000000:ℝ):=by
  unfold iv2734
  exact realBounds_mul iv2724_bound iv2733_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivR30Re:ℝ:=iv2675
theorem ivR30Re_bound:realBounds ivR30Re (392202413816443067/500000000000000000:ℝ) (784404827634825187/1000000000000000000:ℝ):=iv2675_bound

noncomputable def ivR30Im:ℝ:=iv2680
theorem ivR30Im_bound:realBounds ivR30Im (-135196581314320571/1000000000000000000:ℝ) (-135196581313501909/1000000000000000000:ℝ):=iv2680_bound

noncomputable def ivR31Re:ℝ:=iv2693
theorem ivR31Re_bound:realBounds ivR31Re (72798729067813141/125000000000000000:ℝ) (145597458136022287/250000000000000000:ℝ):=iv2693_bound

noncomputable def ivR31Im:ℝ:=iv2698
theorem ivR31Im_bound:realBounds ivR31Im (70187286589234777/250000000000000000:ℝ) (140374573179012843/500000000000000000:ℝ):=iv2698_bound

noncomputable def ivR32Re:ℝ:=iv2711
theorem ivR32Re_bound:realBounds ivR32Re (77901054373302091/1000000000000000000:ℝ) (15580210874764159/200000000000000000:ℝ):=iv2711_bound

noncomputable def ivR32Im:ℝ:=iv2716
theorem ivR32Im_bound:realBounds ivR32Im (-222255332576432797/500000000000000000:ℝ) (-111127666287933241/250000000000000000:ℝ):=iv2716_bound

noncomputable def ivR33Re:ℝ:=iv2729
theorem ivR33Re_bound:realBounds ivR33Re (-222347857275667867/500000000000000000:ℝ) (-444695714550092751/1000000000000000000:ℝ):=iv2729_bound

noncomputable def ivR33Im:ℝ:=iv2734
theorem ivR33Im_bound:realBounds ivR33Im (298958100108237221/1000000000000000000:ℝ) (37369762513652377/125000000000000000:ℝ):=iv2734_bound

noncomputable def iv2743:ℝ:=iv2675*iv2092
theorem iv2743_bound:realBounds iv2743 (182766324838462469/1000000000000000000:ℝ) (182766324838914269/1000000000000000000:ℝ):=by
  unfold iv2743
  exact realBounds_mul iv2675_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2744:ℝ:=iv2693*iv2096
theorem iv2744_bound:realBounds iv2744 (-37622383182348159/200000000000000000:ℝ) (-47027978977807289/250000000000000000:ℝ):=by
  unfold iv2744
  exact realBounds_mul iv2693_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2745:ℝ:=iv2743+iv2744
theorem iv2745_bound:realBounds iv2745 (-2672795536639163/500000000000000000:ℝ) (-5345591072314887/1000000000000000000:ℝ):=by
  unfold iv2745
  exact realBounds_add iv2743_bound iv2744_bound (by norm_num) (by norm_num)

noncomputable def iv2746:ℝ:=iv2711*iv2100
theorem iv2746_bound:realBounds iv2746 (9426027579169553/1000000000000000000:ℝ) (9426027579232317/1000000000000000000:ℝ):=by
  unfold iv2746
  exact realBounds_mul iv2711_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2747:ℝ:=iv2745+iv2746
theorem iv2747_bound:realBounds iv2747 (4080436505891227/1000000000000000000:ℝ) (408043650691743/100000000000000000:ℝ):=by
  unfold iv2747
  exact realBounds_add iv2745_bound iv2746_bound (by norm_num) (by norm_num)

noncomputable def iv2748:ℝ:=iv2729*iv2104
theorem iv2748_bound:realBounds iv2748 (-2001130715481011/500000000000000000:ℝ) (-2001130715475417/500000000000000000:ℝ):=by
  unfold iv2748
  exact realBounds_mul iv2729_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2749:ℝ:=iv2747+iv2748
theorem iv2749_bound:realBounds iv2749 (15635014985841/200000000000000000:ℝ) (19543768991649/250000000000000000:ℝ):=by
  unfold iv2749
  exact realBounds_add iv2747_bound iv2748_bound (by norm_num) (by norm_num)

noncomputable def iv2750:ℝ:=iv2675*iv2094
theorem iv2750_bound:realBounds iv2750 (2622853642397463/15625000000000000:ℝ) (167862633113852591/1000000000000000000:ℝ):=by
  unfold iv2750
  exact realBounds_mul iv2675_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2751:ℝ:=iv2693*iv2098
theorem iv2751_bound:realBounds iv2751 (-32613830622469/8000000000000000:ℝ) (-815345765559507/200000000000000000:ℝ):=by
  unfold iv2751
  exact realBounds_mul iv2693_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2752:ℝ:=iv2750+iv2751
theorem iv2752_bound:realBounds iv2752 (163785904285629007/1000000000000000000:ℝ) (10236619017878441/62500000000000000:ℝ):=by
  unfold iv2752
  exact realBounds_add iv2750_bound iv2751_bound (by norm_num) (by norm_num)

noncomputable def iv2753:ℝ:=iv2711*iv2102
theorem iv2753_bound:realBounds iv2753 (-8880720198615571/500000000000000000:ℝ) (-4440360099278219/250000000000000000:ℝ):=by
  unfold iv2753
  exact realBounds_mul iv2711_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2754:ℝ:=iv2752+iv2753
theorem iv2754_bound:realBounds iv2754 (29204892777679573/200000000000000000:ℝ) (7301223194447109/50000000000000000:ℝ):=by
  unfold iv2754
  exact realBounds_add iv2752_bound iv2753_bound (by norm_num) (by norm_num)

noncomputable def iv2755:ℝ:=iv2729*iv2106
theorem iv2755_bound:realBounds iv2755 (-146749585801940793/1000000000000000000:ℝ) (-146749585801530607/1000000000000000000:ℝ):=by
  unfold iv2755
  exact realBounds_mul iv2729_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2756:ℝ:=iv2754+iv2755
theorem iv2756_bound:realBounds iv2756 (-45320119596433/62500000000000000:ℝ) (-725121912588427/1000000000000000000:ℝ):=by
  unfold iv2756
  exact realBounds_add iv2754_bound iv2755_bound (by norm_num) (by norm_num)

noncomputable def ivRB3Re0:ℝ:=iv2749
theorem ivRB3Re0_bound:realBounds ivRB3Re0 (15635014985841/200000000000000000:ℝ) (19543768991649/250000000000000000:ℝ):=iv2749_bound

noncomputable def ivRB3Re1:ℝ:=iv2756
theorem ivRB3Re1_bound:realBounds ivRB3Re1 (-45320119596433/62500000000000000:ℝ) (-725121912588427/1000000000000000000:ℝ):=iv2756_bound

noncomputable def iv2759:ℝ:=iv2749*iv2749
theorem iv2759_bound:realBounds iv2759 (305567117/50000000000000000:ℝ) (6111342503/1000000000000000000:ℝ):=by
  unfold iv2759
  exact realBounds_mul iv2749_bound iv2749_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2760:ℝ:=iv2756*iv2756
theorem iv2760_bound:realBounds iv2760 (105160357623/200000000000000000:ℝ) (525801789501/1000000000000000000:ℝ):=by
  unfold iv2760
  exact realBounds_mul iv2756_bound iv2756_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2761:ℝ:=iv2759+iv2760
theorem iv2761_bound:realBounds iv2761 (106382626091/200000000000000000:ℝ) (132978283001/250000000000000000:ℝ):=by
  unfold iv2761
  exact realBounds_add iv2759_bound iv2760_bound (by norm_num) (by norm_num)

noncomputable def iv2762:ℝ:=iv2761*(10000:ℝ)
theorem iv2762_bound:realBounds iv2762 (106382626091/20000000000000:ℝ) (132978283001/25000000000000:ℝ):=by
  unfold iv2762
  exact realBounds_mul iv2761_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB3Re_norm_bound_raw:iv2762 < (1:ℝ):=realBounds_lt iv2762_bound (by norm_num)

noncomputable def iv2764:ℝ:=iv2680*iv2092
theorem iv2764_bound:realBounds iv2764 (-15750401723118347/500000000000000000:ℝ) (-3937600430755743/125000000000000000:ℝ):=by
  unfold iv2764
  exact realBounds_mul iv2680_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2765:ℝ:=iv2698*iv2096
theorem iv2765_bound:realBounds iv2765 (-90681974273642297/1000000000000000000:ℝ) (-90681974273291331/1000000000000000000:ℝ):=by
  unfold iv2765
  exact realBounds_mul iv2698_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2766:ℝ:=iv2764+iv2765
theorem iv2766_bound:realBounds iv2766 (-122182777719878991/1000000000000000000:ℝ) (-4887311108773491/40000000000000000:ℝ):=by
  unfold iv2766
  exact realBounds_add iv2764_bound iv2765_bound (by norm_num) (by norm_num)

noncomputable def iv2767:ℝ:=iv2716*iv2100
theorem iv2767_bound:realBounds iv2767 (-53785790483496737/1000000000000000000:ℝ) (-6723223810419961/125000000000000000:ℝ):=by
  unfold iv2767
  exact realBounds_mul iv2716_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2768:ℝ:=iv2766+iv2767
theorem iv2768_bound:realBounds iv2768 (-10998035512710983/62500000000000000:ℝ) (-175968568202696963/1000000000000000000:ℝ):=by
  unfold iv2768
  exact realBounds_add iv2766_bound iv2767_bound (by norm_num) (by norm_num)

noncomputable def iv2769:ℝ:=iv2734*iv2104
theorem iv2769_bound:realBounds iv2769 (1345311450487067/500000000000000000:ℝ) (672655725245743/250000000000000000:ℝ):=by
  unfold iv2769
  exact realBounds_mul iv2734_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2770:ℝ:=iv2768+iv2769
theorem iv2770_bound:realBounds iv2770 (-86638972651200797/500000000000000000:ℝ) (-173277945301713991/1000000000000000000:ℝ):=by
  unfold iv2770
  exact realBounds_add iv2768_bound iv2769_bound (by norm_num) (by norm_num)

noncomputable def iv2771:ℝ:=iv2680*iv2094
theorem iv2771_bound:realBounds iv2771 (-28932068401264603/1000000000000000000:ℝ) (-226031784383511/7812500000000000:ℝ):=by
  unfold iv2771
  exact realBounds_mul iv2680_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2772:ℝ:=iv2698*iv2098
theorem iv2772_bound:realBounds iv2772 (-98262201225309/50000000000000000:ℝ) (-1965244024498573/1000000000000000000:ℝ):=by
  unfold iv2772
  exact realBounds_mul iv2698_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2773:ℝ:=iv2771+iv2772
theorem iv2773_bound:realBounds iv2773 (-30897312425770783/1000000000000000000:ℝ) (-30897312425587981/1000000000000000000:ℝ):=by
  unfold iv2773
  exact realBounds_add iv2771_bound iv2772_bound (by norm_num) (by norm_num)

noncomputable def iv2774:ℝ:=iv2716*iv2102
theorem iv2774_bound:realBounds iv2774 (20269686330919023/200000000000000000:ℝ) (25337107913713339/250000000000000000:ℝ):=by
  unfold iv2774
  exact realBounds_mul iv2716_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2775:ℝ:=iv2773+iv2774
theorem iv2775_bound:realBounds iv2775 (17612779807206083/250000000000000000:ℝ) (563608953834123/8000000000000000:ℝ):=by
  unfold iv2775
  exact realBounds_add iv2773_bound iv2774_bound (by norm_num) (by norm_num)

noncomputable def iv2776:ℝ:=iv2734*iv2106
theorem iv2776_bound:realBounds iv2776 (49328086517859141/500000000000000000:ℝ) (24664043259010569/250000000000000000:ℝ):=by
  unfold iv2776
  exact realBounds_mul iv2734_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2777:ℝ:=iv2775+iv2776
theorem iv2777_bound:realBounds iv2777 (84553646132271307/500000000000000000:ℝ) (169107292265307651/1000000000000000000:ℝ):=by
  unfold iv2777
  exact realBounds_add iv2775_bound iv2776_bound (by norm_num) (by norm_num)

noncomputable def ivRB3Im0:ℝ:=iv2770
theorem ivRB3Im0_bound:realBounds ivRB3Im0 (-86638972651200797/500000000000000000:ℝ) (-173277945301713991/1000000000000000000:ℝ):=iv2770_bound

noncomputable def ivRB3Im1:ℝ:=iv2777
theorem ivRB3Im1_bound:realBounds ivRB3Im1 (84553646132271307/500000000000000000:ℝ) (169107292265307651/1000000000000000000:ℝ):=iv2777_bound

noncomputable def iv2780:ℝ:=iv2770*iv2770
theorem iv2780_bound:realBounds iv2780 (6005049265596757/200000000000000000:ℝ) (30025246328222079/1000000000000000000:ℝ):=by
  unfold iv2780
  exact realBounds_mul iv2770_bound iv2770_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2781:ℝ:=iv2777*iv2777
theorem iv2781_bound:realBounds iv2781 (14298638148522717/500000000000000000:ℝ) (28597276297304181/1000000000000000000:ℝ):=by
  unfold iv2781
  exact realBounds_mul iv2777_bound iv2777_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2782:ℝ:=iv2780+iv2781
theorem iv2782_bound:realBounds iv2782 (58622522625029219/1000000000000000000:ℝ) (2931126131276313/50000000000000000:ℝ):=by
  unfold iv2782
  exact realBounds_add iv2780_bound iv2781_bound (by norm_num) (by norm_num)

noncomputable def iv2783:ℝ:=iv2782*(10000:ℝ)
theorem iv2783_bound:realBounds iv2783 (58622522625029219/100000000000000:ℝ) (2931126131276313/5000000000000:ℝ):=by
  unfold iv2783
  exact realBounds_mul iv2782_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB3Im_norm_bound_raw:iv2783 < (3969:ℝ):=realBounds_lt iv2783_bound (by norm_num)

noncomputable def iv2785:ℝ:=iv2675*iv2675
theorem iv2785_bound:realBounds iv2785 (307645466806888903/500000000000000000:ℝ) (153822733404204953/250000000000000000:ℝ):=by
  unfold iv2785
  exact realBounds_mul iv2675_bound iv2675_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2786:ℝ:=iv2680*iv2680
theorem iv2786_bound:realBounds iv2786 (18278115598858333/1000000000000000000:ℝ) (3655623119815939/200000000000000000:ℝ):=by
  unfold iv2786
  exact realBounds_mul iv2680_bound iv2680_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2787:ℝ:=iv2785+iv2786
theorem iv2787_bound:realBounds iv2787 (633569049212636139/1000000000000000000:ℝ) (633569049215899507/1000000000000000000:ℝ):=by
  unfold iv2787
  exact realBounds_add iv2785_bound iv2786_bound (by norm_num) (by norm_num)

noncomputable def iv2788:ℝ:=Real.sqrt iv2787
theorem iv2788_bound:realBounds iv2788 (198992626938260601/250000000000000000:ℝ) (159194101551018467/200000000000000000:ℝ):=by
  unfold iv2788
  exact realBounds_sqrt iv2787_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2789:ℝ:=iv2092*iv2092
theorem iv2789_bound:realBounds iv2789 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2789
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2790:ℝ:=iv2094*iv2094
theorem iv2790_bound:realBounds iv2790 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2790
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2791:ℝ:=iv2789+iv2790
theorem iv2791_bound:realBounds iv2791 (20017/200000:ℝ) (20017/200000:ℝ):=by
  unfold iv2791
  exact realBounds_add iv2789_bound iv2790_bound (by norm_num) (by norm_num)

noncomputable def iv2792:ℝ:=iv2788*iv2791
theorem iv2792_bound:realBounds iv2792 (79664708268463249/1000000000000000000:ℝ) (79664708268668417/1000000000000000000:ℝ):=by
  unfold iv2792
  exact realBounds_mul iv2788_bound iv2791_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2793:ℝ:=iv2693*iv2693
theorem iv2793_bound:realBounds iv2793 (67835583409777433/200000000000000000:ℝ) (1695889585253661/5000000000000000:ℝ):=by
  unfold iv2793
  exact realBounds_mul iv2693_bound iv2693_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2794:ℝ:=iv2698*iv2698
theorem iv2794_bound:realBounds iv2794 (15764016636030003/200000000000000000:ℝ) (1231563799699377/15625000000000000:ℝ):=by
  unfold iv2794
  exact realBounds_mul iv2698_bound iv2698_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2795:ℝ:=iv2793+iv2794
theorem iv2795_bound:realBounds iv2795 (20899900011451859/50000000000000000:ℝ) (52249750028936541/125000000000000000:ℝ):=by
  unfold iv2795
  exact realBounds_add iv2793_bound iv2794_bound (by norm_num) (by norm_num)

noncomputable def iv2796:ℝ:=Real.sqrt iv2795
theorem iv2796_bound:realBounds iv2796 (646527648464500843/1000000000000000000:ℝ) (646527648466399563/1000000000000000000:ℝ):=by
  unfold iv2796
  exact realBounds_sqrt iv2795_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2797:ℝ:=iv2096*iv2096
theorem iv2797_bound:realBounds iv2797 (104329/1000000:ℝ) (104329/1000000:ℝ):=by
  unfold iv2797
  exact realBounds_mul iv2096_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2798:ℝ:=iv2098*iv2098
theorem iv2798_bound:realBounds iv2798 (49/1000000:ℝ) (49/1000000:ℝ):=by
  unfold iv2798
  exact realBounds_mul iv2098_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2799:ℝ:=iv2797+iv2798
theorem iv2799_bound:realBounds iv2799 (52189/500000:ℝ) (52189/500000:ℝ):=by
  unfold iv2799
  exact realBounds_add iv2797_bound iv2798_bound (by norm_num) (by norm_num)

end R533.Actual
