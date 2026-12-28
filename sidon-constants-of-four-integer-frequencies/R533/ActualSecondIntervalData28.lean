module
public import R533.ActualSecondIntervalData27

@[expose] public section
namespace R533.Actual
noncomputable def iv2800:ℝ:=iv2796*iv2799
theorem iv2800_bound:realBounds iv2800 (16870815722856917/250000000000000000:ℝ) (33741631445812927/500000000000000000:ℝ):=by
  unfold iv2800
  exact realBounds_mul iv2796_bound iv2799_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2801:ℝ:=iv2792+iv2800
theorem iv2801_bound:realBounds iv2801 (147147971159890917/1000000000000000000:ℝ) (147147971160294271/1000000000000000000:ℝ):=by
  unfold iv2801
  exact realBounds_add iv2792_bound iv2800_bound (by norm_num) (by norm_num)

noncomputable def iv2802:ℝ:=iv2711*iv2711
theorem iv2802_bound:realBounds iv2802 (758571784059021/125000000000000000:ℝ) (1213714854510597/200000000000000000:ℝ):=by
  unfold iv2802
  exact realBounds_mul iv2711_bound iv2711_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2803:ℝ:=iv2716*iv2716
theorem iv2803_bound:realBounds iv2803 (98794865716818033/500000000000000000:ℝ) (197589731434642999/1000000000000000000:ℝ):=by
  unfold iv2803
  exact realBounds_mul iv2716_bound iv2716_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2804:ℝ:=iv2802+iv2803
theorem iv2804_bound:realBounds iv2804 (101829152853054117/500000000000000000:ℝ) (12728644106699749/62500000000000000:ℝ):=by
  unfold iv2804
  exact realBounds_add iv2802_bound iv2803_bound (by norm_num) (by norm_num)

noncomputable def iv2805:ℝ:=Real.sqrt iv2804
theorem iv2805_bound:realBounds iv2805 (225642585578447621/500000000000000000:ℝ) (451285171158100413/1000000000000000000:ℝ):=by
  unfold iv2805
  exact realBounds_sqrt iv2804_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2806:ℝ:=iv2100*iv2100
theorem iv2806_bound:realBounds iv2806 (14641/1000000:ℝ) (14641/1000000:ℝ):=by
  unfold iv2806
  exact realBounds_mul iv2100_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2807:ℝ:=iv2102*iv2102
theorem iv2807_bound:realBounds iv2807 (3249/62500:ℝ) (3249/62500:ℝ):=by
  unfold iv2807
  exact realBounds_mul iv2102_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2808:ℝ:=iv2806+iv2807
theorem iv2808_bound:realBounds iv2808 (533/8000:ℝ) (533/8000:ℝ):=by
  unfold iv2808
  exact realBounds_add iv2806_bound iv2807_bound (by norm_num) (by norm_num)

noncomputable def iv2809:ℝ:=iv2805*iv2808
theorem iv2809_bound:realBounds iv2809 (6013374905665629/200000000000000000:ℝ) (30066874528408441/1000000000000000000:ℝ):=by
  unfold iv2809
  exact realBounds_mul iv2805_bound iv2808_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2810:ℝ:=iv2801+iv2809
theorem iv2810_bound:realBounds iv2810 (88607422844109531/500000000000000000:ℝ) (22151855711087839/125000000000000000:ℝ):=by
  unfold iv2810
  exact realBounds_add iv2801_bound iv2809_bound (by norm_num) (by norm_num)

noncomputable def iv2811:ℝ:=iv2729*iv2729
theorem iv2811_bound:realBounds iv2811 (197754278539217573/1000000000000000000:ℝ) (197754278540323073/1000000000000000000:ℝ):=by
  unfold iv2811
  exact realBounds_mul iv2729_bound iv2729_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2812:ℝ:=iv2734*iv2734
theorem iv2812_bound:realBounds iv2812 (89375945620326787/1000000000000000000:ℝ) (4468797281045691/50000000000000000:ℝ):=by
  unfold iv2812
  exact realBounds_mul iv2734_bound iv2734_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2813:ℝ:=iv2811+iv2812
theorem iv2813_bound:realBounds iv2813 (7178255603988609/25000000000000000:ℝ) (287130224161236893/1000000000000000000:ℝ):=by
  unfold iv2813
  exact realBounds_add iv2811_bound iv2812_bound (by norm_num) (by norm_num)

noncomputable def iv2814:ℝ:=Real.sqrt iv2813
theorem iv2814_bound:realBounds iv2814 (535845336043474731/1000000000000000000:ℝ) (535845336045054043/1000000000000000000:ℝ):=by
  unfold iv2814
  exact realBounds_sqrt iv2813_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2815:ℝ:=iv2104*iv2104
theorem iv2815_bound:realBounds iv2815 (81/1000000:ℝ) (81/1000000:ℝ):=by
  unfold iv2815
  exact realBounds_mul iv2104_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2816:ℝ:=iv2106*iv2106
theorem iv2816_bound:realBounds iv2816 (1089/10000:ℝ) (1089/10000:ℝ):=by
  unfold iv2816
  exact realBounds_mul iv2106_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2817:ℝ:=iv2815+iv2816
theorem iv2817_bound:realBounds iv2817 (108981/1000000:ℝ) (108981/1000000:ℝ):=by
  unfold iv2817
  exact realBounds_add iv2815_bound iv2816_bound (by norm_num) (by norm_num)

noncomputable def iv2818:ℝ:=iv2814*iv2817
theorem iv2818_bound:realBounds iv2818 (58396960567353919/1000000000000000000:ℝ) (11679392113505207/200000000000000000:ℝ):=by
  unfold iv2818
  exact realBounds_mul iv2814_bound iv2817_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2819:ℝ:=iv2810+iv2818
theorem iv2819_bound:realBounds iv2819 (235611806255572981/1000000000000000000:ℝ) (235611806256228747/1000000000000000000:ℝ):=by
  unfold iv2819
  exact realBounds_add iv2810_bound iv2818_bound (by norm_num) (by norm_num)

noncomputable def iv2820:ℝ:=iv2819*(100:ℝ)
theorem iv2820_bound:realBounds iv2820 (235611806255572981/10000000000000000:ℝ) (235611806256228747/10000000000000000:ℝ):=by
  unfold iv2820
  exact realBounds_mul iv2819_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivRQuad3:ℝ:=iv2820
theorem ivRQuad3_bound:realBounds ivRQuad3 (235611806255572981/10000000000000000:ℝ) (235611806256228747/10000000000000000:ℝ):=iv2820_bound

theorem ivRQuad3_bound_raw:iv2820 < (54:ℝ):=realBounds_lt iv2820_bound (by norm_num)

noncomputable def iv2823:ℝ:=iv18*(-1:ℝ)
theorem iv2823_bound:realBounds iv2823 (903637113914483003/500000000000000000:ℝ) (1807274227828967017/1000000000000000000:ℝ):=by
  unfold iv2823
  exact realBounds_mul iv18_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2824:ℝ:=iv19*(-1:ℝ)
theorem iv2824_bound:realBounds iv2824 (1273841165332907/2000000000000000:ℝ) (796150728333067/1250000000000000:ℝ):=by
  unfold iv2824
  exact realBounds_mul iv19_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2825:ℝ:=iv2092*iv2092
theorem iv2825_bound:realBounds iv2825 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2825
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2826:ℝ:=iv17*iv2096
theorem iv2826_bound:realBounds iv2826 (-454646213147438309/1000000000000000000:ℝ) (-454646213147437197/1000000000000000000:ℝ):=by
  unfold iv2826
  exact realBounds_mul iv17_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2827:ℝ:=iv2826*iv2096
theorem iv2827_bound:realBounds iv2827 (73425363423311107/500000000000000000:ℝ) (73425363423311287/500000000000000000:ℝ):=by
  unfold iv2827
  exact realBounds_mul iv2826_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2828:ℝ:=iv2825+iv2827
theorem iv2828_bound:realBounds iv2828 (100569863423311107/500000000000000000:ℝ) (100569863423311287/500000000000000000:ℝ):=by
  unfold iv2828
  exact realBounds_add iv2825_bound iv2827_bound (by norm_num) (by norm_num)

noncomputable def iv2829:ℝ:=iv2823*iv2100
theorem iv2829_bound:realBounds iv2829 (109340090783652443/500000000000000000:ℝ) (21868018156730501/100000000000000000:ℝ):=by
  unfold iv2829
  exact realBounds_mul iv2823_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2830:ℝ:=iv2829*iv2100
theorem iv2830_bound:realBounds iv2830 (26460301969643891/1000000000000000000:ℝ) (26460301969643907/1000000000000000000:ℝ):=by
  unfold iv2830
  exact realBounds_mul iv2829_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2831:ℝ:=iv2828+iv2830
theorem iv2831_bound:realBounds iv2831 (45520005763253221/200000000000000000:ℝ) (227600028816266481/1000000000000000000:ℝ):=by
  unfold iv2831
  exact realBounds_add iv2828_bound iv2830_bound (by norm_num) (by norm_num)

noncomputable def iv2832:ℝ:=iv2824*iv2104
theorem iv2832_bound:realBounds iv2832 (5732285243998081/1000000000000000000:ℝ) (5732285243998083/1000000000000000000:ℝ):=by
  unfold iv2832
  exact realBounds_mul iv2824_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2833:ℝ:=iv2832*iv2104
theorem iv2833_bound:realBounds iv2833 (25795283597991/500000000000000000:ℝ) (51590567195983/1000000000000000000:ℝ):=by
  unfold iv2833
  exact realBounds_mul iv2832_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2834:ℝ:=iv2831+iv2833
theorem iv2834_bound:realBounds iv2834 (227651619383462087/1000000000000000000:ℝ) (3557056552866601/15625000000000000:ℝ):=by
  unfold iv2834
  exact realBounds_add iv2831_bound iv2833_bound (by norm_num) (by norm_num)

noncomputable def iv2835:ℝ:=iv2834*(100:ℝ)
theorem iv2835_bound:realBounds iv2835 (227651619383462087/10000000000000000:ℝ) (3557056552866601/156250000000000:ℝ):=by
  unfold iv2835
  exact realBounds_mul iv2834_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2836:ℝ:=Real.sqrt iv38
theorem iv2836_bound:realBounds iv2836 (58663546320060569/20000000000000000:ℝ) (1466588658001515851/500000000000000000:ℝ):=by
  unfold iv2836
  exact realBounds_sqrt iv38_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2837:ℝ:=1/iv2836
theorem iv2837_bound:realBounds iv2837 (13637088962118053/40000000000000000:ℝ) (42615903006618963/125000000000000000:ℝ):=by
  unfold iv2837
  exact realBounds_inv iv2836_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2838:ℝ:=iv2835*iv2837
theorem iv2838_bound:realBounds iv2838 (7761263464756277571/1000000000000000000:ℝ) (7761263464756299053/1000000000000000000:ℝ):=by
  unfold iv2838
  exact realBounds_mul iv2835_bound iv2837_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2839:ℝ:=iv2838+(-7:ℝ)
theorem iv2839_bound:realBounds iv2839 (761263464756277571/1000000000000000000:ℝ) (761263464756299053/1000000000000000000:ℝ):=by
  unfold iv2839
  exact realBounds_add iv2838_bound (realBounds_exact (-7:ℝ)) (by norm_num) (by norm_num)

noncomputable def iv2840:ℝ:=iv2092*iv2094
theorem iv2840_bound:realBounds iv2840 (24931/500000:ℝ) (24931/500000:ℝ):=by
  unfold iv2840
  exact realBounds_mul iv2092_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2841:ℝ:=iv17*iv2096
theorem iv2841_bound:realBounds iv2841 (-454646213147438309/1000000000000000000:ℝ) (-454646213147437197/1000000000000000000:ℝ):=by
  unfold iv2841
  exact realBounds_mul iv17_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2842:ℝ:=iv2841*iv2098
theorem iv2842_bound:realBounds iv2842 (159126174601603/50000000000000000:ℝ) (3182523492032069/1000000000000000000:ℝ):=by
  unfold iv2842
  exact realBounds_mul iv2841_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2843:ℝ:=iv2840+iv2842
theorem iv2843_bound:realBounds iv2843 (2652226174601603/50000000000000000:ℝ) (53044523492032069/1000000000000000000:ℝ):=by
  unfold iv2843
  exact realBounds_add iv2840_bound iv2842_bound (by norm_num) (by norm_num)

noncomputable def iv2844:ℝ:=iv2823*iv2100
theorem iv2844_bound:realBounds iv2844 (109340090783652443/500000000000000000:ℝ) (21868018156730501/100000000000000000:ℝ):=by
  unfold iv2844
  exact realBounds_mul iv2823_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2845:ℝ:=iv2844*iv2102
theorem iv2845_bound:realBounds iv2845 (-49859081397345543/1000000000000000000:ℝ) (-24929540698672757/500000000000000000:ℝ):=by
  unfold iv2845
  exact realBounds_mul iv2844_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2846:ℝ:=iv2843+iv2845
theorem iv2846_bound:realBounds iv2846 (3185442094686517/1000000000000000000:ℝ) (637088418937311/200000000000000000:ℝ):=by
  unfold iv2846
  exact realBounds_add iv2843_bound iv2845_bound (by norm_num) (by norm_num)

noncomputable def iv2847:ℝ:=iv2824*iv2104
theorem iv2847_bound:realBounds iv2847 (5732285243998081/1000000000000000000:ℝ) (5732285243998083/1000000000000000000:ℝ):=by
  unfold iv2847
  exact realBounds_mul iv2824_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2848:ℝ:=iv2847*iv2106
theorem iv2848_bound:realBounds iv2848 (945827065259683/500000000000000000:ℝ) (236456766314921/125000000000000000:ℝ):=by
  unfold iv2848
  exact realBounds_mul iv2847_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2849:ℝ:=iv2846+iv2848
theorem iv2849_bound:realBounds iv2849 (5077096225205883/1000000000000000000:ℝ) (5077096225205923/1000000000000000000:ℝ):=by
  unfold iv2849
  exact realBounds_add iv2846_bound iv2848_bound (by norm_num) (by norm_num)

noncomputable def iv2850:ℝ:=iv2849*(100:ℝ)
theorem iv2850_bound:realBounds iv2850 (5077096225205883/10000000000000000:ℝ) (5077096225205923/10000000000000000:ℝ):=by
  unfold iv2850
  exact realBounds_mul iv2849_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2851:ℝ:=Real.sqrt iv38
theorem iv2851_bound:realBounds iv2851 (58663546320060569/20000000000000000:ℝ) (1466588658001515851/500000000000000000:ℝ):=by
  unfold iv2851
  exact realBounds_sqrt iv38_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2852:ℝ:=1/iv2851
theorem iv2852_bound:realBounds iv2852 (13637088962118053/40000000000000000:ℝ) (42615903006618963/125000000000000000:ℝ):=by
  unfold iv2852
  exact realBounds_inv iv2851_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2853:ℝ:=iv2850*iv2852
theorem iv2853_bound:realBounds iv2853 (173092032230915949/1000000000000000000:ℝ) (86546016115458753/500000000000000000:ℝ):=by
  unfold iv2853
  exact realBounds_mul iv2850_bound iv2852_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2854:ℝ:=iv2094*iv2092
theorem iv2854_bound:realBounds iv2854 (24931/500000:ℝ) (24931/500000:ℝ):=by
  unfold iv2854
  exact realBounds_mul iv2094_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2855:ℝ:=iv17*iv2098
theorem iv2855_bound:realBounds iv2855 (-4926506953610013/500000000000000000:ℝ) (-9853013907220001/1000000000000000000:ℝ):=by
  unfold iv2855
  exact realBounds_mul iv17_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2856:ℝ:=iv2855*iv2096
theorem iv2856_bound:realBounds iv2856 (159126174601603/50000000000000000:ℝ) (3182523492032069/1000000000000000000:ℝ):=by
  unfold iv2856
  exact realBounds_mul iv2855_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2857:ℝ:=iv2854+iv2856
theorem iv2857_bound:realBounds iv2857 (2652226174601603/50000000000000000:ℝ) (53044523492032069/1000000000000000000:ℝ):=by
  unfold iv2857
  exact realBounds_add iv2854_bound iv2856_bound (by norm_num) (by norm_num)

noncomputable def iv2858:ℝ:=iv2823*iv2102
theorem iv2858_bound:realBounds iv2858 (-1287682887328139/3125000000000000:ℝ) (-412058523945004249/1000000000000000000:ℝ):=by
  unfold iv2858
  exact realBounds_mul iv2823_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2859:ℝ:=iv2858*iv2100
theorem iv2859_bound:realBounds iv2859 (-49859081397345543/1000000000000000000:ℝ) (-24929540698672757/500000000000000000:ℝ):=by
  unfold iv2859
  exact realBounds_mul iv2858_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2860:ℝ:=iv2857+iv2859
theorem iv2860_bound:realBounds iv2860 (3185442094686517/1000000000000000000:ℝ) (637088418937311/200000000000000000:ℝ):=by
  unfold iv2860
  exact realBounds_add iv2857_bound iv2859_bound (by norm_num) (by norm_num)

noncomputable def iv2861:ℝ:=iv2824*iv2106
theorem iv2861_bound:realBounds iv2861 (42036758455985931/200000000000000000:ℝ) (26272974034991211/125000000000000000:ℝ):=by
  unfold iv2861
  exact realBounds_mul iv2824_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2862:ℝ:=iv2861*iv2104
theorem iv2862_bound:realBounds iv2862 (945827065259683/500000000000000000:ℝ) (236456766314921/125000000000000000:ℝ):=by
  unfold iv2862
  exact realBounds_mul iv2861_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2863:ℝ:=iv2860+iv2862
theorem iv2863_bound:realBounds iv2863 (5077096225205883/1000000000000000000:ℝ) (5077096225205923/1000000000000000000:ℝ):=by
  unfold iv2863
  exact realBounds_add iv2860_bound iv2862_bound (by norm_num) (by norm_num)

noncomputable def iv2864:ℝ:=iv2863*(100:ℝ)
theorem iv2864_bound:realBounds iv2864 (5077096225205883/10000000000000000:ℝ) (5077096225205923/10000000000000000:ℝ):=by
  unfold iv2864
  exact realBounds_mul iv2863_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2865:ℝ:=Real.sqrt iv38
theorem iv2865_bound:realBounds iv2865 (58663546320060569/20000000000000000:ℝ) (1466588658001515851/500000000000000000:ℝ):=by
  unfold iv2865
  exact realBounds_sqrt iv38_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2866:ℝ:=1/iv2865
theorem iv2866_bound:realBounds iv2866 (13637088962118053/40000000000000000:ℝ) (42615903006618963/125000000000000000:ℝ):=by
  unfold iv2866
  exact realBounds_inv iv2865_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2867:ℝ:=iv2864*iv2866
theorem iv2867_bound:realBounds iv2867 (173092032230915949/1000000000000000000:ℝ) (86546016115458753/500000000000000000:ℝ):=by
  unfold iv2867
  exact realBounds_mul iv2864_bound iv2866_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2868:ℝ:=iv2094*iv2094
theorem iv2868_bound:realBounds iv2868 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2868
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2869:ℝ:=iv17*iv2098
theorem iv2869_bound:realBounds iv2869 (-4926506953610013/500000000000000000:ℝ) (-9853013907220001/1000000000000000000:ℝ):=by
  unfold iv2869
  exact realBounds_mul iv17_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2870:ℝ:=iv2869*iv2098
theorem iv2870_bound:realBounds iv2870 (3448554867527/50000000000000000:ℝ) (68971097350541/1000000000000000000:ℝ):=by
  unfold iv2870
  exact realBounds_mul iv2869_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2871:ℝ:=iv2868+iv2870
theorem iv2871_bound:realBounds iv2871 (2293248554867527/50000000000000000:ℝ) (45864971097350541/1000000000000000000:ℝ):=by
  unfold iv2871
  exact realBounds_add iv2868_bound iv2870_bound (by norm_num) (by norm_num)

noncomputable def iv2872:ℝ:=iv2823*iv2102
theorem iv2872_bound:realBounds iv2872 (-1287682887328139/3125000000000000:ℝ) (-412058523945004249/1000000000000000000:ℝ):=by
  unfold iv2872
  exact realBounds_mul iv2823_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2873:ℝ:=iv2872*iv2102
theorem iv2873_bound:realBounds iv2873 (11743667932432621/125000000000000000:ℝ) (46974671729730511/500000000000000000:ℝ):=by
  unfold iv2873
  exact realBounds_mul iv2872_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2874:ℝ:=iv2871+iv2873
theorem iv2874_bound:realBounds iv2874 (34953578639202877/250000000000000000:ℝ) (139814314556811563/1000000000000000000:ℝ):=by
  unfold iv2874
  exact realBounds_add iv2871_bound iv2873_bound (by norm_num) (by norm_num)

noncomputable def iv2875:ℝ:=iv2824*iv2106
theorem iv2875_bound:realBounds iv2875 (42036758455985931/200000000000000000:ℝ) (26272974034991211/125000000000000000:ℝ):=by
  unfold iv2875
  exact realBounds_mul iv2824_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2876:ℝ:=iv2875*iv2106
theorem iv2876_bound:realBounds iv2876 (34680325726188393/500000000000000000:ℝ) (34680325726188399/500000000000000000:ℝ):=by
  unfold iv2876
  exact realBounds_mul iv2875_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2877:ℝ:=iv2874+iv2876
theorem iv2877_bound:realBounds iv2877 (104587483004594147/500000000000000000:ℝ) (209174966009188361/1000000000000000000:ℝ):=by
  unfold iv2877
  exact realBounds_add iv2874_bound iv2876_bound (by norm_num) (by norm_num)

noncomputable def iv2878:ℝ:=iv2877*(100:ℝ)
theorem iv2878_bound:realBounds iv2878 (104587483004594147/5000000000000000:ℝ) (209174966009188361/10000000000000000:ℝ):=by
  unfold iv2878
  exact realBounds_mul iv2877_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2879:ℝ:=Real.sqrt iv38
theorem iv2879_bound:realBounds iv2879 (58663546320060569/20000000000000000:ℝ) (1466588658001515851/500000000000000000:ℝ):=by
  unfold iv2879
  exact realBounds_sqrt iv38_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2880:ℝ:=1/iv2879
theorem iv2880_bound:realBounds iv2880 (13637088962118053/40000000000000000:ℝ) (42615903006618963/125000000000000000:ℝ):=by
  unfold iv2880
  exact realBounds_inv iv2879_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2881:ℝ:=iv2878*iv2880
theorem iv2881_bound:realBounds iv2881 (7131344050288301517/1000000000000000000:ℝ) (713134405028831173/100000000000000000:ℝ):=by
  unfold iv2881
  exact realBounds_mul iv2878_bound iv2880_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2882:ℝ:=iv2881+(-7:ℝ)
theorem iv2882_bound:realBounds iv2882 (131344050288301517/1000000000000000000:ℝ) (13134405028831173/100000000000000000:ℝ):=by
  unfold iv2882
  exact realBounds_add iv2881_bound (realBounds_exact (-7:ℝ)) (by norm_num) (by norm_num)

noncomputable def ivGram00:ℝ:=iv2839
theorem ivGram00_bound:realBounds ivGram00 (761263464756277571/1000000000000000000:ℝ) (761263464756299053/1000000000000000000:ℝ):=iv2839_bound

noncomputable def ivGram01:ℝ:=iv2853
theorem ivGram01_bound:realBounds ivGram01 (173092032230915949/1000000000000000000:ℝ) (86546016115458753/500000000000000000:ℝ):=iv2853_bound

noncomputable def ivGram10:ℝ:=iv2867
theorem ivGram10_bound:realBounds ivGram10 (173092032230915949/1000000000000000000:ℝ) (86546016115458753/500000000000000000:ℝ):=iv2867_bound

noncomputable def ivGram11:ℝ:=iv2882
theorem ivGram11_bound:realBounds ivGram11 (131344050288301517/1000000000000000000:ℝ) (13134405028831173/100000000000000000:ℝ):=iv2882_bound

theorem ivGram_positive_raw:(0:ℝ) < iv2839:=realBounds_gt iv2839_bound (by norm_num)

noncomputable def iv2888:ℝ:=iv2839*iv2882
theorem iv2888_bound:realBounds iv2888 (9998742679759517/100000000000000000:ℝ) (12498428349700721/125000000000000000:ℝ):=by
  unfold iv2888
  exact realBounds_mul iv2839_bound iv2882_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2889:ℝ:=iv2853*iv2853
theorem iv2889_bound:realBounds iv2889 (5992170324365689/200000000000000000:ℝ) (5992170324365797/200000000000000000:ℝ):=by
  unfold iv2889
  exact realBounds_mul iv2853_bound iv2853_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2890:ℝ:=-iv2889
theorem iv2890_bound:realBounds iv2890 (-5992170324365797/200000000000000000:ℝ) (-5992170324365689/200000000000000000:ℝ):=by
  unfold iv2890
  exact realBounds_neg iv2889_bound (by norm_num) (by norm_num)

noncomputable def iv2891:ℝ:=iv2888+iv2890
theorem iv2891_bound:realBounds iv2891 (14005315035153237/200000000000000000:ℝ) (70026575175777323/1000000000000000000:ℝ):=by
  unfold iv2891
  exact realBounds_add iv2888_bound iv2890_bound (by norm_num) (by norm_num)

theorem ivGram_det_positive_raw:(0:ℝ) < iv2891:=realBounds_gt iv2891_bound (by norm_num)

end R533.Actual
