module
public import R533.ActualSecondIntervalData07

@[expose] public section
namespace R533.Actual
noncomputable def iv800:ℝ:=iv794*iv215
theorem iv800_bound:realBounds iv800 (227208076824511683/500000000000000000:ℝ) (454416153649035371/1000000000000000000:ℝ):=by
  unfold iv800
  exact realBounds_mul iv794_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv801:ℝ:=iv799+iv800
theorem iv801_bound:realBounds iv801 (872086017065497411/1000000000000000000:ℝ) (109010752133189701/125000000000000000:ℝ):=by
  unfold iv801
  exact realBounds_add iv799_bound iv800_bound (by norm_num) (by norm_num)

noncomputable def iv802:ℝ:=iv791+iv798
theorem iv802_bound:realBounds iv802 (-1505536541563749589/1000000000000000000:ℝ) (-301107308312735099/200000000000000000:ℝ):=by
  unfold iv802
  exact realBounds_add iv791_bound iv798_bound (by norm_num) (by norm_num)

noncomputable def iv803:ℝ:=iv792+iv801
theorem iv803_bound:realBounds iv803 (91373856085272363/125000000000000000:ℝ) (730990848682253457/1000000000000000000:ℝ):=by
  unfold iv803
  exact realBounds_add iv792_bound iv801_bound (by norm_num) (by norm_num)

noncomputable def iv804:ℝ:=iv131*iv173
theorem iv804_bound:realBounds iv804 (254986007522918717/1000000000000000000:ℝ) (50997201504585221/200000000000000000:ℝ):=by
  unfold iv804
  exact realBounds_mul iv131_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv805:ℝ:=iv134*iv176
theorem iv805_bound:realBounds iv805 (372169309744903917/500000000000000000:ℝ) (744338619489820533/1000000000000000000:ℝ):=by
  unfold iv805
  exact realBounds_mul iv134_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv806:ℝ:=-iv805
theorem iv806_bound:realBounds iv806 (-744338619489820533/1000000000000000000:ℝ) (-372169309744903917/500000000000000000:ℝ):=by
  unfold iv806
  exact realBounds_neg iv805_bound (by norm_num) (by norm_num)

noncomputable def iv807:ℝ:=iv804+iv806
theorem iv807_bound:realBounds iv807 (-61169076495862727/125000000000000000:ℝ) (-489352611966881729/1000000000000000000:ℝ):=by
  unfold iv807
  exact realBounds_add iv804_bound iv806_bound (by norm_num) (by norm_num)

noncomputable def iv808:ℝ:=iv131*iv176
theorem iv808_bound:realBounds iv808 (83533972683294809/200000000000000000:ℝ) (417669863416482237/1000000000000000000:ℝ):=by
  unfold iv808
  exact realBounds_mul iv131_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv809:ℝ:=iv134*iv173
theorem iv809_bound:realBounds iv809 (227208076824511683/500000000000000000:ℝ) (454416153649035371/1000000000000000000:ℝ):=by
  unfold iv809
  exact realBounds_mul iv134_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv810:ℝ:=iv808+iv809
theorem iv810_bound:realBounds iv810 (872086017065497411/1000000000000000000:ℝ) (109010752133189701/125000000000000000:ℝ):=by
  unfold iv810
  exact realBounds_add iv808_bound iv809_bound (by norm_num) (by norm_num)

noncomputable def iv811:ℝ:=iv802+iv807
theorem iv811_bound:realBounds iv811 (-398977830706130281/200000000000000000:ℝ) (-249361144191319653/125000000000000000:ℝ):=by
  unfold iv811
  exact realBounds_add iv802_bound iv807_bound (by norm_num) (by norm_num)

noncomputable def iv812:ℝ:=iv803+iv810
theorem iv812_bound:realBounds iv812 (320615373149535263/200000000000000000:ℝ) (320615373149554213/200000000000000000:ℝ):=by
  unfold iv812
  exact realBounds_add iv803_bound iv810_bound (by norm_num) (by norm_num)

noncomputable def iv813:ℝ:=iv117*iv194
theorem iv813_bound:realBounds iv813 (34196764963958681/125000000000000000:ℝ) (273574119711680813/1000000000000000000:ℝ):=by
  unfold iv813
  exact realBounds_mul iv117_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv814:ℝ:=iv120*iv197
theorem iv814_bound:realBounds iv814 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv814
  exact realBounds_mul iv120_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv815:ℝ:=-iv814
theorem iv815_bound:realBounds iv815 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv815
  exact realBounds_neg iv814_bound (by norm_num) (by norm_num)

noncomputable def iv816:ℝ:=iv813+iv815
theorem iv816_bound:realBounds iv816 (-224750073229880441/500000000000000000:ℝ) (-224750073229865219/500000000000000000:ℝ):=by
  unfold iv816
  exact realBounds_add iv813_bound iv815_bound (by norm_num) (by norm_num)

noncomputable def iv817:ℝ:=iv117*iv197
theorem iv817_bound:realBounds iv817 (-81147564316572351/200000000000000000:ℝ) (-101434455395712503/250000000000000000:ℝ):=by
  unfold iv817
  exact realBounds_mul iv117_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv818:ℝ:=iv120*iv194
theorem iv818_bound:realBounds iv818 (-243771217928743199/500000000000000000:ℝ) (-48754243585746739/100000000000000000:ℝ):=by
  unfold iv818
  exact realBounds_mul iv120_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv819:ℝ:=iv817+iv818
theorem iv819_bound:realBounds iv819 (-893280257440348153/1000000000000000000:ℝ) (-446640128720158701/500000000000000000:ℝ):=by
  unfold iv819
  exact realBounds_add iv817_bound iv818_bound (by norm_num) (by norm_num)

noncomputable def iv820:ℝ:=iv811+iv816
theorem iv820_bound:realBounds iv820 (-2444389299990412287/1000000000000000000:ℝ) (-1222194649995143831/500000000000000000:ℝ):=by
  unfold iv820
  exact realBounds_add iv811_bound iv816_bound (by norm_num) (by norm_num)

noncomputable def iv821:ℝ:=iv812+iv819
theorem iv821_bound:realBounds iv821 (354898304153664081/500000000000000000:ℝ) (709796608307453663/1000000000000000000:ℝ):=by
  unfold iv821
  exact realBounds_add iv812_bound iv819_bound (by norm_num) (by norm_num)

noncomputable def iv822:ℝ:=(-1:ℝ)*iv124
theorem iv822_bound:realBounds iv822 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv822
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv823:ℝ:=(-1:ℝ)*iv127
theorem iv823_bound:realBounds iv823 (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=by
  unfold iv823
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv824:ℝ:=iv822*iv173
theorem iv824_bound:realBounds iv824 (244665402982827539/1000000000000000000:ℝ) (61166350745708993/250000000000000000:ℝ):=by
  unfold iv824
  exact realBounds_mul iv822_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv825:ℝ:=iv823*iv176
theorem iv825_bound:realBounds iv825 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv825
  exact realBounds_mul iv823_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv826:ℝ:=-iv825
theorem iv826_bound:realBounds iv826 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv826
  exact realBounds_neg iv825_bound (by norm_num) (by norm_num)

noncomputable def iv827:ℝ:=iv824+iv826
theorem iv827_bound:realBounds iv827 (-63613745210232083/125000000000000000:ℝ) (-508909961681833101/1000000000000000000:ℝ):=by
  unfold iv827
  exact realBounds_add iv824_bound iv826_bound (by norm_num) (by norm_num)

noncomputable def iv828:ℝ:=iv822*iv176
theorem iv828_bound:realBounds iv828 (400764600533576923/1000000000000000000:ℝ) (80152920106717397/200000000000000000:ℝ):=by
  unfold iv828
  exact realBounds_mul iv822_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv829:ℝ:=iv823*iv173
theorem iv829_bound:realBounds iv829 (460055154642245501/1000000000000000000:ℝ) (115013788660564761/250000000000000000:ℝ):=by
  unfold iv829
  exact realBounds_mul iv823_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv830:ℝ:=iv828+iv829
theorem iv830_bound:realBounds iv830 (107602469396977803/125000000000000000:ℝ) (860819755175846029/1000000000000000000:ℝ):=by
  unfold iv830
  exact realBounds_add iv828_bound iv829_bound (by norm_num) (by norm_num)

noncomputable def iv831:ℝ:=iv820+iv827
theorem iv831_bound:realBounds iv831 (-2953299261672268951/1000000000000000000:ℝ) (-2953299261672120763/1000000000000000000:ℝ):=by
  unfold iv831
  exact realBounds_add iv820_bound iv827_bound (by norm_num) (by norm_num)

noncomputable def iv832:ℝ:=iv821+iv830
theorem iv832_bound:realBounds iv832 (785308181741575293/500000000000000000:ℝ) (392654090870824923/250000000000000000:ℝ):=by
  unfold iv832
  exact realBounds_add iv821_bound iv830_bound (by norm_num) (by norm_num)

noncomputable def iv833:ℝ:=iv831*(-1:ℝ)
theorem iv833_bound:realBounds iv833 (2953299261672120763/1000000000000000000:ℝ) (2953299261672268951/1000000000000000000:ℝ):=by
  unfold iv833
  exact realBounds_mul iv831_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv834:ℝ:=iv832*(-1:ℝ)
theorem iv834_bound:realBounds iv834 (-392654090870824923/250000000000000000:ℝ) (-785308181741575293/500000000000000000:ℝ):=by
  unfold iv834
  exact realBounds_mul iv832_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv835:ℝ:=-iv656
theorem iv835_bound:realBounds iv835 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv835
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv836:ℝ:=iv833*iv655
theorem iv836_bound:realBounds iv836 (-27436226671154058591/1000000000000000000:ℝ) (-27436226671150440797/1000000000000000000:ℝ):=by
  unfold iv836
  exact realBounds_mul iv833_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv837:ℝ:=iv834*iv835
theorem iv837_bound:realBounds iv837 (-149239/250000000000000000:ℝ) (149239/250000000000000000:ℝ):=by
  unfold iv837
  exact realBounds_mul iv834_bound iv835_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv838:ℝ:=-iv837
theorem iv838_bound:realBounds iv838 (-149239/250000000000000000:ℝ) (149239/250000000000000000:ℝ):=by
  unfold iv838
  exact realBounds_neg iv837_bound (by norm_num) (by norm_num)

noncomputable def iv839:ℝ:=iv836+iv838
theorem iv839_bound:realBounds iv839 (-27436226671154655547/1000000000000000000:ℝ) (-27436226671149843841/1000000000000000000:ℝ):=by
  unfold iv839
  exact realBounds_add iv836_bound iv838_bound (by norm_num) (by norm_num)

noncomputable def iv840:ℝ:=iv833*iv835
theorem iv840_bound:realBounds iv840 (-561241/500000000000000000:ℝ) (561241/500000000000000000:ℝ):=by
  unfold iv840
  exact realBounds_mul iv833_bound iv835_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv841:ℝ:=iv834*iv655
theorem iv841_bound:realBounds iv841 (1459106671687030651/100000000000000000:ℝ) (7295533358436441789/500000000000000000:ℝ):=by
  unfold iv841
  exact realBounds_mul iv834_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv842:ℝ:=iv840+iv841
theorem iv842_bound:realBounds iv842 (3647766679217296007/250000000000000000:ℝ) (729553335843700303/50000000000000000:ℝ):=by
  unfold iv842
  exact realBounds_add iv840_bound iv841_bound (by norm_num) (by norm_num)

noncomputable def iv843:ℝ:=iv655*iv655
theorem iv843_bound:realBounds iv843 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv843
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv844:ℝ:=iv656*iv656
theorem iv844_bound:realBounds iv844 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv844
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv845:ℝ:=iv843+iv844
theorem iv845_bound:realBounds iv845 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv845
  exact realBounds_add iv843_bound iv844_bound (by norm_num) (by norm_num)

noncomputable def iv846:ℝ:=1/iv845
theorem iv846_bound:realBounds iv846 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv846
  exact realBounds_inv iv845_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv847:ℝ:=iv839*iv846
theorem iv847_bound:realBounds iv847 (-317900002559962417/1000000000000000000:ℝ) (-317900002559854699/1000000000000000000:ℝ):=by
  unfold iv847
  exact realBounds_mul iv839_bound iv846_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv848:ℝ:=iv655*iv655
theorem iv848_bound:realBounds iv848 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv848
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv849:ℝ:=iv656*iv656
theorem iv849_bound:realBounds iv849 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv849
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv850:ℝ:=iv848+iv849
theorem iv850_bound:realBounds iv850 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv850
  exact realBounds_add iv848_bound iv849_bound (by norm_num) (by norm_num)

noncomputable def iv851:ℝ:=1/iv850
theorem iv851_bound:realBounds iv851 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv851
  exact realBounds_inv iv850_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv852:ℝ:=iv842*iv851
theorem iv852_bound:realBounds iv852 (169064798969650959/1000000000000000000:ℝ) (42266199742433617/250000000000000000:ℝ):=by
  unfold iv852
  exact realBounds_mul iv842_bound iv851_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv853:ℝ:=iv74*iv215
theorem iv853_bound:realBounds iv853 (223326898090535761/500000000000000000:ℝ) (446653796181082167/1000000000000000000:ℝ):=by
  unfold iv853
  exact realBounds_mul iv74_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv854:ℝ:=iv93*iv218
theorem iv854_bound:realBounds iv854 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv854
  exact realBounds_mul iv93_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv855:ℝ:=-iv854
theorem iv855_bound:realBounds iv855 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv855
  exact realBounds_neg iv854_bound (by norm_num) (by norm_num)

noncomputable def iv856:ℝ:=iv853+iv855
theorem iv856_bound:realBounds iv856 (443107880232345459/500000000000000000:ℝ) (1772431520929419/2000000000000000:ℝ):=by
  unfold iv856
  exact realBounds_add iv853_bound iv855_bound (by norm_num) (by norm_num)

noncomputable def iv857:ℝ:=iv74*iv218
theorem iv857_bound:realBounds iv857 (-365811896616783179/500000000000000000:ℝ) (-731623793233555767/1000000000000000000:ℝ):=by
  unfold iv857
  exact realBounds_mul iv74_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv858:ℝ:=iv93*iv215
theorem iv858_bound:realBounds iv858 (134175529705204817/500000000000000000:ℝ) (268351059410416991/1000000000000000000:ℝ):=by
  unfold iv858
  exact realBounds_mul iv93_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv859:ℝ:=iv857+iv858
theorem iv859_bound:realBounds iv859 (-115818183455789181/250000000000000000:ℝ) (-57909091727892347/125000000000000000:ℝ):=by
  unfold iv859
  exact realBounds_add iv857_bound iv858_bound (by norm_num) (by norm_num)

noncomputable def iv860:ℝ:=(-1:ℝ)*iv78
theorem iv860_bound:realBounds iv860 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv860
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv861:ℝ:=(-1:ℝ)*iv98
theorem iv861_bound:realBounds iv861 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv861
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv862:ℝ:=iv860*iv194
theorem iv862_bound:realBounds iv862 (56497425084297031/200000000000000000:ℝ) (70621781355373959/250000000000000000:ℝ):=by
  unfold iv862
  exact realBounds_mul iv860_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv863:ℝ:=iv861*iv197
theorem iv863_bound:realBounds iv863 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv863
  exact realBounds_mul iv861_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv864:ℝ:=-iv863
theorem iv864_bound:realBounds iv864 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv864
  exact realBounds_neg iv863_bound (by norm_num) (by norm_num)

noncomputable def iv865:ℝ:=iv862+iv864
theorem iv865_bound:realBounds iv865 (-216504552684186727/500000000000000000:ℝ) (-433009105368346347/1000000000000000000:ℝ):=by
  unfold iv865
  exact realBounds_add iv862_bound iv864_bound (by norm_num) (by norm_num)

noncomputable def iv866:ℝ:=iv860*iv197
theorem iv866_bound:realBounds iv866 (-418956701805403319/1000000000000000000:ℝ) (-209478350902696379/500000000000000000:ℝ):=by
  unfold iv866
  exact realBounds_mul iv860_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv867:ℝ:=iv861*iv194
theorem iv867_bound:realBounds iv867 (-1507602639893607/3125000000000000:ℝ) (-120608211191484271/250000000000000000:ℝ):=by
  unfold iv867
  exact realBounds_mul iv861_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv868:ℝ:=iv866+iv867
theorem iv868_bound:realBounds iv868 (-901389546571357559/1000000000000000000:ℝ) (-450694773285664921/500000000000000000:ℝ):=by
  unfold iv868
  exact realBounds_add iv866_bound iv867_bound (by norm_num) (by norm_num)

noncomputable def iv869:ℝ:=iv856+iv865
theorem iv869_bound:realBounds iv869 (56650831887039683/125000000000000000:ℝ) (453206655096363153/1000000000000000000:ℝ):=by
  unfold iv869
  exact realBounds_add iv856_bound iv865_bound (by norm_num) (by norm_num)

noncomputable def iv870:ℝ:=iv859+iv868
theorem iv870_bound:realBounds iv870 (-1364662280394514283/1000000000000000000:ℝ) (-682331140197234309/500000000000000000:ℝ):=by
  unfold iv870
  exact realBounds_add iv859_bound iv868_bound (by norm_num) (by norm_num)

noncomputable def iv871:ℝ:=(-1:ℝ)*iv78
theorem iv871_bound:realBounds iv871 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv871
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv872:ℝ:=(-1:ℝ)*iv88
theorem iv872_bound:realBounds iv872 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv872
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv873:ℝ:=iv871*iv215
theorem iv873_bound:realBounds iv873 (52658683038999473/200000000000000000:ℝ) (263293415195004011/1000000000000000000:ℝ):=by
  unfold iv873
  exact realBounds_mul iv871_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv874:ℝ:=iv872*iv218
theorem iv874_bound:realBounds iv874 (-736537727301760281/1000000000000000000:ℝ) (-736537727301750241/1000000000000000000:ℝ):=by
  unfold iv874
  exact realBounds_mul iv872_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv875:ℝ:=-iv874
theorem iv875_bound:realBounds iv875 (736537727301750241/1000000000000000000:ℝ) (736537727301760281/1000000000000000000:ℝ):=by
  unfold iv875
  exact realBounds_neg iv874_bound (by norm_num) (by norm_num)

noncomputable def iv876:ℝ:=iv873+iv875
theorem iv876_bound:realBounds iv876 (499915571248373803/500000000000000000:ℝ) (249957785624191073/250000000000000000:ℝ):=by
  unfold iv876
  exact realBounds_add iv873_bound iv875_bound (by norm_num) (by norm_num)

noncomputable def iv877:ℝ:=iv871*iv218
theorem iv877_bound:realBounds iv877 (-43127748785614819/100000000000000000:ℝ) (-431277487856141341/1000000000000000000:ℝ):=by
  unfold iv877
  exact realBounds_mul iv871_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv878:ℝ:=iv872*iv215
theorem iv878_bound:realBounds iv878 (56206716992473201/125000000000000000:ℝ) (224826867969897973/500000000000000000:ℝ):=by
  unfold iv878
  exact realBounds_mul iv872_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv879:ℝ:=iv877+iv878
theorem iv879_bound:realBounds iv879 (9188124041818709/500000000000000000:ℝ) (3675249616730921/200000000000000000:ℝ):=by
  unfold iv879
  exact realBounds_add iv877_bound iv878_bound (by norm_num) (by norm_num)

noncomputable def iv880:ℝ:=iv869+iv876
theorem iv880_bound:realBounds iv880 (145303779759306507/100000000000000000:ℝ) (290607559518625489/200000000000000000:ℝ):=by
  unfold iv880
  exact realBounds_add iv869_bound iv876_bound (by norm_num) (by norm_num)

noncomputable def iv881:ℝ:=iv870+iv879
theorem iv881_bound:realBounds iv881 (-269257206462175373/200000000000000000:ℝ) (-1346286032310814013/1000000000000000000:ℝ):=by
  unfold iv881
  exact realBounds_add iv870_bound iv879_bound (by norm_num) (by norm_num)

noncomputable def iv882:ℝ:=iv78*iv173
theorem iv882_bound:realBounds iv882 (-263293415195004011/1000000000000000000:ℝ) (-52658683038999473/200000000000000000:ℝ):=by
  unfold iv882
  exact realBounds_mul iv78_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv883:ℝ:=iv98*iv176
theorem iv883_bound:realBounds iv883 (736537727301750241/1000000000000000000:ℝ) (736537727301760281/1000000000000000000:ℝ):=by
  unfold iv883
  exact realBounds_mul iv98_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv884:ℝ:=-iv883
theorem iv884_bound:realBounds iv884 (-736537727301760281/1000000000000000000:ℝ) (-736537727301750241/1000000000000000000:ℝ):=by
  unfold iv884
  exact realBounds_neg iv883_bound (by norm_num) (by norm_num)

noncomputable def iv885:ℝ:=iv882+iv884
theorem iv885_bound:realBounds iv885 (-249957785624191073/250000000000000000:ℝ) (-499915571248373803/500000000000000000:ℝ):=by
  unfold iv885
  exact realBounds_add iv882_bound iv884_bound (by norm_num) (by norm_num)

noncomputable def iv886:ℝ:=iv78*iv176
theorem iv886_bound:realBounds iv886 (-43127748785614819/100000000000000000:ℝ) (-431277487856141341/1000000000000000000:ℝ):=by
  unfold iv886
  exact realBounds_mul iv78_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv887:ℝ:=iv98*iv173
theorem iv887_bound:realBounds iv887 (56206716992473201/125000000000000000:ℝ) (224826867969897973/500000000000000000:ℝ):=by
  unfold iv887
  exact realBounds_mul iv98_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv888:ℝ:=iv886+iv887
theorem iv888_bound:realBounds iv888 (9188124041818709/500000000000000000:ℝ) (3675249616730921/200000000000000000:ℝ):=by
  unfold iv888
  exact realBounds_add iv886_bound iv887_bound (by norm_num) (by norm_num)

noncomputable def iv889:ℝ:=iv880+iv885
theorem iv889_bound:realBounds iv889 (226603327548150389/500000000000000000:ℝ) (453206655096379839/1000000000000000000:ℝ):=by
  unfold iv889
  exact realBounds_add iv880_bound iv885_bound (by norm_num) (by norm_num)

noncomputable def iv890:ℝ:=iv881+iv888
theorem iv890_bound:realBounds iv890 (-1327909784227239447/1000000000000000000:ℝ) (-82994361514197463/62500000000000000:ℝ):=by
  unfold iv890
  exact realBounds_add iv881_bound iv888_bound (by norm_num) (by norm_num)

noncomputable def iv891:ℝ:=iv78*iv194
theorem iv891_bound:realBounds iv891 (-70621781355373959/250000000000000000:ℝ) (-56497425084297031/200000000000000000:ℝ):=by
  unfold iv891
  exact realBounds_mul iv78_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv892:ℝ:=iv88*iv197
theorem iv892_bound:realBounds iv892 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv892
  exact realBounds_mul iv88_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv893:ℝ:=-iv892
theorem iv893_bound:realBounds iv893 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv893
  exact realBounds_neg iv892_bound (by norm_num) (by norm_num)

noncomputable def iv894:ℝ:=iv891+iv893
theorem iv894_bound:realBounds iv894 (-199596671242270889/200000000000000000:ℝ) (-498991678105663669/500000000000000000:ℝ):=by
  unfold iv894
  exact realBounds_add iv891_bound iv893_bound (by norm_num) (by norm_num)

noncomputable def iv895:ℝ:=iv78*iv197
theorem iv895_bound:realBounds iv895 (209478350902696379/500000000000000000:ℝ) (418956701805403319/1000000000000000000:ℝ):=by
  unfold iv895
  exact realBounds_mul iv78_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv896:ℝ:=iv88*iv194
theorem iv896_bound:realBounds iv896 (-1507602639893607/3125000000000000:ℝ) (-120608211191484271/250000000000000000:ℝ):=by
  unfold iv896
  exact realBounds_mul iv88_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv897:ℝ:=iv895+iv896
theorem iv897_bound:realBounds iv897 (-31738071480280741/500000000000000000:ℝ) (-12695228592106753/200000000000000000:ℝ):=by
  unfold iv897
  exact realBounds_add iv895_bound iv896_bound (by norm_num) (by norm_num)

noncomputable def iv898:ℝ:=iv889+iv894
theorem iv898_bound:realBounds iv898 (-544776701115053667/1000000000000000000:ℝ) (-544776701114947499/1000000000000000000:ℝ):=by
  unfold iv898
  exact realBounds_add iv889_bound iv894_bound (by norm_num) (by norm_num)

noncomputable def iv899:ℝ:=iv890+iv897
theorem iv899_bound:realBounds iv899 (-1391385927187800929/1000000000000000000:ℝ) (-1391385927187693173/1000000000000000000:ℝ):=by
  unfold iv899
  exact realBounds_add iv890_bound iv897_bound (by norm_num) (by norm_num)

end R533.Actual
