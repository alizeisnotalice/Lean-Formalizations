module
public import R533.ActualSecondIntervalData08

@[expose] public section
namespace R533.Actual
noncomputable def iv900:ℝ:=(-1:ℝ)*iv74
theorem iv900_bound:realBounds iv900 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv900
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv901:ℝ:=(-1:ℝ)*iv93
theorem iv901_bound:realBounds iv901 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv901
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv902:ℝ:=iv900*iv173
theorem iv902_bound:realBounds iv902 (-446653796181082167/1000000000000000000:ℝ) (-223326898090535761/500000000000000000:ℝ):=by
  unfold iv902
  exact realBounds_mul iv900_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv903:ℝ:=iv901*iv176
theorem iv903_bound:realBounds iv903 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv903
  exact realBounds_mul iv901_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv904:ℝ:=-iv903
theorem iv904_bound:realBounds iv904 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv904
  exact realBounds_neg iv903_bound (by norm_num) (by norm_num)

noncomputable def iv905:ℝ:=iv902+iv904
theorem iv905_bound:realBounds iv905 (-7091831897462771/1000000000000000000:ℝ) (-7091831897444189/1000000000000000000:ℝ):=by
  unfold iv905
  exact realBounds_add iv902_bound iv904_bound (by norm_num) (by norm_num)

noncomputable def iv906:ℝ:=iv900*iv176
theorem iv906_bound:realBounds iv906 (-365811896616783179/500000000000000000:ℝ) (-731623793233555767/1000000000000000000:ℝ):=by
  unfold iv906
  exact realBounds_mul iv900_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv907:ℝ:=iv901*iv173
theorem iv907_bound:realBounds iv907 (-268351059410416991/1000000000000000000:ℝ) (-134175529705204817/500000000000000000:ℝ):=by
  unfold iv907
  exact realBounds_mul iv901_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv908:ℝ:=iv906+iv907
theorem iv908_bound:realBounds iv908 (-999974852643983349/1000000000000000000:ℝ) (-999974852643965401/1000000000000000000:ℝ):=by
  unfold iv908
  exact realBounds_add iv906_bound iv907_bound (by norm_num) (by norm_num)

noncomputable def iv909:ℝ:=iv898+iv905
theorem iv909_bound:realBounds iv909 (-275934266506258219/500000000000000000:ℝ) (-68983566626548961/125000000000000000:ℝ):=by
  unfold iv909
  exact realBounds_add iv898_bound iv905_bound (by norm_num) (by norm_num)

noncomputable def iv910:ℝ:=iv899+iv908
theorem iv910_bound:realBounds iv910 (-1195680389915892139/500000000000000000:ℝ) (-1195680389915829287/500000000000000000:ℝ):=by
  unfold iv910
  exact realBounds_add iv899_bound iv908_bound (by norm_num) (by norm_num)

noncomputable def iv911:ℝ:=-iv656
theorem iv911_bound:realBounds iv911 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv911
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv912:ℝ:=iv909*iv655
theorem iv912_bound:realBounds iv912 (5126872972510919059/1000000000000000000:ℝ) (2563436486256248389/500000000000000000:ℝ):=by
  unfold iv912
  exact realBounds_mul iv909_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv913:ℝ:=iv910*iv911
theorem iv913_bound:realBounds iv913 (-454451/500000000000000000:ℝ) (454451/500000000000000000:ℝ):=by
  unfold iv913
  exact realBounds_mul iv910_bound iv911_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv914:ℝ:=-iv913
theorem iv914_bound:realBounds iv914 (-454451/500000000000000000:ℝ) (454451/500000000000000000:ℝ):=by
  unfold iv914
  exact realBounds_neg iv913_bound (by norm_num) (by norm_num)

noncomputable def iv915:ℝ:=iv912+iv914
theorem iv915_bound:realBounds iv915 (5126872972510010157/1000000000000000000:ℝ) (64085912156417571/12500000000000000:ℝ):=by
  unfold iv915
  exact realBounds_add iv912_bound iv914_bound (by norm_num) (by norm_num)

noncomputable def iv916:ℝ:=iv909*iv911
theorem iv916_bound:realBounds iv916 (-209753/1000000000000000000:ℝ) (209753/1000000000000000000:ℝ):=by
  unfold iv916
  exact realBounds_mul iv909_bound iv911_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv917:ℝ:=iv910*iv655
theorem iv917_bound:realBounds iv917 (4443160722615896473/200000000000000000:ℝ) (11107901806541232427/500000000000000000:ℝ):=by
  unfold iv917
  exact realBounds_mul iv910_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv918:ℝ:=iv916+iv917
theorem iv918_bound:realBounds iv918 (5553950903269818153/250000000000000000:ℝ) (22215803613082674607/1000000000000000000:ℝ):=by
  unfold iv918
  exact realBounds_add iv916_bound iv917_bound (by norm_num) (by norm_num)

noncomputable def iv919:ℝ:=iv655*iv655
theorem iv919_bound:realBounds iv919 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv919
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv920:ℝ:=iv656*iv656
theorem iv920_bound:realBounds iv920 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv920
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv921:ℝ:=iv919+iv920
theorem iv921_bound:realBounds iv921 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv921
  exact realBounds_add iv919_bound iv920_bound (by norm_num) (by norm_num)

noncomputable def iv922:ℝ:=1/iv921
theorem iv922_bound:realBounds iv922 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv922
  exact realBounds_inv iv921_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv923:ℝ:=iv915*iv922
theorem iv923_bound:realBounds iv923 (59404412662868421/1000000000000000000:ℝ) (14851103165729369/250000000000000000:ℝ):=by
  unfold iv923
  exact realBounds_mul iv915_bound iv922_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv924:ℝ:=iv655*iv655
theorem iv924_bound:realBounds iv924 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv924
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv925:ℝ:=iv656*iv656
theorem iv925_bound:realBounds iv925 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv925
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv926:ℝ:=iv924+iv925
theorem iv926_bound:realBounds iv926 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv926
  exact realBounds_add iv924_bound iv925_bound (by norm_num) (by norm_num)

noncomputable def iv927:ℝ:=1/iv926
theorem iv927_bound:realBounds iv927 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv927
  exact realBounds_inv iv926_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv928:ℝ:=iv918*iv927
theorem iv928_bound:realBounds iv928 (128705818590088701/500000000000000000:ℝ) (257411637180258899/1000000000000000000:ℝ):=by
  unfold iv928
  exact realBounds_mul iv918_bound iv927_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv929:ℝ:=iv74*iv131
theorem iv929_bound:realBounds iv929 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv929
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv930:ℝ:=iv93*iv134
theorem iv930_bound:realBounds iv930 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv930
  exact realBounds_mul iv93_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv931:ℝ:=-iv930
theorem iv931_bound:realBounds iv931 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv931
  exact realBounds_neg iv930_bound (by norm_num) (by norm_num)

noncomputable def iv932:ℝ:=iv929+iv931
theorem iv932_bound:realBounds iv932 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv932
  exact realBounds_add iv929_bound iv931_bound (by norm_num) (by norm_num)

noncomputable def iv933:ℝ:=iv74*iv134
theorem iv933_bound:realBounds iv933 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv933
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv934:ℝ:=iv93*iv131
theorem iv934_bound:realBounds iv934 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv934
  exact realBounds_mul iv93_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv935:ℝ:=iv933+iv934
theorem iv935_bound:realBounds iv935 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv935
  exact realBounds_add iv933_bound iv934_bound (by norm_num) (by norm_num)

noncomputable def iv936:ℝ:=(-1:ℝ)*iv78
theorem iv936_bound:realBounds iv936 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv936
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv937:ℝ:=(-1:ℝ)*iv98
theorem iv937_bound:realBounds iv937 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv937
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv938:ℝ:=iv936*iv124
theorem iv938_bound:realBounds iv938 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv938
  exact realBounds_mul iv936_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv939:ℝ:=iv937*iv127
theorem iv939_bound:realBounds iv939 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv939
  exact realBounds_mul iv937_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv940:ℝ:=-iv939
theorem iv940_bound:realBounds iv940 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv940
  exact realBounds_neg iv939_bound (by norm_num) (by norm_num)

noncomputable def iv941:ℝ:=iv938+iv940
theorem iv941_bound:realBounds iv941 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv941
  exact realBounds_add iv938_bound iv940_bound (by norm_num) (by norm_num)

noncomputable def iv942:ℝ:=iv936*iv127
theorem iv942_bound:realBounds iv942 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv942
  exact realBounds_mul iv936_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv943:ℝ:=iv937*iv124
theorem iv943_bound:realBounds iv943 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv943
  exact realBounds_mul iv937_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv944:ℝ:=iv942+iv943
theorem iv944_bound:realBounds iv944 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv944
  exact realBounds_add iv942_bound iv943_bound (by norm_num) (by norm_num)

noncomputable def iv945:ℝ:=iv932+iv941
theorem iv945_bound:realBounds iv945 (-1028820069029922649/1000000000000000000:ℝ) (-205764013805980739/200000000000000000:ℝ):=by
  unfold iv945
  exact realBounds_add iv932_bound iv941_bound (by norm_num) (by norm_num)

noncomputable def iv946:ℝ:=iv935+iv944
theorem iv946_bound:realBounds iv946 (958623472693493143/1000000000000000000:ℝ) (191724694538702369/200000000000000000:ℝ):=by
  unfold iv946
  exact realBounds_add iv935_bound iv944_bound (by norm_num) (by norm_num)

noncomputable def iv947:ℝ:=(-1:ℝ)*iv78
theorem iv947_bound:realBounds iv947 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv947
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv948:ℝ:=(-1:ℝ)*iv88
theorem iv948_bound:realBounds iv948 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv948
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv949:ℝ:=iv947*iv131
theorem iv949_bound:realBounds iv949 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv949
  exact realBounds_mul iv947_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv950:ℝ:=iv948*iv134
theorem iv950_bound:realBounds iv950 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv950
  exact realBounds_mul iv948_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv951:ℝ:=-iv950
theorem iv951_bound:realBounds iv951 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv951
  exact realBounds_neg iv950_bound (by norm_num) (by norm_num)

noncomputable def iv952:ℝ:=iv949+iv951
theorem iv952_bound:realBounds iv952 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv952
  exact realBounds_add iv949_bound iv951_bound (by norm_num) (by norm_num)

noncomputable def iv953:ℝ:=iv947*iv134
theorem iv953_bound:realBounds iv953 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv953
  exact realBounds_mul iv947_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv954:ℝ:=iv948*iv131
theorem iv954_bound:realBounds iv954 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv954
  exact realBounds_mul iv948_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv955:ℝ:=iv953+iv954
theorem iv955_bound:realBounds iv955 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv955
  exact realBounds_add iv953_bound iv954_bound (by norm_num) (by norm_num)

noncomputable def iv956:ℝ:=iv945+iv952
theorem iv956_bound:realBounds iv956 (-191764464892053717/125000000000000000:ℝ) (-1534115719136403813/1000000000000000000:ℝ):=by
  unfold iv956
  exact realBounds_add iv945_bound iv952_bound (by norm_num) (by norm_num)

noncomputable def iv957:ℝ:=iv946+iv955
theorem iv957_bound:realBounds iv957 (1821569766493657623/1000000000000000000:ℝ) (910784883246841693/500000000000000000:ℝ):=by
  unfold iv957
  exact realBounds_add iv946_bound iv955_bound (by norm_num) (by norm_num)

noncomputable def iv958:ℝ:=iv78*iv117
theorem iv958_bound:realBounds iv958 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv958
  exact realBounds_mul iv78_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv959:ℝ:=iv98*iv120
theorem iv959_bound:realBounds iv959 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv959
  exact realBounds_mul iv98_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv960:ℝ:=-iv959
theorem iv960_bound:realBounds iv960 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv960
  exact realBounds_neg iv959_bound (by norm_num) (by norm_num)

noncomputable def iv961:ℝ:=iv958+iv960
theorem iv961_bound:realBounds iv961 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv961
  exact realBounds_add iv958_bound iv960_bound (by norm_num) (by norm_num)

noncomputable def iv962:ℝ:=iv78*iv120
theorem iv962_bound:realBounds iv962 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv962
  exact realBounds_mul iv78_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv963:ℝ:=iv98*iv117
theorem iv963_bound:realBounds iv963 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv963
  exact realBounds_mul iv98_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv964:ℝ:=iv962+iv963
theorem iv964_bound:realBounds iv964 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv964
  exact realBounds_add iv962_bound iv963_bound (by norm_num) (by norm_num)

noncomputable def iv965:ℝ:=iv956+iv961
theorem iv965_bound:realBounds iv965 (-514410034514964809/500000000000000000:ℝ) (-514410034514948363/500000000000000000:ℝ):=by
  unfold iv965
  exact realBounds_add iv956_bound iv961_bound (by norm_num) (by norm_num)

noncomputable def iv966:ℝ:=iv957+iv964
theorem iv966_bound:realBounds iv966 (2684516060293822103/1000000000000000000:ℝ) (2684516060293854927/1000000000000000000:ℝ):=by
  unfold iv966
  exact realBounds_add iv957_bound iv964_bound (by norm_num) (by norm_num)

noncomputable def iv967:ℝ:=iv78*iv124
theorem iv967_bound:realBounds iv967 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv967
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv968:ℝ:=iv88*iv127
theorem iv968_bound:realBounds iv968 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv968
  exact realBounds_mul iv88_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv969:ℝ:=-iv968
theorem iv969_bound:realBounds iv969 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv969
  exact realBounds_neg iv968_bound (by norm_num) (by norm_num)

noncomputable def iv970:ℝ:=iv967+iv969
theorem iv970_bound:realBounds iv970 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv970
  exact realBounds_add iv967_bound iv969_bound (by norm_num) (by norm_num)

noncomputable def iv971:ℝ:=iv78*iv127
theorem iv971_bound:realBounds iv971 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv971
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv972:ℝ:=iv88*iv124
theorem iv972_bound:realBounds iv972 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv972
  exact realBounds_mul iv88_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv973:ℝ:=iv971+iv972
theorem iv973_bound:realBounds iv973 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv973
  exact realBounds_add iv971_bound iv972_bound (by norm_num) (by norm_num)

noncomputable def iv974:ℝ:=iv965+iv970
theorem iv974_bound:realBounds iv974 (-1553462734822688689/1000000000000000000:ℝ) (-776731367411322639/500000000000000000:ℝ):=by
  unfold iv974
  exact realBounds_add iv965_bound iv970_bound (by norm_num) (by norm_num)

noncomputable def iv975:ℝ:=iv966+iv973
theorem iv975_bound:realBounds iv975 (3535838603886944547/1000000000000000000:ℝ) (3535838603886987903/1000000000000000000:ℝ):=by
  unfold iv975
  exact realBounds_add iv966_bound iv973_bound (by norm_num) (by norm_num)

noncomputable def iv976:ℝ:=(-1:ℝ)*iv74
theorem iv976_bound:realBounds iv976 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv976
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv977:ℝ:=(-1:ℝ)*iv93
theorem iv977_bound:realBounds iv977 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv977
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv978:ℝ:=iv976*iv117
theorem iv978_bound:realBounds iv978 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv978
  exact realBounds_mul iv976_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv979:ℝ:=iv977*iv120
theorem iv979_bound:realBounds iv979 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv979
  exact realBounds_mul iv977_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv980:ℝ:=-iv979
theorem iv980_bound:realBounds iv980 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv980
  exact realBounds_neg iv979_bound (by norm_num) (by norm_num)

noncomputable def iv981:ℝ:=iv978+iv980
theorem iv981_bound:realBounds iv981 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv981
  exact realBounds_add iv978_bound iv980_bound (by norm_num) (by norm_num)

noncomputable def iv982:ℝ:=iv976*iv120
theorem iv982_bound:realBounds iv982 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv982
  exact realBounds_mul iv976_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv983:ℝ:=iv977*iv117
theorem iv983_bound:realBounds iv983 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv983
  exact realBounds_mul iv977_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv984:ℝ:=iv982+iv983
theorem iv984_bound:realBounds iv984 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv984
  exact realBounds_add iv982_bound iv983_bound (by norm_num) (by norm_num)

noncomputable def iv985:ℝ:=iv974+iv981
theorem iv985_bound:realBounds iv985 (-2422056414767995319/1000000000000000000:ℝ) (-2422056414767943473/1000000000000000000:ℝ):=by
  unfold iv985
  exact realBounds_add iv974_bound iv981_bound (by norm_num) (by norm_num)

noncomputable def iv986:ℝ:=iv975+iv984
theorem iv986_bound:realBounds iv986 (2015681798681312679/500000000000000000:ℝ) (1007840899340669221/250000000000000000:ℝ):=by
  unfold iv986
  exact realBounds_add iv975_bound iv984_bound (by norm_num) (by norm_num)

noncomputable def iv987:ℝ:=iv985*(-1:ℝ)
theorem iv987_bound:realBounds iv987 (2422056414767943473/1000000000000000000:ℝ) (2422056414767995319/1000000000000000000:ℝ):=by
  unfold iv987
  exact realBounds_mul iv985_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv988:ℝ:=iv986*(-1:ℝ)
theorem iv988_bound:realBounds iv988 (-1007840899340669221/250000000000000000:ℝ) (-2015681798681312679/500000000000000000:ℝ):=by
  unfold iv988
  exact realBounds_mul iv986_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv989:ℝ:=-iv656
theorem iv989_bound:realBounds iv989 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv989
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv990:ℝ:=iv987*iv655
theorem iv990_bound:realBounds iv990 (-22500966857070143919/1000000000000000000:ℝ) (-562524171426695607/25000000000000000:ℝ):=by
  unfold iv990
  exact realBounds_mul iv987_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv991:ℝ:=iv988*iv989
theorem iv991_bound:realBounds iv991 (-1532229/1000000000000000000:ℝ) (1532229/1000000000000000000:ℝ):=by
  unfold iv991
  exact realBounds_mul iv988_bound iv989_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv992:ℝ:=-iv991
theorem iv992_bound:realBounds iv992 (-1532229/1000000000000000000:ℝ) (1532229/1000000000000000000:ℝ):=by
  unfold iv992
  exact realBounds_neg iv991_bound (by norm_num) (by norm_num)

noncomputable def iv993:ℝ:=iv990+iv992
theorem iv993_bound:realBounds iv993 (-5625241714267919037/250000000000000000:ℝ) (-22500966857066292051/1000000000000000000:ℝ):=by
  unfold iv993
  exact realBounds_add iv990_bound iv992_bound (by norm_num) (by norm_num)

noncomputable def iv994:ℝ:=iv987*iv989
theorem iv994_bound:realBounds iv994 (-115071/125000000000000000:ℝ) (115071/125000000000000000:ℝ):=by
  unfold iv994
  exact realBounds_mul iv987_bound iv989_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv995:ℝ:=iv988*iv655
theorem iv995_bound:realBounds iv995 (9362868071524358849/250000000000000000:ℝ) (9362868071525243323/250000000000000000:ℝ):=by
  unfold iv995
  exact realBounds_mul iv988_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv996:ℝ:=iv994+iv995
theorem iv996_bound:realBounds iv996 (9362868071524128707/250000000000000000:ℝ) (1872573614305094693/50000000000000000:ℝ):=by
  unfold iv996
  exact realBounds_add iv994_bound iv995_bound (by norm_num) (by norm_num)

noncomputable def iv997:ℝ:=iv655*iv655
theorem iv997_bound:realBounds iv997 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv997
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv998:ℝ:=iv656*iv656
theorem iv998_bound:realBounds iv998 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv998
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv999:ℝ:=iv997+iv998
theorem iv999_bound:realBounds iv999 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv999
  exact realBounds_add iv997_bound iv998_bound (by norm_num) (by norm_num)

end R533.Actual
