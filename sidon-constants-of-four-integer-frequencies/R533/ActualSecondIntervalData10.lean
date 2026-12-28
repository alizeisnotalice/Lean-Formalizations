module
public import R533.ActualSecondIntervalData09

@[expose] public section
namespace R533.Actual
noncomputable def iv1000:ℝ:=1/iv999
theorem iv1000_bound:realBounds iv1000 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1000
  exact realBounds_inv iv999_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1001:ℝ:=iv993*iv1000
theorem iv1001_bound:realBounds iv1001 (-52143157345941831/200000000000000000:ℝ) (-260715786729604153/1000000000000000000:ℝ):=by
  unfold iv1001
  exact realBounds_mul iv993_bound iv1000_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1002:ℝ:=iv655*iv655
theorem iv1002_bound:realBounds iv1002 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1002
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1003:ℝ:=iv656*iv656
theorem iv1003_bound:realBounds iv1003 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1003
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1004:ℝ:=iv1002+iv1003
theorem iv1004_bound:realBounds iv1004 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1004
  exact realBounds_add iv1002_bound iv1003_bound (by norm_num) (by norm_num)

noncomputable def iv1005:ℝ:=1/iv1004
theorem iv1005_bound:realBounds iv1005 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1005
  exact realBounds_inv iv1004_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1006:ℝ:=iv996*iv1005
theorem iv1006_bound:realBounds iv1006 (216972677735962151/500000000000000000:ℝ) (433945355472057563/1000000000000000000:ℝ):=by
  unfold iv1006
  exact realBounds_mul iv996_bound iv1005_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1007:ℝ:=iv74*iv124
theorem iv1007_bound:realBounds iv1007 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv1007
  exact realBounds_mul iv74_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1008:ℝ:=iv84*iv127
theorem iv1008_bound:realBounds iv1008 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1008
  exact realBounds_mul iv84_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1009:ℝ:=-iv1008
theorem iv1009_bound:realBounds iv1009 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1009
  exact realBounds_neg iv1008_bound (by norm_num) (by norm_num)

noncomputable def iv1010:ℝ:=iv1007+iv1009
theorem iv1010_bound:realBounds iv1010 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv1010
  exact realBounds_add iv1007_bound iv1009_bound (by norm_num) (by norm_num)

noncomputable def iv1011:ℝ:=iv74*iv127
theorem iv1011_bound:realBounds iv1011 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv1011
  exact realBounds_mul iv74_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1012:ℝ:=iv84*iv124
theorem iv1012_bound:realBounds iv1012 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv1012
  exact realBounds_mul iv84_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1013:ℝ:=iv1011+iv1012
theorem iv1013_bound:realBounds iv1013 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv1013
  exact realBounds_add iv1011_bound iv1012_bound (by norm_num) (by norm_num)

noncomputable def iv1014:ℝ:=iv1010*iv215
theorem iv1014_bound:realBounds iv1014 (446653796181068867/1000000000000000000:ℝ) (223326898090542411/500000000000000000:ℝ):=by
  unfold iv1014
  exact realBounds_mul iv1010_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1015:ℝ:=iv1013*iv218
theorem iv1015_bound:realBounds iv1015 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv1015
  exact realBounds_mul iv1013_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1016:ℝ:=-iv1015
theorem iv1016_bound:realBounds iv1016 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv1016
  exact realBounds_neg iv1015_bound (by norm_num) (by norm_num)

noncomputable def iv1017:ℝ:=iv1014+iv1016
theorem iv1017_bound:realBounds iv1017 (55388485029042781/62500000000000000:ℝ) (443107880232357961/500000000000000000:ℝ):=by
  unfold iv1017
  exact realBounds_add iv1014_bound iv1016_bound (by norm_num) (by norm_num)

noncomputable def iv1018:ℝ:=iv1010*iv218
theorem iv1018_bound:realBounds iv1018 (-146324758646714141/200000000000000000:ℝ) (-731623793233551419/1000000000000000000:ℝ):=by
  unfold iv1018
  exact realBounds_mul iv1010_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1019:ℝ:=iv1013*iv215
theorem iv1019_bound:realBounds iv1019 (134175529705203667/500000000000000000:ℝ) (268351059410419291/1000000000000000000:ℝ):=by
  unfold iv1019
  exact realBounds_mul iv1013_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1020:ℝ:=iv1018+iv1019
theorem iv1020_bound:realBounds iv1020 (-463272733823163371/1000000000000000000:ℝ) (-14477272931972879/31250000000000000:ℝ):=by
  unfold iv1020
  exact realBounds_add iv1018_bound iv1019_bound (by norm_num) (by norm_num)

noncomputable def iv1021:ℝ:=(-1:ℝ)*iv74
theorem iv1021_bound:realBounds iv1021 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1021
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1022:ℝ:=(-1:ℝ)*iv84
theorem iv1022_bound:realBounds iv1022 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1022
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1023:ℝ:=iv1021*iv131
theorem iv1023_bound:realBounds iv1023 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1023
  exact realBounds_mul iv1021_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1024:ℝ:=iv1022*iv134
theorem iv1024_bound:realBounds iv1024 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1024
  exact realBounds_mul iv1022_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1025:ℝ:=-iv1024
theorem iv1025_bound:realBounds iv1025 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1025
  exact realBounds_neg iv1024_bound (by norm_num) (by norm_num)

noncomputable def iv1026:ℝ:=iv1023+iv1025
theorem iv1026_bound:realBounds iv1026 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1026
  exact realBounds_add iv1023_bound iv1025_bound (by norm_num) (by norm_num)

noncomputable def iv1027:ℝ:=iv1021*iv134
theorem iv1027_bound:realBounds iv1027 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1027
  exact realBounds_mul iv1021_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1028:ℝ:=iv1022*iv131
theorem iv1028_bound:realBounds iv1028 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1028
  exact realBounds_mul iv1022_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1029:ℝ:=iv1027+iv1028
theorem iv1029_bound:realBounds iv1029 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv1029
  exact realBounds_add iv1027_bound iv1028_bound (by norm_num) (by norm_num)

noncomputable def iv1030:ℝ:=iv1026*iv194
theorem iv1030_bound:realBounds iv1030 (97118006757153013/200000000000000000:ℝ) (121397508446446619/250000000000000000:ℝ):=by
  unfold iv1030
  exact realBounds_mul iv1026_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1031:ℝ:=iv1029*iv197
theorem iv1031_bound:realBounds iv1031 (-102713884873618397/250000000000000000:ℝ) (-51356942436807233/125000000000000000:ℝ):=by
  unfold iv1031
  exact realBounds_mul iv1029_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1032:ℝ:=-iv1031
theorem iv1032_bound:realBounds iv1032 (51356942436807233/125000000000000000:ℝ) (102713884873618397/250000000000000000:ℝ):=by
  unfold iv1032
  exact realBounds_neg iv1031_bound (by norm_num) (by norm_num)

noncomputable def iv1033:ℝ:=iv1030+iv1032
theorem iv1033_bound:realBounds iv1033 (896445573280222929/1000000000000000000:ℝ) (28013924165008127/31250000000000000:ℝ):=by
  unfold iv1033
  exact realBounds_add iv1030_bound iv1032_bound (by norm_num) (by norm_num)

noncomputable def iv1034:ℝ:=iv1026*iv197
theorem iv1034_bound:realBounds iv1034 (-720178658340323163/1000000000000000000:ℝ) (-720178658340300483/1000000000000000000:ℝ):=by
  unfold iv1034
  exact realBounds_mul iv1026_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1035:ℝ:=iv1029*iv194
theorem iv1035_bound:realBounds iv1035 (277024809043856519/1000000000000000000:ℝ) (69256202260967653/250000000000000000:ℝ):=by
  unfold iv1035
  exact realBounds_mul iv1029_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1036:ℝ:=iv1034+iv1035
theorem iv1036_bound:realBounds iv1036 (-110788462324116661/250000000000000000:ℝ) (-443153849296429871/1000000000000000000:ℝ):=by
  unfold iv1036
  exact realBounds_add iv1034_bound iv1035_bound (by norm_num) (by norm_num)

noncomputable def iv1037:ℝ:=iv1017+iv1033
theorem iv1037_bound:realBounds iv1037 (71306453349796297/40000000000000000:ℝ) (891330666872487993/500000000000000000:ℝ):=by
  unfold iv1037
  exact realBounds_add iv1017_bound iv1033_bound (by norm_num) (by norm_num)

noncomputable def iv1038:ℝ:=iv1020+iv1036
theorem iv1038_bound:realBounds iv1038 (-181285316623926003/200000000000000000:ℝ) (-906426583119561999/1000000000000000000:ℝ):=by
  unfold iv1038
  exact realBounds_add iv1020_bound iv1036_bound (by norm_num) (by norm_num)

noncomputable def iv1039:ℝ:=(-1:ℝ)*iv74
theorem iv1039_bound:realBounds iv1039 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1039
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1040:ℝ:=(-1:ℝ)*iv93
theorem iv1040_bound:realBounds iv1040 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1040
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1041:ℝ:=iv1039*iv110
theorem iv1041_bound:realBounds iv1041 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv1041
  exact realBounds_mul iv1039_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1042:ℝ:=iv1040*iv113
theorem iv1042_bound:realBounds iv1042 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1042
  exact realBounds_mul iv1040_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1043:ℝ:=-iv1042
theorem iv1043_bound:realBounds iv1043 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1043
  exact realBounds_neg iv1042_bound (by norm_num) (by norm_num)

noncomputable def iv1044:ℝ:=iv1041+iv1043
theorem iv1044_bound:realBounds iv1044 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv1044
  exact realBounds_add iv1041_bound iv1043_bound (by norm_num) (by norm_num)

noncomputable def iv1045:ℝ:=iv1039*iv113
theorem iv1045_bound:realBounds iv1045 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv1045
  exact realBounds_mul iv1039_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1046:ℝ:=iv1040*iv110
theorem iv1046_bound:realBounds iv1046 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv1046
  exact realBounds_mul iv1040_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1047:ℝ:=iv1045+iv1046
theorem iv1047_bound:realBounds iv1047 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv1047
  exact realBounds_add iv1045_bound iv1046_bound (by norm_num) (by norm_num)

noncomputable def iv1048:ℝ:=iv1044*iv215
theorem iv1048_bound:realBounds iv1048 (-223326898090542411/500000000000000000:ℝ) (-446653796181068867/1000000000000000000:ℝ):=by
  unfold iv1048
  exact realBounds_mul iv1044_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1049:ℝ:=iv1047*iv218
theorem iv1049_bound:realBounds iv1049 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv1049
  exact realBounds_mul iv1047_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1050:ℝ:=-iv1049
theorem iv1050_bound:realBounds iv1050 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv1050
  exact realBounds_neg iv1049_bound (by norm_num) (by norm_num)

noncomputable def iv1051:ℝ:=iv1048+iv1050
theorem iv1051_bound:realBounds iv1051 (-7091831897469193/1000000000000000000:ℝ) (-7091831897437767/1000000000000000000:ℝ):=by
  unfold iv1051
  exact realBounds_add iv1048_bound iv1050_bound (by norm_num) (by norm_num)

noncomputable def iv1052:ℝ:=iv1044*iv218
theorem iv1052_bound:realBounds iv1052 (731623793233551419/1000000000000000000:ℝ) (146324758646714141/200000000000000000:ℝ):=by
  unfold iv1052
  exact realBounds_mul iv1044_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1053:ℝ:=iv1047*iv215
theorem iv1053_bound:realBounds iv1053 (134175529705203667/500000000000000000:ℝ) (268351059410419291/1000000000000000000:ℝ):=by
  unfold iv1053
  exact realBounds_mul iv1047_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1054:ℝ:=iv1052+iv1053
theorem iv1054_bound:realBounds iv1054 (999974852643958753/1000000000000000000:ℝ) (249993713160997499/250000000000000000:ℝ):=by
  unfold iv1054
  exact realBounds_add iv1052_bound iv1053_bound (by norm_num) (by norm_num)

noncomputable def iv1055:ℝ:=iv1037+iv1051
theorem iv1055_bound:realBounds iv1055 (221946187730929779/125000000000000000:ℝ) (1775569501847538219/1000000000000000000:ℝ):=by
  unfold iv1055
  exact realBounds_add iv1037_bound iv1051_bound (by norm_num) (by norm_num)

noncomputable def iv1056:ℝ:=iv1038+iv1054
theorem iv1056_bound:realBounds iv1056 (46774134762164369/500000000000000000:ℝ) (93548269524427997/1000000000000000000:ℝ):=by
  unfold iv1056
  exact realBounds_add iv1038_bound iv1054_bound (by norm_num) (by norm_num)

noncomputable def iv1057:ℝ:=iv74*iv131
theorem iv1057_bound:realBounds iv1057 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv1057
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1058:ℝ:=iv93*iv134
theorem iv1058_bound:realBounds iv1058 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1058
  exact realBounds_mul iv93_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1059:ℝ:=-iv1058
theorem iv1059_bound:realBounds iv1059 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1059
  exact realBounds_neg iv1058_bound (by norm_num) (by norm_num)

noncomputable def iv1060:ℝ:=iv1057+iv1059
theorem iv1060_bound:realBounds iv1060 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv1060
  exact realBounds_add iv1057_bound iv1059_bound (by norm_num) (by norm_num)

noncomputable def iv1061:ℝ:=iv74*iv134
theorem iv1061_bound:realBounds iv1061 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv1061
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1062:ℝ:=iv93*iv131
theorem iv1062_bound:realBounds iv1062 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1062
  exact realBounds_mul iv93_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1063:ℝ:=iv1061+iv1062
theorem iv1063_bound:realBounds iv1063 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv1063
  exact realBounds_add iv1061_bound iv1062_bound (by norm_num) (by norm_num)

noncomputable def iv1064:ℝ:=iv1060*iv152
theorem iv1064_bound:realBounds iv1064 (3316115885850097/200000000000000000:ℝ) (4145144857313943/250000000000000000:ℝ):=by
  unfold iv1064
  exact realBounds_mul iv1060_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1065:ℝ:=iv1063*iv155
theorem iv1065_bound:realBounds iv1065 (-414383540243855673/500000000000000000:ℝ) (-20719177012192163/25000000000000000:ℝ):=by
  unfold iv1065
  exact realBounds_mul iv1063_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1066:ℝ:=-iv1065
theorem iv1066_bound:realBounds iv1066 (20719177012192163/25000000000000000:ℝ) (414383540243855673/500000000000000000:ℝ):=by
  unfold iv1066
  exact realBounds_neg iv1065_bound (by norm_num) (by norm_num)

noncomputable def iv1067:ℝ:=iv1064+iv1066
theorem iv1067_bound:realBounds iv1067 (169069531983387401/200000000000000000:ℝ) (422673829958483559/500000000000000000:ℝ):=by
  unfold iv1067
  exact realBounds_add iv1064_bound iv1066_bound (by norm_num) (by norm_num)

noncomputable def iv1068:ℝ:=iv1060*iv155
theorem iv1068_bound:realBounds iv1068 (24590660056937203/1000000000000000000:ℝ) (24590660056944733/1000000000000000000:ℝ):=by
  unfold iv1068
  exact realBounds_mul iv1060_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1069:ℝ:=iv1063*iv152
theorem iv1069_bound:realBounds iv1069 (-55880722089434693/100000000000000000:ℝ) (-558807220894323149/1000000000000000000:ℝ):=by
  unfold iv1069
  exact realBounds_mul iv1063_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1070:ℝ:=iv1068+iv1069
theorem iv1070_bound:realBounds iv1070 (-534216560837409727/1000000000000000000:ℝ) (-33388535052336151/62500000000000000:ℝ):=by
  unfold iv1070
  exact realBounds_add iv1068_bound iv1069_bound (by norm_num) (by norm_num)

noncomputable def iv1071:ℝ:=iv1055+iv1067
theorem iv1071_bound:realBounds iv1071 (2620917161764375237/1000000000000000000:ℝ) (2620917161764505337/1000000000000000000:ℝ):=by
  unfold iv1071
  exact realBounds_add iv1055_bound iv1067_bound (by norm_num) (by norm_num)

noncomputable def iv1072:ℝ:=iv1056+iv1070
theorem iv1072_bound:realBounds iv1072 (-440668291313080989/1000000000000000000:ℝ) (-440668291312950419/1000000000000000000:ℝ):=by
  unfold iv1072
  exact realBounds_add iv1056_bound iv1070_bound (by norm_num) (by norm_num)

noncomputable def iv1073:ℝ:=iv78*iv110
theorem iv1073_bound:realBounds iv1073 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1073
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1074:ℝ:=iv98*iv113
theorem iv1074_bound:realBounds iv1074 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1074
  exact realBounds_mul iv98_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1075:ℝ:=-iv1074
theorem iv1075_bound:realBounds iv1075 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1075
  exact realBounds_neg iv1074_bound (by norm_num) (by norm_num)

noncomputable def iv1076:ℝ:=iv1073+iv1075
theorem iv1076_bound:realBounds iv1076 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1076
  exact realBounds_add iv1073_bound iv1075_bound (by norm_num) (by norm_num)

noncomputable def iv1077:ℝ:=iv78*iv113
theorem iv1077_bound:realBounds iv1077 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1077
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1078:ℝ:=iv98*iv110
theorem iv1078_bound:realBounds iv1078 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1078
  exact realBounds_mul iv98_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1079:ℝ:=iv1077+iv1078
theorem iv1079_bound:realBounds iv1079 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv1079
  exact realBounds_add iv1077_bound iv1078_bound (by norm_num) (by norm_num)

noncomputable def iv1080:ℝ:=iv1076*iv194
theorem iv1080_bound:realBounds iv1080 (146651567752484009/500000000000000000:ℝ) (18331445969061499/62500000000000000:ℝ):=by
  unfold iv1080
  exact realBounds_mul iv1076_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1081:ℝ:=iv1079*iv197
theorem iv1081_bound:realBounds iv1081 (-705858609630200823/1000000000000000000:ℝ) (-141171721926035343/200000000000000000:ℝ):=by
  unfold iv1081
  exact realBounds_mul iv1079_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1082:ℝ:=-iv1081
theorem iv1082_bound:realBounds iv1082 (141171721926035343/200000000000000000:ℝ) (705858609630200823/1000000000000000000:ℝ):=by
  unfold iv1082
  exact realBounds_neg iv1081_bound (by norm_num) (by norm_num)

noncomputable def iv1083:ℝ:=iv1080+iv1082
theorem iv1083_bound:realBounds iv1083 (999161745135144733/1000000000000000000:ℝ) (999161745135184807/1000000000000000000:ℝ):=by
  unfold iv1083
  exact realBounds_add iv1080_bound iv1082_bound (by norm_num) (by norm_num)

noncomputable def iv1084:ℝ:=iv1076*iv197
theorem iv1084_bound:realBounds iv1084 (-217498964062524199/500000000000000000:ℝ) (-434997928125030201/1000000000000000000:ℝ):=by
  unfold iv1084
  exact realBounds_mul iv1076_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1085:ℝ:=iv1079*iv194
theorem iv1085_bound:realBounds iv1085 (59491818823158237/125000000000000000:ℝ) (118983637646322037/250000000000000000:ℝ):=by
  unfold iv1085
  exact realBounds_mul iv1079_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1086:ℝ:=iv1084+iv1085
theorem iv1086_bound:realBounds iv1086 (20468311230108749/500000000000000000:ℝ) (40936622460257947/1000000000000000000:ℝ):=by
  unfold iv1086
  exact realBounds_add iv1084_bound iv1085_bound (by norm_num) (by norm_num)

noncomputable def iv1087:ℝ:=iv1071+iv1083
theorem iv1087_bound:realBounds iv1087 (362007890689951997/100000000000000000:ℝ) (113127465840615317/31250000000000000:ℝ):=by
  unfold iv1087
  exact realBounds_add iv1071_bound iv1083_bound (by norm_num) (by norm_num)

noncomputable def iv1088:ℝ:=iv1072+iv1086
theorem iv1088_bound:realBounds iv1088 (-399731668852863491/1000000000000000000:ℝ) (-49966458606586559/125000000000000000:ℝ):=by
  unfold iv1088
  exact realBounds_add iv1072_bound iv1086_bound (by norm_num) (by norm_num)

noncomputable def iv1089:ℝ:=(-1:ℝ)*iv78
theorem iv1089_bound:realBounds iv1089 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1089
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1090:ℝ:=(-1:ℝ)*iv98
theorem iv1090_bound:realBounds iv1090 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1090
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1091:ℝ:=iv1089*iv124
theorem iv1091_bound:realBounds iv1091 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv1091
  exact realBounds_mul iv1089_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1092:ℝ:=iv1090*iv127
theorem iv1092_bound:realBounds iv1092 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1092
  exact realBounds_mul iv1090_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1093:ℝ:=-iv1092
theorem iv1093_bound:realBounds iv1093 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1093
  exact realBounds_neg iv1092_bound (by norm_num) (by norm_num)

noncomputable def iv1094:ℝ:=iv1091+iv1093
theorem iv1094_bound:realBounds iv1094 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv1094
  exact realBounds_add iv1091_bound iv1093_bound (by norm_num) (by norm_num)

noncomputable def iv1095:ℝ:=iv1089*iv127
theorem iv1095_bound:realBounds iv1095 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1095
  exact realBounds_mul iv1089_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1096:ℝ:=iv1090*iv124
theorem iv1096_bound:realBounds iv1096 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv1096
  exact realBounds_mul iv1090_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1097:ℝ:=iv1095+iv1096
theorem iv1097_bound:realBounds iv1097 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv1097
  exact realBounds_add iv1095_bound iv1096_bound (by norm_num) (by norm_num)

noncomputable def iv1098:ℝ:=iv1094*iv152
theorem iv1098_bound:realBounds iv1098 (279292261030601599/500000000000000000:ℝ) (111716904412245657/200000000000000000:ℝ):=by
  unfold iv1098
  exact realBounds_mul iv1094_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1099:ℝ:=iv1097*iv155
theorem iv1099_bound:realBounds iv1099 (16970928134228597/500000000000000000:ℝ) (33941856268466667/1000000000000000000:ℝ):=by
  unfold iv1099
  exact realBounds_mul iv1097_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
