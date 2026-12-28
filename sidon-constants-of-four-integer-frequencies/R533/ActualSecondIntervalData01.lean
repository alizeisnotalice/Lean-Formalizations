module
public import R533.ActualSecondIntervalData00

@[expose] public section
namespace R533.Actual
noncomputable def ivRoot0Im:ℝ:=iv84
theorem ivRoot0Im_bound:realBounds ivRoot0Im (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=iv84_bound

noncomputable def ivRoot1Re:ℝ:=iv78
theorem ivRoot1Re_bound:realBounds ivRoot1Re (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=iv78_bound

noncomputable def ivRoot1Im:ℝ:=iv88
theorem ivRoot1Im_bound:realBounds ivRoot1Im (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=iv88_bound

noncomputable def ivRoot2Re:ℝ:=iv74
theorem ivRoot2Re_bound:realBounds ivRoot2Re (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=iv74_bound

noncomputable def ivRoot2Im:ℝ:=iv93
theorem ivRoot2Im_bound:realBounds ivRoot2Im (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=iv93_bound

noncomputable def ivRoot3Re:ℝ:=iv78
theorem ivRoot3Re_bound:realBounds ivRoot3Re (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=iv78_bound

noncomputable def ivRoot3Im:ℝ:=iv98
theorem ivRoot3Im_bound:realBounds ivRoot3Im (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=iv98_bound

noncomputable def iv107:ℝ:=iv74*iv74
theorem iv107_bound:realBounds iv107 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv107
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv108:ℝ:=iv84*iv84
theorem iv108_bound:realBounds iv108 (265227011531567071/1000000000000000000:ℝ) (132613505765785021/500000000000000000:ℝ):=by
  unfold iv108
  exact realBounds_mul iv84_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv109:ℝ:=-iv108
theorem iv109_bound:realBounds iv109 (-132613505765785021/500000000000000000:ℝ) (-265227011531567071/1000000000000000000:ℝ):=by
  unfold iv109
  exact realBounds_neg iv108_bound (by norm_num) (by norm_num)

noncomputable def iv110:ℝ:=iv107+iv109
theorem iv110_bound:realBounds iv110 (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=by
  unfold iv110
  exact realBounds_add iv107_bound iv109_bound (by norm_num) (by norm_num)

noncomputable def iv111:ℝ:=iv74*iv84
theorem iv111_bound:realBounds iv111 (-88290802213051217/200000000000000000:ℝ) (-5518175138315659/12500000000000000:ℝ):=by
  unfold iv111
  exact realBounds_mul iv74_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv112:ℝ:=iv84*iv74
theorem iv112_bound:realBounds iv112 (-88290802213051217/200000000000000000:ℝ) (-5518175138315659/12500000000000000:ℝ):=by
  unfold iv112
  exact realBounds_mul iv84_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv113:ℝ:=iv111+iv112
theorem iv113_bound:realBounds iv113 (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=by
  unfold iv113
  exact realBounds_add iv111_bound iv112_bound (by norm_num) (by norm_num)

noncomputable def iv114:ℝ:=iv78*iv78
theorem iv114_bound:realBounds iv114 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv114
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv115:ℝ:=iv88*iv88
theorem iv115_bound:realBounds iv115 (74467630598344501/100000000000000000:ℝ) (744676305983446763/1000000000000000000:ℝ):=by
  unfold iv115
  exact realBounds_mul iv88_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv116:ℝ:=-iv115
theorem iv116_bound:realBounds iv116 (-744676305983446763/1000000000000000000:ℝ) (-74467630598344501/100000000000000000:ℝ):=by
  unfold iv116
  exact realBounds_neg iv115_bound (by norm_num) (by norm_num)

noncomputable def iv117:ℝ:=iv114+iv116
theorem iv117_bound:realBounds iv117 (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=by
  unfold iv117
  exact realBounds_add iv114_bound iv116_bound (by norm_num) (by norm_num)

noncomputable def iv118:ℝ:=iv78*iv88
theorem iv118_bound:realBounds iv118 (1744172034131011/4000000000000000:ℝ) (218021504266377379/500000000000000000:ℝ):=by
  unfold iv118
  exact realBounds_mul iv78_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv119:ℝ:=iv88*iv78
theorem iv119_bound:realBounds iv119 (1744172034131011/4000000000000000:ℝ) (218021504266377379/500000000000000000:ℝ):=by
  unfold iv119
  exact realBounds_mul iv88_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv120:ℝ:=iv118+iv119
theorem iv120_bound:realBounds iv120 (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=by
  unfold iv120
  exact realBounds_add iv118_bound iv119_bound (by norm_num) (by norm_num)

noncomputable def iv121:ℝ:=iv74*iv74
theorem iv121_bound:realBounds iv121 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv121
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv122:ℝ:=iv93*iv93
theorem iv122_bound:realBounds iv122 (265227011531567071/1000000000000000000:ℝ) (132613505765785021/500000000000000000:ℝ):=by
  unfold iv122
  exact realBounds_mul iv93_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv123:ℝ:=-iv122
theorem iv123_bound:realBounds iv123 (-132613505765785021/500000000000000000:ℝ) (-265227011531567071/1000000000000000000:ℝ):=by
  unfold iv123
  exact realBounds_neg iv122_bound (by norm_num) (by norm_num)

noncomputable def iv124:ℝ:=iv121+iv123
theorem iv124_bound:realBounds iv124 (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=by
  unfold iv124
  exact realBounds_add iv121_bound iv123_bound (by norm_num) (by norm_num)

noncomputable def iv125:ℝ:=iv74*iv93
theorem iv125_bound:realBounds iv125 (5518175138315659/12500000000000000:ℝ) (88290802213051217/200000000000000000:ℝ):=by
  unfold iv125
  exact realBounds_mul iv74_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv126:ℝ:=iv93*iv74
theorem iv126_bound:realBounds iv126 (5518175138315659/12500000000000000:ℝ) (88290802213051217/200000000000000000:ℝ):=by
  unfold iv126
  exact realBounds_mul iv93_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv127:ℝ:=iv125+iv126
theorem iv127_bound:realBounds iv127 (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=by
  unfold iv127
  exact realBounds_add iv125_bound iv126_bound (by norm_num) (by norm_num)

noncomputable def iv128:ℝ:=iv78*iv78
theorem iv128_bound:realBounds iv128 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv128
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv129:ℝ:=iv98*iv98
theorem iv129_bound:realBounds iv129 (74467630598344501/100000000000000000:ℝ) (744676305983446763/1000000000000000000:ℝ):=by
  unfold iv129
  exact realBounds_mul iv98_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv130:ℝ:=-iv129
theorem iv130_bound:realBounds iv130 (-744676305983446763/1000000000000000000:ℝ) (-74467630598344501/100000000000000000:ℝ):=by
  unfold iv130
  exact realBounds_neg iv129_bound (by norm_num) (by norm_num)

noncomputable def iv131:ℝ:=iv128+iv130
theorem iv131_bound:realBounds iv131 (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=by
  unfold iv131
  exact realBounds_add iv128_bound iv130_bound (by norm_num) (by norm_num)

noncomputable def iv132:ℝ:=iv78*iv98
theorem iv132_bound:realBounds iv132 (-218021504266377379/500000000000000000:ℝ) (-1744172034131011/4000000000000000:ℝ):=by
  unfold iv132
  exact realBounds_mul iv78_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv133:ℝ:=iv98*iv78
theorem iv133_bound:realBounds iv133 (-218021504266377379/500000000000000000:ℝ) (-1744172034131011/4000000000000000:ℝ):=by
  unfold iv133
  exact realBounds_mul iv98_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv134:ℝ:=iv132+iv133
theorem iv134_bound:realBounds iv134 (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=by
  unfold iv134
  exact realBounds_add iv132_bound iv133_bound (by norm_num) (by norm_num)

noncomputable def iv135:ℝ:=iv74*iv74
theorem iv135_bound:realBounds iv135 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv135
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv136:ℝ:=iv84*iv84
theorem iv136_bound:realBounds iv136 (265227011531567071/1000000000000000000:ℝ) (132613505765785021/500000000000000000:ℝ):=by
  unfold iv136
  exact realBounds_mul iv84_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv137:ℝ:=-iv136
theorem iv137_bound:realBounds iv137 (-132613505765785021/500000000000000000:ℝ) (-265227011531567071/1000000000000000000:ℝ):=by
  unfold iv137
  exact realBounds_neg iv136_bound (by norm_num) (by norm_num)

noncomputable def iv138:ℝ:=iv135+iv137
theorem iv138_bound:realBounds iv138 (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=by
  unfold iv138
  exact realBounds_add iv135_bound iv137_bound (by norm_num) (by norm_num)

noncomputable def iv139:ℝ:=iv74*iv84
theorem iv139_bound:realBounds iv139 (-88290802213051217/200000000000000000:ℝ) (-5518175138315659/12500000000000000:ℝ):=by
  unfold iv139
  exact realBounds_mul iv74_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv140:ℝ:=iv84*iv74
theorem iv140_bound:realBounds iv140 (-88290802213051217/200000000000000000:ℝ) (-5518175138315659/12500000000000000:ℝ):=by
  unfold iv140
  exact realBounds_mul iv84_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv141:ℝ:=iv139+iv140
theorem iv141_bound:realBounds iv141 (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=by
  unfold iv141
  exact realBounds_add iv139_bound iv140_bound (by norm_num) (by norm_num)

noncomputable def iv142:ℝ:=iv138*iv74
theorem iv142_bound:realBounds iv142 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv142
  exact realBounds_mul iv138_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv143:ℝ:=iv141*iv84
theorem iv143_bound:realBounds iv143 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv143
  exact realBounds_mul iv141_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv144:ℝ:=-iv143
theorem iv144_bound:realBounds iv144 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv144
  exact realBounds_neg iv143_bound (by norm_num) (by norm_num)

noncomputable def iv145:ℝ:=iv142+iv144
theorem iv145_bound:realBounds iv145 (6526213423831273/125000000000000000:ℝ) (52209707390662103/1000000000000000000:ℝ):=by
  unfold iv145
  exact realBounds_add iv142_bound iv144_bound (by norm_num) (by norm_num)

noncomputable def iv146:ℝ:=iv138*iv84
theorem iv146_bound:realBounds iv146 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv146
  exact realBounds_mul iv138_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv147:ℝ:=iv141*iv74
theorem iv147_bound:realBounds iv147 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv147
  exact realBounds_mul iv141_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv148:ℝ:=iv146+iv147
theorem iv148_bound:realBounds iv148 (998636143174364769/1000000000000000000:ℝ) (998636143174376481/1000000000000000000:ℝ):=by
  unfold iv148
  exact realBounds_add iv146_bound iv147_bound (by norm_num) (by norm_num)

noncomputable def iv149:ℝ:=iv145*iv74
theorem iv149_bound:realBounds iv149 (-699274798030949/15625000000000000:ℝ) (-11188396768492607/250000000000000000:ℝ):=by
  unfold iv149
  exact realBounds_mul iv145_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv150:ℝ:=iv148*iv84
theorem iv150_bound:realBounds iv150 (514299564010834013/1000000000000000000:ℝ) (257149782005421463/500000000000000000:ℝ):=by
  unfold iv150
  exact realBounds_mul iv148_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv151:ℝ:=-iv150
theorem iv151_bound:realBounds iv151 (-257149782005421463/500000000000000000:ℝ) (-514299564010834013/1000000000000000000:ℝ):=by
  unfold iv151
  exact realBounds_neg iv150_bound (by norm_num) (by norm_num)

noncomputable def iv152:ℝ:=iv149+iv151
theorem iv152_bound:realBounds iv152 (-279526575542411831/500000000000000000:ℝ) (-559053151084804441/1000000000000000000:ℝ):=by
  unfold iv152
  exact realBounds_add iv149_bound iv151_bound (by norm_num) (by norm_num)

noncomputable def iv153:ℝ:=iv145*iv84
theorem iv153_bound:realBounds iv153 (26888101268588143/1000000000000000000:ℝ) (26888101268594433/1000000000000000000:ℝ):=by
  unfold iv153
  exact realBounds_mul iv145_bound iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv154:ℝ:=iv148*iv74
theorem iv154_bound:realBounds iv154 (-428009960430961701/500000000000000000:ℝ) (-856019920861911633/1000000000000000000:ℝ):=by
  unfold iv154
  exact realBounds_mul iv148_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv155:ℝ:=iv153+iv154
theorem iv155_bound:realBounds iv155 (-829131819593335259/1000000000000000000:ℝ) (-2072829548983293/2500000000000000:ℝ):=by
  unfold iv155
  exact realBounds_add iv153_bound iv154_bound (by norm_num) (by norm_num)

noncomputable def iv156:ℝ:=iv78*iv78
theorem iv156_bound:realBounds iv156 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv156
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv157:ℝ:=iv88*iv88
theorem iv157_bound:realBounds iv157 (74467630598344501/100000000000000000:ℝ) (744676305983446763/1000000000000000000:ℝ):=by
  unfold iv157
  exact realBounds_mul iv88_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv158:ℝ:=-iv157
theorem iv158_bound:realBounds iv158 (-744676305983446763/1000000000000000000:ℝ) (-74467630598344501/100000000000000000:ℝ):=by
  unfold iv158
  exact realBounds_neg iv157_bound (by norm_num) (by norm_num)

noncomputable def iv159:ℝ:=iv156+iv158
theorem iv159_bound:realBounds iv159 (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=by
  unfold iv159
  exact realBounds_add iv156_bound iv158_bound (by norm_num) (by norm_num)

noncomputable def iv160:ℝ:=iv78*iv88
theorem iv160_bound:realBounds iv160 (1744172034131011/4000000000000000:ℝ) (218021504266377379/500000000000000000:ℝ):=by
  unfold iv160
  exact realBounds_mul iv78_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv161:ℝ:=iv88*iv78
theorem iv161_bound:realBounds iv161 (1744172034131011/4000000000000000:ℝ) (218021504266377379/500000000000000000:ℝ):=by
  unfold iv161
  exact realBounds_mul iv88_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv162:ℝ:=iv160+iv161
theorem iv162_bound:realBounds iv162 (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=by
  unfold iv162
  exact realBounds_add iv160_bound iv161_bound (by norm_num) (by norm_num)

noncomputable def iv163:ℝ:=iv159*iv78
theorem iv163_bound:realBounds iv163 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv163
  exact realBounds_mul iv159_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv164:ℝ:=iv162*iv88
theorem iv164_bound:realBounds iv164 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv164
  exact realBounds_mul iv162_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv165:ℝ:=-iv164
theorem iv165_bound:realBounds iv165 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv165
  exact realBounds_neg iv164_bound (by norm_num) (by norm_num)

noncomputable def iv166:ℝ:=iv163+iv165
theorem iv166_bound:realBounds iv166 (-999831142496759433/1000000000000000000:ℝ) (-62489446406047029/62500000000000000:ℝ):=by
  unfold iv166
  exact realBounds_add iv163_bound iv165_bound (by norm_num) (by norm_num)

noncomputable def iv167:ℝ:=iv159*iv88
theorem iv167_bound:realBounds iv167 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv167
  exact realBounds_mul iv159_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv168:ℝ:=iv162*iv78
theorem iv168_bound:realBounds iv168 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv168
  exact realBounds_mul iv162_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv169:ℝ:=iv167+iv168
theorem iv169_bound:realBounds iv169 (18376248083642481/1000000000000000000:ℝ) (9188124041824771/500000000000000000:ℝ):=by
  unfold iv169
  exact realBounds_add iv167_bound iv168_bound (by norm_num) (by norm_num)

noncomputable def iv170:ℝ:=iv166*iv78
theorem iv170_bound:realBounds iv170 (-101042065428925833/200000000000000000:ℝ) (-63151290893077989/125000000000000000:ℝ):=by
  unfold iv170
  exact realBounds_mul iv166_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv171:ℝ:=iv169*iv88
theorem iv171_bound:realBounds iv171 (15857715177731709/1000000000000000000:ℝ) (7928857588868911/500000000000000000:ℝ):=by
  unfold iv171
  exact realBounds_mul iv169_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv172:ℝ:=-iv171
theorem iv172_bound:realBounds iv172 (-7928857588868911/500000000000000000:ℝ) (-15857715177731709/1000000000000000000:ℝ):=by
  unfold iv172
  exact realBounds_neg iv171_bound (by norm_num) (by norm_num)

noncomputable def iv173:ℝ:=iv170+iv172
theorem iv173_bound:realBounds iv173 (-521068042322366987/1000000000000000000:ℝ) (-521068042322355621/1000000000000000000:ℝ):=by
  unfold iv173
  exact realBounds_add iv170_bound iv172_bound (by norm_num) (by norm_num)

noncomputable def iv174:ℝ:=iv166*iv88
theorem iv174_bound:realBounds iv174 (-862800578843566721/1000000000000000000:ℝ) (-215700144710889923/250000000000000000:ℝ):=by
  unfold iv174
  exact realBounds_mul iv166_bound iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv175:ℝ:=iv169*iv78
theorem iv175_bound:realBounds iv175 (4642719110971251/500000000000000000:ℝ) (9285438221946103/1000000000000000000:ℝ):=by
  unfold iv175
  exact realBounds_mul iv169_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv176:ℝ:=iv174+iv175
theorem iv176_bound:realBounds iv176 (-853515140621624219/1000000000000000000:ℝ) (-853515140621613589/1000000000000000000:ℝ):=by
  unfold iv176
  exact realBounds_add iv174_bound iv175_bound (by norm_num) (by norm_num)

noncomputable def iv177:ℝ:=iv74*iv74
theorem iv177_bound:realBounds iv177 (734772988468429959/1000000000000000000:ℝ) (22961655889638529/31250000000000000:ℝ):=by
  unfold iv177
  exact realBounds_mul iv74_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv178:ℝ:=iv93*iv93
theorem iv178_bound:realBounds iv178 (265227011531567071/1000000000000000000:ℝ) (132613505765785021/500000000000000000:ℝ):=by
  unfold iv178
  exact realBounds_mul iv93_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv179:ℝ:=-iv178
theorem iv179_bound:realBounds iv179 (-132613505765785021/500000000000000000:ℝ) (-265227011531567071/1000000000000000000:ℝ):=by
  unfold iv179
  exact realBounds_neg iv178_bound (by norm_num) (by norm_num)

noncomputable def iv180:ℝ:=iv177+iv179
theorem iv180_bound:realBounds iv180 (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=by
  unfold iv180
  exact realBounds_add iv177_bound iv179_bound (by norm_num) (by norm_num)

noncomputable def iv181:ℝ:=iv74*iv93
theorem iv181_bound:realBounds iv181 (5518175138315659/12500000000000000:ℝ) (88290802213051217/200000000000000000:ℝ):=by
  unfold iv181
  exact realBounds_mul iv74_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv182:ℝ:=iv93*iv74
theorem iv182_bound:realBounds iv182 (5518175138315659/12500000000000000:ℝ) (88290802213051217/200000000000000000:ℝ):=by
  unfold iv182
  exact realBounds_mul iv93_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv183:ℝ:=iv181+iv182
theorem iv183_bound:realBounds iv183 (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=by
  unfold iv183
  exact realBounds_add iv181_bound iv182_bound (by norm_num) (by norm_num)

noncomputable def iv184:ℝ:=iv180*iv74
theorem iv184_bound:realBounds iv184 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv184
  exact realBounds_mul iv180_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv185:ℝ:=iv183*iv93
theorem iv185_bound:realBounds iv185 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv185
  exact realBounds_mul iv183_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv186:ℝ:=-iv185
theorem iv186_bound:realBounds iv186 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv186
  exact realBounds_neg iv185_bound (by norm_num) (by norm_num)

noncomputable def iv187:ℝ:=iv184+iv186
theorem iv187_bound:realBounds iv187 (6526213423831273/125000000000000000:ℝ) (52209707390662103/1000000000000000000:ℝ):=by
  unfold iv187
  exact realBounds_add iv184_bound iv186_bound (by norm_num) (by norm_num)

noncomputable def iv188:ℝ:=iv180*iv93
theorem iv188_bound:realBounds iv188 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv188
  exact realBounds_mul iv180_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv189:ℝ:=iv183*iv74
theorem iv189_bound:realBounds iv189 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv189
  exact realBounds_mul iv183_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv190:ℝ:=iv188+iv189
theorem iv190_bound:realBounds iv190 (-998636143174376481/1000000000000000000:ℝ) (-998636143174364769/1000000000000000000:ℝ):=by
  unfold iv190
  exact realBounds_add iv188_bound iv189_bound (by norm_num) (by norm_num)

noncomputable def iv191:ℝ:=iv187*iv74
theorem iv191_bound:realBounds iv191 (-699274798030949/15625000000000000:ℝ) (-11188396768492607/250000000000000000:ℝ):=by
  unfold iv191
  exact realBounds_mul iv187_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv192:ℝ:=iv190*iv93
theorem iv192_bound:realBounds iv192 (514299564010834013/1000000000000000000:ℝ) (257149782005421463/500000000000000000:ℝ):=by
  unfold iv192
  exact realBounds_mul iv190_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv193:ℝ:=-iv192
theorem iv193_bound:realBounds iv193 (-257149782005421463/500000000000000000:ℝ) (-514299564010834013/1000000000000000000:ℝ):=by
  unfold iv193
  exact realBounds_neg iv192_bound (by norm_num) (by norm_num)

noncomputable def iv194:ℝ:=iv191+iv193
theorem iv194_bound:realBounds iv194 (-279526575542411831/500000000000000000:ℝ) (-559053151084804441/1000000000000000000:ℝ):=by
  unfold iv194
  exact realBounds_add iv191_bound iv193_bound (by norm_num) (by norm_num)

noncomputable def iv195:ℝ:=iv187*iv93
theorem iv195_bound:realBounds iv195 (-26888101268594433/1000000000000000000:ℝ) (-26888101268588143/1000000000000000000:ℝ):=by
  unfold iv195
  exact realBounds_mul iv187_bound iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv196:ℝ:=iv190*iv74
theorem iv196_bound:realBounds iv196 (856019920861911633/1000000000000000000:ℝ) (428009960430961701/500000000000000000:ℝ):=by
  unfold iv196
  exact realBounds_mul iv190_bound iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv197:ℝ:=iv195+iv196
theorem iv197_bound:realBounds iv197 (2072829548983293/2500000000000000:ℝ) (829131819593335259/1000000000000000000:ℝ):=by
  unfold iv197
  exact realBounds_add iv195_bound iv196_bound (by norm_num) (by norm_num)

noncomputable def iv198:ℝ:=iv78*iv78
theorem iv198_bound:realBounds iv198 (255323694016553239/1000000000000000000:ℝ) (255323694016554989/1000000000000000000:ℝ):=by
  unfold iv198
  exact realBounds_mul iv78_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv199:ℝ:=iv98*iv98
theorem iv199_bound:realBounds iv199 (74467630598344501/100000000000000000:ℝ) (744676305983446763/1000000000000000000:ℝ):=by
  unfold iv199
  exact realBounds_mul iv98_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
