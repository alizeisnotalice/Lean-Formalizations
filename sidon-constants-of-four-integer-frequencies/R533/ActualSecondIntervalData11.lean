module
public import R533.ActualSecondIntervalData10

@[expose] public section
namespace R533.Actual
noncomputable def iv1100:ℝ:=-iv1099
theorem iv1100_bound:realBounds iv1100 (-33941856268466667/1000000000000000000:ℝ) (-16970928134228597/500000000000000000:ℝ):=by
  unfold iv1100
  exact realBounds_neg iv1099_bound (by norm_num) (by norm_num)

noncomputable def iv1101:ℝ:=iv1098+iv1100
theorem iv1101_bound:realBounds iv1101 (524642665792736531/1000000000000000000:ℝ) (524642665792771091/1000000000000000000:ℝ):=by
  unfold iv1101
  exact realBounds_add iv1098_bound iv1100_bound (by norm_num) (by norm_num)

noncomputable def iv1102:ℝ:=iv1094*iv155
theorem iv1102_bound:realBounds iv1102 (165687359162389811/200000000000000000:ℝ) (828436795811975821/1000000000000000000:ℝ):=by
  unfold iv1102
  exact realBounds_mul iv1094_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1103:ℝ:=iv1097*iv152
theorem iv1103_bound:realBounds iv1103 (11442873890580967/500000000000000000:ℝ) (2288574778116861/100000000000000000:ℝ):=by
  unfold iv1103
  exact realBounds_mul iv1097_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1104:ℝ:=iv1102+iv1103
theorem iv1104_bound:realBounds iv1104 (851322543593110989/1000000000000000000:ℝ) (851322543593144431/1000000000000000000:ℝ):=by
  unfold iv1104
  exact realBounds_add iv1102_bound iv1103_bound (by norm_num) (by norm_num)

noncomputable def iv1105:ℝ:=iv1087+iv1101
theorem iv1105_bound:realBounds iv1105 (4144721572692256501/1000000000000000000:ℝ) (828944314538492247/200000000000000000:ℝ):=by
  unfold iv1105
  exact realBounds_add iv1087_bound iv1101_bound (by norm_num) (by norm_num)

noncomputable def iv1106:ℝ:=iv1088+iv1104
theorem iv1106_bound:realBounds iv1106 (225795437370123749/500000000000000000:ℝ) (451590874740451959/1000000000000000000:ℝ):=by
  unfold iv1106
  exact realBounds_add iv1088_bound iv1104_bound (by norm_num) (by norm_num)

noncomputable def iv1107:ℝ:=iv1105*(-1:ℝ)
theorem iv1107_bound:realBounds iv1107 (-828944314538492247/200000000000000000:ℝ) (-4144721572692256501/1000000000000000000:ℝ):=by
  unfold iv1107
  exact realBounds_mul iv1105_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1108:ℝ:=iv1106*(-1:ℝ)
theorem iv1108_bound:realBounds iv1108 (-451590874740451959/1000000000000000000:ℝ) (-225795437370123749/500000000000000000:ℝ):=by
  unfold iv1108
  exact realBounds_mul iv1106_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1109:ℝ:=-iv656
theorem iv1109_bound:realBounds iv1109 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1109
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1110:ℝ:=iv1107*iv655
theorem iv1110_bound:realBounds iv1110 (38504570814407611363/1000000000000000000:ℝ) (19252285407206329293/500000000000000000:ℝ):=by
  unfold iv1110
  exact realBounds_mul iv1107_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1111:ℝ:=iv1108*iv1109
theorem iv1111_bound:realBounds iv1111 (-4291/25000000000000000:ℝ) (4291/25000000000000000:ℝ):=by
  unfold iv1111
  exact realBounds_mul iv1108_bound iv1109_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1112:ℝ:=-iv1111
theorem iv1112_bound:realBounds iv1112 (-4291/25000000000000000:ℝ) (4291/25000000000000000:ℝ):=by
  unfold iv1112
  exact realBounds_neg iv1111_bound (by norm_num) (by norm_num)

noncomputable def iv1113:ℝ:=iv1110+iv1112
theorem iv1113_bound:realBounds iv1113 (38504570814407439723/1000000000000000000:ℝ) (19252285407206415113/500000000000000000:ℝ):=by
  unfold iv1113
  exact realBounds_add iv1110_bound iv1112_bound (by norm_num) (by norm_num)

noncomputable def iv1114:ℝ:=iv1107*iv1109
theorem iv1114_bound:realBounds iv1114 (-787657/500000000000000000:ℝ) (787657/500000000000000000:ℝ):=by
  unfold iv1114
  exact realBounds_mul iv1107_bound iv1109_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1115:ℝ:=iv1108*iv655
theorem iv1115_bound:realBounds iv1115 (4195290928621132429/1000000000000000000:ℝ) (419529092862337457/100000000000000000:ℝ):=by
  unfold iv1115
  exact realBounds_mul iv1108_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1116:ℝ:=iv1114+iv1115
theorem iv1116_bound:realBounds iv1116 (839058185723911423/200000000000000000:ℝ) (1048822732156237471/250000000000000000:ℝ):=by
  unfold iv1116
  exact realBounds_add iv1114_bound iv1115_bound (by norm_num) (by norm_num)

noncomputable def iv1117:ℝ:=iv655*iv655
theorem iv1117_bound:realBounds iv1117 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1117
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1118:ℝ:=iv656*iv656
theorem iv1118_bound:realBounds iv1118 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1118
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1119:ℝ:=iv1117+iv1118
theorem iv1119_bound:realBounds iv1119 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1119
  exact realBounds_add iv1117_bound iv1118_bound (by norm_num) (by norm_num)

noncomputable def iv1120:ℝ:=1/iv1119
theorem iv1120_bound:realBounds iv1120 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1120
  exact realBounds_inv iv1119_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1121:ℝ:=iv1113*iv1120
theorem iv1121_bound:realBounds iv1121 (89229494326474973/200000000000000000:ℝ) (111536867908127563/250000000000000000:ℝ):=by
  unfold iv1121
  exact realBounds_mul iv1113_bound iv1120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1122:ℝ:=iv655*iv655
theorem iv1122_bound:realBounds iv1122 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1122
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1123:ℝ:=iv656*iv656
theorem iv1123_bound:realBounds iv1123 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1123
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1124:ℝ:=iv1122+iv1123
theorem iv1124_bound:realBounds iv1124 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1124
  exact realBounds_add iv1122_bound iv1123_bound (by norm_num) (by norm_num)

noncomputable def iv1125:ℝ:=1/iv1124
theorem iv1125_bound:realBounds iv1125 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1125
  exact realBounds_inv iv1124_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1126:ℝ:=iv1116*iv1125
theorem iv1126_bound:realBounds iv1126 (48610292258224667/1000000000000000000:ℝ) (486102922582951/10000000000000000:ℝ):=by
  unfold iv1126
  exact realBounds_mul iv1116_bound iv1125_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1127:ℝ:=iv124*iv215
theorem iv1127_bound:realBounds iv1127 (-61166350745708993/250000000000000000:ℝ) (-244665402982827539/1000000000000000000:ℝ):=by
  unfold iv1127
  exact realBounds_mul iv124_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1128:ℝ:=iv127*iv218
theorem iv1128_bound:realBounds iv1128 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1128
  exact realBounds_mul iv127_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1129:ℝ:=-iv1128
theorem iv1129_bound:realBounds iv1129 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1129
  exact realBounds_neg iv1128_bound (by norm_num) (by norm_num)

noncomputable def iv1130:ℝ:=iv1127+iv1129
theorem iv1130_bound:realBounds iv1130 (-39929630705900807/40000000000000000:ℝ) (-249560191911874153/250000000000000000:ℝ):=by
  unfold iv1130
  exact realBounds_add iv1127_bound iv1129_bound (by norm_num) (by norm_num)

noncomputable def iv1131:ℝ:=iv124*iv218
theorem iv1131_bound:realBounds iv1131 (400764600533576923/1000000000000000000:ℝ) (80152920106717397/200000000000000000:ℝ):=by
  unfold iv1131
  exact realBounds_mul iv124_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1132:ℝ:=iv127*iv215
theorem iv1132_bound:realBounds iv1132 (-115013788660564761/250000000000000000:ℝ) (-460055154642245501/1000000000000000000:ℝ):=by
  unfold iv1132
  exact realBounds_mul iv127_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1133:ℝ:=iv1131+iv1132
theorem iv1133_bound:realBounds iv1133 (-59290554108682121/1000000000000000000:ℝ) (-14822638527164629/250000000000000000:ℝ):=by
  unfold iv1133
  exact realBounds_add iv1131_bound iv1132_bound (by norm_num) (by norm_num)

noncomputable def iv1134:ℝ:=(-1:ℝ)*iv131
theorem iv1134_bound:realBounds iv1134 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv1134
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1135:ℝ:=(-1:ℝ)*iv134
theorem iv1135_bound:realBounds iv1135 (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=by
  unfold iv1135
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1136:ℝ:=iv1134*iv194
theorem iv1136_bound:realBounds iv1136 (-273574119711680813/1000000000000000000:ℝ) (-34196764963958681/125000000000000000:ℝ):=by
  unfold iv1136
  exact realBounds_mul iv1134_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1137:ℝ:=iv1135*iv197
theorem iv1137_bound:realBounds iv1137 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1137
  exact realBounds_mul iv1135_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1138:ℝ:=-iv1137
theorem iv1138_bound:realBounds iv1138 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1138
  exact realBounds_neg iv1137_bound (by norm_num) (by norm_num)

noncomputable def iv1139:ℝ:=iv1136+iv1138
theorem iv1139_bound:realBounds iv1139 (-996648385883111143/1000000000000000000:ℝ) (-996648385883080699/1000000000000000000:ℝ):=by
  unfold iv1139
  exact realBounds_add iv1136_bound iv1138_bound (by norm_num) (by norm_num)

noncomputable def iv1140:ℝ:=iv1134*iv197
theorem iv1140_bound:realBounds iv1140 (101434455395712503/250000000000000000:ℝ) (81147564316572351/200000000000000000:ℝ):=by
  unfold iv1140
  exact realBounds_mul iv1134_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1141:ℝ:=iv1135*iv194
theorem iv1141_bound:realBounds iv1141 (-243771217928743199/500000000000000000:ℝ) (-48754243585746739/100000000000000000:ℝ):=by
  unfold iv1141
  exact realBounds_mul iv1135_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1142:ℝ:=iv1140+iv1141
theorem iv1142_bound:realBounds iv1142 (-40902307137318193/500000000000000000:ℝ) (-16360922854921127/200000000000000000:ℝ):=by
  unfold iv1142
  exact realBounds_add iv1140_bound iv1141_bound (by norm_num) (by norm_num)

noncomputable def iv1143:ℝ:=iv1130+iv1139
theorem iv1143_bound:realBounds iv1143 (-997444576765315659/500000000000000000:ℝ) (-1994889153530577311/1000000000000000000:ℝ):=by
  unfold iv1143
  exact realBounds_add iv1130_bound iv1139_bound (by norm_num) (by norm_num)

noncomputable def iv1144:ℝ:=iv1133+iv1142
theorem iv1144_bound:realBounds iv1144 (-141095168383318507/1000000000000000000:ℝ) (-141095168383264151/1000000000000000000:ℝ):=by
  unfold iv1144
  exact realBounds_add iv1133_bound iv1142_bound (by norm_num) (by norm_num)

noncomputable def iv1145:ℝ:=(-1:ℝ)*iv110
theorem iv1145_bound:realBounds iv1145 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv1145
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1146:ℝ:=(-1:ℝ)*iv113
theorem iv1146_bound:realBounds iv1146 (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=by
  unfold iv1146
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1147:ℝ:=iv1145*iv215
theorem iv1147_bound:realBounds iv1147 (244665402982827539/1000000000000000000:ℝ) (61166350745708993/250000000000000000:ℝ):=by
  unfold iv1147
  exact realBounds_mul iv1145_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1148:ℝ:=iv1146*iv218
theorem iv1148_bound:realBounds iv1148 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1148
  exact realBounds_mul iv1146_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1149:ℝ:=-iv1148
theorem iv1149_bound:realBounds iv1149 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1149
  exact realBounds_neg iv1148_bound (by norm_num) (by norm_num)

noncomputable def iv1150:ℝ:=iv1147+iv1149
theorem iv1150_bound:realBounds iv1150 (-63613745210232083/125000000000000000:ℝ) (-508909961681833101/1000000000000000000:ℝ):=by
  unfold iv1150
  exact realBounds_add iv1147_bound iv1149_bound (by norm_num) (by norm_num)

noncomputable def iv1151:ℝ:=iv1145*iv218
theorem iv1151_bound:realBounds iv1151 (-80152920106717397/200000000000000000:ℝ) (-400764600533576923/1000000000000000000:ℝ):=by
  unfold iv1151
  exact realBounds_mul iv1145_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1152:ℝ:=iv1146*iv215
theorem iv1152_bound:realBounds iv1152 (-115013788660564761/250000000000000000:ℝ) (-460055154642245501/1000000000000000000:ℝ):=by
  unfold iv1152
  exact realBounds_mul iv1146_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1153:ℝ:=iv1151+iv1152
theorem iv1153_bound:realBounds iv1153 (-860819755175846029/1000000000000000000:ℝ) (-107602469396977803/125000000000000000:ℝ):=by
  unfold iv1153
  exact realBounds_add iv1151_bound iv1152_bound (by norm_num) (by norm_num)

noncomputable def iv1154:ℝ:=iv1143+iv1150
theorem iv1154_bound:realBounds iv1154 (-1251899557606243991/500000000000000000:ℝ) (-625949778803102603/250000000000000000:ℝ):=by
  unfold iv1154
  exact realBounds_add iv1143_bound iv1150_bound (by norm_num) (by norm_num)

noncomputable def iv1155:ℝ:=iv1144+iv1153
theorem iv1155_bound:realBounds iv1155 (-125239365444895567/125000000000000000:ℝ) (-40076596942363463/40000000000000000:ℝ):=by
  unfold iv1155
  exact realBounds_add iv1144_bound iv1153_bound (by norm_num) (by norm_num)

noncomputable def iv1156:ℝ:=iv131*iv152
theorem iv1156_bound:realBounds iv1156 (34196764963958681/125000000000000000:ℝ) (273574119711680813/1000000000000000000:ℝ):=by
  unfold iv1156
  exact realBounds_mul iv131_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1157:ℝ:=iv134*iv155
theorem iv1157_bound:realBounds iv1157 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1157
  exact realBounds_mul iv134_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1158:ℝ:=-iv1157
theorem iv1158_bound:realBounds iv1158 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1158
  exact realBounds_neg iv1157_bound (by norm_num) (by norm_num)

noncomputable def iv1159:ℝ:=iv1156+iv1158
theorem iv1159_bound:realBounds iv1159 (-224750073229880441/500000000000000000:ℝ) (-224750073229865219/500000000000000000:ℝ):=by
  unfold iv1159
  exact realBounds_add iv1156_bound iv1158_bound (by norm_num) (by norm_num)

noncomputable def iv1160:ℝ:=iv131*iv155
theorem iv1160_bound:realBounds iv1160 (101434455395712503/250000000000000000:ℝ) (81147564316572351/200000000000000000:ℝ):=by
  unfold iv1160
  exact realBounds_mul iv131_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1161:ℝ:=iv134*iv152
theorem iv1161_bound:realBounds iv1161 (48754243585746739/100000000000000000:ℝ) (243771217928743199/500000000000000000:ℝ):=by
  unfold iv1161
  exact realBounds_mul iv134_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1162:ℝ:=iv1160+iv1161
theorem iv1162_bound:realBounds iv1162 (446640128720158701/500000000000000000:ℝ) (893280257440348153/1000000000000000000:ℝ):=by
  unfold iv1162
  exact realBounds_add iv1160_bound iv1161_bound (by norm_num) (by norm_num)

noncomputable def iv1163:ℝ:=iv1154+iv1159
theorem iv1163_bound:realBounds iv1163 (-92290601927257777/31250000000000000:ℝ) (-59065985233442817/20000000000000000:ℝ):=by
  unfold iv1163
  exact realBounds_add iv1154_bound iv1159_bound (by norm_num) (by norm_num)

noncomputable def iv1164:ℝ:=iv1155+iv1162
theorem iv1164_bound:realBounds iv1164 (-54317333059423567/500000000000000000:ℝ) (-54317333059369211/500000000000000000:ℝ):=by
  unfold iv1164
  exact realBounds_add iv1155_bound iv1162_bound (by norm_num) (by norm_num)

noncomputable def iv1165:ℝ:=iv110*iv194
theorem iv1165_bound:realBounds iv1165 (-52500231597151359/200000000000000000:ℝ) (-4101580593527257/15625000000000000:ℝ):=by
  unfold iv1165
  exact realBounds_mul iv110_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1166:ℝ:=iv113*iv197
theorem iv1166_bound:realBounds iv1166 (-732047134922624271/1000000000000000000:ℝ) (-366023567461301373/500000000000000000:ℝ):=by
  unfold iv1166
  exact realBounds_mul iv113_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1167:ℝ:=-iv1166
theorem iv1167_bound:realBounds iv1167 (366023567461301373/500000000000000000:ℝ) (732047134922624271/1000000000000000000:ℝ):=by
  unfold iv1167
  exact realBounds_neg iv1166_bound (by norm_num) (by norm_num)

noncomputable def iv1168:ℝ:=iv1165+iv1167
theorem iv1168_bound:realBounds iv1168 (469545976936845951/1000000000000000000:ℝ) (469545976936879823/1000000000000000000:ℝ):=by
  unfold iv1168
  exact realBounds_add iv1165_bound iv1167_bound (by norm_num) (by norm_num)

noncomputable def iv1169:ℝ:=iv110*iv197
theorem iv1169_bound:realBounds iv1169 (77863102048076083/200000000000000000:ℝ) (389315510240393821/1000000000000000000:ℝ):=by
  unfold iv1169
  exact realBounds_mul iv110_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1170:ℝ:=iv113*iv194
theorem iv1170_bound:realBounds iv1170 (12339812797252783/25000000000000000:ℝ) (246796255945066027/500000000000000000:ℝ):=by
  unfold iv1170
  exact realBounds_mul iv113_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1171:ℝ:=iv1169+iv1170
theorem iv1171_bound:realBounds iv1171 (176581604426098347/200000000000000000:ℝ) (7063264177044207/8000000000000000:ℝ):=by
  unfold iv1171
  exact realBounds_add iv1169_bound iv1170_bound (by norm_num) (by norm_num)

noncomputable def iv1172:ℝ:=iv1163+iv1168
theorem iv1172_bound:realBounds iv1172 (-2483753284735402913/1000000000000000000:ℝ) (-2483753284735261027/1000000000000000000:ℝ):=by
  unfold iv1172
  exact realBounds_add iv1163_bound iv1168_bound (by norm_num) (by norm_num)

noncomputable def iv1173:ℝ:=iv1164+iv1171
theorem iv1173_bound:realBounds iv1173 (774273356011644601/1000000000000000000:ℝ) (774273356011787453/1000000000000000000:ℝ):=by
  unfold iv1173
  exact realBounds_add iv1164_bound iv1171_bound (by norm_num) (by norm_num)

noncomputable def iv1174:ℝ:=(-1:ℝ)*iv124
theorem iv1174_bound:realBounds iv1174 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv1174
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1175:ℝ:=(-1:ℝ)*iv127
theorem iv1175_bound:realBounds iv1175 (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=by
  unfold iv1175
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1176:ℝ:=iv1174*iv152
theorem iv1176_bound:realBounds iv1176 (4101580593527257/15625000000000000:ℝ) (52500231597151359/200000000000000000:ℝ):=by
  unfold iv1176
  exact realBounds_mul iv1174_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1177:ℝ:=iv1175*iv155
theorem iv1177_bound:realBounds iv1177 (366023567461301373/500000000000000000:ℝ) (732047134922624271/1000000000000000000:ℝ):=by
  unfold iv1177
  exact realBounds_mul iv1175_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1178:ℝ:=-iv1177
theorem iv1178_bound:realBounds iv1178 (-732047134922624271/1000000000000000000:ℝ) (-366023567461301373/500000000000000000:ℝ):=by
  unfold iv1178
  exact realBounds_neg iv1177_bound (by norm_num) (by norm_num)

noncomputable def iv1179:ℝ:=iv1176+iv1178
theorem iv1179_bound:realBounds iv1179 (-469545976936879823/1000000000000000000:ℝ) (-469545976936845951/1000000000000000000:ℝ):=by
  unfold iv1179
  exact realBounds_add iv1176_bound iv1178_bound (by norm_num) (by norm_num)

noncomputable def iv1180:ℝ:=iv1174*iv155
theorem iv1180_bound:realBounds iv1180 (77863102048076083/200000000000000000:ℝ) (389315510240393821/1000000000000000000:ℝ):=by
  unfold iv1180
  exact realBounds_mul iv1174_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1181:ℝ:=iv1175*iv152
theorem iv1181_bound:realBounds iv1181 (12339812797252783/25000000000000000:ℝ) (246796255945066027/500000000000000000:ℝ):=by
  unfold iv1181
  exact realBounds_mul iv1175_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1182:ℝ:=iv1180+iv1181
theorem iv1182_bound:realBounds iv1182 (176581604426098347/200000000000000000:ℝ) (7063264177044207/8000000000000000:ℝ):=by
  unfold iv1182
  exact realBounds_add iv1180_bound iv1181_bound (by norm_num) (by norm_num)

noncomputable def iv1183:ℝ:=iv1172+iv1179
theorem iv1183_bound:realBounds iv1183 (-184581203854517671/62500000000000000:ℝ) (-1476649630836053489/500000000000000000:ℝ):=by
  unfold iv1183
  exact realBounds_add iv1172_bound iv1179_bound (by norm_num) (by norm_num)

noncomputable def iv1184:ℝ:=iv1173+iv1182
theorem iv1184_bound:realBounds iv1184 (103573836133883521/62500000000000000:ℝ) (103573836133894583/62500000000000000:ℝ):=by
  unfold iv1184
  exact realBounds_add iv1173_bound iv1182_bound (by norm_num) (by norm_num)

noncomputable def iv1185:ℝ:=-iv656
theorem iv1185_bound:realBounds iv1185 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1185
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1186:ℝ:=iv1183*iv655
theorem iv1186_bound:realBounds iv1186 (13718113335575156367/500000000000000000:ℝ) (13718113335577093327/500000000000000000:ℝ):=by
  unfold iv1186
  exact realBounds_mul iv1183_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1187:ℝ:=iv1184*iv1185
theorem iv1187_bound:realBounds iv1187 (-629857/1000000000000000000:ℝ) (629857/1000000000000000000:ℝ):=by
  unfold iv1187
  exact realBounds_mul iv1184_bound iv1185_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1188:ℝ:=-iv1187
theorem iv1188_bound:realBounds iv1188 (-629857/1000000000000000000:ℝ) (629857/1000000000000000000:ℝ):=by
  unfold iv1188
  exact realBounds_neg iv1187_bound (by norm_num) (by norm_num)

noncomputable def iv1189:ℝ:=iv1186+iv1188
theorem iv1189_bound:realBounds iv1189 (27436226671149682877/1000000000000000000:ℝ) (27436226671154816511/1000000000000000000:ℝ):=by
  unfold iv1189
  exact realBounds_add iv1186_bound iv1188_bound (by norm_num) (by norm_num)

noncomputable def iv1190:ℝ:=iv1183*iv1185
theorem iv1190_bound:realBounds iv1190 (-561241/500000000000000000:ℝ) (561241/500000000000000000:ℝ):=by
  unfold iv1190
  exact realBounds_mul iv1183_bound iv1185_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1191:ℝ:=iv1184*iv655
theorem iv1191_bound:realBounds iv1191 (-15395257946254645571/1000000000000000000:ℝ) (-15395257946251743751/1000000000000000000:ℝ):=by
  unfold iv1191
  exact realBounds_mul iv1184_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1192:ℝ:=iv1190+iv1191
theorem iv1192_bound:realBounds iv1192 (-15395257946255768053/1000000000000000000:ℝ) (-15395257946250621269/1000000000000000000:ℝ):=by
  unfold iv1192
  exact realBounds_add iv1190_bound iv1191_bound (by norm_num) (by norm_num)

noncomputable def iv1193:ℝ:=iv655*iv655
theorem iv1193_bound:realBounds iv1193 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1193
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1194:ℝ:=iv656*iv656
theorem iv1194_bound:realBounds iv1194 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1194
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1195:ℝ:=iv1193+iv1194
theorem iv1195_bound:realBounds iv1195 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1195
  exact realBounds_add iv1193_bound iv1194_bound (by norm_num) (by norm_num)

noncomputable def iv1196:ℝ:=1/iv1195
theorem iv1196_bound:realBounds iv1196 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1196
  exact realBounds_inv iv1195_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1197:ℝ:=iv1189*iv1196
theorem iv1197_bound:realBounds iv1197 (158950001279926417/500000000000000000:ℝ) (158950001279982141/500000000000000000:ℝ):=by
  unfold iv1197
  exact realBounds_mul iv1189_bound iv1196_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1198:ℝ:=iv655*iv655
theorem iv1198_bound:realBounds iv1198 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1198
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1199:ℝ:=iv656*iv656
theorem iv1199_bound:realBounds iv1199 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1199
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
