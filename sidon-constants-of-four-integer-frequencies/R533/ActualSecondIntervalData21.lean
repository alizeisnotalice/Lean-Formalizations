module
public import R533.ActualSecondIntervalData20

@[expose] public section
namespace R533.Actual
noncomputable def iv2100:ℝ:=(121:ℝ)*iv2099
theorem iv2100_bound:realBounds iv2100 (121/1000:ℝ) (121/1000:ℝ):=by
  unfold iv2100
  exact realBounds_mul (realBounds_exact (121:ℝ)) iv2099_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2101:ℝ:=1/(1000:ℝ)
theorem iv2101_bound:realBounds iv2101 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2101
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2102:ℝ:=(-228:ℝ)*iv2101
theorem iv2102_bound:realBounds iv2102 (-57/250:ℝ) (-57/250:ℝ):=by
  unfold iv2102
  exact realBounds_mul (realBounds_exact (-228:ℝ)) iv2101_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2103:ℝ:=1/(1000:ℝ)
theorem iv2103_bound:realBounds iv2103 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2103
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2104:ℝ:=(9:ℝ)*iv2103
theorem iv2104_bound:realBounds iv2104 (9/1000:ℝ) (9/1000:ℝ):=by
  unfold iv2104
  exact realBounds_mul (realBounds_exact (9:ℝ)) iv2103_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2105:ℝ:=1/(1000:ℝ)
theorem iv2105_bound:realBounds iv2105 (1/1000:ℝ) (1/1000:ℝ):=by
  unfold iv2105
  exact realBounds_inv (realBounds_exact (1000:ℝ)) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2106:ℝ:=(330:ℝ)*iv2105
theorem iv2106_bound:realBounds iv2106 (33/100:ℝ) (33/100:ℝ):=by
  unfold iv2106
  exact realBounds_mul (realBounds_exact (330:ℝ)) iv2105_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivB00:ℝ:=iv2092
theorem ivB00_bound:realBounds ivB00 (233/1000:ℝ) (233/1000:ℝ):=iv2092_bound

noncomputable def ivB01:ℝ:=iv2094
theorem ivB01_bound:realBounds ivB01 (107/500:ℝ) (107/500:ℝ):=iv2094_bound

noncomputable def iv2109:ℝ:=iv2092*iv2092
theorem iv2109_bound:realBounds iv2109 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2109
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2110:ℝ:=iv2094*iv2094
theorem iv2110_bound:realBounds iv2110 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2110
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2111:ℝ:=iv2109+iv2110
theorem iv2111_bound:realBounds iv2111 (20017/200000:ℝ) (20017/200000:ℝ):=by
  unfold iv2111
  exact realBounds_add iv2109_bound iv2110_bound (by norm_num) (by norm_num)

noncomputable def iv2112:ℝ:=iv2111*(10000:ℝ)
theorem iv2112_bound:realBounds iv2112 (20017/20:ℝ) (20017/20:ℝ):=by
  unfold iv2112
  exact realBounds_mul iv2111_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivB0_norm_bound_raw:iv2112 < (1156:ℝ):=realBounds_lt iv2112_bound (by norm_num)

noncomputable def ivB10:ℝ:=iv2096
theorem ivB10_bound:realBounds ivB10 (-323/1000:ℝ) (-323/1000:ℝ):=iv2096_bound

noncomputable def ivB11:ℝ:=iv2098
theorem ivB11_bound:realBounds ivB11 (-7/1000:ℝ) (-7/1000:ℝ):=iv2098_bound

noncomputable def iv2116:ℝ:=iv2096*iv2096
theorem iv2116_bound:realBounds iv2116 (104329/1000000:ℝ) (104329/1000000:ℝ):=by
  unfold iv2116
  exact realBounds_mul iv2096_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2117:ℝ:=iv2098*iv2098
theorem iv2117_bound:realBounds iv2117 (49/1000000:ℝ) (49/1000000:ℝ):=by
  unfold iv2117
  exact realBounds_mul iv2098_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2118:ℝ:=iv2116+iv2117
theorem iv2118_bound:realBounds iv2118 (52189/500000:ℝ) (52189/500000:ℝ):=by
  unfold iv2118
  exact realBounds_add iv2116_bound iv2117_bound (by norm_num) (by norm_num)

noncomputable def iv2119:ℝ:=iv2118*(10000:ℝ)
theorem iv2119_bound:realBounds iv2119 (52189/50:ℝ) (52189/50:ℝ):=by
  unfold iv2119
  exact realBounds_mul iv2118_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivB1_norm_bound_raw:iv2119 < (1156:ℝ):=realBounds_lt iv2119_bound (by norm_num)

noncomputable def ivB20:ℝ:=iv2100
theorem ivB20_bound:realBounds ivB20 (121/1000:ℝ) (121/1000:ℝ):=iv2100_bound

noncomputable def ivB21:ℝ:=iv2102
theorem ivB21_bound:realBounds ivB21 (-57/250:ℝ) (-57/250:ℝ):=iv2102_bound

noncomputable def iv2123:ℝ:=iv2100*iv2100
theorem iv2123_bound:realBounds iv2123 (14641/1000000:ℝ) (14641/1000000:ℝ):=by
  unfold iv2123
  exact realBounds_mul iv2100_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2124:ℝ:=iv2102*iv2102
theorem iv2124_bound:realBounds iv2124 (3249/62500:ℝ) (3249/62500:ℝ):=by
  unfold iv2124
  exact realBounds_mul iv2102_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2125:ℝ:=iv2123+iv2124
theorem iv2125_bound:realBounds iv2125 (533/8000:ℝ) (533/8000:ℝ):=by
  unfold iv2125
  exact realBounds_add iv2123_bound iv2124_bound (by norm_num) (by norm_num)

noncomputable def iv2126:ℝ:=iv2125*(10000:ℝ)
theorem iv2126_bound:realBounds iv2126 (2665/4:ℝ) (2665/4:ℝ):=by
  unfold iv2126
  exact realBounds_mul iv2125_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivB2_norm_bound_raw:iv2126 < (1156:ℝ):=realBounds_lt iv2126_bound (by norm_num)

noncomputable def ivB30:ℝ:=iv2104
theorem ivB30_bound:realBounds ivB30 (9/1000:ℝ) (9/1000:ℝ):=iv2104_bound

noncomputable def ivB31:ℝ:=iv2106
theorem ivB31_bound:realBounds ivB31 (33/100:ℝ) (33/100:ℝ):=iv2106_bound

noncomputable def iv2130:ℝ:=iv2104*iv2104
theorem iv2130_bound:realBounds iv2130 (81/1000000:ℝ) (81/1000000:ℝ):=by
  unfold iv2130
  exact realBounds_mul iv2104_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2131:ℝ:=iv2106*iv2106
theorem iv2131_bound:realBounds iv2131 (1089/10000:ℝ) (1089/10000:ℝ):=by
  unfold iv2131
  exact realBounds_mul iv2106_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2132:ℝ:=iv2130+iv2131
theorem iv2132_bound:realBounds iv2132 (108981/1000000:ℝ) (108981/1000000:ℝ):=by
  unfold iv2132
  exact realBounds_add iv2130_bound iv2131_bound (by norm_num) (by norm_num)

noncomputable def iv2133:ℝ:=iv2132*(10000:ℝ)
theorem iv2133_bound:realBounds iv2133 (108981/100:ℝ) (108981/100:ℝ):=by
  unfold iv2133
  exact realBounds_mul iv2132_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivB3_norm_bound_raw:iv2133 < (1156:ℝ):=realBounds_lt iv2133_bound (by norm_num)

noncomputable def iv2135:ℝ:=iv923*(-1:ℝ)
theorem iv2135_bound:realBounds iv2135 (-14851103165729369/250000000000000000:ℝ) (-59404412662868421/1000000000000000000:ℝ):=by
  unfold iv2135
  exact realBounds_mul iv923_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2136:ℝ:=iv928*(-1:ℝ)
theorem iv2136_bound:realBounds iv2136 (-257411637180258899/1000000000000000000:ℝ) (-128705818590088701/500000000000000000:ℝ):=by
  unfold iv2136
  exact realBounds_mul iv928_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2137:ℝ:=iv1001*(-1:ℝ)
theorem iv2137_bound:realBounds iv2137 (260715786729604153/1000000000000000000:ℝ) (52143157345941831/200000000000000000:ℝ):=by
  unfold iv2137
  exact realBounds_mul iv1001_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2138:ℝ:=iv1006*(-1:ℝ)
theorem iv2138_bound:realBounds iv2138 (-433945355472057563/1000000000000000000:ℝ) (-216972677735962151/500000000000000000:ℝ):=by
  unfold iv2138
  exact realBounds_mul iv1006_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2139:ℝ:=iv769+iv847
theorem iv2139_bound:realBounds iv2139 (-66011868548107967/250000000000000000:ℝ) (-66011868548067581/250000000000000000:ℝ):=by
  unfold iv2139
  exact realBounds_add iv769_bound iv847_bound (by norm_num) (by norm_num)

noncomputable def iv2140:ℝ:=iv2139+iv2135
theorem iv2140_bound:realBounds iv2140 (-10107871464229667/31250000000000000:ℝ) (-64690377371027749/200000000000000000:ℝ):=by
  unfold iv2140
  exact realBounds_add iv2139_bound iv2135_bound (by norm_num) (by norm_num)

noncomputable def iv2141:ℝ:=iv2140+iv2137
theorem iv2141_bound:realBounds iv2141 (-62736100125745191/1000000000000000000:ℝ) (-6273610012542959/100000000000000000:ℝ):=by
  unfold iv2141
  exact realBounds_add iv2140_bound iv2137_bound (by norm_num) (by norm_num)

noncomputable def iv2142:ℝ:=iv774+iv852
theorem iv2142_bound:realBounds iv2142 (217858602659787757/500000000000000000:ℝ) (435717205319747703/1000000000000000000:ℝ):=by
  unfold iv2142
  exact realBounds_add iv774_bound iv852_bound (by norm_num) (by norm_num)

noncomputable def iv2143:ℝ:=iv2142+iv2136
theorem iv2143_bound:realBounds iv2143 (35661113627863323/200000000000000000:ℝ) (178305568139570301/1000000000000000000:ℝ):=by
  unfold iv2143
  exact realBounds_add iv2142_bound iv2136_bound (by norm_num) (by norm_num)

noncomputable def iv2144:ℝ:=iv2143+iv2138
theorem iv2144_bound:realBounds iv2144 (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=by
  unfold iv2144
  exact realBounds_add iv2143_bound iv2138_bound (by norm_num) (by norm_num)

noncomputable def ivWeight0Re:ℝ:=iv2141
theorem ivWeight0Re_bound:realBounds ivWeight0Re (-62736100125745191/1000000000000000000:ℝ) (-6273610012542959/100000000000000000:ℝ):=iv2141_bound

noncomputable def ivWeight0Im:ℝ:=iv2144
theorem ivWeight0Im_bound:realBounds ivWeight0Im (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=iv2144_bound

noncomputable def iv2147:ℝ:=-iv2144
theorem iv2147_bound:realBounds iv2147 (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=by
  unfold iv2147
  exact realBounds_neg iv2144_bound (by norm_num) (by norm_num)

noncomputable def iv2148:ℝ:=iv769*iv2141
theorem iv2148_bound:realBounds iv2148 (-3378497611693307/1000000000000000000:ℝ) (-3378497611672933/1000000000000000000:ℝ):=by
  unfold iv2148
  exact realBounds_mul iv769_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2149:ℝ:=iv774*iv2147
theorem iv2149_bound:realBounds iv2149 (34083482225477577/500000000000000000:ℝ) (34083482225540503/500000000000000000:ℝ):=by
  unfold iv2149
  exact realBounds_mul iv774_bound iv2147_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2150:ℝ:=-iv2149
theorem iv2150_bound:realBounds iv2150 (-34083482225540503/500000000000000000:ℝ) (-34083482225477577/500000000000000000:ℝ):=by
  unfold iv2150
  exact realBounds_neg iv2149_bound (by norm_num) (by norm_num)

noncomputable def iv2151:ℝ:=iv2148+iv2150
theorem iv2151_bound:realBounds iv2151 (-71545462062774313/1000000000000000000:ℝ) (-71545462062628087/1000000000000000000:ℝ):=by
  unfold iv2151
  exact realBounds_add iv2148_bound iv2150_bound (by norm_num) (by norm_num)

noncomputable def iv2152:ℝ:=iv769*iv2147
theorem iv2152_bound:realBounds iv2152 (1376684889918507/100000000000000000:ℝ) (13766848899219669/1000000000000000000:ℝ):=by
  unfold iv2152
  exact realBounds_mul iv769_bound iv2147_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2153:ℝ:=iv774*iv2141
theorem iv2153_bound:realBounds iv2153 (-4182183015886331/250000000000000000:ℝ) (-16728732063455603/1000000000000000000:ℝ):=by
  unfold iv2153
  exact realBounds_mul iv774_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2154:ℝ:=iv2152+iv2153
theorem iv2154_bound:realBounds iv2154 (-1480941582180127/500000000000000000:ℝ) (-1480941582117967/500000000000000000:ℝ):=by
  unfold iv2154
  exact realBounds_add iv2152_bound iv2153_bound (by norm_num) (by norm_num)

noncomputable def iv2155:ℝ:=iv2141*iv2141
theorem iv2155_bound:realBounds iv2155 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2155
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2156:ℝ:=iv2144*iv2144
theorem iv2156_bound:realBounds iv2156 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2156
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2157:ℝ:=iv2155+iv2156
theorem iv2157_bound:realBounds iv2157 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2157
  exact realBounds_add iv2155_bound iv2156_bound (by norm_num) (by norm_num)

noncomputable def iv2158:ℝ:=1/iv2157
theorem iv2158_bound:realBounds iv2158 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2158
  exact realBounds_inv iv2157_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2159:ℝ:=iv2151*iv2158
theorem iv2159_bound:realBounds iv2159 (-258147004557848363/250000000000000000:ℝ) (-1032588018225744487/1000000000000000000:ℝ):=by
  unfold iv2159
  exact realBounds_mul iv2151_bound iv2158_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2160:ℝ:=iv2141*iv2141
theorem iv2160_bound:realBounds iv2160 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2160
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2161:ℝ:=iv2144*iv2144
theorem iv2161_bound:realBounds iv2161 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2161
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2162:ℝ:=iv2160+iv2161
theorem iv2162_bound:realBounds iv2162 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2162
  exact realBounds_add iv2160_bound iv2161_bound (by norm_num) (by norm_num)

noncomputable def iv2163:ℝ:=1/iv2162
theorem iv2163_bound:realBounds iv2163 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2163
  exact realBounds_inv iv2162_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2164:ℝ:=iv2154*iv2163
theorem iv2164_bound:realBounds iv2164 (-10686928907651141/250000000000000000:ℝ) (-42747715628663809/1000000000000000000:ℝ):=by
  unfold iv2164
  exact realBounds_mul iv2154_bound iv2163_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2165:ℝ:=-iv2144
theorem iv2165_bound:realBounds iv2165 (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=by
  unfold iv2165
  exact realBounds_neg iv2144_bound (by norm_num) (by norm_num)

noncomputable def iv2166:ℝ:=iv847*iv2141
theorem iv2166_bound:realBounds iv2166 (19943806390469367/1000000000000000000:ℝ) (3988761278115291/200000000000000000:ℝ):=by
  unfold iv2166
  exact realBounds_mul iv847_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2167:ℝ:=iv852*iv2165
theorem iv2167_bound:realBounds iv2167 (2701230578374297/62500000000000000:ℝ) (43219689254075521/1000000000000000000:ℝ):=by
  unfold iv2167
  exact realBounds_mul iv852_bound iv2165_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2168:ℝ:=-iv2167
theorem iv2168_bound:realBounds iv2168 (-43219689254075521/1000000000000000000:ℝ) (-2701230578374297/62500000000000000:ℝ):=by
  unfold iv2168
  exact realBounds_neg iv2167_bound (by norm_num) (by norm_num)

noncomputable def iv2169:ℝ:=iv2166+iv2168
theorem iv2169_bound:realBounds iv2169 (-11637941431803077/500000000000000000:ℝ) (-23275882863412297/1000000000000000000:ℝ):=by
  unfold iv2169
  exact realBounds_add iv2166_bound iv2168_bound (by norm_num) (by norm_num)

noncomputable def iv2170:ℝ:=iv847*iv2165
theorem iv2170_bound:realBounds iv2170 (-20316972261876649/250000000000000000:ℝ) (-81267889047356047/1000000000000000000:ℝ):=by
  unfold iv2170
  exact realBounds_mul iv847_bound iv2165_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2171:ℝ:=iv852*iv2141
theorem iv2171_bound:realBounds iv2171 (-2651616538976061/250000000000000000:ℝ) (-10606466155845647/1000000000000000000:ℝ):=by
  unfold iv2171
  exact realBounds_mul iv852_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2172:ℝ:=iv2170+iv2171
theorem iv2172_bound:realBounds iv2172 (-2296858880085271/25000000000000000:ℝ) (-45937177601600847/500000000000000000:ℝ):=by
  unfold iv2172
  exact realBounds_add iv2170_bound iv2171_bound (by norm_num) (by norm_num)

noncomputable def iv2173:ℝ:=iv2141*iv2141
theorem iv2173_bound:realBounds iv2173 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2173
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2174:ℝ:=iv2144*iv2144
theorem iv2174_bound:realBounds iv2174 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2174
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2175:ℝ:=iv2173+iv2174
theorem iv2175_bound:realBounds iv2175 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2175
  exact realBounds_add iv2173_bound iv2174_bound (by norm_num) (by norm_num)

noncomputable def iv2176:ℝ:=1/iv2175
theorem iv2176_bound:realBounds iv2176 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2176
  exact realBounds_inv iv2175_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2177:ℝ:=iv2169*iv2176
theorem iv2177_bound:realBounds iv2177 (-167965913321163823/500000000000000000:ℝ) (-83982956659594647/250000000000000000:ℝ):=by
  unfold iv2177
  exact realBounds_mul iv2169_bound iv2176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2178:ℝ:=iv2141*iv2141
theorem iv2178_bound:realBounds iv2178 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2178
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2179:ℝ:=iv2144*iv2144
theorem iv2179_bound:realBounds iv2179 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2179
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2180:ℝ:=iv2178+iv2179
theorem iv2180_bound:realBounds iv2180 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2180
  exact realBounds_add iv2178_bound iv2179_bound (by norm_num) (by norm_num)

noncomputable def iv2181:ℝ:=1/iv2180
theorem iv2181_bound:realBounds iv2181 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2181
  exact realBounds_inv iv2180_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2182:ℝ:=iv2172*iv2181
theorem iv2182_bound:realBounds iv2182 (-41437096266557751/31250000000000000:ℝ) (-1325987080522285529/1000000000000000000:ℝ):=by
  unfold iv2182
  exact realBounds_mul iv2172_bound iv2181_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2183:ℝ:=-iv2144
theorem iv2183_bound:realBounds iv2183 (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=by
  unfold iv2183
  exact realBounds_neg iv2144_bound (by norm_num) (by norm_num)

noncomputable def iv2184:ℝ:=iv2135*iv2141
theorem iv2184_bound:realBounds iv2184 (74536023614201/20000000000000000:ℝ) (3726801180731877/1000000000000000000:ℝ):=by
  unfold iv2184
  exact realBounds_mul iv2135_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2185:ℝ:=iv2136*iv2183
theorem iv2185_bound:realBounds iv2185 (-32902328092867029/500000000000000000:ℝ) (-65804656185613619/1000000000000000000:ℝ):=by
  unfold iv2185
  exact realBounds_mul iv2136_bound iv2183_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2186:ℝ:=-iv2185
theorem iv2186_bound:realBounds iv2186 (65804656185613619/1000000000000000000:ℝ) (32902328092867029/500000000000000000:ℝ):=by
  unfold iv2186
  exact realBounds_neg iv2185_bound (by norm_num) (by norm_num)

noncomputable def iv2187:ℝ:=iv2184+iv2186
theorem iv2187_bound:realBounds iv2187 (69531457366323669/1000000000000000000:ℝ) (13906291473293187/200000000000000000:ℝ):=by
  unfold iv2187
  exact realBounds_add iv2184_bound iv2186_bound (by norm_num) (by norm_num)

noncomputable def iv2188:ℝ:=iv2135*iv2183
theorem iv2188_bound:realBounds iv2188 (-15186131419774607/1000000000000000000:ℝ) (-379653285493477/25000000000000000:ℝ):=by
  unfold iv2188
  exact realBounds_mul iv2135_bound iv2183_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2189:ℝ:=iv2136*iv2141
theorem iv2189_bound:realBounds iv2189 (16149002243586363/1000000000000000000:ℝ) (4037250560918179/250000000000000000:ℝ):=by
  unfold iv2189
  exact realBounds_mul iv2136_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2190:ℝ:=iv2188+iv2189
theorem iv2190_bound:realBounds iv2190 (240717705952939/250000000000000000:ℝ) (240717705983409/250000000000000000:ℝ):=by
  unfold iv2190
  exact realBounds_add iv2188_bound iv2189_bound (by norm_num) (by norm_num)

noncomputable def iv2191:ℝ:=iv2141*iv2141
theorem iv2191_bound:realBounds iv2191 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2191
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2192:ℝ:=iv2144*iv2144
theorem iv2192_bound:realBounds iv2192 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2192
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2193:ℝ:=iv2191+iv2192
theorem iv2193_bound:realBounds iv2193 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2193
  exact realBounds_add iv2191_bound iv2192_bound (by norm_num) (by norm_num)

noncomputable def iv2194:ℝ:=1/iv2193
theorem iv2194_bound:realBounds iv2194 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2194
  exact realBounds_inv iv2193_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2195:ℝ:=iv2187*iv2194
theorem iv2195_bound:realBounds iv2195 (501760333194797323/500000000000000000:ℝ) (1003520666395086847/1000000000000000000:ℝ):=by
  unfold iv2195
  exact realBounds_mul iv2187_bound iv2194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2196:ℝ:=iv2141*iv2141
theorem iv2196_bound:realBounds iv2196 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2196
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2197:ℝ:=iv2144*iv2144
theorem iv2197_bound:realBounds iv2197 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2197
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2198:ℝ:=iv2196+iv2197
theorem iv2198_bound:realBounds iv2198 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2198
  exact realBounds_add iv2196_bound iv2197_bound (by norm_num) (by norm_num)

noncomputable def iv2199:ℝ:=1/iv2198
theorem iv2199_bound:realBounds iv2199 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2199
  exact realBounds_inv iv2198_bound (by norm_num) (by norm_num) (by norm_num)

end R533.Actual
