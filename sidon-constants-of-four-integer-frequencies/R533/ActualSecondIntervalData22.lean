module
public import R533.ActualSecondIntervalData21

@[expose] public section
namespace R533.Actual
noncomputable def iv2200:ℝ:=iv2190*iv2199
theorem iv2200_bound:realBounds iv2200 (1389674267386581/100000000000000000:ℝ) (86854641722953/6250000000000000:ℝ):=by
  unfold iv2200
  exact realBounds_mul iv2190_bound iv2199_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2201:ℝ:=-iv2144
theorem iv2201_bound:realBounds iv2201 (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=by
  unfold iv2201
  exact realBounds_neg iv2144_bound (by norm_num) (by norm_num)

noncomputable def iv2202:ℝ:=iv2137*iv2141
theorem iv2202_bound:realBounds iv2202 (-16356291700637463/1000000000000000000:ℝ) (-16356291700548593/1000000000000000000:ℝ):=by
  unfold iv2202
  exact realBounds_mul iv2137_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2203:ℝ:=iv2138*iv2201
theorem iv2203_bound:realBounds iv2203 (-110933698386907469/1000000000000000000:ℝ) (-6933356149169093/62500000000000000:ℝ):=by
  unfold iv2203
  exact realBounds_mul iv2138_bound iv2201_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2204:ℝ:=-iv2203
theorem iv2204_bound:realBounds iv2204 (6933356149169093/62500000000000000:ℝ) (110933698386907469/1000000000000000000:ℝ):=by
  unfold iv2204
  exact realBounds_neg iv2203_bound (by norm_num) (by norm_num)

noncomputable def iv2205:ℝ:=iv2202+iv2204
theorem iv2205_bound:realBounds iv2205 (3783096267442721/40000000000000000:ℝ) (23644351671589719/250000000000000000:ℝ):=by
  unfold iv2205
  exact realBounds_add iv2202_bound iv2204_bound (by norm_num) (by norm_num)

noncomputable def iv2206:ℝ:=iv2137*iv2201
theorem iv2206_bound:realBounds iv2206 (66649328273743367/1000000000000000000:ℝ) (66649328273871093/1000000000000000000:ℝ):=by
  unfold iv2206
  exact realBounds_mul iv2137_bound iv2201_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2207:ℝ:=iv2138*iv2141
theorem iv2207_bound:realBounds iv2207 (13612019634925889/500000000000000000:ℝ) (27224039269997093/1000000000000000000:ℝ):=by
  unfold iv2207
  exact realBounds_mul iv2138_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2208:ℝ:=iv2206+iv2207
theorem iv2208_bound:realBounds iv2208 (18774673508719029/200000000000000000:ℝ) (46936683771934093/500000000000000000:ℝ):=by
  unfold iv2208
  exact realBounds_add iv2206_bound iv2207_bound (by norm_num) (by norm_num)

noncomputable def iv2209:ℝ:=iv2141*iv2141
theorem iv2209_bound:realBounds iv2209 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2209
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2210:ℝ:=iv2144*iv2144
theorem iv2210_bound:realBounds iv2210 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2210
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2211:ℝ:=iv2209+iv2210
theorem iv2211_bound:realBounds iv2211 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2211
  exact realBounds_add iv2209_bound iv2210_bound (by norm_num) (by norm_num)

noncomputable def iv2212:ℝ:=1/iv2211
theorem iv2212_bound:realBounds iv2212 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2212
  exact realBounds_inv iv2211_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2213:ℝ:=iv2205*iv2212
theorem iv2213_bound:realBounds iv2213 (1364999178472143643/1000000000000000000:ℝ) (341249794620254763/250000000000000000:ℝ):=by
  unfold iv2213
  exact realBounds_mul iv2205_bound iv2212_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2214:ℝ:=iv2141*iv2141
theorem iv2214_bound:realBounds iv2214 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2214
  exact realBounds_mul iv2141_bound iv2141_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2215:ℝ:=iv2144*iv2144
theorem iv2215_bound:realBounds iv2215 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2215
  exact realBounds_mul iv2144_bound iv2144_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2216:ℝ:=iv2214+iv2215
theorem iv2216_bound:realBounds iv2216 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2216
  exact realBounds_add iv2214_bound iv2215_bound (by norm_num) (by norm_num)

noncomputable def iv2217:ℝ:=1/iv2216
theorem iv2217_bound:realBounds iv2217 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2217
  exact realBounds_inv iv2216_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2218:ℝ:=iv2208*iv2217
theorem iv2218_bound:realBounds iv2218 (677419026738320029/500000000000000000:ℝ) (677419026742611801/500000000000000000:ℝ):=by
  unfold iv2218
  exact realBounds_mul iv2208_bound iv2217_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivR00Re:ℝ:=iv2159
theorem ivR00Re_bound:realBounds ivR00Re (-258147004557848363/250000000000000000:ℝ) (-1032588018225744487/1000000000000000000:ℝ):=iv2159_bound

noncomputable def ivR00Im:ℝ:=iv2164
theorem ivR00Im_bound:realBounds ivR00Im (-10686928907651141/250000000000000000:ℝ) (-42747715628663809/1000000000000000000:ℝ):=iv2164_bound

noncomputable def ivR01Re:ℝ:=iv2177
theorem ivR01Re_bound:realBounds ivR01Re (-167965913321163823/500000000000000000:ℝ) (-83982956659594647/250000000000000000:ℝ):=iv2177_bound

noncomputable def ivR01Im:ℝ:=iv2182
theorem ivR01Im_bound:realBounds ivR01Im (-41437096266557751/31250000000000000:ℝ) (-1325987080522285529/1000000000000000000:ℝ):=iv2182_bound

noncomputable def ivR02Re:ℝ:=iv2195
theorem ivR02Re_bound:realBounds ivR02Re (501760333194797323/500000000000000000:ℝ) (1003520666395086847/1000000000000000000:ℝ):=iv2195_bound

noncomputable def ivR02Im:ℝ:=iv2200
theorem ivR02Im_bound:realBounds ivR02Im (1389674267386581/100000000000000000:ℝ) (86854641722953/6250000000000000:ℝ):=iv2200_bound

noncomputable def ivR03Re:ℝ:=iv2213
theorem ivR03Re_bound:realBounds ivR03Re (1364999178472143643/1000000000000000000:ℝ) (341249794620254763/250000000000000000:ℝ):=iv2213_bound

noncomputable def ivR03Im:ℝ:=iv2218
theorem ivR03Im_bound:realBounds ivR03Im (677419026738320029/500000000000000000:ℝ) (677419026742611801/500000000000000000:ℝ):=iv2218_bound

noncomputable def iv2227:ℝ:=iv2159*iv2092
theorem iv2227_bound:realBounds iv2227 (-9623720329916587/40000000000000000:ℝ) (-48118601649319693/200000000000000000:ℝ):=by
  unfold iv2227
  exact realBounds_mul iv2159_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2228:ℝ:=iv2177*iv2096
theorem iv2228_bound:realBounds iv2228 (108505980004196283/1000000000000000000:ℝ) (10850598000547183/100000000000000000:ℝ):=by
  unfold iv2228
  exact realBounds_mul iv2177_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2229:ℝ:=iv2227+iv2228
theorem iv2229_bound:realBounds iv2229 (-16510878530464799/125000000000000000:ℝ) (-26417405648225327/200000000000000000:ℝ):=by
  unfold iv2229
  exact realBounds_add iv2227_bound iv2228_bound (by norm_num) (by norm_num)

noncomputable def iv2230:ℝ:=iv2195*iv2100
theorem iv2230_bound:realBounds iv2230 (15178250079142619/125000000000000000:ℝ) (121426000633805509/1000000000000000000:ℝ):=by
  unfold iv2230
  exact realBounds_mul iv2195_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2231:ℝ:=iv2229+iv2230
theorem iv2231_bound:realBounds iv2231 (-66631422566109/6250000000000000:ℝ) (-5330513803660563/500000000000000000:ℝ):=by
  unfold iv2231
  exact realBounds_add iv2229_bound iv2230_bound (by norm_num) (by norm_num)

noncomputable def iv2232:ℝ:=iv2213*iv2104
theorem iv2232_bound:realBounds iv2232 (3071248151562323/250000000000000000:ℝ) (3071248151582293/250000000000000000:ℝ):=by
  unfold iv2232
  exact realBounds_mul iv2213_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2233:ℝ:=iv2231+iv2232
theorem iv2233_bound:realBounds iv2233 (405991248917963/250000000000000000:ℝ) (811982499504023/500000000000000000:ℝ):=by
  unfold iv2233
  exact realBounds_add iv2231_bound iv2232_bound (by norm_num) (by norm_num)

noncomputable def iv2234:ℝ:=iv2159*iv2094
theorem iv2234_bound:realBounds iv2234 (-220973835901518199/1000000000000000000:ℝ) (-5524345897507733/25000000000000000:ℝ):=by
  unfold iv2234
  exact realBounds_mul iv2159_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2235:ℝ:=iv2177*iv2098
theorem iv2235_bound:realBounds iv2235 (47030455729373/20000000000000000:ℝ) (1175761393248147/500000000000000000:ℝ):=by
  unfold iv2235
  exact realBounds_mul iv2177_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2236:ℝ:=iv2234+iv2235
theorem iv2236_bound:realBounds iv2236 (-218622313115049549/1000000000000000000:ℝ) (-109311156556906513/500000000000000000:ℝ):=by
  unfold iv2236
  exact realBounds_add iv2234_bound iv2235_bound (by norm_num) (by norm_num)

noncomputable def iv2237:ℝ:=iv2195*iv2102
theorem iv2237_bound:realBounds iv2237 (-114401355969039901/500000000000000000:ℝ) (-228802711936827579/1000000000000000000:ℝ):=by
  unfold iv2237
  exact realBounds_mul iv2195_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2238:ℝ:=iv2236+iv2237
theorem iv2238_bound:realBounds iv2238 (-447425025053129351/1000000000000000000:ℝ) (-89485005010128121/200000000000000000:ℝ):=by
  unfold iv2238
  exact realBounds_add iv2236_bound iv2237_bound (by norm_num) (by norm_num)

noncomputable def iv2239:ℝ:=iv2213*iv2106
theorem iv2239_bound:realBounds iv2239 (225224864447903701/500000000000000000:ℝ) (14076554028085509/31250000000000000:ℝ):=by
  unfold iv2239
  exact realBounds_mul iv2213_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2240:ℝ:=iv2238+iv2239
theorem iv2240_bound:realBounds iv2240 (3024703842678051/1000000000000000000:ℝ) (3024703848095683/1000000000000000000:ℝ):=by
  unfold iv2240
  exact realBounds_add iv2238_bound iv2239_bound (by norm_num) (by norm_num)

noncomputable def ivRB0Re0:ℝ:=iv2233
theorem ivRB0Re0_bound:realBounds ivRB0Re0 (405991248917963/250000000000000000:ℝ) (811982499504023/500000000000000000:ℝ):=iv2233_bound

noncomputable def ivRB0Re1:ℝ:=iv2240
theorem ivRB0Re1_bound:realBounds ivRB0Re1 (3024703842678051/1000000000000000000:ℝ) (3024703848095683/1000000000000000000:ℝ):=iv2240_bound

noncomputable def iv2243:ℝ:=iv2233*iv2233
theorem iv2243_bound:realBounds iv2243 (2637262307167/1000000000000000000:ℝ) (659315579501/250000000000000000:ℝ):=by
  unfold iv2243
  exact realBounds_mul iv2233_bound iv2233_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2244:ℝ:=iv2240*iv2240
theorem iv2244_bound:realBounds iv2244 (9148833335911/1000000000000000000:ℝ) (1829766673737/200000000000000000:ℝ):=by
  unfold iv2244
  exact realBounds_mul iv2240_bound iv2240_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2245:ℝ:=iv2243+iv2244
theorem iv2245_bound:realBounds iv2245 (5893047821539/500000000000000000:ℝ) (11786095686689/1000000000000000000:ℝ):=by
  unfold iv2245
  exact realBounds_add iv2243_bound iv2244_bound (by norm_num) (by norm_num)

noncomputable def iv2246:ℝ:=iv2245*(10000:ℝ)
theorem iv2246_bound:realBounds iv2246 (5893047821539/50000000000000:ℝ) (11786095686689/100000000000000:ℝ):=by
  unfold iv2246
  exact realBounds_mul iv2245_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB0Re_norm_bound_raw:iv2246 < (1:ℝ):=realBounds_lt iv2246_bound (by norm_num)

noncomputable def iv2248:ℝ:=iv2164*iv2092
theorem iv2248_bound:realBounds iv2248 (-622513608870679/62500000000000000:ℝ) (-9960217741478667/1000000000000000000:ℝ):=by
  unfold iv2248
  exact realBounds_mul iv2164_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2249:ℝ:=iv2182*iv2096
theorem iv2249_bound:realBounds iv2249 (17131753080347929/40000000000000000:ℝ) (85658765402228183/200000000000000000:ℝ):=by
  unfold iv2249
  exact realBounds_mul iv2182_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2250:ℝ:=iv2248+iv2249
theorem iv2250_bound:realBounds iv2250 (418333609266767361/1000000000000000000:ℝ) (52291701158707781/125000000000000000:ℝ):=by
  unfold iv2250
  exact realBounds_add iv2248_bound iv2249_bound (by norm_num) (by norm_num)

noncomputable def iv2251:ℝ:=iv2200*iv2100
theorem iv2251_bound:realBounds iv2251 (1681505863537763/1000000000000000000:ℝ) (1681505863756371/1000000000000000000:ℝ):=by
  unfold iv2251
  exact realBounds_mul iv2200_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2252:ℝ:=iv2250+iv2251
theorem iv2252_bound:realBounds iv2252 (105003778782576281/250000000000000000:ℝ) (420015115133418619/1000000000000000000:ℝ):=by
  unfold iv2252
  exact realBounds_add iv2250_bound iv2251_bound (by norm_num) (by norm_num)

noncomputable def iv2253:ℝ:=iv2218*iv2104
theorem iv2253_bound:realBounds iv2253 (76209640508061/6250000000000000:ℝ) (12193542481367013/1000000000000000000:ℝ):=by
  unfold iv2253
  exact realBounds_mul iv2218_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2254:ℝ:=iv2252+iv2253
theorem iv2254_bound:realBounds iv2254 (108052164402898721/250000000000000000:ℝ) (13506520550462051/31250000000000000:ℝ):=by
  unfold iv2254
  exact realBounds_add iv2252_bound iv2253_bound (by norm_num) (by norm_num)

noncomputable def iv2255:ℝ:=iv2164*iv2094
theorem iv2255_bound:realBounds iv2255 (-9148011144949377/1000000000000000000:ℝ) (-1829602228906811/200000000000000000:ℝ):=by
  unfold iv2255
  exact realBounds_mul iv2164_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2256:ℝ:=iv2182*iv2098
theorem iv2256_bound:realBounds iv2256 (4640954781827999/500000000000000000:ℝ) (9281909563708937/1000000000000000000:ℝ):=by
  unfold iv2256
  exact realBounds_mul iv2182_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2257:ℝ:=iv2255+iv2256
theorem iv2257_bound:realBounds iv2257 (133898418706621/1000000000000000000:ℝ) (66949209587441/500000000000000000:ℝ):=by
  unfold iv2257
  exact realBounds_add iv2255_bound iv2256_bound (by norm_num) (by norm_num)

noncomputable def iv2258:ℝ:=iv2200*iv2102
theorem iv2258_bound:realBounds iv2258 (-1584228665026663/500000000000000000:ℝ) (-792114332410351/250000000000000000:ℝ):=by
  unfold iv2258
  exact realBounds_mul iv2200_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2259:ℝ:=iv2257+iv2258
theorem iv2259_bound:realBounds iv2259 (-606911782269341/200000000000000000:ℝ) (-1517279455233261/500000000000000000:ℝ):=by
  unfold iv2259
  exact realBounds_add iv2257_bound iv2258_bound (by norm_num) (by norm_num)

noncomputable def iv2260:ℝ:=iv2218*iv2106
theorem iv2260_bound:realBounds iv2260 (447096557647291219/1000000000000000000:ℝ) (447096557650123789/1000000000000000000:ℝ):=by
  unfold iv2260
  exact realBounds_mul iv2218_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2261:ℝ:=iv2259+iv2260
theorem iv2261_bound:realBounds iv2261 (222030999367972257/500000000000000000:ℝ) (444061998739657267/1000000000000000000:ℝ):=by
  unfold iv2261
  exact realBounds_add iv2259_bound iv2260_bound (by norm_num) (by norm_num)

noncomputable def ivRB0Im0:ℝ:=iv2254
theorem ivRB0Im0_bound:realBounds ivRB0Im0 (108052164402898721/250000000000000000:ℝ) (13506520550462051/31250000000000000:ℝ):=iv2254_bound

noncomputable def ivRB0Im1:ℝ:=iv2261
theorem ivRB0Im1_bound:realBounds ivRB0Im1 (222030999367972257/500000000000000000:ℝ) (444061998739657267/1000000000000000000:ℝ):=iv2261_bound

noncomputable def iv2264:ℝ:=iv2254*iv2254
theorem iv2264_bound:realBounds iv2264 (23350540464302107/125000000000000000:ℝ) (37360864743434999/200000000000000000:ℝ):=by
  unfold iv2264
  exact realBounds_mul iv2254_bound iv2254_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2265:ℝ:=iv2261*iv2261
theorem iv2265_bound:realBounds iv2265 (197191058721361987/1000000000000000000:ℝ) (197191058724659373/1000000000000000000:ℝ):=by
  unfold iv2265
  exact realBounds_mul iv2261_bound iv2261_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2266:ℝ:=iv2264+iv2265
theorem iv2266_bound:realBounds iv2266 (383995382435778843/1000000000000000000:ℝ) (2999963925326831/7812500000000000:ℝ):=by
  unfold iv2266
  exact realBounds_add iv2264_bound iv2265_bound (by norm_num) (by norm_num)

noncomputable def iv2267:ℝ:=iv2266*(10000:ℝ)
theorem iv2267_bound:realBounds iv2267 (383995382435778843/100000000000000:ℝ) (2999963925326831/781250000000:ℝ):=by
  unfold iv2267
  exact realBounds_mul iv2266_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB0Im_norm_bound_raw:iv2267 < (3969:ℝ):=realBounds_lt iv2267_bound (by norm_num)

noncomputable def iv2269:ℝ:=iv2159*iv2159
theorem iv2269_bound:realBounds iv2269 (266559503845842607/250000000000000000:ℝ) (1066238015395036537/1000000000000000000:ℝ):=by
  unfold iv2269
  exact realBounds_mul iv2159_bound iv2159_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2270:ℝ:=iv2164*iv2164
theorem iv2270_bound:realBounds iv2270 (456841797867277/250000000000000000:ℝ) (913683595817517/500000000000000000:ℝ):=by
  unfold iv2270
  exact realBounds_mul iv2164_bound iv2164_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2271:ℝ:=iv2269+iv2270
theorem iv2271_bound:realBounds iv2271 (66754086410927471/62500000000000000:ℝ) (1068065382586671571/1000000000000000000:ℝ):=by
  unfold iv2271
  exact realBounds_add iv2269_bound iv2270_bound (by norm_num) (by norm_num)

noncomputable def iv2272:ℝ:=Real.sqrt iv2271
theorem iv2272_bound:realBounds iv2272 (1033472487575184333/1000000000000000000:ℝ) (1033472487580908741/1000000000000000000:ℝ):=by
  unfold iv2272
  exact realBounds_sqrt iv2271_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2273:ℝ:=iv2092*iv2092
theorem iv2273_bound:realBounds iv2273 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2273
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2274:ℝ:=iv2094*iv2094
theorem iv2274_bound:realBounds iv2274 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2274
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2275:ℝ:=iv2273+iv2274
theorem iv2275_bound:realBounds iv2275 (20017/200000:ℝ) (20017/200000:ℝ):=by
  unfold iv2275
  exact realBounds_add iv2273_bound iv2274_bound (by norm_num) (by norm_num)

noncomputable def iv2276:ℝ:=iv2272*iv2275
theorem iv2276_bound:realBounds iv2276 (103435093918962323/1000000000000000000:ℝ) (25858773479883813/250000000000000000:ℝ):=by
  unfold iv2276
  exact realBounds_mul iv2272_bound iv2275_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2277:ℝ:=iv2177*iv2177
theorem iv2277_bound:realBounds iv2277 (22570038429719529/200000000000000000:ℝ) (902801537210007/8000000000000000:ℝ):=by
  unfold iv2277
  exact realBounds_mul iv2177_bound iv2177_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2278:ℝ:=iv2182*iv2182
theorem iv2278_bound:realBounds iv2278 (1758241737712014127/1000000000000000000:ℝ) (175824173773206969/100000000000000000:ℝ):=by
  unfold iv2278
  exact realBounds_mul iv2182_bound iv2182_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2279:ℝ:=iv2277+iv2278
theorem iv2279_bound:realBounds iv2279 (467772982465152943/250000000000000000:ℝ) (374218385976664113/200000000000000000:ℝ):=by
  unfold iv2279
  exact realBounds_add iv2277_bound iv2278_bound (by norm_num) (by norm_num)

noncomputable def iv2280:ℝ:=Real.sqrt iv2279
theorem iv2280_bound:realBounds iv2280 (683939311975231427/500000000000000000:ℝ) (1367878623958763589/1000000000000000000:ℝ):=by
  unfold iv2280
  exact realBounds_sqrt iv2279_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2281:ℝ:=iv2096*iv2096
theorem iv2281_bound:realBounds iv2281 (104329/1000000:ℝ) (104329/1000000:ℝ):=by
  unfold iv2281
  exact realBounds_mul iv2096_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2282:ℝ:=iv2098*iv2098
theorem iv2282_bound:realBounds iv2282 (49/1000000:ℝ) (49/1000000:ℝ):=by
  unfold iv2282
  exact realBounds_mul iv2098_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2283:ℝ:=iv2281+iv2282
theorem iv2283_bound:realBounds iv2283 (52189/500000:ℝ) (52189/500000:ℝ):=by
  unfold iv2283
  exact realBounds_add iv2281_bound iv2282_bound (by norm_num) (by norm_num)

noncomputable def iv2284:ℝ:=iv2280*iv2283
theorem iv2284_bound:realBounds iv2284 (142776435010701411/1000000000000000000:ℝ) (71388217505783913/500000000000000000:ℝ):=by
  unfold iv2284
  exact realBounds_mul iv2280_bound iv2283_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2285:ℝ:=iv2276+iv2284
theorem iv2285_bound:realBounds iv2285 (123105764464831867/500000000000000000:ℝ) (123105764465551539/500000000000000000:ℝ):=by
  unfold iv2285
  exact realBounds_add iv2276_bound iv2284_bound (by norm_num) (by norm_num)

noncomputable def iv2286:ℝ:=iv2195*iv2195
theorem iv2286_bound:realBounds iv2286 (1007053727871016113/1000000000000000000:ℝ) (251763431970509797/250000000000000000:ℝ):=by
  unfold iv2286
  exact realBounds_mul iv2195_bound iv2195_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2287:ℝ:=iv2200*iv2200
theorem iv2287_bound:realBounds iv2287 (193119456943643/1000000000000000000:ℝ) (193119456993857/1000000000000000000:ℝ):=by
  unfold iv2287
  exact realBounds_mul iv2200_bound iv2200_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2288:ℝ:=iv2286+iv2287
theorem iv2288_bound:realBounds iv2288 (251811711831989939/250000000000000000:ℝ) (201449369467806609/200000000000000000:ℝ):=by
  unfold iv2288
  exact realBounds_add iv2286_bound iv2287_bound (by norm_num) (by norm_num)

noncomputable def iv2289:ℝ:=Real.sqrt iv2288
theorem iv2289_bound:realBounds iv2289 (3136302758573717/3125000000000000:ℝ) (250904220687276533/250000000000000000:ℝ):=by
  unfold iv2289
  exact realBounds_sqrt iv2288_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2290:ℝ:=iv2100*iv2100
theorem iv2290_bound:realBounds iv2290 (14641/1000000:ℝ) (14641/1000000:ℝ):=by
  unfold iv2290
  exact realBounds_mul iv2100_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2291:ℝ:=iv2102*iv2102
theorem iv2291_bound:realBounds iv2291 (3249/62500:ℝ) (3249/62500:ℝ):=by
  unfold iv2291
  exact realBounds_mul iv2102_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2292:ℝ:=iv2290+iv2291
theorem iv2292_bound:realBounds iv2292 (533/8000:ℝ) (533/8000:ℝ):=by
  unfold iv2292
  exact realBounds_add iv2290_bound iv2291_bound (by norm_num) (by norm_num)

noncomputable def iv2293:ℝ:=iv2289*iv2292
theorem iv2293_bound:realBounds iv2293 (33432987406395823/500000000000000000:ℝ) (66865974813159197/1000000000000000000:ℝ):=by
  unfold iv2293
  exact realBounds_mul iv2289_bound iv2292_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2294:ℝ:=iv2285+iv2293
theorem iv2294_bound:realBounds iv2294 (15653875187122769/50000000000000000:ℝ) (12523100149770491/40000000000000000:ℝ):=by
  unfold iv2294
  exact realBounds_add iv2285_bound iv2293_bound (by norm_num) (by norm_num)

noncomputable def iv2295:ℝ:=iv2213*iv2213
theorem iv2295_bound:realBounds iv2295 (1863222757229627053/1000000000000000000:ℝ) (931611378626928453/500000000000000000:ℝ):=by
  unfold iv2295
  exact realBounds_mul iv2213_bound iv2213_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2296:ℝ:=iv2218*iv2218
theorem iv2296_bound:realBounds iv2296 (367117230229674197/200000000000000000:ℝ) (183558615117162961/100000000000000000:ℝ):=by
  unfold iv2296
  exact realBounds_mul iv2218_bound iv2218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2297:ℝ:=iv2295+iv2296
theorem iv2297_bound:realBounds iv2297 (1849404454188999019/500000000000000000:ℝ) (924702227106371629/250000000000000000:ℝ):=by
  unfold iv2297
  exact realBounds_add iv2295_bound iv2296_bound (by norm_num) (by norm_num)

noncomputable def iv2298:ℝ:=Real.sqrt iv2297
theorem iv2298_bound:realBounds iv2298 (120201798232603637/62500000000000000:ℝ) (961614385867002111/500000000000000000:ℝ):=by
  unfold iv2298
  exact realBounds_sqrt iv2297_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2299:ℝ:=iv2104*iv2104
theorem iv2299_bound:realBounds iv2299 (81/1000000:ℝ) (81/1000000:ℝ):=by
  unfold iv2299
  exact realBounds_mul iv2104_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
