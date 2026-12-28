module
public import R533.ActualSecondIntervalData11

@[expose] public section
namespace R533.Actual
noncomputable def iv1200:ℝ:=iv1198+iv1199
theorem iv1200_bound:realBounds iv1200 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1200
  exact realBounds_add iv1198_bound iv1199_bound (by norm_num) (by norm_num)

noncomputable def iv1201:ℝ:=1/iv1200
theorem iv1201_bound:realBounds iv1201 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1201
  exact realBounds_inv iv1200_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1202:ℝ:=iv1192*iv1201
theorem iv1202_bound:realBounds iv1202 (-35676571703436941/200000000000000000:ℝ) (-17838285851709591/100000000000000000:ℝ):=by
  unfold iv1202
  exact realBounds_mul iv1192_bound iv1201_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1203:ℝ:=iv74*iv215
theorem iv1203_bound:realBounds iv1203 (223326898090535761/500000000000000000:ℝ) (446653796181082167/1000000000000000000:ℝ):=by
  unfold iv1203
  exact realBounds_mul iv74_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1204:ℝ:=iv93*iv218
theorem iv1204_bound:realBounds iv1204 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1204
  exact realBounds_mul iv93_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1205:ℝ:=-iv1204
theorem iv1205_bound:realBounds iv1205 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1205
  exact realBounds_neg iv1204_bound (by norm_num) (by norm_num)

noncomputable def iv1206:ℝ:=iv1203+iv1205
theorem iv1206_bound:realBounds iv1206 (443107880232345459/500000000000000000:ℝ) (1772431520929419/2000000000000000:ℝ):=by
  unfold iv1206
  exact realBounds_add iv1203_bound iv1205_bound (by norm_num) (by norm_num)

noncomputable def iv1207:ℝ:=iv74*iv218
theorem iv1207_bound:realBounds iv1207 (-365811896616783179/500000000000000000:ℝ) (-731623793233555767/1000000000000000000:ℝ):=by
  unfold iv1207
  exact realBounds_mul iv74_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1208:ℝ:=iv93*iv215
theorem iv1208_bound:realBounds iv1208 (134175529705204817/500000000000000000:ℝ) (268351059410416991/1000000000000000000:ℝ):=by
  unfold iv1208
  exact realBounds_mul iv93_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1209:ℝ:=iv1207+iv1208
theorem iv1209_bound:realBounds iv1209 (-115818183455789181/250000000000000000:ℝ) (-57909091727892347/125000000000000000:ℝ):=by
  unfold iv1209
  exact realBounds_add iv1207_bound iv1208_bound (by norm_num) (by norm_num)

noncomputable def iv1210:ℝ:=(-1:ℝ)*iv78
theorem iv1210_bound:realBounds iv1210 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1210
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1211:ℝ:=(-1:ℝ)*iv98
theorem iv1211_bound:realBounds iv1211 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1211
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1212:ℝ:=iv1210*iv194
theorem iv1212_bound:realBounds iv1212 (56497425084297031/200000000000000000:ℝ) (70621781355373959/250000000000000000:ℝ):=by
  unfold iv1212
  exact realBounds_mul iv1210_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1213:ℝ:=iv1211*iv197
theorem iv1213_bound:realBounds iv1213 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1213
  exact realBounds_mul iv1211_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1214:ℝ:=-iv1213
theorem iv1214_bound:realBounds iv1214 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1214
  exact realBounds_neg iv1213_bound (by norm_num) (by norm_num)

noncomputable def iv1215:ℝ:=iv1212+iv1214
theorem iv1215_bound:realBounds iv1215 (-216504552684186727/500000000000000000:ℝ) (-433009105368346347/1000000000000000000:ℝ):=by
  unfold iv1215
  exact realBounds_add iv1212_bound iv1214_bound (by norm_num) (by norm_num)

noncomputable def iv1216:ℝ:=iv1210*iv197
theorem iv1216_bound:realBounds iv1216 (-418956701805403319/1000000000000000000:ℝ) (-209478350902696379/500000000000000000:ℝ):=by
  unfold iv1216
  exact realBounds_mul iv1210_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1217:ℝ:=iv1211*iv194
theorem iv1217_bound:realBounds iv1217 (-1507602639893607/3125000000000000:ℝ) (-120608211191484271/250000000000000000:ℝ):=by
  unfold iv1217
  exact realBounds_mul iv1211_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1218:ℝ:=iv1216+iv1217
theorem iv1218_bound:realBounds iv1218 (-901389546571357559/1000000000000000000:ℝ) (-450694773285664921/500000000000000000:ℝ):=by
  unfold iv1218
  exact realBounds_add iv1216_bound iv1217_bound (by norm_num) (by norm_num)

noncomputable def iv1219:ℝ:=iv1206+iv1215
theorem iv1219_bound:realBounds iv1219 (56650831887039683/125000000000000000:ℝ) (453206655096363153/1000000000000000000:ℝ):=by
  unfold iv1219
  exact realBounds_add iv1206_bound iv1215_bound (by norm_num) (by norm_num)

noncomputable def iv1220:ℝ:=iv1209+iv1218
theorem iv1220_bound:realBounds iv1220 (-1364662280394514283/1000000000000000000:ℝ) (-682331140197234309/500000000000000000:ℝ):=by
  unfold iv1220
  exact realBounds_add iv1209_bound iv1218_bound (by norm_num) (by norm_num)

noncomputable def iv1221:ℝ:=(-1:ℝ)*iv74
theorem iv1221_bound:realBounds iv1221 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1221
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1222:ℝ:=(-1:ℝ)*iv84
theorem iv1222_bound:realBounds iv1222 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1222
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1223:ℝ:=iv1221*iv215
theorem iv1223_bound:realBounds iv1223 (-446653796181082167/1000000000000000000:ℝ) (-223326898090535761/500000000000000000:ℝ):=by
  unfold iv1223
  exact realBounds_mul iv1221_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1224:ℝ:=iv1222*iv218
theorem iv1224_bound:realBounds iv1224 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1224
  exact realBounds_mul iv1222_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1225:ℝ:=-iv1224
theorem iv1225_bound:realBounds iv1225 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1225
  exact realBounds_neg iv1224_bound (by norm_num) (by norm_num)

noncomputable def iv1226:ℝ:=iv1223+iv1225
theorem iv1226_bound:realBounds iv1226 (-7091831897462771/1000000000000000000:ℝ) (-7091831897444189/1000000000000000000:ℝ):=by
  unfold iv1226
  exact realBounds_add iv1223_bound iv1225_bound (by norm_num) (by norm_num)

noncomputable def iv1227:ℝ:=iv1221*iv218
theorem iv1227_bound:realBounds iv1227 (731623793233555767/1000000000000000000:ℝ) (365811896616783179/500000000000000000:ℝ):=by
  unfold iv1227
  exact realBounds_mul iv1221_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1228:ℝ:=iv1222*iv215
theorem iv1228_bound:realBounds iv1228 (134175529705204817/500000000000000000:ℝ) (268351059410416991/1000000000000000000:ℝ):=by
  unfold iv1228
  exact realBounds_mul iv1222_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1229:ℝ:=iv1227+iv1228
theorem iv1229_bound:realBounds iv1229 (999974852643965401/1000000000000000000:ℝ) (999974852643983349/1000000000000000000:ℝ):=by
  unfold iv1229
  exact realBounds_add iv1227_bound iv1228_bound (by norm_num) (by norm_num)

noncomputable def iv1230:ℝ:=iv1219+iv1226
theorem iv1230_bound:realBounds iv1230 (446114823198854693/1000000000000000000:ℝ) (111528705799729741/250000000000000000:ℝ):=by
  unfold iv1230
  exact realBounds_add iv1219_bound iv1226_bound (by norm_num) (by norm_num)

noncomputable def iv1231:ℝ:=iv1220+iv1229
theorem iv1231_bound:realBounds iv1231 (-182343713875274441/500000000000000000:ℝ) (-364687427750485269/1000000000000000000:ℝ):=by
  unfold iv1231
  exact realBounds_add iv1220_bound iv1229_bound (by norm_num) (by norm_num)

noncomputable def iv1232:ℝ:=iv78*iv152
theorem iv1232_bound:realBounds iv1232 (-70621781355373959/250000000000000000:ℝ) (-56497425084297031/200000000000000000:ℝ):=by
  unfold iv1232
  exact realBounds_mul iv78_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1233:ℝ:=iv98*iv155
theorem iv1233_bound:realBounds iv1233 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1233
  exact realBounds_mul iv98_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1234:ℝ:=-iv1233
theorem iv1234_bound:realBounds iv1234 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1234
  exact realBounds_neg iv1233_bound (by norm_num) (by norm_num)

noncomputable def iv1235:ℝ:=iv1232+iv1234
theorem iv1235_bound:realBounds iv1235 (-199596671242270889/200000000000000000:ℝ) (-498991678105663669/500000000000000000:ℝ):=by
  unfold iv1235
  exact realBounds_add iv1232_bound iv1234_bound (by norm_num) (by norm_num)

noncomputable def iv1236:ℝ:=iv78*iv155
theorem iv1236_bound:realBounds iv1236 (-418956701805403319/1000000000000000000:ℝ) (-209478350902696379/500000000000000000:ℝ):=by
  unfold iv1236
  exact realBounds_mul iv78_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1237:ℝ:=iv98*iv152
theorem iv1237_bound:realBounds iv1237 (120608211191484271/250000000000000000:ℝ) (1507602639893607/3125000000000000:ℝ):=by
  unfold iv1237
  exact realBounds_mul iv98_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1238:ℝ:=iv1236+iv1237
theorem iv1238_bound:realBounds iv1238 (12695228592106753/200000000000000000:ℝ) (31738071480280741/500000000000000000:ℝ):=by
  unfold iv1238
  exact realBounds_add iv1236_bound iv1237_bound (by norm_num) (by norm_num)

noncomputable def iv1239:ℝ:=iv1230+iv1235
theorem iv1239_bound:realBounds iv1239 (-68983566626562469/125000000000000000:ℝ) (-275934266506204187/500000000000000000:ℝ):=by
  unfold iv1239
  exact realBounds_add iv1230_bound iv1235_bound (by norm_num) (by norm_num)

noncomputable def iv1240:ℝ:=iv1231+iv1238
theorem iv1240_bound:realBounds iv1240 (-301211284790015117/1000000000000000000:ℝ) (-301211284789923787/1000000000000000000:ℝ):=by
  unfold iv1240
  exact realBounds_add iv1231_bound iv1238_bound (by norm_num) (by norm_num)

noncomputable def iv1241:ℝ:=iv74*iv194
theorem iv1241_bound:realBounds iv1241 (479214213725547633/1000000000000000000:ℝ) (239607106862782539/500000000000000000:ℝ):=by
  unfold iv1241
  exact realBounds_mul iv74_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1242:ℝ:=iv84*iv197
theorem iv1242_bound:realBounds iv1242 (213502253167447183/500000000000000000:ℝ) (427004506334906059/1000000000000000000:ℝ):=by
  unfold iv1242
  exact realBounds_mul iv84_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1243:ℝ:=-iv1242
theorem iv1243_bound:realBounds iv1243 (-427004506334906059/1000000000000000000:ℝ) (-213502253167447183/500000000000000000:ℝ):=by
  unfold iv1243
  exact realBounds_neg iv1242_bound (by norm_num) (by norm_num)

noncomputable def iv1244:ℝ:=iv1241+iv1243
theorem iv1244_bound:realBounds iv1244 (26104853695320787/500000000000000000:ℝ) (6526213423833839/125000000000000000:ℝ):=by
  unfold iv1244
  exact realBounds_add iv1241_bound iv1243_bound (by norm_num) (by norm_num)

noncomputable def iv1245:ℝ:=iv74*iv197
theorem iv1245_bound:realBounds iv1245 (-28428907142747229/40000000000000000:ℝ) (-710722678568663809/1000000000000000000:ℝ):=by
  unfold iv1245
  exact realBounds_mul iv74_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1246:ℝ:=iv84*iv194
theorem iv1246_bound:realBounds iv1246 (-143956732302852057/500000000000000000:ℝ) (-287913464605692601/1000000000000000000:ℝ):=by
  unfold iv1246
  exact realBounds_mul iv84_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1247:ℝ:=iv1245+iv1246
theorem iv1247_bound:realBounds iv1247 (-998636143174384839/1000000000000000000:ℝ) (-99863614317435641/100000000000000000:ℝ):=by
  unfold iv1247
  exact realBounds_add iv1245_bound iv1246_bound (by norm_num) (by norm_num)

noncomputable def iv1248:ℝ:=iv1239+iv1244
theorem iv1248_bound:realBounds iv1248 (-249829412810929089/500000000000000000:ℝ) (-249829412810868831/500000000000000000:ℝ):=by
  unfold iv1248
  exact realBounds_add iv1239_bound iv1244_bound (by norm_num) (by norm_num)

noncomputable def iv1249:ℝ:=iv1240+iv1247
theorem iv1249_bound:realBounds iv1249 (-324961856991099989/250000000000000000:ℝ) (-1299847427964280197/1000000000000000000:ℝ):=by
  unfold iv1249
  exact realBounds_add iv1240_bound iv1247_bound (by norm_num) (by norm_num)

noncomputable def iv1250:ℝ:=(-1:ℝ)*iv74
theorem iv1250_bound:realBounds iv1250 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1250
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1251:ℝ:=(-1:ℝ)*iv93
theorem iv1251_bound:realBounds iv1251 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1251
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1252:ℝ:=iv1250*iv152
theorem iv1252_bound:realBounds iv1252 (-239607106862782539/500000000000000000:ℝ) (-479214213725547633/1000000000000000000:ℝ):=by
  unfold iv1252
  exact realBounds_mul iv1250_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1253:ℝ:=iv1251*iv155
theorem iv1253_bound:realBounds iv1253 (-427004506334906059/1000000000000000000:ℝ) (-213502253167447183/500000000000000000:ℝ):=by
  unfold iv1253
  exact realBounds_mul iv1251_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1254:ℝ:=-iv1253
theorem iv1254_bound:realBounds iv1254 (213502253167447183/500000000000000000:ℝ) (427004506334906059/1000000000000000000:ℝ):=by
  unfold iv1254
  exact realBounds_neg iv1253_bound (by norm_num) (by norm_num)

noncomputable def iv1255:ℝ:=iv1252+iv1254
theorem iv1255_bound:realBounds iv1255 (-6526213423833839/125000000000000000:ℝ) (-26104853695320787/500000000000000000:ℝ):=by
  unfold iv1255
  exact realBounds_add iv1252_bound iv1254_bound (by norm_num) (by norm_num)

noncomputable def iv1256:ℝ:=iv1250*iv155
theorem iv1256_bound:realBounds iv1256 (-28428907142747229/40000000000000000:ℝ) (-710722678568663809/1000000000000000000:ℝ):=by
  unfold iv1256
  exact realBounds_mul iv1250_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1257:ℝ:=iv1251*iv152
theorem iv1257_bound:realBounds iv1257 (-143956732302852057/500000000000000000:ℝ) (-287913464605692601/1000000000000000000:ℝ):=by
  unfold iv1257
  exact realBounds_mul iv1251_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1258:ℝ:=iv1256+iv1257
theorem iv1258_bound:realBounds iv1258 (-998636143174384839/1000000000000000000:ℝ) (-99863614317435641/100000000000000000:ℝ):=by
  unfold iv1258
  exact realBounds_add iv1256_bound iv1257_bound (by norm_num) (by norm_num)

noncomputable def iv1259:ℝ:=iv1248+iv1255
theorem iv1259_bound:realBounds iv1259 (-55186853301252889/100000000000000000:ℝ) (-137967133253094809/250000000000000000:ℝ):=by
  unfold iv1259
  exact realBounds_add iv1248_bound iv1255_bound (by norm_num) (by norm_num)

noncomputable def iv1260:ℝ:=iv1249+iv1258
theorem iv1260_bound:realBounds iv1260 (-459696714227756959/200000000000000000:ℝ) (-2298483571138636607/1000000000000000000:ℝ):=by
  unfold iv1260
  exact realBounds_add iv1249_bound iv1258_bound (by norm_num) (by norm_num)

noncomputable def iv1261:ℝ:=iv1259*(-1:ℝ)
theorem iv1261_bound:realBounds iv1261 (137967133253094809/250000000000000000:ℝ) (55186853301252889/100000000000000000:ℝ):=by
  unfold iv1261
  exact realBounds_mul iv1259_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1262:ℝ:=iv1260*(-1:ℝ)
theorem iv1262_bound:realBounds iv1262 (2298483571138636607/1000000000000000000:ℝ) (459696714227756959/200000000000000000:ℝ):=by
  unfold iv1262
  exact realBounds_mul iv1260_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1263:ℝ:=-iv656
theorem iv1263_bound:realBounds iv1263 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1263
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1264:ℝ:=iv1261*iv655
theorem iv1264_bound:realBounds iv1264 (-5126872972512612457/1000000000000000000:ℝ) (-5126872972510803379/1000000000000000000:ℝ):=by
  unfold iv1264
  exact realBounds_mul iv1261_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1265:ℝ:=iv1262*iv1263
theorem iv1265_bound:realBounds iv1265 (-873601/1000000000000000000:ℝ) (873601/1000000000000000000:ℝ):=by
  unfold iv1265
  exact realBounds_mul iv1262_bound iv1263_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1266:ℝ:=-iv1265
theorem iv1266_bound:realBounds iv1266 (-873601/1000000000000000000:ℝ) (873601/1000000000000000000:ℝ):=by
  unfold iv1266
  exact realBounds_neg iv1265_bound (by norm_num) (by norm_num)

noncomputable def iv1267:ℝ:=iv1264+iv1266
theorem iv1267_bound:realBounds iv1267 (-2563436486256743029/500000000000000000:ℝ) (-2563436486254964889/500000000000000000:ℝ):=by
  unfold iv1267
  exact realBounds_add iv1264_bound iv1266_bound (by norm_num) (by norm_num)

noncomputable def iv1268:ℝ:=iv1261*iv1263
theorem iv1268_bound:realBounds iv1268 (-209753/1000000000000000000:ℝ) (209753/1000000000000000000:ℝ):=by
  unfold iv1268
  exact realBounds_mul iv1261_bound iv1263_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1269:ℝ:=iv1262*iv655
theorem iv1269_bound:realBounds iv1269 (-21352971937554151689/1000000000000000000:ℝ) (-5338242984387757701/250000000000000000:ℝ):=by
  unfold iv1269
  exact realBounds_mul iv1262_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1270:ℝ:=iv1268+iv1269
theorem iv1270_bound:realBounds iv1270 (-10676485968777180721/500000000000000000:ℝ) (-21352971937550821051/1000000000000000000:ℝ):=by
  unfold iv1270
  exact realBounds_add iv1268_bound iv1269_bound (by norm_num) (by norm_num)

noncomputable def iv1271:ℝ:=iv655*iv655
theorem iv1271_bound:realBounds iv1271 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1271
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1272:ℝ:=iv656*iv656
theorem iv1272_bound:realBounds iv1272 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1272
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1273:ℝ:=iv1271+iv1272
theorem iv1273_bound:realBounds iv1273 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1273
  exact realBounds_add iv1271_bound iv1272_bound (by norm_num) (by norm_num)

noncomputable def iv1274:ℝ:=1/iv1273
theorem iv1274_bound:realBounds iv1274 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1274
  exact realBounds_inv iv1273_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1275:ℝ:=iv1267*iv1274
theorem iv1275_bound:realBounds iv1275 (-59404412662918407/1000000000000000000:ℝ) (-5940441266286749/100000000000000000:ℝ):=by
  unfold iv1275
  exact realBounds_mul iv1267_bound iv1274_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1276:ℝ:=iv655*iv655
theorem iv1276_bound:realBounds iv1276 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1276
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1277:ℝ:=iv656*iv656
theorem iv1277_bound:realBounds iv1277 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1277
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1278:ℝ:=iv1276+iv1277
theorem iv1278_bound:realBounds iv1278 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1278
  exact realBounds_add iv1276_bound iv1277_bound (by norm_num) (by norm_num)

noncomputable def iv1279:ℝ:=1/iv1278
theorem iv1279_bound:realBounds iv1279 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1279
  exact realBounds_inv iv1278_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1280:ℝ:=iv1270*iv1279
theorem iv1280_bound:realBounds iv1280 (-123707059191708797/500000000000000000:ℝ) (-3865845599739627/15625000000000000:ℝ):=by
  unfold iv1280
  exact realBounds_mul iv1270_bound iv1279_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1281:ℝ:=iv74*iv131
theorem iv1281_bound:realBounds iv1281 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv1281
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1282:ℝ:=iv93*iv134
theorem iv1282_bound:realBounds iv1282 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1282
  exact realBounds_mul iv93_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1283:ℝ:=-iv1282
theorem iv1283_bound:realBounds iv1283 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1283
  exact realBounds_neg iv1282_bound (by norm_num) (by norm_num)

noncomputable def iv1284:ℝ:=iv1281+iv1283
theorem iv1284_bound:realBounds iv1284 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv1284
  exact realBounds_add iv1281_bound iv1283_bound (by norm_num) (by norm_num)

noncomputable def iv1285:ℝ:=iv74*iv134
theorem iv1285_bound:realBounds iv1285 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv1285
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1286:ℝ:=iv93*iv131
theorem iv1286_bound:realBounds iv1286 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1286
  exact realBounds_mul iv93_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1287:ℝ:=iv1285+iv1286
theorem iv1287_bound:realBounds iv1287 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv1287
  exact realBounds_add iv1285_bound iv1286_bound (by norm_num) (by norm_num)

noncomputable def iv1288:ℝ:=(-1:ℝ)*iv78
theorem iv1288_bound:realBounds iv1288 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1288
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1289:ℝ:=(-1:ℝ)*iv98
theorem iv1289_bound:realBounds iv1289 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1289
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1290:ℝ:=iv1288*iv124
theorem iv1290_bound:realBounds iv1290 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv1290
  exact realBounds_mul iv1288_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1291:ℝ:=iv1289*iv127
theorem iv1291_bound:realBounds iv1291 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1291
  exact realBounds_mul iv1289_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1292:ℝ:=-iv1291
theorem iv1292_bound:realBounds iv1292 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1292
  exact realBounds_neg iv1291_bound (by norm_num) (by norm_num)

noncomputable def iv1293:ℝ:=iv1290+iv1292
theorem iv1293_bound:realBounds iv1293 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv1293
  exact realBounds_add iv1290_bound iv1292_bound (by norm_num) (by norm_num)

noncomputable def iv1294:ℝ:=iv1288*iv127
theorem iv1294_bound:realBounds iv1294 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1294
  exact realBounds_mul iv1288_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1295:ℝ:=iv1289*iv124
theorem iv1295_bound:realBounds iv1295 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv1295
  exact realBounds_mul iv1289_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1296:ℝ:=iv1294+iv1295
theorem iv1296_bound:realBounds iv1296 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv1296
  exact realBounds_add iv1294_bound iv1295_bound (by norm_num) (by norm_num)

noncomputable def iv1297:ℝ:=iv1284+iv1293
theorem iv1297_bound:realBounds iv1297 (-1028820069029922649/1000000000000000000:ℝ) (-205764013805980739/200000000000000000:ℝ):=by
  unfold iv1297
  exact realBounds_add iv1284_bound iv1293_bound (by norm_num) (by norm_num)

noncomputable def iv1298:ℝ:=iv1287+iv1296
theorem iv1298_bound:realBounds iv1298 (958623472693493143/1000000000000000000:ℝ) (191724694538702369/200000000000000000:ℝ):=by
  unfold iv1298
  exact realBounds_add iv1287_bound iv1296_bound (by norm_num) (by norm_num)

noncomputable def iv1299:ℝ:=(-1:ℝ)*iv74
theorem iv1299_bound:realBounds iv1299 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1299
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
