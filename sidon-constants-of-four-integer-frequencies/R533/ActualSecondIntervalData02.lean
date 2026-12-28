module
public import R533.ActualSecondIntervalData01

@[expose] public section
namespace R533.Actual
noncomputable def iv200:ℝ:=-iv199
theorem iv200_bound:realBounds iv200 (-744676305983446763/1000000000000000000:ℝ) (-74467630598344501/100000000000000000:ℝ):=by
  unfold iv200
  exact realBounds_neg iv199_bound (by norm_num) (by norm_num)

noncomputable def iv201:ℝ:=iv198+iv200
theorem iv201_bound:realBounds iv201 (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=by
  unfold iv201
  exact realBounds_add iv198_bound iv200_bound (by norm_num) (by norm_num)

noncomputable def iv202:ℝ:=iv78*iv98
theorem iv202_bound:realBounds iv202 (-218021504266377379/500000000000000000:ℝ) (-1744172034131011/4000000000000000:ℝ):=by
  unfold iv202
  exact realBounds_mul iv78_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv203:ℝ:=iv98*iv78
theorem iv203_bound:realBounds iv203 (-218021504266377379/500000000000000000:ℝ) (-1744172034131011/4000000000000000:ℝ):=by
  unfold iv203
  exact realBounds_mul iv98_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv204:ℝ:=iv202+iv203
theorem iv204_bound:realBounds iv204 (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=by
  unfold iv204
  exact realBounds_add iv202_bound iv203_bound (by norm_num) (by norm_num)

noncomputable def iv205:ℝ:=iv201*iv78
theorem iv205_bound:realBounds iv205 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv205
  exact realBounds_mul iv201_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv206:ℝ:=iv204*iv98
theorem iv206_bound:realBounds iv206 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv206
  exact realBounds_mul iv204_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv207:ℝ:=-iv206
theorem iv207_bound:realBounds iv207 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv207
  exact realBounds_neg iv206_bound (by norm_num) (by norm_num)

noncomputable def iv208:ℝ:=iv205+iv207
theorem iv208_bound:realBounds iv208 (-999831142496759433/1000000000000000000:ℝ) (-62489446406047029/62500000000000000:ℝ):=by
  unfold iv208
  exact realBounds_add iv205_bound iv207_bound (by norm_num) (by norm_num)

noncomputable def iv209:ℝ:=iv201*iv98
theorem iv209_bound:realBounds iv209 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv209
  exact realBounds_mul iv201_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv210:ℝ:=iv204*iv78
theorem iv210_bound:realBounds iv210 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv210
  exact realBounds_mul iv204_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv211:ℝ:=iv209+iv210
theorem iv211_bound:realBounds iv211 (-9188124041824771/500000000000000000:ℝ) (-18376248083642481/1000000000000000000:ℝ):=by
  unfold iv211
  exact realBounds_add iv209_bound iv210_bound (by norm_num) (by norm_num)

noncomputable def iv212:ℝ:=iv208*iv78
theorem iv212_bound:realBounds iv212 (-101042065428925833/200000000000000000:ℝ) (-63151290893077989/125000000000000000:ℝ):=by
  unfold iv212
  exact realBounds_mul iv208_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv213:ℝ:=iv211*iv98
theorem iv213_bound:realBounds iv213 (15857715177731709/1000000000000000000:ℝ) (7928857588868911/500000000000000000:ℝ):=by
  unfold iv213
  exact realBounds_mul iv211_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv214:ℝ:=-iv213
theorem iv214_bound:realBounds iv214 (-7928857588868911/500000000000000000:ℝ) (-15857715177731709/1000000000000000000:ℝ):=by
  unfold iv214
  exact realBounds_neg iv213_bound (by norm_num) (by norm_num)

noncomputable def iv215:ℝ:=iv212+iv214
theorem iv215_bound:realBounds iv215 (-521068042322366987/1000000000000000000:ℝ) (-521068042322355621/1000000000000000000:ℝ):=by
  unfold iv215
  exact realBounds_add iv212_bound iv214_bound (by norm_num) (by norm_num)

noncomputable def iv216:ℝ:=iv208*iv98
theorem iv216_bound:realBounds iv216 (215700144710889923/250000000000000000:ℝ) (862800578843566721/1000000000000000000:ℝ):=by
  unfold iv216
  exact realBounds_mul iv208_bound iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv217:ℝ:=iv211*iv78
theorem iv217_bound:realBounds iv217 (-9285438221946103/1000000000000000000:ℝ) (-4642719110971251/500000000000000000:ℝ):=by
  unfold iv217
  exact realBounds_mul iv211_bound iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv218:ℝ:=iv216+iv217
theorem iv218_bound:realBounds iv218 (853515140621613589/1000000000000000000:ℝ) (853515140621624219/1000000000000000000:ℝ):=by
  unfold iv218
  exact realBounds_add iv216_bound iv217_bound (by norm_num) (by norm_num)

noncomputable def ivV00Re:ℝ:=(1:ℝ)
theorem ivV00Re_bound:realBounds ivV00Re (1:ℝ) (1:ℝ):=(realBounds_exact (1:ℝ))

noncomputable def ivV00Im:ℝ:=(0:ℝ)
theorem ivV00Im_bound:realBounds ivV00Im (0:ℝ) (0:ℝ):=(realBounds_exact (0:ℝ))

noncomputable def ivV01Re:ℝ:=(1:ℝ)
theorem ivV01Re_bound:realBounds ivV01Re (1:ℝ) (1:ℝ):=(realBounds_exact (1:ℝ))

noncomputable def ivV01Im:ℝ:=(0:ℝ)
theorem ivV01Im_bound:realBounds ivV01Im (0:ℝ) (0:ℝ):=(realBounds_exact (0:ℝ))

noncomputable def ivV02Re:ℝ:=(1:ℝ)
theorem ivV02Re_bound:realBounds ivV02Re (1:ℝ) (1:ℝ):=(realBounds_exact (1:ℝ))

noncomputable def ivV02Im:ℝ:=(0:ℝ)
theorem ivV02Im_bound:realBounds ivV02Im (0:ℝ) (0:ℝ):=(realBounds_exact (0:ℝ))

noncomputable def ivV03Re:ℝ:=(1:ℝ)
theorem ivV03Re_bound:realBounds ivV03Re (1:ℝ) (1:ℝ):=(realBounds_exact (1:ℝ))

noncomputable def ivV03Im:ℝ:=(0:ℝ)
theorem ivV03Im_bound:realBounds ivV03Im (0:ℝ) (0:ℝ):=(realBounds_exact (0:ℝ))

noncomputable def ivV10Re:ℝ:=iv74
theorem ivV10Re_bound:realBounds ivV10Re (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=iv74_bound

noncomputable def ivV10Im:ℝ:=iv84
theorem ivV10Im_bound:realBounds ivV10Im (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=iv84_bound

noncomputable def ivV11Re:ℝ:=iv78
theorem ivV11Re_bound:realBounds ivV11Re (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=iv78_bound

noncomputable def ivV11Im:ℝ:=iv88
theorem ivV11Im_bound:realBounds ivV11Im (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=iv88_bound

noncomputable def ivV12Re:ℝ:=iv74
theorem ivV12Re_bound:realBounds ivV12Re (-171437800787158131/200000000000000000:ℝ) (-214297250983947231/250000000000000000:ℝ):=iv74_bound

noncomputable def ivV12Im:ℝ:=iv93
theorem ivV12Im_bound:realBounds ivV12Im (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=iv93_bound

noncomputable def ivV13Re:ℝ:=iv78
theorem ivV13Re_bound:realBounds ivV13Re (505295650106502737/1000000000000000000:ℝ) (126323912526626117/250000000000000000:ℝ):=iv78_bound

noncomputable def ivV13Im:ℝ:=iv98
theorem ivV13Im_bound:realBounds ivV13Im (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=iv98_bound

noncomputable def ivV20Re:ℝ:=iv110
theorem ivV20Re_bound:realBounds ivV20Re (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=iv110_bound

noncomputable def ivV20Im:ℝ:=iv113
theorem ivV20Im_bound:realBounds ivV20Im (-88290802213051217/100000000000000000:ℝ) (-5518175138315659/6250000000000000:ℝ):=iv113_bound

noncomputable def ivV21Re:ℝ:=iv117
theorem ivV21Re_bound:realBounds ivV21Re (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=iv117_bound

noncomputable def ivV21Im:ℝ:=iv120
theorem ivV21Im_bound:realBounds ivV21Im (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=iv120_bound

noncomputable def ivV22Re:ℝ:=iv124
theorem ivV22Re_bound:realBounds ivV22Re (469545976936859917/1000000000000000000:ℝ) (469545976936865857/1000000000000000000:ℝ):=iv124_bound

noncomputable def ivV22Im:ℝ:=iv127
theorem ivV22Im_bound:realBounds ivV22Im (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=iv127_bound

noncomputable def ivV23Re:ℝ:=iv131
theorem ivV23Re_bound:realBounds ivV23Re (-122338152991723381/250000000000000000:ℝ) (-489352611966890021/1000000000000000000:ℝ):=iv131_bound

noncomputable def ivV23Im:ℝ:=iv134
theorem ivV23Im_bound:realBounds ivV23Im (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=iv134_bound

noncomputable def ivV30Re:ℝ:=iv152
theorem ivV30Re_bound:realBounds ivV30Re (-279526575542411831/500000000000000000:ℝ) (-559053151084804441/1000000000000000000:ℝ):=iv152_bound

noncomputable def ivV30Im:ℝ:=iv155
theorem ivV30Im_bound:realBounds ivV30Im (-829131819593335259/1000000000000000000:ℝ) (-2072829548983293/2500000000000000:ℝ):=iv155_bound

noncomputable def ivV31Re:ℝ:=iv173
theorem ivV31Re_bound:realBounds ivV31Re (-521068042322366987/1000000000000000000:ℝ) (-521068042322355621/1000000000000000000:ℝ):=iv173_bound

noncomputable def ivV31Im:ℝ:=iv176
theorem ivV31Im_bound:realBounds ivV31Im (-853515140621624219/1000000000000000000:ℝ) (-853515140621613589/1000000000000000000:ℝ):=iv176_bound

noncomputable def ivV32Re:ℝ:=iv194
theorem ivV32Re_bound:realBounds ivV32Re (-279526575542411831/500000000000000000:ℝ) (-559053151084804441/1000000000000000000:ℝ):=iv194_bound

noncomputable def ivV32Im:ℝ:=iv197
theorem ivV32Im_bound:realBounds ivV32Im (2072829548983293/2500000000000000:ℝ) (829131819593335259/1000000000000000000:ℝ):=iv197_bound

noncomputable def ivV33Re:ℝ:=iv215
theorem ivV33Re_bound:realBounds ivV33Re (-521068042322366987/1000000000000000000:ℝ) (-521068042322355621/1000000000000000000:ℝ):=iv215_bound

noncomputable def ivV33Im:ℝ:=iv218
theorem ivV33Im_bound:realBounds ivV33Im (853515140621613589/1000000000000000000:ℝ) (853515140621624219/1000000000000000000:ℝ):=iv218_bound

noncomputable def iv251:ℝ:=iv78*iv124
theorem iv251_bound:realBounds iv251 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv251
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv252:ℝ:=iv88*iv127
theorem iv252_bound:realBounds iv252 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv252
  exact realBounds_mul iv88_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv253:ℝ:=-iv252
theorem iv253_bound:realBounds iv253 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv253
  exact realBounds_neg iv252_bound (by norm_num) (by norm_num)

noncomputable def iv254:ℝ:=iv251+iv253
theorem iv254_bound:realBounds iv254 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv254
  exact realBounds_add iv251_bound iv253_bound (by norm_num) (by norm_num)

noncomputable def iv255:ℝ:=iv78*iv127
theorem iv255_bound:realBounds iv255 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv255
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv256:ℝ:=iv88*iv124
theorem iv256_bound:realBounds iv256 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv256
  exact realBounds_mul iv88_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv257:ℝ:=iv255+iv256
theorem iv257_bound:realBounds iv257 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv257
  exact realBounds_add iv255_bound iv256_bound (by norm_num) (by norm_num)

noncomputable def iv258:ℝ:=iv254*iv215
theorem iv258_bound:realBounds iv258 (136687263391704689/500000000000000000:ℝ) (273374526783420823/1000000000000000000:ℝ):=by
  unfold iv258
  exact realBounds_mul iv254_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv259:ℝ:=iv257*iv218
theorem iv259_bound:realBounds iv259 (726616680509233667/1000000000000000000:ℝ) (726616680509251707/1000000000000000000:ℝ):=by
  unfold iv259
  exact realBounds_mul iv257_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv260:ℝ:=-iv259
theorem iv260_bound:realBounds iv260 (-726616680509251707/1000000000000000000:ℝ) (-726616680509233667/1000000000000000000:ℝ):=by
  unfold iv260
  exact realBounds_neg iv259_bound (by norm_num) (by norm_num)

noncomputable def iv261:ℝ:=iv258+iv260
theorem iv261_bound:realBounds iv261 (-453242153725842329/1000000000000000000:ℝ) (-113310538431453211/250000000000000000:ℝ):=by
  unfold iv261
  exact realBounds_add iv258_bound iv260_bound (by norm_num) (by norm_num)

noncomputable def iv262:ℝ:=iv254*iv218
theorem iv262_bound:realBounds iv262 (-447790458670210557/1000000000000000000:ℝ) (-447790458670196001/1000000000000000000:ℝ):=by
  unfold iv262
  exact realBounds_mul iv254_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv263:ℝ:=iv257*iv215
theorem iv263_bound:realBounds iv263 (-27724810698435733/62500000000000000:ℝ) (-443596971174956563/1000000000000000000:ℝ):=by
  unfold iv263
  exact realBounds_mul iv257_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv264:ℝ:=iv262+iv263
theorem iv264_bound:realBounds iv264 (-178277485969036457/200000000000000000:ℝ) (-222846857461288141/250000000000000000:ℝ):=by
  unfold iv264
  exact realBounds_add iv262_bound iv263_bound (by norm_num) (by norm_num)

noncomputable def iv265:ℝ:=(-1:ℝ)*iv78
theorem iv265_bound:realBounds iv265 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv265
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv266:ℝ:=(-1:ℝ)*iv88
theorem iv266_bound:realBounds iv266 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv266
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv267:ℝ:=iv265*iv131
theorem iv267_bound:realBounds iv267 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv267
  exact realBounds_mul iv265_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv268:ℝ:=iv266*iv134
theorem iv268_bound:realBounds iv268 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv268
  exact realBounds_mul iv266_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv269:ℝ:=-iv268
theorem iv269_bound:realBounds iv269 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv269
  exact realBounds_neg iv268_bound (by norm_num) (by norm_num)

noncomputable def iv270:ℝ:=iv267+iv269
theorem iv270_bound:realBounds iv270 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv270
  exact realBounds_add iv267_bound iv269_bound (by norm_num) (by norm_num)

noncomputable def iv271:ℝ:=iv265*iv134
theorem iv271_bound:realBounds iv271 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv271
  exact realBounds_mul iv265_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv272:ℝ:=iv266*iv131
theorem iv272_bound:realBounds iv272 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv272
  exact realBounds_mul iv266_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv273:ℝ:=iv271+iv272
theorem iv273_bound:realBounds iv273 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv273
  exact realBounds_add iv271_bound iv272_bound (by norm_num) (by norm_num)

noncomputable def iv274:ℝ:=iv270*iv194
theorem iv274_bound:realBounds iv274 (282487125421483691/1000000000000000000:ℝ) (282487125421497301/1000000000000000000:ℝ):=by
  unfold iv274
  exact realBounds_mul iv270_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv275:ℝ:=iv273*iv197
theorem iv275_bound:realBounds iv275 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv275
  exact realBounds_mul iv273_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv276:ℝ:=-iv275
theorem iv276_bound:realBounds iv276 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv276
  exact realBounds_neg iv275_bound (by norm_num) (by norm_num)

noncomputable def iv277:ℝ:=iv274+iv276
theorem iv277_bound:realBounds iv277 (-17320364214735097/40000000000000000:ℝ) (-3464072842946739/8000000000000000:ℝ):=by
  unfold iv277
  exact realBounds_add iv274_bound iv276_bound (by norm_num) (by norm_num)

noncomputable def iv278:ℝ:=iv270*iv197
theorem iv278_bound:realBounds iv278 (-418956701805405491/1000000000000000000:ℝ) (-209478350902695293/500000000000000000:ℝ):=by
  unfold iv278
  exact realBounds_mul iv270_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv279:ℝ:=iv273*iv194
theorem iv279_bound:realBounds iv279 (-48243284476595593/100000000000000000:ℝ) (-241216422382967697/500000000000000000:ℝ):=by
  unfold iv279
  exact realBounds_mul iv273_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv280:ℝ:=iv278+iv279
theorem iv280_bound:realBounds iv280 (-901389546571361421/1000000000000000000:ℝ) (-45069477328566299/50000000000000000:ℝ):=by
  unfold iv280
  exact realBounds_add iv278_bound iv279_bound (by norm_num) (by norm_num)

noncomputable def iv281:ℝ:=iv261+iv277
theorem iv281_bound:realBounds iv281 (-443125629547109877/500000000000000000:ℝ) (-886251259094155219/1000000000000000000:ℝ):=by
  unfold iv281
  exact realBounds_add iv261_bound iv277_bound (by norm_num) (by norm_num)

noncomputable def iv282:ℝ:=iv264+iv280
theorem iv282_bound:realBounds iv282 (-896388488208271853/500000000000000000:ℝ) (-112048561026029909/62500000000000000:ℝ):=by
  unfold iv282
  exact realBounds_add iv264_bound iv280_bound (by norm_num) (by norm_num)

noncomputable def iv283:ℝ:=(-1:ℝ)*iv74
theorem iv283_bound:realBounds iv283 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv283
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv284:ℝ:=(-1:ℝ)*iv93
theorem iv284_bound:realBounds iv284 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv284
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv285:ℝ:=iv283*iv117
theorem iv285_bound:realBounds iv285 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv285
  exact realBounds_mul iv283_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv286:ℝ:=iv284*iv120
theorem iv286_bound:realBounds iv286 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv286
  exact realBounds_mul iv284_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv287:ℝ:=-iv286
theorem iv287_bound:realBounds iv287 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv287
  exact realBounds_neg iv286_bound (by norm_num) (by norm_num)

noncomputable def iv288:ℝ:=iv285+iv287
theorem iv288_bound:realBounds iv288 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv288
  exact realBounds_add iv285_bound iv287_bound (by norm_num) (by norm_num)

noncomputable def iv289:ℝ:=iv283*iv120
theorem iv289_bound:realBounds iv289 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv289
  exact realBounds_mul iv283_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv290:ℝ:=iv284*iv117
theorem iv290_bound:realBounds iv290 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv290
  exact realBounds_mul iv284_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv291:ℝ:=iv289+iv290
theorem iv291_bound:realBounds iv291 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv291
  exact realBounds_add iv289_bound iv290_bound (by norm_num) (by norm_num)

noncomputable def iv292:ℝ:=iv288*iv215
theorem iv292_bound:realBounds iv292 (113149102095666813/250000000000000000:ℝ) (452596408382681521/1000000000000000000:ℝ):=by
  unfold iv292
  exact realBounds_mul iv288_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv293:ℝ:=iv291*iv218
theorem iv293_bound:realBounds iv293 (422938084487919863/1000000000000000000:ℝ) (84587616897586421/200000000000000000:ℝ):=by
  unfold iv293
  exact realBounds_mul iv291_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv294:ℝ:=-iv293
theorem iv294_bound:realBounds iv294 (-84587616897586421/200000000000000000:ℝ) (-422938084487919863/1000000000000000000:ℝ):=by
  unfold iv294
  exact realBounds_neg iv293_bound (by norm_num) (by norm_num)

noncomputable def iv295:ℝ:=iv292+iv294
theorem iv295_bound:realBounds iv295 (29658323894735147/1000000000000000000:ℝ) (14829161947380829/500000000000000000:ℝ):=by
  unfold iv295
  exact realBounds_add iv292_bound iv294_bound (by norm_num) (by norm_num)

noncomputable def iv296:ℝ:=iv288*iv218
theorem iv296_bound:realBounds iv296 (-741357856881572449/1000000000000000000:ℝ) (-46334866055097251/62500000000000000:ℝ):=by
  unfold iv296
  exact realBounds_mul iv288_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv297:ℝ:=iv291*iv215
theorem iv297_bound:realBounds iv297 (-64550559568045233/250000000000000000:ℝ) (-258202238272171041/1000000000000000000:ℝ):=by
  unfold iv297
  exact realBounds_mul iv291_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv298:ℝ:=iv296+iv297
theorem iv298_bound:realBounds iv298 (-999560095153753381/1000000000000000000:ℝ) (-999560095153727057/1000000000000000000:ℝ):=by
  unfold iv298
  exact realBounds_add iv296_bound iv297_bound (by norm_num) (by norm_num)

noncomputable def iv299:ℝ:=iv281+iv295
theorem iv299_bound:realBounds iv299 (-856592935199484607/1000000000000000000:ℝ) (-856592935199393561/1000000000000000000:ℝ):=by
  unfold iv299
  exact realBounds_add iv281_bound iv295_bound (by norm_num) (by norm_num)

end R533.Actual
