module
public import R533.ActualSecondIntervalData02

@[expose] public section
namespace R533.Actual
noncomputable def iv300:ℝ:=iv282+iv298
theorem iv300_bound:realBounds iv300 (-2792337071570297087/1000000000000000000:ℝ) (-2792337071570205601/1000000000000000000:ℝ):=by
  unfold iv300
  exact realBounds_add iv282_bound iv298_bound (by norm_num) (by norm_num)

noncomputable def iv301:ℝ:=iv74*iv131
theorem iv301_bound:realBounds iv301 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv301
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv302:ℝ:=iv93*iv134
theorem iv302_bound:realBounds iv302 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv302
  exact realBounds_mul iv93_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv303:ℝ:=-iv302
theorem iv303_bound:realBounds iv303 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv303
  exact realBounds_neg iv302_bound (by norm_num) (by norm_num)

noncomputable def iv304:ℝ:=iv301+iv303
theorem iv304_bound:realBounds iv304 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv304
  exact realBounds_add iv301_bound iv303_bound (by norm_num) (by norm_num)

noncomputable def iv305:ℝ:=iv74*iv134
theorem iv305_bound:realBounds iv305 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv305
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv306:ℝ:=iv93*iv131
theorem iv306_bound:realBounds iv306 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv306
  exact realBounds_mul iv93_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv307:ℝ:=iv305+iv306
theorem iv307_bound:realBounds iv307 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv307
  exact realBounds_add iv305_bound iv306_bound (by norm_num) (by norm_num)

noncomputable def iv308:ℝ:=iv304*iv173
theorem iv308_bound:realBounds iv308 (15454004770396693/1000000000000000000:ℝ) (7727002385200713/500000000000000000:ℝ):=by
  unfold iv308
  exact realBounds_mul iv304_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv309:ℝ:=iv307*iv176
theorem iv309_bound:realBounds iv309 (-853139675174912153/1000000000000000000:ℝ) (-426569837587447277/500000000000000000:ℝ):=by
  unfold iv309
  exact realBounds_mul iv307_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv310:ℝ:=-iv309
theorem iv310_bound:realBounds iv310 (426569837587447277/500000000000000000:ℝ) (853139675174912153/1000000000000000000:ℝ):=by
  unfold iv310
  exact realBounds_neg iv309_bound (by norm_num) (by norm_num)

noncomputable def iv311:ℝ:=iv308+iv310
theorem iv311_bound:realBounds iv311 (868593679945291247/1000000000000000000:ℝ) (868593679945313579/1000000000000000000:ℝ):=by
  unfold iv311
  exact realBounds_add iv308_bound iv310_bound (by norm_num) (by norm_num)

noncomputable def iv312:ℝ:=iv304*iv176
theorem iv312_bound:realBounds iv312 (3164228561202993/125000000000000000:ℝ) (1265691424481573/50000000000000000:ℝ):=by
  unfold iv312
  exact realBounds_mul iv304_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv313:ℝ:=iv307*iv173
theorem iv313_bound:realBounds iv313 (-520838821965320409/1000000000000000000:ℝ) (-52083882196530479/100000000000000000:ℝ):=by
  unfold iv313
  exact realBounds_mul iv307_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv314:ℝ:=iv312+iv313
theorem iv314_bound:realBounds iv314 (-99104998695139293/200000000000000000:ℝ) (-49552499347567333/100000000000000000:ℝ):=by
  unfold iv314
  exact realBounds_add iv312_bound iv313_bound (by norm_num) (by norm_num)

noncomputable def iv315:ℝ:=iv299+iv311
theorem iv315_bound:realBounds iv315 (150009309322583/12500000000000000:ℝ) (6000372372960009/500000000000000000:ℝ):=by
  unfold iv315
  exact realBounds_add iv299_bound iv311_bound (by norm_num) (by norm_num)

noncomputable def iv316:ℝ:=iv300+iv314
theorem iv316_bound:realBounds iv316 (-205491379065374597/62500000000000000:ℝ) (-3287862065045878931/1000000000000000000:ℝ):=by
  unfold iv316
  exact realBounds_add iv300_bound iv314_bound (by norm_num) (by norm_num)

noncomputable def iv317:ℝ:=iv78*iv117
theorem iv317_bound:realBounds iv317 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv317
  exact realBounds_mul iv78_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv318:ℝ:=iv98*iv120
theorem iv318_bound:realBounds iv318 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv318
  exact realBounds_mul iv98_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv319:ℝ:=-iv318
theorem iv319_bound:realBounds iv319 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv319
  exact realBounds_neg iv318_bound (by norm_num) (by norm_num)

noncomputable def iv320:ℝ:=iv317+iv319
theorem iv320_bound:realBounds iv320 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv320
  exact realBounds_add iv317_bound iv319_bound (by norm_num) (by norm_num)

noncomputable def iv321:ℝ:=iv78*iv120
theorem iv321_bound:realBounds iv321 (440661270941905241/1000000000000000000:ℝ) (440661270941908781/1000000000000000000:ℝ):=by
  unfold iv321
  exact realBounds_mul iv78_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv322:ℝ:=iv98*iv117
theorem iv322_bound:realBounds iv322 (422285022858259239/1000000000000000000:ℝ) (10557125571456569/25000000000000000:ℝ):=by
  unfold iv322
  exact realBounds_mul iv98_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv323:ℝ:=iv321+iv322
theorem iv323_bound:realBounds iv323 (1348353584062757/1562500000000000:ℝ) (862946293800171541/1000000000000000000:ℝ):=by
  unfold iv323
  exact realBounds_add iv321_bound iv322_bound (by norm_num) (by norm_num)

noncomputable def iv324:ℝ:=iv320*iv194
theorem iv324_bound:realBounds iv324 (-282487125421497301/1000000000000000000:ℝ) (-282487125421483691/1000000000000000000:ℝ):=by
  unfold iv324
  exact realBounds_mul iv320_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv325:ℝ:=iv323*iv197
theorem iv325_bound:realBounds iv325 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv325
  exact realBounds_mul iv323_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv326:ℝ:=-iv325
theorem iv326_bound:realBounds iv326 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv326
  exact realBounds_neg iv325_bound (by norm_num) (by norm_num)

noncomputable def iv327:ℝ:=iv324+iv326
theorem iv327_bound:realBounds iv327 (-997983356211358417/1000000000000000000:ℝ) (-997983356211323367/1000000000000000000:ℝ):=by
  unfold iv327
  exact realBounds_add iv324_bound iv326_bound (by norm_num) (by norm_num)

noncomputable def iv328:ℝ:=iv320*iv197
theorem iv328_bound:realBounds iv328 (209478350902695293/500000000000000000:ℝ) (418956701805405491/1000000000000000000:ℝ):=by
  unfold iv328
  exact realBounds_mul iv320_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv329:ℝ:=iv323*iv194
theorem iv329_bound:realBounds iv329 (-48243284476595593/100000000000000000:ℝ) (-241216422382967697/500000000000000000:ℝ):=by
  unfold iv329
  exact realBounds_mul iv323_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv330:ℝ:=iv328+iv329
theorem iv330_bound:realBounds iv330 (-1983629467517667/31250000000000000:ℝ) (-63476142960529903/1000000000000000000:ℝ):=by
  unfold iv330
  exact realBounds_add iv328_bound iv329_bound (by norm_num) (by norm_num)

noncomputable def iv331:ℝ:=iv315+iv327
theorem iv331_bound:realBounds iv331 (-985982611465551777/1000000000000000000:ℝ) (-985982611465403349/1000000000000000000:ℝ):=by
  unfold iv331
  exact realBounds_add iv315_bound iv327_bound (by norm_num) (by norm_num)

noncomputable def iv332:ℝ:=iv316+iv330
theorem iv332_bound:realBounds iv332 (-209458638000409931/62500000000000000:ℝ) (-1675669104003204417/500000000000000000:ℝ):=by
  unfold iv332
  exact realBounds_add iv316_bound iv330_bound (by norm_num) (by norm_num)

noncomputable def iv333:ℝ:=(-1:ℝ)*iv78
theorem iv333_bound:realBounds iv333 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv333
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv334:ℝ:=(-1:ℝ)*iv98
theorem iv334_bound:realBounds iv334 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv334
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv335:ℝ:=iv333*iv124
theorem iv335_bound:realBounds iv335 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv335
  exact realBounds_mul iv333_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv336:ℝ:=iv334*iv127
theorem iv336_bound:realBounds iv336 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv336
  exact realBounds_mul iv334_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv337:ℝ:=-iv336
theorem iv337_bound:realBounds iv337 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv337
  exact realBounds_neg iv336_bound (by norm_num) (by norm_num)

noncomputable def iv338:ℝ:=iv335+iv337
theorem iv338_bound:realBounds iv338 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv338
  exact realBounds_add iv335_bound iv337_bound (by norm_num) (by norm_num)

noncomputable def iv339:ℝ:=iv333*iv127
theorem iv339_bound:realBounds iv339 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv339
  exact realBounds_mul iv333_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv340:ℝ:=iv334*iv124
theorem iv340_bound:realBounds iv340 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv340
  exact realBounds_mul iv334_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv341:ℝ:=iv339+iv340
theorem iv341_bound:realBounds iv341 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv341
  exact realBounds_add iv339_bound iv340_bound (by norm_num) (by norm_num)

noncomputable def iv342:ℝ:=iv338*iv173
theorem iv342_bound:realBounds iv342 (130157813625241499/250000000000000000:ℝ) (104126250900196567/200000000000000000:ℝ):=by
  unfold iv342
  exact realBounds_mul iv338_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv343:ℝ:=iv341*iv176
theorem iv343_bound:realBounds iv343 (3494002707571921/100000000000000000:ℝ) (8735006768932159/250000000000000000:ℝ):=by
  unfold iv343
  exact realBounds_mul iv341_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv344:ℝ:=-iv343
theorem iv344_bound:realBounds iv344 (-8735006768932159/250000000000000000:ℝ) (-3494002707571921/100000000000000000:ℝ):=by
  unfold iv344
  exact realBounds_neg iv343_bound (by norm_num) (by norm_num)

noncomputable def iv345:ℝ:=iv342+iv344
theorem iv345_bound:realBounds iv345 (6071140342815467/12500000000000000:ℝ) (3885529819402109/8000000000000000:ℝ):=by
  unfold iv345
  exact realBounds_add iv342_bound iv344_bound (by norm_num) (by norm_num)

noncomputable def iv346:ℝ:=iv338*iv176
theorem iv346_bound:realBounds iv346 (852799677402772507/1000000000000000000:ℝ) (852799677402792107/1000000000000000000:ℝ):=by
  unfold iv346
  exact realBounds_mul iv338_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv347:ℝ:=iv341*iv173
theorem iv347_bound:realBounds iv347 (21330765724642699/1000000000000000000:ℝ) (21330765724648653/1000000000000000000:ℝ):=by
  unfold iv347
  exact realBounds_mul iv341_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv348:ℝ:=iv346+iv347
theorem iv348_bound:realBounds iv348 (437065221563707603/500000000000000000:ℝ) (21853261078186019/25000000000000000:ℝ):=by
  unfold iv348
  exact realBounds_add iv346_bound iv347_bound (by norm_num) (by norm_num)

noncomputable def iv349:ℝ:=iv331+iv345
theorem iv349_bound:realBounds iv349 (-500291384040314417/1000000000000000000:ℝ) (-125072846010034931/250000000000000000:ℝ):=by
  unfold iv349
  exact realBounds_add iv331_bound iv345_bound (by norm_num) (by norm_num)

noncomputable def iv350:ℝ:=iv332+iv348
theorem iv350_bound:realBounds iv350 (-247720776487914369/100000000000000000:ℝ) (-1238603882439484037/500000000000000000:ℝ):=by
  unfold iv350
  exact realBounds_add iv332_bound iv348_bound (by norm_num) (by norm_num)

noncomputable def iv351:ℝ:=(-1:ℝ)*iv74
theorem iv351_bound:realBounds iv351 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv351
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv352:ℝ:=(-1:ℝ)*iv84
theorem iv352_bound:realBounds iv352 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv352
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv353:ℝ:=iv351*iv124
theorem iv353_bound:realBounds iv353 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv353
  exact realBounds_mul iv351_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv354:ℝ:=iv352*iv127
theorem iv354_bound:realBounds iv354 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv354
  exact realBounds_mul iv352_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv355:ℝ:=-iv354
theorem iv355_bound:realBounds iv355 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv355
  exact realBounds_neg iv354_bound (by norm_num) (by norm_num)

noncomputable def iv356:ℝ:=iv353+iv355
theorem iv356_bound:realBounds iv356 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv356
  exact realBounds_add iv353_bound iv355_bound (by norm_num) (by norm_num)

noncomputable def iv357:ℝ:=iv351*iv127
theorem iv357_bound:realBounds iv357 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv357
  exact realBounds_mul iv351_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv358:ℝ:=iv352*iv124
theorem iv358_bound:realBounds iv358 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv358
  exact realBounds_mul iv352_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv359:ℝ:=iv357+iv358
theorem iv359_bound:realBounds iv359 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv359
  exact realBounds_add iv357_bound iv358_bound (by norm_num) (by norm_num)

noncomputable def iv360:ℝ:=iv356*iv215
theorem iv360_bound:realBounds iv360 (-223326898090542411/500000000000000000:ℝ) (-446653796181068867/1000000000000000000:ℝ):=by
  unfold iv360
  exact realBounds_mul iv356_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv361:ℝ:=iv359*iv218
theorem iv361_bound:realBounds iv361 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv361
  exact realBounds_mul iv359_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv362:ℝ:=-iv361
theorem iv362_bound:realBounds iv362 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv362
  exact realBounds_neg iv361_bound (by norm_num) (by norm_num)

noncomputable def iv363:ℝ:=iv360+iv362
theorem iv363_bound:realBounds iv363 (-443107880232357961/500000000000000000:ℝ) (-55388485029042781/62500000000000000:ℝ):=by
  unfold iv363
  exact realBounds_add iv360_bound iv362_bound (by norm_num) (by norm_num)

noncomputable def iv364:ℝ:=iv356*iv218
theorem iv364_bound:realBounds iv364 (731623793233551419/1000000000000000000:ℝ) (146324758646714141/200000000000000000:ℝ):=by
  unfold iv364
  exact realBounds_mul iv356_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv365:ℝ:=iv359*iv215
theorem iv365_bound:realBounds iv365 (-268351059410419291/1000000000000000000:ℝ) (-134175529705203667/500000000000000000:ℝ):=by
  unfold iv365
  exact realBounds_mul iv359_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv366:ℝ:=iv364+iv365
theorem iv366_bound:realBounds iv366 (14477272931972879/31250000000000000:ℝ) (463272733823163371/1000000000000000000:ℝ):=by
  unfold iv366
  exact realBounds_add iv364_bound iv365_bound (by norm_num) (by norm_num)

noncomputable def iv367:ℝ:=iv349+iv363
theorem iv367_bound:realBounds iv367 (-1386507144505030339/1000000000000000000:ℝ) (-69325357225241211/50000000000000000:ℝ):=by
  unfold iv367
  exact realBounds_add iv349_bound iv363_bound (by norm_num) (by norm_num)

noncomputable def iv368:ℝ:=iv350+iv366
theorem iv368_bound:realBounds iv368 (-1006967515528005781/500000000000000000:ℝ) (-2013935031055804703/1000000000000000000:ℝ):=by
  unfold iv368
  exact realBounds_add iv350_bound iv366_bound (by norm_num) (by norm_num)

noncomputable def iv369:ℝ:=iv74*iv131
theorem iv369_bound:realBounds iv369 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv369
  exact realBounds_mul iv74_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv370:ℝ:=iv84*iv134
theorem iv370_bound:realBounds iv370 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv370
  exact realBounds_mul iv84_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv371:ℝ:=-iv370
theorem iv371_bound:realBounds iv371 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv371
  exact realBounds_neg iv370_bound (by norm_num) (by norm_num)

noncomputable def iv372:ℝ:=iv369+iv371
theorem iv372_bound:realBounds iv372 (173718735989059639/200000000000000000:ℝ) (86859367994530663/100000000000000000:ℝ):=by
  unfold iv372
  exact realBounds_add iv369_bound iv371_bound (by norm_num) (by norm_num)

noncomputable def iv373:ℝ:=iv74*iv134
theorem iv373_bound:realBounds iv373 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv373
  exact realBounds_mul iv74_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv374:ℝ:=iv84*iv131
theorem iv374_bound:realBounds iv374 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv374
  exact realBounds_mul iv84_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv375:ℝ:=iv373+iv374
theorem iv375_bound:realBounds iv375 (495524993475680811/1000000000000000000:ℝ) (495524993475688981/1000000000000000000:ℝ):=by
  unfold iv375
  exact realBounds_add iv373_bound iv374_bound (by norm_num) (by norm_num)

noncomputable def iv376:ℝ:=iv372*iv194
theorem iv376_bound:realBounds iv376 (-121397508446446619/250000000000000000:ℝ) (-97118006757153013/200000000000000000:ℝ):=by
  unfold iv376
  exact realBounds_mul iv372_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv377:ℝ:=iv375*iv197
theorem iv377_bound:realBounds iv377 (51356942436807233/125000000000000000:ℝ) (102713884873618397/250000000000000000:ℝ):=by
  unfold iv377
  exact realBounds_mul iv375_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv378:ℝ:=-iv377
theorem iv378_bound:realBounds iv378 (-102713884873618397/250000000000000000:ℝ) (-51356942436807233/125000000000000000:ℝ):=by
  unfold iv378
  exact realBounds_neg iv377_bound (by norm_num) (by norm_num)

noncomputable def iv379:ℝ:=iv376+iv378
theorem iv379_bound:realBounds iv379 (-28013924165008127/31250000000000000:ℝ) (-896445573280222929/1000000000000000000:ℝ):=by
  unfold iv379
  exact realBounds_add iv376_bound iv378_bound (by norm_num) (by norm_num)

noncomputable def iv380:ℝ:=iv372*iv197
theorem iv380_bound:realBounds iv380 (720178658340300483/1000000000000000000:ℝ) (720178658340323163/1000000000000000000:ℝ):=by
  unfold iv380
  exact realBounds_mul iv372_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv381:ℝ:=iv375*iv194
theorem iv381_bound:realBounds iv381 (-69256202260967653/250000000000000000:ℝ) (-277024809043856519/1000000000000000000:ℝ):=by
  unfold iv381
  exact realBounds_mul iv375_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv382:ℝ:=iv380+iv381
theorem iv382_bound:realBounds iv382 (443153849296429871/1000000000000000000:ℝ) (110788462324116661/250000000000000000:ℝ):=by
  unfold iv382
  exact realBounds_add iv380_bound iv381_bound (by norm_num) (by norm_num)

noncomputable def iv383:ℝ:=iv367+iv379
theorem iv383_bound:realBounds iv383 (-2282952717785290403/1000000000000000000:ℝ) (-2282952717785047149/1000000000000000000:ℝ):=by
  unfold iv383
  exact realBounds_add iv367_bound iv379_bound (by norm_num) (by norm_num)

noncomputable def iv384:ℝ:=iv368+iv382
theorem iv384_bound:realBounds iv384 (-1570781181759581691/1000000000000000000:ℝ) (-1570781181759338059/1000000000000000000:ℝ):=by
  unfold iv384
  exact realBounds_add iv368_bound iv382_bound (by norm_num) (by norm_num)

noncomputable def iv385:ℝ:=iv74*iv110
theorem iv385_bound:realBounds iv385 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv385
  exact realBounds_mul iv74_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv386:ℝ:=iv93*iv113
theorem iv386_bound:realBounds iv386 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv386
  exact realBounds_mul iv93_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv387:ℝ:=-iv386
theorem iv387_bound:realBounds iv387 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv387
  exact realBounds_neg iv386_bound (by norm_num) (by norm_num)

noncomputable def iv388:ℝ:=iv385+iv387
theorem iv388_bound:realBounds iv388 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv388
  exact realBounds_add iv385_bound iv387_bound (by norm_num) (by norm_num)

noncomputable def iv389:ℝ:=iv74*iv113
theorem iv389_bound:realBounds iv389 (378409524028482721/500000000000000000:ℝ) (37840952402848637/50000000000000000:ℝ):=by
  unfold iv389
  exact realBounds_mul iv74_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv390:ℝ:=iv93*iv110
theorem iv390_bound:realBounds iv390 (-241817095117403741/1000000000000000000:ℝ) (-241817095117399327/1000000000000000000:ℝ):=by
  unfold iv390
  exact realBounds_mul iv93_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv391:ℝ:=iv389+iv390
theorem iv391_bound:realBounds iv391 (515001952939561701/1000000000000000000:ℝ) (515001952939573413/1000000000000000000:ℝ):=by
  unfold iv391
  exact realBounds_add iv389_bound iv390_bound (by norm_num) (by norm_num)

noncomputable def iv392:ℝ:=iv388*iv215
theorem iv392_bound:realBounds iv392 (446653796181068867/1000000000000000000:ℝ) (223326898090542411/500000000000000000:ℝ):=by
  unfold iv392
  exact realBounds_mul iv388_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv393:ℝ:=iv391*iv218
theorem iv393_bound:realBounds iv393 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv393
  exact realBounds_mul iv391_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv394:ℝ:=-iv393
theorem iv394_bound:realBounds iv394 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv394
  exact realBounds_neg iv393_bound (by norm_num) (by norm_num)

noncomputable def iv395:ℝ:=iv392+iv394
theorem iv395_bound:realBounds iv395 (7091831897437767/1000000000000000000:ℝ) (7091831897469193/1000000000000000000:ℝ):=by
  unfold iv395
  exact realBounds_add iv392_bound iv394_bound (by norm_num) (by norm_num)

noncomputable def iv396:ℝ:=iv388*iv218
theorem iv396_bound:realBounds iv396 (-146324758646714141/200000000000000000:ℝ) (-731623793233551419/1000000000000000000:ℝ):=by
  unfold iv396
  exact realBounds_mul iv388_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv397:ℝ:=iv391*iv215
theorem iv397_bound:realBounds iv397 (-268351059410419291/1000000000000000000:ℝ) (-134175529705203667/500000000000000000:ℝ):=by
  unfold iv397
  exact realBounds_mul iv391_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv398:ℝ:=iv396+iv397
theorem iv398_bound:realBounds iv398 (-249993713160997499/250000000000000000:ℝ) (-999974852643958753/1000000000000000000:ℝ):=by
  unfold iv398
  exact realBounds_add iv396_bound iv397_bound (by norm_num) (by norm_num)

noncomputable def iv399:ℝ:=iv383+iv395
theorem iv399_bound:realBounds iv399 (-568965221471963159/250000000000000000:ℝ) (-568965221471894489/250000000000000000:ℝ):=by
  unfold iv399
  exact realBounds_add iv383_bound iv395_bound (by norm_num) (by norm_num)

end R533.Actual
