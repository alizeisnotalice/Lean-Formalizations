module
public import R533.ActualSecondIntervalData12

@[expose] public section
namespace R533.Actual
noncomputable def iv1300:ℝ:=(-1:ℝ)*iv84
theorem iv1300_bound:realBounds iv1300 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1300
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1301:ℝ:=iv1299*iv131
theorem iv1301_bound:realBounds iv1301 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1301
  exact realBounds_mul iv1299_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1302:ℝ:=iv1300*iv134
theorem iv1302_bound:realBounds iv1302 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1302
  exact realBounds_mul iv1300_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1303:ℝ:=-iv1302
theorem iv1303_bound:realBounds iv1303 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1303
  exact realBounds_neg iv1302_bound (by norm_num) (by norm_num)

noncomputable def iv1304:ℝ:=iv1301+iv1303
theorem iv1304_bound:realBounds iv1304 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1304
  exact realBounds_add iv1301_bound iv1303_bound (by norm_num) (by norm_num)

noncomputable def iv1305:ℝ:=iv1299*iv134
theorem iv1305_bound:realBounds iv1305 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1305
  exact realBounds_mul iv1299_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1306:ℝ:=iv1300*iv131
theorem iv1306_bound:realBounds iv1306 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1306
  exact realBounds_mul iv1300_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1307:ℝ:=iv1305+iv1306
theorem iv1307_bound:realBounds iv1307 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv1307
  exact realBounds_add iv1305_bound iv1306_bound (by norm_num) (by norm_num)

noncomputable def iv1308:ℝ:=iv1297+iv1304
theorem iv1308_bound:realBounds iv1308 (-1897413748975229279/1000000000000000000:ℝ) (-189741374897520189/100000000000000000:ℝ):=by
  unfold iv1308
  exact realBounds_add iv1297_bound iv1304_bound (by norm_num) (by norm_num)

noncomputable def iv1309:ℝ:=iv1298+iv1307
theorem iv1309_bound:realBounds iv1309 (231549239608902081/500000000000000000:ℝ) (231549239608915517/500000000000000000:ℝ):=by
  unfold iv1309
  exact realBounds_add iv1298_bound iv1307_bound (by norm_num) (by norm_num)

noncomputable def iv1310:ℝ:=iv78*iv110
theorem iv1310_bound:realBounds iv1310 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1310
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1311:ℝ:=iv98*iv113
theorem iv1311_bound:realBounds iv1311 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1311
  exact realBounds_mul iv98_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1312:ℝ:=-iv1311
theorem iv1312_bound:realBounds iv1312 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1312
  exact realBounds_neg iv1311_bound (by norm_num) (by norm_num)

noncomputable def iv1313:ℝ:=iv1310+iv1312
theorem iv1313_bound:realBounds iv1313 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1313
  exact realBounds_add iv1310_bound iv1312_bound (by norm_num) (by norm_num)

noncomputable def iv1314:ℝ:=iv78*iv113
theorem iv1314_bound:realBounds iv1314 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1314
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1315:ℝ:=iv98*iv110
theorem iv1315_bound:realBounds iv1315 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1315
  exact realBounds_mul iv98_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1316:ℝ:=iv1314+iv1315
theorem iv1316_bound:realBounds iv1316 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv1316
  exact realBounds_add iv1314_bound iv1315_bound (by norm_num) (by norm_num)

noncomputable def iv1317:ℝ:=iv1308+iv1313
theorem iv1317_bound:realBounds iv1317 (-48441128295359767/20000000000000000:ℝ) (-1211028207383975221/500000000000000000:ℝ):=by
  unfold iv1317
  exact realBounds_add iv1308_bound iv1313_bound (by norm_num) (by norm_num)

noncomputable def iv1318:ℝ:=iv1309+iv1316
theorem iv1318_bound:realBounds iv1318 (-194112032187664407/500000000000000000:ℝ) (-38822406437529141/100000000000000000:ℝ):=by
  unfold iv1318
  exact realBounds_add iv1309_bound iv1316_bound (by norm_num) (by norm_num)

noncomputable def iv1319:ℝ:=iv74*iv124
theorem iv1319_bound:realBounds iv1319 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv1319
  exact realBounds_mul iv74_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1320:ℝ:=iv84*iv127
theorem iv1320_bound:realBounds iv1320 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1320
  exact realBounds_mul iv84_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1321:ℝ:=-iv1320
theorem iv1321_bound:realBounds iv1321 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1321
  exact realBounds_neg iv1320_bound (by norm_num) (by norm_num)

noncomputable def iv1322:ℝ:=iv1319+iv1321
theorem iv1322_bound:realBounds iv1322 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv1322
  exact realBounds_add iv1319_bound iv1321_bound (by norm_num) (by norm_num)

noncomputable def iv1323:ℝ:=iv74*iv127
theorem iv1323_bound:realBounds iv1323 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv1323
  exact realBounds_mul iv74_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1324:ℝ:=iv84*iv124
theorem iv1324_bound:realBounds iv1324 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv1324
  exact realBounds_mul iv84_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1325:ℝ:=iv1323+iv1324
theorem iv1325_bound:realBounds iv1325 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv1325
  exact realBounds_add iv1323_bound iv1324_bound (by norm_num) (by norm_num)

noncomputable def iv1326:ℝ:=iv1317+iv1322
theorem iv1326_bound:realBounds iv1326 (-3279245418703784099/1000000000000000000:ℝ) (-6404776208405731/1953125000000000:ℝ):=by
  unfold iv1326
  exact realBounds_add iv1317_bound iv1322_bound (by norm_num) (by norm_num)

noncomputable def iv1327:ℝ:=iv1318+iv1325
theorem iv1327_bound:realBounds iv1327 (-903226017314902227/1000000000000000000:ℝ) (-903226017314853111/1000000000000000000:ℝ):=by
  unfold iv1327
  exact realBounds_add iv1318_bound iv1325_bound (by norm_num) (by norm_num)

noncomputable def iv1328:ℝ:=(-1:ℝ)*iv74
theorem iv1328_bound:realBounds iv1328 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1328
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1329:ℝ:=(-1:ℝ)*iv93
theorem iv1329_bound:realBounds iv1329 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv1329
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1330:ℝ:=iv1328*iv110
theorem iv1330_bound:realBounds iv1330 (40248964827256387/100000000000000000:ℝ) (25155603017035611/62500000000000000:ℝ):=by
  unfold iv1330
  exact realBounds_mul iv1328_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1331:ℝ:=iv1329*iv113
theorem iv1331_bound:realBounds iv1331 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv1331
  exact realBounds_mul iv1329_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1332:ℝ:=-iv1331
theorem iv1332_bound:realBounds iv1332 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv1332
  exact realBounds_neg iv1331_bound (by norm_num) (by norm_num)

noncomputable def iv1333:ℝ:=iv1330+iv1332
theorem iv1333_bound:realBounds iv1333 (85718900393578383/100000000000000000:ℝ) (857189003935795749/1000000000000000000:ℝ):=by
  unfold iv1333
  exact realBounds_add iv1330_bound iv1332_bound (by norm_num) (by norm_num)

noncomputable def iv1334:ℝ:=iv1328*iv113
theorem iv1334_bound:realBounds iv1334 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv1334
  exact realBounds_mul iv1328_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1335:ℝ:=iv1329*iv110
theorem iv1335_bound:realBounds iv1335 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv1335
  exact realBounds_mul iv1329_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1336:ℝ:=iv1334+iv1335
theorem iv1336_bound:realBounds iv1336 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv1336
  exact realBounds_add iv1334_bound iv1335_bound (by norm_num) (by norm_num)

noncomputable def iv1337:ℝ:=iv1326+iv1333
theorem iv1337_bound:realBounds iv1337 (-2422056414768000269/1000000000000000000:ℝ) (-2422056414767938523/1000000000000000000:ℝ):=by
  unfold iv1337
  exact realBounds_add iv1326_bound iv1333_bound (by norm_num) (by norm_num)

noncomputable def iv1338:ℝ:=iv1327+iv1336
theorem iv1338_bound:realBounds iv1338 (-35455699256361891/25000000000000000:ℝ) (-354556992563603703/250000000000000000:ℝ):=by
  unfold iv1338
  exact realBounds_add iv1327_bound iv1336_bound (by norm_num) (by norm_num)

noncomputable def iv1339:ℝ:=-iv656
theorem iv1339_bound:realBounds iv1339 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1339
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1340:ℝ:=iv1337*iv655
theorem iv1340_bound:realBounds iv1340 (4500193371413555659/200000000000000000:ℝ) (4500193371414037981/200000000000000000:ℝ):=by
  unfold iv1340
  exact realBounds_mul iv1337_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1341:ℝ:=iv1338*iv1339
theorem iv1341_bound:realBounds iv1341 (-134759/250000000000000000:ℝ) (134759/250000000000000000:ℝ):=by
  unfold iv1341
  exact realBounds_mul iv1338_bound iv1339_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1342:ℝ:=-iv1341
theorem iv1342_bound:realBounds iv1342 (-134759/250000000000000000:ℝ) (134759/250000000000000000:ℝ):=by
  unfold iv1342
  exact realBounds_neg iv1341_bound (by norm_num) (by norm_num)

noncomputable def iv1343:ℝ:=iv1340+iv1342
theorem iv1343_bound:realBounds iv1343 (22500966857067239259/1000000000000000000:ℝ) (22500966857070728941/1000000000000000000:ℝ):=by
  unfold iv1343
  exact realBounds_add iv1340_bound iv1342_bound (by norm_num) (by norm_num)

noncomputable def iv1344:ℝ:=iv1337*iv1339
theorem iv1344_bound:realBounds iv1344 (-115071/125000000000000000:ℝ) (115071/125000000000000000:ℝ):=by
  unfold iv1344
  exact realBounds_mul iv1337_bound iv1339_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1345:ℝ:=iv1338*iv655
theorem iv1345_bound:realBounds iv1345 (13175374594864088459/1000000000000000000:ℝ) (13175374594865729781/1000000000000000000:ℝ):=by
  unfold iv1345
  exact realBounds_mul iv1338_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1346:ℝ:=iv1344+iv1345
theorem iv1346_bound:realBounds iv1346 (13175374594863167891/1000000000000000000:ℝ) (13175374594866650349/1000000000000000000:ℝ):=by
  unfold iv1346
  exact realBounds_add iv1344_bound iv1345_bound (by norm_num) (by norm_num)

noncomputable def iv1347:ℝ:=iv655*iv655
theorem iv1347_bound:realBounds iv1347 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1347
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1348:ℝ:=iv656*iv656
theorem iv1348_bound:realBounds iv1348 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1348
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1349:ℝ:=iv1347+iv1348
theorem iv1349_bound:realBounds iv1349 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1349
  exact realBounds_add iv1347_bound iv1348_bound (by norm_num) (by norm_num)

noncomputable def iv1350:ℝ:=1/iv1349
theorem iv1350_bound:realBounds iv1350 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1350
  exact realBounds_inv iv1349_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1351:ℝ:=iv1343*iv1350
theorem iv1351_bound:realBounds iv1351 (32589473341201891/125000000000000000:ℝ) (13035789336484909/50000000000000000:ℝ):=by
  unfold iv1351
  exact realBounds_mul iv1343_bound iv1350_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1352:ℝ:=iv655*iv655
theorem iv1352_bound:realBounds iv1352 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1352
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1353:ℝ:=iv656*iv656
theorem iv1353_bound:realBounds iv1353 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1353
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1354:ℝ:=iv1352+iv1353
theorem iv1354_bound:realBounds iv1354 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1354
  exact realBounds_add iv1352_bound iv1353_bound (by norm_num) (by norm_num)

noncomputable def iv1355:ℝ:=1/iv1354
theorem iv1355_bound:realBounds iv1355 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1355
  exact realBounds_inv iv1354_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1356:ℝ:=iv1346*iv1355
theorem iv1356_bound:realBounds iv1356 (76330678916542661/500000000000000000:ℝ) (38165339458287657/250000000000000000:ℝ):=by
  unfold iv1356
  exact realBounds_mul iv1346_bound iv1355_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1357:ℝ:=iv74*iv117
theorem iv1357_bound:realBounds iv1357 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv1357
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1358:ℝ:=iv84*iv120
theorem iv1358_bound:realBounds iv1358 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1358
  exact realBounds_mul iv84_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1359:ℝ:=-iv1358
theorem iv1359_bound:realBounds iv1359 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1359
  exact realBounds_neg iv1358_bound (by norm_num) (by norm_num)

noncomputable def iv1360:ℝ:=iv1357+iv1359
theorem iv1360_bound:realBounds iv1360 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv1360
  exact realBounds_add iv1357_bound iv1359_bound (by norm_num) (by norm_num)

noncomputable def iv1361:ℝ:=iv74*iv120
theorem iv1361_bound:realBounds iv1361 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1361
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1362:ℝ:=iv84*iv117
theorem iv1362_bound:realBounds iv1362 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv1362
  exact realBounds_mul iv84_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1363:ℝ:=iv1361+iv1362
theorem iv1363_bound:realBounds iv1363 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv1363
  exact realBounds_add iv1361_bound iv1362_bound (by norm_num) (by norm_num)

noncomputable def iv1364:ℝ:=iv1360*iv215
theorem iv1364_bound:realBounds iv1364 (15454004770396693/1000000000000000000:ℝ) (7727002385200713/500000000000000000:ℝ):=by
  unfold iv1364
  exact realBounds_mul iv1360_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1365:ℝ:=iv1363*iv218
theorem iv1365_bound:realBounds iv1365 (-853139675174912153/1000000000000000000:ℝ) (-426569837587447277/500000000000000000:ℝ):=by
  unfold iv1365
  exact realBounds_mul iv1363_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1366:ℝ:=-iv1365
theorem iv1366_bound:realBounds iv1366 (426569837587447277/500000000000000000:ℝ) (853139675174912153/1000000000000000000:ℝ):=by
  unfold iv1366
  exact realBounds_neg iv1365_bound (by norm_num) (by norm_num)

noncomputable def iv1367:ℝ:=iv1364+iv1366
theorem iv1367_bound:realBounds iv1367 (868593679945291247/1000000000000000000:ℝ) (868593679945313579/1000000000000000000:ℝ):=by
  unfold iv1367
  exact realBounds_add iv1364_bound iv1366_bound (by norm_num) (by norm_num)

noncomputable def iv1368:ℝ:=iv1360*iv218
theorem iv1368_bound:realBounds iv1368 (-1265691424481573/50000000000000000:ℝ) (-3164228561202993/125000000000000000:ℝ):=by
  unfold iv1368
  exact realBounds_mul iv1360_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1369:ℝ:=iv1363*iv215
theorem iv1369_bound:realBounds iv1369 (52083882196530479/100000000000000000:ℝ) (520838821965320409/1000000000000000000:ℝ):=by
  unfold iv1369
  exact realBounds_mul iv1363_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1370:ℝ:=iv1368+iv1369
theorem iv1370_bound:realBounds iv1370 (49552499347567333/100000000000000000:ℝ) (99104998695139293/200000000000000000:ℝ):=by
  unfold iv1370
  exact realBounds_add iv1368_bound iv1369_bound (by norm_num) (by norm_num)

noncomputable def iv1371:ℝ:=(-1:ℝ)*iv74
theorem iv1371_bound:realBounds iv1371 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1371
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1372:ℝ:=(-1:ℝ)*iv84
theorem iv1372_bound:realBounds iv1372 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1372
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1373:ℝ:=iv1371*iv131
theorem iv1373_bound:realBounds iv1373 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv1373
  exact realBounds_mul iv1371_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1374:ℝ:=iv1372*iv134
theorem iv1374_bound:realBounds iv1374 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv1374
  exact realBounds_mul iv1372_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1375:ℝ:=-iv1374
theorem iv1375_bound:realBounds iv1375 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv1375
  exact realBounds_neg iv1374_bound (by norm_num) (by norm_num)

noncomputable def iv1376:ℝ:=iv1373+iv1375
theorem iv1376_bound:realBounds iv1376 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv1376
  exact realBounds_add iv1373_bound iv1375_bound (by norm_num) (by norm_num)

noncomputable def iv1377:ℝ:=iv1371*iv134
theorem iv1377_bound:realBounds iv1377 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv1377
  exact realBounds_mul iv1371_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1378:ℝ:=iv1372*iv131
theorem iv1378_bound:realBounds iv1378 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv1378
  exact realBounds_mul iv1372_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1379:ℝ:=iv1377+iv1378
theorem iv1379_bound:realBounds iv1379 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv1379
  exact realBounds_add iv1377_bound iv1378_bound (by norm_num) (by norm_num)

noncomputable def iv1380:ℝ:=iv1376*iv173
theorem iv1380_bound:realBounds iv1380 (113149102095666813/250000000000000000:ℝ) (452596408382681521/1000000000000000000:ℝ):=by
  unfold iv1380
  exact realBounds_mul iv1376_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1381:ℝ:=iv1379*iv176
theorem iv1381_bound:realBounds iv1381 (422938084487919863/1000000000000000000:ℝ) (84587616897586421/200000000000000000:ℝ):=by
  unfold iv1381
  exact realBounds_mul iv1379_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1382:ℝ:=-iv1381
theorem iv1382_bound:realBounds iv1382 (-84587616897586421/200000000000000000:ℝ) (-422938084487919863/1000000000000000000:ℝ):=by
  unfold iv1382
  exact realBounds_neg iv1381_bound (by norm_num) (by norm_num)

noncomputable def iv1383:ℝ:=iv1380+iv1382
theorem iv1383_bound:realBounds iv1383 (29658323894735147/1000000000000000000:ℝ) (14829161947380829/500000000000000000:ℝ):=by
  unfold iv1383
  exact realBounds_add iv1380_bound iv1382_bound (by norm_num) (by norm_num)

noncomputable def iv1384:ℝ:=iv1376*iv176
theorem iv1384_bound:realBounds iv1384 (46334866055097251/62500000000000000:ℝ) (741357856881572449/1000000000000000000:ℝ):=by
  unfold iv1384
  exact realBounds_mul iv1376_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1385:ℝ:=iv1379*iv173
theorem iv1385_bound:realBounds iv1385 (258202238272171041/1000000000000000000:ℝ) (64550559568045233/250000000000000000:ℝ):=by
  unfold iv1385
  exact realBounds_mul iv1379_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1386:ℝ:=iv1384+iv1385
theorem iv1386_bound:realBounds iv1386 (999560095153727057/1000000000000000000:ℝ) (999560095153753381/1000000000000000000:ℝ):=by
  unfold iv1386
  exact realBounds_add iv1384_bound iv1385_bound (by norm_num) (by norm_num)

noncomputable def iv1387:ℝ:=iv1367+iv1383
theorem iv1387_bound:realBounds iv1387 (449126001920013197/500000000000000000:ℝ) (898252003840075237/1000000000000000000:ℝ):=by
  unfold iv1387
  exact realBounds_add iv1367_bound iv1383_bound (by norm_num) (by norm_num)

noncomputable def iv1388:ℝ:=iv1370+iv1386
theorem iv1388_bound:realBounds iv1388 (1495085088629400387/1000000000000000000:ℝ) (747542544314724923/500000000000000000:ℝ):=by
  unfold iv1388
  exact realBounds_add iv1370_bound iv1386_bound (by norm_num) (by norm_num)

noncomputable def iv1389:ℝ:=(-1:ℝ)*iv78
theorem iv1389_bound:realBounds iv1389 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1389
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1390:ℝ:=(-1:ℝ)*iv88
theorem iv1390_bound:realBounds iv1390 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv1390
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1391:ℝ:=iv1389*iv110
theorem iv1391_bound:realBounds iv1391 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv1391
  exact realBounds_mul iv1389_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1392:ℝ:=iv1390*iv113
theorem iv1392_bound:realBounds iv1392 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1392
  exact realBounds_mul iv1390_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1393:ℝ:=-iv1392
theorem iv1393_bound:realBounds iv1393 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1393
  exact realBounds_neg iv1392_bound (by norm_num) (by norm_num)

noncomputable def iv1394:ℝ:=iv1391+iv1393
theorem iv1394_bound:realBounds iv1394 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv1394
  exact realBounds_add iv1391_bound iv1393_bound (by norm_num) (by norm_num)

noncomputable def iv1395:ℝ:=iv1389*iv113
theorem iv1395_bound:realBounds iv1395 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv1395
  exact realBounds_mul iv1389_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1396:ℝ:=iv1390*iv110
theorem iv1396_bound:realBounds iv1396 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1396
  exact realBounds_mul iv1390_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1397:ℝ:=iv1395+iv1396
theorem iv1397_bound:realBounds iv1397 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv1397
  exact realBounds_add iv1395_bound iv1396_bound (by norm_num) (by norm_num)

noncomputable def iv1398:ℝ:=iv1394*iv215
theorem iv1398_bound:realBounds iv1398 (130157813625241499/250000000000000000:ℝ) (104126250900196567/200000000000000000:ℝ):=by
  unfold iv1398
  exact realBounds_mul iv1394_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1399:ℝ:=iv1397*iv218
theorem iv1399_bound:realBounds iv1399 (3494002707571921/100000000000000000:ℝ) (8735006768932159/250000000000000000:ℝ):=by
  unfold iv1399
  exact realBounds_mul iv1397_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
