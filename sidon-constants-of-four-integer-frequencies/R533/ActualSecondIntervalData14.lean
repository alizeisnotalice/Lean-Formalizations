module
public import R533.ActualSecondIntervalData13

@[expose] public section
namespace R533.Actual
noncomputable def iv1400:ℝ:=-iv1399
theorem iv1400_bound:realBounds iv1400 (-8735006768932159/250000000000000000:ℝ) (-3494002707571921/100000000000000000:ℝ):=by
  unfold iv1400
  exact realBounds_neg iv1399_bound (by norm_num) (by norm_num)

noncomputable def iv1401:ℝ:=iv1398+iv1400
theorem iv1401_bound:realBounds iv1401 (6071140342815467/12500000000000000:ℝ) (3885529819402109/8000000000000000:ℝ):=by
  unfold iv1401
  exact realBounds_add iv1398_bound iv1400_bound (by norm_num) (by norm_num)

noncomputable def iv1402:ℝ:=iv1394*iv218
theorem iv1402_bound:realBounds iv1402 (-852799677402792107/1000000000000000000:ℝ) (-852799677402772507/1000000000000000000:ℝ):=by
  unfold iv1402
  exact realBounds_mul iv1394_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1403:ℝ:=iv1397*iv215
theorem iv1403_bound:realBounds iv1403 (-21330765724648653/1000000000000000000:ℝ) (-21330765724642699/1000000000000000000:ℝ):=by
  unfold iv1403
  exact realBounds_mul iv1397_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1404:ℝ:=iv1402+iv1403
theorem iv1404_bound:realBounds iv1404 (-21853261078186019/25000000000000000:ℝ) (-437065221563707603/500000000000000000:ℝ):=by
  unfold iv1404
  exact realBounds_add iv1402_bound iv1403_bound (by norm_num) (by norm_num)

noncomputable def iv1405:ℝ:=iv1387+iv1401
theorem iv1405_bound:realBounds iv1405 (691971615632631877/500000000000000000:ℝ) (691971615632669431/500000000000000000:ℝ):=by
  unfold iv1405
  exact realBounds_add iv1387_bound iv1401_bound (by norm_num) (by norm_num)

noncomputable def iv1406:ℝ:=iv1388+iv1404
theorem iv1406_bound:realBounds iv1406 (620954645501959627/1000000000000000000:ℝ) (7761933068775433/12500000000000000:ℝ):=by
  unfold iv1406
  exact realBounds_add iv1388_bound iv1404_bound (by norm_num) (by norm_num)

noncomputable def iv1407:ℝ:=iv78*iv131
theorem iv1407_bound:realBounds iv1407 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv1407
  exact realBounds_mul iv78_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1408:ℝ:=iv88*iv134
theorem iv1408_bound:realBounds iv1408 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv1408
  exact realBounds_mul iv88_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1409:ℝ:=-iv1408
theorem iv1409_bound:realBounds iv1409 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv1409
  exact realBounds_neg iv1408_bound (by norm_num) (by norm_num)

noncomputable def iv1410:ℝ:=iv1407+iv1409
theorem iv1410_bound:realBounds iv1410 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv1410
  exact realBounds_add iv1407_bound iv1409_bound (by norm_num) (by norm_num)

noncomputable def iv1411:ℝ:=iv78*iv134
theorem iv1411_bound:realBounds iv1411 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv1411
  exact realBounds_mul iv78_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1412:ℝ:=iv88*iv131
theorem iv1412_bound:realBounds iv1412 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv1412
  exact realBounds_mul iv88_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1413:ℝ:=iv1411+iv1412
theorem iv1413_bound:realBounds iv1413 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv1413
  exact realBounds_add iv1411_bound iv1412_bound (by norm_num) (by norm_num)

noncomputable def iv1414:ℝ:=iv1410*iv152
theorem iv1414_bound:realBounds iv1414 (-282487125421497301/1000000000000000000:ℝ) (-282487125421483691/1000000000000000000:ℝ):=by
  unfold iv1414
  exact realBounds_mul iv1410_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1415:ℝ:=iv1413*iv155
theorem iv1415_bound:realBounds iv1415 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv1415
  exact realBounds_mul iv1413_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1416:ℝ:=-iv1415
theorem iv1416_bound:realBounds iv1416 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv1416
  exact realBounds_neg iv1415_bound (by norm_num) (by norm_num)

noncomputable def iv1417:ℝ:=iv1414+iv1416
theorem iv1417_bound:realBounds iv1417 (-997983356211358417/1000000000000000000:ℝ) (-997983356211323367/1000000000000000000:ℝ):=by
  unfold iv1417
  exact realBounds_add iv1414_bound iv1416_bound (by norm_num) (by norm_num)

noncomputable def iv1418:ℝ:=iv1410*iv155
theorem iv1418_bound:realBounds iv1418 (-418956701805405491/1000000000000000000:ℝ) (-209478350902695293/500000000000000000:ℝ):=by
  unfold iv1418
  exact realBounds_mul iv1410_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1419:ℝ:=iv1413*iv152
theorem iv1419_bound:realBounds iv1419 (241216422382967697/500000000000000000:ℝ) (48243284476595593/100000000000000000:ℝ):=by
  unfold iv1419
  exact realBounds_mul iv1413_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1420:ℝ:=iv1418+iv1419
theorem iv1420_bound:realBounds iv1420 (63476142960529903/1000000000000000000:ℝ) (1983629467517667/31250000000000000:ℝ):=by
  unfold iv1420
  exact realBounds_add iv1418_bound iv1419_bound (by norm_num) (by norm_num)

noncomputable def iv1421:ℝ:=iv1405+iv1417
theorem iv1421_bound:realBounds iv1421 (385959875053905337/1000000000000000000:ℝ) (77191975010803099/200000000000000000:ℝ):=by
  unfold iv1421
  exact realBounds_add iv1405_bound iv1417_bound (by norm_num) (by norm_num)

noncomputable def iv1422:ℝ:=iv1406+iv1420
theorem iv1422_bound:realBounds iv1422 (68443078846248953/100000000000000000:ℝ) (42776924278912499/62500000000000000:ℝ):=by
  unfold iv1422
  exact realBounds_add iv1406_bound iv1420_bound (by norm_num) (by norm_num)

noncomputable def iv1423:ℝ:=iv78*iv110
theorem iv1423_bound:realBounds iv1423 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv1423
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1424:ℝ:=iv98*iv113
theorem iv1424_bound:realBounds iv1424 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv1424
  exact realBounds_mul iv98_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1425:ℝ:=-iv1424
theorem iv1425_bound:realBounds iv1425 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv1425
  exact realBounds_neg iv1424_bound (by norm_num) (by norm_num)

noncomputable def iv1426:ℝ:=iv1423+iv1425
theorem iv1426_bound:realBounds iv1426 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv1426
  exact realBounds_add iv1423_bound iv1425_bound (by norm_num) (by norm_num)

noncomputable def iv1427:ℝ:=iv78*iv113
theorem iv1427_bound:realBounds iv1427 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv1427
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1428:ℝ:=iv98*iv110
theorem iv1428_bound:realBounds iv1428 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv1428
  exact realBounds_mul iv98_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1429:ℝ:=iv1427+iv1428
theorem iv1429_bound:realBounds iv1429 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv1429
  exact realBounds_add iv1427_bound iv1428_bound (by norm_num) (by norm_num)

noncomputable def iv1430:ℝ:=iv1426*iv173
theorem iv1430_bound:realBounds iv1430 (136687263391704689/500000000000000000:ℝ) (273374526783420823/1000000000000000000:ℝ):=by
  unfold iv1430
  exact realBounds_mul iv1426_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1431:ℝ:=iv1429*iv176
theorem iv1431_bound:realBounds iv1431 (726616680509233667/1000000000000000000:ℝ) (726616680509251707/1000000000000000000:ℝ):=by
  unfold iv1431
  exact realBounds_mul iv1429_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1432:ℝ:=-iv1431
theorem iv1432_bound:realBounds iv1432 (-726616680509251707/1000000000000000000:ℝ) (-726616680509233667/1000000000000000000:ℝ):=by
  unfold iv1432
  exact realBounds_neg iv1431_bound (by norm_num) (by norm_num)

noncomputable def iv1433:ℝ:=iv1430+iv1432
theorem iv1433_bound:realBounds iv1433 (-453242153725842329/1000000000000000000:ℝ) (-113310538431453211/250000000000000000:ℝ):=by
  unfold iv1433
  exact realBounds_add iv1430_bound iv1432_bound (by norm_num) (by norm_num)

noncomputable def iv1434:ℝ:=iv1426*iv176
theorem iv1434_bound:realBounds iv1434 (447790458670196001/1000000000000000000:ℝ) (447790458670210557/1000000000000000000:ℝ):=by
  unfold iv1434
  exact realBounds_mul iv1426_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1435:ℝ:=iv1429*iv173
theorem iv1435_bound:realBounds iv1435 (443596971174956563/1000000000000000000:ℝ) (27724810698435733/62500000000000000:ℝ):=by
  unfold iv1435
  exact realBounds_mul iv1429_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1436:ℝ:=iv1434+iv1435
theorem iv1436_bound:realBounds iv1436 (222846857461288141/250000000000000000:ℝ) (178277485969036457/200000000000000000:ℝ):=by
  unfold iv1436
  exact realBounds_add iv1434_bound iv1435_bound (by norm_num) (by norm_num)

noncomputable def iv1437:ℝ:=iv1421+iv1433
theorem iv1437_bound:realBounds iv1437 (-2102571208498031/31250000000000000:ℝ) (-67282278671797349/1000000000000000000:ℝ):=by
  unfold iv1437
  exact realBounds_add iv1421_bound iv1433_bound (by norm_num) (by norm_num)

noncomputable def iv1438:ℝ:=iv1422+iv1436
theorem iv1438_bound:realBounds iv1438 (787909109153821047/500000000000000000:ℝ) (1575818218307782269/1000000000000000000:ℝ):=by
  unfold iv1438
  exact realBounds_add iv1422_bound iv1436_bound (by norm_num) (by norm_num)

noncomputable def iv1439:ℝ:=(-1:ℝ)*iv78
theorem iv1439_bound:realBounds iv1439 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1439
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1440:ℝ:=(-1:ℝ)*iv98
theorem iv1440_bound:realBounds iv1440 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1440
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1441:ℝ:=iv1439*iv117
theorem iv1441_bound:realBounds iv1441 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv1441
  exact realBounds_mul iv1439_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1442:ℝ:=iv1440*iv120
theorem iv1442_bound:realBounds iv1442 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv1442
  exact realBounds_mul iv1440_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1443:ℝ:=-iv1442
theorem iv1443_bound:realBounds iv1443 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv1443
  exact realBounds_neg iv1442_bound (by norm_num) (by norm_num)

noncomputable def iv1444:ℝ:=iv1441+iv1443
theorem iv1444_bound:realBounds iv1444 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv1444
  exact realBounds_add iv1441_bound iv1443_bound (by norm_num) (by norm_num)

noncomputable def iv1445:ℝ:=iv1439*iv120
theorem iv1445_bound:realBounds iv1445 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv1445
  exact realBounds_mul iv1439_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1446:ℝ:=iv1440*iv117
theorem iv1446_bound:realBounds iv1446 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv1446
  exact realBounds_mul iv1440_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1447:ℝ:=iv1445+iv1446
theorem iv1447_bound:realBounds iv1447 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv1447
  exact realBounds_add iv1445_bound iv1446_bound (by norm_num) (by norm_num)

noncomputable def iv1448:ℝ:=iv1444*iv152
theorem iv1448_bound:realBounds iv1448 (282487125421483691/1000000000000000000:ℝ) (282487125421497301/1000000000000000000:ℝ):=by
  unfold iv1448
  exact realBounds_mul iv1444_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1449:ℝ:=iv1447*iv155
theorem iv1449_bound:realBounds iv1449 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv1449
  exact realBounds_mul iv1447_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1450:ℝ:=-iv1449
theorem iv1450_bound:realBounds iv1450 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv1450
  exact realBounds_neg iv1449_bound (by norm_num) (by norm_num)

noncomputable def iv1451:ℝ:=iv1448+iv1450
theorem iv1451_bound:realBounds iv1451 (-17320364214735097/40000000000000000:ℝ) (-3464072842946739/8000000000000000:ℝ):=by
  unfold iv1451
  exact realBounds_add iv1448_bound iv1450_bound (by norm_num) (by norm_num)

noncomputable def iv1452:ℝ:=iv1444*iv155
theorem iv1452_bound:realBounds iv1452 (209478350902695293/500000000000000000:ℝ) (418956701805405491/1000000000000000000:ℝ):=by
  unfold iv1452
  exact realBounds_mul iv1444_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1453:ℝ:=iv1447*iv152
theorem iv1453_bound:realBounds iv1453 (241216422382967697/500000000000000000:ℝ) (48243284476595593/100000000000000000:ℝ):=by
  unfold iv1453
  exact realBounds_mul iv1447_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1454:ℝ:=iv1452+iv1453
theorem iv1454_bound:realBounds iv1454 (45069477328566299/50000000000000000:ℝ) (901389546571361421/1000000000000000000:ℝ):=by
  unfold iv1454
  exact realBounds_add iv1452_bound iv1453_bound (by norm_num) (by norm_num)

noncomputable def iv1455:ℝ:=iv1437+iv1451
theorem iv1455_bound:realBounds iv1455 (-500291384040314417/1000000000000000000:ℝ) (-125072846010034931/250000000000000000:ℝ):=by
  unfold iv1455
  exact realBounds_add iv1437_bound iv1451_bound (by norm_num) (by norm_num)

noncomputable def iv1456:ℝ:=iv1438+iv1454
theorem iv1456_bound:realBounds iv1456 (1238603882439484037/500000000000000000:ℝ) (247720776487914369/100000000000000000:ℝ):=by
  unfold iv1456
  exact realBounds_add iv1438_bound iv1454_bound (by norm_num) (by norm_num)

noncomputable def iv1457:ℝ:=-iv656
theorem iv1457_bound:realBounds iv1457 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1457
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1458:ℝ:=iv1455*iv655
theorem iv1458_bound:realBounds iv1458 (2323859961008032163/500000000000000000:ℝ) (4647719922018066877/1000000000000000000:ℝ):=by
  unfold iv1458
  exact realBounds_mul iv1455_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1459:ℝ:=iv1456*iv1457
theorem iv1459_bound:realBounds iv1459 (-94153/100000000000000000:ℝ) (94153/100000000000000000:ℝ):=by
  unfold iv1459
  exact realBounds_mul iv1456_bound iv1457_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1460:ℝ:=-iv1459
theorem iv1460_bound:realBounds iv1460 (-94153/100000000000000000:ℝ) (94153/100000000000000000:ℝ):=by
  unfold iv1460
  exact realBounds_neg iv1459_bound (by norm_num) (by norm_num)

noncomputable def iv1461:ℝ:=iv1458+iv1460
theorem iv1461_bound:realBounds iv1461 (1161929980503780699/250000000000000000:ℝ) (4647719922019008407/1000000000000000000:ℝ):=by
  unfold iv1461
  exact realBounds_add iv1458_bound iv1460_bound (by norm_num) (by norm_num)

noncomputable def iv1462:ℝ:=iv1455*iv1457
theorem iv1462_bound:realBounds iv1462 (-3803/20000000000000000:ℝ) (3803/20000000000000000:ℝ):=by
  unfold iv1462
  exact realBounds_mul iv1455_bound iv1457_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1463:ℝ:=iv1456*iv655
theorem iv1463_bound:realBounds iv1463 (-23013324328765323499/1000000000000000000:ℝ) (-11506662164380906091/500000000000000000:ℝ):=by
  unfold iv1463
  exact realBounds_mul iv1456_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1464:ℝ:=iv1462+iv1463
theorem iv1464_bound:realBounds iv1464 (-23013324328765513649/1000000000000000000:ℝ) (-1438332770547601377/62500000000000000:ℝ):=by
  unfold iv1464
  exact realBounds_add iv1462_bound iv1463_bound (by norm_num) (by norm_num)

noncomputable def iv1465:ℝ:=iv655*iv655
theorem iv1465_bound:realBounds iv1465 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1465
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1466:ℝ:=iv656*iv656
theorem iv1466_bound:realBounds iv1466 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1466
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1467:ℝ:=iv1465+iv1466
theorem iv1467_bound:realBounds iv1467 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1467
  exact realBounds_add iv1465_bound iv1466_bound (by norm_num) (by norm_num)

noncomputable def iv1468:ℝ:=1/iv1467
theorem iv1468_bound:realBounds iv1468 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1468
  exact realBounds_inv iv1467_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1469:ℝ:=iv1461*iv1468
theorem iv1469_bound:realBounds iv1469 (53852528367530549/1000000000000000000:ℝ) (17232809077627/320000000000000:ℝ):=by
  unfold iv1469
  exact realBounds_mul iv1461_bound iv1468_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1470:ℝ:=iv655*iv655
theorem iv1470_bound:realBounds iv1470 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1470
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1471:ℝ:=iv656*iv656
theorem iv1471_bound:realBounds iv1471 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1471
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1472:ℝ:=iv1470+iv1471
theorem iv1472_bound:realBounds iv1472 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1472
  exact realBounds_add iv1470_bound iv1471_bound (by norm_num) (by norm_num)

noncomputable def iv1473:ℝ:=1/iv1472
theorem iv1473_bound:realBounds iv1473 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1473
  exact realBounds_inv iv1472_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1474:ℝ:=iv1464*iv1473
theorem iv1474_bound:realBounds iv1474 (-53330481270002647/200000000000000000:ℝ) (-53330481269984911/200000000000000000:ℝ):=by
  unfold iv1474
  exact realBounds_mul iv1464_bound iv1473_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1475:ℝ:=iv117*iv215
theorem iv1475_bound:realBounds iv1475 (254986007522918717/1000000000000000000:ℝ) (50997201504585221/200000000000000000:ℝ):=by
  unfold iv1475
  exact realBounds_mul iv117_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1476:ℝ:=iv120*iv218
theorem iv1476_bound:realBounds iv1476 (372169309744903917/500000000000000000:ℝ) (744338619489820533/1000000000000000000:ℝ):=by
  unfold iv1476
  exact realBounds_mul iv120_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1477:ℝ:=-iv1476
theorem iv1477_bound:realBounds iv1477 (-744338619489820533/1000000000000000000:ℝ) (-372169309744903917/500000000000000000:ℝ):=by
  unfold iv1477
  exact realBounds_neg iv1476_bound (by norm_num) (by norm_num)

noncomputable def iv1478:ℝ:=iv1475+iv1477
theorem iv1478_bound:realBounds iv1478 (-61169076495862727/125000000000000000:ℝ) (-489352611966881729/1000000000000000000:ℝ):=by
  unfold iv1478
  exact realBounds_add iv1475_bound iv1477_bound (by norm_num) (by norm_num)

noncomputable def iv1479:ℝ:=iv117*iv218
theorem iv1479_bound:realBounds iv1479 (-417669863416482237/1000000000000000000:ℝ) (-83533972683294809/200000000000000000:ℝ):=by
  unfold iv1479
  exact realBounds_mul iv117_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1480:ℝ:=iv120*iv215
theorem iv1480_bound:realBounds iv1480 (-454416153649035371/1000000000000000000:ℝ) (-227208076824511683/500000000000000000:ℝ):=by
  unfold iv1480
  exact realBounds_mul iv120_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1481:ℝ:=iv1479+iv1480
theorem iv1481_bound:realBounds iv1481 (-109010752133189701/125000000000000000:ℝ) (-872086017065497411/1000000000000000000:ℝ):=by
  unfold iv1481
  exact realBounds_add iv1479_bound iv1480_bound (by norm_num) (by norm_num)

noncomputable def iv1482:ℝ:=(-1:ℝ)*iv131
theorem iv1482_bound:realBounds iv1482 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv1482
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1483:ℝ:=(-1:ℝ)*iv134
theorem iv1483_bound:realBounds iv1483 (1744172034131011/2000000000000000:ℝ) (218021504266377379/250000000000000000:ℝ):=by
  unfold iv1483
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1484:ℝ:=iv1482*iv173
theorem iv1484_bound:realBounds iv1484 (-50997201504585221/200000000000000000:ℝ) (-254986007522918717/1000000000000000000:ℝ):=by
  unfold iv1484
  exact realBounds_mul iv1482_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1485:ℝ:=iv1483*iv176
theorem iv1485_bound:realBounds iv1485 (-744338619489820533/1000000000000000000:ℝ) (-372169309744903917/500000000000000000:ℝ):=by
  unfold iv1485
  exact realBounds_mul iv1483_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1486:ℝ:=-iv1485
theorem iv1486_bound:realBounds iv1486 (372169309744903917/500000000000000000:ℝ) (744338619489820533/1000000000000000000:ℝ):=by
  unfold iv1486
  exact realBounds_neg iv1485_bound (by norm_num) (by norm_num)

noncomputable def iv1487:ℝ:=iv1484+iv1486
theorem iv1487_bound:realBounds iv1487 (489352611966881729/1000000000000000000:ℝ) (61169076495862727/125000000000000000:ℝ):=by
  unfold iv1487
  exact realBounds_add iv1484_bound iv1486_bound (by norm_num) (by norm_num)

noncomputable def iv1488:ℝ:=iv1482*iv176
theorem iv1488_bound:realBounds iv1488 (-417669863416482237/1000000000000000000:ℝ) (-83533972683294809/200000000000000000:ℝ):=by
  unfold iv1488
  exact realBounds_mul iv1482_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1489:ℝ:=iv1483*iv173
theorem iv1489_bound:realBounds iv1489 (-454416153649035371/1000000000000000000:ℝ) (-227208076824511683/500000000000000000:ℝ):=by
  unfold iv1489
  exact realBounds_mul iv1483_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1490:ℝ:=iv1488+iv1489
theorem iv1490_bound:realBounds iv1490 (-109010752133189701/125000000000000000:ℝ) (-872086017065497411/1000000000000000000:ℝ):=by
  unfold iv1490
  exact realBounds_add iv1488_bound iv1489_bound (by norm_num) (by norm_num)

noncomputable def iv1491:ℝ:=iv1478+iv1487
theorem iv1491_bound:realBounds iv1491 (-20087/1000000000000000000:ℝ) (20087/1000000000000000000:ℝ):=by
  unfold iv1491
  exact realBounds_add iv1478_bound iv1487_bound (by norm_num) (by norm_num)

noncomputable def iv1492:ℝ:=iv1481+iv1490
theorem iv1492_bound:realBounds iv1492 (-109010752133189701/62500000000000000:ℝ) (-872086017065497411/500000000000000000:ℝ):=by
  unfold iv1492
  exact realBounds_add iv1481_bound iv1490_bound (by norm_num) (by norm_num)

noncomputable def iv1493:ℝ:=(-1:ℝ)*iv110
theorem iv1493_bound:realBounds iv1493 (-469545976936865857/1000000000000000000:ℝ) (-469545976936859917/1000000000000000000:ℝ):=by
  unfold iv1493
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1494:ℝ:=(-1:ℝ)*iv113
theorem iv1494_bound:realBounds iv1494 (5518175138315659/6250000000000000:ℝ) (88290802213051217/100000000000000000:ℝ):=by
  unfold iv1494
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1495:ℝ:=iv1493*iv215
theorem iv1495_bound:realBounds iv1495 (244665402982827539/1000000000000000000:ℝ) (61166350745708993/250000000000000000:ℝ):=by
  unfold iv1495
  exact realBounds_mul iv1493_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1496:ℝ:=iv1494*iv218
theorem iv1496_bound:realBounds iv1496 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1496
  exact realBounds_mul iv1494_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1497:ℝ:=-iv1496
theorem iv1497_bound:realBounds iv1497 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1497
  exact realBounds_neg iv1496_bound (by norm_num) (by norm_num)

noncomputable def iv1498:ℝ:=iv1495+iv1497
theorem iv1498_bound:realBounds iv1498 (-63613745210232083/125000000000000000:ℝ) (-508909961681833101/1000000000000000000:ℝ):=by
  unfold iv1498
  exact realBounds_add iv1495_bound iv1497_bound (by norm_num) (by norm_num)

noncomputable def iv1499:ℝ:=iv1493*iv218
theorem iv1499_bound:realBounds iv1499 (-80152920106717397/200000000000000000:ℝ) (-400764600533576923/1000000000000000000:ℝ):=by
  unfold iv1499
  exact realBounds_mul iv1493_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
