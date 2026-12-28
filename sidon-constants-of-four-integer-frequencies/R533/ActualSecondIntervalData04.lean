module
public import R533.ActualSecondIntervalData03

@[expose] public section
namespace R533.Actual
noncomputable def iv400:ℝ:=iv384+iv398
theorem iv400_bound:realBounds iv400 (-2570756034403571687/1000000000000000000:ℝ) (-642689008600824203/250000000000000000:ℝ):=by
  unfold iv400
  exact realBounds_add iv384_bound iv398_bound (by norm_num) (by norm_num)

noncomputable def iv401:ℝ:=(-1:ℝ)*iv74
theorem iv401_bound:realBounds iv401 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv401
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv402:ℝ:=(-1:ℝ)*iv93
theorem iv402_bound:realBounds iv402 (103000390587913223/200000000000000000:ℝ) (515001952939568999/1000000000000000000:ℝ):=by
  unfold iv402
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv93_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv403:ℝ:=iv401*iv131
theorem iv403_bound:realBounds iv403 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv403
  exact realBounds_mul iv401_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv404:ℝ:=iv402*iv134
theorem iv404_bound:realBounds iv404 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv404
  exact realBounds_mul iv402_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv405:ℝ:=-iv404
theorem iv405_bound:realBounds iv405 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv405
  exact realBounds_neg iv404_bound (by norm_num) (by norm_num)

noncomputable def iv406:ℝ:=iv403+iv405
theorem iv406_bound:realBounds iv406 (3707290486843023/125000000000000000:ℝ) (29658323894752619/1000000000000000000:ℝ):=by
  unfold iv406
  exact realBounds_add iv403_bound iv405_bound (by norm_num) (by norm_num)

noncomputable def iv407:ℝ:=iv401*iv134
theorem iv407_bound:realBounds iv407 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv407
  exact realBounds_mul iv401_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv408:ℝ:=iv402*iv131
theorem iv408_bound:realBounds iv408 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv408
  exact realBounds_mul iv402_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv409:ℝ:=iv407+iv408
theorem iv409_bound:realBounds iv409 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv409
  exact realBounds_add iv407_bound iv408_bound (by norm_num) (by norm_num)

noncomputable def iv410:ℝ:=iv406*iv152
theorem iv410_bound:realBounds iv410 (-4145144857313943/250000000000000000:ℝ) (-3316115885850097/200000000000000000:ℝ):=by
  unfold iv410
  exact realBounds_mul iv406_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv411:ℝ:=iv409*iv155
theorem iv411_bound:realBounds iv411 (20719177012192163/25000000000000000:ℝ) (414383540243855673/500000000000000000:ℝ):=by
  unfold iv411
  exact realBounds_mul iv409_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv412:ℝ:=-iv411
theorem iv412_bound:realBounds iv412 (-414383540243855673/500000000000000000:ℝ) (-20719177012192163/25000000000000000:ℝ):=by
  unfold iv412
  exact realBounds_neg iv411_bound (by norm_num) (by norm_num)

noncomputable def iv413:ℝ:=iv410+iv412
theorem iv413_bound:realBounds iv413 (-422673829958483559/500000000000000000:ℝ) (-169069531983387401/200000000000000000:ℝ):=by
  unfold iv413
  exact realBounds_add iv410_bound iv412_bound (by norm_num) (by norm_num)

noncomputable def iv414:ℝ:=iv406*iv155
theorem iv414_bound:realBounds iv414 (-24590660056944733/1000000000000000000:ℝ) (-24590660056937203/1000000000000000000:ℝ):=by
  unfold iv414
  exact realBounds_mul iv406_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv415:ℝ:=iv409*iv152
theorem iv415_bound:realBounds iv415 (558807220894323149/1000000000000000000:ℝ) (55880722089434693/100000000000000000:ℝ):=by
  unfold iv415
  exact realBounds_mul iv409_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv416:ℝ:=iv414+iv415
theorem iv416_bound:realBounds iv416 (33388535052336151/62500000000000000:ℝ) (534216560837409727/1000000000000000000:ℝ):=by
  unfold iv416
  exact realBounds_add iv414_bound iv415_bound (by norm_num) (by norm_num)

noncomputable def iv417:ℝ:=iv399+iv413
theorem iv417_bound:realBounds iv417 (-1560604272902409877/500000000000000000:ℝ) (-3121208545804514961/1000000000000000000:ℝ):=by
  unfold iv417
  exact realBounds_add iv399_bound iv413_bound (by norm_num) (by norm_num)

noncomputable def iv418:ℝ:=iv400+iv416
theorem iv418_bound:realBounds iv418 (-2036539473566193271/1000000000000000000:ℝ) (-407307894713177417/200000000000000000:ℝ):=by
  unfold iv418
  exact realBounds_add iv400_bound iv416_bound (by norm_num) (by norm_num)

noncomputable def iv419:ℝ:=(-1:ℝ)*iv78
theorem iv419_bound:realBounds iv419 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv419
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv420:ℝ:=(-1:ℝ)*iv98
theorem iv420_bound:realBounds iv420 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv420
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv421:ℝ:=iv419*iv110
theorem iv421_bound:realBounds iv421 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv421
  exact realBounds_mul iv419_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv422:ℝ:=iv420*iv113
theorem iv422_bound:realBounds iv422 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv422
  exact realBounds_mul iv420_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv423:ℝ:=-iv422
theorem iv423_bound:realBounds iv423 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv423
  exact realBounds_neg iv422_bound (by norm_num) (by norm_num)

noncomputable def iv424:ℝ:=iv421+iv423
theorem iv424_bound:realBounds iv424 (65580333224093569/125000000000000000:ℝ) (524642665792759071/1000000000000000000:ℝ):=by
  unfold iv424
  exact realBounds_add iv421_bound iv423_bound (by norm_num) (by norm_num)

noncomputable def iv425:ℝ:=iv419*iv113
theorem iv425_bound:realBounds iv425 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv425
  exact realBounds_mul iv419_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv426:ℝ:=iv420*iv110
theorem iv426_bound:realBounds iv426 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv426
  exact realBounds_mul iv420_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv427:ℝ:=iv425+iv426
theorem iv427_bound:realBounds iv427 (212830635898280611/250000000000000000:ℝ) (53207658974570811/62500000000000000:ℝ):=by
  unfold iv427
  exact realBounds_add iv425_bound iv426_bound (by norm_num) (by norm_num)

noncomputable def iv428:ℝ:=iv424*iv194
theorem iv428_bound:realBounds iv428 (-18331445969061499/62500000000000000:ℝ) (-146651567752484009/500000000000000000:ℝ):=by
  unfold iv428
  exact realBounds_mul iv424_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv429:ℝ:=iv427*iv197
theorem iv429_bound:realBounds iv429 (141171721926035343/200000000000000000:ℝ) (705858609630200823/1000000000000000000:ℝ):=by
  unfold iv429
  exact realBounds_mul iv427_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv430:ℝ:=-iv429
theorem iv430_bound:realBounds iv430 (-705858609630200823/1000000000000000000:ℝ) (-141171721926035343/200000000000000000:ℝ):=by
  unfold iv430
  exact realBounds_neg iv429_bound (by norm_num) (by norm_num)

noncomputable def iv431:ℝ:=iv428+iv430
theorem iv431_bound:realBounds iv431 (-999161745135184807/1000000000000000000:ℝ) (-999161745135144733/1000000000000000000:ℝ):=by
  unfold iv431
  exact realBounds_add iv428_bound iv430_bound (by norm_num) (by norm_num)

noncomputable def iv432:ℝ:=iv424*iv197
theorem iv432_bound:realBounds iv432 (434997928125030201/1000000000000000000:ℝ) (217498964062524199/500000000000000000:ℝ):=by
  unfold iv432
  exact realBounds_mul iv424_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv433:ℝ:=iv427*iv194
theorem iv433_bound:realBounds iv433 (-118983637646322037/250000000000000000:ℝ) (-59491818823158237/125000000000000000:ℝ):=by
  unfold iv433
  exact realBounds_mul iv427_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv434:ℝ:=iv432+iv433
theorem iv434_bound:realBounds iv434 (-40936622460257947/1000000000000000000:ℝ) (-20468311230108749/500000000000000000:ℝ):=by
  unfold iv434
  exact realBounds_add iv432_bound iv433_bound (by norm_num) (by norm_num)

noncomputable def iv435:ℝ:=iv417+iv431
theorem iv435_bound:realBounds iv435 (-4120370290940004561/1000000000000000000:ℝ) (-2060185145469829847/500000000000000000:ℝ):=by
  unfold iv435
  exact realBounds_add iv417_bound iv431_bound (by norm_num) (by norm_num)

noncomputable def iv436:ℝ:=iv418+iv434
theorem iv436_bound:realBounds iv436 (-1038738048013225609/500000000000000000:ℝ) (-2077476096026104583/1000000000000000000:ℝ):=by
  unfold iv436
  exact realBounds_add iv418_bound iv434_bound (by norm_num) (by norm_num)

noncomputable def iv437:ℝ:=iv78*iv124
theorem iv437_bound:realBounds iv437 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv437
  exact realBounds_mul iv78_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv438:ℝ:=iv98*iv127
theorem iv438_bound:realBounds iv438 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv438
  exact realBounds_mul iv98_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv439:ℝ:=-iv438
theorem iv439_bound:realBounds iv439 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv439
  exact realBounds_neg iv438_bound (by norm_num) (by norm_num)

noncomputable def iv440:ℝ:=iv437+iv439
theorem iv440_bound:realBounds iv440 (999161745135159511/1000000000000000000:ℝ) (99916174513517003/100000000000000000:ℝ):=by
  unfold iv440
  exact realBounds_add iv437_bound iv439_bound (by norm_num) (by norm_num)

noncomputable def iv441:ℝ:=iv78*iv127
theorem iv441_bound:realBounds iv441 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv441
  exact realBounds_mul iv78_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv442:ℝ:=iv98*iv124
theorem iv442_bound:realBounds iv442 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv442
  exact realBounds_mul iv98_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv443:ℝ:=iv441+iv442
theorem iv443_bound:realBounds iv443 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv443
  exact realBounds_add iv441_bound iv442_bound (by norm_num) (by norm_num)

noncomputable def iv444:ℝ:=iv440*iv152
theorem iv444_bound:realBounds iv444 (-111716904412245657/200000000000000000:ℝ) (-279292261030601599/500000000000000000:ℝ):=by
  unfold iv444
  exact realBounds_mul iv440_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv445:ℝ:=iv443*iv155
theorem iv445_bound:realBounds iv445 (-33941856268466667/1000000000000000000:ℝ) (-16970928134228597/500000000000000000:ℝ):=by
  unfold iv445
  exact realBounds_mul iv443_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv446:ℝ:=-iv445
theorem iv446_bound:realBounds iv446 (16970928134228597/500000000000000000:ℝ) (33941856268466667/1000000000000000000:ℝ):=by
  unfold iv446
  exact realBounds_neg iv445_bound (by norm_num) (by norm_num)

noncomputable def iv447:ℝ:=iv444+iv446
theorem iv447_bound:realBounds iv447 (-524642665792771091/1000000000000000000:ℝ) (-524642665792736531/1000000000000000000:ℝ):=by
  unfold iv447
  exact realBounds_add iv444_bound iv446_bound (by norm_num) (by norm_num)

noncomputable def iv448:ℝ:=iv440*iv155
theorem iv448_bound:realBounds iv448 (-828436795811975821/1000000000000000000:ℝ) (-165687359162389811/200000000000000000:ℝ):=by
  unfold iv448
  exact realBounds_mul iv440_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv449:ℝ:=iv443*iv152
theorem iv449_bound:realBounds iv449 (-2288574778116861/100000000000000000:ℝ) (-11442873890580967/500000000000000000:ℝ):=by
  unfold iv449
  exact realBounds_mul iv443_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv450:ℝ:=iv448+iv449
theorem iv450_bound:realBounds iv450 (-851322543593144431/1000000000000000000:ℝ) (-851322543593110989/1000000000000000000:ℝ):=by
  unfold iv450
  exact realBounds_add iv448_bound iv449_bound (by norm_num) (by norm_num)

noncomputable def iv451:ℝ:=iv435+iv447
theorem iv451_bound:realBounds iv451 (-1161253239183193913/250000000000000000:ℝ) (-185800518269295849/40000000000000000:ℝ):=by
  unfold iv451
  exact realBounds_add iv435_bound iv447_bound (by norm_num) (by norm_num)

noncomputable def iv452:ℝ:=iv436+iv450
theorem iv452_bound:realBounds iv452 (-2928798639619595649/1000000000000000000:ℝ) (-732199659904803893/250000000000000000:ℝ):=by
  unfold iv452
  exact realBounds_add iv436_bound iv450_bound (by norm_num) (by norm_num)

noncomputable def iv453:ℝ:=iv74*iv117
theorem iv453_bound:realBounds iv453 (10486691950631877/25000000000000000:ℝ) (419467678025278931/1000000000000000000:ℝ):=by
  unfold iv453
  exact realBounds_mul iv74_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv454:ℝ:=iv84*iv120
theorem iv454_bound:realBounds iv454 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv454
  exact realBounds_mul iv84_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv455:ℝ:=-iv454
theorem iv455_bound:realBounds iv455 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv455
  exact realBounds_neg iv454_bound (by norm_num) (by norm_num)

noncomputable def iv456:ℝ:=iv453+iv455
theorem iv456_bound:realBounds iv456 (-29658323894752619/1000000000000000000:ℝ) (-3707290486843023/125000000000000000:ℝ):=by
  unfold iv456
  exact realBounds_add iv453_bound iv455_bound (by norm_num) (by norm_num)

noncomputable def iv457:ℝ:=iv74*iv120
theorem iv457_bound:realBounds iv457 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv457
  exact realBounds_mul iv74_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv458:ℝ:=iv84*iv117
theorem iv458_bound:realBounds iv458 (-252017550839029269/1000000000000000000:ℝ) (-63004387709756513/250000000000000000:ℝ):=by
  unfold iv458
  exact realBounds_mul iv84_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv459:ℝ:=iv457+iv458
theorem iv459_bound:realBounds iv459 (-499780047576872151/500000000000000000:ℝ) (-249890023788434033/250000000000000000:ℝ):=by
  unfold iv459
  exact realBounds_add iv457_bound iv458_bound (by norm_num) (by norm_num)

noncomputable def iv460:ℝ:=iv456*iv215
theorem iv460_bound:realBounds iv460 (15454004770396693/1000000000000000000:ℝ) (7727002385200713/500000000000000000:ℝ):=by
  unfold iv460
  exact realBounds_mul iv456_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv461:ℝ:=iv459*iv218
theorem iv461_bound:realBounds iv461 (-853139675174912153/1000000000000000000:ℝ) (-426569837587447277/500000000000000000:ℝ):=by
  unfold iv461
  exact realBounds_mul iv459_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv462:ℝ:=-iv461
theorem iv462_bound:realBounds iv462 (426569837587447277/500000000000000000:ℝ) (853139675174912153/1000000000000000000:ℝ):=by
  unfold iv462
  exact realBounds_neg iv461_bound (by norm_num) (by norm_num)

noncomputable def iv463:ℝ:=iv460+iv462
theorem iv463_bound:realBounds iv463 (868593679945291247/1000000000000000000:ℝ) (868593679945313579/1000000000000000000:ℝ):=by
  unfold iv463
  exact realBounds_add iv460_bound iv462_bound (by norm_num) (by norm_num)

noncomputable def iv464:ℝ:=iv456*iv218
theorem iv464_bound:realBounds iv464 (-1265691424481573/50000000000000000:ℝ) (-3164228561202993/125000000000000000:ℝ):=by
  unfold iv464
  exact realBounds_mul iv456_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv465:ℝ:=iv459*iv215
theorem iv465_bound:realBounds iv465 (52083882196530479/100000000000000000:ℝ) (520838821965320409/1000000000000000000:ℝ):=by
  unfold iv465
  exact realBounds_mul iv459_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv466:ℝ:=iv464+iv465
theorem iv466_bound:realBounds iv466 (49552499347567333/100000000000000000:ℝ) (99104998695139293/200000000000000000:ℝ):=by
  unfold iv466
  exact realBounds_add iv464_bound iv465_bound (by norm_num) (by norm_num)

noncomputable def iv467:ℝ:=iv451+iv463
theorem iv467_bound:realBounds iv467 (-755283855357496881/200000000000000000:ℝ) (-1888209638393541323/500000000000000000:ℝ):=by
  unfold iv467
  exact realBounds_add iv451_bound iv463_bound (by norm_num) (by norm_num)

noncomputable def iv468:ℝ:=iv452+iv466
theorem iv468_bound:realBounds iv468 (-2433273646143922319/1000000000000000000:ℝ) (-2433273646143519107/1000000000000000000:ℝ):=by
  unfold iv468
  exact realBounds_add iv452_bound iv466_bound (by norm_num) (by norm_num)

noncomputable def iv469:ℝ:=(-1:ℝ)*iv74
theorem iv469_bound:realBounds iv469 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv469
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv470:ℝ:=(-1:ℝ)*iv84
theorem iv470_bound:realBounds iv470 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv470
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv471:ℝ:=iv469*iv131
theorem iv471_bound:realBounds iv471 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv471
  exact realBounds_mul iv469_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv472:ℝ:=iv470*iv134
theorem iv472_bound:realBounds iv472 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv472
  exact realBounds_mul iv470_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv473:ℝ:=-iv472
theorem iv473_bound:realBounds iv473 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv473
  exact realBounds_neg iv472_bound (by norm_num) (by norm_num)

noncomputable def iv474:ℝ:=iv471+iv473
theorem iv474_bound:realBounds iv474 (-86859367994530663/100000000000000000:ℝ) (-173718735989059639/200000000000000000:ℝ):=by
  unfold iv474
  exact realBounds_add iv471_bound iv473_bound (by norm_num) (by norm_num)

noncomputable def iv475:ℝ:=iv469*iv134
theorem iv475_bound:realBounds iv475 (-747542544314715033/1000000000000000000:ℝ) (-2336070450983469/3125000000000000:ℝ):=by
  unfold iv475
  exact realBounds_mul iv469_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv476:ℝ:=iv470*iv131
theorem iv476_bound:realBounds iv476 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv476
  exact realBounds_mul iv470_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv477:ℝ:=iv475+iv476
theorem iv477_bound:realBounds iv477 (-495524993475688981/1000000000000000000:ℝ) (-495524993475680811/1000000000000000000:ℝ):=by
  unfold iv477
  exact realBounds_add iv475_bound iv476_bound (by norm_num) (by norm_num)

noncomputable def iv478:ℝ:=iv474*iv173
theorem iv478_bound:realBounds iv478 (113149102095666813/250000000000000000:ℝ) (452596408382681521/1000000000000000000:ℝ):=by
  unfold iv478
  exact realBounds_mul iv474_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv479:ℝ:=iv477*iv176
theorem iv479_bound:realBounds iv479 (422938084487919863/1000000000000000000:ℝ) (84587616897586421/200000000000000000:ℝ):=by
  unfold iv479
  exact realBounds_mul iv477_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv480:ℝ:=-iv479
theorem iv480_bound:realBounds iv480 (-84587616897586421/200000000000000000:ℝ) (-422938084487919863/1000000000000000000:ℝ):=by
  unfold iv480
  exact realBounds_neg iv479_bound (by norm_num) (by norm_num)

noncomputable def iv481:ℝ:=iv478+iv480
theorem iv481_bound:realBounds iv481 (29658323894735147/1000000000000000000:ℝ) (14829161947380829/500000000000000000:ℝ):=by
  unfold iv481
  exact realBounds_add iv478_bound iv480_bound (by norm_num) (by norm_num)

noncomputable def iv482:ℝ:=iv474*iv176
theorem iv482_bound:realBounds iv482 (46334866055097251/62500000000000000:ℝ) (741357856881572449/1000000000000000000:ℝ):=by
  unfold iv482
  exact realBounds_mul iv474_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv483:ℝ:=iv477*iv173
theorem iv483_bound:realBounds iv483 (258202238272171041/1000000000000000000:ℝ) (64550559568045233/250000000000000000:ℝ):=by
  unfold iv483
  exact realBounds_mul iv477_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv484:ℝ:=iv482+iv483
theorem iv484_bound:realBounds iv484 (999560095153727057/1000000000000000000:ℝ) (999560095153753381/1000000000000000000:ℝ):=by
  unfold iv484
  exact realBounds_add iv482_bound iv483_bound (by norm_num) (by norm_num)

noncomputable def iv485:ℝ:=iv467+iv481
theorem iv485_bound:realBounds iv485 (-1873380476446374629/500000000000000000:ℝ) (-936690238223080247/250000000000000000:ℝ):=by
  unfold iv485
  exact realBounds_add iv467_bound iv481_bound (by norm_num) (by norm_num)

noncomputable def iv486:ℝ:=iv468+iv484
theorem iv486_bound:realBounds iv486 (-716856775495097631/500000000000000000:ℝ) (-716856775494882863/500000000000000000:ℝ):=by
  unfold iv486
  exact realBounds_add iv468_bound iv484_bound (by norm_num) (by norm_num)

noncomputable def iv487:ℝ:=(-1:ℝ)*iv78
theorem iv487_bound:realBounds iv487 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv487
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv488:ℝ:=(-1:ℝ)*iv88
theorem iv488_bound:realBounds iv488 (-431473146900084259/500000000000000000:ℝ) (-862946293800167503/1000000000000000000:ℝ):=by
  unfold iv488
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv88_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv489:ℝ:=iv487*iv110
theorem iv489_bound:realBounds iv489 (-237259539671207387/1000000000000000000:ℝ) (-59314884917800893/250000000000000000:ℝ):=by
  unfold iv489
  exact realBounds_mul iv487_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv490:ℝ:=iv488*iv113
theorem iv490_bound:realBounds iv490 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv490
  exact realBounds_mul iv488_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv491:ℝ:=-iv490
theorem iv491_bound:realBounds iv491 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv491
  exact realBounds_neg iv490_bound (by norm_num) (by norm_num)

noncomputable def iv492:ℝ:=iv489+iv491
theorem iv492_bound:realBounds iv492 (-99916174513517003/100000000000000000:ℝ) (-999161745135159511/1000000000000000000:ℝ):=by
  unfold iv492
  exact realBounds_add iv489_bound iv491_bound (by norm_num) (by norm_num)

noncomputable def iv493:ℝ:=iv487*iv113
theorem iv493_bound:realBounds iv493 (111532395756670063/250000000000000000:ℝ) (446129583026685181/1000000000000000000:ℝ):=by
  unfold iv493
  exact realBounds_mul iv487_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv494:ℝ:=iv488*iv110
theorem iv494_bound:realBounds iv494 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv494
  exact realBounds_mul iv488_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv495:ℝ:=iv493+iv494
theorem iv495_bound:realBounds iv495 (40936622460232457/1000000000000000000:ℝ) (40936622460242989/1000000000000000000:ℝ):=by
  unfold iv495
  exact realBounds_add iv493_bound iv494_bound (by norm_num) (by norm_num)

noncomputable def iv496:ℝ:=iv492*iv215
theorem iv496_bound:realBounds iv496 (130157813625241499/250000000000000000:ℝ) (104126250900196567/200000000000000000:ℝ):=by
  unfold iv496
  exact realBounds_mul iv492_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv497:ℝ:=iv495*iv218
theorem iv497_bound:realBounds iv497 (3494002707571921/100000000000000000:ℝ) (8735006768932159/250000000000000000:ℝ):=by
  unfold iv497
  exact realBounds_mul iv495_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv498:ℝ:=-iv497
theorem iv498_bound:realBounds iv498 (-8735006768932159/250000000000000000:ℝ) (-3494002707571921/100000000000000000:ℝ):=by
  unfold iv498
  exact realBounds_neg iv497_bound (by norm_num) (by norm_num)

noncomputable def iv499:ℝ:=iv496+iv498
theorem iv499_bound:realBounds iv499 (6071140342815467/12500000000000000:ℝ) (3885529819402109/8000000000000000:ℝ):=by
  unfold iv499
  exact realBounds_add iv496_bound iv498_bound (by norm_num) (by norm_num)

end R533.Actual
