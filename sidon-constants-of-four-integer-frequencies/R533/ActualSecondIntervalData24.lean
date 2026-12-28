module
public import R533.ActualSecondIntervalData23

@[expose] public section
namespace R533.Actual
noncomputable def iv2400:ℝ:=iv2349*iv2096
theorem iv2400_bound:realBounds iv2400 (-37622383182348159/200000000000000000:ℝ) (-47027978977807289/250000000000000000:ℝ):=by
  unfold iv2400
  exact realBounds_mul iv2349_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2401:ℝ:=iv2399+iv2400
theorem iv2401_bound:realBounds iv2401 (-2672795536639163/500000000000000000:ℝ) (-5345591072314887/1000000000000000000:ℝ):=by
  unfold iv2401
  exact realBounds_add iv2399_bound iv2400_bound (by norm_num) (by norm_num)

noncomputable def iv2402:ℝ:=iv2367*iv2100
theorem iv2402_bound:realBounds iv2402 (9426027579169553/1000000000000000000:ℝ) (9426027579232317/1000000000000000000:ℝ):=by
  unfold iv2402
  exact realBounds_mul iv2367_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2403:ℝ:=iv2401+iv2402
theorem iv2403_bound:realBounds iv2403 (4080436505891227/1000000000000000000:ℝ) (408043650691743/100000000000000000:ℝ):=by
  unfold iv2403
  exact realBounds_add iv2401_bound iv2402_bound (by norm_num) (by norm_num)

noncomputable def iv2404:ℝ:=iv2385*iv2104
theorem iv2404_bound:realBounds iv2404 (-2001130715481011/500000000000000000:ℝ) (-2001130715475417/500000000000000000:ℝ):=by
  unfold iv2404
  exact realBounds_mul iv2385_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2405:ℝ:=iv2403+iv2404
theorem iv2405_bound:realBounds iv2405 (15635014985841/200000000000000000:ℝ) (19543768991649/250000000000000000:ℝ):=by
  unfold iv2405
  exact realBounds_add iv2403_bound iv2404_bound (by norm_num) (by norm_num)

noncomputable def iv2406:ℝ:=iv2331*iv2094
theorem iv2406_bound:realBounds iv2406 (2622853642397463/15625000000000000:ℝ) (167862633113852591/1000000000000000000:ℝ):=by
  unfold iv2406
  exact realBounds_mul iv2331_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2407:ℝ:=iv2349*iv2098
theorem iv2407_bound:realBounds iv2407 (-32613830622469/8000000000000000:ℝ) (-815345765559507/200000000000000000:ℝ):=by
  unfold iv2407
  exact realBounds_mul iv2349_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2408:ℝ:=iv2406+iv2407
theorem iv2408_bound:realBounds iv2408 (163785904285629007/1000000000000000000:ℝ) (10236619017878441/62500000000000000:ℝ):=by
  unfold iv2408
  exact realBounds_add iv2406_bound iv2407_bound (by norm_num) (by norm_num)

noncomputable def iv2409:ℝ:=iv2367*iv2102
theorem iv2409_bound:realBounds iv2409 (-8880720198615571/500000000000000000:ℝ) (-4440360099278219/250000000000000000:ℝ):=by
  unfold iv2409
  exact realBounds_mul iv2367_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2410:ℝ:=iv2408+iv2409
theorem iv2410_bound:realBounds iv2410 (29204892777679573/200000000000000000:ℝ) (7301223194447109/50000000000000000:ℝ):=by
  unfold iv2410
  exact realBounds_add iv2408_bound iv2409_bound (by norm_num) (by norm_num)

noncomputable def iv2411:ℝ:=iv2385*iv2106
theorem iv2411_bound:realBounds iv2411 (-146749585801940793/1000000000000000000:ℝ) (-146749585801530607/1000000000000000000:ℝ):=by
  unfold iv2411
  exact realBounds_mul iv2385_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2412:ℝ:=iv2410+iv2411
theorem iv2412_bound:realBounds iv2412 (-45320119596433/62500000000000000:ℝ) (-725121912588427/1000000000000000000:ℝ):=by
  unfold iv2412
  exact realBounds_add iv2410_bound iv2411_bound (by norm_num) (by norm_num)

noncomputable def ivRB1Re0:ℝ:=iv2405
theorem ivRB1Re0_bound:realBounds ivRB1Re0 (15635014985841/200000000000000000:ℝ) (19543768991649/250000000000000000:ℝ):=iv2405_bound

noncomputable def ivRB1Re1:ℝ:=iv2412
theorem ivRB1Re1_bound:realBounds ivRB1Re1 (-45320119596433/62500000000000000:ℝ) (-725121912588427/1000000000000000000:ℝ):=iv2412_bound

noncomputable def iv2415:ℝ:=iv2405*iv2405
theorem iv2415_bound:realBounds iv2415 (305567117/50000000000000000:ℝ) (6111342503/1000000000000000000:ℝ):=by
  unfold iv2415
  exact realBounds_mul iv2405_bound iv2405_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2416:ℝ:=iv2412*iv2412
theorem iv2416_bound:realBounds iv2416 (105160357623/200000000000000000:ℝ) (525801789501/1000000000000000000:ℝ):=by
  unfold iv2416
  exact realBounds_mul iv2412_bound iv2412_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2417:ℝ:=iv2415+iv2416
theorem iv2417_bound:realBounds iv2417 (106382626091/200000000000000000:ℝ) (132978283001/250000000000000000:ℝ):=by
  unfold iv2417
  exact realBounds_add iv2415_bound iv2416_bound (by norm_num) (by norm_num)

noncomputable def iv2418:ℝ:=iv2417*(10000:ℝ)
theorem iv2418_bound:realBounds iv2418 (106382626091/20000000000000:ℝ) (132978283001/25000000000000:ℝ):=by
  unfold iv2418
  exact realBounds_mul iv2417_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB1Re_norm_bound_raw:iv2418 < (1:ℝ):=realBounds_lt iv2418_bound (by norm_num)

noncomputable def iv2420:ℝ:=iv2336*iv2092
theorem iv2420_bound:realBounds iv2420 (3937600430755743/125000000000000000:ℝ) (15750401723118347/500000000000000000:ℝ):=by
  unfold iv2420
  exact realBounds_mul iv2336_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2421:ℝ:=iv2354*iv2096
theorem iv2421_bound:realBounds iv2421 (90681974273291331/1000000000000000000:ℝ) (90681974273642297/1000000000000000000:ℝ):=by
  unfold iv2421
  exact realBounds_mul iv2354_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2422:ℝ:=iv2420+iv2421
theorem iv2422_bound:realBounds iv2422 (4887311108773491/40000000000000000:ℝ) (122182777719878991/1000000000000000000:ℝ):=by
  unfold iv2422
  exact realBounds_add iv2420_bound iv2421_bound (by norm_num) (by norm_num)

noncomputable def iv2423:ℝ:=iv2372*iv2100
theorem iv2423_bound:realBounds iv2423 (6723223810419961/125000000000000000:ℝ) (53785790483496737/1000000000000000000:ℝ):=by
  unfold iv2423
  exact realBounds_mul iv2372_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2424:ℝ:=iv2422+iv2423
theorem iv2424_bound:realBounds iv2424 (175968568202696963/1000000000000000000:ℝ) (10998035512710983/62500000000000000:ℝ):=by
  unfold iv2424
  exact realBounds_add iv2422_bound iv2423_bound (by norm_num) (by norm_num)

noncomputable def iv2425:ℝ:=iv2390*iv2104
theorem iv2425_bound:realBounds iv2425 (-672655725245743/250000000000000000:ℝ) (-1345311450487067/500000000000000000:ℝ):=by
  unfold iv2425
  exact realBounds_mul iv2390_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2426:ℝ:=iv2424+iv2425
theorem iv2426_bound:realBounds iv2426 (173277945301713991/1000000000000000000:ℝ) (86638972651200797/500000000000000000:ℝ):=by
  unfold iv2426
  exact realBounds_add iv2424_bound iv2425_bound (by norm_num) (by norm_num)

noncomputable def iv2427:ℝ:=iv2336*iv2094
theorem iv2427_bound:realBounds iv2427 (226031784383511/7812500000000000:ℝ) (28932068401264603/1000000000000000000:ℝ):=by
  unfold iv2427
  exact realBounds_mul iv2336_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2428:ℝ:=iv2354*iv2098
theorem iv2428_bound:realBounds iv2428 (1965244024498573/1000000000000000000:ℝ) (98262201225309/50000000000000000:ℝ):=by
  unfold iv2428
  exact realBounds_mul iv2354_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2429:ℝ:=iv2427+iv2428
theorem iv2429_bound:realBounds iv2429 (30897312425587981/1000000000000000000:ℝ) (30897312425770783/1000000000000000000:ℝ):=by
  unfold iv2429
  exact realBounds_add iv2427_bound iv2428_bound (by norm_num) (by norm_num)

noncomputable def iv2430:ℝ:=iv2372*iv2102
theorem iv2430_bound:realBounds iv2430 (-25337107913713339/250000000000000000:ℝ) (-20269686330919023/200000000000000000:ℝ):=by
  unfold iv2430
  exact realBounds_mul iv2372_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2431:ℝ:=iv2429+iv2430
theorem iv2431_bound:realBounds iv2431 (-563608953834123/8000000000000000:ℝ) (-17612779807206083/250000000000000000:ℝ):=by
  unfold iv2431
  exact realBounds_add iv2429_bound iv2430_bound (by norm_num) (by norm_num)

noncomputable def iv2432:ℝ:=iv2390*iv2106
theorem iv2432_bound:realBounds iv2432 (-24664043259010569/250000000000000000:ℝ) (-49328086517859141/500000000000000000:ℝ):=by
  unfold iv2432
  exact realBounds_mul iv2390_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2433:ℝ:=iv2431+iv2432
theorem iv2433_bound:realBounds iv2433 (-169107292265307651/1000000000000000000:ℝ) (-84553646132271307/500000000000000000:ℝ):=by
  unfold iv2433
  exact realBounds_add iv2431_bound iv2432_bound (by norm_num) (by norm_num)

noncomputable def ivRB1Im0:ℝ:=iv2426
theorem ivRB1Im0_bound:realBounds ivRB1Im0 (173277945301713991/1000000000000000000:ℝ) (86638972651200797/500000000000000000:ℝ):=iv2426_bound

noncomputable def ivRB1Im1:ℝ:=iv2433
theorem ivRB1Im1_bound:realBounds ivRB1Im1 (-169107292265307651/1000000000000000000:ℝ) (-84553646132271307/500000000000000000:ℝ):=iv2433_bound

noncomputable def iv2436:ℝ:=iv2426*iv2426
theorem iv2436_bound:realBounds iv2436 (6005049265596757/200000000000000000:ℝ) (30025246328222079/1000000000000000000:ℝ):=by
  unfold iv2436
  exact realBounds_mul iv2426_bound iv2426_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2437:ℝ:=iv2433*iv2433
theorem iv2437_bound:realBounds iv2437 (14298638148522717/500000000000000000:ℝ) (28597276297304181/1000000000000000000:ℝ):=by
  unfold iv2437
  exact realBounds_mul iv2433_bound iv2433_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2438:ℝ:=iv2436+iv2437
theorem iv2438_bound:realBounds iv2438 (58622522625029219/1000000000000000000:ℝ) (2931126131276313/50000000000000000:ℝ):=by
  unfold iv2438
  exact realBounds_add iv2436_bound iv2437_bound (by norm_num) (by norm_num)

noncomputable def iv2439:ℝ:=iv2438*(10000:ℝ)
theorem iv2439_bound:realBounds iv2439 (58622522625029219/100000000000000:ℝ) (2931126131276313/5000000000000:ℝ):=by
  unfold iv2439
  exact realBounds_mul iv2438_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB1Im_norm_bound_raw:iv2439 < (3969:ℝ):=realBounds_lt iv2439_bound (by norm_num)

noncomputable def iv2441:ℝ:=iv2331*iv2331
theorem iv2441_bound:realBounds iv2441 (307645466806888903/500000000000000000:ℝ) (153822733404204953/250000000000000000:ℝ):=by
  unfold iv2441
  exact realBounds_mul iv2331_bound iv2331_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2442:ℝ:=iv2336*iv2336
theorem iv2442_bound:realBounds iv2442 (18278115598858333/1000000000000000000:ℝ) (3655623119815939/200000000000000000:ℝ):=by
  unfold iv2442
  exact realBounds_mul iv2336_bound iv2336_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2443:ℝ:=iv2441+iv2442
theorem iv2443_bound:realBounds iv2443 (633569049212636139/1000000000000000000:ℝ) (633569049215899507/1000000000000000000:ℝ):=by
  unfold iv2443
  exact realBounds_add iv2441_bound iv2442_bound (by norm_num) (by norm_num)

noncomputable def iv2444:ℝ:=Real.sqrt iv2443
theorem iv2444_bound:realBounds iv2444 (198992626938260601/250000000000000000:ℝ) (159194101551018467/200000000000000000:ℝ):=by
  unfold iv2444
  exact realBounds_sqrt iv2443_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2445:ℝ:=iv2092*iv2092
theorem iv2445_bound:realBounds iv2445 (54289/1000000:ℝ) (54289/1000000:ℝ):=by
  unfold iv2445
  exact realBounds_mul iv2092_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2446:ℝ:=iv2094*iv2094
theorem iv2446_bound:realBounds iv2446 (11449/250000:ℝ) (11449/250000:ℝ):=by
  unfold iv2446
  exact realBounds_mul iv2094_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2447:ℝ:=iv2445+iv2446
theorem iv2447_bound:realBounds iv2447 (20017/200000:ℝ) (20017/200000:ℝ):=by
  unfold iv2447
  exact realBounds_add iv2445_bound iv2446_bound (by norm_num) (by norm_num)

noncomputable def iv2448:ℝ:=iv2444*iv2447
theorem iv2448_bound:realBounds iv2448 (79664708268463249/1000000000000000000:ℝ) (79664708268668417/1000000000000000000:ℝ):=by
  unfold iv2448
  exact realBounds_mul iv2444_bound iv2447_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2449:ℝ:=iv2349*iv2349
theorem iv2449_bound:realBounds iv2449 (67835583409777433/200000000000000000:ℝ) (1695889585253661/5000000000000000:ℝ):=by
  unfold iv2449
  exact realBounds_mul iv2349_bound iv2349_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2450:ℝ:=iv2354*iv2354
theorem iv2450_bound:realBounds iv2450 (15764016636030003/200000000000000000:ℝ) (1231563799699377/15625000000000000:ℝ):=by
  unfold iv2450
  exact realBounds_mul iv2354_bound iv2354_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2451:ℝ:=iv2449+iv2450
theorem iv2451_bound:realBounds iv2451 (20899900011451859/50000000000000000:ℝ) (52249750028936541/125000000000000000:ℝ):=by
  unfold iv2451
  exact realBounds_add iv2449_bound iv2450_bound (by norm_num) (by norm_num)

noncomputable def iv2452:ℝ:=Real.sqrt iv2451
theorem iv2452_bound:realBounds iv2452 (646527648464500843/1000000000000000000:ℝ) (646527648466399563/1000000000000000000:ℝ):=by
  unfold iv2452
  exact realBounds_sqrt iv2451_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2453:ℝ:=iv2096*iv2096
theorem iv2453_bound:realBounds iv2453 (104329/1000000:ℝ) (104329/1000000:ℝ):=by
  unfold iv2453
  exact realBounds_mul iv2096_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2454:ℝ:=iv2098*iv2098
theorem iv2454_bound:realBounds iv2454 (49/1000000:ℝ) (49/1000000:ℝ):=by
  unfold iv2454
  exact realBounds_mul iv2098_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2455:ℝ:=iv2453+iv2454
theorem iv2455_bound:realBounds iv2455 (52189/500000:ℝ) (52189/500000:ℝ):=by
  unfold iv2455
  exact realBounds_add iv2453_bound iv2454_bound (by norm_num) (by norm_num)

noncomputable def iv2456:ℝ:=iv2452*iv2455
theorem iv2456_bound:realBounds iv2456 (16870815722856917/250000000000000000:ℝ) (33741631445812927/500000000000000000:ℝ):=by
  unfold iv2456
  exact realBounds_mul iv2452_bound iv2455_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2457:ℝ:=iv2448+iv2456
theorem iv2457_bound:realBounds iv2457 (147147971159890917/1000000000000000000:ℝ) (147147971160294271/1000000000000000000:ℝ):=by
  unfold iv2457
  exact realBounds_add iv2448_bound iv2456_bound (by norm_num) (by norm_num)

noncomputable def iv2458:ℝ:=iv2367*iv2367
theorem iv2458_bound:realBounds iv2458 (758571784059021/125000000000000000:ℝ) (1213714854510597/200000000000000000:ℝ):=by
  unfold iv2458
  exact realBounds_mul iv2367_bound iv2367_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2459:ℝ:=iv2372*iv2372
theorem iv2459_bound:realBounds iv2459 (98794865716818033/500000000000000000:ℝ) (197589731434642999/1000000000000000000:ℝ):=by
  unfold iv2459
  exact realBounds_mul iv2372_bound iv2372_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2460:ℝ:=iv2458+iv2459
theorem iv2460_bound:realBounds iv2460 (101829152853054117/500000000000000000:ℝ) (12728644106699749/62500000000000000:ℝ):=by
  unfold iv2460
  exact realBounds_add iv2458_bound iv2459_bound (by norm_num) (by norm_num)

noncomputable def iv2461:ℝ:=Real.sqrt iv2460
theorem iv2461_bound:realBounds iv2461 (225642585578447621/500000000000000000:ℝ) (451285171158100413/1000000000000000000:ℝ):=by
  unfold iv2461
  exact realBounds_sqrt iv2460_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2462:ℝ:=iv2100*iv2100
theorem iv2462_bound:realBounds iv2462 (14641/1000000:ℝ) (14641/1000000:ℝ):=by
  unfold iv2462
  exact realBounds_mul iv2100_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2463:ℝ:=iv2102*iv2102
theorem iv2463_bound:realBounds iv2463 (3249/62500:ℝ) (3249/62500:ℝ):=by
  unfold iv2463
  exact realBounds_mul iv2102_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2464:ℝ:=iv2462+iv2463
theorem iv2464_bound:realBounds iv2464 (533/8000:ℝ) (533/8000:ℝ):=by
  unfold iv2464
  exact realBounds_add iv2462_bound iv2463_bound (by norm_num) (by norm_num)

noncomputable def iv2465:ℝ:=iv2461*iv2464
theorem iv2465_bound:realBounds iv2465 (6013374905665629/200000000000000000:ℝ) (30066874528408441/1000000000000000000:ℝ):=by
  unfold iv2465
  exact realBounds_mul iv2461_bound iv2464_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2466:ℝ:=iv2457+iv2465
theorem iv2466_bound:realBounds iv2466 (88607422844109531/500000000000000000:ℝ) (22151855711087839/125000000000000000:ℝ):=by
  unfold iv2466
  exact realBounds_add iv2457_bound iv2465_bound (by norm_num) (by norm_num)

noncomputable def iv2467:ℝ:=iv2385*iv2385
theorem iv2467_bound:realBounds iv2467 (197754278539217573/1000000000000000000:ℝ) (197754278540323073/1000000000000000000:ℝ):=by
  unfold iv2467
  exact realBounds_mul iv2385_bound iv2385_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2468:ℝ:=iv2390*iv2390
theorem iv2468_bound:realBounds iv2468 (89375945620326787/1000000000000000000:ℝ) (4468797281045691/50000000000000000:ℝ):=by
  unfold iv2468
  exact realBounds_mul iv2390_bound iv2390_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2469:ℝ:=iv2467+iv2468
theorem iv2469_bound:realBounds iv2469 (7178255603988609/25000000000000000:ℝ) (287130224161236893/1000000000000000000:ℝ):=by
  unfold iv2469
  exact realBounds_add iv2467_bound iv2468_bound (by norm_num) (by norm_num)

noncomputable def iv2470:ℝ:=Real.sqrt iv2469
theorem iv2470_bound:realBounds iv2470 (535845336043474731/1000000000000000000:ℝ) (535845336045054043/1000000000000000000:ℝ):=by
  unfold iv2470
  exact realBounds_sqrt iv2469_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2471:ℝ:=iv2104*iv2104
theorem iv2471_bound:realBounds iv2471 (81/1000000:ℝ) (81/1000000:ℝ):=by
  unfold iv2471
  exact realBounds_mul iv2104_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2472:ℝ:=iv2106*iv2106
theorem iv2472_bound:realBounds iv2472 (1089/10000:ℝ) (1089/10000:ℝ):=by
  unfold iv2472
  exact realBounds_mul iv2106_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2473:ℝ:=iv2471+iv2472
theorem iv2473_bound:realBounds iv2473 (108981/1000000:ℝ) (108981/1000000:ℝ):=by
  unfold iv2473
  exact realBounds_add iv2471_bound iv2472_bound (by norm_num) (by norm_num)

noncomputable def iv2474:ℝ:=iv2470*iv2473
theorem iv2474_bound:realBounds iv2474 (58396960567353919/1000000000000000000:ℝ) (11679392113505207/200000000000000000:ℝ):=by
  unfold iv2474
  exact realBounds_mul iv2470_bound iv2473_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2475:ℝ:=iv2466+iv2474
theorem iv2475_bound:realBounds iv2475 (235611806255572981/1000000000000000000:ℝ) (235611806256228747/1000000000000000000:ℝ):=by
  unfold iv2475
  exact realBounds_add iv2466_bound iv2474_bound (by norm_num) (by norm_num)

noncomputable def iv2476:ℝ:=iv2475*(100:ℝ)
theorem iv2476_bound:realBounds iv2476 (235611806255572981/10000000000000000:ℝ) (235611806256228747/10000000000000000:ℝ):=by
  unfold iv2476
  exact realBounds_mul iv2475_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivRQuad1:ℝ:=iv2476
theorem ivRQuad1_bound:realBounds ivRQuad1 (235611806255572981/10000000000000000:ℝ) (235611806256228747/10000000000000000:ℝ):=iv2476_bound

theorem ivRQuad1_bound_raw:iv2476 < (54:ℝ):=realBounds_lt iv2476_bound (by norm_num)

noncomputable def iv2479:ℝ:=iv1623*(-1:ℝ)
theorem iv2479_bound:realBounds iv2479 (-14851103165729369/250000000000000000:ℝ) (-59404412662868421/1000000000000000000:ℝ):=by
  unfold iv2479
  exact realBounds_mul iv1623_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2480:ℝ:=iv1628*(-1:ℝ)
theorem iv2480_bound:realBounds iv2480 (128705818590088701/500000000000000000:ℝ) (257411637180258899/1000000000000000000:ℝ):=by
  unfold iv2480
  exact realBounds_mul iv1628_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2481:ℝ:=iv1701*(-1:ℝ)
theorem iv2481_bound:realBounds iv2481 (260715786729604153/1000000000000000000:ℝ) (52143157345941831/200000000000000000:ℝ):=by
  unfold iv2481
  exact realBounds_mul iv1701_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2482:ℝ:=iv1706*(-1:ℝ)
theorem iv2482_bound:realBounds iv2482 (216972677735962151/500000000000000000:ℝ) (433945355472057563/1000000000000000000:ℝ):=by
  unfold iv2482
  exact realBounds_mul iv1706_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2483:ℝ:=iv1469+iv1547
theorem iv2483_bound:realBounds iv2483 (-66011868548107967/250000000000000000:ℝ) (-66011868548067581/250000000000000000:ℝ):=by
  unfold iv2483
  exact realBounds_add iv1469_bound iv1547_bound (by norm_num) (by norm_num)

noncomputable def iv2484:ℝ:=iv2483+iv2479
theorem iv2484_bound:realBounds iv2484 (-10107871464229667/31250000000000000:ℝ) (-64690377371027749/200000000000000000:ℝ):=by
  unfold iv2484
  exact realBounds_add iv2483_bound iv2479_bound (by norm_num) (by norm_num)

noncomputable def iv2485:ℝ:=iv2484+iv2481
theorem iv2485_bound:realBounds iv2485 (-62736100125745191/1000000000000000000:ℝ) (-6273610012542959/100000000000000000:ℝ):=by
  unfold iv2485
  exact realBounds_add iv2484_bound iv2481_bound (by norm_num) (by norm_num)

noncomputable def iv2486:ℝ:=iv1474+iv1552
theorem iv2486_bound:realBounds iv2486 (-435717205319747703/1000000000000000000:ℝ) (-217858602659787757/500000000000000000:ℝ):=by
  unfold iv2486
  exact realBounds_add iv1474_bound iv1552_bound (by norm_num) (by norm_num)

noncomputable def iv2487:ℝ:=iv2486+iv2480
theorem iv2487_bound:realBounds iv2487 (-178305568139570301/1000000000000000000:ℝ) (-35661113627863323/200000000000000000:ℝ):=by
  unfold iv2487
  exact realBounds_add iv2486_bound iv2480_bound (by norm_num) (by norm_num)

noncomputable def iv2488:ℝ:=iv2487+iv2482
theorem iv2488_bound:realBounds iv2488 (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=by
  unfold iv2488
  exact realBounds_add iv2487_bound iv2482_bound (by norm_num) (by norm_num)

noncomputable def ivWeight2Re:ℝ:=iv2485
theorem ivWeight2Re_bound:realBounds ivWeight2Re (-62736100125745191/1000000000000000000:ℝ) (-6273610012542959/100000000000000000:ℝ):=iv2485_bound

noncomputable def ivWeight2Im:ℝ:=iv2488
theorem ivWeight2Im_bound:realBounds ivWeight2Im (255639787332354001/1000000000000000000:ℝ) (63909946833185237/250000000000000000:ℝ):=iv2488_bound

noncomputable def iv2491:ℝ:=-iv2488
theorem iv2491_bound:realBounds iv2491 (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=by
  unfold iv2491
  exact realBounds_neg iv2488_bound (by norm_num) (by norm_num)

noncomputable def iv2492:ℝ:=iv1469*iv2485
theorem iv2492_bound:realBounds iv2492 (-3378497611693307/1000000000000000000:ℝ) (-3378497611672933/1000000000000000000:ℝ):=by
  unfold iv2492
  exact realBounds_mul iv1469_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2493:ℝ:=iv1474*iv2491
theorem iv2493_bound:realBounds iv2493 (34083482225477577/500000000000000000:ℝ) (34083482225540503/500000000000000000:ℝ):=by
  unfold iv2493
  exact realBounds_mul iv1474_bound iv2491_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2494:ℝ:=-iv2493
theorem iv2494_bound:realBounds iv2494 (-34083482225540503/500000000000000000:ℝ) (-34083482225477577/500000000000000000:ℝ):=by
  unfold iv2494
  exact realBounds_neg iv2493_bound (by norm_num) (by norm_num)

noncomputable def iv2495:ℝ:=iv2492+iv2494
theorem iv2495_bound:realBounds iv2495 (-71545462062774313/1000000000000000000:ℝ) (-71545462062628087/1000000000000000000:ℝ):=by
  unfold iv2495
  exact realBounds_add iv2492_bound iv2494_bound (by norm_num) (by norm_num)

noncomputable def iv2496:ℝ:=iv1469*iv2491
theorem iv2496_bound:realBounds iv2496 (-13766848899219669/1000000000000000000:ℝ) (-1376684889918507/100000000000000000:ℝ):=by
  unfold iv2496
  exact realBounds_mul iv1469_bound iv2491_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2497:ℝ:=iv1474*iv2485
theorem iv2497_bound:realBounds iv2497 (16728732063455603/1000000000000000000:ℝ) (4182183015886331/250000000000000000:ℝ):=by
  unfold iv2497
  exact realBounds_mul iv1474_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2498:ℝ:=iv2496+iv2497
theorem iv2498_bound:realBounds iv2498 (1480941582117967/500000000000000000:ℝ) (1480941582180127/500000000000000000:ℝ):=by
  unfold iv2498
  exact realBounds_add iv2496_bound iv2497_bound (by norm_num) (by norm_num)

noncomputable def iv2499:ℝ:=iv2485*iv2485
theorem iv2499_bound:realBounds iv2499 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2499
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
