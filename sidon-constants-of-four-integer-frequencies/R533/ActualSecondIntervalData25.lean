module
public import R533.ActualSecondIntervalData24

@[expose] public section
namespace R533.Actual
noncomputable def iv2500:ℝ:=iv2488*iv2488
theorem iv2500_bound:realBounds iv2500 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2500
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2501:ℝ:=iv2499+iv2500
theorem iv2501_bound:realBounds iv2501 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2501
  exact realBounds_add iv2499_bound iv2500_bound (by norm_num) (by norm_num)

noncomputable def iv2502:ℝ:=1/iv2501
theorem iv2502_bound:realBounds iv2502 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2502
  exact realBounds_inv iv2501_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2503:ℝ:=iv2495*iv2502
theorem iv2503_bound:realBounds iv2503 (-258147004557848363/250000000000000000:ℝ) (-1032588018225744487/1000000000000000000:ℝ):=by
  unfold iv2503
  exact realBounds_mul iv2495_bound iv2502_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2504:ℝ:=iv2485*iv2485
theorem iv2504_bound:realBounds iv2504 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2504
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2505:ℝ:=iv2488*iv2488
theorem iv2505_bound:realBounds iv2505 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2505
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2506:ℝ:=iv2504+iv2505
theorem iv2506_bound:realBounds iv2506 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2506
  exact realBounds_add iv2504_bound iv2505_bound (by norm_num) (by norm_num)

noncomputable def iv2507:ℝ:=1/iv2506
theorem iv2507_bound:realBounds iv2507 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2507
  exact realBounds_inv iv2506_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2508:ℝ:=iv2498*iv2507
theorem iv2508_bound:realBounds iv2508 (42747715628663809/1000000000000000000:ℝ) (10686928907651141/250000000000000000:ℝ):=by
  unfold iv2508
  exact realBounds_mul iv2498_bound iv2507_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2509:ℝ:=-iv2488
theorem iv2509_bound:realBounds iv2509 (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=by
  unfold iv2509
  exact realBounds_neg iv2488_bound (by norm_num) (by norm_num)

noncomputable def iv2510:ℝ:=iv1547*iv2485
theorem iv2510_bound:realBounds iv2510 (19943806390469367/1000000000000000000:ℝ) (3988761278115291/200000000000000000:ℝ):=by
  unfold iv2510
  exact realBounds_mul iv1547_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2511:ℝ:=iv1552*iv2509
theorem iv2511_bound:realBounds iv2511 (2701230578374297/62500000000000000:ℝ) (43219689254075521/1000000000000000000:ℝ):=by
  unfold iv2511
  exact realBounds_mul iv1552_bound iv2509_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2512:ℝ:=-iv2511
theorem iv2512_bound:realBounds iv2512 (-43219689254075521/1000000000000000000:ℝ) (-2701230578374297/62500000000000000:ℝ):=by
  unfold iv2512
  exact realBounds_neg iv2511_bound (by norm_num) (by norm_num)

noncomputable def iv2513:ℝ:=iv2510+iv2512
theorem iv2513_bound:realBounds iv2513 (-11637941431803077/500000000000000000:ℝ) (-23275882863412297/1000000000000000000:ℝ):=by
  unfold iv2513
  exact realBounds_add iv2510_bound iv2512_bound (by norm_num) (by norm_num)

noncomputable def iv2514:ℝ:=iv1547*iv2509
theorem iv2514_bound:realBounds iv2514 (81267889047356047/1000000000000000000:ℝ) (20316972261876649/250000000000000000:ℝ):=by
  unfold iv2514
  exact realBounds_mul iv1547_bound iv2509_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2515:ℝ:=iv1552*iv2485
theorem iv2515_bound:realBounds iv2515 (10606466155845647/1000000000000000000:ℝ) (2651616538976061/250000000000000000:ℝ):=by
  unfold iv2515
  exact realBounds_mul iv1552_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2516:ℝ:=iv2514+iv2515
theorem iv2516_bound:realBounds iv2516 (45937177601600847/500000000000000000:ℝ) (2296858880085271/25000000000000000:ℝ):=by
  unfold iv2516
  exact realBounds_add iv2514_bound iv2515_bound (by norm_num) (by norm_num)

noncomputable def iv2517:ℝ:=iv2485*iv2485
theorem iv2517_bound:realBounds iv2517 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2517
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2518:ℝ:=iv2488*iv2488
theorem iv2518_bound:realBounds iv2518 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2518
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2519:ℝ:=iv2517+iv2518
theorem iv2519_bound:realBounds iv2519 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2519
  exact realBounds_add iv2517_bound iv2518_bound (by norm_num) (by norm_num)

noncomputable def iv2520:ℝ:=1/iv2519
theorem iv2520_bound:realBounds iv2520 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2520
  exact realBounds_inv iv2519_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2521:ℝ:=iv2513*iv2520
theorem iv2521_bound:realBounds iv2521 (-167965913321163823/500000000000000000:ℝ) (-83982956659594647/250000000000000000:ℝ):=by
  unfold iv2521
  exact realBounds_mul iv2513_bound iv2520_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2522:ℝ:=iv2485*iv2485
theorem iv2522_bound:realBounds iv2522 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2522
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2523:ℝ:=iv2488*iv2488
theorem iv2523_bound:realBounds iv2523 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2523
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2524:ℝ:=iv2522+iv2523
theorem iv2524_bound:realBounds iv2524 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2524
  exact realBounds_add iv2522_bound iv2523_bound (by norm_num) (by norm_num)

noncomputable def iv2525:ℝ:=1/iv2524
theorem iv2525_bound:realBounds iv2525 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2525
  exact realBounds_inv iv2524_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2526:ℝ:=iv2516*iv2525
theorem iv2526_bound:realBounds iv2526 (1325987080522285529/1000000000000000000:ℝ) (41437096266557751/31250000000000000:ℝ):=by
  unfold iv2526
  exact realBounds_mul iv2516_bound iv2525_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2527:ℝ:=-iv2488
theorem iv2527_bound:realBounds iv2527 (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=by
  unfold iv2527
  exact realBounds_neg iv2488_bound (by norm_num) (by norm_num)

noncomputable def iv2528:ℝ:=iv2479*iv2485
theorem iv2528_bound:realBounds iv2528 (74536023614201/20000000000000000:ℝ) (3726801180731877/1000000000000000000:ℝ):=by
  unfold iv2528
  exact realBounds_mul iv2479_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2529:ℝ:=iv2480*iv2527
theorem iv2529_bound:realBounds iv2529 (-32902328092867029/500000000000000000:ℝ) (-65804656185613619/1000000000000000000:ℝ):=by
  unfold iv2529
  exact realBounds_mul iv2480_bound iv2527_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2530:ℝ:=-iv2529
theorem iv2530_bound:realBounds iv2530 (65804656185613619/1000000000000000000:ℝ) (32902328092867029/500000000000000000:ℝ):=by
  unfold iv2530
  exact realBounds_neg iv2529_bound (by norm_num) (by norm_num)

noncomputable def iv2531:ℝ:=iv2528+iv2530
theorem iv2531_bound:realBounds iv2531 (69531457366323669/1000000000000000000:ℝ) (13906291473293187/200000000000000000:ℝ):=by
  unfold iv2531
  exact realBounds_add iv2528_bound iv2530_bound (by norm_num) (by norm_num)

noncomputable def iv2532:ℝ:=iv2479*iv2527
theorem iv2532_bound:realBounds iv2532 (379653285493477/25000000000000000:ℝ) (15186131419774607/1000000000000000000:ℝ):=by
  unfold iv2532
  exact realBounds_mul iv2479_bound iv2527_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2533:ℝ:=iv2480*iv2485
theorem iv2533_bound:realBounds iv2533 (-4037250560918179/250000000000000000:ℝ) (-16149002243586363/1000000000000000000:ℝ):=by
  unfold iv2533
  exact realBounds_mul iv2480_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2534:ℝ:=iv2532+iv2533
theorem iv2534_bound:realBounds iv2534 (-240717705983409/250000000000000000:ℝ) (-240717705952939/250000000000000000:ℝ):=by
  unfold iv2534
  exact realBounds_add iv2532_bound iv2533_bound (by norm_num) (by norm_num)

noncomputable def iv2535:ℝ:=iv2485*iv2485
theorem iv2535_bound:realBounds iv2535 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2535
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2536:ℝ:=iv2488*iv2488
theorem iv2536_bound:realBounds iv2536 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2536
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2537:ℝ:=iv2535+iv2536
theorem iv2537_bound:realBounds iv2537 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2537
  exact realBounds_add iv2535_bound iv2536_bound (by norm_num) (by norm_num)

noncomputable def iv2538:ℝ:=1/iv2537
theorem iv2538_bound:realBounds iv2538 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2538
  exact realBounds_inv iv2537_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2539:ℝ:=iv2531*iv2538
theorem iv2539_bound:realBounds iv2539 (501760333194797323/500000000000000000:ℝ) (1003520666395086847/1000000000000000000:ℝ):=by
  unfold iv2539
  exact realBounds_mul iv2531_bound iv2538_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2540:ℝ:=iv2485*iv2485
theorem iv2540_bound:realBounds iv2540 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2540
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2541:ℝ:=iv2488*iv2488
theorem iv2541_bound:realBounds iv2541 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2541
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2542:ℝ:=iv2540+iv2541
theorem iv2542_bound:realBounds iv2542 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2542
  exact realBounds_add iv2540_bound iv2541_bound (by norm_num) (by norm_num)

noncomputable def iv2543:ℝ:=1/iv2542
theorem iv2543_bound:realBounds iv2543 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2543
  exact realBounds_inv iv2542_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2544:ℝ:=iv2534*iv2543
theorem iv2544_bound:realBounds iv2544 (-86854641722953/6250000000000000:ℝ) (-1389674267386581/100000000000000000:ℝ):=by
  unfold iv2544
  exact realBounds_mul iv2534_bound iv2543_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2545:ℝ:=-iv2488
theorem iv2545_bound:realBounds iv2545 (-63909946833185237/250000000000000000:ℝ) (-255639787332354001/1000000000000000000:ℝ):=by
  unfold iv2545
  exact realBounds_neg iv2488_bound (by norm_num) (by norm_num)

noncomputable def iv2546:ℝ:=iv2481*iv2485
theorem iv2546_bound:realBounds iv2546 (-16356291700637463/1000000000000000000:ℝ) (-16356291700548593/1000000000000000000:ℝ):=by
  unfold iv2546
  exact realBounds_mul iv2481_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2547:ℝ:=iv2482*iv2545
theorem iv2547_bound:realBounds iv2547 (-110933698386907469/1000000000000000000:ℝ) (-6933356149169093/62500000000000000:ℝ):=by
  unfold iv2547
  exact realBounds_mul iv2482_bound iv2545_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2548:ℝ:=-iv2547
theorem iv2548_bound:realBounds iv2548 (6933356149169093/62500000000000000:ℝ) (110933698386907469/1000000000000000000:ℝ):=by
  unfold iv2548
  exact realBounds_neg iv2547_bound (by norm_num) (by norm_num)

noncomputable def iv2549:ℝ:=iv2546+iv2548
theorem iv2549_bound:realBounds iv2549 (3783096267442721/40000000000000000:ℝ) (23644351671589719/250000000000000000:ℝ):=by
  unfold iv2549
  exact realBounds_add iv2546_bound iv2548_bound (by norm_num) (by norm_num)

noncomputable def iv2550:ℝ:=iv2481*iv2545
theorem iv2550_bound:realBounds iv2550 (-66649328273871093/1000000000000000000:ℝ) (-66649328273743367/1000000000000000000:ℝ):=by
  unfold iv2550
  exact realBounds_mul iv2481_bound iv2545_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2551:ℝ:=iv2482*iv2485
theorem iv2551_bound:realBounds iv2551 (-27224039269997093/1000000000000000000:ℝ) (-13612019634925889/500000000000000000:ℝ):=by
  unfold iv2551
  exact realBounds_mul iv2482_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2552:ℝ:=iv2550+iv2551
theorem iv2552_bound:realBounds iv2552 (-46936683771934093/500000000000000000:ℝ) (-18774673508719029/200000000000000000:ℝ):=by
  unfold iv2552
  exact realBounds_add iv2550_bound iv2551_bound (by norm_num) (by norm_num)

noncomputable def iv2553:ℝ:=iv2485*iv2485
theorem iv2553_bound:realBounds iv2553 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2553
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2554:ℝ:=iv2488*iv2488
theorem iv2554_bound:realBounds iv2554 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2554
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2555:ℝ:=iv2553+iv2554
theorem iv2555_bound:realBounds iv2555 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2555
  exact realBounds_add iv2553_bound iv2554_bound (by norm_num) (by norm_num)

noncomputable def iv2556:ℝ:=1/iv2555
theorem iv2556_bound:realBounds iv2556 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2556
  exact realBounds_inv iv2555_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2557:ℝ:=iv2549*iv2556
theorem iv2557_bound:realBounds iv2557 (1364999178472143643/1000000000000000000:ℝ) (341249794620254763/250000000000000000:ℝ):=by
  unfold iv2557
  exact realBounds_mul iv2549_bound iv2556_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2558:ℝ:=iv2485*iv2485
theorem iv2558_bound:realBounds iv2558 (1967909129473963/500000000000000000:ℝ) (1967909129493763/500000000000000000:ℝ):=by
  unfold iv2558
  exact realBounds_mul iv2485_bound iv2485_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2559:ℝ:=iv2488*iv2488
theorem iv2559_bound:realBounds iv2559 (65351700867331181/1000000000000000000:ℝ) (3267585043376451/50000000000000000:ℝ):=by
  unfold iv2559
  exact realBounds_mul iv2488_bound iv2488_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2560:ℝ:=iv2558+iv2559
theorem iv2560_bound:realBounds iv2560 (69287519126279107/1000000000000000000:ℝ) (34643759563258273/500000000000000000:ℝ):=by
  unfold iv2560
  exact realBounds_add iv2558_bound iv2559_bound (by norm_num) (by norm_num)

noncomputable def iv2561:ℝ:=1/iv2560
theorem iv2561_bound:realBounds iv2561 (14432613731977263623/1000000000000000000:ℝ) (1804076716503340281/125000000000000000:ℝ):=by
  unfold iv2561
  exact realBounds_inv iv2560_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2562:ℝ:=iv2552*iv2561
theorem iv2562_bound:realBounds iv2562 (-677419026742611801/500000000000000000:ℝ) (-677419026738320029/500000000000000000:ℝ):=by
  unfold iv2562
  exact realBounds_mul iv2552_bound iv2561_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivR20Re:ℝ:=iv2503
theorem ivR20Re_bound:realBounds ivR20Re (-258147004557848363/250000000000000000:ℝ) (-1032588018225744487/1000000000000000000:ℝ):=iv2503_bound

noncomputable def ivR20Im:ℝ:=iv2508
theorem ivR20Im_bound:realBounds ivR20Im (42747715628663809/1000000000000000000:ℝ) (10686928907651141/250000000000000000:ℝ):=iv2508_bound

noncomputable def ivR21Re:ℝ:=iv2521
theorem ivR21Re_bound:realBounds ivR21Re (-167965913321163823/500000000000000000:ℝ) (-83982956659594647/250000000000000000:ℝ):=iv2521_bound

noncomputable def ivR21Im:ℝ:=iv2526
theorem ivR21Im_bound:realBounds ivR21Im (1325987080522285529/1000000000000000000:ℝ) (41437096266557751/31250000000000000:ℝ):=iv2526_bound

noncomputable def ivR22Re:ℝ:=iv2539
theorem ivR22Re_bound:realBounds ivR22Re (501760333194797323/500000000000000000:ℝ) (1003520666395086847/1000000000000000000:ℝ):=iv2539_bound

noncomputable def ivR22Im:ℝ:=iv2544
theorem ivR22Im_bound:realBounds ivR22Im (-86854641722953/6250000000000000:ℝ) (-1389674267386581/100000000000000000:ℝ):=iv2544_bound

noncomputable def ivR23Re:ℝ:=iv2557
theorem ivR23Re_bound:realBounds ivR23Re (1364999178472143643/1000000000000000000:ℝ) (341249794620254763/250000000000000000:ℝ):=iv2557_bound

noncomputable def ivR23Im:ℝ:=iv2562
theorem ivR23Im_bound:realBounds ivR23Im (-677419026742611801/500000000000000000:ℝ) (-677419026738320029/500000000000000000:ℝ):=iv2562_bound

noncomputable def iv2571:ℝ:=iv2503*iv2092
theorem iv2571_bound:realBounds iv2571 (-9623720329916587/40000000000000000:ℝ) (-48118601649319693/200000000000000000:ℝ):=by
  unfold iv2571
  exact realBounds_mul iv2503_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2572:ℝ:=iv2521*iv2096
theorem iv2572_bound:realBounds iv2572 (108505980004196283/1000000000000000000:ℝ) (10850598000547183/100000000000000000:ℝ):=by
  unfold iv2572
  exact realBounds_mul iv2521_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2573:ℝ:=iv2571+iv2572
theorem iv2573_bound:realBounds iv2573 (-16510878530464799/125000000000000000:ℝ) (-26417405648225327/200000000000000000:ℝ):=by
  unfold iv2573
  exact realBounds_add iv2571_bound iv2572_bound (by norm_num) (by norm_num)

noncomputable def iv2574:ℝ:=iv2539*iv2100
theorem iv2574_bound:realBounds iv2574 (15178250079142619/125000000000000000:ℝ) (121426000633805509/1000000000000000000:ℝ):=by
  unfold iv2574
  exact realBounds_mul iv2539_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2575:ℝ:=iv2573+iv2574
theorem iv2575_bound:realBounds iv2575 (-66631422566109/6250000000000000:ℝ) (-5330513803660563/500000000000000000:ℝ):=by
  unfold iv2575
  exact realBounds_add iv2573_bound iv2574_bound (by norm_num) (by norm_num)

noncomputable def iv2576:ℝ:=iv2557*iv2104
theorem iv2576_bound:realBounds iv2576 (3071248151562323/250000000000000000:ℝ) (3071248151582293/250000000000000000:ℝ):=by
  unfold iv2576
  exact realBounds_mul iv2557_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2577:ℝ:=iv2575+iv2576
theorem iv2577_bound:realBounds iv2577 (405991248917963/250000000000000000:ℝ) (811982499504023/500000000000000000:ℝ):=by
  unfold iv2577
  exact realBounds_add iv2575_bound iv2576_bound (by norm_num) (by norm_num)

noncomputable def iv2578:ℝ:=iv2503*iv2094
theorem iv2578_bound:realBounds iv2578 (-220973835901518199/1000000000000000000:ℝ) (-5524345897507733/25000000000000000:ℝ):=by
  unfold iv2578
  exact realBounds_mul iv2503_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2579:ℝ:=iv2521*iv2098
theorem iv2579_bound:realBounds iv2579 (47030455729373/20000000000000000:ℝ) (1175761393248147/500000000000000000:ℝ):=by
  unfold iv2579
  exact realBounds_mul iv2521_bound iv2098_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2580:ℝ:=iv2578+iv2579
theorem iv2580_bound:realBounds iv2580 (-218622313115049549/1000000000000000000:ℝ) (-109311156556906513/500000000000000000:ℝ):=by
  unfold iv2580
  exact realBounds_add iv2578_bound iv2579_bound (by norm_num) (by norm_num)

noncomputable def iv2581:ℝ:=iv2539*iv2102
theorem iv2581_bound:realBounds iv2581 (-114401355969039901/500000000000000000:ℝ) (-228802711936827579/1000000000000000000:ℝ):=by
  unfold iv2581
  exact realBounds_mul iv2539_bound iv2102_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2582:ℝ:=iv2580+iv2581
theorem iv2582_bound:realBounds iv2582 (-447425025053129351/1000000000000000000:ℝ) (-89485005010128121/200000000000000000:ℝ):=by
  unfold iv2582
  exact realBounds_add iv2580_bound iv2581_bound (by norm_num) (by norm_num)

noncomputable def iv2583:ℝ:=iv2557*iv2106
theorem iv2583_bound:realBounds iv2583 (225224864447903701/500000000000000000:ℝ) (14076554028085509/31250000000000000:ℝ):=by
  unfold iv2583
  exact realBounds_mul iv2557_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2584:ℝ:=iv2582+iv2583
theorem iv2584_bound:realBounds iv2584 (3024703842678051/1000000000000000000:ℝ) (3024703848095683/1000000000000000000:ℝ):=by
  unfold iv2584
  exact realBounds_add iv2582_bound iv2583_bound (by norm_num) (by norm_num)

noncomputable def ivRB2Re0:ℝ:=iv2577
theorem ivRB2Re0_bound:realBounds ivRB2Re0 (405991248917963/250000000000000000:ℝ) (811982499504023/500000000000000000:ℝ):=iv2577_bound

noncomputable def ivRB2Re1:ℝ:=iv2584
theorem ivRB2Re1_bound:realBounds ivRB2Re1 (3024703842678051/1000000000000000000:ℝ) (3024703848095683/1000000000000000000:ℝ):=iv2584_bound

noncomputable def iv2587:ℝ:=iv2577*iv2577
theorem iv2587_bound:realBounds iv2587 (2637262307167/1000000000000000000:ℝ) (659315579501/250000000000000000:ℝ):=by
  unfold iv2587
  exact realBounds_mul iv2577_bound iv2577_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2588:ℝ:=iv2584*iv2584
theorem iv2588_bound:realBounds iv2588 (9148833335911/1000000000000000000:ℝ) (1829766673737/200000000000000000:ℝ):=by
  unfold iv2588
  exact realBounds_mul iv2584_bound iv2584_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2589:ℝ:=iv2587+iv2588
theorem iv2589_bound:realBounds iv2589 (5893047821539/500000000000000000:ℝ) (11786095686689/1000000000000000000:ℝ):=by
  unfold iv2589
  exact realBounds_add iv2587_bound iv2588_bound (by norm_num) (by norm_num)

noncomputable def iv2590:ℝ:=iv2589*(10000:ℝ)
theorem iv2590_bound:realBounds iv2590 (5893047821539/50000000000000:ℝ) (11786095686689/100000000000000:ℝ):=by
  unfold iv2590
  exact realBounds_mul iv2589_bound (realBounds_exact (10000:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

theorem ivRB2Re_norm_bound_raw:iv2590 < (1:ℝ):=realBounds_lt iv2590_bound (by norm_num)

noncomputable def iv2592:ℝ:=iv2508*iv2092
theorem iv2592_bound:realBounds iv2592 (9960217741478667/1000000000000000000:ℝ) (622513608870679/62500000000000000:ℝ):=by
  unfold iv2592
  exact realBounds_mul iv2508_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2593:ℝ:=iv2526*iv2096
theorem iv2593_bound:realBounds iv2593 (-85658765402228183/200000000000000000:ℝ) (-17131753080347929/40000000000000000:ℝ):=by
  unfold iv2593
  exact realBounds_mul iv2526_bound iv2096_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2594:ℝ:=iv2592+iv2593
theorem iv2594_bound:realBounds iv2594 (-52291701158707781/125000000000000000:ℝ) (-418333609266767361/1000000000000000000:ℝ):=by
  unfold iv2594
  exact realBounds_add iv2592_bound iv2593_bound (by norm_num) (by norm_num)

noncomputable def iv2595:ℝ:=iv2544*iv2100
theorem iv2595_bound:realBounds iv2595 (-1681505863756371/1000000000000000000:ℝ) (-1681505863537763/1000000000000000000:ℝ):=by
  unfold iv2595
  exact realBounds_mul iv2544_bound iv2100_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2596:ℝ:=iv2594+iv2595
theorem iv2596_bound:realBounds iv2596 (-420015115133418619/1000000000000000000:ℝ) (-105003778782576281/250000000000000000:ℝ):=by
  unfold iv2596
  exact realBounds_add iv2594_bound iv2595_bound (by norm_num) (by norm_num)

noncomputable def iv2597:ℝ:=iv2562*iv2104
theorem iv2597_bound:realBounds iv2597 (-12193542481367013/1000000000000000000:ℝ) (-76209640508061/6250000000000000:ℝ):=by
  unfold iv2597
  exact realBounds_mul iv2562_bound iv2104_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2598:ℝ:=iv2596+iv2597
theorem iv2598_bound:realBounds iv2598 (-13506520550462051/31250000000000000:ℝ) (-108052164402898721/250000000000000000:ℝ):=by
  unfold iv2598
  exact realBounds_add iv2596_bound iv2597_bound (by norm_num) (by norm_num)

noncomputable def iv2599:ℝ:=iv2508*iv2094
theorem iv2599_bound:realBounds iv2599 (1829602228906811/200000000000000000:ℝ) (9148011144949377/1000000000000000000:ℝ):=by
  unfold iv2599
  exact realBounds_mul iv2508_bound iv2094_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
