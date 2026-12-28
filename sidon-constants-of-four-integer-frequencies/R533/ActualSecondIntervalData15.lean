module
public import R533.ActualSecondIntervalData14

@[expose] public section
namespace R533.Actual
noncomputable def iv1500:ℝ:=iv1494*iv215
theorem iv1500_bound:realBounds iv1500 (-115013788660564761/250000000000000000:ℝ) (-460055154642245501/1000000000000000000:ℝ):=by
  unfold iv1500
  exact realBounds_mul iv1494_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1501:ℝ:=iv1499+iv1500
theorem iv1501_bound:realBounds iv1501 (-860819755175846029/1000000000000000000:ℝ) (-107602469396977803/125000000000000000:ℝ):=by
  unfold iv1501
  exact realBounds_add iv1499_bound iv1500_bound (by norm_num) (by norm_num)

noncomputable def iv1502:ℝ:=iv1491+iv1498
theorem iv1502_bound:realBounds iv1502 (-508909961681876751/1000000000000000000:ℝ) (-254454980840906507/500000000000000000:ℝ):=by
  unfold iv1502
  exact realBounds_add iv1491_bound iv1498_bound (by norm_num) (by norm_num)

noncomputable def iv1503:ℝ:=iv1492+iv1501
theorem iv1503_bound:realBounds iv1503 (-520998357861376249/200000000000000000:ℝ) (-1302495894653408623/500000000000000000:ℝ):=by
  unfold iv1503
  exact realBounds_add iv1492_bound iv1501_bound (by norm_num) (by norm_num)

noncomputable def iv1504:ℝ:=iv131*iv152
theorem iv1504_bound:realBounds iv1504 (34196764963958681/125000000000000000:ℝ) (273574119711680813/1000000000000000000:ℝ):=by
  unfold iv1504
  exact realBounds_mul iv131_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1505:ℝ:=iv134*iv155
theorem iv1505_bound:realBounds iv1505 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1505
  exact realBounds_mul iv134_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1506:ℝ:=-iv1505
theorem iv1506_bound:realBounds iv1506 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1506
  exact realBounds_neg iv1505_bound (by norm_num) (by norm_num)

noncomputable def iv1507:ℝ:=iv1504+iv1506
theorem iv1507_bound:realBounds iv1507 (-224750073229880441/500000000000000000:ℝ) (-224750073229865219/500000000000000000:ℝ):=by
  unfold iv1507
  exact realBounds_add iv1504_bound iv1506_bound (by norm_num) (by norm_num)

noncomputable def iv1508:ℝ:=iv131*iv155
theorem iv1508_bound:realBounds iv1508 (101434455395712503/250000000000000000:ℝ) (81147564316572351/200000000000000000:ℝ):=by
  unfold iv1508
  exact realBounds_mul iv131_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1509:ℝ:=iv134*iv152
theorem iv1509_bound:realBounds iv1509 (48754243585746739/100000000000000000:ℝ) (243771217928743199/500000000000000000:ℝ):=by
  unfold iv1509
  exact realBounds_mul iv134_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1510:ℝ:=iv1508+iv1509
theorem iv1510_bound:realBounds iv1510 (446640128720158701/500000000000000000:ℝ) (893280257440348153/1000000000000000000:ℝ):=by
  unfold iv1510
  exact realBounds_add iv1508_bound iv1509_bound (by norm_num) (by norm_num)

noncomputable def iv1511:ℝ:=iv1502+iv1507
theorem iv1511_bound:realBounds iv1511 (-958410108141637633/1000000000000000000:ℝ) (-239602527035385863/250000000000000000:ℝ):=by
  unfold iv1511
  exact realBounds_add iv1502_bound iv1507_bound (by norm_num) (by norm_num)

noncomputable def iv1512:ℝ:=iv1503+iv1510
theorem iv1512_bound:realBounds iv1512 (-1711711531866563843/1000000000000000000:ℝ) (-1711711531866469093/1000000000000000000:ℝ):=by
  unfold iv1512
  exact realBounds_add iv1503_bound iv1510_bound (by norm_num) (by norm_num)

noncomputable def iv1513:ℝ:=iv110*iv173
theorem iv1513_bound:realBounds iv1513 (-61166350745708993/250000000000000000:ℝ) (-244665402982827539/1000000000000000000:ℝ):=by
  unfold iv1513
  exact realBounds_mul iv110_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1514:ℝ:=iv113*iv176
theorem iv1514_bound:realBounds iv1514 (753575364664669073/1000000000000000000:ℝ) (753575364664684203/1000000000000000000:ℝ):=by
  unfold iv1514
  exact realBounds_mul iv113_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1515:ℝ:=-iv1514
theorem iv1515_bound:realBounds iv1515 (-753575364664684203/1000000000000000000:ℝ) (-753575364664669073/1000000000000000000:ℝ):=by
  unfold iv1515
  exact realBounds_neg iv1514_bound (by norm_num) (by norm_num)

noncomputable def iv1516:ℝ:=iv1513+iv1515
theorem iv1516_bound:realBounds iv1516 (-39929630705900807/40000000000000000:ℝ) (-249560191911874153/250000000000000000:ℝ):=by
  unfold iv1516
  exact realBounds_add iv1513_bound iv1515_bound (by norm_num) (by norm_num)

noncomputable def iv1517:ℝ:=iv110*iv176
theorem iv1517_bound:realBounds iv1517 (-80152920106717397/200000000000000000:ℝ) (-400764600533576923/1000000000000000000:ℝ):=by
  unfold iv1517
  exact realBounds_mul iv110_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1518:ℝ:=iv113*iv173
theorem iv1518_bound:realBounds iv1518 (460055154642245501/1000000000000000000:ℝ) (115013788660564761/250000000000000000:ℝ):=by
  unfold iv1518
  exact realBounds_mul iv113_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1519:ℝ:=iv1517+iv1518
theorem iv1519_bound:realBounds iv1519 (14822638527164629/250000000000000000:ℝ) (59290554108682121/1000000000000000000:ℝ):=by
  unfold iv1519
  exact realBounds_add iv1517_bound iv1518_bound (by norm_num) (by norm_num)

noncomputable def iv1520:ℝ:=iv1511+iv1516
theorem iv1520_bound:realBounds iv1520 (-122290679736822363/62500000000000000:ℝ) (-30572669934203751/15625000000000000:ℝ):=by
  unfold iv1520
  exact realBounds_add iv1511_bound iv1516_bound (by norm_num) (by norm_num)

noncomputable def iv1521:ℝ:=iv1512+iv1519
theorem iv1521_bound:realBounds iv1521 (-1652420977757905327/1000000000000000000:ℝ) (-413105244439446743/250000000000000000:ℝ):=by
  unfold iv1521
  exact realBounds_add iv1512_bound iv1519_bound (by norm_num) (by norm_num)

noncomputable def iv1522:ℝ:=(-1:ℝ)*iv117
theorem iv1522_bound:realBounds iv1522 (489352611966890021/1000000000000000000:ℝ) (122338152991723381/250000000000000000:ℝ):=by
  unfold iv1522
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1523:ℝ:=(-1:ℝ)*iv120
theorem iv1523_bound:realBounds iv1523 (-218021504266377379/250000000000000000:ℝ) (-1744172034131011/2000000000000000:ℝ):=by
  unfold iv1523
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1524:ℝ:=iv1522*iv152
theorem iv1524_bound:realBounds iv1524 (-273574119711680813/1000000000000000000:ℝ) (-34196764963958681/125000000000000000:ℝ):=by
  unfold iv1524
  exact realBounds_mul iv1522_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1525:ℝ:=iv1523*iv155
theorem iv1525_bound:realBounds iv1525 (723074266171411251/1000000000000000000:ℝ) (72307426617143033/100000000000000000:ℝ):=by
  unfold iv1525
  exact realBounds_mul iv1523_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1526:ℝ:=-iv1525
theorem iv1526_bound:realBounds iv1526 (-72307426617143033/100000000000000000:ℝ) (-723074266171411251/1000000000000000000:ℝ):=by
  unfold iv1526
  exact realBounds_neg iv1525_bound (by norm_num) (by norm_num)

noncomputable def iv1527:ℝ:=iv1524+iv1526
theorem iv1527_bound:realBounds iv1527 (-996648385883111143/1000000000000000000:ℝ) (-996648385883080699/1000000000000000000:ℝ):=by
  unfold iv1527
  exact realBounds_add iv1524_bound iv1526_bound (by norm_num) (by norm_num)

noncomputable def iv1528:ℝ:=iv1522*iv155
theorem iv1528_bound:realBounds iv1528 (-81147564316572351/200000000000000000:ℝ) (-101434455395712503/250000000000000000:ℝ):=by
  unfold iv1528
  exact realBounds_mul iv1522_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1529:ℝ:=iv1523*iv152
theorem iv1529_bound:realBounds iv1529 (48754243585746739/100000000000000000:ℝ) (243771217928743199/500000000000000000:ℝ):=by
  unfold iv1529
  exact realBounds_mul iv1523_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1530:ℝ:=iv1528+iv1529
theorem iv1530_bound:realBounds iv1530 (16360922854921127/200000000000000000:ℝ) (40902307137318193/500000000000000000:ℝ):=by
  unfold iv1530
  exact realBounds_add iv1528_bound iv1529_bound (by norm_num) (by norm_num)

noncomputable def iv1531:ℝ:=iv1520+iv1527
theorem iv1531_bound:realBounds iv1531 (-2953299261672268951/1000000000000000000:ℝ) (-2953299261672120763/1000000000000000000:ℝ):=by
  unfold iv1531
  exact realBounds_add iv1520_bound iv1527_bound (by norm_num) (by norm_num)

noncomputable def iv1532:ℝ:=iv1521+iv1530
theorem iv1532_bound:realBounds iv1532 (-392654090870824923/250000000000000000:ℝ) (-785308181741575293/500000000000000000:ℝ):=by
  unfold iv1532
  exact realBounds_add iv1521_bound iv1530_bound (by norm_num) (by norm_num)

noncomputable def iv1533:ℝ:=iv1531*(-1:ℝ)
theorem iv1533_bound:realBounds iv1533 (2953299261672120763/1000000000000000000:ℝ) (2953299261672268951/1000000000000000000:ℝ):=by
  unfold iv1533
  exact realBounds_mul iv1531_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1534:ℝ:=iv1532*(-1:ℝ)
theorem iv1534_bound:realBounds iv1534 (785308181741575293/500000000000000000:ℝ) (392654090870824923/250000000000000000:ℝ):=by
  unfold iv1534
  exact realBounds_mul iv1532_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1535:ℝ:=-iv656
theorem iv1535_bound:realBounds iv1535 (-380077/1000000000000000000:ℝ) (380077/1000000000000000000:ℝ):=by
  unfold iv1535
  exact realBounds_neg iv656_bound (by norm_num) (by norm_num)

noncomputable def iv1536:ℝ:=iv1533*iv655
theorem iv1536_bound:realBounds iv1536 (-27436226671154058591/1000000000000000000:ℝ) (-27436226671150440797/1000000000000000000:ℝ):=by
  unfold iv1536
  exact realBounds_mul iv1533_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1537:ℝ:=iv1534*iv1535
theorem iv1537_bound:realBounds iv1537 (-149239/250000000000000000:ℝ) (149239/250000000000000000:ℝ):=by
  unfold iv1537
  exact realBounds_mul iv1534_bound iv1535_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1538:ℝ:=-iv1537
theorem iv1538_bound:realBounds iv1538 (-149239/250000000000000000:ℝ) (149239/250000000000000000:ℝ):=by
  unfold iv1538
  exact realBounds_neg iv1537_bound (by norm_num) (by norm_num)

noncomputable def iv1539:ℝ:=iv1536+iv1538
theorem iv1539_bound:realBounds iv1539 (-27436226671154655547/1000000000000000000:ℝ) (-27436226671149843841/1000000000000000000:ℝ):=by
  unfold iv1539
  exact realBounds_add iv1536_bound iv1538_bound (by norm_num) (by norm_num)

noncomputable def iv1540:ℝ:=iv1533*iv1535
theorem iv1540_bound:realBounds iv1540 (-561241/500000000000000000:ℝ) (561241/500000000000000000:ℝ):=by
  unfold iv1540
  exact realBounds_mul iv1533_bound iv1535_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1541:ℝ:=iv1534*iv655
theorem iv1541_bound:realBounds iv1541 (-7295533358436441789/500000000000000000:ℝ) (-1459106671687030651/100000000000000000:ℝ):=by
  unfold iv1541
  exact realBounds_mul iv1534_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1542:ℝ:=iv1540+iv1541
theorem iv1542_bound:realBounds iv1542 (-729553335843700303/50000000000000000:ℝ) (-3647766679217296007/250000000000000000:ℝ):=by
  unfold iv1542
  exact realBounds_add iv1540_bound iv1541_bound (by norm_num) (by norm_num)

noncomputable def iv1543:ℝ:=iv655*iv655
theorem iv1543_bound:realBounds iv1543 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1543
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1544:ℝ:=iv656*iv656
theorem iv1544_bound:realBounds iv1544 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1544
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1545:ℝ:=iv1543+iv1544
theorem iv1545_bound:realBounds iv1545 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1545
  exact realBounds_add iv1543_bound iv1544_bound (by norm_num) (by norm_num)

noncomputable def iv1546:ℝ:=1/iv1545
theorem iv1546_bound:realBounds iv1546 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1546
  exact realBounds_inv iv1545_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1547:ℝ:=iv1539*iv1546
theorem iv1547_bound:realBounds iv1547 (-317900002559962417/1000000000000000000:ℝ) (-317900002559854699/1000000000000000000:ℝ):=by
  unfold iv1547
  exact realBounds_mul iv1539_bound iv1546_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1548:ℝ:=iv655*iv655
theorem iv1548_bound:realBounds iv1548 (43152290736423675689/500000000000000000:ℝ) (43152290736430725463/500000000000000000:ℝ):=by
  unfold iv1548
  exact realBounds_mul iv655_bound iv655_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1549:ℝ:=iv656*iv656
theorem iv1549_bound:realBounds iv1549 (-1/1000000000000000000:ℝ) (1/1000000000000000000:ℝ):=by
  unfold iv1549
  exact realBounds_mul iv656_bound iv656_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1550:ℝ:=iv1548+iv1549
theorem iv1550_bound:realBounds iv1550 (86304581472847351377/1000000000000000000:ℝ) (86304581472861450927/1000000000000000000:ℝ):=by
  unfold iv1550
  exact realBounds_add iv1548_bound iv1549_bound (by norm_num) (by norm_num)

noncomputable def iv1551:ℝ:=1/iv1550
theorem iv1551_bound:realBounds iv1551 (2896717598689853/250000000000000000:ℝ) (5793435197380653/500000000000000000:ℝ):=by
  unfold iv1551
  exact realBounds_inv iv1550_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv1552:ℝ:=iv1542*iv1551
theorem iv1552_bound:realBounds iv1552 (-42266199742433617/250000000000000000:ℝ) (-169064798969650959/1000000000000000000:ℝ):=by
  unfold iv1552
  exact realBounds_mul iv1542_bound iv1551_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1553:ℝ:=iv78*iv215
theorem iv1553_bound:realBounds iv1553 (-263293415195004011/1000000000000000000:ℝ) (-52658683038999473/200000000000000000:ℝ):=by
  unfold iv1553
  exact realBounds_mul iv78_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1554:ℝ:=iv88*iv218
theorem iv1554_bound:realBounds iv1554 (736537727301750241/1000000000000000000:ℝ) (736537727301760281/1000000000000000000:ℝ):=by
  unfold iv1554
  exact realBounds_mul iv88_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1555:ℝ:=-iv1554
theorem iv1555_bound:realBounds iv1555 (-736537727301760281/1000000000000000000:ℝ) (-736537727301750241/1000000000000000000:ℝ):=by
  unfold iv1555
  exact realBounds_neg iv1554_bound (by norm_num) (by norm_num)

noncomputable def iv1556:ℝ:=iv1553+iv1555
theorem iv1556_bound:realBounds iv1556 (-249957785624191073/250000000000000000:ℝ) (-499915571248373803/500000000000000000:ℝ):=by
  unfold iv1556
  exact realBounds_add iv1553_bound iv1555_bound (by norm_num) (by norm_num)

noncomputable def iv1557:ℝ:=iv78*iv218
theorem iv1557_bound:realBounds iv1557 (431277487856141341/1000000000000000000:ℝ) (43127748785614819/100000000000000000:ℝ):=by
  unfold iv1557
  exact realBounds_mul iv78_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1558:ℝ:=iv88*iv215
theorem iv1558_bound:realBounds iv1558 (-224826867969897973/500000000000000000:ℝ) (-56206716992473201/125000000000000000:ℝ):=by
  unfold iv1558
  exact realBounds_mul iv88_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1559:ℝ:=iv1557+iv1558
theorem iv1559_bound:realBounds iv1559 (-3675249616730921/200000000000000000:ℝ) (-9188124041818709/500000000000000000:ℝ):=by
  unfold iv1559
  exact realBounds_add iv1557_bound iv1558_bound (by norm_num) (by norm_num)

noncomputable def iv1560:ℝ:=(-1:ℝ)*iv78
theorem iv1560_bound:realBounds iv1560 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv1560
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1561:ℝ:=(-1:ℝ)*iv98
theorem iv1561_bound:realBounds iv1561 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv1561
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1562:ℝ:=iv1560*iv173
theorem iv1562_bound:realBounds iv1562 (52658683038999473/200000000000000000:ℝ) (263293415195004011/1000000000000000000:ℝ):=by
  unfold iv1562
  exact realBounds_mul iv1560_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1563:ℝ:=iv1561*iv176
theorem iv1563_bound:realBounds iv1563 (-736537727301760281/1000000000000000000:ℝ) (-736537727301750241/1000000000000000000:ℝ):=by
  unfold iv1563
  exact realBounds_mul iv1561_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1564:ℝ:=-iv1563
theorem iv1564_bound:realBounds iv1564 (736537727301750241/1000000000000000000:ℝ) (736537727301760281/1000000000000000000:ℝ):=by
  unfold iv1564
  exact realBounds_neg iv1563_bound (by norm_num) (by norm_num)

noncomputable def iv1565:ℝ:=iv1562+iv1564
theorem iv1565_bound:realBounds iv1565 (499915571248373803/500000000000000000:ℝ) (249957785624191073/250000000000000000:ℝ):=by
  unfold iv1565
  exact realBounds_add iv1562_bound iv1564_bound (by norm_num) (by norm_num)

noncomputable def iv1566:ℝ:=iv1560*iv176
theorem iv1566_bound:realBounds iv1566 (431277487856141341/1000000000000000000:ℝ) (43127748785614819/100000000000000000:ℝ):=by
  unfold iv1566
  exact realBounds_mul iv1560_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1567:ℝ:=iv1561*iv173
theorem iv1567_bound:realBounds iv1567 (-224826867969897973/500000000000000000:ℝ) (-56206716992473201/125000000000000000:ℝ):=by
  unfold iv1567
  exact realBounds_mul iv1561_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1568:ℝ:=iv1566+iv1567
theorem iv1568_bound:realBounds iv1568 (-3675249616730921/200000000000000000:ℝ) (-9188124041818709/500000000000000000:ℝ):=by
  unfold iv1568
  exact realBounds_add iv1566_bound iv1567_bound (by norm_num) (by norm_num)

noncomputable def iv1569:ℝ:=iv1556+iv1565
theorem iv1569_bound:realBounds iv1569 (-8343/500000000000000000:ℝ) (8343/500000000000000000:ℝ):=by
  unfold iv1569
  exact realBounds_add iv1556_bound iv1565_bound (by norm_num) (by norm_num)

noncomputable def iv1570:ℝ:=iv1559+iv1568
theorem iv1570_bound:realBounds iv1570 (-3675249616730921/100000000000000000:ℝ) (-9188124041818709/250000000000000000:ℝ):=by
  unfold iv1570
  exact realBounds_add iv1559_bound iv1568_bound (by norm_num) (by norm_num)

noncomputable def iv1571:ℝ:=(-1:ℝ)*iv74
theorem iv1571_bound:realBounds iv1571 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv1571
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1572:ℝ:=(-1:ℝ)*iv84
theorem iv1572_bound:realBounds iv1572 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv1572
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1573:ℝ:=iv1571*iv215
theorem iv1573_bound:realBounds iv1573 (-446653796181082167/1000000000000000000:ℝ) (-223326898090535761/500000000000000000:ℝ):=by
  unfold iv1573
  exact realBounds_mul iv1571_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1574:ℝ:=iv1572*iv218
theorem iv1574_bound:realBounds iv1574 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1574
  exact realBounds_mul iv1572_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1575:ℝ:=-iv1574
theorem iv1575_bound:realBounds iv1575 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1575
  exact realBounds_neg iv1574_bound (by norm_num) (by norm_num)

noncomputable def iv1576:ℝ:=iv1573+iv1575
theorem iv1576_bound:realBounds iv1576 (-7091831897462771/1000000000000000000:ℝ) (-7091831897444189/1000000000000000000:ℝ):=by
  unfold iv1576
  exact realBounds_add iv1573_bound iv1575_bound (by norm_num) (by norm_num)

noncomputable def iv1577:ℝ:=iv1571*iv218
theorem iv1577_bound:realBounds iv1577 (731623793233555767/1000000000000000000:ℝ) (365811896616783179/500000000000000000:ℝ):=by
  unfold iv1577
  exact realBounds_mul iv1571_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1578:ℝ:=iv1572*iv215
theorem iv1578_bound:realBounds iv1578 (134175529705204817/500000000000000000:ℝ) (268351059410416991/1000000000000000000:ℝ):=by
  unfold iv1578
  exact realBounds_mul iv1572_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1579:ℝ:=iv1577+iv1578
theorem iv1579_bound:realBounds iv1579 (999974852643965401/1000000000000000000:ℝ) (999974852643983349/1000000000000000000:ℝ):=by
  unfold iv1579
  exact realBounds_add iv1577_bound iv1578_bound (by norm_num) (by norm_num)

noncomputable def iv1580:ℝ:=iv1569+iv1576
theorem iv1580_bound:realBounds iv1580 (-7091831897479457/1000000000000000000:ℝ) (-7091831897427503/1000000000000000000:ℝ):=by
  unfold iv1580
  exact realBounds_add iv1569_bound iv1576_bound (by norm_num) (by norm_num)

noncomputable def iv1581:ℝ:=iv1570+iv1579
theorem iv1581_bound:realBounds iv1581 (963222356476656191/1000000000000000000:ℝ) (963222356476708513/1000000000000000000:ℝ):=by
  unfold iv1581
  exact realBounds_add iv1570_bound iv1579_bound (by norm_num) (by norm_num)

noncomputable def iv1582:ℝ:=iv78*iv152
theorem iv1582_bound:realBounds iv1582 (-70621781355373959/250000000000000000:ℝ) (-56497425084297031/200000000000000000:ℝ):=by
  unfold iv1582
  exact realBounds_mul iv78_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1583:ℝ:=iv98*iv155
theorem iv1583_bound:realBounds iv1583 (715496230789842183/1000000000000000000:ℝ) (715496230789858609/1000000000000000000:ℝ):=by
  unfold iv1583
  exact realBounds_mul iv98_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1584:ℝ:=-iv1583
theorem iv1584_bound:realBounds iv1584 (-715496230789858609/1000000000000000000:ℝ) (-715496230789842183/1000000000000000000:ℝ):=by
  unfold iv1584
  exact realBounds_neg iv1583_bound (by norm_num) (by norm_num)

noncomputable def iv1585:ℝ:=iv1582+iv1584
theorem iv1585_bound:realBounds iv1585 (-199596671242270889/200000000000000000:ℝ) (-498991678105663669/500000000000000000:ℝ):=by
  unfold iv1585
  exact realBounds_add iv1582_bound iv1584_bound (by norm_num) (by norm_num)

noncomputable def iv1586:ℝ:=iv78*iv155
theorem iv1586_bound:realBounds iv1586 (-418956701805403319/1000000000000000000:ℝ) (-209478350902696379/500000000000000000:ℝ):=by
  unfold iv1586
  exact realBounds_mul iv78_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1587:ℝ:=iv98*iv152
theorem iv1587_bound:realBounds iv1587 (120608211191484271/250000000000000000:ℝ) (1507602639893607/3125000000000000:ℝ):=by
  unfold iv1587
  exact realBounds_mul iv98_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1588:ℝ:=iv1586+iv1587
theorem iv1588_bound:realBounds iv1588 (12695228592106753/200000000000000000:ℝ) (31738071480280741/500000000000000000:ℝ):=by
  unfold iv1588
  exact realBounds_add iv1586_bound iv1587_bound (by norm_num) (by norm_num)

noncomputable def iv1589:ℝ:=iv1580+iv1585
theorem iv1589_bound:realBounds iv1589 (-502537594054416951/500000000000000000:ℝ) (-1005075188108754841/1000000000000000000:ℝ):=by
  unfold iv1589
  exact realBounds_add iv1580_bound iv1585_bound (by norm_num) (by norm_num)

noncomputable def iv1590:ℝ:=iv1581+iv1588
theorem iv1590_bound:realBounds iv1590 (256674624859297489/250000000000000000:ℝ) (205339699887453999/200000000000000000:ℝ):=by
  unfold iv1590
  exact realBounds_add iv1581_bound iv1588_bound (by norm_num) (by norm_num)

noncomputable def iv1591:ℝ:=iv74*iv173
theorem iv1591_bound:realBounds iv1591 (223326898090535761/500000000000000000:ℝ) (446653796181082167/1000000000000000000:ℝ):=by
  unfold iv1591
  exact realBounds_mul iv74_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1592:ℝ:=iv84*iv176
theorem iv1592_bound:realBounds iv1592 (-439561964283627333/1000000000000000000:ℝ) (-109890491070904849/250000000000000000:ℝ):=by
  unfold iv1592
  exact realBounds_mul iv84_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1593:ℝ:=-iv1592
theorem iv1593_bound:realBounds iv1593 (109890491070904849/250000000000000000:ℝ) (439561964283627333/1000000000000000000:ℝ):=by
  unfold iv1593
  exact realBounds_neg iv1592_bound (by norm_num) (by norm_num)

noncomputable def iv1594:ℝ:=iv1591+iv1593
theorem iv1594_bound:realBounds iv1594 (443107880232345459/500000000000000000:ℝ) (1772431520929419/2000000000000000:ℝ):=by
  unfold iv1594
  exact realBounds_add iv1591_bound iv1593_bound (by norm_num) (by norm_num)

noncomputable def iv1595:ℝ:=iv74*iv176
theorem iv1595_bound:realBounds iv1595 (731623793233555767/1000000000000000000:ℝ) (365811896616783179/500000000000000000:ℝ):=by
  unfold iv1595
  exact realBounds_mul iv74_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1596:ℝ:=iv84*iv173
theorem iv1596_bound:realBounds iv1596 (-268351059410416991/1000000000000000000:ℝ) (-134175529705204817/500000000000000000:ℝ):=by
  unfold iv1596
  exact realBounds_mul iv84_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv1597:ℝ:=iv1595+iv1596
theorem iv1597_bound:realBounds iv1597 (57909091727892347/125000000000000000:ℝ) (115818183455789181/250000000000000000:ℝ):=by
  unfold iv1597
  exact realBounds_add iv1595_bound iv1596_bound (by norm_num) (by norm_num)

noncomputable def iv1598:ℝ:=iv1589+iv1594
theorem iv1598_bound:realBounds iv1598 (-14857428455517873/125000000000000000:ℝ) (-118859427644045341/1000000000000000000:ℝ):=by
  unfold iv1598
  exact realBounds_add iv1589_bound iv1594_bound (by norm_num) (by norm_num)

noncomputable def iv1599:ℝ:=iv1590+iv1597
theorem iv1599_bound:realBounds iv1599 (372492808315082183/250000000000000000:ℝ) (1489971233260426719/1000000000000000000:ℝ):=by
  unfold iv1599
  exact realBounds_add iv1590_bound iv1597_bound (by norm_num) (by norm_num)

end R533.Actual
