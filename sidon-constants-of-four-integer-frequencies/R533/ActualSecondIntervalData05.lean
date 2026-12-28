module
public import R533.ActualSecondIntervalData04

@[expose] public section
namespace R533.Actual
noncomputable def iv500:ℝ:=iv492*iv218
theorem iv500_bound:realBounds iv500 (-852799677402792107/1000000000000000000:ℝ) (-852799677402772507/1000000000000000000:ℝ):=by
  unfold iv500
  exact realBounds_mul iv492_bound iv218_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv501:ℝ:=iv495*iv215
theorem iv501_bound:realBounds iv501 (-21330765724648653/1000000000000000000:ℝ) (-21330765724642699/1000000000000000000:ℝ):=by
  unfold iv501
  exact realBounds_mul iv495_bound iv215_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv502:ℝ:=iv500+iv501
theorem iv502_bound:realBounds iv502 (-21853261078186019/25000000000000000:ℝ) (-437065221563707603/500000000000000000:ℝ):=by
  unfold iv502
  exact realBounds_add iv500_bound iv501_bound (by norm_num) (by norm_num)

noncomputable def iv503:ℝ:=iv485+iv499
theorem iv503_bound:realBounds iv503 (-1630534862733755949/500000000000000000:ℝ) (-3261069725467057363/1000000000000000000:ℝ):=by
  unfold iv503
  exact realBounds_add iv485_bound iv499_bound (by norm_num) (by norm_num)

noncomputable def iv504:ℝ:=iv486+iv502
theorem iv504_bound:realBounds iv504 (-1153921997058818011/500000000000000000:ℝ) (-576960998529295233/250000000000000000:ℝ):=by
  unfold iv504
  exact realBounds_add iv486_bound iv502_bound (by norm_num) (by norm_num)

noncomputable def iv505:ℝ:=iv78*iv131
theorem iv505_bound:realBounds iv505 (-123633873097563741/500000000000000000:ℝ) (-1931779267149413/7812500000000000:ℝ):=by
  unfold iv505
  exact realBounds_mul iv78_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv506:ℝ:=iv88*iv134
theorem iv506_bound:realBounds iv506 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv506
  exact realBounds_mul iv88_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv507:ℝ:=-iv506
theorem iv507_bound:realBounds iv507 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv507
  exact realBounds_neg iv506_bound (by norm_num) (by norm_num)

noncomputable def iv508:ℝ:=iv505+iv507
theorem iv508_bound:realBounds iv508 (252647825053250059/500000000000000000:ℝ) (505295650106507087/1000000000000000000:ℝ):=by
  unfold iv508
  exact realBounds_add iv505_bound iv507_bound (by norm_num) (by norm_num)

noncomputable def iv509:ℝ:=iv78*iv134
theorem iv509_bound:realBounds iv509 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv509
  exact realBounds_mul iv78_bound iv134_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv510:ℝ:=iv88*iv131
theorem iv510_bound:realBounds iv510 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv510
  exact realBounds_mul iv88_bound iv131_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv511:ℝ:=iv509+iv510
theorem iv511_bound:realBounds iv511 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv511
  exact realBounds_add iv509_bound iv510_bound (by norm_num) (by norm_num)

noncomputable def iv512:ℝ:=iv508*iv152
theorem iv512_bound:realBounds iv512 (-282487125421497301/1000000000000000000:ℝ) (-282487125421483691/1000000000000000000:ℝ):=by
  unfold iv512
  exact realBounds_mul iv508_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv513:ℝ:=iv511*iv155
theorem iv513_bound:realBounds iv513 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv513
  exact realBounds_mul iv511_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv514:ℝ:=-iv513
theorem iv514_bound:realBounds iv514 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv514
  exact realBounds_neg iv513_bound (by norm_num) (by norm_num)

noncomputable def iv515:ℝ:=iv512+iv514
theorem iv515_bound:realBounds iv515 (-997983356211358417/1000000000000000000:ℝ) (-997983356211323367/1000000000000000000:ℝ):=by
  unfold iv515
  exact realBounds_add iv512_bound iv514_bound (by norm_num) (by norm_num)

noncomputable def iv516:ℝ:=iv508*iv155
theorem iv516_bound:realBounds iv516 (-418956701805405491/1000000000000000000:ℝ) (-209478350902695293/500000000000000000:ℝ):=by
  unfold iv516
  exact realBounds_mul iv508_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv517:ℝ:=iv511*iv152
theorem iv517_bound:realBounds iv517 (241216422382967697/500000000000000000:ℝ) (48243284476595593/100000000000000000:ℝ):=by
  unfold iv517
  exact realBounds_mul iv511_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv518:ℝ:=iv516+iv517
theorem iv518_bound:realBounds iv518 (63476142960529903/1000000000000000000:ℝ) (1983629467517667/31250000000000000:ℝ):=by
  unfold iv518
  exact realBounds_add iv516_bound iv517_bound (by norm_num) (by norm_num)

noncomputable def iv519:ℝ:=iv503+iv515
theorem iv519_bound:realBounds iv519 (-851810616335774063/200000000000000000:ℝ) (-425905308167838073/100000000000000000:ℝ):=by
  unfold iv519
  exact realBounds_add iv503_bound iv515_bound (by norm_num) (by norm_num)

noncomputable def iv520:ℝ:=iv504+iv518
theorem iv520_bound:realBounds iv520 (-2244367851157106119/1000000000000000000:ℝ) (-561091962789153897/250000000000000000:ℝ):=by
  unfold iv520
  exact realBounds_add iv504_bound iv518_bound (by norm_num) (by norm_num)

noncomputable def iv521:ℝ:=iv78*iv110
theorem iv521_bound:realBounds iv521 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv521
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv522:ℝ:=iv98*iv113
theorem iv522_bound:realBounds iv522 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv522
  exact realBounds_mul iv98_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv523:ℝ:=-iv522
theorem iv523_bound:realBounds iv523 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv523
  exact realBounds_neg iv522_bound (by norm_num) (by norm_num)

noncomputable def iv524:ℝ:=iv521+iv523
theorem iv524_bound:realBounds iv524 (-524642665792759071/1000000000000000000:ℝ) (-65580333224093569/125000000000000000:ℝ):=by
  unfold iv524
  exact realBounds_add iv521_bound iv523_bound (by norm_num) (by norm_num)

noncomputable def iv525:ℝ:=iv78*iv113
theorem iv525_bound:realBounds iv525 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv525
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv526:ℝ:=iv98*iv110
theorem iv526_bound:realBounds iv526 (-81038592113289559/200000000000000000:ℝ) (-25324560035402637/62500000000000000:ℝ):=by
  unfold iv526
  exact realBounds_mul iv98_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv527:ℝ:=iv525+iv526
theorem iv527_bound:realBounds iv527 (-53207658974570811/62500000000000000:ℝ) (-212830635898280611/250000000000000000:ℝ):=by
  unfold iv527
  exact realBounds_add iv525_bound iv526_bound (by norm_num) (by norm_num)

noncomputable def iv528:ℝ:=iv524*iv173
theorem iv528_bound:realBounds iv528 (136687263391704689/500000000000000000:ℝ) (273374526783420823/1000000000000000000:ℝ):=by
  unfold iv528
  exact realBounds_mul iv524_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv529:ℝ:=iv527*iv176
theorem iv529_bound:realBounds iv529 (726616680509233667/1000000000000000000:ℝ) (726616680509251707/1000000000000000000:ℝ):=by
  unfold iv529
  exact realBounds_mul iv527_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv530:ℝ:=-iv529
theorem iv530_bound:realBounds iv530 (-726616680509251707/1000000000000000000:ℝ) (-726616680509233667/1000000000000000000:ℝ):=by
  unfold iv530
  exact realBounds_neg iv529_bound (by norm_num) (by norm_num)

noncomputable def iv531:ℝ:=iv528+iv530
theorem iv531_bound:realBounds iv531 (-453242153725842329/1000000000000000000:ℝ) (-113310538431453211/250000000000000000:ℝ):=by
  unfold iv531
  exact realBounds_add iv528_bound iv530_bound (by norm_num) (by norm_num)

noncomputable def iv532:ℝ:=iv524*iv176
theorem iv532_bound:realBounds iv532 (447790458670196001/1000000000000000000:ℝ) (447790458670210557/1000000000000000000:ℝ):=by
  unfold iv532
  exact realBounds_mul iv524_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv533:ℝ:=iv527*iv173
theorem iv533_bound:realBounds iv533 (443596971174956563/1000000000000000000:ℝ) (27724810698435733/62500000000000000:ℝ):=by
  unfold iv533
  exact realBounds_mul iv527_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv534:ℝ:=iv532+iv533
theorem iv534_bound:realBounds iv534 (222846857461288141/250000000000000000:ℝ) (178277485969036457/200000000000000000:ℝ):=by
  unfold iv534
  exact realBounds_add iv532_bound iv533_bound (by norm_num) (by norm_num)

noncomputable def iv535:ℝ:=iv519+iv531
theorem iv535_bound:realBounds iv535 (-1178073808851178161/250000000000000000:ℝ) (-2356147617702096787/500000000000000000:ℝ):=by
  unfold iv535
  exact realBounds_add iv519_bound iv531_bound (by norm_num) (by norm_num)

noncomputable def iv536:ℝ:=iv520+iv534
theorem iv536_bound:realBounds iv536 (-270596084262390711/200000000000000000:ℝ) (-1352980421311433303/1000000000000000000:ℝ):=by
  unfold iv536
  exact realBounds_add iv520_bound iv534_bound (by norm_num) (by norm_num)

noncomputable def iv537:ℝ:=(-1:ℝ)*iv78
theorem iv537_bound:realBounds iv537 (-126323912526626117/250000000000000000:ℝ) (-505295650106502737/1000000000000000000:ℝ):=by
  unfold iv537
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv78_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv538:ℝ:=(-1:ℝ)*iv98
theorem iv538_bound:realBounds iv538 (862946293800167503/1000000000000000000:ℝ) (431473146900084259/500000000000000000:ℝ):=by
  unfold iv538
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv98_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv539:ℝ:=iv537*iv117
theorem iv539_bound:realBounds iv539 (1931779267149413/7812500000000000:ℝ) (123633873097563741/500000000000000000:ℝ):=by
  unfold iv539
  exact realBounds_mul iv537_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv540:ℝ:=iv538*iv120
theorem iv540_bound:realBounds iv540 (1881408490754069/2500000000000000:ℝ) (752563396301631951/1000000000000000000:ℝ):=by
  unfold iv540
  exact realBounds_mul iv538_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv541:ℝ:=-iv540
theorem iv541_bound:realBounds iv541 (-752563396301631951/1000000000000000000:ℝ) (-1881408490754069/2500000000000000:ℝ):=by
  unfold iv541
  exact realBounds_neg iv540_bound (by norm_num) (by norm_num)

noncomputable def iv542:ℝ:=iv539+iv541
theorem iv542_bound:realBounds iv542 (-505295650106507087/1000000000000000000:ℝ) (-252647825053250059/500000000000000000:ℝ):=by
  unfold iv542
  exact realBounds_add iv539_bound iv541_bound (by norm_num) (by norm_num)

noncomputable def iv543:ℝ:=iv537*iv120
theorem iv543_bound:realBounds iv543 (-440661270941908781/1000000000000000000:ℝ) (-440661270941905241/1000000000000000000:ℝ):=by
  unfold iv543
  exact realBounds_mul iv537_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv544:ℝ:=iv538*iv117
theorem iv544_bound:realBounds iv544 (-10557125571456569/25000000000000000:ℝ) (-422285022858259239/1000000000000000000:ℝ):=by
  unfold iv544
  exact realBounds_mul iv538_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv545:ℝ:=iv543+iv544
theorem iv545_bound:realBounds iv545 (-862946293800171541/1000000000000000000:ℝ) (-1348353584062757/1562500000000000:ℝ):=by
  unfold iv545
  exact realBounds_add iv543_bound iv544_bound (by norm_num) (by norm_num)

noncomputable def iv546:ℝ:=iv542*iv152
theorem iv546_bound:realBounds iv546 (282487125421483691/1000000000000000000:ℝ) (282487125421497301/1000000000000000000:ℝ):=by
  unfold iv546
  exact realBounds_mul iv542_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv547:ℝ:=iv545*iv155
theorem iv547_bound:realBounds iv547 (178874057697459919/250000000000000000:ℝ) (178874057697465279/250000000000000000:ℝ):=by
  unfold iv547
  exact realBounds_mul iv545_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv548:ℝ:=-iv547
theorem iv548_bound:realBounds iv548 (-178874057697465279/250000000000000000:ℝ) (-178874057697459919/250000000000000000:ℝ):=by
  unfold iv548
  exact realBounds_neg iv547_bound (by norm_num) (by norm_num)

noncomputable def iv549:ℝ:=iv546+iv548
theorem iv549_bound:realBounds iv549 (-17320364214735097/40000000000000000:ℝ) (-3464072842946739/8000000000000000:ℝ):=by
  unfold iv549
  exact realBounds_add iv546_bound iv548_bound (by norm_num) (by norm_num)

noncomputable def iv550:ℝ:=iv542*iv155
theorem iv550_bound:realBounds iv550 (209478350902695293/500000000000000000:ℝ) (418956701805405491/1000000000000000000:ℝ):=by
  unfold iv550
  exact realBounds_mul iv542_bound iv155_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv551:ℝ:=iv545*iv152
theorem iv551_bound:realBounds iv551 (241216422382967697/500000000000000000:ℝ) (48243284476595593/100000000000000000:ℝ):=by
  unfold iv551
  exact realBounds_mul iv545_bound iv152_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv552:ℝ:=iv550+iv551
theorem iv552_bound:realBounds iv552 (45069477328566299/50000000000000000:ℝ) (901389546571361421/1000000000000000000:ℝ):=by
  unfold iv552
  exact realBounds_add iv550_bound iv551_bound (by norm_num) (by norm_num)

noncomputable def iv553:ℝ:=iv535+iv549
theorem iv553_bound:realBounds iv553 (-5145304340773090069/1000000000000000000:ℝ) (-5145304340772535949/1000000000000000000:ℝ):=by
  unfold iv553
  exact realBounds_add iv535_bound iv549_bound (by norm_num) (by norm_num)

noncomputable def iv554:ℝ:=iv536+iv552
theorem iv554_bound:realBounds iv554 (-18063634989625103/40000000000000000:ℝ) (-225795437370035941/500000000000000000:ℝ):=by
  unfold iv554
  exact realBounds_add iv536_bound iv552_bound (by norm_num) (by norm_num)

noncomputable def iv555:ℝ:=(-1:ℝ)*iv74
theorem iv555_bound:realBounds iv555 (214297250983947231/250000000000000000:ℝ) (171437800787158131/200000000000000000:ℝ):=by
  unfold iv555
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv74_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv556:ℝ:=(-1:ℝ)*iv84
theorem iv556_bound:realBounds iv556 (-515001952939568999/1000000000000000000:ℝ) (-103000390587913223/200000000000000000:ℝ):=by
  unfold iv556
  exact realBounds_mul (realBounds_exact (-1:ℝ)) iv84_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv557:ℝ:=iv555*iv117
theorem iv557_bound:realBounds iv557 (-419467678025278931/1000000000000000000:ℝ) (-10486691950631877/25000000000000000:ℝ):=by
  unfold iv557
  exact realBounds_mul iv555_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv558:ℝ:=iv556*iv120
theorem iv558_bound:realBounds iv558 (-449126001920027699/1000000000000000000:ℝ) (-89825200384004623/200000000000000000:ℝ):=by
  unfold iv558
  exact realBounds_mul iv556_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv559:ℝ:=-iv558
theorem iv559_bound:realBounds iv559 (89825200384004623/200000000000000000:ℝ) (449126001920027699/1000000000000000000:ℝ):=by
  unfold iv559
  exact realBounds_neg iv558_bound (by norm_num) (by norm_num)

noncomputable def iv560:ℝ:=iv557+iv559
theorem iv560_bound:realBounds iv560 (3707290486843023/125000000000000000:ℝ) (29658323894752619/1000000000000000000:ℝ):=by
  unfold iv560
  exact realBounds_add iv557_bound iv559_bound (by norm_num) (by norm_num)

noncomputable def iv561:ℝ:=iv555*iv120
theorem iv561_bound:realBounds iv561 (2336070450983469/3125000000000000:ℝ) (747542544314715033/1000000000000000000:ℝ):=by
  unfold iv561
  exact realBounds_mul iv555_bound iv120_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv562:ℝ:=iv556*iv117
theorem iv562_bound:realBounds iv562 (63004387709756513/250000000000000000:ℝ) (252017550839029269/1000000000000000000:ℝ):=by
  unfold iv562
  exact realBounds_mul iv556_bound iv117_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv563:ℝ:=iv561+iv562
theorem iv563_bound:realBounds iv563 (249890023788434033/250000000000000000:ℝ) (499780047576872151/500000000000000000:ℝ):=by
  unfold iv563
  exact realBounds_add iv561_bound iv562_bound (by norm_num) (by norm_num)

noncomputable def iv564:ℝ:=iv560*iv194
theorem iv564_bound:realBounds iv564 (-4145144857313943/250000000000000000:ℝ) (-3316115885850097/200000000000000000:ℝ):=by
  unfold iv564
  exact realBounds_mul iv560_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv565:ℝ:=iv563*iv197
theorem iv565_bound:realBounds iv565 (20719177012192163/25000000000000000:ℝ) (414383540243855673/500000000000000000:ℝ):=by
  unfold iv565
  exact realBounds_mul iv563_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv566:ℝ:=-iv565
theorem iv566_bound:realBounds iv566 (-414383540243855673/500000000000000000:ℝ) (-20719177012192163/25000000000000000:ℝ):=by
  unfold iv566
  exact realBounds_neg iv565_bound (by norm_num) (by norm_num)

noncomputable def iv567:ℝ:=iv564+iv566
theorem iv567_bound:realBounds iv567 (-422673829958483559/500000000000000000:ℝ) (-169069531983387401/200000000000000000:ℝ):=by
  unfold iv567
  exact realBounds_add iv564_bound iv566_bound (by norm_num) (by norm_num)

noncomputable def iv568:ℝ:=iv560*iv197
theorem iv568_bound:realBounds iv568 (24590660056937203/1000000000000000000:ℝ) (24590660056944733/1000000000000000000:ℝ):=by
  unfold iv568
  exact realBounds_mul iv560_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv569:ℝ:=iv563*iv194
theorem iv569_bound:realBounds iv569 (-55880722089434693/100000000000000000:ℝ) (-558807220894323149/1000000000000000000:ℝ):=by
  unfold iv569
  exact realBounds_mul iv563_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv570:ℝ:=iv568+iv569
theorem iv570_bound:realBounds iv570 (-534216560837409727/1000000000000000000:ℝ) (-33388535052336151/62500000000000000:ℝ):=by
  unfold iv570
  exact realBounds_add iv568_bound iv569_bound (by norm_num) (by norm_num)

noncomputable def iv571:ℝ:=iv553+iv567
theorem iv571_bound:realBounds iv571 (-5990652000690057187/1000000000000000000:ℝ) (-2995326000344736477/500000000000000000:ℝ):=by
  unfold iv571
  exact realBounds_add iv553_bound iv567_bound (by norm_num) (by norm_num)

noncomputable def iv572:ℝ:=iv554+iv570
theorem iv572_bound:realBounds iv572 (-492903717789018651/500000000000000000:ℝ) (-492903717788725149/500000000000000000:ℝ):=by
  unfold iv572
  exact realBounds_add iv554_bound iv570_bound (by norm_num) (by norm_num)

noncomputable def iv573:ℝ:=iv74*iv124
theorem iv573_bound:realBounds iv573 (-25155603017035611/62500000000000000:ℝ) (-40248964827256387/100000000000000000:ℝ):=by
  unfold iv573
  exact realBounds_mul iv74_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv574:ℝ:=iv84*iv127
theorem iv574_bound:realBounds iv574 (11367483891580499/25000000000000000:ℝ) (454699355663225973/1000000000000000000:ℝ):=by
  unfold iv574
  exact realBounds_mul iv84_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv575:ℝ:=-iv574
theorem iv575_bound:realBounds iv575 (-454699355663225973/1000000000000000000:ℝ) (-11367483891580499/25000000000000000:ℝ):=by
  unfold iv575
  exact realBounds_neg iv574_bound (by norm_num) (by norm_num)

noncomputable def iv576:ℝ:=iv573+iv575
theorem iv576_bound:realBounds iv576 (-857189003935795749/1000000000000000000:ℝ) (-85718900393578383/100000000000000000:ℝ):=by
  unfold iv576
  exact realBounds_add iv573_bound iv575_bound (by norm_num) (by norm_num)

noncomputable def iv577:ℝ:=iv74*iv127
theorem iv577_bound:realBounds iv577 (-37840952402848637/50000000000000000:ℝ) (-378409524028482721/500000000000000000:ℝ):=by
  unfold iv577
  exact realBounds_mul iv74_bound iv127_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv578:ℝ:=iv84*iv124
theorem iv578_bound:realBounds iv578 (241817095117399327/1000000000000000000:ℝ) (241817095117403741/1000000000000000000:ℝ):=by
  unfold iv578
  exact realBounds_mul iv84_bound iv124_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv579:ℝ:=iv577+iv578
theorem iv579_bound:realBounds iv579 (-515001952939573413/1000000000000000000:ℝ) (-515001952939561701/1000000000000000000:ℝ):=by
  unfold iv579
  exact realBounds_add iv577_bound iv578_bound (by norm_num) (by norm_num)

noncomputable def iv580:ℝ:=iv576*iv173
theorem iv580_bound:realBounds iv580 (446653796181068867/1000000000000000000:ℝ) (223326898090542411/500000000000000000:ℝ):=by
  unfold iv580
  exact realBounds_mul iv576_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv581:ℝ:=iv579*iv176
theorem iv581_bound:realBounds iv581 (439561964283615629/1000000000000000000:ℝ) (4395619642836311/10000000000000000:ℝ):=by
  unfold iv581
  exact realBounds_mul iv579_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv582:ℝ:=-iv581
theorem iv582_bound:realBounds iv582 (-4395619642836311/10000000000000000:ℝ) (-439561964283615629/1000000000000000000:ℝ):=by
  unfold iv582
  exact realBounds_neg iv581_bound (by norm_num) (by norm_num)

noncomputable def iv583:ℝ:=iv580+iv582
theorem iv583_bound:realBounds iv583 (7091831897437767/1000000000000000000:ℝ) (7091831897469193/1000000000000000000:ℝ):=by
  unfold iv583
  exact realBounds_add iv580_bound iv582_bound (by norm_num) (by norm_num)

noncomputable def iv584:ℝ:=iv576*iv176
theorem iv584_bound:realBounds iv584 (731623793233551419/1000000000000000000:ℝ) (146324758646714141/200000000000000000:ℝ):=by
  unfold iv584
  exact realBounds_mul iv576_bound iv176_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv585:ℝ:=iv579*iv173
theorem iv585_bound:realBounds iv585 (134175529705203667/500000000000000000:ℝ) (268351059410419291/1000000000000000000:ℝ):=by
  unfold iv585
  exact realBounds_mul iv579_bound iv173_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv586:ℝ:=iv584+iv585
theorem iv586_bound:realBounds iv586 (999974852643958753/1000000000000000000:ℝ) (249993713160997499/250000000000000000:ℝ):=by
  unfold iv586
  exact realBounds_add iv584_bound iv585_bound (by norm_num) (by norm_num)

noncomputable def iv587:ℝ:=iv571+iv583
theorem iv587_bound:realBounds iv587 (-299178008439630971/50000000000000000:ℝ) (-5983560168792003761/1000000000000000000:ℝ):=by
  unfold iv587
  exact realBounds_add iv571_bound iv583_bound (by norm_num) (by norm_num)

noncomputable def iv588:ℝ:=iv572+iv586
theorem iv588_bound:realBounds iv588 (14167417065921451/1000000000000000000:ℝ) (7083708533269849/500000000000000000:ℝ):=by
  unfold iv588
  exact realBounds_add iv572_bound iv586_bound (by norm_num) (by norm_num)

noncomputable def iv589:ℝ:=iv78*iv110
theorem iv589_bound:realBounds iv589 (59314884917800893/250000000000000000:ℝ) (237259539671207387/1000000000000000000:ℝ):=by
  unfold iv589
  exact realBounds_mul iv78_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv590:ℝ:=iv88*iv113
theorem iv590_bound:realBounds iv590 (-761902205463962643/1000000000000000000:ℝ) (-761902205463955939/1000000000000000000:ℝ):=by
  unfold iv590
  exact realBounds_mul iv88_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv591:ℝ:=-iv590
theorem iv591_bound:realBounds iv591 (761902205463955939/1000000000000000000:ℝ) (761902205463962643/1000000000000000000:ℝ):=by
  unfold iv591
  exact realBounds_neg iv590_bound (by norm_num) (by norm_num)

noncomputable def iv592:ℝ:=iv589+iv591
theorem iv592_bound:realBounds iv592 (999161745135159511/1000000000000000000:ℝ) (99916174513517003/100000000000000000:ℝ):=by
  unfold iv592
  exact realBounds_add iv589_bound iv591_bound (by norm_num) (by norm_num)

noncomputable def iv593:ℝ:=iv78*iv113
theorem iv593_bound:realBounds iv593 (-446129583026685181/1000000000000000000:ℝ) (-111532395756670063/250000000000000000:ℝ):=by
  unfold iv593
  exact realBounds_mul iv78_bound iv113_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv594:ℝ:=iv88*iv110
theorem iv594_bound:realBounds iv594 (25324560035402637/62500000000000000:ℝ) (81038592113289559/200000000000000000:ℝ):=by
  unfold iv594
  exact realBounds_mul iv88_bound iv110_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv595:ℝ:=iv593+iv594
theorem iv595_bound:realBounds iv595 (-40936622460242989/1000000000000000000:ℝ) (-40936622460232457/1000000000000000000:ℝ):=by
  unfold iv595
  exact realBounds_add iv593_bound iv594_bound (by norm_num) (by norm_num)

noncomputable def iv596:ℝ:=iv592*iv194
theorem iv596_bound:realBounds iv596 (-111716904412245657/200000000000000000:ℝ) (-279292261030601599/500000000000000000:ℝ):=by
  unfold iv596
  exact realBounds_mul iv592_bound iv194_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv597:ℝ:=iv595*iv197
theorem iv597_bound:realBounds iv597 (-33941856268466667/1000000000000000000:ℝ) (-16970928134228597/500000000000000000:ℝ):=by
  unfold iv597
  exact realBounds_mul iv595_bound iv197_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv598:ℝ:=-iv597
theorem iv598_bound:realBounds iv598 (16970928134228597/500000000000000000:ℝ) (33941856268466667/1000000000000000000:ℝ):=by
  unfold iv598
  exact realBounds_neg iv597_bound (by norm_num) (by norm_num)

noncomputable def iv599:ℝ:=iv596+iv598
theorem iv599_bound:realBounds iv599 (-524642665792771091/1000000000000000000:ℝ) (-524642665792736531/1000000000000000000:ℝ):=by
  unfold iv599
  exact realBounds_add iv596_bound iv598_bound (by norm_num) (by norm_num)

end R533.Actual
