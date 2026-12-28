module
public import R533.ActualSecondIntervalData22

@[expose] public section
namespace R533.Actual
noncomputable def iv2300:ℝ:=iv2106*iv2106
theorem iv2300_bound:realBounds iv2300 (1089/10000:ℝ) (1089/10000:ℝ):=by
  unfold iv2300
  exact realBounds_mul iv2106_bound iv2106_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2301:ℝ:=iv2299+iv2300
theorem iv2301_bound:realBounds iv2301 (108981/1000000:ℝ) (108981/1000000:ℝ):=by
  unfold iv2301
  exact realBounds_add iv2299_bound iv2300_bound (by norm_num) (by norm_num)

noncomputable def iv2302:ℝ:=iv2298*iv2301
theorem iv2302_bound:realBounds iv2302 (209595394770998031/1000000000000000000:ℝ) (41919078954468703/200000000000000000:ℝ):=by
  unfold iv2302
  exact realBounds_mul iv2298_bound iv2301_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2303:ℝ:=iv2294+iv2302
theorem iv2303_bound:realBounds iv2303 (522672898513453411/1000000000000000000:ℝ) (52267289851660579/100000000000000000:ℝ):=by
  unfold iv2303
  exact realBounds_add iv2294_bound iv2302_bound (by norm_num) (by norm_num)

noncomputable def iv2304:ℝ:=iv2303*(100:ℝ)
theorem iv2304_bound:realBounds iv2304 (522672898513453411/10000000000000000:ℝ) (52267289851660579/1000000000000000:ℝ):=by
  unfold iv2304
  exact realBounds_mul iv2303_bound (realBounds_exact (100:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivRQuad0:ℝ:=iv2304
theorem ivRQuad0_bound:realBounds ivRQuad0 (522672898513453411/10000000000000000:ℝ) (52267289851660579/1000000000000000:ℝ):=iv2304_bound

theorem ivRQuad0_bound_raw:iv2304 < (54:ℝ):=realBounds_lt iv2304_bound (by norm_num)

noncomputable def iv2307:ℝ:=iv1275*(-1:ℝ)
theorem iv2307_bound:realBounds iv2307 (5940441266286749/100000000000000000:ℝ) (59404412662918407/1000000000000000000:ℝ):=by
  unfold iv2307
  exact realBounds_mul iv1275_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2308:ℝ:=iv1280*(-1:ℝ)
theorem iv2308_bound:realBounds iv2308 (3865845599739627/15625000000000000:ℝ) (123707059191708797/500000000000000000:ℝ):=by
  unfold iv2308
  exact realBounds_mul iv1280_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2309:ℝ:=iv1351*(-1:ℝ)
theorem iv2309_bound:realBounds iv2309 (-13035789336484909/50000000000000000:ℝ) (-32589473341201891/125000000000000000:ℝ):=by
  unfold iv2309
  exact realBounds_mul iv1351_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2310:ℝ:=iv1356*(-1:ℝ)
theorem iv2310_bound:realBounds iv2310 (-38165339458287657/250000000000000000:ℝ) (-76330678916542661/500000000000000000:ℝ):=by
  unfold iv2310
  exact realBounds_mul iv1356_bound (realBounds_exact (-1:ℝ)) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2311:ℝ:=iv1121+iv1197
theorem iv2311_bound:realBounds iv2311 (764047474192227699/1000000000000000000:ℝ) (382023737096237267/500000000000000000:ℝ):=by
  unfold iv2311
  exact realBounds_add iv1121_bound iv1197_bound (by norm_num) (by norm_num)

noncomputable def iv2312:ℝ:=iv2311+iv2307
theorem iv2312_bound:realBounds iv2312 (823451886855095189/1000000000000000000:ℝ) (823451886855392941/1000000000000000000:ℝ):=by
  unfold iv2312
  exact realBounds_add iv2311_bound iv2307_bound (by norm_num) (by norm_num)

noncomputable def iv2313:ℝ:=iv2312+iv2309
theorem iv2313_bound:realBounds iv2313 (562736100125397009/1000000000000000000:ℝ) (562736100125777813/1000000000000000000:ℝ):=by
  unfold iv2313
  exact realBounds_add iv2312_bound iv2309_bound (by norm_num) (by norm_num)

noncomputable def iv2314:ℝ:=iv1126+iv1202
theorem iv2314_bound:realBounds iv2314 (-64886283129480019/500000000000000000:ℝ) (-12977256625880081/100000000000000000:ℝ):=by
  unfold iv2314
  exact realBounds_add iv1126_bound iv1202_bound (by norm_num) (by norm_num)

noncomputable def iv2315:ℝ:=iv2314+iv2308
theorem iv2315_bound:realBounds iv2315 (11764155212437609/100000000000000000:ℝ) (7352597007788549/62500000000000000:ℝ):=by
  unfold iv2315
  exact realBounds_add iv2314_bound iv2308_bound (by norm_num) (by norm_num)

noncomputable def iv2316:ℝ:=iv2315+iv2310
theorem iv2316_bound:realBounds iv2316 (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=by
  unfold iv2316
  exact realBounds_add iv2315_bound iv2310_bound (by norm_num) (by norm_num)

noncomputable def ivWeight1Re:ℝ:=iv2313
theorem ivWeight1Re_bound:realBounds ivWeight1Re (562736100125397009/1000000000000000000:ℝ) (562736100125777813/1000000000000000000:ℝ):=iv2313_bound

noncomputable def ivWeight1Im:ℝ:=iv2316
theorem ivWeight1Im_bound:realBounds ivWeight1Im (-17509902854387269/500000000000000000:ℝ) (-17509902854234269/500000000000000000:ℝ):=iv2316_bound

noncomputable def iv2319:ℝ:=-iv2316
theorem iv2319_bound:realBounds iv2319 (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=by
  unfold iv2319
  exact realBounds_neg iv2316_bound (by norm_num) (by norm_num)

noncomputable def iv2320:ℝ:=iv1121*iv2313
theorem iv2320_bound:realBounds iv2320 (251063288267208823/1000000000000000000:ℝ) (125531644133727453/500000000000000000:ℝ):=by
  unfold iv2320
  exact realBounds_mul iv1121_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2321:ℝ:=iv1126*iv2319
theorem iv2321_bound:realBounds iv2321 (17023229903149/10000000000000000:ℝ) (851161495166121/500000000000000000:ℝ):=by
  unfold iv2321
  exact realBounds_mul iv1126_bound iv2319_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2322:ℝ:=-iv2321
theorem iv2322_bound:realBounds iv2322 (-851161495166121/500000000000000000:ℝ) (-17023229903149/10000000000000000:ℝ):=by
  unfold iv2322
  exact realBounds_neg iv2321_bound (by norm_num) (by norm_num)

noncomputable def iv2323:ℝ:=iv2320+iv2322
theorem iv2323_bound:realBounds iv2323 (249360965276876581/1000000000000000000:ℝ) (124680482638570003/500000000000000000:ℝ):=by
  unfold iv2323
  exact realBounds_add iv2320_bound iv2322_bound (by norm_num) (by norm_num)

noncomputable def iv2324:ℝ:=iv1121*iv2319
theorem iv2324_bound:realBounds iv2324 (7811998886945123/500000000000000000:ℝ) (15623997774031509/1000000000000000000:ℝ):=by
  unfold iv2324
  exact realBounds_mul iv1121_bound iv2319_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2325:ℝ:=iv1126*iv2313
theorem iv2325_bound:realBounds iv2325 (27354766291349127/1000000000000000000:ℝ) (13677383145703637/500000000000000000:ℝ):=by
  unfold iv2325
  exact realBounds_mul iv1126_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2326:ℝ:=iv2324+iv2325
theorem iv2326_bound:realBounds iv2326 (42978764065239373/1000000000000000000:ℝ) (42978764065438783/1000000000000000000:ℝ):=by
  unfold iv2326
  exact realBounds_add iv2324_bound iv2325_bound (by norm_num) (by norm_num)

noncomputable def iv2327:ℝ:=iv2313*iv2313
theorem iv2327_bound:realBounds iv2327 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2327
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2328:ℝ:=iv2316*iv2316
theorem iv2328_bound:realBounds iv2328 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2328
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2329:ℝ:=iv2327+iv2328
theorem iv2329_bound:realBounds iv2329 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2329
  exact realBounds_add iv2327_bound iv2328_bound (by norm_num) (by norm_num)

noncomputable def iv2330:ℝ:=1/iv2329
theorem iv2330_bound:realBounds iv2330 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2330
  exact realBounds_inv iv2329_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2331:ℝ:=iv2323*iv2330
theorem iv2331_bound:realBounds iv2331 (392202413816443067/500000000000000000:ℝ) (784404827634825187/1000000000000000000:ℝ):=by
  unfold iv2331
  exact realBounds_mul iv2323_bound iv2330_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2332:ℝ:=iv2313*iv2313
theorem iv2332_bound:realBounds iv2332 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2332
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2333:ℝ:=iv2316*iv2316
theorem iv2333_bound:realBounds iv2333 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2333
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2334:ℝ:=iv2332+iv2333
theorem iv2334_bound:realBounds iv2334 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2334
  exact realBounds_add iv2332_bound iv2333_bound (by norm_num) (by norm_num)

noncomputable def iv2335:ℝ:=1/iv2334
theorem iv2335_bound:realBounds iv2335 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2335
  exact realBounds_inv iv2334_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2336:ℝ:=iv2326*iv2335
theorem iv2336_bound:realBounds iv2336 (135196581313501909/1000000000000000000:ℝ) (135196581314320571/1000000000000000000:ℝ):=by
  unfold iv2336
  exact realBounds_mul iv2326_bound iv2335_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2337:ℝ:=-iv2316
theorem iv2337_bound:realBounds iv2337 (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=by
  unfold iv2337
  exact realBounds_neg iv2316_bound (by norm_num) (by norm_num)

noncomputable def iv2338:ℝ:=iv1197*iv2313
theorem iv2338_bound:realBounds iv2338 (178893807670385309/1000000000000000000:ℝ) (44723451917642271/250000000000000000:ℝ):=by
  unfold iv2338
  exact realBounds_mul iv1197_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2339:ℝ:=iv1202*iv2337
theorem iv2339_bound:realBounds iv2339 (-3123466523523813/500000000000000000:ℝ) (-624693304698993/100000000000000000:ℝ):=by
  unfold iv2339
  exact realBounds_mul iv1202_bound iv2337_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2340:ℝ:=-iv2339
theorem iv2340_bound:realBounds iv2340 (624693304698993/100000000000000000:ℝ) (3123466523523813/500000000000000000:ℝ):=by
  unfold iv2340
  exact realBounds_neg iv2339_bound (by norm_num) (by norm_num)

noncomputable def iv2341:ℝ:=iv2338+iv2340
theorem iv2341_bound:realBounds iv2341 (185140740717375239/1000000000000000000:ℝ) (18514074071761671/100000000000000000:ℝ):=by
  unfold iv2341
  exact realBounds_add iv2338_bound iv2340_bound (by norm_num) (by norm_num)

noncomputable def iv2342:ℝ:=iv1197*iv2337
theorem iv2342_bound:realBounds iv2342 (11132796324367697/1000000000000000000:ℝ) (5566398162234439/500000000000000000:ℝ):=by
  unfold iv2342
  exact realBounds_mul iv1197_bound iv2337_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2343:ℝ:=iv1202*iv2313
theorem iv2343_bound:realBounds iv2343 (-10038247413124891/100000000000000000:ℝ) (-25095618532782753/250000000000000000:ℝ):=by
  unfold iv2343
  exact realBounds_mul iv1202_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2344:ℝ:=iv2342+iv2343
theorem iv2344_bound:realBounds iv2344 (-89249677806881213/1000000000000000000:ℝ) (-44624838903331067/500000000000000000:ℝ):=by
  unfold iv2344
  exact realBounds_add iv2342_bound iv2343_bound (by norm_num) (by norm_num)

noncomputable def iv2345:ℝ:=iv2313*iv2313
theorem iv2345_bound:realBounds iv2345 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2345
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2346:ℝ:=iv2316*iv2316
theorem iv2346_bound:realBounds iv2346 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2346
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2347:ℝ:=iv2345+iv2346
theorem iv2347_bound:realBounds iv2347 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2347
  exact realBounds_add iv2345_bound iv2346_bound (by norm_num) (by norm_num)

noncomputable def iv2348:ℝ:=1/iv2347
theorem iv2348_bound:realBounds iv2348 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2348
  exact realBounds_inv iv2347_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2349:ℝ:=iv2341*iv2348
theorem iv2349_bound:realBounds iv2349 (72798729067813141/125000000000000000:ℝ) (145597458136022287/250000000000000000:ℝ):=by
  unfold iv2349
  exact realBounds_mul iv2341_bound iv2348_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2350:ℝ:=iv2313*iv2313
theorem iv2350_bound:realBounds iv2350 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2350
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2351:ℝ:=iv2316*iv2316
theorem iv2351_bound:realBounds iv2351 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2351
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2352:ℝ:=iv2350+iv2351
theorem iv2352_bound:realBounds iv2352 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2352
  exact realBounds_add iv2350_bound iv2351_bound (by norm_num) (by norm_num)

noncomputable def iv2353:ℝ:=1/iv2352
theorem iv2353_bound:realBounds iv2353 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2353
  exact realBounds_inv iv2352_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2354:ℝ:=iv2344*iv2353
theorem iv2354_bound:realBounds iv2354 (-140374573179012843/500000000000000000:ℝ) (-70187286589234777/250000000000000000:ℝ):=by
  unfold iv2354
  exact realBounds_mul iv2344_bound iv2353_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2355:ℝ:=-iv2316
theorem iv2355_bound:realBounds iv2355 (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=by
  unfold iv2355
  exact realBounds_neg iv2316_bound (by norm_num) (by norm_num)

noncomputable def iv2356:ℝ:=iv2307*iv2313
theorem iv2356_bound:realBounds iv2356 (33429007512141801/1000000000000000000:ℝ) (33429007512193077/1000000000000000000:ℝ):=by
  unfold iv2356
  exact realBounds_mul iv2307_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2357:ℝ:=iv2308*iv2355
theorem iv2357_bound:realBounds iv2357 (1732878871063293/200000000000000000:ℝ) (8664394355395027/1000000000000000000:ℝ):=by
  unfold iv2357
  exact realBounds_mul iv2308_bound iv2355_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2358:ℝ:=-iv2357
theorem iv2358_bound:realBounds iv2358 (-8664394355395027/1000000000000000000:ℝ) (-1732878871063293/200000000000000000:ℝ):=by
  unfold iv2358
  exact realBounds_neg iv2357_bound (by norm_num) (by norm_num)

noncomputable def iv2359:ℝ:=iv2356+iv2358
theorem iv2359_bound:realBounds iv2359 (12382306578373387/500000000000000000:ℝ) (6191153289219153/250000000000000000:ℝ):=by
  unfold iv2359
  exact realBounds_add iv2356_bound iv2358_bound (by norm_num) (by norm_num)

noncomputable def iv2360:ℝ:=iv2307*iv2355
theorem iv2360_bound:realBounds iv2360 (2080330989679307/1000000000000000000:ℝ) (2080330989699269/1000000000000000000:ℝ):=by
  unfold iv2360
  exact realBounds_mul iv2307_bound iv2355_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2361:ℝ:=iv2308*iv2313
theorem iv2361_bound:realBounds iv2361 (34807214023750467/250000000000000000:ℝ) (139228856095141929/1000000000000000000:ℝ):=by
  unfold iv2361
  exact realBounds_mul iv2308_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2362:ℝ:=iv2360+iv2361
theorem iv2362_bound:realBounds iv2362 (5652367483387247/40000000000000000:ℝ) (70654593542420599/500000000000000000:ℝ):=by
  unfold iv2362
  exact realBounds_add iv2360_bound iv2361_bound (by norm_num) (by norm_num)

noncomputable def iv2363:ℝ:=iv2313*iv2313
theorem iv2363_bound:realBounds iv2363 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2363
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2364:ℝ:=iv2316*iv2316
theorem iv2364_bound:realBounds iv2364 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2364
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2365:ℝ:=iv2363+iv2364
theorem iv2365_bound:realBounds iv2365 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2365
  exact realBounds_add iv2363_bound iv2364_bound (by norm_num) (by norm_num)

noncomputable def iv2366:ℝ:=1/iv2365
theorem iv2366_bound:realBounds iv2366 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2366
  exact realBounds_inv iv2365_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2367:ℝ:=iv2359*iv2366
theorem iv2367_bound:realBounds iv2367 (77901054373302091/1000000000000000000:ℝ) (15580210874764159/200000000000000000:ℝ):=by
  unfold iv2367
  exact realBounds_mul iv2359_bound iv2366_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2368:ℝ:=iv2313*iv2313
theorem iv2368_bound:realBounds iv2368 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2368
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2369:ℝ:=iv2316*iv2316
theorem iv2369_bound:realBounds iv2369 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2369
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2370:ℝ:=iv2368+iv2369
theorem iv2370_bound:realBounds iv2370 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2370
  exact realBounds_add iv2368_bound iv2369_bound (by norm_num) (by norm_num)

noncomputable def iv2371:ℝ:=1/iv2370
theorem iv2371_bound:realBounds iv2371 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2371
  exact realBounds_inv iv2370_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2372:ℝ:=iv2362*iv2371
theorem iv2372_bound:realBounds iv2372 (111127666287933241/250000000000000000:ℝ) (222255332576432797/500000000000000000:ℝ):=by
  unfold iv2372
  exact realBounds_mul iv2362_bound iv2371_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2373:ℝ:=-iv2316
theorem iv2373_bound:realBounds iv2373 (17509902854234269/500000000000000000:ℝ) (17509902854387269/500000000000000000:ℝ):=by
  unfold iv2373
  exact realBounds_neg iv2316_bound (by norm_num) (by norm_num)

noncomputable def iv2374:ℝ:=iv2309*iv2313
theorem iv2374_bound:realBounds iv2374 (-14671418506549437/100000000000000000:ℝ) (-146714185065348351/1000000000000000000:ℝ):=by
  unfold iv2374
  exact realBounds_mul iv2309_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2375:ℝ:=iv2310*iv2373
theorem iv2375_bound:realBounds iv2375 (-5346171090554641/1000000000000000000:ℝ) (-5346171090505639/1000000000000000000:ℝ):=by
  unfold iv2375
  exact realBounds_mul iv2310_bound iv2373_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2376:ℝ:=-iv2375
theorem iv2376_bound:realBounds iv2376 (5346171090505639/1000000000000000000:ℝ) (5346171090554641/1000000000000000000:ℝ):=by
  unfold iv2376
  exact realBounds_neg iv2375_bound (by norm_num) (by norm_num)

noncomputable def iv2377:ℝ:=iv2374+iv2376
theorem iv2377_bound:realBounds iv2377 (-141368013974988731/1000000000000000000:ℝ) (-14136801397479371/100000000000000000:ℝ):=by
  unfold iv2377
  exact realBounds_add iv2374_bound iv2376_bound (by norm_num) (by norm_num)

noncomputable def iv2378:ℝ:=iv2309*iv2373
theorem iv2378_bound:realBounds iv2378 (-913021619648433/100000000000000000:ℝ) (-9130216196401641/1000000000000000000:ℝ):=by
  unfold iv2378
  exact realBounds_mul iv2309_bound iv2373_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2379:ℝ:=iv2310*iv2313
theorem iv2379_bound:realBounds iv2379 (-85908057146933047/1000000000000000000:ℝ) (-42954028573419081/500000000000000000:ℝ):=by
  unfold iv2379
  exact realBounds_mul iv2310_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2380:ℝ:=iv2378+iv2379
theorem iv2380_bound:realBounds iv2380 (-95038273343417377/1000000000000000000:ℝ) (-95038273343239803/1000000000000000000:ℝ):=by
  unfold iv2380
  exact realBounds_add iv2378_bound iv2379_bound (by norm_num) (by norm_num)

noncomputable def iv2381:ℝ:=iv2313*iv2313
theorem iv2381_bound:realBounds iv2381 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2381
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2382:ℝ:=iv2316*iv2316
theorem iv2382_bound:realBounds iv2382 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2382
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2383:ℝ:=iv2381+iv2382
theorem iv2383_bound:realBounds iv2383 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2383
  exact realBounds_add iv2381_bound iv2382_bound (by norm_num) (by norm_num)

noncomputable def iv2384:ℝ:=1/iv2383
theorem iv2384_bound:realBounds iv2384 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2384
  exact realBounds_inv iv2383_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2385:ℝ:=iv2377*iv2384
theorem iv2385_bound:realBounds iv2385 (-222347857275667867/500000000000000000:ℝ) (-444695714550092751/1000000000000000000:ℝ):=by
  unfold iv2385
  exact realBounds_mul iv2377_bound iv2384_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2386:ℝ:=iv2313*iv2313
theorem iv2386_bound:realBounds iv2386 (316671918384340847/1000000000000000000:ℝ) (39583989798096179/125000000000000000:ℝ):=by
  unfold iv2386
  exact realBounds_mul iv2313_bound iv2313_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2387:ℝ:=iv2316*iv2316
theorem iv2387_bound:realBounds iv2387 (245277358371777/200000000000000000:ℝ) (613193395940159/500000000000000000:ℝ):=by
  unfold iv2387
  exact realBounds_mul iv2316_bound iv2316_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def iv2388:ℝ:=iv2386+iv2387
theorem iv2388_bound:realBounds iv2388 (79474576294049933/250000000000000000:ℝ) (1271593220706599/4000000000000000:ℝ):=by
  unfold iv2388
  exact realBounds_add iv2386_bound iv2387_bound (by norm_num) (by norm_num)

noncomputable def iv2389:ℝ:=1/iv2388
theorem iv2389_bound:realBounds iv2389 (3145660054539516773/1000000000000000000:ℝ) (1572830027271984891/500000000000000000:ℝ):=by
  unfold iv2389
  exact realBounds_inv iv2388_bound (by norm_num) (by norm_num) (by norm_num)

noncomputable def iv2390:ℝ:=iv2380*iv2389
theorem iv2390_bound:realBounds iv2390 (-37369762513652377/125000000000000000:ℝ) (-298958100108237221/1000000000000000000:ℝ):=by
  unfold iv2390
  exact realBounds_mul iv2380_bound iv2389_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

noncomputable def ivR10Re:ℝ:=iv2331
theorem ivR10Re_bound:realBounds ivR10Re (392202413816443067/500000000000000000:ℝ) (784404827634825187/1000000000000000000:ℝ):=iv2331_bound

noncomputable def ivR10Im:ℝ:=iv2336
theorem ivR10Im_bound:realBounds ivR10Im (135196581313501909/1000000000000000000:ℝ) (135196581314320571/1000000000000000000:ℝ):=iv2336_bound

noncomputable def ivR11Re:ℝ:=iv2349
theorem ivR11Re_bound:realBounds ivR11Re (72798729067813141/125000000000000000:ℝ) (145597458136022287/250000000000000000:ℝ):=iv2349_bound

noncomputable def ivR11Im:ℝ:=iv2354
theorem ivR11Im_bound:realBounds ivR11Im (-140374573179012843/500000000000000000:ℝ) (-70187286589234777/250000000000000000:ℝ):=iv2354_bound

noncomputable def ivR12Re:ℝ:=iv2367
theorem ivR12Re_bound:realBounds ivR12Re (77901054373302091/1000000000000000000:ℝ) (15580210874764159/200000000000000000:ℝ):=iv2367_bound

noncomputable def ivR12Im:ℝ:=iv2372
theorem ivR12Im_bound:realBounds ivR12Im (111127666287933241/250000000000000000:ℝ) (222255332576432797/500000000000000000:ℝ):=iv2372_bound

noncomputable def ivR13Re:ℝ:=iv2385
theorem ivR13Re_bound:realBounds ivR13Re (-222347857275667867/500000000000000000:ℝ) (-444695714550092751/1000000000000000000:ℝ):=iv2385_bound

noncomputable def ivR13Im:ℝ:=iv2390
theorem ivR13Im_bound:realBounds ivR13Im (-37369762513652377/125000000000000000:ℝ) (-298958100108237221/1000000000000000000:ℝ):=iv2390_bound

noncomputable def iv2399:ℝ:=iv2331*iv2092
theorem iv2399_bound:realBounds iv2399 (182766324838462469/1000000000000000000:ℝ) (182766324838914269/1000000000000000000:ℝ):=by
  unfold iv2399
  exact realBounds_mul iv2331_bound iv2092_bound (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds]) (by norm_num [realBounds])

end R533.Actual
