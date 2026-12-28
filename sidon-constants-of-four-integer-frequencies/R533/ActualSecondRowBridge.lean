module
public import R533.ActualSecondRootMoments

@[expose] public section
namespace R533.Actual
open Complex Finset Real
open scoped BigOperators
noncomputable section

theorem numericSecondWeight_entry_0:numericSecondWeight 0=∑i,numericSecondInv 0 i*numericSecondSign i:=by
  rw[Fin.sum_univ_four]
  change (secondPair ivWeight0Re ivWeight0Im)=(secondPair ivInv00Re ivInv00Im)*(1:ℂ)+(secondPair ivInv01Re ivInv01Im)*(1:ℂ)+(secondPair ivInv02Re ivInv02Im)*(-1:ℂ)+(secondPair ivInv03Re ivInv03Im)*(-1:ℂ)
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2135,iv2136,iv2137,iv2138,iv2139,iv2140,iv2141,iv2142,iv2143,iv2144,ivInv00Im,ivInv00Re,ivInv01Im,ivInv01Re,ivInv02Im,ivInv02Re,ivInv03Im,ivInv03Re,ivWeight0Im,ivWeight0Re] <;> ring

theorem numericSecondWeight_entry_1:numericSecondWeight 1=∑i,numericSecondInv 1 i*numericSecondSign i:=by
  rw[Fin.sum_univ_four]
  change (secondPair ivWeight1Re ivWeight1Im)=(secondPair ivInv10Re ivInv10Im)*(1:ℂ)+(secondPair ivInv11Re ivInv11Im)*(1:ℂ)+(secondPair ivInv12Re ivInv12Im)*(-1:ℂ)+(secondPair ivInv13Re ivInv13Im)*(-1:ℂ)
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2307,iv2308,iv2309,iv2310,iv2311,iv2312,iv2313,iv2314,iv2315,iv2316,ivInv10Im,ivInv10Re,ivInv11Im,ivInv11Re,ivInv12Im,ivInv12Re,ivInv13Im,ivInv13Re,ivWeight1Im,ivWeight1Re] <;> ring

theorem numericSecondWeight_entry_2:numericSecondWeight 2=∑i,numericSecondInv 2 i*numericSecondSign i:=by
  rw[Fin.sum_univ_four]
  change (secondPair ivWeight2Re ivWeight2Im)=(secondPair ivInv20Re ivInv20Im)*(1:ℂ)+(secondPair ivInv21Re ivInv21Im)*(1:ℂ)+(secondPair ivInv22Re ivInv22Im)*(-1:ℂ)+(secondPair ivInv23Re ivInv23Im)*(-1:ℂ)
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2479,iv2480,iv2481,iv2482,iv2483,iv2484,iv2485,iv2486,iv2487,iv2488,ivInv20Im,ivInv20Re,ivInv21Im,ivInv21Re,ivInv22Im,ivInv22Re,ivInv23Im,ivInv23Re,ivWeight2Im,ivWeight2Re] <;> ring

theorem numericSecondWeight_entry_3:numericSecondWeight 3=∑i,numericSecondInv 3 i*numericSecondSign i:=by
  rw[Fin.sum_univ_four]
  change (secondPair ivWeight3Re ivWeight3Im)=(secondPair ivInv30Re ivInv30Im)*(1:ℂ)+(secondPair ivInv31Re ivInv31Im)*(1:ℂ)+(secondPair ivInv32Re ivInv32Im)*(-1:ℂ)+(secondPair ivInv33Re ivInv33Im)*(-1:ℂ)
  apply Complex.ext <;> simp only[secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2651,iv2652,iv2653,iv2654,iv2655,iv2656,iv2657,iv2658,iv2659,iv2660,ivInv30Im,ivInv30Re,ivInv31Im,ivInv31Re,ivInv32Im,ivInv32Re,ivInv33Im,ivInv33Re,ivWeight3Im,ivWeight3Re] <;> ring

theorem numericSecondWeight_actual(j:Fin 4):numericSecondWeight j=∑i,numericSecondInv j i*numericSecondSign i:=by
  fin_cases j
  all_goals first | exact numericSecondWeight_entry_0 | exact numericSecondWeight_entry_1 | exact numericSecondWeight_entry_2 | exact numericSecondWeight_entry_3

theorem numericSecondWeight_ne_zero(j:Fin 4):numericSecondWeight j≠0:=by
  fin_cases j
  · change (secondPair ivWeight0Re ivWeight0Im)≠0
    intro h
    have H:=congrArg Complex.re h
    simp only[secondPair_re,Complex.zero_re] at H
    have H1:=ivWeight0Re_bound.1
    have H2:=ivWeight0Re_bound.2
    linarith
  · change (secondPair ivWeight1Re ivWeight1Im)≠0
    intro h
    have H:=congrArg Complex.re h
    simp only[secondPair_re,Complex.zero_re] at H
    have H1:=ivWeight1Re_bound.1
    have H2:=ivWeight1Re_bound.2
    linarith
  · change (secondPair ivWeight2Re ivWeight2Im)≠0
    intro h
    have H:=congrArg Complex.re h
    simp only[secondPair_re,Complex.zero_re] at H
    have H1:=ivWeight2Re_bound.1
    have H2:=ivWeight2Re_bound.2
    linarith
  · change (secondPair ivWeight3Re ivWeight3Im)≠0
    intro h
    have H:=congrArg Complex.re h
    simp only[secondPair_re,Complex.zero_re] at H
    have H1:=ivWeight3Re_bound.1
    have H2:=ivWeight3Re_bound.2
    linarith
theorem numericSecondR_entry_00:numericSecondR 0 0=numericSecondInv 0 0*numericSecondSign 0/numericSecondWeight 0:=by
  change (secondPair ivR00Re ivR00Im)=((secondPair ivInv00Re ivInv00Im)*(1:ℂ))/(secondPair ivWeight0Re ivWeight0Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2147,iv2148,iv2149,iv2150,iv2151,iv2152,iv2153,iv2154,iv2155,iv2156,iv2157,iv2158,iv2159,iv2160,iv2161,iv2162,iv2163,iv2164,ivInv00Im,ivInv00Re,ivR00Im,ivR00Re,ivWeight0Im,ivWeight0Re] <;> ring

theorem numericSecondR_entry_01:numericSecondR 0 1=numericSecondInv 0 1*numericSecondSign 1/numericSecondWeight 0:=by
  change (secondPair ivR01Re ivR01Im)=((secondPair ivInv01Re ivInv01Im)*(1:ℂ))/(secondPair ivWeight0Re ivWeight0Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2165,iv2166,iv2167,iv2168,iv2169,iv2170,iv2171,iv2172,iv2173,iv2174,iv2175,iv2176,iv2177,iv2178,iv2179,iv2180,iv2181,iv2182,ivInv01Im,ivInv01Re,ivR01Im,ivR01Re,ivWeight0Im,ivWeight0Re] <;> ring

theorem numericSecondR_entry_02:numericSecondR 0 2=numericSecondInv 0 2*numericSecondSign 2/numericSecondWeight 0:=by
  change (secondPair ivR02Re ivR02Im)=((secondPair ivInv02Re ivInv02Im)*(-1:ℂ))/(secondPair ivWeight0Re ivWeight0Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2135,iv2136,iv2183,iv2184,iv2185,iv2186,iv2187,iv2188,iv2189,iv2190,iv2191,iv2192,iv2193,iv2194,iv2195,iv2196,iv2197,iv2198,iv2199,iv2200,ivInv02Im,ivInv02Re,ivR02Im,ivR02Re,ivWeight0Im,ivWeight0Re] <;> ring

theorem numericSecondR_entry_03:numericSecondR 0 3=numericSecondInv 0 3*numericSecondSign 3/numericSecondWeight 0:=by
  change (secondPair ivR03Re ivR03Im)=((secondPair ivInv03Re ivInv03Im)*(-1:ℂ))/(secondPair ivWeight0Re ivWeight0Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2137,iv2138,iv2201,iv2202,iv2203,iv2204,iv2205,iv2206,iv2207,iv2208,iv2209,iv2210,iv2211,iv2212,iv2213,iv2214,iv2215,iv2216,iv2217,iv2218,ivInv03Im,ivInv03Re,ivR03Im,ivR03Re,ivWeight0Im,ivWeight0Re] <;> ring

theorem numericSecondR_entry_10:numericSecondR 1 0=numericSecondInv 1 0*numericSecondSign 0/numericSecondWeight 1:=by
  change (secondPair ivR10Re ivR10Im)=((secondPair ivInv10Re ivInv10Im)*(1:ℂ))/(secondPair ivWeight1Re ivWeight1Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2319,iv2320,iv2321,iv2322,iv2323,iv2324,iv2325,iv2326,iv2327,iv2328,iv2329,iv2330,iv2331,iv2332,iv2333,iv2334,iv2335,iv2336,ivInv10Im,ivInv10Re,ivR10Im,ivR10Re,ivWeight1Im,ivWeight1Re] <;> ring

theorem numericSecondR_entry_11:numericSecondR 1 1=numericSecondInv 1 1*numericSecondSign 1/numericSecondWeight 1:=by
  change (secondPair ivR11Re ivR11Im)=((secondPair ivInv11Re ivInv11Im)*(1:ℂ))/(secondPair ivWeight1Re ivWeight1Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2337,iv2338,iv2339,iv2340,iv2341,iv2342,iv2343,iv2344,iv2345,iv2346,iv2347,iv2348,iv2349,iv2350,iv2351,iv2352,iv2353,iv2354,ivInv11Im,ivInv11Re,ivR11Im,ivR11Re,ivWeight1Im,ivWeight1Re] <;> ring

theorem numericSecondR_entry_12:numericSecondR 1 2=numericSecondInv 1 2*numericSecondSign 2/numericSecondWeight 1:=by
  change (secondPair ivR12Re ivR12Im)=((secondPair ivInv12Re ivInv12Im)*(-1:ℂ))/(secondPair ivWeight1Re ivWeight1Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2307,iv2308,iv2355,iv2356,iv2357,iv2358,iv2359,iv2360,iv2361,iv2362,iv2363,iv2364,iv2365,iv2366,iv2367,iv2368,iv2369,iv2370,iv2371,iv2372,ivInv12Im,ivInv12Re,ivR12Im,ivR12Re,ivWeight1Im,ivWeight1Re] <;> ring

theorem numericSecondR_entry_13:numericSecondR 1 3=numericSecondInv 1 3*numericSecondSign 3/numericSecondWeight 1:=by
  change (secondPair ivR13Re ivR13Im)=((secondPair ivInv13Re ivInv13Im)*(-1:ℂ))/(secondPair ivWeight1Re ivWeight1Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2309,iv2310,iv2373,iv2374,iv2375,iv2376,iv2377,iv2378,iv2379,iv2380,iv2381,iv2382,iv2383,iv2384,iv2385,iv2386,iv2387,iv2388,iv2389,iv2390,ivInv13Im,ivInv13Re,ivR13Im,ivR13Re,ivWeight1Im,ivWeight1Re] <;> ring

theorem numericSecondR_entry_20:numericSecondR 2 0=numericSecondInv 2 0*numericSecondSign 0/numericSecondWeight 2:=by
  change (secondPair ivR20Re ivR20Im)=((secondPair ivInv20Re ivInv20Im)*(1:ℂ))/(secondPair ivWeight2Re ivWeight2Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2491,iv2492,iv2493,iv2494,iv2495,iv2496,iv2497,iv2498,iv2499,iv2500,iv2501,iv2502,iv2503,iv2504,iv2505,iv2506,iv2507,iv2508,ivInv20Im,ivInv20Re,ivR20Im,ivR20Re,ivWeight2Im,ivWeight2Re] <;> ring

theorem numericSecondR_entry_21:numericSecondR 2 1=numericSecondInv 2 1*numericSecondSign 1/numericSecondWeight 2:=by
  change (secondPair ivR21Re ivR21Im)=((secondPair ivInv21Re ivInv21Im)*(1:ℂ))/(secondPair ivWeight2Re ivWeight2Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2509,iv2510,iv2511,iv2512,iv2513,iv2514,iv2515,iv2516,iv2517,iv2518,iv2519,iv2520,iv2521,iv2522,iv2523,iv2524,iv2525,iv2526,ivInv21Im,ivInv21Re,ivR21Im,ivR21Re,ivWeight2Im,ivWeight2Re] <;> ring

theorem numericSecondR_entry_22:numericSecondR 2 2=numericSecondInv 2 2*numericSecondSign 2/numericSecondWeight 2:=by
  change (secondPair ivR22Re ivR22Im)=((secondPair ivInv22Re ivInv22Im)*(-1:ℂ))/(secondPair ivWeight2Re ivWeight2Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2479,iv2480,iv2527,iv2528,iv2529,iv2530,iv2531,iv2532,iv2533,iv2534,iv2535,iv2536,iv2537,iv2538,iv2539,iv2540,iv2541,iv2542,iv2543,iv2544,ivInv22Im,ivInv22Re,ivR22Im,ivR22Re,ivWeight2Im,ivWeight2Re] <;> ring

theorem numericSecondR_entry_23:numericSecondR 2 3=numericSecondInv 2 3*numericSecondSign 3/numericSecondWeight 2:=by
  change (secondPair ivR23Re ivR23Im)=((secondPair ivInv23Re ivInv23Im)*(-1:ℂ))/(secondPair ivWeight2Re ivWeight2Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2481,iv2482,iv2545,iv2546,iv2547,iv2548,iv2549,iv2550,iv2551,iv2552,iv2553,iv2554,iv2555,iv2556,iv2557,iv2558,iv2559,iv2560,iv2561,iv2562,ivInv23Im,ivInv23Re,ivR23Im,ivR23Re,ivWeight2Im,ivWeight2Re] <;> ring

theorem numericSecondR_entry_30:numericSecondR 3 0=numericSecondInv 3 0*numericSecondSign 0/numericSecondWeight 3:=by
  change (secondPair ivR30Re ivR30Im)=((secondPair ivInv30Re ivInv30Im)*(1:ℂ))/(secondPair ivWeight3Re ivWeight3Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2663,iv2664,iv2665,iv2666,iv2667,iv2668,iv2669,iv2670,iv2671,iv2672,iv2673,iv2674,iv2675,iv2676,iv2677,iv2678,iv2679,iv2680,ivInv30Im,ivInv30Re,ivR30Im,ivR30Re,ivWeight3Im,ivWeight3Re] <;> ring

theorem numericSecondR_entry_31:numericSecondR 3 1=numericSecondInv 3 1*numericSecondSign 1/numericSecondWeight 3:=by
  change (secondPair ivR31Re ivR31Im)=((secondPair ivInv31Re ivInv31Im)*(1:ℂ))/(secondPair ivWeight3Re ivWeight3Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2681,iv2682,iv2683,iv2684,iv2685,iv2686,iv2687,iv2688,iv2689,iv2690,iv2691,iv2692,iv2693,iv2694,iv2695,iv2696,iv2697,iv2698,ivInv31Im,ivInv31Re,ivR31Im,ivR31Re,ivWeight3Im,ivWeight3Re] <;> ring

theorem numericSecondR_entry_32:numericSecondR 3 2=numericSecondInv 3 2*numericSecondSign 2/numericSecondWeight 3:=by
  change (secondPair ivR32Re ivR32Im)=((secondPair ivInv32Re ivInv32Im)*(-1:ℂ))/(secondPair ivWeight3Re ivWeight3Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2651,iv2652,iv2699,iv2700,iv2701,iv2702,iv2703,iv2704,iv2705,iv2706,iv2707,iv2708,iv2709,iv2710,iv2711,iv2712,iv2713,iv2714,iv2715,iv2716,ivInv32Im,ivInv32Re,ivR32Im,ivR32Re,ivWeight3Im,ivWeight3Re] <;> ring

theorem numericSecondR_entry_33:numericSecondR 3 3=numericSecondInv 3 3*numericSecondSign 3/numericSecondWeight 3:=by
  change (secondPair ivR33Re ivR33Im)=((secondPair ivInv33Re ivInv33Im)*(-1:ℂ))/(secondPair ivWeight3Re ivWeight3Im)
  apply Complex.ext <;> simp only[Complex.div_re,Complex.div_im,Complex.normSq_apply,secondPair_re,secondPair_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,Complex.one_re,Complex.one_im,pow_succ,pow_zero,mul_one,one_mul,zero_mul,mul_zero,add_zero,zero_add,iv2653,iv2654,iv2717,iv2718,iv2719,iv2720,iv2721,iv2722,iv2723,iv2724,iv2725,iv2726,iv2727,iv2728,iv2729,iv2730,iv2731,iv2732,iv2733,iv2734,ivInv33Im,ivInv33Re,ivR33Im,ivR33Re,ivWeight3Im,ivWeight3Re] <;> ring

theorem numericSecondR_actual(j i:Fin 4):numericSecondR j i=numericSecondInv j i*numericSecondSign i/numericSecondWeight j:=by
  fin_cases j <;> fin_cases i
  all_goals first | exact numericSecondR_entry_00 | exact numericSecondR_entry_01 | exact numericSecondR_entry_02 | exact numericSecondR_entry_03 | exact numericSecondR_entry_10 | exact numericSecondR_entry_11 | exact numericSecondR_entry_12 | exact numericSecondR_entry_13 | exact numericSecondR_entry_20 | exact numericSecondR_entry_21 | exact numericSecondR_entry_22 | exact numericSecondR_entry_23 | exact numericSecondR_entry_30 | exact numericSecondR_entry_31 | exact numericSecondR_entry_32 | exact numericSecondR_entry_33

end
end R533.Actual
