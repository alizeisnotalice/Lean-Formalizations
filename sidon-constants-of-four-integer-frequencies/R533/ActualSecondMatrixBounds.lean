module
public import R533.ActualSecondWeightFormula

@[expose] public section
namespace R533.Actual
open Complex Finset Real
open scoped BigOperators
noncomputable section

def secondB:Fin 4→Fin 2→ℝ:=![![(233/1000:ℝ),(214/1000:ℝ)],![(-323/1000:ℝ),(-7/1000:ℝ)],![(121/1000:ℝ),(-228/1000:ℝ)],![(9/1000:ℝ),(330/1000:ℝ)]]

theorem ivB00_actual:ivB00=secondB 0 0:=by
  change ivB00=(233/1000:ℝ)
  norm_num [iv2091,iv2092,ivB00]

theorem ivB01_actual:ivB01=secondB 0 1:=by
  change ivB01=(214/1000:ℝ)
  norm_num [iv2093,iv2094,ivB01]

theorem ivB10_actual:ivB10=secondB 1 0:=by
  change ivB10=(-323/1000:ℝ)
  norm_num [iv2095,iv2096,ivB10]

theorem ivB11_actual:ivB11=secondB 1 1:=by
  change ivB11=(-7/1000:ℝ)
  norm_num [iv2097,iv2098,ivB11]

theorem ivB20_actual:ivB20=secondB 2 0:=by
  change ivB20=(121/1000:ℝ)
  norm_num [iv2099,iv2100,ivB20]

theorem ivB21_actual:ivB21=secondB 2 1:=by
  change ivB21=(-228/1000:ℝ)
  norm_num [iv2101,iv2102,ivB21]

theorem ivB30_actual:ivB30=secondB 3 0:=by
  change ivB30=(9/1000:ℝ)
  norm_num [iv2103,iv2104,ivB30]

theorem ivB31_actual:ivB31=secondB 3 1:=by
  change ivB31=(330/1000:ℝ)
  norm_num [iv2105,iv2106,ivB31]

theorem secondB_row_bound(i:Fin 4):secondB i 0^2+secondB i 1^2<(34/100:ℝ)^2:=by
  fin_cases i
  · change (233/1000:ℝ)^2+(214/1000:ℝ)^2<(34/100:ℝ)^2
    norm_num
  · change (-323/1000:ℝ)^2+(-7/1000:ℝ)^2<(34/100:ℝ)^2
    norm_num
  · change (121/1000:ℝ)^2+(-228/1000:ℝ)^2<(34/100:ℝ)^2
    norm_num
  · change (9/1000:ℝ)^2+(330/1000:ℝ)^2<(34/100:ℝ)^2
    norm_num
theorem ivRB0Re0_actual:ivRB0Re0=∑i,(numericSecondR 0 i).re*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB0Re0=(secondPair ivR00Re ivR00Im).re*(233/1000:ℝ)+(secondPair ivR01Re ivR01Im).re*(-323/1000:ℝ)+(secondPair ivR02Re ivR02Im).re*(121/1000:ℝ)+(secondPair ivR03Re ivR03Im).re*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2227,iv2228,iv2229,iv2230,iv2231,iv2232,iv2233,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR00Im,ivR00Re,ivR01Im,ivR01Re,ivR02Im,ivR02Re,ivR03Im,ivR03Re,ivRB0Re0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB0Re1_actual:ivRB0Re1=∑i,(numericSecondR 0 i).re*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB0Re1=(secondPair ivR00Re ivR00Im).re*(214/1000:ℝ)+(secondPair ivR01Re ivR01Im).re*(-7/1000:ℝ)+(secondPair ivR02Re ivR02Im).re*(-228/1000:ℝ)+(secondPair ivR03Re ivR03Im).re*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2234,iv2235,iv2236,iv2237,iv2238,iv2239,iv2240,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR00Im,ivR00Re,ivR01Im,ivR01Re,ivR02Im,ivR02Re,ivR03Im,ivR03Re,ivRB0Re1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBRe_bound_0: (∑i,(numericSecondR 0 i).re*secondB i 0)^2+(∑i,(numericSecondR 0 i).re*secondB i 1)^2<(1/100:ℝ)^2:=by
  rw[←ivRB0Re0_actual,←ivRB0Re1_actual]
  have h:(iv2246:ℝ)=10000*(ivRB0Re0^2+ivRB0Re1^2):=by
    simp only[iv2243,iv2244,iv2245,iv2246,ivRB0Re0,ivRB0Re1] <;> ring
  have H:=ivRB0Re_norm_bound_raw
  rw[h] at H
  nlinarith

theorem ivRB0Im0_actual:ivRB0Im0=∑i,(numericSecondR 0 i).im*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB0Im0=(secondPair ivR00Re ivR00Im).im*(233/1000:ℝ)+(secondPair ivR01Re ivR01Im).im*(-323/1000:ℝ)+(secondPair ivR02Re ivR02Im).im*(121/1000:ℝ)+(secondPair ivR03Re ivR03Im).im*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2248,iv2249,iv2250,iv2251,iv2252,iv2253,iv2254,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR00Im,ivR00Re,ivR01Im,ivR01Re,ivR02Im,ivR02Re,ivR03Im,ivR03Re,ivRB0Im0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB0Im1_actual:ivRB0Im1=∑i,(numericSecondR 0 i).im*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB0Im1=(secondPair ivR00Re ivR00Im).im*(214/1000:ℝ)+(secondPair ivR01Re ivR01Im).im*(-7/1000:ℝ)+(secondPair ivR02Re ivR02Im).im*(-228/1000:ℝ)+(secondPair ivR03Re ivR03Im).im*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2255,iv2256,iv2257,iv2258,iv2259,iv2260,iv2261,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR00Im,ivR00Re,ivR01Im,ivR01Re,ivR02Im,ivR02Re,ivR03Im,ivR03Re,ivRB0Im1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBIm_bound_0: (∑i,(numericSecondR 0 i).im*secondB i 0)^2+(∑i,(numericSecondR 0 i).im*secondB i 1)^2<(63/100:ℝ)^2:=by
  rw[←ivRB0Im0_actual,←ivRB0Im1_actual]
  have h:(iv2267:ℝ)=10000*(ivRB0Im0^2+ivRB0Im1^2):=by
    simp only[iv2264,iv2265,iv2266,iv2267,ivRB0Im0,ivRB0Im1] <;> ring
  have H:=ivRB0Im_norm_bound_raw
  rw[h] at H
  nlinarith

theorem numericSecondQuad_bound_0:∑i,‖numericSecondR 0 i‖*(secondB i 0^2+secondB i 1^2)<(54/100:ℝ):=by
  rw[Fin.sum_univ_four]
  change ‖(secondPair ivR00Re ivR00Im)‖*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+‖(secondPair ivR01Re ivR01Im)‖*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+‖(secondPair ivR02Re ivR02Im)‖*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+‖(secondPair ivR03Re ivR03Im)‖*((9/1000:ℝ)^2+(330/1000:ℝ)^2) < _
  simp only[Complex.norm_def,secondPair_normSq]
  have H:=ivRQuad0_bound_raw
  have he:iv2304=100*(Real.sqrt (ivR00Re^2+ivR00Im^2)*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+Real.sqrt (ivR01Re^2+ivR01Im^2)*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+Real.sqrt (ivR02Re^2+ivR02Im^2)*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+Real.sqrt (ivR03Re^2+ivR03Im^2)*((9/1000:ℝ)^2+(330/1000:ℝ)^2)):=by
    simp only[iv2269,iv2270,iv2271,iv2272,iv2273,iv2274,iv2275,iv2276,iv2277,iv2278,iv2279,iv2280,iv2281,iv2282,iv2283,iv2284,iv2285,iv2286,iv2287,iv2288,iv2289,iv2290,iv2291,iv2292,iv2293,iv2294,iv2295,iv2296,iv2297,iv2298,iv2299,iv2300,iv2301,iv2302,iv2303,iv2304,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR00Im,ivR00Re,ivR01Im,ivR01Re,ivR02Im,ivR02Re,ivR03Im,ivR03Re,ivRQuad0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
    ring_nf
  rw[he] at H
  linarith

theorem ivRB1Re0_actual:ivRB1Re0=∑i,(numericSecondR 1 i).re*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB1Re0=(secondPair ivR10Re ivR10Im).re*(233/1000:ℝ)+(secondPair ivR11Re ivR11Im).re*(-323/1000:ℝ)+(secondPair ivR12Re ivR12Im).re*(121/1000:ℝ)+(secondPair ivR13Re ivR13Im).re*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2399,iv2400,iv2401,iv2402,iv2403,iv2404,iv2405,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR10Im,ivR10Re,ivR11Im,ivR11Re,ivR12Im,ivR12Re,ivR13Im,ivR13Re,ivRB1Re0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB1Re1_actual:ivRB1Re1=∑i,(numericSecondR 1 i).re*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB1Re1=(secondPair ivR10Re ivR10Im).re*(214/1000:ℝ)+(secondPair ivR11Re ivR11Im).re*(-7/1000:ℝ)+(secondPair ivR12Re ivR12Im).re*(-228/1000:ℝ)+(secondPair ivR13Re ivR13Im).re*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2406,iv2407,iv2408,iv2409,iv2410,iv2411,iv2412,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR10Im,ivR10Re,ivR11Im,ivR11Re,ivR12Im,ivR12Re,ivR13Im,ivR13Re,ivRB1Re1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBRe_bound_1: (∑i,(numericSecondR 1 i).re*secondB i 0)^2+(∑i,(numericSecondR 1 i).re*secondB i 1)^2<(1/100:ℝ)^2:=by
  rw[←ivRB1Re0_actual,←ivRB1Re1_actual]
  have h:(iv2418:ℝ)=10000*(ivRB1Re0^2+ivRB1Re1^2):=by
    simp only[iv2415,iv2416,iv2417,iv2418,ivRB1Re0,ivRB1Re1] <;> ring
  have H:=ivRB1Re_norm_bound_raw
  rw[h] at H
  nlinarith

theorem ivRB1Im0_actual:ivRB1Im0=∑i,(numericSecondR 1 i).im*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB1Im0=(secondPair ivR10Re ivR10Im).im*(233/1000:ℝ)+(secondPair ivR11Re ivR11Im).im*(-323/1000:ℝ)+(secondPair ivR12Re ivR12Im).im*(121/1000:ℝ)+(secondPair ivR13Re ivR13Im).im*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2420,iv2421,iv2422,iv2423,iv2424,iv2425,iv2426,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR10Im,ivR10Re,ivR11Im,ivR11Re,ivR12Im,ivR12Re,ivR13Im,ivR13Re,ivRB1Im0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB1Im1_actual:ivRB1Im1=∑i,(numericSecondR 1 i).im*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB1Im1=(secondPair ivR10Re ivR10Im).im*(214/1000:ℝ)+(secondPair ivR11Re ivR11Im).im*(-7/1000:ℝ)+(secondPair ivR12Re ivR12Im).im*(-228/1000:ℝ)+(secondPair ivR13Re ivR13Im).im*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2427,iv2428,iv2429,iv2430,iv2431,iv2432,iv2433,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR10Im,ivR10Re,ivR11Im,ivR11Re,ivR12Im,ivR12Re,ivR13Im,ivR13Re,ivRB1Im1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBIm_bound_1: (∑i,(numericSecondR 1 i).im*secondB i 0)^2+(∑i,(numericSecondR 1 i).im*secondB i 1)^2<(63/100:ℝ)^2:=by
  rw[←ivRB1Im0_actual,←ivRB1Im1_actual]
  have h:(iv2439:ℝ)=10000*(ivRB1Im0^2+ivRB1Im1^2):=by
    simp only[iv2436,iv2437,iv2438,iv2439,ivRB1Im0,ivRB1Im1] <;> ring
  have H:=ivRB1Im_norm_bound_raw
  rw[h] at H
  nlinarith

theorem numericSecondQuad_bound_1:∑i,‖numericSecondR 1 i‖*(secondB i 0^2+secondB i 1^2)<(54/100:ℝ):=by
  rw[Fin.sum_univ_four]
  change ‖(secondPair ivR10Re ivR10Im)‖*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+‖(secondPair ivR11Re ivR11Im)‖*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+‖(secondPair ivR12Re ivR12Im)‖*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+‖(secondPair ivR13Re ivR13Im)‖*((9/1000:ℝ)^2+(330/1000:ℝ)^2) < _
  simp only[Complex.norm_def,secondPair_normSq]
  have H:=ivRQuad1_bound_raw
  have he:iv2476=100*(Real.sqrt (ivR10Re^2+ivR10Im^2)*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+Real.sqrt (ivR11Re^2+ivR11Im^2)*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+Real.sqrt (ivR12Re^2+ivR12Im^2)*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+Real.sqrt (ivR13Re^2+ivR13Im^2)*((9/1000:ℝ)^2+(330/1000:ℝ)^2)):=by
    simp only[iv2441,iv2442,iv2443,iv2444,iv2445,iv2446,iv2447,iv2448,iv2449,iv2450,iv2451,iv2452,iv2453,iv2454,iv2455,iv2456,iv2457,iv2458,iv2459,iv2460,iv2461,iv2462,iv2463,iv2464,iv2465,iv2466,iv2467,iv2468,iv2469,iv2470,iv2471,iv2472,iv2473,iv2474,iv2475,iv2476,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR10Im,ivR10Re,ivR11Im,ivR11Re,ivR12Im,ivR12Re,ivR13Im,ivR13Re,ivRQuad1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
    ring_nf
  rw[he] at H
  linarith

theorem ivRB2Re0_actual:ivRB2Re0=∑i,(numericSecondR 2 i).re*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB2Re0=(secondPair ivR20Re ivR20Im).re*(233/1000:ℝ)+(secondPair ivR21Re ivR21Im).re*(-323/1000:ℝ)+(secondPair ivR22Re ivR22Im).re*(121/1000:ℝ)+(secondPair ivR23Re ivR23Im).re*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2571,iv2572,iv2573,iv2574,iv2575,iv2576,iv2577,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR20Im,ivR20Re,ivR21Im,ivR21Re,ivR22Im,ivR22Re,ivR23Im,ivR23Re,ivRB2Re0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB2Re1_actual:ivRB2Re1=∑i,(numericSecondR 2 i).re*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB2Re1=(secondPair ivR20Re ivR20Im).re*(214/1000:ℝ)+(secondPair ivR21Re ivR21Im).re*(-7/1000:ℝ)+(secondPair ivR22Re ivR22Im).re*(-228/1000:ℝ)+(secondPair ivR23Re ivR23Im).re*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2578,iv2579,iv2580,iv2581,iv2582,iv2583,iv2584,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR20Im,ivR20Re,ivR21Im,ivR21Re,ivR22Im,ivR22Re,ivR23Im,ivR23Re,ivRB2Re1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBRe_bound_2: (∑i,(numericSecondR 2 i).re*secondB i 0)^2+(∑i,(numericSecondR 2 i).re*secondB i 1)^2<(1/100:ℝ)^2:=by
  rw[←ivRB2Re0_actual,←ivRB2Re1_actual]
  have h:(iv2590:ℝ)=10000*(ivRB2Re0^2+ivRB2Re1^2):=by
    simp only[iv2587,iv2588,iv2589,iv2590,ivRB2Re0,ivRB2Re1] <;> ring
  have H:=ivRB2Re_norm_bound_raw
  rw[h] at H
  nlinarith

theorem ivRB2Im0_actual:ivRB2Im0=∑i,(numericSecondR 2 i).im*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB2Im0=(secondPair ivR20Re ivR20Im).im*(233/1000:ℝ)+(secondPair ivR21Re ivR21Im).im*(-323/1000:ℝ)+(secondPair ivR22Re ivR22Im).im*(121/1000:ℝ)+(secondPair ivR23Re ivR23Im).im*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2592,iv2593,iv2594,iv2595,iv2596,iv2597,iv2598,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR20Im,ivR20Re,ivR21Im,ivR21Re,ivR22Im,ivR22Re,ivR23Im,ivR23Re,ivRB2Im0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB2Im1_actual:ivRB2Im1=∑i,(numericSecondR 2 i).im*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB2Im1=(secondPair ivR20Re ivR20Im).im*(214/1000:ℝ)+(secondPair ivR21Re ivR21Im).im*(-7/1000:ℝ)+(secondPair ivR22Re ivR22Im).im*(-228/1000:ℝ)+(secondPair ivR23Re ivR23Im).im*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2599,iv2600,iv2601,iv2602,iv2603,iv2604,iv2605,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR20Im,ivR20Re,ivR21Im,ivR21Re,ivR22Im,ivR22Re,ivR23Im,ivR23Re,ivRB2Im1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBIm_bound_2: (∑i,(numericSecondR 2 i).im*secondB i 0)^2+(∑i,(numericSecondR 2 i).im*secondB i 1)^2<(63/100:ℝ)^2:=by
  rw[←ivRB2Im0_actual,←ivRB2Im1_actual]
  have h:(iv2611:ℝ)=10000*(ivRB2Im0^2+ivRB2Im1^2):=by
    simp only[iv2608,iv2609,iv2610,iv2611,ivRB2Im0,ivRB2Im1] <;> ring
  have H:=ivRB2Im_norm_bound_raw
  rw[h] at H
  nlinarith

theorem numericSecondQuad_bound_2:∑i,‖numericSecondR 2 i‖*(secondB i 0^2+secondB i 1^2)<(54/100:ℝ):=by
  rw[Fin.sum_univ_four]
  change ‖(secondPair ivR20Re ivR20Im)‖*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+‖(secondPair ivR21Re ivR21Im)‖*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+‖(secondPair ivR22Re ivR22Im)‖*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+‖(secondPair ivR23Re ivR23Im)‖*((9/1000:ℝ)^2+(330/1000:ℝ)^2) < _
  simp only[Complex.norm_def,secondPair_normSq]
  have H:=ivRQuad2_bound_raw
  have he:iv2648=100*(Real.sqrt (ivR20Re^2+ivR20Im^2)*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+Real.sqrt (ivR21Re^2+ivR21Im^2)*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+Real.sqrt (ivR22Re^2+ivR22Im^2)*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+Real.sqrt (ivR23Re^2+ivR23Im^2)*((9/1000:ℝ)^2+(330/1000:ℝ)^2)):=by
    simp only[iv2613,iv2614,iv2615,iv2616,iv2617,iv2618,iv2619,iv2620,iv2621,iv2622,iv2623,iv2624,iv2625,iv2626,iv2627,iv2628,iv2629,iv2630,iv2631,iv2632,iv2633,iv2634,iv2635,iv2636,iv2637,iv2638,iv2639,iv2640,iv2641,iv2642,iv2643,iv2644,iv2645,iv2646,iv2647,iv2648,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR20Im,ivR20Re,ivR21Im,ivR21Re,ivR22Im,ivR22Re,ivR23Im,ivR23Re,ivRQuad2,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
    ring_nf
  rw[he] at H
  linarith

theorem ivRB3Re0_actual:ivRB3Re0=∑i,(numericSecondR 3 i).re*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB3Re0=(secondPair ivR30Re ivR30Im).re*(233/1000:ℝ)+(secondPair ivR31Re ivR31Im).re*(-323/1000:ℝ)+(secondPair ivR32Re ivR32Im).re*(121/1000:ℝ)+(secondPair ivR33Re ivR33Im).re*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2743,iv2744,iv2745,iv2746,iv2747,iv2748,iv2749,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR30Im,ivR30Re,ivR31Im,ivR31Re,ivR32Im,ivR32Re,ivR33Im,ivR33Re,ivRB3Re0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB3Re1_actual:ivRB3Re1=∑i,(numericSecondR 3 i).re*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB3Re1=(secondPair ivR30Re ivR30Im).re*(214/1000:ℝ)+(secondPair ivR31Re ivR31Im).re*(-7/1000:ℝ)+(secondPair ivR32Re ivR32Im).re*(-228/1000:ℝ)+(secondPair ivR33Re ivR33Im).re*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2750,iv2751,iv2752,iv2753,iv2754,iv2755,iv2756,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR30Im,ivR30Re,ivR31Im,ivR31Re,ivR32Im,ivR32Re,ivR33Im,ivR33Re,ivRB3Re1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBRe_bound_3: (∑i,(numericSecondR 3 i).re*secondB i 0)^2+(∑i,(numericSecondR 3 i).re*secondB i 1)^2<(1/100:ℝ)^2:=by
  rw[←ivRB3Re0_actual,←ivRB3Re1_actual]
  have h:(iv2762:ℝ)=10000*(ivRB3Re0^2+ivRB3Re1^2):=by
    simp only[iv2759,iv2760,iv2761,iv2762,ivRB3Re0,ivRB3Re1] <;> ring
  have H:=ivRB3Re_norm_bound_raw
  rw[h] at H
  nlinarith

theorem ivRB3Im0_actual:ivRB3Im0=∑i,(numericSecondR 3 i).im*secondB i 0:=by
  rw[Fin.sum_univ_four]
  change ivRB3Im0=(secondPair ivR30Re ivR30Im).im*(233/1000:ℝ)+(secondPair ivR31Re ivR31Im).im*(-323/1000:ℝ)+(secondPair ivR32Re ivR32Im).im*(121/1000:ℝ)+(secondPair ivR33Re ivR33Im).im*(9/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2764,iv2765,iv2766,iv2767,iv2768,iv2769,iv2770,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR30Im,ivR30Re,ivR31Im,ivR31Re,ivR32Im,ivR32Re,ivR33Im,ivR33Re,ivRB3Im0,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem ivRB3Im1_actual:ivRB3Im1=∑i,(numericSecondR 3 i).im*secondB i 1:=by
  rw[Fin.sum_univ_four]
  change ivRB3Im1=(secondPair ivR30Re ivR30Im).im*(214/1000:ℝ)+(secondPair ivR31Re ivR31Im).im*(-7/1000:ℝ)+(secondPair ivR32Re ivR32Im).im*(-228/1000:ℝ)+(secondPair ivR33Re ivR33Im).im*(330/1000:ℝ)
  simp only[secondPair_re,secondPair_im,iv2771,iv2772,iv2773,iv2774,iv2775,iv2776,iv2777,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR30Im,ivR30Re,ivR31Im,ivR31Re,ivR32Im,ivR32Re,ivR33Im,ivR33Re,ivRB3Im1,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31] <;> ring

theorem numericSecondRBIm_bound_3: (∑i,(numericSecondR 3 i).im*secondB i 0)^2+(∑i,(numericSecondR 3 i).im*secondB i 1)^2<(63/100:ℝ)^2:=by
  rw[←ivRB3Im0_actual,←ivRB3Im1_actual]
  have h:(iv2783:ℝ)=10000*(ivRB3Im0^2+ivRB3Im1^2):=by
    simp only[iv2780,iv2781,iv2782,iv2783,ivRB3Im0,ivRB3Im1] <;> ring
  have H:=ivRB3Im_norm_bound_raw
  rw[h] at H
  nlinarith

theorem numericSecondQuad_bound_3:∑i,‖numericSecondR 3 i‖*(secondB i 0^2+secondB i 1^2)<(54/100:ℝ):=by
  rw[Fin.sum_univ_four]
  change ‖(secondPair ivR30Re ivR30Im)‖*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+‖(secondPair ivR31Re ivR31Im)‖*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+‖(secondPair ivR32Re ivR32Im)‖*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+‖(secondPair ivR33Re ivR33Im)‖*((9/1000:ℝ)^2+(330/1000:ℝ)^2) < _
  simp only[Complex.norm_def,secondPair_normSq]
  have H:=ivRQuad3_bound_raw
  have he:iv2820=100*(Real.sqrt (ivR30Re^2+ivR30Im^2)*((233/1000:ℝ)^2+(214/1000:ℝ)^2)+Real.sqrt (ivR31Re^2+ivR31Im^2)*((-323/1000:ℝ)^2+(-7/1000:ℝ)^2)+Real.sqrt (ivR32Re^2+ivR32Im^2)*((121/1000:ℝ)^2+(-228/1000:ℝ)^2)+Real.sqrt (ivR33Re^2+ivR33Im^2)*((9/1000:ℝ)^2+(330/1000:ℝ)^2)):=by
    simp only[iv2785,iv2786,iv2787,iv2788,iv2789,iv2790,iv2791,iv2792,iv2793,iv2794,iv2795,iv2796,iv2797,iv2798,iv2799,iv2800,iv2801,iv2802,iv2803,iv2804,iv2805,iv2806,iv2807,iv2808,iv2809,iv2810,iv2811,iv2812,iv2813,iv2814,iv2815,iv2816,iv2817,iv2818,iv2819,iv2820,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivR30Im,ivR30Re,ivR31Im,ivR31Re,ivR32Im,ivR32Re,ivR33Im,ivR33Re,ivRQuad3,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
    ring_nf
  rw[he] at H
  linarith

theorem numericSecondRBRe_bound(j:Fin 4):(∑i,(numericSecondR j i).re*secondB i 0)^2+(∑i,(numericSecondR j i).re*secondB i 1)^2<(1/100:ℝ)^2:=by
  fin_cases j
  all_goals first | exact numericSecondRBRe_bound_0 | exact numericSecondRBRe_bound_1 | exact numericSecondRBRe_bound_2 | exact numericSecondRBRe_bound_3

theorem numericSecondRBIm_bound(j:Fin 4):(∑i,(numericSecondR j i).im*secondB i 0)^2+(∑i,(numericSecondR j i).im*secondB i 1)^2<(63/100:ℝ)^2:=by
  fin_cases j
  all_goals first | exact numericSecondRBIm_bound_0 | exact numericSecondRBIm_bound_1 | exact numericSecondRBIm_bound_2 | exact numericSecondRBIm_bound_3

theorem numericSecondQuad_bound(j:Fin 4):∑i,‖numericSecondR j i‖*(secondB i 0^2+secondB i 1^2)<(54/100:ℝ):=by
  fin_cases j
  all_goals first | exact numericSecondQuad_bound_0 | exact numericSecondQuad_bound_1 | exact numericSecondQuad_bound_2 | exact numericSecondQuad_bound_3

theorem ivGram00_actual:ivGram00=100*(∑k,numericSecondD k*secondB k 0*secondB k 0)-(7:ℝ):=by
  rw[Fin.sum_univ_four]
  change ivGram00=100*(numericSecondD 0*(233/1000:ℝ)*(233/1000:ℝ)+numericSecondD 1*(-323/1000:ℝ)*(-323/1000:ℝ)+numericSecondD 2*(121/1000:ℝ)*(121/1000:ℝ)+numericSecondD 3*(9/1000:ℝ)*(9/1000:ℝ))-(7:ℝ)
  unfold numericSecondD
  simp[secondSigns,secondPCoeff,←ivX_actual,←ivW_actual,←ivQ_actual]
  simp only[iv0,iv17,iv18,iv19,iv2823,iv2824,iv2825,iv2826,iv2827,iv2828,iv2829,iv2830,iv2831,iv2832,iv2833,iv2834,iv2835,iv2836,iv2837,iv2838,iv2839,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivGram00,ivQ,ivW,ivX,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
  ring

theorem ivGram01_actual:ivGram01=100*(∑k,numericSecondD k*secondB k 0*secondB k 1)-(0:ℝ):=by
  rw[Fin.sum_univ_four]
  change ivGram01=100*(numericSecondD 0*(233/1000:ℝ)*(214/1000:ℝ)+numericSecondD 1*(-323/1000:ℝ)*(-7/1000:ℝ)+numericSecondD 2*(121/1000:ℝ)*(-228/1000:ℝ)+numericSecondD 3*(9/1000:ℝ)*(330/1000:ℝ))-(0:ℝ)
  unfold numericSecondD
  simp[secondSigns,secondPCoeff,←ivX_actual,←ivW_actual,←ivQ_actual]
  simp only[iv0,iv17,iv18,iv19,iv2823,iv2824,iv2840,iv2841,iv2842,iv2843,iv2844,iv2845,iv2846,iv2847,iv2848,iv2849,iv2850,iv2851,iv2852,iv2853,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivGram01,ivQ,ivW,ivX,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
  ring

theorem ivGram10_actual:ivGram10=100*(∑k,numericSecondD k*secondB k 1*secondB k 0)-(0:ℝ):=by
  rw[Fin.sum_univ_four]
  change ivGram10=100*(numericSecondD 0*(214/1000:ℝ)*(233/1000:ℝ)+numericSecondD 1*(-7/1000:ℝ)*(-323/1000:ℝ)+numericSecondD 2*(-228/1000:ℝ)*(121/1000:ℝ)+numericSecondD 3*(330/1000:ℝ)*(9/1000:ℝ))-(0:ℝ)
  unfold numericSecondD
  simp[secondSigns,secondPCoeff,←ivX_actual,←ivW_actual,←ivQ_actual]
  simp only[iv0,iv17,iv18,iv19,iv2823,iv2824,iv2854,iv2855,iv2856,iv2857,iv2858,iv2859,iv2860,iv2861,iv2862,iv2863,iv2864,iv2865,iv2866,iv2867,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivGram10,ivQ,ivW,ivX,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
  ring

theorem ivGram11_actual:ivGram11=100*(∑k,numericSecondD k*secondB k 1*secondB k 1)-(7:ℝ):=by
  rw[Fin.sum_univ_four]
  change ivGram11=100*(numericSecondD 0*(214/1000:ℝ)*(214/1000:ℝ)+numericSecondD 1*(-7/1000:ℝ)*(-7/1000:ℝ)+numericSecondD 2*(-228/1000:ℝ)*(-228/1000:ℝ)+numericSecondD 3*(330/1000:ℝ)*(330/1000:ℝ))-(7:ℝ)
  unfold numericSecondD
  simp[secondSigns,secondPCoeff,←ivX_actual,←ivW_actual,←ivQ_actual]
  simp only[iv0,iv17,iv18,iv19,iv2823,iv2824,iv2868,iv2869,iv2870,iv2871,iv2872,iv2873,iv2874,iv2875,iv2876,iv2877,iv2878,iv2879,iv2880,iv2881,iv2882,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31,ivGram11,ivQ,ivW,ivX,iv2091,iv2092,iv2093,iv2094,iv2095,iv2096,iv2097,iv2098,iv2099,iv2100,iv2101,iv2102,iv2103,iv2104,iv2105,iv2106,ivB00,ivB01,ivB10,ivB11,ivB20,ivB21,ivB30,ivB31]
  ring

theorem numericSecondGram_Pos:0< ivGram00:=ivGram_positive_raw
theorem numericSecondGram_det:0< ivGram00*ivGram11-ivGram01*ivGram01:=by
  have H:=ivGram_det_positive_raw
  change 0< ivGram00*ivGram11-ivGram01*ivGram01 at H
  exact H
end
end R533.Actual
