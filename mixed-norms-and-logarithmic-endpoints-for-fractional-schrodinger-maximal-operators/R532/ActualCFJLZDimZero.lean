module
public import R532.ActualCFJLZD32MeasureReceiver

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem exists_occupied_square_mass (T:BetaFrequencyTree)(K:ℝ)(hK:0<K)(o:Plane)
    (μ:Measure Plane)[IsFiniteMeasure μ](A E:Set Plane)(hA:MeasurableSet A)(hSub:A⊆E)
    (hE:E⊆halfOpenSquare o (K^2))(hMass:0<μ.real A)(d step:ℝ)
    (hCnt:((occupiedGridKeys E o (K^2/T.H) T.Hnat).card:ℝ)≤T.H^(d+step)):
    ∃z₀∈A, μ.real A*T.H^(-(d+step))≤μ.real (A∩gridSquareAt o (K^2/T.H) z₀):=by
  let W:=K^2/T.H
  let S:=occupiedGridKeys E o W T.Hnat
  have hW:0<W:=by unfold W;positivity [T.H_pos]
  have hCover:A=⋃g∈S,A∩gridSquare o W g:=by
    ext z
    constructor
    · intro hz
      have hM:=mem_gridSquareAt o hW z
      have hG:(E∩gridSquare o W (gridKey o W z)).Nonempty:=⟨z,hSub hz,hM⟩
      have hKey: gridKey o W z∈S:=by
        unfold S W
        rw [←T.Hnat_cast,occupiedGridKeys_mem_iff (sq_pos_of_pos hK) T.Hnat_pos hE]
        simpa only [T.Hnat_cast] using hG
      exact Set.mem_iUnion₂.mpr ⟨_,hKey,hz,hM⟩
    · intro hz
      obtain ⟨g,hg,hz⟩:=Set.mem_iUnion₂.mp hz
      exact hz.1
  have hDis:(↑S:Set GridIndex).PairwiseDisjoint (fun g=>A∩gridSquare o W g):=
    fun i _ j _ h=>(gridSquare_disjoint o hW h).mono inter_subset_right inter_subset_right
  have hSum:μ.real A=∑g∈S,μ.real (A∩gridSquare o W g):=by
    rw [←measureReal_biUnion_finset hDis (fun g _=>hA.inter (gridSquare_measurable _ _ _)),←hCover]
  have hS:S.Nonempty:=by
    by_contra! hn
    rw [hn,Finset.sum_empty] at hSum
    linarith
  obtain ⟨g,hg,hMax⟩:=Finset.exists_max_image S (fun g=>μ.real (A∩gridSquare o W g)) hS
  have hBound:μ.real A≤T.H^(d+step)*μ.real (A∩gridSquare o W g):=by
    calc
      _=∑i∈S,μ.real (A∩gridSquare o W i):=hSum
      _≤∑i∈S,μ.real (A∩gridSquare o W g):=Finset.sum_le_sum hMax
      _=(S.card:ℝ)*μ.real (A∩gridSquare o W g):=by simp
      _≤_:=mul_le_mul_of_nonneg_right hCnt measureReal_nonneg
  have hPos:0<μ.real (A∩gridSquare o W g):=by
    by_contra! H
    have hh:=mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg T.H_pos.le (d+step)) H
    linarith
  have hNe:(A∩gridSquare o W g).Nonempty:=by
    by_contra! hn
    rw [hn,measureReal_empty] at hPos
    exact (lt_irrefl _ hPos)
  obtain ⟨z₀,hz₀,hz₀'⟩:=hNe
  refine ⟨z₀,hz₀,?_⟩
  rw [gridSquareAt_eq_of_mem o hW hz₀',Real.rpow_neg T.H_pos.le,←div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos T.H_pos _)]
  linarith only [hBound]

theorem actualBroadTest_larger (K k b b':ℝ)(hk:1≤k)(hkK:k≤K)(hscale:k^(-b')≤K^(-b))
    (C C':ℕ→ℝ)(hC:∀j,0≤C j)(hC':∀j,C j≤C' j)(m:ℝ→ℂ)(r:ℝ)
    (hm:ActualBroadTest k b' C m r):ActualBroadTest K b C' m r:=by
  have hk0:0<k:=by linarith
  have hK0:0<K:=hk0.trans_le hkK
  have hPow:∀j,C j*k^j≤C' j*K^j:=fun j=>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hkK _) (hC j)).trans
      (mul_le_mul_of_nonneg_right (hC' j) (pow_nonneg hK0.le _))
  have hInv:K⁻¹≤k⁻¹:=by simpa [one_div] using one_div_le_one_div_of_le hk0 hkK
  exact ⟨hm.smooth,hm.support,hInv.trans hm.scaleLower,
    hm.scaleUpper.trans hscale,(fun j x=>(hm.derivativeSup j x).trans (hPow j)),
    fun j=>⟨(hm.derivativeL1 j).1,(hm.derivativeL1 j).2.trans (hPow j)⟩⟩

theorem d0_square_bound (T:BetaFrequencyTree)(K:ℝ)(hK:4≤K)(hH:1≤T.H)(hHK:T.H≤K)
    (o z₀ q:Plane)(a a' Dexp Cb b b' γ γ₀ lam:ℝ)
    (ha:a≤a')(hb':0<b')(hb: b≤b'/2)(hb'1:b'≤1)(hγ:γ₀≤γ)
    (Cphase Ctest Cparent:ℕ→ℝ)(hCT:∀j,0≤Ctest j)(hCP:∀j,Ctest j≤Cparent j)(c:ℝ)
    (hBroad:ActualBroadBound a' Dexp γ₀ b' Cb Cphase Ctest c)
    (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
    (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
    (μ:Measure Plane)[IsFiniteMeasure μ](hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s)
    (A:Set Plane)(hA:MeasurableSet A)(hlam:0≤lam)
    (hSub:A⊆actualBroadSet φ h (halfOpenSquare q (K^2)) K b γ Cparent∩gridSquareAt o (K^2/T.H) z₀)
    (hAmp:∀z∈A,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖):
    lam^2*(μ.real A)^(2/3:ℝ)≤Cb*(K/Real.sqrt T.H)^Dexp*(∫ξ,‖h ξ‖^2):=by
  let k:=K/Real.sqrt T.H
  let W:=K^2/T.H
  have hk:2≤k:=by
    have hs:=Real.sqrt_pos.mpr T.H_pos
    apply (le_div_iff₀ hs).mpr
    have hS:2≤Real.sqrt K:=by
      have H:=Real.sqrt_le_sqrt hK
      norm_num at H
      exact H
    calc
      _≤2*Real.sqrt K:=mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHK) (by norm_num)
      _≤Real.sqrt K*Real.sqrt K:=mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _)
      _=K:=Real.mul_self_sqrt (by linarith)
  have hSc:=parentBroad_scale_sqrt K T.H b b' (by linarith) hH hHK hb' hb
  change 1≤k∧k≤K∧k^(-b')≤K^(-b'/2)∧k^(-b')≤K^(-b) at hSc
  let Ω:=actualBroadSet φ h (gridSquareAt o W z₀) k b' γ₀ Ctest
  have hBsub:A⊆Ω:=by
    intro z hz
    have H:=hSub hz
    refine ⟨H.2,?_⟩
    intro m r hm
    have hOld:=H.1.2 m r (actualBroadTest_larger K k b b' hSc.1 hSc.2.1 hSc.2.2.2 Ctest Cparent hCT hCP m r hm)
    have hr:0<r:=(inv_pos.mpr (by linarith:0<k)).trans_le hm.scaleLower
    have hr1:r≤1:=hm.scaleUpper.trans (Real.rpow_le_one_of_one_le_of_nonpos hSc.1 (by linarith))
    exact hOld.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hr hr1 hγ) (norm_nonneg _))
  have hI:=actualPhaseEvolution_cube_integrable φ h hφM hh (compact_frequency_integrable h hLp hSupp) μ
  have hSup:∀ᵐ ξ∂volume,ξ∈Icc (-a') a'∨h ξ=0:=by
    filter_upwards [hSupp] with ξ H
    exact H.imp (fun H=>⟨by linarith [H.1],by linarith [H.2]⟩) id
  have hΩ:=actualBroadSet_measurable φ h hφM hh (compact_frequency_integrable h hLp hSupp)
    (gridSquareAt o W z₀) (gridSquare_measurable o W (gridKey o W z₀)) k b' γ₀ Ctest hCT
  have hMass:lam^3*μ.real A≤∫z in Ω,‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ:=by
    calc
      _=∫z in A,lam^3 ∂μ:=by simp [Measure.real,smul_eq_mul,mul_comm]
      _≤∫z in A,‖actualPhaseEvolution φ h (fun _=>1) z‖^3 ∂μ:=setIntegral_mono_on (integrable_const _ ) hI.integrableOn hA
        (fun z hz=>pow_le_pow_left₀ hlam (hAmp z hz) _)
      _≤_:=setIntegral_mono_set hI.integrableOn (ae_of_all _ (fun _=>pow_nonneg (norm_nonneg _) _)) (Eventually.of_forall hBsub)
  have H:=Real.rpow_le_rpow (mul_nonneg (pow_nonneg hlam _) measureReal_nonneg) hMass (by norm_num:(0:ℝ)≤2/3)
  rw [Real.mul_rpow (pow_nonneg hlam _) measureReal_nonneg,←Real.rpow_natCast_mul hlam] at H
  norm_num at H
  have hBound:=hBroad k hk (gridOrigin o W (gridKey o W z₀)) μ hMu φ h hφM hφ hh hLp hSup
  rw [show k^2=W from parentBroad_scale_sq T K] at hBound
  exact H.trans hBound

end R532.CFJLZSelection
