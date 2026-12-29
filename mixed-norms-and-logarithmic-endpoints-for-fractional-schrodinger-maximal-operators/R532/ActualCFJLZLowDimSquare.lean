module
public import R532.ActualCFJLZLowDimIntegral

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem parentBroad_scale_sq (T:BetaFrequencyTree)(K:ℝ):
    (K/Real.sqrt T.H)^2=K^2/T.H:=by rw [div_pow,Real.sq_sqrt T.H_pos.le]

/-- Actual broad cover on a single fixed W-square. The hypothesis hCover
is the literal conclusion of the previously proved pointwise retained
broadness theorem, using the same finite frequency family. -/
theorem cfjlzLowDim_square_bound
    (o z₀:Plane)(T:BetaFrequencyTree)( K V ω₀ a a' β Λ Cb Dexp b' γ₀ lam u:ℝ)
    (hK:2≤K)(hK':2≤K/Real.sqrt T.H)(hSuppSize:a+3/T.H≤a')
    (φ:ℝ→ℝ)(hφM:Measurable φ)(h:ℝ→ℂ)(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
    (Cphase Ctest:ℕ→ℝ)(hCT:∀j,0≤Ctest j)(c:ℝ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
    (hCb:0≤Cb)(hBroad:ActualBroadBound a' Dexp γ₀ b' Cb Cphase Ctest c)
    (D:Finset FrequencyNode)(μ:Measure Plane)[IsFiniteMeasure μ]
    (hMu:∀x s,1≤s→μ.real (closedSquare x s)≤s)
    (A:Set Plane)(hA:MeasurableSet A)(hlam:0≤lam)
    (hCover:∀z∈A,∃P∈T.nodes,
      K^(-u/2)*lam≤‖actualPhaseEvolution φ (cfjlzSmallFrequency o T h (K^2/T.H) V ω₀ φ D P z₀) (fun _=>1) z‖∧
      z∈actualBroadSet φ (cfjlzSmallFrequency o T h (K^2/T.H) V ω₀ φ D P z₀)
        (gridSquareAt o (K^2/T.H) z₀) (K/Real.sqrt T.H) b' γ₀ Ctest):
    (K^(-u/2)*lam)^2*(μ.real A)^(2/3:ℝ)≤
      Cb*(K/Real.sqrt T.H)^Dexp*20*(T.depth+1:ℝ)*
        ∑i∈cfjlzOutsideHeavy T D,cfjlzRetainedMass o T h (K^2/T.H) V ω₀ φ i z₀:=by
  let W:=K^2/T.H
  let k:=K/Real.sqrt T.H
  have hW:0<W:=by unfold W;positivity [T.H_pos,show 0<K by linarith]
  have hk0:0<k:=by linarith
  let f:=fun P=>cfjlzSmallFrequency o T h W V ω₀ φ D P z₀
  let Ω:=fun P=>actualBroadSet φ (f P) (gridSquareAt o W z₀) k b' γ₀ Ctest
  let F:=fun P z=>‖actualPhaseEvolution φ (f P) (fun _=>1) z‖^3
  let b:=K^(-u/2)*lam
  have hb:0≤b:=mul_nonneg (Real.rpow_nonneg (by linarith) _) hlam
  have hfM:∀P,Measurable (f P):=fun P=>(cfjlzSmallFrequency_smooth o T h W V ω₀ φ D P z₀).continuous.measurable
  have hfLp:∀P,MemLp (f P) 2 volume:=fun P=>cfjlzSmallFrequency_memLp o T h W V ω₀ a φ hSupp D P z₀
  have hfSup:∀P,∀ᵐ ξ∂volume,ξ∈Icc (-a') a'∨f P ξ=0:=fun P=>ae_of_all _ (fun ξ=>by
    by_cases h:f P ξ=0
    · exact Or.inr h
    · have H:=cfjlzSmallFrequency_support o T _ W V ω₀ a φ hSupp D P z₀ h
      exact Or.inl ⟨by linarith [H.1],by linarith [H.2]⟩)
  have hfI:∀P,Integrable (f P):=fun P=>compact_frequency_integrable _ (hfLp P) (hfSup P)
  have hΩ:∀P,MeasurableSet (Ω P):=fun P=>actualBroadSet_measurable φ (f P) hφM (hfM P) (hfI P)
    _ (gridSquare_measurable _ _ _) k b' γ₀ Ctest hCT
  have hFI:∀P,Integrable (F P) μ:=fun P=>actualPhaseEvolution_cube_integrable φ (f P) hφM (hfM P) (hfI P) μ
  have hFP:∀P z,0≤F P z:=fun P z=>pow_nonneg (norm_nonneg _) _
  have hC:∀z∈A,∃P∈T.nodes,z∈Ω P∧b^3≤F P z:=by
    intro z hz
    obtain ⟨P,hP,hCov,hz'⟩:=hCover z hz
    exact ⟨P,hP,hz',pow_le_pow_left₀ hb hCov _⟩
  have hRow:=finite_cover_power_integral T.nodes μ A hA Ω F (b^3) (pow_nonneg hb _) (fun P _=>hΩ P) (fun P _=>hFI P)
    (fun P _ z=>hFP P z) hC
  have hNN:∀P,0≤∫z in Ω P,F P z ∂μ:=fun P=>integral_nonneg (hFP P)
  have hL:0≤b^3*μ.real A:=mul_nonneg (pow_nonneg hb _) measureReal_nonneg
  have hR:=Real.rpow_le_rpow hL hRow (by norm_num:(0:ℝ)≤2/3)
  rw [Real.mul_rpow (pow_nonneg hb _) measureReal_nonneg,←Real.rpow_natCast_mul hb] at hR
  norm_num at hR
  have hSquare:k^2=W:=parentBroad_scale_sq T K
  have hBound (P:FrequencyNode): (∫z in Ω P,F P z ∂μ)^(2/3:ℝ)≤Cb*k^Dexp*(∫ξ,‖f P ξ‖^2):=by
    have H:=hBroad k hK' (gridOrigin o W (gridKey o W z₀)) μ hMu φ (f P) hφM hφ (hfM P) (hfLp P) (hfSup P)
    rw [hSquare] at H
    exact H
  have hEnergy:=cfjlzSmallFrequency_all_energy o T h hW V ω₀ φ D z₀
  calc
    _≤(∑P∈T.nodes,∫z in Ω P,F P z ∂μ)^(2/3:ℝ):=hR
    _≤∑P∈T.nodes,(∫z in Ω P,F P z ∂μ)^(2/3:ℝ):=finite_sum_rpow_two_thirds _ _ (fun P _=>hNN P)
    _≤∑P∈T.nodes,Cb*k^Dexp*(∫ξ,‖f P ξ‖^2):=Finset.sum_le_sum (fun P _=>hBound P)
    _≤_:=by rw [←Finset.mul_sum];have H:=mul_le_mul_of_nonneg_left hEnergy (mul_nonneg hCb (Real.rpow_nonneg hk0.le Dexp));dsimp [f] at *;nlinarith only [H]

end R532.CFJLZSelection
