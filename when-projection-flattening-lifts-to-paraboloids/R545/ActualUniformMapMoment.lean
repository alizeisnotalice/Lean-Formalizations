module
public import R545.ActualCompactMapMoment
public import R545.ActualGroupedExplicitBound

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem actual_uniform_compact_map_model_moment {d n b:ℕ}(hd:0 < d) (hn:0 < n)
    {ell:NNReal}{ρ C a ε:ℝ}(hell:0 < ell) (hell1:(ell:ℝ) ≤ 1)
    (hρ:0 < ρ) (hC:1 ≤ C) (ha:0 < a) (hε:0 < ε):
    ∃p:ℕ,0 < p ∧ Even p ∧ ∀{R₁ r₀ M₁ a₁ B₁ bad₁:ℝ},0 < R₁ → 0 < r₀ → 1 ≤ M₁ → 0 < a₁ → 0 ≤ B₁ →
      ∃Q:ℝ,0 ≤ Q ∧ ∀P:CompactMapGroupModel d n (b+1) ell ρ C a,
        P.R=R₁ → P.r₀=r₀ → P.M=M₁ → P.a₀=a₁ → P.B=B₁ → P.badC=bad₁ →
        ∀R≥1,ballFourierMoment (P.μ.map P.F) p R ≤ Q*R^ε:=by
  let η:=min ε (1/2)
  have hη:0 < η:=lt_min hε (by norm_num)
  have hη1:η < 1:=(min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨h,hh,hA⟩:=actual_euclidean_ANC_bounded_diameter_moment hn
    6 (by norm_num) (blockANCModulus d (b+1) C ρ)
    (blockANCModulus_small d (b+1) (by omega) hC hρ) (η/2) (by positivity)
  let Bexp:ℝ:=(d*(b+1):ℕ)
  let κ:=groupKappa η Bexp 1 h
  let M:=groupCount n h a κ
  let p:=2*(b+1)*M
  have hM:0 < M:=hh.trans_le (groupCount_ge _ _ _ _)
  refine ⟨p,by dsimp[p];positivity,⟨(b+1)*M,by dsimp[p];ring⟩,?_⟩
  intro R₁ r₀ M₁ a₁ B₁ bad₁ hR₁ hr₀ hM₁ ha₁ hB₁
  let I:ℝ:=(n:ℝ)*((n:ℝ)*((b+1:ℝ)*d*M₁))^(n-1)*(Nat.factorial n:ℝ)
  let K:ℝ:=(lipschitzExtensionConstant (EVec n):ℝ)*I*B₁
  have hK:0 ≤ K:=by dsimp[K,I];have h:=hB₁;have hM:=hM₁;positivity
  have hEllR:0 < (ell:ℝ):=by exact_mod_cast hell
  have hSqrt:0 < Real.sqrt (b+1:ℝ):=by positivity
  let δ:=min (1/2:ℝ) (min (a₁/4) ((ell:ℝ)/(4*max K 1*Real.sqrt (b+1:ℝ))))
  have hδ:0 < δ:=lt_min (by norm_num) (lt_min (by have h:=ha₁;positivity) (by positivity))
  have hδ1:δ ≤ 1:=(min_le_left _ _).trans (by norm_num)
  have hδa:2*δ ≤ a₁:=by
    have h:δ ≤ a₁/4 := (min_le_right (1/2:ℝ) _).trans (min_le_left (a₁/4) _)
    linarith[ha₁]
  have hKδ:K*(2*δ) ≤ (ell:ℝ)/(2*Real.sqrt (b+1:ℝ)):=by
    have hδK:δ ≤ (ell:ℝ)/(4*max K 1*Real.sqrt (b+1:ℝ)):=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1:δ*(4*max K 1*Real.sqrt (b+1:ℝ)) ≤ (ell:ℝ):=
      (le_div_iff₀ (by positivity)).mp hδK
    apply (le_div_iff₀ (by positivity :0 < 2*Real.sqrt (b+1:ℝ))).mpr
    have h2:=mul_le_mul_of_nonneg_right (le_max_left K 1)
      (show 0 ≤ 4*δ*Real.sqrt (b+1:ℝ) by positivity)
    nlinarith
  let N:ℝ:=(n:ℝ)^2*((b+1:ℝ)*d*M₁)
  let Ccount:=((4*R₁+9)/δ)^(d*(b+1))
  let Cbig:=max 1 (max bad₁ (max Ccount N))
  have hbig:1 ≤ Cbig:=le_max_left _ _
  have hBadC:bad₁ ≤ Cbig:=(le_max_left _ _).trans (le_max_right _ _)
  have hCount:Ccount ≤ Cbig:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNorm:N ≤ Cbig:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let c:ℝ:=1/(Nat.factorial n:ℝ)
  have hc:0 < c:=by dsimp[c];positivity
  obtain ⟨Q,hQ,hMom⟩:=hA r₀ hr₀ ⌈4*(b+1:ℝ)*R₁⌉₊
  let Q' := actualGroupedBound n h a Bexp 1 Cbig c 1 η Q
  have hQ' : 0 ≤ Q' := by
    unfold Q' actualGroupedBound
    have hP := ballVolumeConstant_nonneg n
    have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    positivity
  refine ⟨Q',hQ',fun P hPR hPr hPM hPa hPB hPbad=>?_⟩
  letI:=P.probability
  have hG (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):
      Nonempty (ActualMapGroupWithLaws (P.μ.map P.F) (b+1) u a Bexp 1 Cbig c P.r₀
        (4*(b+1:ℝ)*P.R) (blockANCModulus d (b+1) C ρ)):=by
    rw [show blockANCModulus d (b+1) C ρ = (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d) from by
      funext t; simp [blockANCModulus,Nat.cast_add,Nat.cast_one]]
    simpa [Bexp,c,Nat.cast_add,Nat.cast_one] using (actual_compact_group_at hd hn P.μ P.F P.FMeas P.DF P.DFMeas P.K P.Kcompact P.Kfull
      P.center P.Rpos P.bound hell1 hρ hC P.perturb P.Mpos P.Bnonneg P.a₀pos
      hδ hδ1 (by simpa [hPa] using hδa) hu.1 hu.2.le P.derivativeBound P.derivative P.derivativeVar
      ((P.BadMass _ hu.1 hu.2).trans (mul_le_mul_of_nonneg_right (by simpa [hPbad] using hBadC) (Real.rpow_nonneg hu.1.le _)))
      (by simpa [hPR] using hCount) (by simpa [hPM] using hNorm) (by simpa [K,I,hPM,hPB] using hKδ))
  let X (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):=Classical.choice (hG u hu)
  let G (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):=(X u hu).group
  have hU:∀u (hu:u∈Ioo (0:ℝ) 1) (i:Fin (G u hu).n) R,1 ≤ R → ballFourierMoment ((G u hu).ν i) (2*h) R ≤ Q*R^(η/2):=by
    intro u hu i R hR
    letI:=(G u hu).prob i
    obtain ⟨z,hSupp⟩:=(X u hu).lawRadius i
    exact hMom _ (fun x _=>by simpa [hPr] using (X u hu).lawANC i x) z (hSupp.mono fun x hx=>(by rw[hPR] at hx;exact hx.trans (Nat.le_ceil _))) R hR
  have hμ:(P.μ.map P.F) univ ≤ 1:=by rw[Measure.map_apply P.FMeas MeasurableSet.univ,preimage_univ,measure_univ]
  have hQm:=actual_grouped_convolution_explicit (P.μ.map P.F) hμ
    (by omega :0 < b+1) ha (by dsimp[Bexp];positivity) zero_le_one hbig hc zero_lt_one
    G hη hη1 hh hQ.le hU
  intro R hR
  exact (hQm R hR).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _)) hQ')

end
end R545.Actual
