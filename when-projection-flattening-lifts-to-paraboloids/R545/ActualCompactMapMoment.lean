module
public import R545.ActualCompactMapGroups
public import R543.ActualANCTranslation

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

def blockANCModulus (d b:ℕ) (C ρ t:ℝ):ℝ:=C*(Real.sqrt (b:ℝ)*t)^ρ*(9:ℝ)^d

theorem blockANCModulus_small (d b:ℕ) (hb:0 < b){C ρ:ℝ}(hC:1 ≤ C) (hρ:0 < ρ):
    ancModulus (blockANCModulus d b C ρ):=by
  intro ε hε
  let A:=C*(9:ℝ)^d
  let B:=Real.sqrt (b:ℝ)
  have hA:0 < A:=by dsimp[A];positivity
  have hB:0 < B:=by dsimp[B];positivity
  let s:=(ε/A)^(1/ρ)/B
  have hs:0 < s:=by dsimp[s];positivity
  refine ⟨s,hs,fun t ht htt=>?_⟩
  have h1:B*t ≤ (ε/A)^(1/ρ):=by
    have hh: t ≤ (ε/A)^(1/ρ)/B:=htt.le
    exact (by simpa[mul_comm] using (le_div_iff₀ hB).mp hh)
  have hp:=Real.rpow_le_rpow (show 0 ≤ B*t by positivity) h1 hρ.le
  rw[←Real.rpow_mul (by positivity),one_div_mul_cancel hρ.ne',Real.rpow_one] at hp
  unfold blockANCModulus
  change C*(B*t)^ρ*9^d ≤ ε
  calc
    _ = A*(B*t)^ρ:=by dsimp[A];ring
    _  ≤  A*(ε/A):=mul_le_mul_of_nonneg_left hp hA.le
    _ = ε:=by field_simp[hA.ne']

/-- The true analytic compact map receiver. The finite derivative bad
mass is supplied separately by the actual jet calculations. -/
structure CompactMapGroupModel (d n b:ℕ) (ell:NNReal) (ρ C a:ℝ) where
  μ:Measure (EVec d)
  probability:IsProbabilityMeasure μ
  F:EVec d → EVec n
  FMeas:Measurable F
  DF:EVec d → EVec d→L[ℝ] EVec n
  DFMeas:Measurable DF
  K:Set (EVec d)
  Kcompact:IsCompact K
  Kfull:μ Kᶜ=0
  center:EVec d
  R:ℝ
  Rpos:0 < R
  bound:K⊆ball center R
  r₀:ℝ
  r₀pos:0 < r₀
  perturb:∀(e:EVec d),‖e‖=1 → ∀(t:ℝ) (E:EVec d → ℝ),LipschitzWith ell E → 
    ∀(z:EVec d) (r t':ℝ),0 < r → r ≤ r₀ → 0 < t' → t' < 1 → 
    μ (perturbTube (affinePerturbed e t E) z r (t'*r)) ≤ ENNReal.ofReal (C*t'^ρ)*μ (ball z (2*r))
  M:ℝ
  Mpos:1 ≤ M
  a₀:ℝ
  a₀pos:0 < a₀
  B:ℝ
  Bnonneg:0 ≤ B
  derivativeBound:∀x∈K,‖DF x‖ ≤ M
  derivative:∀x∈K,∀y∈ball x a₀,HasFDerivAt F (DF y) y
  derivativeVar:∀x∈K,∀y∈ball x a₀,‖DF y-DF x‖ ≤ B*dist y x
  badC:ℝ
  BadMass:∀u:ℝ,0 < u → u < 1 → ((Measure.pi (fun _:Fin b=>μ)) (badSampleGroup DF u)).toReal ≤ badC*u^a

theorem actual_compact_map_model_moment {d n b:ℕ}(hd:0 < d) (hn:0 < n)
    {ell:NNReal}{ρ C a ε:ℝ}(hell:0 < ell) (hell1:(ell:ℝ) ≤ 1)
    (hρ:0 < ρ) (hC:1 ≤ C) (ha:0 < a) (hε:0 < ε):
    ∃p:ℕ,0 < p ∧ Even p ∧ ∀P:CompactMapGroupModel d n (b+1) ell ρ C a,
      ∃Q:ℝ,0 ≤ Q ∧ ∀R≥1,ballFourierMoment (P.μ.map P.F) p R ≤ Q*R^ε:=by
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
  intro P
  letI:=P.probability
  let I:ℝ:=(n:ℝ)*((n:ℝ)*((b+1:ℝ)*d*P.M))^(n-1)*(Nat.factorial n:ℝ)
  let K:ℝ:=(lipschitzExtensionConstant (EVec n):ℝ)*I*P.B
  have hK:0 ≤ K:=by dsimp[K,I];have h:=P.Bnonneg;have hM:=P.Mpos;positivity
  have hEllR:0 < (ell:ℝ):=by exact_mod_cast hell
  have hSqrt:0 < Real.sqrt (b+1:ℝ):=by positivity
  let δ:=min (1/2:ℝ) (min (P.a₀/4) ((ell:ℝ)/(4*max K 1*Real.sqrt (b+1:ℝ))))
  have hδ:0 < δ:=lt_min (by norm_num) (lt_min (by have h:=P.a₀pos;positivity) (by positivity))
  have hδ1:δ ≤ 1:=(min_le_left _ _).trans (by norm_num)
  have hδa:2*δ ≤ P.a₀:=by
    have h:δ ≤ P.a₀/4 := (min_le_right (1/2:ℝ) _).trans (min_le_left (P.a₀/4) _)
    linarith[P.a₀pos]
  have hKδ:K*(2*δ) ≤ (ell:ℝ)/(2*Real.sqrt (b+1:ℝ)):=by
    have hδK:δ ≤ (ell:ℝ)/(4*max K 1*Real.sqrt (b+1:ℝ)):=
      (min_le_right _ _).trans (min_le_right _ _)
    have h1:δ*(4*max K 1*Real.sqrt (b+1:ℝ)) ≤ (ell:ℝ):=
      (le_div_iff₀ (by positivity)).mp hδK
    apply (le_div_iff₀ (by positivity :0 < 2*Real.sqrt (b+1:ℝ))).mpr
    have h2:=mul_le_mul_of_nonneg_right (le_max_left K 1)
      (show 0 ≤ 4*δ*Real.sqrt (b+1:ℝ) by positivity)
    nlinarith
  let N:ℝ:=(n:ℝ)^2*((b+1:ℝ)*d*P.M)
  let Ccount:=((4*P.R+9)/δ)^(d*(b+1))
  let Cbig:=max 1 (max P.badC (max Ccount N))
  have hbig:1 ≤ Cbig:=le_max_left _ _
  have hBadC:P.badC ≤ Cbig:=(le_max_left _ _).trans (le_max_right _ _)
  have hCount:Ccount ≤ Cbig:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNorm:N ≤ Cbig:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let c:ℝ:=1/(Nat.factorial n:ℝ)
  have hc:0 < c:=by dsimp[c];positivity
  have hG (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):
      Nonempty (ActualMapGroupWithLaws (P.μ.map P.F) (b+1) u a Bexp 1 Cbig c P.r₀
        (4*(b+1:ℝ)*P.R) (blockANCModulus d (b+1) C ρ)):=by
    rw [show blockANCModulus d (b+1) C ρ = (fun t=>C*(Real.sqrt (b+1:ℝ)*t)^ρ*(9:ℝ)^d) from by
      funext t; simp [blockANCModulus,Nat.cast_add,Nat.cast_one]]
    simpa [Bexp,c,Nat.cast_add,Nat.cast_one] using (actual_compact_group_at hd hn P.μ P.F P.FMeas P.DF P.DFMeas P.K P.Kcompact P.Kfull
      P.center P.Rpos P.bound hell1 hρ hC P.perturb P.Mpos P.Bnonneg P.a₀pos
      hδ hδ1 hδa hu.1 hu.2.le P.derivativeBound P.derivative P.derivativeVar
      ((P.BadMass _ hu.1 hu.2).trans (mul_le_mul_of_nonneg_right hBadC (Real.rpow_nonneg hu.1.le _)))
      hCount hNorm hKδ)
  let X (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):=Classical.choice (hG u hu)
  let G (u:ℝ) (hu:u∈Ioo (0:ℝ) 1):=(X u hu).group
  obtain ⟨Q,hQ,hMom⟩:=hA P.r₀ P.r₀pos ⌈4*(b+1:ℝ)*P.R⌉₊
  have hU:∀u (hu:u∈Ioo (0:ℝ) 1) (i:Fin (G u hu).n) R,1 ≤ R → ballFourierMoment ((G u hu).ν i) (2*h) R ≤ Q*R^(η/2):=by
    intro u hu i R hR
    letI:=(G u hu).prob i
    obtain ⟨z,hSupp⟩:=(X u hu).lawRadius i
    exact hMom _ (fun x _=>(X u hu).lawANC i x) z (hSupp.mono fun x hx=>hx.trans (Nat.le_ceil _)) R hR
  have hμ:(P.μ.map P.F) univ ≤ 1:=by rw[Measure.map_apply P.FMeas MeasurableSet.univ,preimage_univ,measure_univ]
  obtain ⟨Q',hQ',hQm⟩:=actual_grouped_convolution_at_order (P.μ.map P.F) hμ
    (by omega :0 < b+1) ha (by dsimp[Bexp];positivity) zero_le_one hbig hc zero_lt_one
    G hη hη1 hh hQ.le hU
  refine ⟨Q',hQ',fun R hR=>?_⟩
  exact (hQm R hR).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (min_le_left _ _)) hQ')

end
end R545.Actual
