module

public import R17.BVCompactSmoothApprox
public import R17.ActualForwardWeights
public import R17.ActualDyadicBadBudget

/-! ## R17.HistoryVariation -/

@[expose] public section
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Full actual finite-depth signed integration-by-parts bound.
All scalar functions are true compactly supported Lipschitz functions,
all history probabilities are the actual finite Markov law, and the
increment envelope is the literal shared-radius oscillation estimate.
Neither global variation nor the integrated cancellation is assumed. -/
theorem finite_history_variation (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j))
    (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hGL:∀k,LipschitzWith KG (G k)) (hHL:∀k,LipschitzWith KH (H k))
    (hGC:∀k,HasCompactSupport (G k)) (hHC:∀k,HasCompactSupport (H k))
    (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    (v:ℕ→X d→ℝ) (hvi:∀k,Integrable (v k) volume) (hv0:∀k x,0≤ v k x)
    (hv:∀i k,i≤ k→k≤ N→∀x,|blockIncrement G H i k x|≤ v k x)
    {γ:ℝ} (hγ:0≤γ):
    γ*(∫ x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤
      (∑k∈range (N+1),∫ x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
      (∑k∈range (N+1),∫ x,v k x*runDerivativeRate N P u k x ∂volume)+
      (1+γ)*(∑k∈range (N+1),∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume):=by
  let b:=spatialRunMass N P u
  choose Kb hKb using (fun k i n=>spatialRunMass_lipschitz N P u hu hum hP hPL k i n)
  have hB(k:ℕ)(i:Fin (N+1))(n:I)(x:X d):‖b k i n x‖≤(1:ℝ):=by
    have H:=spatialRunMass_bounds N P u hu hum hP k i n x
    simpa [b,Real.norm_of_nonneg H.1] using H.2
  have hBaseOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*‖gradient (H k) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (hHL k) (hHC k)).bdd_mul (c:=1)
      (hKb k i n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB k i n))
  have hBase(k:ℕ):
      Integrable (fun x=>runStartRate N P u k x*‖gradient (H k) x‖) volume:=by
    simpa only [runStartRate,b,Finset.sum_mul] using
      (integrable_finsetSum (univ:Finset I) (fun n _=>hBaseOne k (timeTag N k) n))
  have hErrOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=
    (lipschitz_compact_cone_error_integrable (hGL k) (hGC k) (lab n) γ).bdd_mul (c:=1)
      (hKb k i n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB k i n))
  have hErr(k:ℕ)(n:I):
      Integrable (fun x=>runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=by
    simpa only [runLabelRate,b,Finset.sum_mul] using
      (integrable_finsetSum (univ:Finset (Fin (N+1))) (fun i _=>hErrOne k i n))
  let A:=fun k:ℕ=>fun x:X d=>runStartRate N P u k x*‖gradient (H k) x‖
  let Z:=fun k:ℕ=>fun x:X d=>∑i:Fin (N+1),∑n:I,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)
  let V:=fun k:ℕ=>fun x:X d=>v k x*runDerivativeRate N P u k x
  let E:=fun k:ℕ=>fun x:X d=>∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ
  have hTerm(k:ℕ)(hk:k≤ N)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)) volume ∧
      Integrable (fun x=>v k x*‖fderiv ℝ (b k i n) x‖) volume ∧
      (∫ x,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n) ∂volume)≤
        ∫ x,v k x*‖fderiv ℝ (b k i n) x‖ ∂volume:=by
    by_cases hi:i.val≤ k
    · obtain ⟨K,hK⟩:=blockIncrement_lipschitz G H hGL hHL i.val k
      exact lipschitz_increment_IBP_bound (hKb k i n) hK (hB k i n)
        (blockIncrement_compact G H hGC hHC _ _) (hvi k) (hv0 k)
        (hv i.val k hi hk) (hlab n)
    · have he:b k i n=0:=spatialRunMass_future_zero N P u hu0 hk (lt_of_not_ge hi) n
      simp only [he,Pi.zero_apply,zero_mul,fderiv_zero,norm_zero,mul_zero,integral_zero,le_refl]
      exact ⟨integrable_zero _ _ _,integrable_zero _ _ _, trivial⟩
  have hZi(k:ℕ)(hk:k≤ N):Integrable (Z k) volume:=
    integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).1))
  have hVi(k:ℕ)(hk:k≤ N):Integrable (V k) volume:=by
    simpa only [V,runDerivativeRate,b,mul_sum] using
      (integrable_finsetSum (univ:Finset (Fin (N+1))) (fun i _=>
        integrable_finsetSum (univ:Finset I) (fun n _=>(hTerm k hk i n).2.1)))
  have hEi(k:ℕ):Integrable (E k) volume:=integrable_finsetSum _ (fun n _=>hErr k n)
  have hZV(k:ℕ)(hk:k≤ N):(∫ x,Z k x ∂volume)≤∫ x,V k x ∂volume:=by
    unfold Z V runDerivativeRate
    simp_rw [mul_sum]
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).1)),
      integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).2.1))]
    apply sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun n _=>(hTerm k hk i n).1),
      integral_finsetSum _ (fun n _=>(hTerm k hk i n).2.1)]
    exact sum_le_sum (fun n _=>(hTerm k hk i n).2.2)
  have hAeG:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (G k) x:=
    ae_all_iff.mpr (fun k=>(hGL k).ae_differentiableAt (μ:=volume))
  have hAeH:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (H k) x:=
    ae_all_iff.mpr (fun k=>(hHL k).ae_differentiableAt (μ:=volume))
  have hAeQ:∀ᵐ x ∂(volume:Measure (X d)),∀i k,DifferentiableAt ℝ (blockMaximum G i k) x:=
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (fun k=>(blockMaximum_lipschitz G hGL i k).ae_differentiableAt (μ:=volume)))
  have hPoint:∀ᵐ x ∂(volume:Measure (X d)),
    γ*‖gradient (blockMaximum G 0 N) x‖≤
      (∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x):=by
    filter_upwards [hAeG,hAeH,hAeQ] with x hxG hxH hxQ
    exact fullMaximum_history_timeMajor N P u hu hu0 hum hP G H lab hlab hxG hxH hxQ hγ
  have hAS:Integrable (fun x=>∑k∈range (N+1),A k x) volume:=
    integrable_finsetSum _ (fun k _=>hBase k)
  have hZS:Integrable (fun x=>∑k∈range (N+1),Z k x) volume:=
    integrable_finsetSum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hES:Integrable (fun x=>∑k∈range (N+1),E k x) volume:=
    integrable_finsetSum _ (fun k _=>hEi k)
  have hL:Integrable (fun x=>γ*‖gradient (blockMaximum G 0 N) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (blockMaximum_lipschitz G hGL 0 N)
      (blockMaximum_compact G hGC 0 N)).const_mul γ
  have hI:=integral_mono_ae hL ((hAS.add hZS).add (hES.const_mul (1+γ))) hPoint
  change (∫ x,γ*‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume at hI
  have hRHS:(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume)=
      (∑k∈range (N+1),∫ x,A k x ∂volume)+(∑k∈range (N+1),∫ x,Z k x ∂volume)+(1+γ)*(∑k∈range (N+1),∫ x,E k x ∂volume):=by
    calc
      _=(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)+
          (∫ x,(1+γ)*(∑k∈range (N+1),E k x) ∂volume):=
        integral_add (hAS.add hZS) (hES.const_mul (1+γ))
      _=((∫ x,∑k∈range (N+1),A k x ∂volume)+(∫ x,∑k∈range (N+1),Z k x ∂volume))+
          (1+γ)*(∫ x,∑k∈range (N+1),E k x ∂volume):=by
        have h:=integral_add hAS hZS
        change (∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)=_ at h
        rw [h,integral_const_mul]
      _=_:=by
        rw [integral_finsetSum _ (fun k _=>hBase k),
          integral_finsetSum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk))),
          integral_finsetSum _ (fun k _=>hEi k)]
  rw [integral_const_mul,hRHS] at hI
  refine hI.trans ?_
  have hEeq(k:ℕ):(∫ x,E k x ∂volume)=∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume:=
    integral_finsetSum _ (fun n _=>hErr k n)
  simp_rw [hEeq]
  apply add_le_add_left
  exact add_le_add_right (sum_le_sum (fun k hk=>hZV k (Nat.le_of_lt_succ (mem_range.mp hk)))) _

end
end R17

end

/-! ## R17.GridHistoryReceiver -/

@[expose] public section
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridHistoryRows (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (k:ℕ) (i j:I) (x:X d):ℝ:=
  gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k x i j

lemma labelProjection_mass {N:ℕ} (u:Fin (N+1)×I→ℝ):
    (∑n:I,labelProjection u n)=∑a,u a:=by
  unfold labelProjection
  rw [sum_comm,Fintype.sum_prod_type]

/-- Exact literal new-run mass equals expected replacement rate,
including the forced initial row. -/
theorem grid_history_start_eq_rate (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ} (hk:k≤ N) (x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x=∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
      gridMixedRate (s k) τ z₀ lab (Θ k) k x i:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  change runStartRate N P u k x=_
  unfold runStartRate spatialRunMass
  cases k with
  | zero=>
    rw [runMass_start_zero N (fun l a b=>P l a b x) u hP hum hu0]
    simp only [marginals,gridMixedRate,if_pos rfl,if_true,mul_one]
    rw [labelProjection_mass,hum]
  | succ k=>
    rw [runMass_start_succ N (fun l a b=>P l a b x) u hP hu0 (by omega)]
    apply sum_congr rfl
    intro i _
    congr 1
    unfold P gridHistoryRows gridMixedRow gridMixedRate
    simp only [Nat.succ_ne_zero,if_false]
    unfold gridReplacementRow gridReplacementRate
    rw [replacementRow_diagonal hτ lab _ _ _ (hν (k+1)) (paddedHat_sum _ _ _) i]
    ring

lemma grid_history_label_eq_marginal (N:ℕ) (s:ℕ→ℝ) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (k:ℕ)(n:I)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runLabelRate N P u k n x = marginals (fun l a b=>P l a b x) (labelProjection u) (k+1) n:=by
  exact runMass_label N _ u k n

/-- Exact expected row cost includes the real new-run rate and true
weighted derivative norm of transition rows. -/
theorem grid_history_expected_cost_eq (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤ N)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) k x=
      runStartRate N P u k x+s k*(∑n,marginals (fun l a b=>P l a b x) (labelProjection u) k n*
        ∑j,‖fderiv ℝ (P k n j) x‖):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  change _=runStartRate N P u k x+_
  rw [grid_history_start_eq_rate N s hτ z₀ lab Θ ν hν u hu0 hum hk x]
  unfold gridExpectedCost gridMixedCost
  change (∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
    (gridMixedRate (s k) τ z₀ lab (Θ k) k x i+s k*∑j,‖fderiv ℝ (P k i j) x‖))=_
  simp_rw [mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Full dyadic R/T receiver: start charge + physical-scale derivative
charge of genuine joint start/label histories is bounded by one causal
geometrically decayed convolution of the actual expected row costs. -/
theorem grid_history_RT_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤ N)(x:X d)
    (hd:∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x+s k*runDerivativeRate N P u k x≤
      pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x) (k+1):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let r:=fun l=>runStartRate N P u l x
  let D:=fun l=>∑n,marginals (fun j a b=>P j a b x) (labelProjection u) l n*∑j,‖fderiv ℝ (P l n j) x‖
  let c:=fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hu':∀n,0≤ labelProjection u n:=fun n=>sum_nonneg (fun i _=>hu (i,n))
  have hD(l:ℕ):0≤ D l:=sum_nonneg (fun n _=>mul_nonneg
    (marginals_nonneg _ _ hu' hP l n) (sum_nonneg (fun j _=>norm_nonneg _)))
  have hr(l:ℕ):0≤ r l:=sum_nonneg (fun n _=>
    (spatialRunMass_bounds N P u hu hum (fun l y=>gridMixedRow_stochastic hτ z₀ lab _ _ _ y) l (timeTag N l) n x).1)
  have H:=runMass_spatial_gradient N P u hu hP hd k
  change runDerivativeRate N P u k x≤∑l∈range (k+1),D l at H
  change r k+s k*runDerivativeRate N P u k x≤ pastDecay c (k+1)
  rw [pastDecay_sum_formula]
  have hA:r k≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*r l:=by
    have H:=single_le_sum (f:=fun l=>(1/2:ℝ)^(k-l)*r l) (fun l _=>mul_nonneg (by positivity) (hr l))
      (show k∈range (k+1) from mem_range.mpr (Nat.lt_succ_self k))
    simpa only [Nat.sub_self,pow_zero,one_mul] using H
  have hB:s k*runDerivativeRate N P u k x≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*(s l*D l):=by
    refine (mul_le_mul_of_nonneg_left H (hs k).le).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have hlk:l≤ k:=Nat.le_of_lt_succ (mem_range.mp hl)
    rw [←halvingScale_ratio s hs hhalf hlk]
    field_simp [(hs l).ne'] <;> ring
  refine (add_le_add hA hB).trans_eq ?_
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have hlN:l≤ N:=(Nat.le_of_lt_succ (mem_range.mp hl)).trans hk
  rw [←mul_add]
  congr 1
  exact (grid_history_expected_cost_eq N s hτ z₀ lab Θ ν hν u hu0 hum hlN x).symm

/-- The actual grid transition rows are differentiable simultaneously
at Lebesgue-a.e. point, by their genuine Lipschitz bounds and Rademacher.
The separate grid-good hat event can be intersected with this event. -/
theorem grid_history_rows_ae_diff (s:ℕ→ℝ)(hs:∀k,0< s k)(τ:ℝ)
    (z₀:LatticeIndex d M)(lab:I→X d)(Θ:ℕ→LatticeIndex d M→X d)(ν:ℕ→LatticeIndex d M→I):
    ∀ᵐ x ∂(volume:Measure (X d)),∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x:=by
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.ae_differentiableAt (μ:=volume)

end
end R17

end

/-! ## R17.ActualHistoryCombine -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma ofReal_integral_le_lintegral_nonneg {f:X d→ℝ} (hf:∀x,0≤ f x):
    ENNReal.ofReal (∫x,f x ∂volume)≤∫⁻x,ENNReal.ofReal (f x) ∂volume:=by
  by_cases hI:Integrable f volume
  · rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hf)]
  · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le

/-- Actual integrated baseline and signed-increment derivative costs
are bounded by the common genuine past-decay weight, using the
already proved actual R/T history bound. -/
theorem gridHistory_spatial_integrals_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0< s k)
    (hhalf:∀k,s (k+1)=s k/2) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0)
    (hum:∑a,u a=1) (H:ℕ→X d→ℝ) (v:ℕ→X d→ℝ) (hv:∀k x,0≤ v k x)
    {R:ℝ} (hR:0≤ R)
    (hbudget:(∑k∈range (N+1),∫⁻x,ENNReal.ofReal
      (gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u) k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∫x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
    (∑k∈range (N+1),∫x,v k x*runDerivativeRate N P u k x ∂volume)≤ R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let A:=fun k (x:X d)=>runStartRate N P u k x*‖gradient (H k) x‖
  let B:=fun k (x:X d)=>v k x*runDerivativeRate N P u k x
  let W:=gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u)
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (hs k) τ z₀ lab _ _ _ i j
  have hstart:∀k x,0 ≤ runStartRate N P u k x:=fun k x=>sum_nonneg fun i _=>
    (spatialRunMass_bounds N P u hu hum hP k (timeTag N k) i x).1
  have hder:∀k x,0 ≤ runDerivativeRate N P u k x:=fun k x=>sum_nonneg fun i _=>sum_nonneg fun n _=>norm_nonneg _
  have hA:∀k x,0 ≤ A k x:=fun k x=>mul_nonneg (hstart k x) (norm_nonneg _)
  have hB:∀k x,0 ≤ B k x:=fun k x=>mul_nonneg (hv k x) (hder k x)
  have hmA:∀k,Measurable (A k):=by
    intro k
    unfold A runStartRate
    apply Measurable.mul
    · apply Finset.measurable_sum
      intro i _
      obtain ⟨K,hK⟩:=spatialRunMass_lipschitz N P u hu hum hP hPL k (timeTag N k) i
      exact hK.continuous.measurable
    · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  have hloc:∀k∈range (N+1),ENNReal.ofReal ((∫x,A k x ∂volume)+(∫x,B k x ∂volume))≤
      ∫⁻x,ENNReal.ofReal (W k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume:=by
    intro k hk
    rw [ENNReal.ofReal_add (integral_nonneg (hA k)) (integral_nonneg (hB k))]
    refine (add_le_add (ofReal_integral_le_lintegral_nonneg (hA k)) (ofReal_integral_le_lintegral_nonneg (hB k))).trans ?_
    rw [←lintegral_add_left (hmA k).ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [grid_history_rows_ae_diff s hs τ z₀ lab Θ ν] with x hx
    rw [←ENNReal.ofReal_add (hA k x) (hB k x)]
    apply ENNReal.ofReal_le_ofReal
    have Hrt:=grid_history_RT_bound N s hs hhalf hτ z₀ lab Θ ν hν u hu hu0 hum (k:=k)
      (by have H:=mem_range.mp hk;omega) x hx
    have hRT:runStartRate N P u k x+s k*runDerivativeRate N P u k x ≤ W k x:=Hrt
    have h1:runStartRate N P u k x ≤ W k x:= (le_add_of_nonneg_right (mul_nonneg (hs k).le (hder k x))).trans hRT
    have h2:s k*runDerivativeRate N P u k x ≤ W k x:=(le_add_of_nonneg_left (hstart k x)).trans hRT
    have h3:runDerivativeRate N P u k x ≤ W k x/s k:=by
      apply (le_div_iff₀ (hs k)).mpr
      rwa [mul_comm]
    unfold A B
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hh:=mul_le_mul_of_nonneg_left h3 (hv k x)
    exact hh.trans_eq (by ring)
  change (∑k∈range (N+1),∫x,A k x ∂volume)+(∑k∈range (N+1),∫x,B k x ∂volume)≤ R
  rw [←sum_add_distrib]
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>add_nonneg (integral_nonneg (hA k)) (integral_nonneg (hB k)))]
  exact (sum_le_sum hloc).trans hbudget

/-- Actual cone-error integrals are paid by the exact label marginal
(the source's ζ); conversion to nonnegative Haar integrals is literal. -/
theorem gridHistory_bad_integrals_bound (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a)
    (hum:∑a,u a=1) (G:ℕ→X d→ℝ) (γ:ℝ) {R:ℝ} (hR:0≤ R)
    (hbudget:(∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
      (gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x*
        reverseConeError (lab i) (gradient (G k) x) γ) ∂volume)≤ ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∑i:I,∫x,runLabelRate N P u k i x*
      reverseConeError (lab i) (gradient (G k) x) γ ∂volume)≤ R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let F:=fun k i x=>runLabelRate N P u k i x*reverseConeError (lab i) (gradient (G k) x) γ
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hF:∀k i x,0 ≤ F k i x:=fun k i x=>mul_nonneg
    (sum_nonneg fun j _=>(spatialRunMass_bounds N P u hu hum hP k j i x).1)
    (reverseConeError_nonneg _ _ _)
  change (∑k∈range (N+1),∑i:I,∫x,F k i x ∂volume)≤ R
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun i _=>integral_nonneg (hF k i))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg (hF _ i))]
  refine (sum_le_sum fun k _=>sum_le_sum fun i _=>ofReal_integral_le_lintegral_nonneg (hF k i)).trans ?_
  have he:∀k i x,runLabelRate N P u k i x=gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x:=
    fun k i x=>grid_history_label_eq_marginal N s τ z₀ lab Θ ν u k i x
  unfold F
  simp_rw [he]
  exact hbudget

end
end R17

end

/-! ## R17.FiniteDirectionNet -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A genuine finite net on the actual Euclidean unit sphere. Its
cardinality depends only on the dimension and the chosen radius, not
on the gradient, number of levels, or spatial grid. -/
theorem finite_unit_net {δ:ℝ} (hδ:0<δ):
    ∃ P:Finset (sphere (0:X d) 1),P.Nonempty ∧
      ∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
  have H:=isCompact_sphere (0:X d) 1
  let U:=fun z:sphere (0:X d) 1=>ball (z.1:X d) δ
  have hcover:sphere (0:X d) 1⊆⋃z,U z:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa [U] using hδ⟩
  obtain ⟨P,hP⟩:=H.elim_finite_subcover U (fun _=>isOpen_ball) hcover
  have hnet:∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
    intro u hu
    have H:=hP (show u∈sphere (0:X d) 1 from by simpa using hu)
    obtain ⟨z,hz⟩:=mem_iUnion.mp H
    obtain ⟨hzP,hzU⟩:=mem_iUnion.mp hz
    refine ⟨⟨z,hzP⟩,?_⟩
    exact (show dist u (z.1:X d)<δ from hzU).le
  obtain ⟨i⟩:=‹Nonempty (Fin d)›
  obtain ⟨j,_⟩:=hnet (EuclideanSpace.single i 1) (by simp)
  exact ⟨P,⟨j.1,j.2⟩,hnet⟩

/-- Each fixed unit label can be used as a designated direction of
a genuine orthonormal basis, with exactly d basis vectors. -/
theorem basis_with_unit_direction (n:X d) (hn:‖n‖=1) (i0:Fin d):
    ∃e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d:=fun _=>n
  let S:Set (Fin d):={i0}
  have H:Orthonormal ℝ (S.restrict v):=by
    rw [orthonormal_iff_ite]
    intro i j
    have hi:i.1=i0:=i.2
    have hj:j.1=i0:=j.2
    have he:i=j:=Subtype.ext (hi.trans hj.symm)
    change @inner ℝ _ _ n n=(if i=j then 1 else 0)
    rw [if_pos he,real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨e,he⟩:=H.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin]:Module.finrank ℝ (X d)=Fintype.card (Fin d))
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17

end

/-! ## R17.ActualSmoothVariation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3500000

lemma smooth_compact_lipschitz {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g):
    ∃K:ℝ≥0,LipschitzWith K g:=by
  obtain ⟨B,hB,hBd⟩:=contDiff_derivative_bounded hg hgc
  refine ⟨⟨B,hB⟩,lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by norm_num)) ?_⟩
  intro x
  exact_mod_cast hBd x

lemma smooth_compact_coordinate_enclosure {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hgc:HasCompactSupport g) {s₀:ℝ} (hs:0< s₀):
    ∃B:ℕ,Function.support g⊆coordinateBox d (s₀*(B:ℝ)):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hgc.isBounded
  obtain ⟨B,hB⟩:=exists_nat_gt (max 1 (R/s₀))
  refine ⟨B,?_⟩
  intro x hx i
  have HH:‖x‖≤ R:=by simpa using hR (subset_tsupport _ hx)
  exact (PiLp.norm_apply_le x i).trans (HH.trans
    (((div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hB)).le.trans_eq (mul_comm _ _)))

/-- Actual complete finite-smooth variation theorem for every full
dyadic band collection, uniform in all mesh scales, input support,
number of levels, and all apertures in the prescribed compact range.
The finite net is chosen before the function, and all actual gradient
densities, Markov probabilities, receiver measures, integration by parts
and signed maxima are constructed without analytic bridge assumptions. -/
theorem actual_smooth_dyadic_variation (n:ℕ) (hd:2≤ n+1) {amin A:ℝ}
    (hamin:0< amin) (hA:amin≤ A):
    let L:=2*A+4
    ∃C:ℝ,0< C ∧ ∀α:ℝ,amin≤α→α≤ A→
      ∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀s₀:ℝ,0< s₀→∀N:ℕ,
      (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ N L N)
        (2*dyadicRadius s₀ N L 0)) α g) x‖ ∂volume)≤ C*(∫x,‖gradient g x‖ ∂volume):=by
  let d:=n+1
  let L:ℝ:=2*A+4
  let τ:ℝ:=1/40
  have hτ:0<τ:=by norm_num [τ]
  have hτmax:τ≤1/40:=le_rfl
  have hLp:0< L:=by unfold L;linarith
  have hL:1≤ L:=by unfold L;linarith
  have hL':2*A+4≤ L:=le_rfl
  have hd0:0< d:=by dsimp [d];omega
  obtain ⟨S,hS,hnet⟩:=finite_unit_net (d:=d) (δ:=τ/16) (by positivity)
  let I:=↥S
  letI:Fintype I:=inferInstance
  letI:DecidableEq I:=Classical.decEq I
  letI:Nonempty I:=hS.to_subtype
  let iref:I:=Classical.choice (inferInstance:Nonempty I)
  let lab:I→X d:=fun i=>i.1.1
  have hlab:∀i,‖lab i‖=1:=fun i=>by simpa [lab,mem_sphere,dist_zero_right] using i.1.property
  let i0:Fin d:=⟨0,hd0⟩
  choose e he using (fun i:I=>basis_with_unit_direction (lab i) (hlab i) i0)
  let e₀:=lab iref
  have he₀:‖e₀‖=1:=hlab iref
  obtain ⟨Cbad,hCbad,HB⟩:=actualDyadicBadBudget (I:=I) n hd hamin hA hL hL' hτ hτmax
  let γ:=apertureConeGamma d
  have hγ:0<γ:=by unfold γ apertureConeGamma apertureConeEps;positivity
  let Csp:=spatialBudgetConstant d A τ
  have hCsp:0 ≤ Csp:=spatialBudgetConstant_nonneg d A τ
  let C:= (Csp+(1+γ)*Cbad+1)/γ
  have hC:0< C:=div_pos (by linarith [mul_nonneg (show 0≤1+γ by linarith) hCbad]) hγ
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc s₀ hs N
  have hα:0≤α:=hamin.le.trans hαmin
  obtain ⟨K,hLip⟩:=smooth_compact_lipschitz hg hgc
  obtain ⟨B,hBox⟩:=smooth_compact_coordinate_enclosure hgc hs
  obtain ⟨M,hM⟩:=exists_nat_gt ((B:ℝ)+30*(2:ℝ)^N)
  let z₀:LatticeIndex d M:=⟨fun _=>0,gridBox_mem.mpr (fun _=>by constructor <;> omega)⟩
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  have hΘ:∀k z,‖Θ k z‖=1:=by
    intro k z
    unfold Θ preferredDirection θ forwardDirection
    exact gridDirection_unit e₀ he₀ _ _ _
  choose ν hν' using (fun k z=>hnet (Θ k z) (hΘ k z))
  have hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16:=fun k z=>by rw [norm_sub_rev];exact hν' k z
  let u:Fin (N+1)×I→ℝ:=pointMass (timeTag N 0,iref)
  have hu:∀a,0 ≤ u a:=pointMass_nonneg _
  have hum:∑a,u a=1:=pointMass_sum _
  have hu0:∀a,0< a.1.val→u a=0:=by
    intro a ha
    unfold u pointMass
    have h:a≠(timeTag N 0,iref):=by
      intro hh
      have H:a.1.val=(timeTag N 0).val:=congrArg (fun a:Fin (N+1)×I=>a.1.val) hh
      rw [timeTag_val (Nat.zero_le N)] at H
      omega
    simp [h]
  let U:=labelProjection u
  have hU:∀i,0 ≤ U i:=fun i=>sum_nonneg fun j _=>hu (j,i)
  have hUm:∑i,U i=1:=(labelProjection_mass u).trans hum
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (forwardScale_pos hs N k) τ z₀ lab _ _ _ i j
  let G:=dyadicG s₀ N L α g
  let H:=dyadicH s₀ N g
  let W:=dyadicW s₀ N L α g
  let v:=finerDiameter G H W N
  have hGL:∀k,LipschitzWith K (G k):=fun k=>signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hHL:∀k,LipschitzWith K (H k):=fun k=>bumpAverage_lipschitz _ hLip hgc
  have hWL:∀k,LipschitzWith K (W k):=fun k=>signedBand_lipschitz hLip isCompact_singleton (Set.singleton_nonempty _) hα
  have hGC:∀k,HasCompactSupport (G k):=fun k=>signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k)
    hg.continuous hgc (dyadicBand_nonempty hs hLp N k) hα (by linarith [dyadicRadius_pos hs hLp N k])
    (fun r hr=>⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  have hHC:∀k,HasCompactSupport (H k):=fun k=>bumpAverage_compact _ hgc
  have hWC:∀k,HasCompactSupport (W k):=by
    intro k
    exact signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hg.continuous hgc (Set.singleton_nonempty _) hα
      (by linarith [dyadicRadius_pos hs hLp N k]) (by
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨by linarith [dyadicRadius_pos hs hLp N k],le_rfl⟩)
  have hvI:∀k,Integrable (v k) volume:=fun k=>finerDiameter_integrable G H W N k
    (fun l=>(hGL l).continuous.measurable) (fun l=>(hHL l).continuous.measurable) (fun l=>(hWL l).continuous.measurable)
    (fun l=>(hGL l).continuous.integrable_of_hasCompactSupport (hGC l))
    (fun l=>(hHL l).continuous.integrable_of_hasCompactSupport (hHC l))
    (fun l=>(hWL l).continuous.integrable_of_hasCompactSupport (hWC l))
  have hv0:∀k x,0 ≤ v k x:=finerDiameter_nonneg G H W N
  have hv:∀i k,i≤ k→k≤ N→∀x,|blockIncrement G H i k x|≤ v k x:=by
    intro i k hik hk x
    have HH:=finerDiameter_bound_current G H W N k hk x
    unfold blockIncrement
    by_cases he:k=i
    · rw [if_pos he,he,blockMaximum_self]
      simpa [v,he] using HH.1
    · rw [if_neg he]
      have hlt:i≤ k-1:=by omega
      have hk0:0< k:=by omega
      have HB:=blockMaximum_succ G hlt x
      rw [show k-1+1=k by omega] at HB
      rw [HB]
      have H1:=max_increment_shared ((dyadicW_previous hα hg.continuous N k x hk0 hs hLp).trans
        (blockMaximum_ge G hlt le_rfl x)) (dyadicW_current hs hLp hα hg.continuous N k x)
        ((le_abs_self _).trans HH.2)
      rw [abs_of_nonneg H1.1]
      exact H1.2
  let V:=∫x,‖gradient g x‖ ∂volume
  have hV:0 ≤ V:=integral_nonneg fun _=>norm_nonneg _
  have Hsp:=actualDyadicSpatialBudget hs hLp hL' hα hαA hd0 hg hgc hLip N B hBox hM e₀ he₀ hτ hτmax z₀ lab U hU hUm ν hν
  have Hbad:=HB α hαmin hαA hg hgc hLip hs M N B hBox hM e₀ he₀ z₀ lab U hU hUm ν hν e i0 he
  have Hsp':(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν U k x*
      (‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ ENNReal.ofReal (Csp*V):=Hsp
  have H1:=gridHistory_spatial_integrals_bound N s (forwardScale_pos hs N) (forwardScale_half s₀ N)
    hτ z₀ lab Θ ν hν u hu hu0 hum H v hv0 (mul_nonneg hCsp hV) Hsp'
  have H2:=gridHistory_bad_integrals_bound N s hτ z₀ lab Θ ν u hu hum G γ (mul_nonneg hCbad hV) Hbad
  have Htotal:=finite_history_variation N P u hu hu0 hum hP hPL G H hGL hHL hGC hHC lab hlab v hvI hv0 hv hγ.le
  have H3:γ*(∫x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤(Csp+(1+γ)*Cbad)*V:=by
    refine Htotal.trans ?_
    have HH:=add_le_add H1 (mul_le_mul_of_nonneg_left H2 (show 0≤1+γ by linarith))
    exact HH.trans_eq (by ring)
  rw [dyadicG_fullBand hs hLp hα hg.continuous N] at H3
  change _≤ C*V
  apply (mul_le_mul_iff_of_pos_left hγ).mp
  refine H3.trans ?_
  have heq:γ*(C*V)=(Csp+(1+γ)*Cbad+1)*V:=by unfold C;field_simp [hγ.ne']
  rw [heq]
  linarith [hV]

/-- Symmetric dyadic exhaustion [2^-N,2^(N+1)], the exact compact
intervals used by the all-radius BV limit receiver. -/
theorem actual_smooth_symmetric_variation (n:ℕ) (hd:2≤ n+1) {amin A:ℝ}
    (hamin:0< amin) (hA:amin≤ A):
    ∃C:ℝ,0< C ∧ ∀α:ℝ,amin≤α→α≤ A→∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀N:ℕ,(∫x,‖gradient (signedBand (Set.Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))) α g) x‖ ∂volume)≤
        C*(∫x,‖gradient g x‖ ∂volume):=by
  obtain ⟨C,hC,H⟩:=actual_smooth_dyadic_variation n hd hamin hA
  refine ⟨C,hC,?_⟩
  intro α ha hαA g hg hgc N
  let L:ℝ:=2*A+4
  have hL:0< L:=by unfold L;linarith
  let s₀:=L*((2:ℝ)^N)⁻¹
  have hs:0< s₀:=mul_pos hL (inv_pos.mpr (by positivity))
  have H1:=H α ha hαA g hg hgc s₀ hs (2*N)
  have hlo:dyadicRadius s₀ (2*N) L (2*N)=((2:ℝ)^N)⁻¹:=by
    unfold dyadicRadius forwardScale s₀
    field_simp [hL.ne'] <;> ring
  have hup:2*dyadicRadius s₀ (2*N) L 0=(2:ℝ)^(N+1):=by
    unfold dyadicRadius forwardScale s₀
    rw [pow_zero,div_one,show 2*N=N+N by omega,pow_add,pow_succ]
    field_simp [hL.ne'] <;> ring
  change (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ (2*N) L (2*N))
    (2*dyadicRadius s₀ (2*N) L 0)) α g) x‖ ∂volume)≤_ at H1
  rw [hlo,hup] at H1
  exact H1

end
end R17

end
