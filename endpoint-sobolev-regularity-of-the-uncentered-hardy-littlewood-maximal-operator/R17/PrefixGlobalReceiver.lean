module

public import R17.AverageDerivative
public import R17.MarkovGradient
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! ## R17.DirectionSpatialRows -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

lemma replacementRow_linear (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→ℝ) (hs:∑z,φ z=1) (n j:I):
    replacementRow τ lab θ ν φ n j=pointMass n j+
      ∑z,φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j) := by
  unfold replacementRow
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j)=φ z*pointMass n j+
        φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j):=by
    intro z
    ring
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

lemma pointMass_distance_le_two (i j:I):rowL1 (pointMass i) (pointMass j)≤2:=by
  unfold rowL1
  calc
    _≤∑k,(pointMass i k+pointMass j k):=sum_le_sum fun k _=>by
      simpa only [abs_of_nonneg (pointMass_nonneg _ _)] using abs_sub (pointMass i k) (pointMass j k)
    _=2:=by rw [sum_add_distrib,pointMass_sum,pointMass_sum];norm_num

/-- Exact weighted active-hat row comparison. Neither a positive lower
bound on hat weights nor number of all grid points occurs. -/
theorem replacementRow_difference (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z):=by
  unfold rowL1
  simp_rw [replacementRow_linear τ lab θ ν φ hφ,replacementRow_linear τ lab θ ν ψ hψ,add_sub_add_left_eq_sub,
    ←sum_sub_distrib,←sub_mul]
  have H:∀j:I,|(∑z,(φ z-ψ z)*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j))|≤
      ∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z)*|pointMass (ν z) j-pointMass n j| := by
    intro j
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro z _
    rw [abs_mul,abs_mul,abs_of_nonneg (replaceProbability_nonneg _ _ _)]
  refine (sum_le_sum fun j _=>H j).trans ?_
  rw [sum_comm]
  simp_rw [←mul_sum]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (abs_nonneg _) (replaceProbability_nonneg _ _ _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Source's active replacement probability dominance by the
endpoint-averaged row rate plus spatial angular defect. -/
theorem active_replace_compare {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ψ:Z→ℝ) (hψ:∀z,0≤ψ z) (hs:∑z,ψ z=1)
    (n:I) (z:Z) (θq:X d) {e:ℝ} (he:0≤ e)
    (hz:‖θ z-θq‖^2≤ e)
    (hactive:∀w,ψ w≠0→‖θ w-θq‖^2≤ e):
    replaceProbability τ (lab n) (θ z)≤
      2*replacementRate τ lab θ ψ n+8*e/τ^2 := by
  have hpair:∀w,ψ w≠0→ replaceProbability τ (lab n) (θ z)≤
      2*replaceProbability τ (lab n) (θ w)+8*e/τ^2 := by
    intro w hw
    have H:=norm_sub_le (θ z-θq) (θ w-θq)
    rw [sub_sub_sub_cancel_right] at H
    have hsq:‖θ z-θ w‖^2≤4*e:=by
      have h1:‖θ z-θ w‖^2≤(‖θ z-θq‖+‖θ w-θq‖)^2:=by
        exact pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith [sq_nonneg (‖θ z-θq‖-‖θ w-θq‖),hactive w hw,h1]
    refine (replaceProbability_compare hτ (lab n) (θ z) (θ w)).trans ?_
    rw [div_pow]
    have HH:‖θ z-θ w‖^2/τ^2≤4*e/τ^2:=div_le_div_of_nonneg_right hsq (sq_nonneg _)
    rw [show 8*e/τ^2=2*(4*e/τ^2) by ring]
    linarith
  have hmul:∀w,ψ w*replaceProbability τ (lab n) (θ z)≤
      ψ w*(2*replaceProbability τ (lab n) (θ w)+8*e/τ^2):=by
    intro w
    by_cases hw:ψ w=0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hpair w hw) (hψ w)
  have H := sum_le_sum (s:=univ) (fun w _=>hmul w)
  rw [←sum_mul,hs,one_mul] at H
  unfold replacementRate
  simp_rw [mul_add,show ∀w,ψ w*(2*replaceProbability τ (lab n) (θ w))=
    2*(ψ w*replaceProbability τ (lab n) (θ w)) by intro w;ring] at H
  rw [sum_add_distrib,←mul_sum,←sum_mul,hs,one_mul] at H
  exact H

/-- The actual finite grid-independent comparison follows by restricting
to the active support union. A bound M for every active replacement
probability is the genuine endpoint row rate plus angular cost above. -/
theorem replacementRow_active_L1 {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I)
    {M δ:ℝ} (hM:0≤ M) (hδ:0≤δ)
    (hprob:∀z,φ z≠0∨ψ z≠0→ replaceProbability τ (lab n) (θ z)≤ M)
    (hhat:∀z,|φ z-ψ z|≤δ):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M := by
  refine (replacementRow_difference τ lab θ ν φ ψ hφ hψ n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M=
      2*(((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z≠0∨ψ z≠0)
    (f:=fun z=>|φ z-ψ z| *replaceProbability τ (lab n) (θ z))]
  have hzero : (∑z∈univ.filter (fun z=>¬(φ z≠0∨ψ z≠0)),|φ z-ψ z| *
      replaceProbability τ (lab n) (θ z))=0:=by
    apply sum_eq_zero
    intro z hz
    have H:φ z=0∧ψ z=0:=by simpa using (mem_filter.mp hz).2
    simp [H.1,H.2]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hhat z) (hprob z (mem_filter.mp hz).2)
    (replaceProbability_nonneg _ _ _) hδ)).trans_eq ?_
  simp [mul_assoc]

end
end R17

end

/-! ## R17.DirectionRowDerivative -/

@[expose] public section

namespace R17
open Real Metric Set Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Zero-value nonnegative hats have zero actual Frechet derivative
at every point, even under the usual fderiv convention outside the
differentiability set. This removes inactive hats from the row cost. -/
lemma nonnegative_zero_fderiv {f:X d→ℝ} (hf:∀x,0≤ f x) {x:X d} (hx:f x=0):
    fderiv ℝ f x=0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Eventually.of_forall (fun y=>by rw [hx];exact hf y)

/-- Real differentiable replacement row with the actual local partition
of unity. The derivative of the unit-mass component cancels, and only
the probability-weighted active hat variations are charged. -/
theorem replacementRow_gradient {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*∑z,replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖ := by
  let p:=fun z=>replaceProbability τ (lab n) (θ z)
  let D:=fun z=>fderiv ℝ (φ z) x
  have hder (j:I):
      fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x=
        ∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z := by
    have he : (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j)=ᶠ[𝓝 x]
        fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y := by
      filter_upwards [hpartition] with y hy
      rw [replacementRow_linear τ lab θ ν _ hy]
      congr 1
      apply sum_congr rfl
      intro z _
      unfold p
      ring
    have H : HasFDerivAt (fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y)
       (∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z) x :=
      (HasFDerivAt.fun_sum (fun z _=>(hd z).hasFDerivAt.const_mul _)).const_add _
    exact (H.congr_of_eventuallyEq he).fderiv
  simp_rw [hder]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans ?_
  have hp:∀z,0≤ p z:=fun z=>replaceProbability_nonneg _ _ _
  simp_rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
  rw [sum_comm]
  have H:∀z:Z,(∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)=
      p z*‖D z‖*rowL1 (pointMass (ν z)) (pointMass n):=by
    intro z
    unfold rowL1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change (∑z,∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)≤_
  simp_rw [H]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (replaceProbability_nonneg _ _ _) (norm_nonneg _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Inactive derivative removal and active probability dominance give
the actual local l¹ derivative cost, with cardinality of active hats
rather than the total (arbitrarily large) spatial grid. -/
theorem replacementRow_gradient_active {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x)
    (hn:∀z y,0≤φ z y) (n:I) {M K:ℝ} (hM:0≤ M) (hK:0≤ K)
    (hprob:∀z,φ z x≠0→ replaceProbability τ (lab n) (θ z)≤ M)
    (hder:∀z,‖fderiv ℝ (φ z) x‖≤ K):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K := by
  refine (replacementRow_gradient lab θ ν φ hpartition hd n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K=2*(((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z x≠0)
    (f:=fun z=>replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)]
  have hzero:(∑z∈univ.filter (fun z=>¬φ z x≠0),replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)=0:=by
    apply sum_eq_zero
    intro z hz
    have hφ:φ z x=0:=by simpa using (mem_filter.mp hz).2
    rw [nonnegative_zero_fderiv (hn z) hφ,norm_zero,mul_zero]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hprob z (mem_filter.mp hz).2) (hder z)
    (norm_nonneg _) hM)).trans_eq ?_
  simp [mul_assoc]

end
end R17

end

/-! ## R17.PaddedHats -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d M:ℕ}

def paddedHat (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):ℝ:=
    tensorHat s p.1 x+(if p=z₀ then 1-∑q:LatticeIndex d M,tensorHat s q.1 x else 0)

lemma subtype_hats_subpartition (s:ℝ) (x:X d):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)≤1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact finite_tensorHats_subpartition s _ x

lemma paddedHat_nonneg (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):
    0≤ paddedHat s z₀ p x:=by
  unfold paddedHat
  apply add_nonneg (tensorHat_nonneg _ _ _)
  split_ifs
  · exact sub_nonneg.mpr (subtype_hats_subpartition s x)
  · exact le_rfl

lemma paddedHat_sum (s:ℝ) (z₀:LatticeIndex d M) (x:X d):
    (∑p:LatticeIndex d M,paddedHat s z₀ p x)=1:=by
  unfold paddedHat
  rw [sum_add_distrib,sum_ite_eq']
  simp

lemma subtype_hat_partition {s:ℝ} (hs:0< s) {x:X d} (hx:∀i,|x i|< s*(M:ℝ)):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)=1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)=1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact gridBox_partition_interior hs hx

lemma paddedHat_eq_interior {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    paddedHat s z₀ p x=tensorHat s p.1 x:=by
  unfold paddedHat
  rw [subtype_hat_partition hs hx,sub_self]
  split_ifs <;> ring

lemma paddedHat_eventually_eq {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    (paddedHat s z₀ p)=ᶠ[𝓝 x] tensorHat s p.1:=by
  have H:∀i:Fin d,∀ᶠy in 𝓝 x,|y i|< s*(M:ℝ):=by
    intro i
    exact ((EuclideanSpace.proj i).continuous.abs.continuousAt.eventually_lt continuousAt_const (hx i))
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  exact paddedHat_eq_interior hs z₀ p hy

lemma finiteLipschitz_sum {Z:Type*} [Fintype Z] [DecidableEq Z] (f:Z→X d→ℝ)
    (hf:∀z,∃K:ℝ≥0,LipschitzWith K (f z)):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>∑z,f z x):=by
  have H:∀s:Finset Z,∃K:ℝ≥0,LipschitzWith K (fun x=>∑z∈s,f z x):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      refine ⟨0,?_⟩
      simp only [sum_empty]
      exact LipschitzWith.const (0:ℝ)
    | insert z s hz ih=>
      obtain ⟨K,hK⟩:=hf z
      obtain ⟨L,hL⟩:=ih
      exact ⟨K+L,by simpa [sum_insert hz] using hK.add hL⟩
  exact H univ

/-- A global extension of the finite hat partition. The artificial
default mass is identically absent on every genuine padded interior,
so local derivatives and weights are the original lattice hats. -/
theorem paddedHat_lipschitz {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M):
    ∃K:ℝ≥0,LipschitzWith K (paddedHat s z₀ p):=by
  let L:ℝ≥0:=d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)
  have hL:LipschitzWith L (tensorHat s p.1):=tensorHat_lipschitz hs _
  by_cases h:p=z₀
  · obtain ⟨K,hK⟩:=finiteLipschitz_sum (fun q:LatticeIndex d M=>tensorHat s q.1)
      (fun q=>⟨L,tensorHat_lipschitz hs _⟩)
    have H:LipschitzWith K (fun x=>1-∑q:LatticeIndex d M,tensorHat s q.1 x):=by
      have hC:LipschitzWith 0 (fun _:X d=>(1:ℝ)):=LipschitzWith.const _
      simpa only [zero_add] using hC.sub hK
    refine ⟨L+K,?_⟩
    have he:paddedHat s z₀ p=(fun x=>tensorHat s p.1 x+(1-∑q:LatticeIndex d M,tensorHat s q.1 x)):=by
      funext x;unfold paddedHat;rw [if_pos h]
    rw [he]
    exact hL.add H
  · refine ⟨L,?_⟩
    have he:paddedHat s z₀ p=tensorHat s p.1:=by funext x;unfold paddedHat;rw [if_neg h,add_zero]
    rw [he]
    exact hL

lemma paddedHat_differentiable_ae {s:ℝ} (hs:0< s) (z₀:LatticeIndex d M):
    ∀ᵐx ∂(volume:Measure (X d)),∀p,DifferentiableAt ℝ (paddedHat s z₀ p) x:=by
  apply ae_all_iff.mpr
  intro p
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ p
  exact hK.ae_differentiableAt

set_option backward.isDefEq.respectTransparency false in
lemma tensorHat_LipConst_real (d : ℕ) {s : ℝ} (hs : 0<s) :
    ((d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩ : ℝ≥0) : ℝ≥0) : ℝ) = (d:ℝ)/s := by
  change (d • s⁻¹ : ℝ) = (d:ℝ)/s
  rw [nsmul_eq_mul,div_eq_mul_inv]

set_option backward.isDefEq.respectTransparency false in
lemma paddedHat_derivative_interior {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    ‖fderiv ℝ (paddedHat s z₀ p) x‖≤(d:ℝ)/s:=by
  rw [(paddedHat_eventually_eq hs z₀ p hx).fderiv_eq]
  have H:=norm_fderiv_le_of_lipschitz ℝ (tensorHat_lipschitz hs p.1) (x₀:=x)
  change ‖fderiv ℝ (tensorHat s p.1) x‖ ≤ (d • s⁻¹ : ℝ) at H
  simpa only [nsmul_eq_mul,←div_eq_mul_inv] using H

/-- The actual active finite hats retain the uniform 2^d count after
passing to the finite lattice-index subtype. -/
theorem subtype_active_hats_card (s:ℝ) (x:X d):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>tensorHat s p.1 x≠0)).card≤2^d:=by
  let F:Finset (LatticeIndex d M):=univ.filter (fun p=>tensorHat s p.1 x≠0)
  have H:F.card=(F.map ⟨Subtype.val,Subtype.val_injective⟩).card:=(card_map _).symm
  rw [H]
  refine (Finset.card_le_card (show F.map ⟨Subtype.val,Subtype.val_injective⟩⊆(gridBox d M).filter (fun p=>tensorHat s p x≠0) from ?_)).trans
    (finite_active_hats_card s _ x)
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_map.mp hp
  exact mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩

lemma paddedHat_active_card_interior {s:ℝ} (hs:0< s) (z₀:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>paddedHat s z₀ p x≠0)).card≤2^d:=by
  simp_rw [paddedHat_eq_interior hs z₀ _ hx]
  exact subtype_active_hats_card s x

end
end R17

end

/-! ## R17.DirectionBadLabels -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

def forcedRow (ν:Z→I) (φ:Z→ℝ) (_n j:I):ℝ :=
  ∑z,φ z*pointMass (ν z) j

lemma forcedRow_stochastic (ν:Z→I) (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1):
    RowStochastic (forcedRow ν φ):=by
  constructor
  · intro n j
    exact sum_nonneg fun z _=>mul_nonneg (hφ z) (pointMass_nonneg _ _)
  · intro n
    unfold forcedRow
    rw [sum_comm]
    simp_rw [←mul_sum,pointMass_sum,mul_one,hs]

/-- At the forced first step, a label far from a good spatial centre
has exactly zero mass. This is an identity for the actual finite row. -/
theorem forcedRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    forcedRow ν φ n j=0 := by
  unfold forcedRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    simp [pointMass,hne]

/-- The source clipped replacement really makes all too-distant labels
impossible after a good step: retaining a label farther than 2τ from
any active preferred direction has probability exactly zero. -/
theorem replacementRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    replacementRow τ lab θ ν φ n j=0:=by
  unfold replacementRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    rw [show pointMass (ν z) j=0 by simp [pointMass,hne],mul_zero,add_zero]
    by_cases hn:j=n
    · have H:=norm_add_le (lab j-θ z) (θ z-θq)
      rw [sub_add_sub_cancel] at H
      have H':2*τ≤‖lab n-θ z‖:=by rw [←hn];linarith [hnear z hz]
      rw [replaceProbability_full hτ H',sub_self,zero_mul,mul_zero]
    · simp [pointMass,hn]

theorem marginal_far_zero_after_row {u:I→ℝ} {P:I→I→ℝ} (j:I) (h:∀n,P n j=0):
    rowPush u P j=0:=by unfold rowPush;simp [h]

/-- Supremum bound for true finite marginals on a good spatial region,
with the source angular charge. This is a quantified pointwise-to-sup
bridge, not an assumed essential-sup estimate. -/
theorem badLabel_sup_charge {Y:Type*} [Nonempty Y] (lab:I→X d) (θq:X d)
    (ζ:Y→I→ℝ) (hζ:∀x n,0≤ζ x n ∧ ζ x n≤1)
    {E τ:ℝ} (hE:0≤ E) (hτ:0<τ)
    (hzero:E≤(τ/16)^2→∀x n,1/4<‖lab n-θq‖→ ζ x n=0):
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤
      (Fintype.card I:ℝ)*E/(τ/16)^2 := by
  have hb:∀n,sSup (Set.range fun x=>ζ x n)≤1:=fun n=>csSup_le (Set.range_nonempty _) (by
    rintro z ⟨x,rfl⟩
    exact (hζ x n).2)
  by_cases h:E≤(τ/16)^2
  · have H:∀n:I, n∈univ.filter (fun n=>1/4<‖lab n-θq‖)→sSup (Set.range fun x=>ζ x n)=0:=by
      intro n hn
      have he:(fun x=>ζ x n)=(fun _ :Y=>(0:ℝ)):=funext fun x=>hzero h x n (mem_filter.mp hn).2
      rw [he,Set.range_const,csSup_singleton]
    rw [sum_eq_zero (fun n hn=>H n hn)]
    positivity
  · have H: (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤(Fintype.card I:ℝ):=by
      refine (sum_le_sum (fun n _=>hb n)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_univ _
    refine H.trans ?_
    apply (le_div_iff₀ (by positivity:(0:ℝ)<(τ/16)^2)).mpr
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg _)

end
end R17

end

/-! ## R17.ActualGridRows -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridReplacementRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):I→I→ℝ:=
  replacementRow τ lab θ ν (fun z=> paddedHat s z₀ z x)

def gridReplacementRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):ℝ:=
  replacementRate τ lab θ (fun z=> paddedHat s z₀ z x) n

lemma gridReplacementRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):
    RowStochastic (gridReplacementRow s τ z₀ lab θ ν x):=
  replacementRow_stochastic hτ lab θ ν _ (fun z=> paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)

lemma gridReplacementRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):
    0≤ gridReplacementRate s τ z₀ lab θ x n:=
  replacementRate_nonneg lab θ _ (fun z=> paddedHat_nonneg s z₀ z x) n

lemma gridReplacementRow_lipschitz {s:ℝ} (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=> gridReplacementRow s τ z₀ lab θ ν x n j):=by
  unfold gridReplacementRow replacementRow
  apply finiteLipschitz_sum
  intro z
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
  let C:ℝ:=(1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j
  refine ⟨K*‖C‖₊,?_⟩
  change LipschitzWith _ (fun x=> paddedHat s z₀ z x*C)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
  have H:=hK.dist_le_mul x y
  rw [Real.dist_eq] at H
  nlinarith only [mul_le_mul_of_nonneg_right H (abs_nonneg C)]

set_option backward.isDefEq.respectTransparency false in
/-- True local row estimates at two physical points of the padded
interior. The angular defect is computed from the actual preferred
grid direction and both actual active hat sets. -/
theorem actualGridRow_estimate {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*spatialDefect a θ q/τ^2
    gridReplacementRate s τ z₀ lab Θ x n≤ L ∧
    rowL1 (gridReplacementRow s τ z₀ lab Θ ν x n)
      (gridReplacementRow s τ z₀ lab Θ ν y n)≤4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*L ∧
    s*(∑j,‖fderiv ℝ (fun z=> gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤
      2*(2^d:ℝ)*(d:ℝ)*L := by
  classical
  let Θ:=preferredDirection a θ
  let P:=fun z:LatticeIndex d M=> paddedHat s z₀ z
  let e:=spatialDefect a θ q
  let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*e/τ^2
  have hL:0≤ L:=by
    unfold L
    exact add_nonneg (mul_nonneg (by norm_num) (gridReplacementRate_nonneg s τ z₀ lab Θ y n))
      (div_nonneg (mul_nonneg (by norm_num) (spatialDefect_nonneg a θ q)) (sq_nonneg _))
  have hprob:∀z,P z x≠0∨P z y≠0→ replaceProbability τ (lab n) (Θ z)≤ L:=by
    intro z hz
    apply active_replace_compare hτ lab Θ (fun z=> P z y) (fun z=> paddedHat_nonneg s z₀ z y)
      (paddedHat_sum s z₀ y) n z (θ q) (spatialDefect_nonneg a θ q)
    · apply spatialDefect_dominates
      apply hactive
      simpa only [P,paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy] using hz
    · intro z' hz'
      apply spatialDefect_dominates
      apply hactive
      right
      simpa only [P,paddedHat_eq_interior hs z₀ _ hy] using hz'
  have hP:∀z,0≤ P z x:=fun z=> paddedHat_nonneg s z₀ z x
  change gridReplacementRate s τ z₀ lab Θ x n≤ L ∧ _∧_
  refine ⟨?_,?_,?_⟩
  · change (∑z,P z x*replaceProbability τ (lab n) (Θ z))≤ L
    calc
      _≤∑z,P z x*L:=sum_le_sum fun z _=> by
        by_cases hz:P z x=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hprob z (Or.inl hz)) (hP z)
      _=L:=by rw [←sum_mul,paddedHat_sum,one_mul]
  · have hcard:((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card≤2*2^d:=by
      rw [Finset.filter_or]
      refine (Finset.card_union_le _ _).trans ?_
      have Hx:=paddedHat_active_card_interior hs z₀ hx
      have Hy:=paddedHat_active_card_interior hs z₀ hy
      change _ ≤ 2*2^d
      exact (add_le_add Hx Hy).trans_eq (by ring)
    have hhat:∀z,|P z x-P z y|≤((d:ℝ)/s)*‖x-y‖:=by
      intro z
      dsimp only [P]
      rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
      have H:=(tensorHat_lipschitz hs z.1).dist_le_mul x y
      change dist (tensorHat s z.1 x) (tensorHat s z.1 y) ≤ (d • s⁻¹ : ℝ) * dist x y at H
      simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,nsmul_eq_mul,←div_eq_mul_inv] using H
    have H:=replacementRow_active_L1 lab Θ ν (fun z=> P z x) (fun z=> P z y)
      (paddedHat_sum s z₀ x) (paddedHat_sum s z₀ y) n hL
      (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg _)) hprob hhat
    refine H.trans ?_
    have Hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hcard
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hc (by norm_num:0≤(2:ℝ)))
      (mul_nonneg (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y))) hL)
    convert HH using 1 <;> ring
  · have H:=replacementRow_gradient_active lab Θ ν P (x:=x)
      (Eventually.of_forall (fun x=> paddedHat_sum s z₀ x)) hd
      (fun z x=> paddedHat_nonneg s z₀ z x) n hL
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (fun z hz=> hprob z (Or.inl hz))
      (fun z=> paddedHat_derivative_interior hs z₀ z hx)
    have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0)).card:ℝ)≤(2^d:ℝ):=by
      exact_mod_cast paddedHat_active_card_interior hs z₀ hx
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    have HH:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num:0≤(2:ℝ))) hL)
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le)) hs.le
    change _ ≤ 2*(2^d:ℝ)*(d:ℝ)*L
    convert HH using 1
    field_simp [hs.ne'] <;> ring

end
end R17

end

/-! ## R17.GeometricHistoryBudget -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Causal geometric decay convolution, excluding the current slot
in its argument. Actual finite dyadic history weights are recovered
by evaluating at k+1. -/
def pastDecay (c:ℕ→ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>c k+pastDecay c k/2

lemma pastDecay_nonneg (c:ℕ→ℝ) (hc:∀k,0≤ c k):
    ∀k,0≤ pastDecay c k:=by
  intro k
  induction k with
  | zero=>norm_num [pastDecay]
  | succ k ih=>exact add_nonneg (hc k) (div_nonneg ih (by norm_num))

lemma pastDecay_le (c:ℕ→ℝ) {B:ℝ} (hB:0≤ B) (hc:∀k,c k≤ B):
    ∀k,pastDecay c k≤2*B:=by
  intro k
  induction k with
  | zero=>simp [pastDecay];linarith
  | succ k ih=>rw [pastDecay];linarith [hc k]

lemma pastDecay_sum_formula (c:ℕ→ℝ) (k:ℕ):
    pastDecay c (k+1)=∑l∈range (k+1),(1/2:ℝ)^(k-l)*c l:=by
  induction k with
  | zero=>simp [pastDecay]
  | succ k ih=>
    rw [pastDecay,ih,sum_range_succ (fun l=>(1/2:ℝ)^(k+1-l)*c l) (k+1),Nat.sub_self,pow_zero,one_mul,add_comm]
    congr 1
    rw [sum_div]
    apply sum_congr rfl
    intro l hl
    have h:l≤ k:=by have H:=mem_range.mp hl;omega
    rw [show k+1-l=k-l+1 by omega,pow_succ]
    ring

/-- The geometric antecedent budget on an arbitrary suffix. The
whole pre-birth history is charged only once, via the initial state. -/
theorem pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤ c k) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))+pastDecay c (m+n)≤
       2*(∑k∈range n,c (m+k))+pastDecay c m:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,sum_range_succ,show m+(n+1)=m+n+1 by omega,pastDecay]
    linarith

theorem pastDecay_suffix_bound (c:ℕ→ℝ) (hc:∀k,0≤ c k) {B:ℝ} (hB:0≤ B)
    (hBc:∀k,c k≤ B) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))≤2*(∑k∈range n,c (m+k))+2*B:=by
  linarith [pastDecay_suffix c hc m n,pastDecay_nonneg c hc (m+n),pastDecay_le c hB hBc m]

/-- Source double weighted history sum, uniformly over the number of
scales and the birth time. Before birth costs only 8B, not mB. -/
theorem double_pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤ c k) {B:ℝ} (hB:0≤ B)
    (hBc:∀k,c k≤ B) (m n:ℕ):
    (∑k∈range n,pastDecay (fun l=>pastDecay c (l+1)) (m+k+1))≤
      4*(∑k∈range n,c (m+k))+8*B:=by
  let e:=fun l=>pastDecay c (l+1)
  have he:∀l,0≤ e l:=fun l=>pastDecay_nonneg c hc _
  have hE:∀l,e l≤2*B:=fun l=>pastDecay_le c hB hBc _
  have H:=pastDecay_suffix_bound e he (show 0≤2*B by positivity) hE m n
  have H':=(pastDecay_suffix_bound c hc hB hBc m n)
  change (∑k∈range n,e (m+k))≤2*(∑k∈range n,c (m+k))+2*B at H'
  change _ ≤ _
  linarith only [H,H']

end
end R17

end

/-! ## R17.DirectionAbsorption -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma pointMass_sum_in (S:Finset I) (i:I):
    (∑j∈S,pointMass i j)=if i∈S then 1 else 0:=by simp [pointMass]

/-- A label set containing every active replacement target and requiring
zero replacement probability for all its members absorbs all subsequent
replacement mass. This is the exact finite stochastic counterpart of
the source's "one replacement per good string" argument. -/
theorem replacement_absorbs {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (n:I):
    (∑j∈S,replacementRow τ lab θ ν φ n j)=
      (if n∈S then 1 else 0)+replacementRate τ lab θ φ n := by
  unfold replacementRow replacementRate
  rw [sum_comm]
  simp_rw [←mul_sum,sum_add_distrib,←mul_sum,pointMass_sum_in]
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*(if n∈S then 1 else 0)+
      replaceProbability τ (lab n) (θ z)*(if ν z∈S then 1 else 0))=
      φ z*(if n∈S then 1 else 0)+φ z*replaceProbability τ (lab n) (θ z):=by
    intro z
    by_cases hz:φ z=0
    · simp [hz]
    · rw [if_pos (hν z hz)]
      by_cases hn:n∈S
      · simp [hn,hzero n hn z hz]
      · simp [hn]
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

def subsetMass (S:Finset I) (u:I→ℝ):ℝ:=∑j∈S,u j

def expectedReplacement (τ:ℝ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (u:I→ℝ):ℝ :=
  ∑ n,u n*replacementRate τ lab θ φ n

lemma expectedReplacement_nonneg {τ:ℝ} (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (u:I→ℝ) (hu:∀i,0≤ u i):
    0≤ expectedReplacement τ lab θ φ u:=
  sum_nonneg fun i _=>mul_nonneg (hu i) (replacementRate_nonneg lab θ φ hφ i)

lemma subsetMass_nonneg (S:Finset I) (u:I→ℝ) (hu:∀i,0≤ u i):
    0≤ subsetMass S u:=sum_nonneg fun i _=>hu i
lemma subsetMass_le_total (S:Finset I) (u:I→ℝ) (hu:∀i,0≤ u i):
    subsetMass S u≤∑i,u i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hu i)

theorem good_step_absorption {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (u:I→ℝ):
    subsetMass S (rowPush u (replacementRow τ lab θ ν φ))=
      subsetMass S u+expectedReplacement τ lab θ φ u := by
  unfold subsetMass rowPush expectedReplacement
  rw [sum_comm]
  simp_rw [←mul_sum,replacement_absorbs lab θ ν φ hs S hν hzero,mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [sum_ite]
  simp

/-- The geometric net tolerance in source §4 forces all good-string
targets into a common absorbing label set. Every original direction
θ at such a step lies in a ball of radius 3τ/16 about the fixed mark. -/
theorem good_geometry_absorption {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ν:Z→I) (φ:Z→ℝ) (mark:X d)
    (hnear:∀z,φ z≠0→‖θ z-mark‖≤3*τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16):
    let S:=univ.filter (fun n=>‖lab n-mark‖≤τ/4)
    (∀z,φ z≠0→ ν z∈S)∧
    (∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0) := by
  dsimp
  constructor
  · intro z hz
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    have H:=norm_add_le (lab (ν z)-θ z) (θ z-mark)
    rw [sub_add_sub_cancel] at H
    linarith [hν z,hnear z hz]
  · intro n hn z hz
    have Hn:‖lab n-mark‖≤τ/4:=(mem_filter.mp hn).2
    apply replaceProbability_zero hτ
    have H:=norm_sub_le (lab n-mark) (θ z-mark)
    rw [sub_sub_sub_cancel_right] at H
    linarith [hnear z hz]

/-- No fixed hidden Markov probability space is needed: for actual
finite marginal transitions in a good string, total expected
replacement rate telescopes to a difference of two masses in [0,1]. -/
theorem good_string_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (S:Finset I) (N:ℕ)
    (hν:∀k< N,∀z,φ k z≠0→ ν k z∈S)
    (hzero:∀k< N,∀n∈S,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤1 := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  have htel:∀k≤ N,(∑j∈range k,expectedReplacement τ lab (θ j) (φ j) (marginals P u j))+
      subsetMass S u=subsetMass S (marginals P u k):=by
    intro k
    induction k with
    | zero => simp [marginals]
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) S
        (hν k (by omega)) (hzero k (by omega)) (marginals P u k)
      change subsetMass S (marginals P u (k+1))=_ at H
      linarith [ih (by omega)]
  have H1 := subsetMass_le_total S _ (hmn N)
  rw [hm N] at H1
  linarith [htel N le_rfl,subsetMass_nonneg S _ hu]

end
end R17

end

/-! ## R17.DirectionPathBudget -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma expectedReplacement_le_one {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (hs:∑z,φ z=1) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1):
    expectedReplacement τ lab θ φ u≤1 := by
  unfold expectedReplacement
  calc
    _≤∑n,u n*1:=sum_le_sum fun n _=>mul_le_mul_of_nonneg_left (replacementRate_le_one hτ lab θ φ hφ hs n) (hu n)
    _=1:=by simpa using hum

/-- Piecewise changing absorbing sets. A bad step (mark or angular
defect) is charged at most two, accounting both for a possible replacement
and for changing the reference absorbing set. Good stretches cost at
most one total by telescoping actual probability masses. -/
theorem replacement_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (S:ℕ→Finset I) (bad:ℕ→Bool) (N:ℕ)
    (hS:∀k< N,bad k=false→ S (k+1)=S k)
    (hν:∀k< N,bad k=false→∀z,φ k z≠0→ ν k z∈S k)
    (hzero:∀k< N,bad k=false→∀n∈S k,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  let R:=fun k=>expectedReplacement τ lab (θ k) (φ k) (marginals P u k)
  have hM0:∀k,0≤ M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm k)
  have hR1:∀k,R k≤1:=fun k=>expectedReplacement_le_one hτ lab (θ k) (φ k) (hφ k) (hs k)
    (marginals P u k) (hmn k) (hm k)
  have hstep:∀k< N,R k≤ M (k+1)-M k+2*(if bad k then 1 else (0:ℝ)) := by
    intro k hk
    cases he:bad k
    · have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k)
        (hν k hk he) (hzero k hk he) (marginals P u k)
      change subsetMass (S k) (marginals P u (k+1))=M k+R k at H
      have H':M (k+1)=M k+R k:=by
        unfold M
        rw [hS k hk he]
        exact H
      simp [he]
      linarith
    · simp [he]
      linarith [hR1 k,hM0 (k+1),hM1 k]
  have htel:∀k≤ N,(∑j∈range k,R j)+M 0≤ M k+2*∑j∈range k,(if bad j then 1 else (0:ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ,sum_range_succ]
      linarith [ih (by omega),hstep k (by omega)]
  change (∑k∈range N,R k)≤_
  linarith [htel N le_rfl,hM0 0,hM1 N]

/-- Concrete angular net specialization: all preferred target centers
during each good step lie within 3τ/16 of the current marked direction;
the good step cannot change that direction. This is the deterministic
path estimate used before integrating birth masses. -/
theorem angular_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) (N:ℕ)
    (hmark:∀k< N,bad k=false→ mark (k+1)=mark k)
    (hnear:∀k< N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  refine replacement_path_budget hτ lab θ ν φ hφ hs u hu hum S bad N ?_ ?_ ?_
  · intro k hk hb
    unfold S
    rw [hmark k hk hb]
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).1
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).2

end
end R17

end

/-! ## R17.MarginalHistoryTransfer -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- A uniform row-cost cap controls the cost of replacing a marginal
by a different one in a true finite marginal expectation. -/
lemma weighted_rowCost_compare (a b f:I→ℝ) {B:ℝ}
    (hf:∀i,0≤ f i∧f i≤ B):
    (∑i,a i*f i)≤(∑i,b i*f i)+B*rowL1 a b:=by
  unfold rowL1
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have H:=mul_le_mul_of_nonneg_right (le_abs_self (a i-b i)) (hf i).1
  have H':=mul_le_mul_of_nonneg_left (hf i).2 (abs_nonneg (a i-b i))
  nlinarith

/-- Endpoint-to-neighborhood propagation of the actual row costs.
All geometric weights remain literal powers of 1/2. -/
theorem marginal_history_cost (P Q:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0≤ u i) (hP:∀k,RowStochastic (P k)) (hQ:∀k,RowStochastic (Q k))
    (a c:ℕ→I→ℝ) (B C:ℝ) (hB:0≤ B) (hC:0≤ C)
    (ha:∀k i,0≤ a k i∧a k i≤ B) (hc:∀k i,0≤ c k i)
    {j:ℕ}
    (hrow:∀i,a j i≤ C*c j i)
    (hdiff:∀l< j,∀i,rowL1 (P l i) (Q l i)≤ C*(1/2:ℝ)^(j-l)*c l i):
    let g:=fun l=>∑i,marginals Q u l i*c l i
    (∑i,marginals P u j i*a j i)≤(C+B*C)*pastDecay g (j+1):=by
  let g:=fun l=>∑i,marginals Q u l i*c l i
  have hgn:∀l,0≤ g l:=fun l=>sum_nonneg (fun i _=>mul_nonneg (marginals_nonneg Q u hu hQ l i) (hc l i))
  have H:=weighted_rowCost_compare (marginals P u j) (marginals Q u j) (a j) (ha j)
  have H1:(∑i,marginals Q u j i*a j i)≤ C*g j:=by
    unfold g
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hrow i) (marginals_nonneg Q u hu hQ j i)
  have H2:rowL1 (marginals P u j) (marginals Q u j)≤ C*(pastDecay g j/2):=by
    refine (marginals_compare P Q u hu hP hQ j).trans ?_
    have Hbound:(∑l∈range j,∑i,marginals Q u l i*rowL1 (P l i) (Q l i))≤
      ∑l∈range j,C*(1/2:ℝ)^(j-l)*g l:=by
      apply sum_le_sum
      intro l hl
      unfold g
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simpa [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left (hdiff l (mem_range.mp hl) i) (marginals_nonneg Q u hu hQ l i)
    refine Hbound.trans_eq ?_
    simp_rw [mul_assoc]
    rw [←mul_sum]
    congr 1
    cases j with
    | zero=>simp [pastDecay]
    | succ j=>
      rw [pastDecay_sum_formula g j,sum_div]
      apply sum_congr rfl
      intro l hl
      have H:l≤ j:=by have h:=mem_range.mp hl;omega
      rw [show j+1-l=j-l+1 by omega,pow_succ]
      ring
  have H3:=mul_le_mul_of_nonneg_left H2 hB
  change _≤_
  rw [pastDecay]
  have hp:=pastDecay_nonneg g hgn j
  nlinarith [mul_nonneg (mul_nonneg hB hC) (hgn j),mul_nonneg hC hp]

variable {d:ℕ} {Z:Type*} [Fintype Z]

/-- The mixed process uses a forced row at zero and true replacement
rows thereafter. First forced rate is one, as in source §4. -/
def mixedDirectionRow (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (ν:ℕ→Z→I)
    (φ:ℕ→Z→ℝ) (k:ℕ):I→I→ℝ:=
  if k=0 then forcedRow (ν k) (φ k) else replacementRow τ lab (θ k) (ν k) (φ k)

def mixedDirectionRate (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (φ:ℕ→Z→ℝ)
    (u:I→ℝ) (k:ℕ):ℝ:=
  if k=0 then 1 else expectedReplacement τ lab (θ k) (φ k) u

lemma mixedDirection_stochastic {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1):
    ∀k,RowStochastic (mixedDirectionRow τ lab θ ν φ k):=by
  intro k
  unfold mixedDirectionRow
  split_ifs
  · exact forcedRow_stochastic _ _ (hφ k) (hs k)
  · exact replacementRow_stochastic hτ lab _ _ _ (hφ k) (hs k)

/-- Exact absorbing-string budget on an arbitrary suffix of the mixed
process. This handles arbitrary birth levels with the actual incoming
marginal and counts the forced initial transition as one exceptional step. -/
theorem mixedAngular_suffix {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) {m N:ℕ} (hm:m≤ N)
    (hinitial:bad 0=true)
    (hmark:∀k∈Icc m N,bad k=false→mark (k+1)=mark k)
    (hnear:∀k∈Icc m N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=mixedDirectionRow τ lab θ ν φ
    (∑k∈Icc m N,mixedDirectionRate τ lab θ φ (marginals P u k) k)≤
      1+2*∑k∈Icc m N,(if bad k then (1:ℝ) else 0):=by
  let P:=mixedDirectionRow τ lab θ ν φ
  let R:=fun k=>mixedDirectionRate τ lab θ φ (marginals P u k) k
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  have hP:=mixedDirection_stochastic hτ lab θ ν φ hφ hs
  have hmn:=marginals_nonneg P u hu hP
  have hm':∀k,∑i,marginals P u k i=1:=fun k=>(marginals_mass _ _ hP k).trans hum
  have hM0:∀k,0≤ M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm' k)
  have hR:∀k,R k≤1:=by
    intro k
    unfold R mixedDirectionRate
    split_ifs
    · exact le_rfl
    · exact expectedReplacement_le_one hτ lab _ _ (hφ k) (hs k) _ (hmn k) (hm' k)
  have H:∀k∈Icc m N,R k≤ M (k+1)-M k+2*(if bad k then (1:ℝ) else 0):=by
    intro k hk
    cases hb:bad k
    · have hk0:k≠0:=by intro H;rw [H,hinitial] at hb;contradiction
      have Hgeo:=good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)
      have Habs:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k) Hgeo.1 Hgeo.2 (marginals P u k)
      have He:M (k+1)=M k+R k:=by
        unfold M R mixedDirectionRate
        rw [if_neg hk0]
        unfold S
        rw [hmark k hk hb]
        change subsetMass _ (rowPush (marginals P u k) (P k))=_
        unfold P mixedDirectionRow
        rw [if_neg hk0]
        exact Habs
      simp [hb]
      linarith
    · simp [hb]
      linarith [hR k,hM0 (k+1),hM1 k]
  have Hb:=sum_le_sum (s:=Icc m N) (fun k hk=>H k hk)
  rw [sum_add_distrib,←mul_sum] at Hb
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  rw [he,sum_Ico_sub M (by omega),←he] at Hb
  change _≤_
  linarith [hM1 (N+1),hM0 m]

end
end R17

end

/-! ## R17.ForcedGridRow -/

@[expose] public section

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)]
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Difference of two actual forced first rows, with the same label
lookup. The signed difference costs at most the actual hat l1 gap. -/
lemma forcedRow_difference (ν:Z→I) (φ ψ:Z→ℝ) (n:I):
    rowL1 (forcedRow ν φ n) (forcedRow ν ψ n)≤∑z,|φ z-ψ z|:=by
  unfold rowL1 forcedRow
  simp_rw [←sum_sub_distrib,←sub_mul]
  refine (sum_le_sum (fun j _=>abs_sum_le_sum_abs _ _)).trans_eq ?_
  simp_rw [abs_mul,abs_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←mul_sum,pointMass_sum,mul_one]

lemma forcedRow_derivative (ν:Z→I) (φ:Z→X d→ℝ) {x:X d}
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x‖)≤∑z,‖fderiv ℝ (φ z) x‖:=by
  have H:∀j,fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x=
      ∑z,pointMass (ν z) j • fderiv ℝ (φ z) x:=by
    intro j
    unfold forcedRow
    exact (HasFDerivAt.fun_sum (fun z _=>(hd z).hasFDerivAt.mul_const (pointMass (ν z) j))).fderiv
  simp_rw [H]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←sum_mul,pointMass_sum,one_mul]

/-- Uniform derivative cap for all actual first rows, independent
of the size of the finite lattice index set. -/
theorem forcedGridRow_derivative_cap {s:ℝ} (hs:0< s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    s*(∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>paddedHat s z₀ z y) n j) x‖)≤(2^d:ℝ)*(d:ℝ):=by
  refine (mul_le_mul_of_nonneg_left (forcedRow_derivative ν (paddedHat s z₀) hd n) hs.le).trans ?_
  have hzero:∀z:LatticeIndex d M,paddedHat s z₀ z x=0→‖fderiv ℝ (paddedHat s z₀ z) x‖=0:=by
    intro z hz
    rw [nonnegative_zero_fderiv (paddedHat_nonneg s z₀ z) hz,norm_zero]
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0)
  have H:(∑z:LatticeIndex d M,‖fderiv ℝ (paddedHat s z₀ z) x‖)=
      ∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    exact hzero z (by simpa [S] using hz)
  rw [H]
  have Hs:(∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖)≤∑z∈S,(d:ℝ)/s:=
    sum_le_sum (fun z _=>paddedHat_derivative_interior hs z₀ z hx)
  rw [sum_const,nsmul_eq_mul] at Hs
  have hc:(S.card:ℝ)≤(2^d:ℝ):=by exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  refine (mul_le_mul_of_nonneg_left Hs hs.le).trans ?_
  have Hc:=mul_le_mul_of_nonneg_right hc (div_nonneg (Nat.cast_nonneg d) hs.le)
  refine (mul_le_mul_of_nonneg_left Hc hs.le).trans_eq ?_
  field_simp [hs.ne']

set_option backward.isDefEq.respectTransparency false in
/-- Physical first-row difference, retaining the uniform active-hat
count and actual Euclidean displacement. -/
theorem forcedGridRow_difference_cap {s:ℝ} (hs:0< s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ)) (n:I):
    rowL1 (forcedRow ν (fun z=>paddedHat s z₀ z x) n)
      (forcedRow ν (fun z=>paddedHat s z₀ z y) n)≤2*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖:=by
  refine (forcedRow_difference ν _ _ n).trans ?_
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0∨paddedHat s z₀ z y≠0)
  have he:(∑z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|)=
      ∑z∈S,|paddedHat s z₀ z x-paddedHat s z₀ z y|:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    have H: paddedHat s z₀ z x=0∧paddedHat s z₀ z y=0:=by simpa [S] using hz
    simp [H.1,H.2]
  rw [he]
  have hh:∀z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|≤((d:ℝ)/s)*‖x-y‖:=by
    intro z
    rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
    have H := (tensorHat_lipschitz hs z.1).dist_le_mul x y
    change dist (tensorHat s z.1 x) (tensorHat s z.1 y) ≤ (d • s⁻¹ : ℝ) * dist x y at H
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,nsmul_eq_mul,←div_eq_mul_inv] using H
  refine (sum_le_sum fun z _=>hh z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc:S.card≤2*2^d:=by
    unfold S
    rw [filter_or]
    exact (Finset.card_union_le _ _).trans ((add_le_add (paddedHat_active_card_interior hs z₀ hx)
      (paddedHat_active_card_interior hs z₀ hy)).trans_eq (by ring))
  have Hc:(S.card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hc
  have H:=mul_le_mul_of_nonneg_right Hc (mul_nonneg (div_nonneg (Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y)))
  convert H using 1 <;> ring

/-- True global upper row cost on the padded interior for replacement
steps (rate at most one and actual derivatives at most 2^d d/s). -/
theorem gridReplacementRow_cap {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x:X d} (hx:∀i,|x i|< s*(M:ℝ))
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridReplacementRate s τ z₀ lab θ x n+
      s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤
      1+2*(2^d:ℝ)*(d:ℝ):=by
  have hR:=replacementRate_le_one hτ lab θ (fun z=>paddedHat s z₀ z x)
    (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n
  have H:=replacementRow_gradient_active lab θ ν (paddedHat s z₀) (x:=x)
    (Eventually.of_forall (paddedHat_sum s z₀)) hd (paddedHat_nonneg s z₀) n
    (by norm_num:0≤(1:ℝ)) (div_nonneg (Nat.cast_nonneg d) hs.le)
    (fun z _=>replaceProbability_le_one hτ _ _)
    (fun z=>paddedHat_derivative_interior hs z₀ z hx)
  rw [mul_one] at H
  have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=>paddedHat s z₀ z x≠0)).card:ℝ)≤2^d:=by
    exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  have Hb: s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤2*(2^d:ℝ)*(d:ℝ):=by
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num:0≤(2:ℝ))) (div_nonneg (Nat.cast_nonneg d) hs.le)) hs.le).trans_eq ?_
    field_simp [hs.ne']
  exact add_le_add hR Hb

end
end R17

end

/-! ## R17.GridMarkovLaw -/

@[expose] public section

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridMixedRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):I→I→ℝ:=
  if k=0 then forcedRow ν (fun z=>paddedHat s z₀ z x)
    else gridReplacementRow s τ z₀ lab θ ν x

def gridMixedRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):ℝ:=
  if k=0 then 1 else gridReplacementRate s τ z₀ lab θ x n

def gridMixedCost (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):ℝ:=
  gridMixedRate s τ z₀ lab θ k x n+
    s*∑j,‖fderiv ℝ (fun y=>gridMixedRow s τ z₀ lab θ ν k y n j) x‖

lemma gridMixedRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    0≤ gridMixedRate s τ z₀ lab θ k x n:=by
  unfold gridMixedRate
  split_ifs
  · norm_num
  · exact gridReplacementRate_nonneg s τ z₀ lab θ x n

lemma gridMixedRate_le_one {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    gridMixedRate s τ z₀ lab θ k x n≤1:=by
  unfold gridMixedRate
  split_ifs
  · exact le_rfl
  · exact replacementRate_le_one hτ lab θ _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n

lemma gridMixedCost_nonneg {s τ:ℝ} (hs:0< s) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):
    0≤ gridMixedCost s τ z₀ lab θ ν k x n:=by
  unfold gridMixedCost
  exact add_nonneg (gridMixedRate_nonneg s τ z₀ lab θ k x n)
    (mul_nonneg hs.le (sum_nonneg fun j _=>norm_nonneg _))

lemma gridMixedRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):
    RowStochastic (gridMixedRow s τ z₀ lab θ ν k x):=by
  unfold gridMixedRow
  split_ifs
  · exact forcedRow_stochastic ν _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)
  · exact gridReplacementRow_stochastic hτ z₀ lab θ ν x

lemma gridMixedRow_lipschitz {s:ℝ} (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>gridMixedRow s τ z₀ lab θ ν k x n j):=by
  unfold gridMixedRow
  by_cases h:k=0
  · simp only [if_pos h,forcedRow]
    apply finiteLipschitz_sum
    intro z
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
    let C:=pointMass (ν z) j
    refine ⟨K*‖C‖₊,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |paddedHat s z₀ z x*C-paddedHat s z₀ z y*C|≤(K*‖C‖₊:ℝ≥0)*dist x y
    rw [←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    have H:=hK.dist_le_mul x y
    rw [Real.dist_eq] at H
    nlinarith [mul_le_mul_of_nonneg_right H (abs_nonneg C)]
  · simp only [if_neg h]
    exact gridReplacementRow_lipschitz hs τ z₀ lab θ ν n j

def rowCap (d:ℕ):ℝ:=1+2*(2^d:ℝ)*(d:ℝ)
def rowCompareConstant (d:ℕ) (τ:ℝ):ℝ:=(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)

lemma rowCompareConstant_nonneg (d:ℕ) (τ:ℝ):0≤ rowCompareConstant d τ:=by unfold rowCompareConstant;positivity

/-- The true forced-or-replacement row has uniform interior cost. -/
theorem gridMixedCost_cap {s τ:ℝ} (hs:0< s) (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridMixedCost s τ z₀ lab θ ν k x n≤ rowCap d:=by
  unfold gridMixedCost gridMixedRate gridMixedRow rowCap
  by_cases hk:k=0
  · simp only [if_pos hk]
    have H:=forcedGridRow_derivative_cap hs z₀ ν hx hd n
    linarith [show 0≤(2^d:ℝ)*(d:ℝ) by positivity]
  · simp only [if_neg hk]
    exact gridReplacementRow_cap hs hτ z₀ lab θ ν hx hd n

/-- Exact row comparison in the real physical coordinates of source
§4: rate+derivative at x and row distance to y are paid by the actual
endpoint rate at y plus the actual local angular defect. -/
theorem gridMixedRow_compare {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) (k:ℕ) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let c:=gridMixedRate s τ z₀ lab Θ k y n+spatialDefect a θ q
    gridMixedCost s τ z₀ lab Θ ν k x n≤ rowCompareConstant d τ*c ∧
    rowL1 (gridMixedRow s τ z₀ lab Θ ν k x n) (gridMixedRow s τ z₀ lab Θ ν k y n)≤
      rowCompareConstant d τ*(‖x-y‖/s)*c:=by
  let Θ:=preferredDirection a θ
  let e:=spatialDefect a θ q
  let c:=gridMixedRate s τ z₀ lab Θ k y n+e
  let L:ℝ:=(2^d:ℝ)*(d:ℝ)
  have hL:0≤ L:=by unfold L;positivity
  have he:0≤ e:=spatialDefect_nonneg a θ q
  have hc:0≤ c:=add_nonneg (gridMixedRate_nonneg s τ z₀ lab Θ k y n) he
  have hC:1+4*L≤ rowCompareConstant d τ:=by
    change 1+4*L≤(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)
    have HA:(1:ℝ)≤2+8/τ^2:=by linarith [show 0≤8/τ^2 by positivity]
    have HL:0≤1+4*L:=by linarith
    exact (show 1+4*L=(1+4*L)*1 by ring).le.trans
      ((mul_le_mul_of_nonneg_left HA HL).trans_eq (by unfold L;ring))
  change _≤ rowCompareConstant d τ*c ∧ _≤_
  by_cases hk:k=0
  · have hc1:1≤ c:=by unfold c gridMixedRate;rw [if_pos hk];linarith
    have Hcost:=gridMixedCost_cap hs hτ z₀ lab Θ ν k hx hd n
    have Hd:=forcedGridRow_difference_cap hs z₀ ν hx hy n
    refine ⟨Hcost.trans ?_,?_⟩
    · have Hb:rowCap d≤ rowCompareConstant d τ:=by unfold rowCap;unfold L at hC hL;linarith
      exact Hb.trans (by simpa using mul_le_mul_of_nonneg_left hc1 (rowCompareConstant_nonneg d τ))
    · unfold gridMixedRow
      simp only [if_pos hk]
      refine Hd.trans ?_
      have H0:2*L≤ rowCompareConstant d τ:=by linarith
      have H1:=mul_le_mul_of_nonneg_right H0 (div_nonneg (norm_nonneg (x-y)) hs.le)
      have H2:=mul_le_mul_of_nonneg_left hc1 (mul_nonneg (rowCompareConstant_nonneg d τ) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=2*L*(‖x-y‖/s) by unfold L;ring).le.trans (H1.trans ?_)
      simpa only [mul_one] using H2
  · have H:=actualGridRow_estimate hs hτ z₀ q lab a θ ν hx hy hactive hd n
    let R:=gridReplacementRate s τ z₀ lab Θ y n
    let A:=2+8/τ^2
    let V:=2*R+8*e/τ^2
    have hR:0≤ R:=gridReplacementRate_nonneg s τ z₀ lab Θ y n
    have hV:0≤ V:=by unfold V;positivity
    have hA:0≤ A:=by unfold A;positivity
    have hcR:c=R+e:=by unfold c gridMixedRate R;rw [if_neg hk]
    have HV:V≤ A*c:=by
      rw [hcR]
      unfold A V
      have hτ2:0≤8/τ^2:=by positivity
      nlinarith [mul_nonneg hτ2 hR,show 8*e/τ^2=(8/τ^2)*e by ring]
    have hcost:gridMixedCost s τ z₀ lab Θ ν k x n≤(1+2*L)*V:=by
      unfold gridMixedCost gridMixedRate gridMixedRow
      simp only [if_neg hk]
      have H1:=H.1
      have H2:=H.2.2
      change gridReplacementRate s τ z₀ lab Θ x n≤ V at H1
      have H2':s*(∑j,‖fderiv ℝ (fun z=>gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤2*L*V:=H2.trans_eq (by unfold L V R e Θ;ring)
      nlinarith
    refine ⟨hcost.trans ?_,?_⟩
    · have HC:1+2*L≤1+4*L:=by linarith
      refine (mul_le_mul_of_nonneg_right HC hV).trans ?_
      have HH:=mul_le_mul_of_nonneg_left HV (show 0≤1+4*L by positivity)
      convert HH using 1 <;> (simp only [L,A,rowCompareConstant];ring)
    · unfold gridMixedRow
      simp only [if_neg hk]
      have Hd:=H.2.1
      change _≤ 4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*V at Hd
      refine Hd.trans ?_
      have H1:=mul_le_mul_of_nonneg_right (show 4*L≤1+4*L by linarith)
        (mul_nonneg (div_nonneg (norm_nonneg (x-y)) hs.le) hV)
      have H2:=mul_le_mul_of_nonneg_left HV (mul_nonneg (show 0≤1+4*L by positivity) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=4*L*(‖x-y‖/s*V) by unfold L;ring).le.trans (H1.trans ?_)
      convert H2 using 1 <;> (simp only [L,A,rowCompareConstant];ring)

end
end R17

end

/-! ## R17.TerminalSuffixOccupation -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Exchange arbitrary signed finite suffix rewards with initial
birth-time prefixes. This is purely a finite exact sum identity. -/
theorem suffix_prefix_exchange (N:ℕ) (P:ℕ→I→ℝ) (C:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),P m q*(∑k∈Icc m N,C k q))=
      ∑k∈range (N+1),∑q:I,(∑m∈range (k+1),P m q)*C k q:=by
  have H:∀m:(ℕ),Icc m N=(range (N+1)).filter (fun k=>m≤ k):=by
    intro m
    ext k
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  calc
    _=∑q:I,∑m∈range (N+1),∑k∈range (N+1),P m q*(if m≤ k then C k q else 0):=by
      simp_rw [H,sum_filter,mul_sum]
    _=∑q:I,∑k∈range (N+1),∑m∈range (N+1),P m q*(if m≤ k then C k q else 0):=by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
    _=∑k∈range (N+1),∑q:I,∑m∈range (N+1),P m q*(if m≤ k then C k q else 0):=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro q hq
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      have he:(range (N+1)).filter (fun m=>m≤ k)=range (k+1):=by
        ext m
        have hk':=mem_range.mp hk
        simp only [mem_filter,mem_range]
        omega
      rw [he]
/-- Exact occupation of the actual terminal refinement tree, for all
suffix times and arbitrary actual prefix observables, including marks
that depend on the entire preceding refinement prefix. -/
theorem terminalBirth_suffix_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (hN:∀p,lev p≤ N) (ha:∀p,0≤ a p)
    (hgrowth:∀p,lev p< N→ a p≤ childTotal parent a p)
    (f:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),terminalBirthMass parent a lev N m q*
      (∑k∈Icc m N,ancestralPullback parent (f k) (N-k) q))=
      ∑k∈range (N+1),∑q∈univ.filter (fun q=>lev q=k),a q*f k q:=by
  rw [suffix_prefix_exchange]
  apply sum_congr rfl
  intro k hk
  exact terminalBirth_occupation parent a lev N k (by have H:=mem_range.mp hk;omega) hlev hN ha hgrowth (f k)

lemma terminalBirthMass_le_arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p)
    (m:ℕ) (q:I):
    terminalBirthMass parent a lev N m q≤ arrival parent a lev N q:=by
  have H:=single_le_sum (s:=range (m+1)) (fun j _=>terminalBirthMass_nonneg parent a lev N ha hgrowth j q)
    (mem_range.mpr (Nat.lt_succ_self m))
  rw [terminalBirthMass_partial] at H
  exact H.trans (cappedArrival_le_arrival parent a lev m ha hgrowth N q)

/-- A positive terminal-born mass lies at the true final level and has
a strictly positive prescribed prefix mass. In particular zero
interpolation paths can never create bogus terminal geometry. -/
lemma terminalBirthMass_positive_support (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p)
    (m:ℕ) (q:I) (h:0< terminalBirthMass parent a lev N m q):
    lev q=N∧0< a q:=by
  have H:=h.trans_le (terminalBirthMass_le_arrival parent a lev N ha hgrowth m q)
  rw [arrival_occupation parent a lev hlev] at H
  split_ifs at H with he
  · exact ⟨he,H⟩
  · linarith

lemma prefixAt_parent {N k:ℕ} (hk:k+1≤ N) (p:Fin (k+2)→I):
    prefixParent (prefixAt hk p)=some (prefixAt (show k≤ N by omega) (Fin.init p)):=by
  have H:prefixChild (prefixAt (show k≤ N by omega) (Fin.init p)) (by change k< N;omega)
      (p (Fin.last (k+1)))=prefixAt hk p:=by
    change (⟨⟨k+1,_⟩,Fin.snoc (Fin.init p) (p (Fin.last (k+1)))⟩:PrefixNode N I)=_
    rw [Fin.snoc_init_self]
    rfl
  rw [←H,prefixParent_child]

/-- The true ancestor pullback on an actual prefix is evaluation on its
literal truncated tuple, including all earlier labels. -/
theorem prefixAt_ancestor {N:ℕ} (f:PrefixNode N I→ℝ):
    ∀l k (hl:l≤ k) (hk:k≤ N) (p:Fin (k+1)→I),
    ancestralPullback prefixParent f l (prefixAt hk p)=
      f (prefixAt (show k-l≤ N by omega) (fun j:Fin (k-l+1)=>p ⟨j.val,by have H:=j.isLt;omega⟩)):=by
  intro l
  induction l with
  | zero=>
    intro k hl hk p
    rw [ancestralPullback]
    congr
  | succ l ih=>
    intro k hl hk p
    cases k with
    | zero=>omega
    | succ k=>
      rw [ancestralPullback_parent prefixParent f l (prefixAt_parent hk p),
        ih k (by omega) (by omega) (Fin.init p)]
      have H:k-l=k+1-(l+1):=by omega
      apply congrArg f
      refine prefixNode_ext (by exact H) ?_
      intro j
      rfl

end
end R17

end

/-! ## R17.PathNeighborhoodTransfer -/

@[expose] public section

namespace R17
open Finset Real Metric
open scoped BigOperators Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma euclidean_norm_le_coord_sum (v:X d):‖v‖≤∑i:Fin d,|v i|:=by
  have he:(∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v:=by
    ext j
    change EuclideanSpace.proj j (∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · simp
    · intro i hi hne;simp [Ne.symm hne]
    · simp
  conv_lhs=>rw [←he]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_smul,EuclideanSpace.single, PiLp.norm_single,Real.norm_eq_abs]

lemma halvingScale_ratio (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤ j):
    s j/s l=(1/2:ℝ)^(j-l):=by
  induction j,hl using Nat.le_induction with
  | base=>simp [(hs l).ne']
  | succ j hj ih=>
    rw [hhalf,show s j/2/s l=(s j/s l)/2 by ring,ih,show j+1-l=j-l+1 by omega,pow_succ]
    ring

lemma halvingScale_mono (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤ j):s j≤ s l:=by
  induction j,hl using Nat.le_induction with
  | base=>exact le_rfl
  | succ j hj ih=>rw [hhalf];linarith [hs j]

lemma path_endpoint_distance {N:ℕ} (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k):
    ‖x-gridCenter (s N) (p (Fin.last N)).1‖≤25*(d:ℝ)*s k:=by
  refine (euclidean_norm_le_coord_sum _).trans ?_
  have H:∀i:Fin d,|(x-gridCenter (s N) (p (Fin.last N)).1) i|≤25*s k:=by
    intro i
    change |x i-gridCenter (s N) (p (Fin.last N)).1 i|≤_
    have H1:=refinementPath_center_drop s hs hhalf N p hp k hk i
    exact (abs_sub_le _ (gridCenter (s k) (p ⟨k,by omega⟩).1 i) _).trans
      ((add_le_add (hx i) H1).trans (by linarith [hs N]))
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

lemma path_active_neighborhood {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤ k) (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (z:LatticeIndex d M) (hz:tensorHat (s l) z.1 x≠0∨
      tensorHat (s l) z.1 (gridCenter (s N) (p (Fin.last N)).1)≠0):
    z∈gridNeighborhood 80 (p ⟨l,by omega⟩):=by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have H:∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
    rcases hz with hz|hz
    · exact refinementPath_active_near s hs hhalf p hp hl hk x z hx hz
    · apply refinementPath_active_near s hs hhalf p hp (hl.trans hk) le_rfl _ z _ hz
      intro i
      have H:|gridCenter (s N) (p (Fin.last N)).1 i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [Fin.last]
      rw [H]
      exact mul_nonneg (by norm_num) (hs N).le
  intro i
  have H1: |z.1 i-(p ⟨l,by omega⟩).1 i|≤(51:ℤ):=by exact_mod_cast H i
  change |(p ⟨l,by omega⟩).1 i-z.1 i|≤(80:ℤ)
  rw [abs_sub_comm]
  exact H1.trans (by norm_num)

/-- Quantitative path-endpoint to an actual receiver at any earlier
level. All spatial directions, row weights, defects, and derivative
costs refer to the real grid and the source clipped Markov process.
Only the explicit padded-interior and differentiability hypotheses
remain geometric/local assumptions here. -/
theorem pathNeighborhood_cost {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hxin:∀l≤ k,∀i,|x i|< s l*(M:ℝ))
    (hyin:∀l≤ k,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s l*(M:ℝ))
    (hdiff:∀l≤ k,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x)
    {j:ℕ} (hj:j≤ k):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
    let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
    let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤
      (C+rowCap d*C)*pastDecay (fun l=>∑i,marginals Q u l i*c l i) (j+1):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
  let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let V:=fun l i=>if l≤ k then gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i else 0
  have hC:0≤ C:=by unfold C;exact mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hB:0≤ rowCap d:=by unfold rowCap;positivity
  have hV:∀l i,0≤ V l i∧V l i≤ rowCap d:=by
    intro l i
    unfold V
    split_ifs with hl
    · exact ⟨gridMixedCost_nonneg (hs l) z₀ lab _ _ l x i,
        gridMixedCost_cap (hs l) hτ z₀ lab _ _ l (hxin l hl) (hdiff l hl) i⟩
    · exact ⟨le_rfl,hB⟩
  have hc:∀l i,0≤ c l i:=fun l i=>add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _)
    (spatialDefect_nonneg _ _ _)
  have Hcompare:∀l≤ k,∀i,
      gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i≤ rowCompareConstant d τ*c l i∧
      rowL1 (P l i) (Q l i)≤ rowCompareConstant d τ*(‖x-y‖/s l)*c l i:=by
    intro l hl i
    have H:=gridMixedRow_compare (hs l) hτ z₀ (p ⟨l,by omega⟩) lab (a l) (θ l) (ν l) l
      (hxin l hl) (hyin l hl) (path_active_neighborhood s hs hhalf p hp hl hk x hx) (hdiff l hl) i
    have hm:min l N=l:=min_eq_left (hl.trans hk)
    unfold c
    -- cast-proof irrelevance yields the literal same prefix label.
    have he:(p ⟨min l N,by omega⟩)=p ⟨l,by omega⟩:=by congr 1;apply Fin.ext;exact hm
    rw [he]
    exact H
  have hrow:∀i,V j i≤ C*c j i:=by
    intro i
    unfold V
    rw [if_pos hj]
    refine (Hcompare j hj i).1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (hc j i)
    unfold C
    have H:(1:ℝ)≤1+25*(d:ℝ):=by linarith [show 0≤25*(d:ℝ) by positivity]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (rowCompareConstant_nonneg d τ)
  have hD:∀l< j,∀i,rowL1 (P l i) (Q l i)≤ C*(1/2:ℝ)^(j-l)*c l i:=by
    intro l hl i
    have Hl: l≤ k:=hl.le.trans hj
    have Hdist:=path_endpoint_distance s hs hhalf p hp hk x hx
    have Hmono:=halvingScale_mono s hs hhalf hj
    have Hd:‖x-y‖/s l≤25*(d:ℝ)*(1/2:ℝ)^(j-l):=by
      rw [←halvingScale_ratio s hs hhalf hl.le]
      apply (div_le_iff₀ (hs l)).mpr
      have H:=mul_le_mul_of_nonneg_left Hmono (by positivity : 0≤25*(d:ℝ))
      change ‖x-y‖≤25*(d:ℝ)*s k at Hdist
      refine (Hdist.trans H).trans_eq ?_
      field_simp [(hs l).ne']
    refine (Hcompare l Hl i).2.trans ?_
    have Cn:=rowCompareConstant_nonneg d τ
    have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hd Cn) (hc l i)
    have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 25*(d:ℝ)≤1+25*(d:ℝ) by linarith) Cn)
      (show 0≤(1/2:ℝ)^(j-l) by positivity)) (hc l i)
    refine H1.trans ?_
    calc
      _=rowCompareConstant d τ*(25*(d:ℝ))*(1/2:ℝ)^(j-l)*c l i:=by ring
      _≤_:=H2
  have H:=marginal_history_cost P Q u hu
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x)
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l y)
    V c (rowCap d) C hB hC hV hc hrow hD
  simpa only [V,if_pos hj] using H

end
end R17

end

/-! ## R17.TerminalPathRates -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def truncatedPath {N:ℕ} (p:Fin (N+1)→LatticeIndex d M) (k:ℕ):
    Fin (min k N+1)→LatticeIndex d M:=
  fun j=>p ⟨j.val,by have H:=j.isLt;have H':min k N≤ N:=min_le_right _ _;omega⟩

def terminalMarkDirection {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):X d:=
  prefixMarkDirection θ ε (min k N) (truncatedPath p k)

def terminalMarked {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):Prop:=
  k≤ N∧prefixMarked θ ε (min k N) (truncatedPath p k)

def pathMarkCost {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):ℝ:=
  if terminalMarked p θ ε k then 1 else 0

lemma prefixMarkDirection_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarkDirection θ ε k p=prefixMarkDirection θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma prefixMarked_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarked θ ε k p=prefixMarked θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma terminalMark_close {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) {ε:ℝ} (he:0≤ε) {k:ℕ} (hk:k≤ N):
    ‖θ k (p ⟨k,by omega⟩)-terminalMarkDirection p θ ε k‖≤ε:=by
  have H:=prefixMarkDirection_close θ he (min k N) (truncatedPath p k)
  unfold terminalMarkDirection
  have h: min k N=k:=min_eq_left hk
  have hv:truncatedPath p k (Fin.last (min k N))=p ⟨k,by omega⟩:=by
    unfold truncatedPath
    apply congrArg p
    apply Fin.ext
    exact h
  have hd:θ (min k N) (truncatedPath p k (Fin.last (min k N)))=θ k (p ⟨k,by omega⟩):=by rw [hv,h]
  rw [hd] at H
  exact H

lemma terminalMark_no_next {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤ N)
    (hm:¬terminalMarked p θ ε (k+1)):
    terminalMarkDirection p θ ε (k+1)=terminalMarkDirection p θ ε k:=by
  by_cases he:k=N
  · subst k
    have h:min (N+1) N=N:=min_eq_right (Nat.le_succ _)
    unfold terminalMarkDirection
    have h':min N N=N:=min_eq_left le_rfl
    refine prefixMarkDirection_congr θ ε (h.trans h'.symm) _ _ ?_
    intro j;rfl
  · have hk':k+1≤ N:=by omega
    have h0:min k N=k:=min_eq_left hk
    have h1:min (k+1) N=k+1:=min_eq_left hk'
    let t:Fin (k+2)→LatticeIndex d M:=fun j=>p ⟨j.val,by have H:=j.isLt;omega⟩
    let q:Fin (k+1)→LatticeIndex d M:=Fin.init t
    have hT:terminalMarkDirection p θ ε (k+1)=prefixMarkDirection θ ε (k+1) t:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h1 _ _ ?_
      intro j;rfl
    have hQ:terminalMarkDirection p θ ε k=prefixMarkDirection θ ε k q:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h0 _ _ ?_
      intro j;rfl
    have hn:¬prefixMarked θ ε (k+1) t:=by
      intro H
      apply hm
      refine ⟨hk',?_⟩
      have he':prefixMarked θ ε (min (k+1) N) (truncatedPath p (k+1))=prefixMarked θ ε (k+1) t:=by
        refine prefixMarked_congr θ ε h1 _ _ ?_
        intro j;rfl
      rwa [he']
    rw [hT,hQ,prefixMarkDirection]
    rw [if_neg]
    exact hn

lemma pathMarkCost_nonneg {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):0≤ pathMarkCost p θ ε k:=by
  unfold pathMarkCost
  split_ifs <;> norm_num

lemma pathMarkCost_after_end {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    pathMarkCost p θ ε (N+1)=0:=by
  unfold pathMarkCost terminalMarked
  rw [if_neg (by omega)]

/-- One-step-shifted mark charges stay controlled by the same suffix
mark sum, because the Mark direction is frozen after the terminal step. -/
lemma pathMark_shift {N m:ℕ} (hm:m≤ N) (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    (∑k∈Icc m N,pathMarkCost p θ ε (k+1))≤∑k∈Icc m N,pathMarkCost p θ ε k:=by
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  have H:=sum_Ico_sub (pathMarkCost p θ ε) (show m≤ N+1 by omega)
  rw [sum_sub_distrib,←he,pathMarkCost_after_end] at H
  linarith [pathMarkCost_nonneg p θ ε m]

/-- Endpoint path replacement cost for arbitrary actual finite birth
suffix. The good runs use the true clipped transition probabilities,
the angular deficit buys every bad spatial level, and mark changes
are charged only at their genuine reset times. -/
theorem actualTerminalPath_rates {N m:ℕ} (hm:m≤ N)
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ)):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
    (∑k∈Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+
      2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let φ:=fun k z=>paddedHat (s k) z₀ z y
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let B:=fun k=>decide (k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1))
  let mark:=terminalMarkDirection p θ (τ/8)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ k y
  have hQm:∀k,∑i,marginals Q u k i=1:=fun k=>(marginals_mass _ _ hQ k).trans hum
  have hEq:Q=mixedDirectionRow τ lab Θ ν φ:=by
    funext k
    unfold Q mixedDirectionRow gridMixedRow gridReplacementRow
    rfl
  have hbad:∀k,B k=false→k≠0∧e k≤(τ/16)^2∧¬terminalMarked p θ (τ/8) (k+1):=by
    intro k hk
    have H:¬(k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1)):=by simpa [B] using hk
    exact ⟨fun h=>H (Or.inl h),le_of_not_gt (fun h=>H (Or.inr (Or.inl h))),fun h=>H (Or.inr (Or.inr h))⟩
  have hmark:∀k∈Icc m N,B k=false→mark (k+1)=mark k:=fun k hk hb=>
    terminalMark_no_next p θ _ (mem_Icc.mp hk).2 (hbad k hb).2.2
  have hnear:∀k∈Icc m N,B k=false→∀z,φ k z≠0→‖Θ k z-mark k‖≤3*τ/16:=by
    intro k hk hb z hz
    have hkN: k≤ N:=(mem_Icc.mp hk).2
    have he':(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hkN
    have hn:z∈gridNeighborhood 80 (p ⟨k,by omega⟩):=by
      have H0:tensorHat (s k) z.1 y≠0:=by
        change paddedHat (s k) z₀ z y≠0 at hz
        rw [paddedHat_eq_interior (hs k) z₀ _ (hyin k hkN)] at hz
        exact hz
      apply path_active_neighborhood s hs hhalf p hp hkN le_rfl y _ z (Or.inr H0)
      intro i
      have H1:|y i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [y,Fin.last]
      rw [H1]
      exact mul_nonneg (by norm_num) (hs N).le
    have H:=spatialDefect_dominates (a k) (θ k) hn
    have H': ‖Θ k z-θ k (p ⟨k,by omega⟩)‖^2≤(τ/16)^2:=by
      have H0:= (hbad k hb).2.1
      unfold e at H0
      rw [he'] at H0
      exact H.trans H0
    have H1:‖Θ k z-θ k (p ⟨k,by omega⟩)‖≤τ/16:=by nlinarith [norm_nonneg (Θ k z-θ k (p ⟨k,by omega⟩))]
    have H2:=terminalMark_close p θ (show 0≤τ/8 by positivity) hkN
    have H3:=norm_add_le (Θ k z-θ k (p ⟨k,by omega⟩)) (θ k (p ⟨k,by omega⟩)-mark k)
    rw [sub_add_sub_cancel] at H3
    linarith
  have H:=mixedAngular_suffix hτ lab Θ ν φ (fun k z=>paddedHat_nonneg _ _ _ _)
    (fun k=>paddedHat_sum _ _ _) u hu hum mark B hm (by simp [B]) hmark hnear hν
  rw [←hEq] at H
  let R:=fun k=>mixedDirectionRate τ lab Θ φ (marginals Q u k) k
  have heq:∀k,(∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))=R k+e k:=by
    intro k
    simp_rw [mul_add,sum_add_distrib,←sum_mul,hQm,one_mul]
    congr 1
    unfold gridMixedRate R mixedDirectionRate
    by_cases he:k=0
    · simp only [if_pos he,mul_one,hQm]
    · simp only [if_neg he]
      rfl
  have hB:∀k,(if B k then (1:ℝ) else 0)≤(if k=0 then 1 else 0)+e k/(τ/16)^2+
      pathMarkCost p θ (τ/8) (k+1):=by
    intro k
    have hn:0≤ e k:=spatialDefect_nonneg _ _ _
    have hdiv:0≤ e k/(τ/16)^2:=div_nonneg hn (sq_nonneg _)
    have hp0:=pathMarkCost_nonneg p θ (τ/8) (k+1)
    unfold B
    by_cases hb:k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1)
    · rw [decide_eq_true_eq.mpr hb,if_pos rfl]
      rcases hb with h|h|h
      · rw [if_pos h];linarith
      · have H:1≤ e k/(τ/16)^2:=(le_div_iff₀ (by positivity)).mpr (by linarith)
        split_ifs <;> linarith
      · unfold pathMarkCost
        rw [if_pos h]
        split_ifs <;> linarith
    · simp only [decide_eq_false_iff_not.mpr hb,Bool.false_eq_true,if_false]
      split_ifs <;> linarith
  have HB:=sum_le_sum (s:=Icc m N) (fun k _=>hB k)
  simp_rw [sum_add_distrib,←sum_div] at HB
  have Hfirst:(∑k∈Icc m N,if k=0 then (1:ℝ) else 0)≤1:=by
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  have Hshift:=pathMark_shift hm p θ (τ/8)
  change (∑k∈Icc m N,∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))≤_
  simp_rw [heq,sum_add_distrib]
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤_
  change (∑k∈Icc m N,R k)≤_ at H
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k
  rw [show (1+2/(τ/16)^2)*(∑k∈Icc m N,e k)=(∑k∈Icc m N,e k)+2*((∑k∈Icc m N,e k)/(τ/16)^2) by ring]
  linarith only [H,HB,Hfirst,Hshift]

end
end R17

end

/-! ## R17.PrefixGlobalReceiver -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prefixBirthLaw (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (N m:ℕ) (q:PrefixNode N I):ℝ:=
  terminalBirthMass prefixParent (actualPrefixMass w a) prefixLevel N m q

lemma prefixBirthLaw_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I):
    0≤ prefixBirthLaw w a N m q:=by
  apply terminalBirthMass_nonneg _ _ _ _ (actualPrefixMass_nonneg w a hw ha)
  intro p q h
  exact actualPrefixMass_growth w a hw hg p (by have H:=prefixParent_level h
                                                have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt
                                                omega)

lemma prefixBirthLaw_positive (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I) (h:0< prefixBirthLaw w a N m q):
    ∃p:Fin (N+1)→I,q=prefixAt le_rfl p∧prefixCoeff w N p≠0:=by
  have H:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h
      have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt
      omega)) m q h
  let p:Fin (N+1)→I:=fun i=>q.2 ⟨i.val,by have Hi:=i.isLt;have H0:=H.1;unfold prefixLevel at H0;omega⟩
  have he:q=prefixAt le_rfl p:=by
    refine prefixNode_ext (by exact H.1) ?_
    intro i
    rfl
  refine ⟨p,he,?_⟩
  have H1:=H.2
  rw [he,prefixAt_mass] at H1
  unfold prefixMass at H1
  exact left_ne_zero_of_mul (ne_of_gt H1)

/-- Actual total terminal mass with all birth times and path indices. -/
lemma prefixBirthLaw_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q)=∑q,a N q:=
  actualPrefix_terminal_total w a hw ha hc hg N

def prefixLabelObservable {N:ℕ} (f:ℕ→I→ℝ) (k:ℕ) (q:PrefixNode N I):ℝ:=f k (prefixLabel q)

def prefixMarkedObservable {N:ℕ} (θ:ℕ→I→E) (ε:ℝ) (_k:ℕ) (q:PrefixNode N I):ℝ:=
    if prefixMarked θ ε (prefixLevel q) q.2 then 1 else 0

theorem prefixBirthLaw_suffix_label (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (f:ℕ→I→ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q))=
      ∑k∈range (N+1),∑q,a k q*f k q:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixLabelObservable f)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  exact prefixMass_label_sum w a hc k (f k)

theorem prefixBirthLaw_suffix_mark (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (θ:ℕ→I→E) (ε:ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q))=
      ∑k∈range (N+1),markedLevelMass w a θ ε k:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixMarkedObservable θ ε)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  unfold markedLevelMass
  apply sum_congr rfl
  intro p _
  change prefixMass w a k p*(if prefixMarked θ ε k p then 1 else 0)=_
  split_ifs <;> ring

lemma prefixBirthLaw_mark_total_le (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ):
    (∑k∈range (N+1),markedLevelMass w a θ ε k)≤
      (∑q,a 0 q)+(2/ε^2)*(∑q,a N q):=by
  have H:=prefixMark_total w a θ hw ha hc hθ hvec ε he.le N
  have H0:markedLevelMass w a θ ε 0=∑q,a 0 q:=by
    unfold markedLevelMass
    simp only [prefixMarked, ↓reduceIte]
    exact prefixMass_level_total w a hc 0
  rw [sum_range_succ'] -- first slot followed by successor slots
  rw [H0]
  have Hd: (∑k∈range N,markedLevelMass w a θ ε (k+1))≤(2/ε^2)*(∑q,a N q):=by
    rw [show (2/ε^2)*(∑q,a N q)=(∑q,a N q)/(ε^2/2) by ring]
    apply (le_div_iff₀ (by positivity :0<ε^2/2)).mpr
    simpa [mul_comm] using H
  linarith

/-- Actual global occupation receiver. Once a bound on every positive
terminal suffix is proved from its own geometry and Markov dynamics,
the whole global spatial charge follows with no repetition factor.
The two charged observables here are exactly the per-cell angular
defect and the genuine path mark process. -/
theorem prefixGlobal_receiver (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ) (f e:ℕ→I→ℝ) (C₀ C₁ C₂:ℝ) (hC₂:0≤ C₂)
    (hpath:∀m≤ N,∀q:PrefixNode N I,0< prefixBirthLaw w a N m q→
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q)≤
        C₀+C₁*(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q)+
        C₂*∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q):
    (∑k∈range (N+1),∑q,a k q*f k q)≤
      C₀*(∑q,a N q)+C₁*(∑k∈range (N+1),∑q,a k q*e k q)+
      C₂*((∑q,a 0 q)+(2/ε^2)*(∑q,a N q)):=by
  let P:=prefixBirthLaw w a N
  let F:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q
  let A:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q
  let T:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q
  have H:∀q m,m≤ N→P m q*F m q≤ P m q*(C₀+C₁*A m q+C₂*T m q):=by
    intro q m hm
    have H0:=prefixBirthLaw_nonneg w a hw ha hg N m q
    by_cases h:P m q=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hpath m hm q (lt_of_le_of_ne H0 (Ne.symm h))) H0
  have HH:=sum_le_sum (s:=univ) (fun q _=>sum_le_sum (s:=range (N+1)) (fun m hm=>H q m (by have H:=mem_range.mp hm;omega)))
  have heq:∀q m,P m q*(C₀+C₁*A m q+C₂*T m q)=C₀*P m q+C₁*(P m q*A m q)+C₂*(P m q*T m q):=by intro q m;ring
  simp_rw [heq,sum_add_distrib,←mul_sum] at HH
  rw [prefixBirthLaw_total w a hw ha hc hg N] at HH
  have Hf:=prefixBirthLaw_suffix_label w a hw ha hc hg N f
  have He:=prefixBirthLaw_suffix_label w a hw ha hc hg N e
  have Hm:=prefixBirthLaw_suffix_mark w a hw ha hg N θ ε
  change _≤_ at HH
  change (∑q,∑m∈range (N+1),P m q*F m q)=_ at Hf
  change (∑q,∑m∈range (N+1),P m q*A m q)=_ at He
  change (∑q,∑m∈range (N+1),P m q*T m q)=_ at Hm
  rw [Hf,He,Hm] at HH
  exact HH.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (prefixBirthLaw_mark_total_le w a θ hw ha hc hθ hvec he N) hC₂) _)

end
end R17

end

