module

public import R356.ActualWeakOrdering
public import R356.ActualSphereNet
public import Mathlib

/-! ## R356.ActualConsequences -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

/-- All genuine assertions in the printed Theorem 1.1 for the exact
normalized orthonormal-basis construction and the physical weak tests. -/
theorem paper_theorem_1_1 {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):
    (∀ f:L2Space d,∑ i,‖higherBasisOperator hd hk b i f‖^2=‖f‖^2) ∧
      ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherV k (harmY b)) ∧
      weakNorm (higherV k (harmY b))≤weakNorm (higherM k (harmY b)) ∧
      weakNorm (higherM k (harmY b))≤weakNorm (higherSep k (harmY b)):=
  ⟨paper_l2_isometry hd hk b,(paper_theorem_1_1_weak hd hk b).1,
    (actual_weak_ordering Fact.out hk (harmY_harmonic b)).1,
    (actual_weak_ordering Fact.out hk (harmY_harmonic b)).2⟩

def weakGammaLeading (k:ℕ):ℝ:=2^(1-(k:ℝ)/2)/Real.Gamma ((k:ℝ)/2)
lemma weakGammaLeading_pos {k:ℕ} (hk:0<k):0<weakGammaLeading k:=by
  unfold weakGammaLeading
  exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))

lemma weakLowerBound_eventually_comparable (k:ℕ) (hk:0<k):
    ∀ᶠ d:ℕ in atTop,
      (weakGammaLeading k/2)*(d:ℝ)^((k:ℝ)/2-1)≤R356.weakLowerBound d k ∧
      R356.weakLowerBound d k≤(2*weakGammaLeading k)*(d:ℝ)^((k:ℝ)/2-1):=by
  have hT:=R356.weakLowerBound_asymptotic k hk
  have hL:=hT.eventually_const_lt (show (1/2:ℝ)<1 by norm_num)
  have hU:=hT.eventually_lt_const (show (1:ℝ)<2 by norm_num)
  filter_upwards [hL,hU,eventually_ge_atTop (1:ℕ)] with d h1 h2 hd
  let z:=weakGammaLeading k*(d:ℝ)^((k:ℝ)/2-1)
  have hz:0<z:=mul_pos (weakGammaLeading_pos hk) (Real.rpow_pos_of_pos (by positivity) _)
  have hEq:2^(1-(k:ℝ)/2)*(d:ℝ)^((k:ℝ)/2-1)/Real.Gamma ((k:ℝ)/2)=z:=by unfold z weakGammaLeading;ring
  rw [hEq] at h1 h2
  have hA: (1/2:ℝ)*z<R356.weakLowerBound d k:=(lt_div_iff₀ hz).mp h1
  have hB:R356.weakLowerBound d k<2*z:=(div_lt_iff₀ hz).mp h2
  exact ⟨by unfold z at hA; nlinarith,by unfold z at hB;nlinarith⟩

theorem weak_vector_diverges (k:ℕ) (hk:3≤k):
    Tendsto (fun d:ℕ=>R356.weakLowerBound d k) atTop atTop:=by
  have hk0:0<k:=by omega
  have hE:0<(k:ℝ)/2-1:=by
    have H:(3:ℝ)≤k:=by exact_mod_cast hk
    linarith
  have hT: Tendsto (fun d:ℕ=>(d:ℝ)^((k:ℝ)/2-1)) atTop atTop:=
    (tendsto_rpow_atTop hE).comp tendsto_natCast_atTop_atTop
  have hPos:0<weakGammaLeading k/2:=half_pos (weakGammaLeading_pos hk0)
  exact tendsto_atTop_mono' _ ((weakLowerBound_eventually_comparable k hk0).mono (fun d hd=>hd.1)) (hT.const_mul_atTop hPos)

lemma weak_scalar_power_identity {d:ℕ} (hd:0<d) (k:ℕ):
    (d:ℝ)^((k:ℝ)/2-1)/Real.sqrt (d:ℝ)=(d:ℝ)^(((k:ℝ)-3)/2):=by
  rw [Real.sqrt_eq_rpow,←Real.rpow_sub (by positivity:(0:ℝ)<d)]
  congr 1;ring

/-- Sharp order of the *kernel point-mass test*, not of the full operator
norm, in the actual normalized scalar harmonic class. -/
theorem scalar_kernel_pointmass_order (k:ℕ) (hk:0<k):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ᶠ d:ℕ in atTop,
      (∀ P:Space d→ℝ,SphereHarmonic k P→sphereSup P=1→
        R356.weakLowerBound d k*(∫ u:UnitSphere d,|P u.1| ∂sphereProb d)≤b*(d:ℝ)^(((k:ℝ)-3)/2)) ∧
      ∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
        a*(d:ℝ)^(((k:ℝ)-3)/2)≤R356.weakLowerBound d k*(∫ u:UnitSphere d,|P u.1| ∂sphereProb d):=by
  obtain ⟨c,C,hc,hC,hP⟩:=paper_proposition_4_1 k hk
  let K:=weakGammaLeading k
  have hK:0<K:=weakGammaLeading_pos hk
  refine ⟨K*c/2,2*K*C,by positivity,by positivity,?_⟩
  filter_upwards [weakLowerBound_eventually_comparable k hk,eventually_ge_atTop (max 2 k)] with d hd hdim
  have hd0:0<d:=by omega
  have hD:0≤R356.weakLowerBound d k:=(R356.weakLowerBound_pos (by omega:1≤d) hk).le
  have H:=hP d hdim
  have he (s t:ℝ): (s*(d:ℝ)^((k:ℝ)/2-1))*(t/Real.sqrt (d:ℝ))=(s*t)*(d:ℝ)^(((k:ℝ)-3)/2):=by
    rw [←weak_scalar_power_identity hd0 k];ring
  refine ⟨?_,?_⟩
  · intro P hPP hNorm
    have hA:=H.1 P hPP hNorm
    calc
      _≤R356.weakLowerBound d k*(C/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_left hA hD
      _≤_:=by
        have H:=mul_le_mul_of_nonneg_right hd.2 (by positivity:0≤C/Real.sqrt (d:ℝ))
        rw [he] at H
        exact H
  · obtain ⟨P,hPP,hNorm,hLower⟩:=H.2
    refine ⟨P,hPP,hNorm,?_⟩
    calc
      _=(K/2*(d:ℝ)^((k:ℝ)/2-1))*(c/Real.sqrt (d:ℝ)):=by rw [he];ring
      _≤R356.weakLowerBound d k*(c/Real.sqrt (d:ℝ)):=mul_le_mul_of_nonneg_right hd.1 (by positivity)
      _≤_:=mul_le_mul_of_nonneg_left hLower hD

end
end R356.Actual

end

/-! ## R356.DistinctCoords -/

@[expose] public section

/-!
# R356: Products of Distinct Coordinates (Section 3)

This module formalizes Section 3 of R356:
- Ordered $k$-tuples of distinct indices $I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d$
  and monomials $P_I(\omega) = \prod_{a=1}^k \omega_{I(a)}$.
- Harmonicity: every second coordinate derivative vanishes, hence $\Delta P_I = 0$.
- Upper bound $F(\omega)^2 \le (\sum_i \omega_i^2)^k = 1$ (giving $L^2$ contraction).
- Union bound lower estimate:
  $$F(\omega)^2 \ge 1 - \binom{k}{2} \sum_{i=1}^d \omega_i^4.$$
- Uniform sphere moment identities ($d \ge 2$):
  from $4a = 2a + 6b$ (rotation by $\pi/4$ and sign symmetry) and $da + d(d-1)b = 1$,
  we obtain $b = \frac{1}{d(d+2)}$, $a = \frac{3}{d(d+2)}$, and $da = \frac{3}{d+2}$.
- Weak lower bound corollary:
  $$\int F \, d\nu \ge \max\left\{0, 1 - \frac{3\binom{k}{2}}{d+2}\right\}.$$
- Ordered vs. unordered subset scaling: $V_{\mathcal P} f = \sqrt{k!} \, V_{\mathcal U} f$,
  leaving the ratio $[T]_1 / \|V\|_2$ unchanged.
-/

open Real

namespace R356

/-- Monomial associated with an ordered tuple of distinct indices $I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d$:
$P_I(\omega) = \prod_{a=1}^k \omega_{I(a)}$. -/
def distinctCoordPoly {d k : ℕ} (I : Fin k ↪ Fin d) (ω : Fin d → ℝ) : ℝ :=
  ∏ a : Fin k, ω (I a)

/-- First coordinate derivative of `distinctCoordPoly I` with respect to coordinate $m$
is constant in $\omega_m$ (since $I$ is injective, $m$ appears at most once in the product). -/
theorem distinctCoordPoly_second_deriv_zero {d k : ℕ} (I : Fin k ↪ Fin d) (m : Fin d)
    (ω : Fin d → ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => distinctCoordPoly I (Function.update ω m s)) t)
      (ω m) = 0 := by
  by_cases hm : ∃ a₀ : Fin k, I a₀ = m
  · obtain ⟨a₀, ha₀⟩ := hm
    have hlin : ∀ s : ℝ, distinctCoordPoly I (Function.update ω m s) =
        (∏ a ∈ Finset.univ.erase a₀, ω (I a)) * s := by
      intro s
      unfold distinctCoordPoly
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
      have h1 : Function.update ω m s (I a₀) = s := by rw [ha₀]; exact Function.update_self m s ω
      have h2 : ∀ a ∈ Finset.univ.erase a₀, Function.update ω m s (I a) = ω (I a) := by
        intro a ha
        have hne : I a ≠ m := fun h => (Finset.ne_of_mem_erase ha) (I.injective (h.trans ha₀.symm))
        exact Function.update_of_ne hne s ω
      rw [h1, Finset.prod_congr rfl h2, mul_comm]
    simp_rw [hlin]
    have hfirst : ∀ t : ℝ, deriv (fun s : ℝ => (∏ a ∈ Finset.univ.erase a₀, ω (I a)) * s) t =
        ∏ a ∈ Finset.univ.erase a₀, ω (I a) := by
      intro t
      simpa using (deriv_const_mul (∏ a ∈ Finset.univ.erase a₀, ω (I a)) (differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ => s) t))
    simp_rw [hfirst]
    exact deriv_const _ _
  · push_neg at hm
    have hconst : ∀ s : ℝ, distinctCoordPoly I (Function.update ω m s) = distinctCoordPoly I ω := by
      intro s
      unfold distinctCoordPoly
      refine Finset.prod_congr rfl fun a _ => ?_
      simp [hm a]
    simp_rw [hconst]
    have hfirst : ∀ t : ℝ, deriv (fun _ : ℝ => distinctCoordPoly I ω) t = 0 :=
      fun t => deriv_const t _
    simp_rw [hfirst]
    exact deriv_const _ _

/-- Harmonicity of every distinct-coordinate monomial: $\Delta P_I(\omega) = 0$. -/
theorem distinctCoordPoly_harmonic {d k : ℕ} (I : Fin k ↪ Fin d) (ω : Fin d → ℝ) :
    ∑ m : Fin d,
      deriv (fun t : ℝ => deriv (fun s : ℝ => distinctCoordPoly I (Function.update ω m s)) t)
        (ω m) = 0 := by
  simp [distinctCoordPoly_second_deriv_zero]

/-- Squared length of the distinct-coordinate vector:
$F(\omega)^2 = \sum_{I : \mathrm{Fin}\, k \hookrightarrow \mathrm{Fin}\, d} \prod_{a=1}^k \omega_{I(a)}^2$. -/
noncomputable def distinctVecSqLen {d k : ℕ} (ω : Fin d → ℝ) : ℝ :=
  ∑ I : Fin k ↪ Fin d, (distinctCoordPoly I ω) ^ 2

theorem distinctVecSqLen_eq_sum_prod_sq {d k : ℕ} (ω : Fin d → ℝ) :
    distinctVecSqLen (k := k) ω = ∑ I : Fin k ↪ Fin d, ∏ a : Fin k, (ω (I a)) ^ 2 := by
  unfold distinctVecSqLen distinctCoordPoly
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_pow]

/-- Expansion of $(\sum_i p_i)^k = \sum_{f : \mathrm{Fin}\, k \to \mathrm{Fin}\, d} \prod_a p_{f(a)}$. -/
theorem sum_pow_eq_sum_fun_prod {d k : ℕ} (p : Fin d → ℝ) :
    (∑ i : Fin d, p i) ^ k = ∑ f : Fin k → Fin d, ∏ a : Fin k, p (f a) := by
  rw [show (∑ i : Fin d, p i) ^ k = ∏ _a : Fin k, ∑ i : Fin d, p i by simp]
  exact Fintype.prod_sum (fun (_ : Fin k) (i : Fin d) => p i)

/-- Upper bound from Section 3: for $\omega \in S^{d-1}$ ($\sum_i \omega_i^2 = 1$),
$F(\omega)^2 \le 1$. -/
theorem distinctVecSqLen_le_one {d k : ℕ} (ω : Fin d → ℝ) (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    distinctVecSqLen (k := k) ω ≤ 1 := by
  rw [distinctVecSqLen_eq_sum_prod_sq]
  have h1 : ∑ I : Fin k ↪ Fin d, ∏ a : Fin k, (ω (I a)) ^ 2 =
      ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin d) → Prop),
        ∏ a : Fin k, (ω (f a)) ^ 2 := by
    refine Finset.sum_bij (fun I _ => (I : Fin k → Fin d)) ?_ ?_ ?_ ?_
    · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.injective⟩
    · intro I₁ _ I₂ _ h; apply Function.Embedding.ext; intro a; exact congrFun h a
    · intro f hf
      refine ⟨⟨f, (Finset.mem_filter.mp hf).2⟩, Finset.mem_univ _, rfl⟩
    · intro I _; rfl
  rw [h1]
  calc ∑ f ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin d) → Prop),
          ∏ a : Fin k, (ω (f a)) ^ 2
      ≤ ∑ f : Fin k → Fin d, ∏ a : Fin k, (ω (f a)) ^ 2 := by
        exact Finset.sum_le_univ_sum_of_nonneg fun f =>
          Finset.prod_nonneg fun a _ => sq_nonneg _
    _ = (∑ i : Fin d, (ω i) ^ 2) ^ k := (sum_pow_eq_sum_fun_prod (fun i => (ω i) ^ 2)).symm
    _ = 1 := by rw [hω, one_pow]

/-- Collision probability for a fixed pair $a \ne b \in \mathrm{Fin}\, k$:
$\sum_{f(a)=f(b)} \prod_c p_{f(c)} = \left(\sum_i p_i^2\right) \left(\sum_i p_i\right)^{k-2}$. -/
theorem sum_collision_pair {d k : ℕ} (p : Fin d → ℝ) (hp : ∑ i : Fin d, p i = 1)
    {a b : Fin k} (hab : a ≠ b) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
      ∑ i : Fin d, (p i) ^ 2 := by
  have hk2 : 2 ≤ k := by
    have hcard : 2 ≤ Fintype.card (Fin k) :=
      Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
    simpa using hcard
  let S : Finset (Fin k) := Finset.univ.erase b
  let e : {f : Fin k → Fin d // f a = f b} ≃ (S → Fin d) :=
    { toFun := fun f c => f.1 c.1
      invFun := fun g =>
        ⟨fun c => if h : c = b then g ⟨a, Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩⟩
                  else g ⟨c, Finset.mem_erase.mpr ⟨h, Finset.mem_univ c⟩⟩,
         by simp [hab]⟩
      left_inv := fun f => by
        ext c
        by_cases hc : c = b
        · subst hc; simp [f.2]
        · simp [hc]
      right_inv := fun g => by
        ext ⟨c, hc⟩
        have hcb : c ≠ b := Finset.ne_of_mem_erase hc
        simp [hcb] }
  have hsum_eq :
      ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
      ∑ g : S → Fin d, ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) := by
    have hsub : ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a = f b), ∏ c : Fin k, p (f c) =
        ∑ f : {f : Fin k → Fin d // f a = f b}, ∏ c : Fin k, p (f.1 c) := by
      exact (Finset.sum_subtype (Finset.univ.filter (fun f : Fin k → Fin d => f a = f b))
        (p := fun f : Fin k → Fin d => f a = f b) (by intro f; simp)
        (fun f => ∏ c : Fin k, p (f c)))
    rw [hsub]
    refine (Equiv.sum_comp e.symm (fun f : {f : Fin k → Fin d // f a = f b} => ∏ c : Fin k, p (f.1 c))).symm.trans ?_
    refine Fintype.sum_congr _ _ fun g => ?_
    let f := e.symm g
    have hf : ∀ c : S, f.1 c.1 = g c := by
      intro c
      have h := e.apply_symm_apply g
      simpa [e, f] using congrFun h c
    change ∏ c : Fin k, p (f.1 c) = ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c))
    rw [← Finset.mul_prod_erase Finset.univ (fun c => p (f.1 c)) (Finset.mem_univ b)]
    rw [← f.2]
    have hprod_S : ∏ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) =
        p (f.1 a) * ∏ c ∈ S, p (f.1 c) := by
      have hg_eq : ∀ c : S, (if c.1 = a then (p (g c)) ^ 2 else p (g c)) =
          (if c.1 = a then (p (f.1 c.1)) ^ 2 else p (f.1 c.1)) := by
        intro c; rw [hf c]
      simp_rw [hg_eq]
      rw [Finset.prod_coe_sort S (fun c => if c = a then (p (f.1 c)) ^ 2 else p (f.1 c))]
      have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
      rw [← Finset.mul_prod_erase S _ haS]
      rw [← Finset.mul_prod_erase S (fun c => p (f.1 c)) haS]
      simp only [↓reduceIte]
      have hrest : ∏ c ∈ S.erase a, (if c = a then (p (f.1 c)) ^ 2 else p (f.1 c)) =
          ∏ c ∈ S.erase a, p (f.1 c) := by
        refine Finset.prod_congr rfl fun c hc => ?_
        simp [Finset.ne_of_mem_erase hc]
      rw [hrest]; ring
    exact hprod_S.symm
  rw [hsum_eq, ← Fintype.prod_sum (f := fun (c : S) (i : Fin d) => if c.1 = a then (p i) ^ 2 else p i)]
  have haS : a ∈ S := Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩
  rw [Finset.prod_coe_sort S (fun c => ∑ i : Fin d, if c = a then (p i) ^ 2 else p i)]
  rw [← Finset.mul_prod_erase S _ haS]
  simp only [↓reduceIte]
  have hrest_one : ∏ c ∈ S.erase a, (∑ i : Fin d, if c = a then (p i) ^ 2 else p i) = 1 := by
    refine Finset.prod_eq_one fun c hc => ?_
    simp [Finset.ne_of_mem_erase hc, hp]
  rw [hrest_one, mul_one]

/-- Union bound lower estimate from Section 3:
For $\omega \in S^{d-1}$ ($\sum_i \omega_i^2 = 1$),
$$1 - \binom{k}{2} \sum_{i=1}^d \omega_i^4 \le F(\omega)^2.$$ -/
theorem distinctVecSqLen_ge_union_bound {d k : ℕ} (ω : Fin d → ℝ)
    (hω : ∑ i : Fin d, (ω i) ^ 2 = 1) :
    1 - (Nat.choose k 2 : ℝ) * ∑ i : Fin d, (ω i) ^ 4 ≤ distinctVecSqLen (k := k) ω := by
  let p : Fin d → ℝ := fun i => (ω i) ^ 2
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => sq_nonneg _
  have hp_sum : ∑ i : Fin d, p i = 1 := hω
  let injSet : Finset (Fin k → Fin d) := Finset.univ.filter Function.Injective
  let nonInjSet : Finset (Fin k → Fin d) := Finset.univ.filter (fun f => ¬ Function.Injective f)
  have hsplit : ∑ f : Fin k → Fin d, ∏ c : Fin k, p (f c) =
      (∑ f ∈ injSet, ∏ c : Fin k, p (f c)) + ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c) := by
    simpa [injSet, nonInjSet] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (Function.Injective : (Fin k → Fin d) → Prop)
        (fun f => ∏ c : Fin k, p (f c))).symm
  have htotal : ∑ f : Fin k → Fin d, ∏ c : Fin k, p (f c) = 1 := by
    rw [← sum_pow_eq_sum_fun_prod p, hp_sum, one_pow]
  have hinj_eq : ∑ f ∈ injSet, ∏ c : Fin k, p (f c) = distinctVecSqLen (k := k) ω := by
    rw [distinctVecSqLen_eq_sum_prod_sq]
    refine Finset.sum_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h; funext a; exact congrArg (fun I : Fin k ↪ Fin d => I a) h
    · intro I _; exact ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.injective⟩, by ext a; rfl⟩
    · intro f _; rfl
  -- Cover nonInjSet by pairs (a, b) with a < b
  let pairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun ab => ab.1 < ab.2)
  have hcover : nonInjSet ⊆ pairs.biUnion (fun ab =>
      Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)) := by
    intro f hf
    have hni : ¬ Function.Injective f := (Finset.mem_filter.mp hf).2
    rw [Function.Injective] at hni
    push_neg at hni
    obtain ⟨a, b, hfab, hab⟩ := hni
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab⟩
    · refine Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfab.symm⟩
  have hnoninj_le : ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c) ≤
      (pairs.card : ℝ) * ∑ i : Fin d, (p i) ^ 2 := by
    calc ∑ f ∈ nonInjSet, ∏ c : Fin k, p (f c)
        ≤ ∑ f ∈ pairs.biUnion (fun ab =>
            Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
            ∏ c : Fin k, p (f c) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => hp_nonneg _
      _ ≤ ∑ ab ∈ pairs, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2),
            ∏ c : Fin k, p (f c) :=
          (by
            have hbi : ∀ (s : Finset (Fin k × Fin k)),
                ∑ f ∈ s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                  ∏ c : Fin k, p (f c) ≤
                ∑ ab ∈ s, ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2),
                  ∏ c : Fin k, p (f c) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.biUnion_insert, Finset.sum_insert ha]
                calc ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2)) ∪
                        s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                        ∏ c : Fin k, p (f c)
                    ≤ (∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2),
                        ∏ c : Fin k, p (f c)) +
                      ∑ f ∈ s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                        ∏ c : Fin k, p (f c) :=
                      (by
                        have hunion := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2))
                          (s₂ := s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)))
                          (f := fun f => ∏ c : Fin k, p (f c))
                        have hinter : 0 ≤ ∑ f ∈ (Finset.univ.filter (fun f : Fin k → Fin d => f a.1 = f a.2)) ∩
                            s.biUnion (fun ab => Finset.univ.filter (fun f : Fin k → Fin d => f ab.1 = f ab.2)),
                            ∏ c : Fin k, p (f c) :=
                          Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hp_nonneg _
                        linarith)
                  _ ≤ _ := add_le_add_right ih _
            exact hbi pairs)
      _ = ∑ _ab ∈ pairs, ∑ i : Fin d, (p i) ^ 2 := by
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
          exact sum_collision_pair p hp_sum (ne_of_lt hlt)
      _ = (pairs.card : ℝ) * ∑ i : Fin d, (p i) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hpairs_card : pairs.card = Nat.choose k 2 := by
    have hbij : pairs.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card := by
      refine Finset.card_bij (fun ab _ => ({ab.1, ab.2} : Finset (Fin k))) ?_ ?_ ?_
      · intro ab hab
        have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
      · intro ab₁ hab₁ ab₂ hab₂ h
        have hlt₁ : ab₁.1 < ab₁.2 := (Finset.mem_filter.mp hab₁).2
        have hlt₂ : ab₂.1 < ab₂.2 := (Finset.mem_filter.mp hab₂).2
        have hm1 : ab₁.1 ∈ ({ab₂.1, ab₂.2} : Finset (Fin k)) := h ▸ Finset.mem_insert_self _ _
        have hm2 : ab₁.2 ∈ ({ab₂.1, ab₂.2} : Finset (Fin k)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        apply Prod.ext
        · rcases hm1 with h1 | h1
          · exact h1
          · rcases hm2 with h2 | h2
            · exfalso; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
            · exact absurd (h1.trans h2.symm) (ne_of_lt hlt₁)
        · rcases hm2 with h2 | h2
          · rcases hm1 with h1 | h1
            · exact absurd (h1.trans h2.symm) (ne_of_lt hlt₁)
            · exfalso; exact lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)
          · exact h2
      · intro s hs
        rw [Finset.mem_powersetCard] at hs
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs.2
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hp4 : ∑ i : Fin d, (p i) ^ 2 = ∑ i : Fin d, (ω i) ^ 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [p]; ring
  rw [hpairs_card, hp4] at hnoninj_le
  linarith

/-- Uniform sphere moment calculation from Section 3:
From rotation symmetry $4a = 2a + 6b$ and normalization $da + d(d-1)b = 1$,
we get $b = \frac{1}{d(d+2)}$, $a = \frac{3}{d(d+2)}$, and $da = \frac{3}{d+2}$. -/
theorem sphere_fourth_moment_exact {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (h_rot : 4 * a = 2 * a + 6 * b)
    (h_norm : (d : ℝ) * a + (d : ℝ) * ((d : ℝ) - 1) * b = 1) :
    b = 1 / ((d : ℝ) * ((d : ℝ) + 2)) ∧
    a = 3 / ((d : ℝ) * ((d : ℝ) + 2)) ∧
    (d : ℝ) * a = 3 / ((d : ℝ) + 2) := by
  have hab : a = 3 * b := by linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := by linarith
  have h1 : (d : ℝ) * ((d : ℝ) + 2) * b = 1 := by
    rw [hab] at h_norm; linarith
  have hb : b = 1 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    field_simp [hd_ne, hd2_ne]
    linarith
  have ha : a = 3 / ((d : ℝ) * ((d : ℝ) + 2)) := by
    rw [hab, hb]; ring
  have hda : (d : ℝ) * a = 3 / ((d : ℝ) + 2) := by
    rw [ha]; field_simp [hd_ne, hd2_ne] <;> ring
  exact ⟨hb, ha, hda⟩

/-- Since $0 \le F^2 \le 1$, we have $F \ge F^2$, yielding the explicit Section 3 lower bound:
$$\int F \, d\nu \ge \max\left\{0, 1 - \frac{3\binom{k}{2}}{d+2}\right\}.$$ -/
theorem distinct_weak_lower_bound_factor {d k : ℕ} {intF intSqF : ℝ}
    (h_nonneg : 0 ≤ intF)
    (h_ge_sq : intSqF ≤ intF)
    (h_sq_lower : 1 - (Nat.choose k 2 : ℝ) * (3 / ((d : ℝ) + 2)) ≤ intSqF) :
    max 0 (1 - 3 * (Nat.choose k 2 : ℝ) / ((d : ℝ) + 2)) ≤ intF := by
  refine max_le h_nonneg ?_
  calc 1 - 3 * (Nat.choose k 2 : ℝ) / ((d : ℝ) + 2)
      = 1 - (Nat.choose k 2 : ℝ) * (3 / ((d : ℝ) + 2)) := by ring
    _ ≤ intSqF := h_sq_lower
    _ ≤ intF := h_ge_sq

/-- Ordered vs. unordered subset scaling (Section 3):
Grouping the $k!$ permutations of each unordered $k$-subset yields
$V_{\mathcal P} = \sqrt{k!} \, V_{\mathcal U}$, and the ratio $[T]_1 / \|V\|_2$ is invariant. -/
theorem ordered_unordered_scaling (k : ℕ) {VU : ℝ} (hVU : 0 ≤ VU) :
    Real.sqrt ((k.factorial : ℝ) * VU ^ 2) = Real.sqrt (k.factorial : ℝ) * VU := by
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hVU]

theorem ordered_unordered_ratio_invariant (k : ℕ) {weakU normU : ℝ} (hnormU : normU ≠ 0) :
    (Real.sqrt (k.factorial : ℝ) * weakU) / (Real.sqrt (k.factorial : ℝ) * normU) =
      weakU / normU := by
  have hk_pos : (0 : ℝ) < Real.sqrt (k.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k))
  field_simp [hk_pos.ne', hnormU] <;> ring

end R356

end

/-! ## R356.ActualDistinctPolynomial -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def coordProduct {d:ℕ} (S:Finset (Fin d)) (x:Space d):ℝ:=∏ j∈S,x j
lemma coordProduct_hom {d:ℕ} (S:Finset (Fin d)):SphereHom S.card (coordProduct S):=by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [show coordProduct (∅ : Finset (Fin d)) = (fun _ : Space d => 1) by
      funext x; simp [coordProduct],Finset.card_empty]
    exact sphereHom_const (d:=d) 1
  | insert i S hi IH=>
    have he:coordProduct (insert i S)=fun x=>x i*coordProduct S x:=by
      funext x;simp [coordProduct,hi,Finset.prod_insert]
    rw [he,card_insert_of_notMem hi,add_comm]
    exact sphereHom_mul (sphereHom_coord i) IH

lemma coordProduct_partial {d:ℕ} (S:Finset (Fin d)) (i:Fin d):
    spherePartial (coordProduct S) i=if i∈S then coordProduct (S.erase i) else fun _=>0:=by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hE:coordProduct (∅:Finset (Fin d))=fun _=>1:=by funext x;simp [coordProduct]
    rw [hE]
    simp only [Finset.notMem_empty,if_false]
    funext x
    unfold spherePartial
    rw [fderiv_const_apply]
    rfl
  | insert j S hj IH=>
    funext x
    have he:coordProduct (insert j S)=fun x=>x j*coordProduct S x:=by
      funext y;simp [coordProduct,hj,Finset.prod_insert]
    rw [he,spherePartial_mul (sphere_coord_proj_differentiable j x)
      ((coordProduct_hom S).smooth.differentiable (by simp) x),spherePartial_coord,IH]
    by_cases hij:i=j
    · subst j
      simp [hj,erase_insert]
    · have hj':j≠i:=Ne.symm hij
      by_cases hi:i∈S
      · rw [if_neg hj',if_pos hi,if_pos (mem_insert_of_mem hi),erase_insert_of_ne hj']
        simp [coordProduct,Finset.prod_insert (show j∉S.erase i from fun h=>hj (mem_erase.mp h).2)]
      · simp [hj',hi,hij]

lemma coordProduct_harmonic {d:ℕ} (S:Finset (Fin d)):SphereHarmonic S.card (coordProduct S):=by
  refine ⟨coordProduct_hom S,?_⟩
  intro x
  unfold sphereLaplacian
  apply sum_eq_zero
  intro i _
  rw [coordProduct_partial]
  by_cases hi:i∈S
  · rw [if_pos hi,coordProduct_partial,if_neg (notMem_erase i S)]
  · simp [hi,spherePartial]

def actualDistinctPoly {d k:ℕ} (I:Fin k ↪ Fin d) (x:Space d):ℝ:=∏ a:Fin k,x (I a)

lemma actualDistinct_eq_coordProduct {d k:ℕ} (I:Fin k↪Fin d):
    actualDistinctPoly I=coordProduct (univ.map I):=by
  funext x
  simp [coordProduct,actualDistinctPoly,prod_map]

theorem actualDistinct_harmonic {d k:ℕ} (I:Fin k↪Fin d):SphereHarmonic k (actualDistinctPoly I):=by
  rw [actualDistinct_eq_coordProduct]
  simpa using coordProduct_harmonic (univ.map I)

lemma distinct_vector_sq {d k:ℕ} (x:Space d):
    ‖polyVector (actualDistinctPoly (d:=d) (k:=k)) x‖^2=R356.distinctVecSqLen (k:=k) (fun i=>x i):=by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
  unfold R356.distinctVecSqLen
  simp only [polyVector_apply,Real.norm_eq_abs,sq_abs,actualDistinctPoly,R356.distinctCoordPoly]

theorem distinct_vector_bounds {d k:ℕ} (u:UnitSphere d):
    1-(Nat.choose k 2:ℝ)*∑ i:Fin d,(u.1 i)^4≤‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖^2 ∧
      ‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖^2≤1:=by
  rw [distinct_vector_sq]
  exact ⟨R356.distinctVecSqLen_ge_union_bound _ (sphere_coord_sq_sum u),
    R356.distinctVecSqLen_le_one _ (sphere_coord_sq_sum u)⟩

lemma distinct_multiplier_norm_le {d k:ℕ} (hk:0<k) (I:Fin k↪Fin d) (x:Space d):
    ‖harmonicMultiplier k (actualDistinctPoly I) x‖≤1:=by
  by_cases hx:x=0
  · subst x;simp [harmonicMultiplier,harmonic_zero_at_origin hk (actualDistinct_harmonic I).1]
  · let u:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    have he:‖x‖ • u.1=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
    rw [←he,harmonicMultiplier_norm_polar (actualDistinct_harmonic I).1 (norm_pos_iff.mpr hx)]
    have hB:‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖≤1:=by
      nlinarith [(distinct_vector_bounds (k:=k) u).2,norm_nonneg (polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1)]
    exact (PiLp.norm_apply_le (polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1) I).trans hB

def distinctOperator {d k:ℕ} (hk:0<k) (I:Fin k↪Fin d):L2Space d→L[ℂ]L2Space d:=
  higherScalarCLM k (actualDistinctPoly I) (actualDistinct_harmonic I).1.smooth.continuous (distinct_multiplier_norm_le hk I)

theorem actual_distinct_l2_contraction {d k:ℕ} (hd:0<d) (hk:0<k) (f:L2Space d):
    ∑ I:Fin k↪Fin d,‖distinctOperator hk I f‖^2≤‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u: (Fin k↪Fin d)→L2Space d:=fun i=>frequencyMultiply (harmonicMultiplier k (actualDistinctPoly i))
    (harmonicMultiplier_measurable k (actualDistinct_harmonic i).1.smooth.continuous) (distinct_multiplier_norm_le hk i) F
  have he:∀ i,‖distinctOperator hk i f‖=‖u i‖:=by
    intro i
    rw [←(R493.actualFourierL2 d).norm_map (distinctOperator hk i f)]
    unfold distinctOperator
    rw [higherScalarCLM_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ i,u i x=harmonicMultiplier k (actualDistinctPoly i) x*F x:=by
    rw [ae_all_iff];exact fun i=>frequencyMultiply_ae _ _ _ _
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  have hNZ:∀ᵐ x:Space d ∂volume,x≠0:=by apply ae_iff.mpr;simp
  have hB:∀ᵐ x ∂(volume:Measure (Space d)),∑ i,‖u i x‖^2≤‖F x‖^2:=by
    filter_upwards [hAE,hNZ] with x hx hx0
    simp only [hx,norm_mul,mul_pow,←Finset.sum_mul]
    apply mul_le_of_le_one_left (sq_nonneg _)
    let v:UnitSphere d:=⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])⟩
    have he:‖x‖ • v.1=x:=by dsimp [v];rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx0),one_smul]
    rw [←he]
    simp_rw [harmonicMultiplier_norm_polar (actualDistinct_harmonic _).1 (norm_pos_iff.mpr hx0),sq_abs]
    exact (by simpa [distinct_vector_sq,R356.distinctVecSqLen,R356.distinctCoordPoly,actualDistinctPoly] using (distinct_vector_bounds (k:=k) v).2)
  exact integral_mono_ae (integrable_finsetSum _ (fun i _=>l2_norm_sq_integrable (u i))) (l2_norm_sq_integrable F) hB

end
end R356.Actual

end

/-! ## R356.ActualSphereFourth -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def sphereFourth {d:ℕ} (i:Fin d):ℝ:=∫ u:UnitSphere d,(u.1 i)^4 ∂sphereProb d
def sphereMixedFourth {d:ℕ} (i j:Fin d):ℝ:=∫ u:UnitSphere d,(u.1 i)^2*(u.1 j)^2 ∂sphereProb d

lemma sphereFourth_eq {d:ℕ} (i j:Fin d):sphereFourth i=sphereFourth j:=by
  have H:=(sphereProb_invariant (swapCoordinate i j)).integral_comp
    (sphereIsometry (swapCoordinate i j)).measurableEmbedding (fun u:UnitSphere d=>(u.1 i)^4)
  change (∫ u:UnitSphere d,((swapCoordinate i j) u.1 i)^4 ∂sphereProb d)=sphereFourth i at H
  have he (x:Space d):swapCoordinate i j x i=x j:=by rw [swapCoordinate_apply,Equiv.swap_apply_left]
  simp_rw [he] at H
  exact H.symm

lemma sphere_odd_moment_zero {d:ℕ} {i j:Fin d} (hij:i≠j) (a b:ℕ) (ha:Odd a):
    (∫ u:UnitSphere d,(u.1 i)^a*(u.1 j)^b ∂sphereProb d)=0:=by
  have H:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
    (sphereIsometry (reflectCoordinate i)).measurableEmbedding
    (fun u:UnitSphere d=>(u.1 i)^a*(u.1 j)^b)
  change (∫ u:UnitSphere d,((reflectCoordinate i) u.1 i)^a*((reflectCoordinate i) u.1 j)^b ∂sphereProb d)=_ at H
  have hi (x:Space d):reflectCoordinate i x i= -x i:=by simp [reflectCoordinate_apply]
  have hj (x:Space d):reflectCoordinate i x j=x j:=by simp [reflectCoordinate_apply,Ne.symm hij]
  simp only [hi,hj,ha.neg_pow,neg_mul,integral_neg] at H
  linarith

lemma sphereFourth_rotation {d:ℕ} (hd:0<d) {i j:Fin d} (hij:i≠j):
    sphereFourth i=3*sphereMixedFourth i j:=by
  let v:Space d:= (Real.sqrt 2)⁻¹ • (sphereAxis i+sphereAxis j)
  have hvnorm:‖v‖=1:=by
    have hOrth:⟪sphereAxis i,sphereAxis j⟫_ℝ=0:=by rw [sphereAxis_inner,sphereAxis_apply,if_neg (Ne.symm hij)]
    have hN:‖sphereAxis i+sphereAxis j‖=Real.sqrt 2:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [norm_add_sq_real,sphereAxis_norm,sphereAxis_norm,hOrth,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
      ring
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),hN,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  let u:UnitSphere d:=⟨v,mem_sphere_zero_iff_norm.mpr hvnorm⟩
  obtain ⟨U,hU⟩:=sphere_axis_to_point i u
  have H:=(sphereProb_invariant U.symm).integral_comp
    (sphereIsometry U.symm).measurableEmbedding (fun z:UnitSphere d=>(z.1 i)^4)
  change (∫ z:UnitSphere d,((U.symm z.1) i)^4 ∂sphereProb d)=sphereFourth i at H
  have hCoord (x:Space d):(U.symm x) i=(Real.sqrt 2)⁻¹*(x i+x j):=by
    rw [←sphereAxis_inner (U.symm x) i,←U.inner_map_map,U.apply_symm_apply,show U (sphereAxis i)=v from hU]
    unfold v
    rw [real_inner_smul_right,inner_add_right,sphereAxis_inner,sphereAxis_inner]
  simp_rw [hCoord,mul_pow] at H
  rw [integral_const_mul,inv_pow,show (Real.sqrt 2)^4=(4:ℝ) by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num] at H
  let f:=fun z:UnitSphere d=>z.1 i
  let g:=fun z:UnitSphere d=>z.1 j
  have hfc:Continuous f:=sphere_coord_cont i
  have hgc:Continuous g:=sphere_coord_cont j
  let A:=fun z=>f z^4
  let B:=fun z=>4*(f z^3*g z)
  let C:=fun z=>6*(f z^2*g z^2)
  let D:=fun z=>4*(g z^3*f z)
  let E:=fun z=>g z^4
  have hA:Integrable A (sphereProb d):=probability_sphere_integrable hd (hfc.pow 4)
  have hB:Integrable B (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hfc.pow 3).mul hgc))
  have hC:Integrable C (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hfc.pow 2).mul (hgc.pow 2)))
  have hD:Integrable D (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hgc.pow 3).mul hfc))
  have hE:Integrable E (sphereProb d):=probability_sphere_integrable hd (hgc.pow 4)
  have he:(fun z:UnitSphere d=>(z.1 i+z.1 j)^4)=fun z=>(A+B+C+D) z+E z:=by
    funext z;dsimp [A,B,C,D,E,f,g];ring
  rw [he,integral_add (((hA.add hB).add hC).add hD) hE] at H
  change (4:ℝ)⁻¹*((∫ z,(A+B+C) z+D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add ((hA.add hB).add hC) hD] at H
  change (4:ℝ)⁻¹*(((∫ z,(A+B) z+C z ∂sphereProb d)+∫ z,D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add (hA.add hB) hC] at H
  change (4:ℝ)⁻¹*((((∫ z,A z+B z ∂sphereProb d)+∫ z,C z ∂sphereProb d)+∫ z,D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add hA hB] at H
  unfold A B C D E f g at H
  have hO1:(∫ u:UnitSphere d,u.1 i^3*u.1 j ∂sphereProb d)=0:=by simpa only [pow_one] using sphere_odd_moment_zero hij 3 1 (by decide)
  have hO2:(∫ u:UnitSphere d,u.1 j^3*u.1 i ∂sphereProb d)=0:=by simpa only [pow_one] using sphere_odd_moment_zero (Ne.symm hij) 3 1 (by decide)
  rw [integral_const_mul,integral_const_mul,integral_const_mul,hO1,hO2] at H
  change (4:ℝ)⁻¹*(((sphereFourth i+4*0)+6*sphereMixedFourth i j+4*0)+sphereFourth j)=sphereFourth i at H
  rw [←sphereFourth_eq i j] at H
  linarith

theorem sphereFourth_exact {d:ℕ} (hd:0<d) (i:Fin d):
    sphereFourth i=3/((d:ℝ)*((d:ℝ)+2)):=by
  have hI (j:Fin d):Integrable (fun u:UnitSphere d=>(u.1 i)^2*(u.1 j)^2) (sphereProb d):=
    probability_sphere_integrable hd (((sphere_coord_cont i).pow 2).mul ((sphere_coord_cont j).pow 2))
  have hS:∑ j:Fin d,sphereMixedFourth i j=(d:ℝ)⁻¹:=by
    unfold sphereMixedFourth
    rw [←integral_finsetSum _ (fun j _=>hI j)]
    have he (u:UnitSphere d):∑ j:Fin d,(u.1 i)^2*(u.1 j)^2=(u.1 i)^2:=by
      rw [←mul_sum,sphere_coord_sq_sum,mul_one]
    simp_rw [he,pow_two]
    simpa using sphere_coord_pair_moment hd i i
  have hM (j:Fin d):sphereMixedFourth i j=if j=i then sphereFourth i else sphereFourth i/3:=by
    by_cases h:j=i
    · subst j;rw [if_pos rfl];unfold sphereMixedFourth sphereFourth;congr 1;funext u;ring
    · rw [if_neg h];linarith [sphereFourth_rotation hd (Ne.symm h)]
  simp_rw [hM] at hS
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hS
  have hRest:∑ j∈Finset.univ.erase i,(if j=i then sphereFourth i else sphereFourth i/3) =
      ((d-1:ℕ):ℝ)*(sphereFourth i/3):=by
    rw [Finset.sum_congr rfl (fun j hj=>if_neg (Finset.ne_of_mem_erase hj)),sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [hRest,if_pos rfl,Nat.cast_sub (by omega:d≥1),Nat.cast_one] at hS
  have hdR:0<(d:ℝ):=by positivity
  have hEq:(d:ℝ)*((d:ℝ)+2)*sphereFourth i=3:=by
    have H:=congrArg (fun x:ℝ=>3*(d:ℝ)*x) hS
    field_simp [hdR.ne'] at H
    nlinarith
  apply (eq_div_iff (by positivity: (d:ℝ)*((d:ℝ)+2)≠0)).mpr
  nlinarith

theorem sphereFourth_sum {d:ℕ} (hd:0<d):
    (∫ u:UnitSphere d,∑ i:Fin d,(u.1 i)^4 ∂sphereProb d)=3/((d:ℝ)+2):=by
  have hi (i : Fin d) : Integrable (fun u : UnitSphere d => (u.1 i)^4) (sphereProb d) :=
    probability_sphere_integrable hd ((sphere_coord_cont i).pow 4)
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)]
  change ∑ i:Fin d,sphereFourth i=_
  simp_rw [sphereFourth_exact hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (d:ℝ)≠0 by positivity] <;> ring

end
end R356.Actual

end

/-! ## R356.ActualDistinctWeak -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_distinct_angular_lower {d k:ℕ} (hd:0<d):
    max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2))≤
      ∫ u:UnitSphere d,‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖ ∂sphereProb d:=by
  let F:=fun u:UnitSphere d=>‖polyVector (actualDistinctPoly (d:=d) (k:=k)) u.1‖
  let G:=fun u:UnitSphere d=>∑ i:Fin d,(u.1 i)^4
  have hF:Continuous F:=((polyVector_continuous (fun i=>(actualDistinct_harmonic i).1.smooth.continuous)).comp continuous_subtype_val).norm
  have hG:Continuous G:=continuous_finsetSum _ (fun i _=>(sphere_coord_cont i).pow 4)
  have hI:=probability_sphere_integrable hd hF
  have hI2:=probability_sphere_integrable hd (hF.pow 2)
  have hIG:=probability_sphere_integrable hd hG
  letI:=sphereProb_probability hd
  have hN:∀ u,0≤F u:=fun _=>norm_nonneg _
  have hLe:∀ u,F u^2≤F u:=by
    intro u
    have hB:(F u)^2≤1:=(distinct_vector_bounds (k:=k) u).2
    have hB1:F u≤1:=by nlinarith [hN u]
    nlinarith [mul_nonneg (hN u) (sub_nonneg.mpr hB1)]
  have hL:∀ u,1-(Nat.choose k 2:ℝ)*G u≤F u^2:=fun u=>(distinct_vector_bounds (k:=k) u).1
  have hM:=integral_mono ((integrable_const (1:ℝ)).sub (hIG.const_mul (Nat.choose k 2:ℝ))) hI2 hL
  change (∫ u:UnitSphere d,1-(Nat.choose k 2:ℝ)*G u ∂sphereProb d)≤∫ u,F u^2 ∂sphereProb d at hM
  rw [integral_sub (integrable_const _) (hIG.const_mul _),integral_const,integral_const_mul] at hM
  simp only [Measure.real,sphereProb_univ hd,ENNReal.toReal_one,one_smul] at hM
  have hGexact:(∫ u,G u ∂sphereProb d)=3/((d:ℝ)+2):=sphereFourth_sum hd
  rw [hGexact] at hM
  exact R356.distinct_weak_lower_bound_factor (integral_nonneg hN) (integral_mono hI2 hI hLe) hM

theorem actual_distinct_weak_lower {d k:ℕ} (hd:0<d) (hk:0<k):
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherV k (actualDistinctPoly (d:=d) (k:=k))) ∧
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherM k (actualDistinctPoly (d:=d) (k:=k))) ∧
    ENNReal.ofReal (R356.weakLowerBound d k*max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)))≤
      weakNorm (higherSep k (actualDistinctPoly (d:=d) (k:=k))) :=by
  have h:=paper_lemma_2_1_weak hd hk (actualDistinct_harmonic (d:=d) (k:=k))
  dsimp only at h
  have hB:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (actual_distinct_angular_lower (d:=d) (k:=k) hd) (R356.weakLowerBound_pos (by omega:1≤d) hk).le)
  exact ⟨hB.trans h.1,hB.trans h.2.1,hB.trans h.2.2⟩

theorem distinct_factor_tendsto (k:ℕ):
    Tendsto (fun d:ℕ=>max 0 (1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2))) atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)+2) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT:=tendsto_inv_atTop_zero.comp hD
  have hsmall:Tendsto (fun d:ℕ=>3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using hT.const_mul (3*(Nat.choose k 2:ℝ))
  have h0:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0):=tendsto_const_nhds
  simpa using h0.max (tendsto_const_nhds.sub hsmall : Tendsto (fun d:ℕ=>1-3*(Nat.choose k 2:ℝ)/((d:ℝ)+2)) atTop (𝓝 (1-0)))

end
end R356.Actual

end

/-! ## R356.ActualOrderedScaling -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

abbrev UnorderedCoordinates (d k:ℕ):= {S:Finset (Fin d)//S.card=k}
def orderedRange {d k:ℕ} (I:Fin k↪Fin d):UnorderedCoordinates d k:=
  ⟨univ.map I,by simp⟩

def orderedFiberEquiv {d k:ℕ} (S:UnorderedCoordinates d k):
    {I:Fin k↪Fin d // orderedRange I=S} ≃ (Fin k ≃ (S.1:Set (Fin d))) := by
  classical
  let F:=fun I:{I:Fin k↪Fin d//orderedRange I=S}=>fun a:Fin k=>
    (⟨I.1 a,by
      have h:univ.map I.1=S.1:=congrArg Subtype.val I.2
      rw [←h];exact mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩ : (S.1:Set (Fin d)))
  have hBij (I:{I:Fin k↪Fin d//orderedRange I=S}):Function.Bijective (F I):=by
    constructor
    · intro a b h;exact I.1.injective (congrArg Subtype.val h)
    · intro j
      have h:univ.map I.1=S.1:=congrArg Subtype.val I.2
      have hj:j.1∈S.1:=j.2
      have hj':j.1∈univ.map I.1:=h.symm ▸ hj
      obtain ⟨a,_,ha⟩:=mem_map.mp hj'
      exact ⟨a,Subtype.ext ha⟩
  let G:=fun E:(Fin k≃(S.1:Set (Fin d)))=>
    (⟨fun a=>(E a).1,fun a b he=>E.injective (Subtype.ext he)⟩ : Fin k↪Fin d)
  refine {toFun:=fun I=>Equiv.ofBijective (F I) (hBij I),invFun:=fun E=>⟨G E,?_⟩,left_inv:=?_,right_inv:=?_}
  · apply Subtype.ext
    change univ.map (G E)=S.1
    ext j
    constructor
    · intro hj
      obtain ⟨a,_,rfl⟩:=mem_map.mp hj
      exact (E a).2
    · intro hj
      obtain ⟨a,ha⟩:=E.surjective ⟨j,hj⟩
      exact mem_map.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  · intro I
    apply Subtype.ext
    ext a
    rfl
  · intro E
    ext a
    rfl

lemma ordered_fiber_card {d k:ℕ} (S:UnorderedCoordinates d k):
    Fintype.card {I:Fin k↪Fin d//orderedRange I=S}=k.factorial:=by
  classical
  have h:Fintype.card (Fin k)=Fintype.card (S.1:Set (Fin d)):=by simp [S.2]
  let e:=Fintype.equivOfCardEq h
  rw [Fintype.card_congr (orderedFiberEquiv S),Fintype.card_equiv e,Fintype.card_fin]

theorem ordered_sum_repeat {d k:ℕ} {A:Type*} [AddCommMonoid A] (g:UnorderedCoordinates d k→A):
    ∑ I:Fin k↪Fin d,g (orderedRange I) = k.factorial • ∑ S,g S:=by
  classical
  rw [←Fintype.sum_fiberwise orderedRange (fun I=>g (orderedRange I))]
  have he (S:UnorderedCoordinates d k):
      (∑ I:{I:Fin k↪Fin d//orderedRange I=S},g (orderedRange I.1))=k.factorial • g S:=by
    simp_rw [show ∀ I:{I:Fin k↪Fin d//orderedRange I=S},orderedRange I.1=S from fun I=>I.2,
      sum_const,card_univ,ordered_fiber_card S]
  simp_rw [he,smul_sum]

def unorderedPoly {d k:ℕ} (S:UnorderedCoordinates d k):Space d→ℝ:=coordProduct S.1
lemma unordered_harmonic {d k:ℕ} (S:UnorderedCoordinates d k):SphereHarmonic k (unorderedPoly S):=by
  simpa [unorderedPoly,S.2] using coordProduct_harmonic S.1
lemma actualDistinct_eq_unordered {d k:ℕ} (I:Fin k↪Fin d):
    actualDistinctPoly I=unorderedPoly (orderedRange I):=actualDistinct_eq_coordProduct I

lemma unordered_multiplier_bound {d k:ℕ} (hk:0<k) (S:UnorderedCoordinates d k) (x:Space d):
    ‖harmonicMultiplier k (unorderedPoly S) x‖≤1:=by
  classical
  have h:Fintype.card (Fin k)=Fintype.card (S.1:Set (Fin d)):=by simp [S.2]
  let e:=Fintype.equivOfCardEq h
  let I:Fin k↪Fin d:=((orderedFiberEquiv S).symm e).1
  have hI:orderedRange I=S:=((orderedFiberEquiv S).symm e).2
  simpa [actualDistinct_eq_unordered,hI] using distinct_multiplier_norm_le hk I x

def unorderedOperator {d k:ℕ} (hk:0<k) (S:UnorderedCoordinates d k):L2Space d→L[ℂ]L2Space d:=
  higherScalarCLM k (unorderedPoly S) (unordered_harmonic S).1.smooth.continuous (unordered_multiplier_bound hk S)

lemma higherScalar_congr {d:ℕ} (k:ℕ) {P Q:Space d→ℝ} (h:P=Q)
    (hP:Continuous P) (hQ:Continuous Q)
    (hBdP:∀ x,‖harmonicMultiplier k P x‖≤1) (hBdQ:∀ x,‖harmonicMultiplier k Q x‖≤1):
    higherScalarCLM k P hP hBdP=higherScalarCLM k Q hQ hBdQ:=by
  subst Q;rfl

theorem actual_ordered_l2_repeat {d k:ℕ} (hk:0<k) (f:L2Space d):
    ∑ I:Fin k↪Fin d,‖distinctOperator hk I f‖^2=
      (k.factorial:ℝ)*∑ S:UnorderedCoordinates d k,‖unorderedOperator hk S f‖^2:=by
  have he (I:Fin k↪Fin d):distinctOperator hk I=unorderedOperator hk (orderedRange I):=
    higherScalar_congr k (actualDistinct_eq_unordered I) _ _ _ _
  simp only [he]
  rw [ordered_sum_repeat (fun S:UnorderedCoordinates d k=>‖unorderedOperator hk S f‖^2),nsmul_eq_mul]

lemma higherTrunc_repeat_coordinate {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) {ε:ℝ} (hε:0<ε)
    (x:Space d) (I:Fin k↪Fin d):
    higherTrunc k (actualDistinctPoly (d:=d) (k:=k)) f.f ε x I =
      higherTrunc k unorderedPoly f.f ε x (orderedRange I):=by
  rw [higherTrunc_coordinate hd hk actualDistinct_harmonic f hε x I,
    higherTrunc_coordinate hd hk unordered_harmonic f hε x (orderedRange I),actualDistinct_eq_unordered]

lemma higherPV_repeat_coordinate {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d) (I:Fin k↪Fin d):
    higherPV k (actualDistinctPoly (d:=d) (k:=k)) f.f x I =
      higherPV k unorderedPoly f.f x (orderedRange I):=by
  rw [higherPV_eq_true hd hk actualDistinct_harmonic f x,higherPV_eq_true hd hk unordered_harmonic f x]
  change (physicalScalarPV k (actualDistinctPoly I) _ x).re=(physicalScalarPV k (unorderedPoly (orderedRange I)) _ x).re
  rw [actualDistinct_eq_unordered]

lemma actual_ordered_norm_repeat {d k:ℕ} (v:EuclideanSpace ℝ (Fin k↪Fin d))
    (w:EuclideanSpace ℝ (UnorderedCoordinates d k)) (h:∀ I,v I=w (orderedRange I)):
    ‖v‖=Real.sqrt (k.factorial:ℝ)*‖w‖:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only [h]
  rw [ordered_sum_repeat (fun S:UnorderedCoordinates d k=>‖w S‖^2),nsmul_eq_mul,Real.sqrt_mul (Nat.cast_nonneg _)]

theorem actual_ordered_pv_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherV k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherV k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherV
  rw [actual_ordered_norm_repeat _ _ (higherPV_repeat_coordinate hd hk f x),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem actual_ordered_M_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherM k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherM k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherM
  rw [ENNReal.mul_iSup]
  congr 1
  funext ε
  rw [actual_ordered_norm_repeat _ _ (higherTrunc_repeat_coordinate hd hk f ε.2 x),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem actual_ordered_sep_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherSep k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherSep k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherSep
  let G:=fun S:UnorderedCoordinates d k=>(⨆ ε:{r:ℝ//0<r},ENNReal.ofReal |higherTrunc k (unorderedPoly (d:=d) (k:=k)) f.f ε.1 x S|)^2
  have hE: (∑ I:Fin k↪Fin d,(⨆ ε:{r:ℝ//0<r},ENNReal.ofReal |higherTrunc k actualDistinctPoly f.f ε.1 x I|)^2)=∑ I:Fin k↪Fin d,G (orderedRange I):=by
    apply sum_congr rfl
    intro I _
    unfold G
    congr 1
    congr 1
    funext ε
    rw [higherTrunc_repeat_coordinate hd hk f ε.2 x I]
  rw [hE,ordered_sum_repeat G,nsmul_eq_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
  norm_cast

end
end R356.Actual

end

/-! ## R356.ActualWeakScaling -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem weakNorm_scale_test {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞} {a:ℝ} (ha:0<a)
    (h:∀ (f:WeakTest d) x,S f.f x=ENNReal.ofReal a*T f.f x):
    weakNorm S=ENNReal.ofReal a*weakNorm T:=by
  let A:=ENNReal.ofReal a
  have hA:A≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hA':A≠⊤:=ENNReal.ofReal_ne_top
  unfold weakNorm
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le
    intro f
    apply iSup_le
    intro ell
    let L:{l:ℝ//0<l}:=⟨ell.1/a,div_pos ell.2 ha⟩
    have hE:ENNReal.ofReal ell.1=A*ENNReal.ofReal L.1:=by
      rw [←ENNReal.ofReal_mul ha.le]
      congr 1
      change ell.1=a*(ell.1/a);field_simp [ha.ne']
    have hSet:{x|ENNReal.ofReal ell.1<S f.f x}={x|ENNReal.ofReal L.1<T f.f x}:=by
      ext x
      change ENNReal.ofReal ell.1<S f.f x ↔ ENNReal.ofReal L.1<T f.f x
      rw [h f x,hE]
      exact ENNReal.mul_lt_mul_iff_right hA hA' 
    rw [hSet,hE,mul_assoc]
    exact (le_iSup (fun l:{l:ℝ//0<l}=>A*(ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<T f.f x})) L).trans
      (le_iSup (fun g:WeakTest d=>⨆ l:{l:ℝ//0<l},A*(ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<T g.f x})) f)
  · apply iSup_le
    intro f
    apply iSup_le
    intro ell
    let L:{l:ℝ//0<l}:=⟨a*ell.1,mul_pos ha ell.2⟩
    have hE:ENNReal.ofReal L.1=A*ENNReal.ofReal ell.1:=ENNReal.ofReal_mul ha.le
    have hSet:{x|ENNReal.ofReal L.1<S f.f x}={x|ENNReal.ofReal ell.1<T f.f x}:=by
      ext x
      change ENNReal.ofReal L.1<S f.f x ↔ ENNReal.ofReal ell.1<T f.f x
      rw [h f x,hE]
      exact ENNReal.mul_lt_mul_iff_right hA hA' 
    rw [←mul_assoc,←hE,←hSet]
    exact (le_iSup (fun l:{l:ℝ//0<l}=>ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<S f.f x}) L).trans
      (le_iSup (fun g:WeakTest d=>⨆ l:{l:ℝ//0<l},ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<S g.f x}) f)

theorem actual_ordered_weak_scaling {d k:ℕ} (hd:0<d) (hk:0<k):
    let a:=ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))
    weakNorm (higherV k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherV k (unorderedPoly (d:=d) (k:=k))) ∧
    weakNorm (higherM k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherM k (unorderedPoly (d:=d) (k:=k))) ∧
    weakNorm (higherSep k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherSep k (unorderedPoly (d:=d) (k:=k))) :=by
  have hP:0<Real.sqrt (k.factorial:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
  exact ⟨weakNorm_scale_test hP (actual_ordered_pv_repeat hd hk),
    weakNorm_scale_test hP (actual_ordered_M_repeat hd hk),weakNorm_scale_test hP (actual_ordered_sep_repeat hd hk)⟩

end
end R356.Actual

end
