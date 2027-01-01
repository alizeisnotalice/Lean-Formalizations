module

public import Gap.Endpoint.WeakRoundJetLimit
public import Gap.Endpoint.CommonLogDisplacement

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection
open scoped ContDiff Topology

private theorem lipschitz_compact_derivative {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφC : HasCompactSupport φ) :
    ∃ A ≥ 0, ∃ B ≥ 0, ∃ C ≥ 0,
      (∀ x y, |φ x-φ y| ≤ A*|x-y|) ∧ (∀ x, |deriv φ x| ≤ A) ∧
      (∀ x y, |deriv φ x-deriv φ y| ≤ B*|x-y|) ∧ (∀ x, |deriv (deriv φ) x| ≤ B) ∧
      (∀ x y, |deriv (deriv φ) x-deriv (deriv φ) y| ≤ C*|x-y|) := by
  have hφ₁ : ContDiff ℝ ∞ (deriv φ) := (show ContDiff ℝ ((∞ : ℕ∞ω)+1) φ by simpa using hφ).deriv'
  have hφ₂ : ContDiff ℝ ∞ (deriv (deriv φ)) :=
    (show ContDiff ℝ ((∞ : ℕ∞ω)+1) (deriv φ) by simpa using hφ₁).deriv'
  have hφ₃ : ContDiff ℝ ∞ (deriv (deriv (deriv φ))) :=
    (show ContDiff ℝ ((∞ : ℕ∞ω)+1) (deriv (deriv φ)) by simpa using hφ₂).deriv'
  obtain ⟨A,hA,hA'⟩ := exists_abs_bound_of_compact_support hφ₁.continuous hφC.deriv
  obtain ⟨B,hB,hB'⟩ := exists_abs_bound_of_compact_support hφ₂.continuous hφC.deriv.deriv
  obtain ⟨C,hC,hC'⟩ := exists_abs_bound_of_compact_support hφ₃.continuous hφC.deriv.deriv.deriv
  have hBound {f : ℝ → ℝ} (hf : Differentiable ℝ f) {D : ℝ} (hD : 0 ≤ D) (h : ∀ z, |deriv f z| ≤ D) :
      ∀ x y, |f x-f y| ≤ D*|x-y| := by
    intro x y
    have hl := lipschitzWith_of_nnNorm_deriv_le hf (C := (⟨D,hD⟩ : NNReal))
      (fun z => by exact_mod_cast (show ‖deriv f z‖ ≤ D by rw [Real.norm_eq_abs]; exact h z))
    have he := hl.dist_le_mul x y
    change dist (f x) (f y) ≤ D*dist x y at he
    simpa only [Real.dist_eq] using he
  exact ⟨A,hA,B,hB,C,hC,hBound (hφ.differentiable (by simp)) hA hA',hA',
    hBound (hφ₁.differentiable (by simp)) hB hB',hB',hBound (hφ₂.differentiable (by simp)) hC hC'⟩

/-- The precise weak jet of a smooth cutoff of the actual common scale.
It is the closure of the genuine smooth heat quadratures of that scale,
and its Laplacian is the exact chain-rule expression. -/
theorem weak_profile_of_uniform_round_jets {n : ℕ} (hn : 0 < n)
    {v : Amb n → ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    {M B : ℝ} (hB : 0 ≤ B) (hφB : ∀ x, |φ x| ≤ M)
    (hJet : ∀ x, ‖x‖ = Real.sqrt n → ‖gradS v x‖ ≤ B ∧ |lapS v x| ≤ B)
    (hA : ∀ δ > 0, ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧
      ∀ y, ‖y‖ = Real.sqrt n → |v y-f y| ≤ δ ∧
        ‖gradS v y-gradS f y‖ ≤ δ ∧ |lapS v y-lapS f y| ≤ δ) :
    BoundedWeakRound (φ ∘ v) (fun y => deriv φ (v y) • gradS v y)
      (fun y => deriv φ (v y)*lapS v y+deriv (deriv φ) (v y)*‖gradS v y‖^2) M := by
  obtain ⟨C₀,h₀,C₁,h₁,C₂,h₂,hC₀,hD₀,hC₁,hD₁,hC₂⟩ := lipschitz_compact_derivative hφ hφC
  let U := 1+C₀+C₁*B+C₂*B^2+C₁*(2*B+1)
  have hU : 0 < U := by unfold U; positivity
  apply bounded_weak_round_of_uniform_jet hn (Eventually.of_forall fun _ => hφB _)
  intro ε hε
  let δ := min 1 (ε/U)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδε : U*δ ≤ ε := by
    rw [mul_comm]
    exact (le_div_iff₀ hU).mp (min_le_right _ _)
  obtain ⟨f,hf,hfJet⟩ := hA δ hδ
  refine ⟨φ ∘ f,hφ.comp hf,?_⟩
  intro x hx
  obtain ⟨hVal,hGrad,hLap⟩ := hfJet x hx
  obtain ⟨hG,hL⟩ := hJet x hx
  have hGf : ‖gradS f x‖ ≤ B+1 := by
    have hh := norm_le_norm_sub_add (gradS f x) (gradS v x)
    have hGr : ‖gradS f x-gradS v x‖ ≤ δ := by simpa only [norm_sub_rev] using hGrad
    linarith only [hh,hGr,hG,hδ₁]
  have hBalance : |‖gradS v x‖^2-‖gradS f x‖^2| ≤ (2*B+1)*δ := by
    rw [show ‖gradS v x‖^2-‖gradS f x‖^2 =
      (‖gradS v x‖-‖gradS f x‖)*(‖gradS v x‖+‖gradS f x‖) by ring,abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg (gradS v x)) (norm_nonneg (gradS f x)))]
    have hh := (abs_norm_sub_norm_le _ _).trans hGrad
    have hs : ‖gradS v x‖+‖gradS f x‖ ≤ 2*B+1 := by linarith only [hG,hGf]
    exact (mul_le_mul hh hs (by positivity) hδ.le).trans_eq (mul_comm _ _)
  have hC₀x := (hC₀ (v x) (f x)).trans (mul_le_mul_of_nonneg_left hVal h₀)
  have hC₁x := (hC₁ (v x) (f x)).trans (mul_le_mul_of_nonneg_left hVal h₁)
  have hC₂x := (hC₂ (v x) (f x)).trans (mul_le_mul_of_nonneg_left hVal h₂)
  refine ⟨hC₀x.trans ?_,?_,?_⟩
  · have hUC₀ : C₀ ≤ U := by
      unfold U
      have ha := mul_nonneg h₁ hB
      have hb := mul_nonneg h₂ (sq_nonneg B)
      have hc := mul_nonneg h₁ (show 0 ≤ 2*B+1 by positivity)
      linarith only [ha,hb,hc]
    exact (mul_le_mul_of_nonneg_right hUC₀ hδ.le).trans hδε
  · rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
    change ‖deriv φ (v x) • gradS v x-deriv φ (f x) • gradS f x‖ ≤ ε
    rw [show deriv φ (v x) • gradS v x-deriv φ (f x) • gradS f x =
        (deriv φ (v x)-deriv φ (f x)) • gradS v x+
        deriv φ (f x) • (gradS v x-gradS f x) by module]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs]
    have hG₁ := mul_le_mul hC₁x hG (norm_nonneg _) (mul_nonneg h₁ hδ.le)
    have hG₂ := mul_le_mul (hD₀ (f x)) hGrad (norm_nonneg _) h₀
    unfold U at hδε
    nlinarith only [hG₁,hG₂,hδε,hδ.le,mul_nonneg h₂ (sq_nonneg B),mul_nonneg h₁ (show 0 ≤ 2*B+1 by positivity)]
  · rw [round_lap_chain hn hf hφ hx]
    let A := (deriv φ (v x)-deriv φ (f x))*lapS v x
    let D := deriv φ (f x)*(lapS v x-lapS f x)
    let E := (deriv (deriv φ) (v x)-deriv (deriv φ) (f x))*‖gradS v x‖^2
    let F := deriv (deriv φ) (f x)*(‖gradS v x‖^2-‖gradS f x‖^2)
    have he : deriv φ (v x)*lapS v x+deriv (deriv φ) (v x)*‖gradS v x‖^2-
          (deriv φ (f x)*lapS f x+deriv (deriv φ) (f x)*‖gradS f x‖^2) = A+D+(E+F) := by
      unfold A D E F
      ring
    rw [he]
    have ha : |A| ≤ (C₁*δ)*B := by unfold A; rw [abs_mul]; exact mul_le_mul hC₁x hL (abs_nonneg _) (by positivity)
    have hd : |D| ≤ C₀*δ := by unfold D; rw [abs_mul]; exact mul_le_mul (hD₀ (f x)) hLap (abs_nonneg _) h₀
    have hE : |E| ≤ (C₂*δ)*B^2 := by
      unfold E
      rw [abs_mul,abs_of_nonneg (sq_nonneg ‖gradS v x‖)]
      exact mul_le_mul hC₂x (pow_le_pow_left₀ (norm_nonneg _) hG 2) (sq_nonneg _) (by positivity)
    have hF : |F| ≤ C₁*((2*B+1)*δ) := by
      unfold F
      rw [abs_mul]
      exact mul_le_mul (hD₁ (f x)) hBalance (abs_nonneg _) h₁
    have hh := (abs_add_le _ _).trans ((add_le_add (abs_add_le A D) (abs_add_le E F)).trans
      (add_le_add (add_le_add ha hd) (add_le_add hE hF)))
    unfold U at hδε
    exact hh.trans (by nlinarith only [hδε,hδ.le])

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The exact cutoff of the actual physical moving scale, with its
integrable weak Laplacian and closed first derivative. -/
theorem CommonPhysicalSources.weak_profile (Q : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {t : ℝ} (ht : 0 < t) (htU : t ≤ Q.U)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    {D : ℝ} (hφD : ∀ y, |φ y| ≤ D) :
    let v := Q.scale t
    BoundedWeakRound (φ ∘ v) (fun y => deriv φ (v y) • gradS v y)
      (fun y => deriv φ (v y)*lapS v y+deriv (deriv φ) (v y)*‖gradS v y‖^2) D := by
  let v := Q.scale t
  obtain ⟨f,hf,hA⟩ := Q.smooth_approx hs ht htU (by norm_num : (0:ℝ) < 1)
  let S := Metric.sphere (0 : Amb n) (Real.sqrt n)
  obtain ⟨K,hK⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hf.continuous.continuousOn
  let R := max 0 K+1
  have hR : 0 ≤ R := by unfold R; positivity
  have hRbound (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : |v x| ≤ R := by
    have hv := abs_add_le (v x-f x) (f x)
    rw [sub_add_cancel] at hv
    have hxK : ‖f x‖ ≤ K := hK x (by simpa only [S,Metric.mem_sphere,dist_zero_right] using hx)
    unfold R
    linarith only [hv,(hA x hx).1,Real.norm_eq_abs _ ▸ hxK,le_max_right 0 K]
  let F := Real.sqrt (4608*R^2/t)
  let L := 4752*R/t
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  apply weak_profile_of_uniform_round_jets hn hφ hφC (B := F+L) (add_nonneg hF hL) hφD
  · intro x hx
    have hSpatial := Q.spatial hs ht htU hx
    have hR' := hRbound x hx
    have hV : v x ≤ R := (le_abs_self _).trans hR'
    have hLap : |lapS v x| ≤ L := by
      apply (le_div_iff₀ ht).mpr
      exact (mul_comm _ t) ▸ hSpatial.2.1.trans (mul_le_mul_of_nonneg_left hV (by norm_num))
    have hGrad : ‖gradS v x‖ ≤ F := by
      have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hR' 2) (by norm_num : (0:ℝ) ≤ 4608)
      rw [sq_abs] at hu
      have hv := hSpatial.1.trans hu
      have hV₂ : ‖gradS v x‖^2 ≤ 4608*R^2/t :=
        (le_div_iff₀ ht).mpr (by simpa only [mul_comm] using hv)
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hV₂
    exact ⟨hGrad.trans (le_add_of_nonneg_right hL),hLap.trans (le_add_of_nonneg_left hF)⟩
  · exact fun δ hδ => Q.smooth_approx hs ht htU hδ

end YauGap.Endpoint
