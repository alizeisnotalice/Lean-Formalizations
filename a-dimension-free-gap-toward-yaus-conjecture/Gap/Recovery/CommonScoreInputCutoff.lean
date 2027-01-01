module

public import Gap.Recovery.DisplacementHeatChain
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.MovingCentralProfile

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Metric Geometry Moving Selection Endpoint Heat
open scoped ContDiff Topology

variable {n : ℕ}

theorem actual_common_smooth_log_approx {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {s : ℝ} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) {e : ℝ} (he : 0 < e) :
    ∃ g : Amb n → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, ‖x‖ = Real.sqrt n →
      |Real.log (Q.scale t x)-g x| ≤ e ∧ ‖gradS g x‖^2 ≤ 30000/t ∧ |lapS g x| ≤ 30000/t := by
  let S := sphere (0 : Amb n) (Real.sqrt n)
  have htU' : t ≤ Q.U := by linarith only [ht,htU]
  have hSp (x : Amb n) (hx : ‖x‖ = Real.sqrt n) := Q.spatial hs ht htU' hx
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Amb n)) (r := Real.sqrt n)).mpr (Real.sqrt_nonneg _)
  have hc : Continuous (Q.scale t) := (hSp x (mem_sphere_zero_iff_norm.mp hx)).2.2.1.continuous
  obtain ⟨x₀,hx₀,hMin⟩ := (isCompact_sphere (0 : Amb n) _).exists_isMinOn ⟨x,hx⟩ hc.continuousOn
  have hm : 0 < Q.scale t x₀ := (Q.temporal hs (mem_sphere_zero_iff_norm.mp hx₀) ht htU).1
  exact exists_smooth_log_approx hn ht hm (fun x hx => hMin (mem_sphere_zero_iff_norm.mpr hx))
    (fun y hy => (hSp y hy).1) (fun y hy => (hSp y hy).2.1)
    (fun d hd => Q.smooth_approx hs ht htU' hd) he

/-- The initial smooth bump has the exact plateau on the actual common
logarithmic band and a bounded round Laplacian on all of the sphere. -/
theorem common_score_input_cutoff {c C : ℝ} (hc : 0 < c) (hcc : c ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {n : ℕ} (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
      {s : ℝ} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
      (Q : CommonPhysicalSources hn p h s ι), 0 < s → ∀ {t : ℝ}, 0 < t → 2*t ≤ Q.U →
      ∃ f : Amb n → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, ‖x‖ = Real.sqrt n →
        (0 ≤ f x ∧ f x ≤ 1) ∧
        (x ∈ centralBand c C s Q.scale t → f x = 1) ∧
        (x ∉ centralBand (c/Real.exp 2) (C*Real.exp 2) s Q.scale t → f x = 0) ∧
        |lapS f x| ≤ D/t := by
  let a := Real.log c-1
  let b := Real.log c-1/2
  let d := Real.log C+1/2
  let e := Real.log C+1
  let ψ := movingCentralProfile a b d e
  have hab : a < b := by dsimp only [a,b]; linarith
  have hde : d < e := by dsimp only [d,e]; linarith
  have hψ : ContDiff ℝ ∞ ψ := movingCentralProfile_smooth _ _ _ _
  have hψs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_Icc (a := a) (b := e))
    (fun x hx => movingCentralProfile_zero hab hde (by
      change x ∉ Icc a e at hx
      rw [mem_Icc,not_and_or,not_le,not_le] at hx
      exact hx.imp le_of_lt le_of_lt))
  have hψ' := (contDiff_infty_iff_deriv.mp hψ).2
  have hψ'' := (contDiff_infty_iff_deriv.mp hψ').2
  obtain ⟨L,hL,hLd⟩ := exists_abs_bound_of_compact_support hψ'.continuous hψs.deriv
  obtain ⟨M,hM,hMd⟩ := exists_abs_bound_of_compact_support hψ''.continuous hψs.deriv.deriv
  let D := 30000*(L+M)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro n hn ρ A s p pair ι Q hs t ht hU
  obtain ⟨g,hg,hJet⟩ := actual_common_smooth_log_approx Q hs ht hU (by norm_num : (0:ℝ) < 1/4)
  let G := fun x => g x-Real.log s
  let f := ψ ∘ G
  have hG : ContDiff ℝ ∞ G := hg.sub contDiff_const
  have hGp : gradS G = gradS g := by
    have hConst : gradS (fun _ : Amb n => Real.log s) = 0 := by
      funext x
      simp [gradS,gradient]
    have he := gradS_add hg (contDiff_const (c := -Real.log s))
    have hCon' : gradS (fun _ : Amb n => -Real.log s) = 0 := by funext x; simp [gradS,gradient]
    rw [hCon',add_zero] at he
    have hEq : G = g + fun _ => -Real.log s := by funext y; change g y-Real.log s = g y+-Real.log s; ring
    exact hEq.symm ▸ he
  have hGL : lapS G = lapS g := by rw [lapS,lapS,hGp]
  refine ⟨f,hψ.comp hG,?_⟩
  intro x hx
  have hv := (Q.temporal hs hx ht hU).1
  have hC := hc.trans_le hcc
  have hGX : |Real.log (Q.scale t x / s)-G x| ≤ (1/4:ℝ) := by
    rw [Real.log_div hv.ne' hs.ne']
    simpa only [G,sub_sub_sub_cancel_right] using (hJet x hx).1
  have hBound := (abs_le.mp hGX)
  refine ⟨movingCentralProfile_bounds a b d e _,?_,?_,?_⟩
  · intro hxB
    apply movingCentralProfile_unit hab hde
    have hn₁ : c ≤ Q.scale t x/s := (le_div_iff₀ hs).2 hxB.1
    have hn₂ : Q.scale t x/s ≤ C := (div_le_iff₀ hs).2 hxB.2
    have hl := (Real.log_le_log_iff hc (div_pos hv hs)).2 hn₁
    have hh := (Real.log_le_log_iff (div_pos hv hs) hC).2 hn₂
    exact ⟨by dsimp only [b]; linarith only [hl,hBound.2],
      by dsimp only [d]; linarith only [hh,hBound.1]⟩
  · intro hxB
    apply movingCentralProfile_zero hab hde
    change ¬((c/Real.exp 2)*s ≤ Q.scale t x ∧ Q.scale t x ≤ (C*Real.exp 2)*s) at hxB
    rw [not_and_or,not_le,not_le] at hxB
    rcases hxB with hLow|hHigh
    · left
      have hl := (Real.log_lt_log_iff (div_pos hv hs) (div_pos hc (Real.exp_pos _))).2 ((div_lt_iff₀ hs).2 hLow)
      rw [Real.log_div hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hl
      dsimp only [a]
      linarith only [hl,hBound.1]
    · right
      have hu := (Real.log_lt_log_iff (mul_pos hC (Real.exp_pos _)) (div_pos hv hs)).2 ((lt_div_iff₀ hs).2 hHigh)
      rw [Real.log_mul hC.ne' (Real.exp_ne_zero _),Real.log_exp] at hu
      dsimp only [e]
      linarith only [hu,hBound.2]
  · rw [lapS_comp_real hn hψ hG hx,hGp,hGL]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖gradS g x‖)]
    have hR₁ := mul_le_mul (hMd (G x)) (hJet x hx).2.1 (sq_nonneg _) hM
    have hR₂ := mul_le_mul (hLd (G x)) (hJet x hx).2.2 (abs_nonneg _) hL
    exact (add_le_add hR₁ hR₂).trans_eq (by unfold D; ring)

end YauGap.Recovery
