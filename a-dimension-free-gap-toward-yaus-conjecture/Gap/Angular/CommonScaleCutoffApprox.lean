module

public import Gap.Geometry.CommonScaleVolumeJet

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- The true cutoff of the common moving scale has smooth approximants on
every fixed positive time, with the same supremum bound, a fixed collar of
support, and the required dimension-free first derivative estimate. -/
theorem actual_common_scale_cutoff_uniform_approx
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c ci Ci C t : ℝ} (hc : 0 < c) (hci : c < ci) (hii : ci ≤ Ci) (hCi : Ci < C)
    (ht : 0 < t) (ht₁ : t ≤ 1) (htU : t ≤ Q.U)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ∀ a, |f a| ≤ 1)
    (hSupp : ∀ r ∉ Icc ci Ci, f r = 0)
    {B : ℝ} (hB : 0 ≤ B) (hDeriv : ∀ r, |deriv f r| ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x, ‖x‖ = Real.sqrt n →
        |χ x-commonScaleFactor Q f t x| ≤ δ ∧
        (x ∉ centralBand c C s Q.scale t → χ x = 0) ∧
        ‖gradS χ x‖ ≤ B*(68*C+1)/Real.sqrt t := by
  let e := min (min ((ci-c)/2) ((C-Ci)/2)) (min (Real.sqrt t) (δ/(B+1)))
  have he : 0 < e := lt_min (lt_min (by linarith only [hci]) (by linarith only [hCi]))
    (lt_min (Real.sqrt_pos.2 ht) (div_pos hδ (by positivity)))
  have he₁ : e ≤ (ci-c)/2 := (min_le_left _ _).trans (min_le_left _ _)
  have he₂ : e ≤ (C-Ci)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have he₃ : e ≤ Real.sqrt t := (min_le_right _ _).trans (min_le_left _ _)
  have he₄ : e ≤ δ/(B+1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨g,hg,hG⟩ := Q.smooth_approx hs ht htU (mul_pos hs he)
  let u x := g x/s
  let v := Q.scale t
  let χ := f ∘ u
  have hu : ContDiff ℝ ∞ u := hg.div_const _
  have hχ : ContDiff ℝ ∞ χ := hf.comp hu
  have hLip (a b : ℝ) : |f a-f b| ≤ B*|a-b| := by
    have hL := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := f) (fun r (_ : r ∈ (univ : Set ℝ)) ↦ hf.differentiable (by simp) r)
      (fun r _ ↦ by rw [Real.norm_eq_abs]; exact hDeriv r) convex_univ
      (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs] using hL
  refine ⟨χ,hχ,(fun x ↦ hF (u x)),?_⟩
  intro x hx
  have hPos : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hC : 0 ≤ C := (hc.trans hci).le.trans (hii.trans hCi.le)
  have hR : |u x-v x/s| ≤ e := by
    change |g x/s-v x/s| ≤ e
    rw [← sub_div,abs_div,abs_of_pos hs,div_le_iff₀ hs,abs_sub_comm,mul_comm]
    exact (hG x hx).1
  have hvS (hU : u x ∈ Icc ci Ci) : x ∈ centralBand c C s Q.scale t := by
    have hLo := (abs_le.mp hR).1
    have hHi := (abs_le.mp hR).2
    change c*s ≤ v x ∧ v x ≤ C*s
    exact ⟨(le_div_iff₀ hs).mp (by linarith only [hLo,hHi,he₁,hU.1,hci]),
      (div_le_iff₀ hs).mp (by linarith only [hLo,hHi,he₂,hU.2,hCi])⟩
  refine ⟨?_,fun hnS ↦ hSupp _ (fun hU ↦ hnS (hvS hU)),?_⟩
  · change |f (u x)-f (v x/s)| ≤ δ
    refine (hLip _ _).trans ((mul_le_mul_of_nonneg_left hR hB).trans ?_)
    have hh := (le_div_iff₀ (show 0 < B+1 by positivity)).mp he₄
    nlinarith only [hh,he.le]
  · rw [show χ = f ∘ u from rfl,round_gradient_chain (hu.differentiable (by simp)) (hf.differentiable (by simp)),
      norm_smul,Real.norm_eq_abs]
    by_cases hU : u x ∈ Icc ci Ci
    · have hvB : v x ≤ C*s := (hvS hU).2
      have hv₀ : 0 ≤ v x := (mul_nonneg hc.le hs.le).trans (hvS hU).1
      have hE : t*‖gradS v x‖^2 ≤ 4608*(v x)^2 := (Q.spatial hs ht htU hx).1
      have hE' : ‖gradS v x‖*Real.sqrt t ≤ 68*v x := by
        apply (sq_le_sq₀ (by positivity) (by positivity)).1
        rw [mul_pow,Real.sq_sqrt ht.le]
        nlinarith only [hE,sq_nonneg (v x)]
      have hD : ‖gradS g x-gradS v x‖ ≤ s*e := by rw [norm_sub_rev]; exact (hG x hx).2.1
      have hN : ‖gradS g x‖ ≤ ‖gradS v x‖+s*e := by
        calc
          _ = ‖gradS v x+(gradS g x-gradS v x)‖ := by rw [add_sub_cancel]
          _ ≤ ‖gradS v x‖+‖gradS g x-gradS v x‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_right hD _
      have huEq : u = s⁻¹ • g := funext fun x ↦ by change g x/s = s⁻¹*g x; ring
      have hGu : ‖gradS u x‖ ≤ (68*C+1)/Real.sqrt t := by
        apply (le_div_iff₀ hPos).mpr
        rw [huEq,gradS_smul _ hg,Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),mul_assoc]
        have hUp := mul_le_mul_of_nonneg_right hN hPos.le
        rw [add_mul] at hUp
        have he' : e*Real.sqrt t ≤ t := (mul_le_mul_of_nonneg_right he₃ hPos.le).trans_eq (Real.mul_self_sqrt ht.le)
        have hv' := mul_le_mul_of_nonneg_left hvB (by norm_num : (0:ℝ) ≤ 68)
        have hE'' := mul_le_mul_of_nonneg_left (he'.trans ht₁) hs.le
        have hTotal : ‖gradS g x‖*Real.sqrt t ≤ s*(68*C+1) := by
          linarith only [hUp,hE',hv',show s*(e*Real.sqrt t) ≤ s*1 from hE'']
        exact (mul_le_mul_of_nonneg_left hTotal (inv_nonneg.mpr hs.le)).trans_eq (inv_mul_cancel_left₀ hs.ne' _)
      exact (mul_le_mul (hDeriv _) hGu (norm_nonneg _) hB).trans_eq (by ring)
    · have hOut : ∀ᶠ r in 𝓝 (u x), r ∉ Icc ci Ci := isClosed_Icc.isOpen_compl.mem_nhds hU
      have he : f =ᶠ[𝓝 (u x)] fun _ ↦ (0:ℝ) := hOut.mono fun r hr ↦ hSupp r hr
      rw [he.deriv_eq,deriv_const,abs_zero,zero_mul]
      positivity

end YauGap.Geometry
