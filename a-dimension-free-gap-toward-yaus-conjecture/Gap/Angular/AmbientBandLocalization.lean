module

public import Gap.Angular.WeakRoundCurl
public import Gap.Recovery.RoundResolventCross
public import Mathlib.Geometry.Manifold.PartitionOfUnity

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Recovery

variable {n : ℕ}

/-- A smooth spherical cutoff supported on a strict inner band can be used
in ambient-supported weak tests with the same spherical first jet.
A second cutoff is identically one near the support of the new first one. -/
theorem ambient_localization_of_round_band {v χ₀ : Amb n → ℝ} (hv : Continuous v)
    {a₀ a₁ b₁ b₀ : ℝ} (ha : a₀ < a₁) (hb : b₁ < b₀)
    (hχ₀ : ContDiff ℝ ∞ χ₀)
    (hχ₀S : ∀ x, ‖x‖ = Real.sqrt n → x ∉ v ⁻¹' Icc a₁ b₁ → χ₀ x = 0) :
    ∃ χ ζ : Amb n → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ ζ ∧
      (∀ x, ‖x‖ = Real.sqrt n → χ x = χ₀ x) ∧
      (∀ x, ζ x ∈ Icc 0 1) ∧
      (∀ x ∉ v ⁻¹' Icc a₀ b₀, χ x = 0) ∧ (∀ x ∉ v ⁻¹' Icc a₀ b₀, ζ x = 0) ∧
      (∀ x, ζ x*χ x = χ x) ∧ (∀ x, χ x • gradS ζ x = 0) := by
  let a := (a₀+a₁)/2
  let b := (b₀+b₁)/2
  have haa : a₀ < a := by dsimp [a]; linarith only [ha]
  have haa' : a < a₁ := by dsimp [a]; linarith only [ha]
  have hbb : b < b₀ := by dsimp [b]; linarith only [hb]
  have hbb' : b₁ < b := by dsimp [b]; linarith only [hb]
  have hOpen : IsOpen (v ⁻¹' Ioo a b) := isOpen_Ioo.preimage hv
  have hClosed : IsClosed (v ⁻¹' Icc a₁ b₁) := isClosed_Icc.preimage hv
  have hSub : (v ⁻¹' Icc a₁ b₁) ⊆ v ⁻¹' Ioo a b := fun x hx ↦
    ⟨haa'.trans_le hx.1,hx.2.trans_lt hbb'⟩
  obtain ⟨f,hf,hFr,hFS,hFone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hOpen hClosed hSub
  have hOpen' : IsOpen (v ⁻¹' Ioo a₀ b₀) := isOpen_Ioo.preimage hv
  have hClosed' : IsClosed (v ⁻¹' Icc a b) := isClosed_Icc.preimage hv
  have hSub' : (v ⁻¹' Icc a b) ⊆ v ⁻¹' Ioo a₀ b₀ := fun x hx ↦
    ⟨haa.trans_le hx.1,hx.2.trans_lt hbb⟩
  obtain ⟨ζ,hζ,hζr,hζS,hζone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hOpen' hClosed' hSub'
  let χ x := f x*χ₀ x
  have hζr' (x : Amb n) : ζ x ∈ Icc 0 1 := hζr (mem_range_self x)
  have hχSupp (x : Amb n) (hx : χ x ≠ 0) : x ∈ v ⁻¹' Ioo a b := by
    rw [← hFS,Function.mem_support]
    exact fun hz ↦ hx (by change f x*χ₀ x = 0; rw [hz,zero_mul])
  have hχR (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : χ x = χ₀ x := by
    by_cases hMem : x ∈ v ⁻¹' Icc a₁ b₁
    · change f x*χ₀ x = χ₀ x
      rw [(hFone x).mp hMem,one_mul]
    · change f x*χ₀ x = χ₀ x
      rw [hχ₀S x hx hMem,mul_zero]
  refine ⟨χ,ζ,hf.mul hχ₀,hζ,hχR,hζr',?_,?_,?_,?_⟩
  · intro x hx
    by_contra hnχ
    exact hx (Ioo_subset_Icc_self (hSub' (Ioo_subset_Icc_self (hχSupp x hnχ))))
  · intro x hx
    by_contra hnζ
    have hM : x ∈ Function.support ζ := Function.mem_support.mpr hnζ
    rw [hζS] at hM
    exact hx (Ioo_subset_Icc_self hM)
  · intro x
    by_cases hχ : χ x = 0
    · rw [hχ,mul_zero]
    · rw [(hζone x).mp (Ioo_subset_Icc_self (hχSupp x hχ)),one_mul]
  · intro x
    by_cases hχ : χ x = 0
    · rw [hχ,zero_smul]
    · have he : ζ =ᶠ[𝓝 x] fun _ : Amb n ↦ (1:ℝ) :=
        (show ∀ᶠ y in 𝓝 x, y ∈ v ⁻¹' Ioo a b from hOpen.mem_nhds (hχSupp x hχ)).mono
          fun y hy ↦ (hζone y).mp (Ioo_subset_Icc_self hy)
      unfold gradS gradient
      rw [he.fderiv_eq (𝕜 := ℝ)]
      simp

/-- Ambient smooth rank-three tests that coincide on the round sphere
give the same distributional pairing with any completed tangent tensor. -/
theorem curlAgainstSmooth_congr_round (hn : 0 < n) {F G : Amb n → RankThree n}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (he : ∀ x, ‖x‖ = Real.sqrt n → F x = G x)
    (P : smoothTensorLTwoSpace n) :
    curlAgainstSmooth hn hF P = curlAgainstSmooth hn hG P := by
  have hclosed : IsClosed {Q : smoothTensorLTwoSpace n | curlAgainstSmooth hn hF Q = curlAgainstSmooth hn hG Q} :=
    isClosed_eq (curlAgainstSmooth hn hF).continuous (curlAgainstSmooth hn hG).continuous
  have hd : Set.range (smoothTensorLTwo n) ⊆
      {Q : smoothTensorLTwoSpace n | curlAgainstSmooth hn hF Q = curlAgainstSmooth hn hG Q} := by
    rintro _ ⟨W,rfl⟩
    change curlAgainstSmooth hn hF (smoothTensorLTwo n W) = curlAgainstSmooth hn hG (smoothTensorLTwo n W)
    rw [curlAgainstSmooth_eq,curlAgainstSmooth_eq]
    exact integral_congr_ae ((round_support n).mono fun x hx ↦ by dsimp only; rw [he x hx])
  exact closure_minimal hd hclosed (smoothTensorLTwo_dense n P)

end YauGap.Geometry
