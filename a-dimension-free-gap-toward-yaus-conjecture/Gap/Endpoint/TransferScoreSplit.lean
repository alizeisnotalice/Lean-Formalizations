module

public import Gap.Endpoint.TransferWedge
public import Gap.Core.Transfer.Vector

@[expose] public noncomputable section

namespace YauGap.Endpoint

open Filter MeasureTheory InnerProductSpace TensorProduct Geometry Heat Transfer
open scoped InnerProductSpace TensorProduct ContDiff

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_lineComplement_arbitrary_sq {e : H} (he : ‖e‖ = 1) (z : H) :
    ‖lineComplement e z‖^2 = ‖z‖^2 - ⟪e,z⟫_ℝ^2 := by
  rw [lineComplement_apply,norm_sub_sq_real,real_inner_smul_right,norm_smul,he,
    Real.norm_eq_abs,mul_one,sq_abs,show ⟪z,e⟫_ℝ = ⟪e,z⟫_ℝ from real_inner_comm _ _]
  ring

theorem bivector_add_second (x y z : H) : bivector x (y+z) = bivector x y+bivector x z := by
  simp only [bivector,tmul_add,add_tmul,smul_sub,smul_add]
  abel

variable {n : ℕ} {A : Amb n → End n} {ρ : Amb n → ℝ}

abbrev RoundBivector (n : ℕ) := Amb n ⊗[ℝ] Amb n

/-- The quadratic form obtained by averaging the complement of the
sampled normal line in ambient bivector coordinates. -/
def roundBivectorStressQuad (n : ℕ) (A : Amb n → End n) (x : Amb n) (z : RoundBivector n) : ℝ :=
  ‖z‖^2 - ⟪lineTensor z,
    bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • x) (complement A x)⟫_ℝ

theorem continuous_roundBivectorStressQuad (hA : Continuous A) {V : Amb n → RoundBivector n}
    (hV : Continuous V) :
    Continuous (fun x => roundBivectorStressQuad n A x (V x)) := by
  have hLine : Continuous (fun x => lineTensor (V x)) :=
    ((TensorProduct.mkL ℝ (RoundBivector n) (RoundBivector n)).continuous.comp hV).clm_apply hV
  have hr : Continuous (fun x : Amb n => (Real.sqrt (n : ℝ))⁻¹ • x) :=
    continuous_id.const_smul ((Real.sqrt (n : ℝ))⁻¹ : ℝ)
  have hB : Continuous (fun x =>
      bivectorTensor (Heat.basis n) ((Real.sqrt (n : ℝ))⁻¹ • x) (complement A x)) :=
    continuous_bivectorTensor (Heat.basis n) hr (continuous_complement hA)
  exact (hV.norm.pow 2).sub (hLine.inner hB)

theorem roundBivectorStressQuad_eq_normal_sum (hn : 0 < n) {x : Amb n} (hx : ‖x‖ = Real.sqrt n)
    {ι : Type*} [Fintype ι] (p : ι → ℝ) (ν : ι → Amb n)
    (hν : ∀ i, ‖ν i‖ = 1 ∧ ⟪x,ν i⟫_ℝ = 0) (hp : (∑ i, p i) = 1)
    (hB : (∑ i, p i • rankOne ℝ (ν i) (ν i)) = complement A x)
    (z : RoundBivector n) :
    roundBivectorStressQuad n A x z =
      ∑ i, p i * ‖lineComplement (sphereBivector n x (ν i)) z‖^2 := by
  unfold roundBivectorStressQuad
  rw [bivectorTensor_of_normalLaw _ _ _ p ν hB]
  simp only [lineMoment, inner_sum]
  simp_rw [fun i => norm_lineComplement_arbitrary_sq (norm_sphereBivector hn hx (hν i).1 (hν i).2),
    mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ⟪lineTensor z, p i • lineTensor (sphereBivector n x (ν i))⟫_ℝ =
    p i * ⟪sphereBivector n x (ν i),z⟫_ℝ^2
  rw [real_inner_smul_right (lineTensor z) (lineTensor (sphereBivector n x (ν i))) (p i),
    lineTensor,lineTensor,TensorProduct.inner_tmul,
    show ⟪z,sphereBivector n x (ν i)⟫_ℝ = ⟪sphereBivector n x (ν i),z⟫_ℝ from
      real_inner_comm (sphereBivector n x (ν i)) z]
  ring

/-- The actual transported trace and its bivector projection agree on
the tangential image of (Λ). -/
theorem roundBivectorStressQuad_at_tangent (hn : 0 < n) (h : SmoothPair ρ A)
    {x a : Amb n} (hx : ‖x‖ = Real.sqrt n) (ha : ⟪a,x⟫_ℝ = 0) :
    roundBivectorStressQuad n A x (sphereBivector n x a) = ⟪A x a,a⟫_ℝ := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let ξ : {x : Amb n // ‖x‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨hP,hMass,hν,hB⟩ := hN ξ
  have hν' (i : Fin (n+2)) : ‖ν ξ i‖ = 1 ∧ ⟪x,ν ξ i⟫_ℝ = 0 := hν i
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p ξ) (ν ξ) hν' hMass hB]
  have hu (i : Fin (n+2)) :
      ‖lineComplement (sphereBivector n x (ν ξ i)) (sphereBivector n x a)‖^2 =
        ‖bivector (sphereBivector n x a) (sphereBivector n x (ν ξ i))‖^2 := by
    rw [norm_lineComplement_arbitrary_sq (norm_sphereBivector hn hx (hν' i).1 (hν' i).2),
      bivector_norm_sq_gram, norm_sphereBivector hn hx (hν' i).1 (hν' i).2,one_pow,mul_one,
      show ⟪sphereBivector n x (ν ξ i),sphereBivector n x a⟫_ℝ =
        ⟪sphereBivector n x a,sphereBivector n x (ν ξ i)⟫_ℝ from
          real_inner_comm (sphereBivector n x a) (sphereBivector n x (ν ξ i))]
  simp_rw [hu]
  rw [sphere_normal_wedge_sum_eq_projection hn hx ha (p ξ) (ν ξ)
    (fun i => ⟨(hν' i).1,(real_inner_comm _ _).trans (hν' i).2⟩),hMass,hB,one_smul]
  rw [complement,sub_sub_cancel]

theorem roundBivectorStressQuad_nonneg_le_norm (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (z : RoundBivector n) :
    0 ≤ roundBivectorStressQuad n A x z ∧ roundBivectorStressQuad n A x z ≤ ‖z‖^2 := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let ξ : {x : Amb n // ‖x‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨hP,hMass,hν,hB⟩ := hN ξ
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p ξ) (ν ξ) hν hMass hB]
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (sq_nonneg _), ?_⟩
  calc
    _ ≤ ∑ i, p ξ i * ‖z‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_lineComplement_arbitrary_sq (norm_sphereBivector hn hx (hν i).1 (hν i).2)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (hP i)
    _ = _ := by rw [← Finset.sum_mul,hMass,one_mul]

theorem roundBivectorStressQuad_split (hn : 0 < n) (h : SmoothPair ρ A)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (V S : RoundBivector n) :
    roundBivectorStressQuad n A x (V+S) ≤ 2*(‖V‖^2 + roundBivectorStressQuad n A x S) := by
  obtain ⟨p,ν,_,hN⟩ := smoothPair_normal_sampling hn h
  let ξ : {x : Amb n // ‖x‖ = Real.sqrt n} := ⟨x,hx⟩
  obtain ⟨hP,hMass,hν,hB⟩ := hN ξ
  have hEq (z : RoundBivector n) := roundBivectorStressQuad_eq_normal_sum hn hx (p ξ) (ν ξ) hν hMass hB z
  have hInner :
      roundBivectorStressQuad n A x (V+S) ≤
        2*(roundBivectorStressQuad n A x V + roundBivectorStressQuad n A x S) := by
    simp_rw [hEq,map_add]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let P := lineComplement (sphereBivector n x (ν ξ i))
    have hT := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (P V) (P S)) 2
    have hh : ‖P V + P S‖^2 ≤ 2*(‖P V‖^2 + ‖P S‖^2) := by
      nlinarith only [hT,sq_nonneg (‖P V‖ - ‖P S‖)]
    exact (mul_le_mul_of_nonneg_left hh (hP i)).trans_eq (by unfold P; ring)
  exact hInner.trans (mul_le_mul_of_nonneg_left
    (add_le_add (roundBivectorStressQuad_nonneg_le_norm hn h hx V).2 le_rfl) (by norm_num))

/-- The score and transported components are separated inside the two
physical (M:23) integrals. The transported terms are ready for the
same marker multiplier on the same field. -/
theorem exterior_transfer_trace_wedge_split (hn : 0 < n) (h : SmoothPair ρ A)
    {s : ℝ} (hs : 0 ≤ s) {F L : Amb n → ℝ} (hF : ContDiff ℝ ∞ F) (hL : ContDiff ℝ ∞ L)
    {V S : Amb n → RoundBivector n} (hV : Continuous V) (hS : Continuous S)
    (hSum : ∀ x, ‖x‖ = Real.sqrt n → sphereBivector n x (gradS L x) = V x + S x) :
    (∫ x, F x^2 * e A L x ∂weighted ρ) +
      s*(∫ x, ‖bivector (gradS F x) (gradS L x)‖^2 ∂round n) ≤
    2*((∫ x, F x^2*‖V x‖^2 ∂weighted ρ) +
      s*(∫ x, ‖gradS F x‖^2*‖V x‖^2 ∂round n) +
      (∫ x, F x^2*roundBivectorStressQuad n A x (S x) ∂weighted ρ) +
      s*(∫ x, ‖bivector (sphereBivector n x (gradS F x)) (S x)‖^2 ∂round n)) := by
  let E := fun x => e A L x
  let G := fun x => ‖bivector (gradS F x) (gradS L x)‖^2
  let D := fun x => ‖gradS F x‖^2*‖V x‖^2
  let B := fun x => ‖bivector (sphereBivector n x (gradS F x)) (S x)‖^2
  let R := fun x => roundBivectorStressQuad n A x (S x)
  let W := fun x => ‖V x‖^2
  let τ := weighted ρ
  have hD : Continuous D := ((contDiff_gradS hF).continuous.norm.pow 2).mul (hV.norm.pow 2)
  have hW : Continuous W := hV.norm.pow 2
  have hR : Continuous R := continuous_roundBivectorStressQuad h.2.1.continuous hS
  have hE : Continuous E := (h.2.1.continuous.clm_apply (contDiff_gradS hL).continuous).inner
    (contDiff_gradS hL).continuous
  have hG : Continuous G :=
    (continuous_bivector (contDiff_gradS hF).continuous (contDiff_gradS hL).continuous).norm.pow 2
  have hB : Continuous B :=
    (continuous_bivector (sphereBivector_continuous continuous_id (contDiff_gradS hF).continuous)
      hS).norm.pow 2
  let hRound := isotropic_round_stress hn
  let hτ := h.2.2.1
  have hFP := hF.continuous.pow 2
  have hWi : Integrable (fun x => F x^2*W x) τ := hτ.integrable (hFP.mul hW)
  have hRi : Integrable (fun x => F x^2*R x) τ := hτ.integrable (hFP.mul hR)
  have hTrace := integral_mono_ae (hτ.integrable (hFP.mul hE))
    ((hWi.add hRi).const_mul 2) (by
      filter_upwards [hτ.2.1] with x hx
      have hTan : ⟪gradS L x,x⟫_ℝ = 0 := proj_tangent hn hx _
      have hForm : E x = roundBivectorStressQuad n A x (V x+S x) := by
        rw [← hSum x hx,roundBivectorStressQuad_at_tangent hn h hx hTan]
        rfl
      have h' := mul_le_mul_of_nonneg_left (roundBivectorStressQuad_split hn h hx (V x) (S x))
        (sq_nonneg (F x))
      change F x^2*E x ≤ 2*(F x^2*W x+F x^2*R x)
      rw [hForm]
      exact h'.trans_eq (by unfold W R; ring))
  change (∫ x, F x^2*E x ∂τ) ≤ ∫ x, 2*(F x^2*W x+F x^2*R x) ∂τ at hTrace
  rw [integral_const_mul,integral_add hWi hRi] at hTrace
  have hWedge := integral_mono_ae (hRound.integrable hG)
    (((hRound.integrable hD).add (hRound.integrable hB)).const_mul 2) (by
      filter_upwards [round_support n] with x hx
      let a := sphereBivector n x (gradS F x)
      have hFa : ⟪gradS F x,x⟫_ℝ = 0 := proj_tangent hn hx _
      have hLa : ⟪gradS L x,x⟫_ℝ = 0 := proj_tangent hn hx _
      change G x ≤ 2*(D x+B x)
      unfold G
      rw [← sphereBivector_wedge_norm_sq hn hx hFa hLa,hSum x hx,bivector_add_second]
      change ‖bivector a (V x)+bivector a (S x)‖^2 ≤ _
      have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (bivector a (V x))
        (bivector a (S x))) 2
      have hp : ‖bivector a (V x)‖^2 ≤ D x := by
        rw [bivector_norm_sq_gram,show ‖a‖^2 = ‖gradS F x‖^2 from sphereBivector_norm_sq_tangent hn hx hFa]
        exact sub_le_self _ (sq_nonneg _)
      have hBv : ‖bivector a (S x)‖^2 = B x := rfl
      nlinarith only [ht,hp,hBv,sq_nonneg (‖bivector a (V x)‖-‖bivector a (S x)‖)])
  change (∫ x, G x ∂round n) ≤ ∫ x, 2*(D x+B x) ∂round n at hWedge
  rw [integral_const_mul,integral_add (hRound.integrable hD) (hRound.integrable hB)] at hWedge
  exact (add_le_add hTrace (mul_le_mul_of_nonneg_left hWedge hs)).trans_eq (by ring)

end YauGap.Endpoint
