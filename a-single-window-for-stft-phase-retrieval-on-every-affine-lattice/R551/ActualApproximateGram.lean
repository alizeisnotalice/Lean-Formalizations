module
public import R551.ActualBoxNeighborhood
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem sample_norm_error (h q x : E) (hx : ‖x‖≤1) :
    |‖⟪q,x⟫_ℂ‖-‖⟪h,x⟫_ℂ‖|≤‖q-h‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  rw [←inner_sub_left]
  calc
    _ ≤ ‖q-h‖*‖x‖ := norm_inner_le_norm _ _
    _ ≤ ‖q-h‖ := by simpa using mul_le_mul_of_nonneg_left hx (norm_nonneg (q-h))

theorem approximate_gram_retrieval (e : HilbertBasis ℕ ℂ E) (h : ℕ→E)
    (hc : ∀ m : ℕ, 0<m → ∃ N≥m, ∃ q : ℕ→E,
      gramValue e q m N (1/(N:ℝ))<1/(m:ℝ) ∧
      ∀ j<N, 2*‖q j-h j‖≤1/(N:ℝ)) :
    RetrievesPhase h := by
  have unit (x y : E) (hx : ‖x‖≤1) (hy : ‖y‖≤1)
      (hxy : ∀ j, ‖⟪h j,x⟫_ℂ‖=‖⟪h j,y⟫_ℂ‖) :
      ∃ c : ℂ, ‖c‖=1 ∧ x=c • y := by
    apply phase_of_coordinate_close e x y
    intro m hm
    obtain ⟨N,hN,q,hq,he⟩ := hc m hm
    let a (i : Fin m ⊕ Fin N) := ⟪gramFamily e q m N i,x⟫_ℂ
    let b (i : Fin m ⊕ Fin N) := ⟪gramFamily e q m N i,y⟫_ℂ
    have hτ : (0:ℝ)≤1/(N:ℝ) := by positivity
    have hab : GramAdmissible e q m N (1/(N:ℝ)) a b := by
      refine ⟨(gramFeasible_iff_signal _ _).mpr ⟨x,hx,fun _=>rfl⟩,
        (gramFeasible_iff_signal _ _).mpr ⟨y,hy,fun _=>rfl⟩,fun j=>?_⟩
      change |‖⟪q j,x⟫_ℂ‖-‖⟪q j,y⟫_ℂ‖|≤_
      have h1 := sample_norm_error (h j) (q j) x hx
      have h2 := sample_norm_error (h j) (q j) y hy
      rw [hxy j] at h1
      have h3 := he j j.isLt
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    obtain ⟨_,_,_,_,hmax⟩ := gramValue_attained e q m N hτ
    have hgap := (hmax a b hab).trans_lt hq
    obtain ⟨z,hz,hphase⟩ := phaseDistance_attained
      (coordinates (a ∘ Sum.inl)) (coordinates (b ∘ Sum.inl))
    refine ⟨z,hz,fun j hj=>?_⟩
    exact (PiLp.norm_apply_le
      (coordinates (a ∘ Sum.inl)-z • coordinates (b ∘ Sum.inl)) ⟨j,hj⟩).trans
        (hphase.symm.trans_le hgap.le)
  intro x y hxy
  let M : ℝ := max 1 (max ‖x‖ ‖y‖)
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  let r : ℂ := ((1/M:ℝ):ℂ)
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (one_div_ne_zero hM.ne')
  have hrn : ‖r‖=1/M := by
    dsimp [r]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hM)]
  have hscale (v : E) (hv : ‖v‖≤M) : ‖r • v‖≤1 := by
    rw [norm_smul,hrn,one_div_mul_eq_div]
    exact (div_le_iff₀ hM).mpr (by simpa using hv)
  obtain ⟨z,hz,hzy⟩ := unit (r • x) (r • y)
    (hscale x ((le_max_left _ _).trans (le_max_right _ _)))
    (hscale y ((le_max_right _ _).trans (le_max_right _ _)))
    (fun j=>by simp only [inner_smul_right,norm_mul,hxy])
  refine ⟨z,hz,?_⟩
  apply (smul_right_injective E hr)
  simpa [smul_comm z r y] using hzy

end R551
