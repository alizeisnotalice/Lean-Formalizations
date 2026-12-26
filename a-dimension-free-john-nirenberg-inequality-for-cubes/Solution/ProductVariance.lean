module

public import Mathlib

/-!
# Weighted variance on arbitrary independent products

The one-coordinate calculations adapt the finite projection argument in
PaperV2.ProductVarianceBase and PaperV2.ProductVariance. A finite set of
coordinates only needs to support an approximation of the sum. The functions
themselves can still depend on the entire product.
-/

@[expose] public section
noncomputable section
namespace Q19.Product
open MeasureTheory Set Filter Function Real
open scoped Classical ENNReal NNReal symmDiff
universe u v w
variable {ι : Type w} {Ω : ι → Type u} [∀ i, MeasurableSpace (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
abbrev X := ∀ i, Ω i
abbrev P := Measure.infinitePi μ

/-- Resampling a coordinate preserves the law of every measurable cylinder. -/
theorem replace_preserving (i : ι) :
    MeasurePreserving (fun a : X (Ω:=Ω) × Ω i => update a.1 i a.2)
      ((P μ).prod (μ i)) (P μ) := by
  refine ⟨measurable_update', ?_⟩
  apply Measure.eq_infinitePi (μ := μ)
  intro s T hT
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi s.countable_toSet hT)]
  by_cases hi : i ∈ s
  · have hrect : (fun a : X (Ω:=Ω) × Ω i => update a.1 i a.2) ⁻¹' Set.pi s T =
        (Set.pi (s.erase i) T) ×ˢ T i := by
      ext a
      constructor
      · intro h
        refine ⟨?_, by simpa using h i hi⟩
        intro j hj
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        simpa [update_of_ne hne] using h j hj
      · intro h j hj
        by_cases e : j = i
        · subst j
          simpa using h.2
        · simpa [update_of_ne e] using h.1 j (Finset.mem_erase.mpr ⟨e,hj⟩)
    rw [hrect, Measure.prod_prod, P, Measure.infinitePi_pi μ (s := s.erase i) (t := T)
      (fun j hj => hT j (Finset.mem_of_mem_erase hj)), Finset.prod_erase_mul _ _ hi]
  · have hrect : (fun a : X (Ω:=Ω) × Ω i => update a.1 i a.2) ⁻¹' Set.pi s T =
        (Set.pi s T) ×ˢ univ := by
      ext a
      constructor
      · intro h
        refine ⟨?_, mem_univ _⟩
        intro j hj
        have e : j ≠ i := by rintro rfl; exact hi hj
        simpa [update_of_ne e] using h j hj
      · intro h j hj
        have e : j ≠ i := by rintro rfl; exact hi hj
        simpa [update_of_ne e] using h.1 j hj
    rw [hrect, Measure.prod_prod, measure_univ, mul_one, P, Measure.infinitePi_pi μ hT]

def smooth (i : ι) (F : X (Ω:=Ω)→ ℝ) (x : X (Ω:=Ω)) :=
  ∫ a, F (update x i a) ∂μ i

def Var (F : X (Ω:=Ω)→ ℝ) := (∫ x,F x^2 ∂P μ)-(∫ x,F x ∂P μ)^2
def part (i : ι) (F : X (Ω:=Ω)→ ℝ) := ∫ x,(F x-smooth μ i F x)^2 ∂P μ

private theorem replacement_integral (i : ι) {F : X (Ω:=Ω)→ ℝ}
    (hf : Integrable F (P μ)) :
    (∫ x,∫ a,F (update x i a) ∂μ i ∂P μ) = ∫ x,F x ∂P μ := by
  have h := replace_preserving μ i
  calc
    _ = ∫ z,F (update z.1 i z.2) ∂(P μ).prod (μ i) :=
      (integral_prod _ (h.integrable_comp_of_integrable hf)).symm
    _ = _ := by
      have hm : AEStronglyMeasurable F (Measure.map (fun z : X (Ω:=Ω) × Ω i => update z.1 i z.2) ((P μ).prod (μ i))) := by
        rw [h.map_eq]; exact hf.aestronglyMeasurable
      have hi := integral_map h.measurable.aemeasurable hm
      rw [h.map_eq] at hi
      exact hi.symm

theorem smooth_integral (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : Integrable F (P μ)) :
    (∫ x,smooth μ i F x ∂P μ) = ∫ x,F x ∂P μ :=
  replacement_integral μ i hf

theorem smooth_same (i : ι) (F : X (Ω:=Ω)→ ℝ) (x : X (Ω:=Ω)) (a : Ω i) :
    smooth μ i F (update x i a) = smooth μ i F x := by
  simp [smooth,update_idem]

theorem smooth_meas (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : AEStronglyMeasurable F (P μ)) :
    AEStronglyMeasurable (smooth μ i F) (P μ) :=
  (hf.comp_measurePreserving (replace_preserving μ i)).integral_prod_right'

theorem smooth_congr (i : ι) {F G : X (Ω:=Ω)→ ℝ} (h : F=ᵐ[P μ] G) :
    smooth μ i F=ᵐ[P μ] smooth μ i G := by
  have he := (replace_preserving μ i).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact integral_congr_ae hx

theorem smooth_L2 (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    MemLp (smooth μ i F) 2 (P μ) := by
  have hrep := hf.comp_measurePreserving (replace_preserving μ i)
  have hsq := hrep.integrable_sq
  have hI : Integrable (fun x => ∫ a,(F (update x i a))^2 ∂μ i) (P μ) :=
    hsq.integral_prod_left
  apply (memLp_two_iff_integrable_sq (smooth_meas μ i hf.aestronglyMeasurable)).mpr
  refine hI.mono' ((smooth_meas μ i hf.aestronglyMeasurable).pow 2) ?_
  filter_upwards [hsq.prod_right_ae,hrep.aestronglyMeasurable.prodMk_left] with x hx hm
  have hx' : MemLp (fun a=>F (update x i a)) 2 (μ i) := (memLp_two_iff_integrable_sq hm).mpr hx
  have hv := ProbabilityTheory.variance_nonneg (X:=fun a=>F (update x i a)) (μ:=μ i)
  rw [ProbabilityTheory.variance_eq_sub hx'] at hv
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp hv

theorem smooth_contract (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    (∫ x,smooth μ i F x ^2 ∂P μ) ≤ ∫ x,F x^2∂P μ := by
  have hrep := hf.comp_measurePreserving (replace_preserving μ i)
  have hsq := hrep.integrable_sq
  rw [←replacement_integral μ i hf.integrable_sq]
  apply integral_mono_ae (smooth_L2 μ i hf).integrable_sq hsq.integral_prod_left
  filter_upwards [hsq.prod_right_ae,hrep.aestronglyMeasurable.prodMk_left] with x hx hm
  have hv := ProbabilityTheory.variance_nonneg (X:=fun a=>F (update x i a)) (μ:=μ i)
  have hx' : MemLp (fun a=>F (update x i a)) 2 (μ i) := (memLp_two_iff_integrable_sq hm).mpr hx
  rw [ProbabilityTheory.variance_eq_sub hx'] at hv
  exact sub_nonneg.mp hv

theorem smooth_sub (i : ι) {F G : X (Ω:=Ω)→ ℝ} (hF : MemLp F 2 (P μ)) (hG : MemLp G 2 (P μ)) :
    smooth μ i (fun x=>F x-G x)=ᵐ[P μ] fun x=>smooth μ i F x-smooth μ i G x := by
  have hi := ((replace_preserving μ i).integrable_comp_of_integrable (hF.integrable (by norm_num))).prod_right_ae
  have hj := ((replace_preserving μ i).integrable_comp_of_integrable (hG.integrable (by norm_num))).prod_right_ae
  filter_upwards [hi,hj] with x hx hy
  exact integral_sub hx hy

theorem smooth_sum {J : Type*} [Fintype J] (i : ι)
    (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j, MemLp (F j) 2 (P μ)) :
    smooth μ i (fun x=>∑ j,F j x)=ᵐ[P μ] fun x=>∑ j,smooth μ i (F j) x := by
  have hh (j : J) := ((replace_preserving μ i).integrable_comp_of_integrable ((hF j).integrable (by norm_num))).prod_right_ae
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact integral_finsetSum Finset.univ (fun j _=>hx j)

theorem smooth_comm {i j : ι} (hij : i≠j) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    smooth μ i (smooth μ j F)=ᵐ[P μ] smooth μ j (smooth μ i F) := by
  have h := (replace_preserving μ j).comp
    (((replace_preserving μ i).prod (MeasurePreserving.id (μ j))).comp
      (measurePreserving_prodAssoc (P μ) (μ i) (μ j)).symm)
  -- Every x-fiber of the two-coordinate replacement is integrable a.e.
  have hh : Integrable (fun z : X (Ω:=Ω) × (Ω i × Ω j) =>
      F (update (update z.1 i z.2.1) j z.2.2)) ((P μ).prod ((μ i).prod (μ j))) :=
    h.integrable_comp_of_integrable (hf.integrable (by norm_num))
  filter_upwards [hh.prod_right_ae] with x hx
  have he : (∫ a, ∫ b,F (update (update x i a) j b) ∂μ j ∂μ i) =
      ∫ b,∫ a,F (update (update x i a) j b) ∂μ i ∂μ j :=
    (integral_prod _ hx).symm.trans (integral_prod_symm _ hx)
  simpa [smooth,update_comm hij] using he

/-- The product projection is orthogonal to its residual, via genuine product
Fubini and the invariance of the averaged function in coordinate i. -/
theorem smooth_cross (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    (∫ x,F x*smooth μ i F x ∂P μ) = ∫ x,(smooth μ i F x)^2∂P μ := by
  have hs := smooth_L2 μ i hf
  have hi : Integrable (fun x=>F x*smooth μ i F x) (P μ) :=
    hf.integrable_mul hs
  rw [←replacement_integral μ i hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ a,F (update x i a)*smooth μ i F (update x i a) ∂μ i)=(smooth μ i F x)^2
  simp_rw [smooth_same]
  rw [integral_mul_const]
  exact (pow_two _).symm

set_option maxHeartbeats 1500000 in
theorem variance_split (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    Var μ F = Var μ (smooth μ i F)+part μ i F := by
  have hs := smooth_L2 μ i hf
  have hI : Integrable (fun x=>F x*smooth μ i F x) (P μ) := hf.integrable_mul hs
  have he : part μ i F =
      (∫ x,F x^2∂P μ)-2*(∫ x,F x*smooth μ i F x∂P μ)+(∫ x,smooth μ i F x^2∂P μ) := by
    unfold part
    have h1 : Integrable (fun x=>F x^2) (P μ) := hf.integrable_sq
    have h2 : Integrable (fun x=>2*(F x*smooth μ i F x)) (P μ) := hI.const_mul 2
    have h3 : Integrable (fun x=>(smooth μ i F x)^2) (P μ) := hs.integrable_sq
    have h12 : Integrable (fun x=>F x^2-2*(F x*smooth μ i F x)) (P μ) := h1.sub h2
    calc
      _ = ∫ x,F x^2-2*(F x*smooth μ i F x)+smooth μ i F x^2∂P μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun _=>by ring)
      _ = (∫ x,F x^2-2*(F x*smooth μ i F x)∂P μ)+(∫ x,smooth μ i F x^2∂P μ) :=
        integral_add h12 h3
      _ = _ := by rw [integral_sub h1 h2,integral_const_mul]
  rw [he,smooth_cross μ i hf,Var,Var,smooth_integral μ i (hf.integrable (by norm_num))]
  ring

theorem part_contract {i j : ι} (hij : i≠j) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    part μ j (smooth μ i F)≤part μ j F := by
  have h := smooth_contract μ i (hf.sub (smooth_L2 μ j hf))
  unfold part
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [smooth_sub μ i hf (smooth_L2 μ j hf),smooth_comm μ hij hf] with x hx hy
  change (smooth μ i F x-smooth μ j (smooth μ i F) x)^2 =
    (smooth μ i (fun x=>F x-smooth μ j F x) x)^2
  rw [hx,hy]

/-- Literal expected one-coordinate variance. The duplicated coordinate in the
outer product average integrates a constant in that coordinate. -/
theorem part_eq_conditional (i : ι) {F : X (Ω:=Ω)→ ℝ} (hf : MemLp F 2 (P μ)) :
    part μ i F =
      ∫ x, ∫ a,(F (update x i a)-smooth μ i F x)^2 ∂μ i ∂P μ := by
  unfold part
  have hi : Integrable (fun x=>(F x-smooth μ i F x)^2) (P μ) := (hf.sub (smooth_L2 μ i hf)).integrable_sq
  rw [←replacement_integral μ i hi]
  simp_rw [smooth_same]

variable {J : Type v} [Fintype J] {K : ℝ} {w : J→ ℝ} {W : J→ ι→ ℝ}

private theorem weighted_square (hw : ∀ j,1≤w j) (hs : ∑ j,1/w j≤K) (v : J→ ℝ) :
    (∑ j,v j)^2≤K*∑ j,w j*(v j)^2 := by
  have hp (j : J) : 0<w j := zero_lt_one.trans_le (hw j)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j=>(sqrt (w j))⁻¹) (fun j=>sqrt (w j)*v j)
  have he (j : J) : (sqrt (w j))⁻¹*(sqrt (w j)*v j)=v j :=
    inv_mul_cancel_left₀ (sqrt_pos_of_pos (hp j)).ne' _
  simp only [he,inv_pow,mul_pow,sq_sqrt (hp _).le] at h
  simp only [one_div] at hs
  exact h.trans (mul_le_mul_of_nonneg_right hs (Finset.sum_nonneg
    fun j _=>mul_nonneg (hp _).le (sq_nonneg _)))

private theorem var_congr {F G : X (Ω:=Ω)→ ℝ} (h : F=ᵐ[P μ] G) :
    Var μ F=Var μ G := by
  unfold Var
  have h' : (fun x=>F x^2)=ᵐ[P μ] (fun x=>G x^2) := by
    filter_upwards [h] with x hx
    rw [hx]
  rw [integral_congr_ae h,integral_congr_ae h']

private theorem var_const (a : ℝ) : Var μ (fun _=>a)=0 := by
  simp [Var]

private theorem weighted_part (hw : ∀ j,1≤w j) (hs : ∑ j,1/w j≤K)
    (i : ι) (F : J→ X (Ω:=Ω)→ ℝ) (hF : ∀ j,MemLp (F j) 2 (P μ)) :
    part μ i (fun x=>∑ j,F j x)≤K*∑ j,w j*part μ i (F j) := by
  let D (j : J) := fun x=>F j x-smooth μ i (F j) x
  have hD (j : J) : MemLp (D j) 2 (P μ) := (hF j).sub (smooth_L2 μ i (hF j))
  have hS : MemLp (fun x=>∑ j,F j x) 2 (P μ) :=
    memLp_finsetSum Finset.univ (fun j _=>hF j)
  have hI : Integrable (fun x=>((∑ j,F j x)-smooth μ i (fun x=>∑ j,F j x) x)^2) (P μ) :=
    (hS.sub (smooth_L2 μ i hS)).integrable_sq
  have hI' : Integrable (fun x=>K*∑ j,w j*(D j x)^2) (P μ) :=
    (integrable_finsetSum Finset.univ (fun j _=>(hD j).integrable_sq.const_mul (w j))).const_mul K
  have hh := integral_mono_ae hI hI' (by
    filter_upwards [smooth_sum μ i F hF] with x hx
    rw [hx,←Finset.sum_sub_distrib]
    exact weighted_square hw hs (fun j=>D j x))
  unfold part
  rw [integral_const_mul,integral_finsetSum Finset.univ (fun j _=>(hD j).integrable_sq.const_mul (w j))] at hh
  simpa only [D,integral_const_mul] using hh

private theorem part_budget (hw : ∀ j i,1≤W j i) (s : Finset ι) (i : ι)
    (hi : i∉s) (F : X (Ω:=Ω)→ ℝ) (hF : MemLp F 2 (P μ)) (j : J) :
    Var μ (smooth μ i F) +
      (∑ k∈s,(W j k-1)*part μ k (smooth μ i F)) + W j i*part μ i F ≤
      Var μ F+∑ k∈insert i s,(W j k-1)*part μ k F := by
  have h := Finset.sum_le_sum (s:=s) (fun k hk=>
    mul_le_mul_of_nonneg_left (part_contract μ (show i≠k from fun e=>hi (e.symm▸hk)) hF)
      (sub_nonneg.mpr (hw j k)))
  rw [Finset.sum_insert hi,variance_split μ i hF]
  linear_combination h


/-- No approximation of the individual summands is needed. -/
def Uses (s : Finset ι) (g : X (Ω:=Ω) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → g x = g y

private lemma remove {s : Finset ι} {i : ι} {g : X (Ω:=Ω) → ℝ}
    (h : Uses (insert i s) g) : Uses s (smooth μ i g) := by
  intro x y hx
  unfold smooth
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  apply h
  intro k hk
  by_cases he : k = i
  · subst k; simp
  rw [update_of_ne he, update_of_ne he]
  exact hx k ((Finset.mem_insert.mp hk).resolve_left he)

private lemma var_nonneg {f : X (Ω:=Ω) → ℝ} (hf : MemLp f 2 (P μ)) : 0 ≤ Var μ f := by
  have hv := ProbabilityTheory.variance_nonneg f (P μ)
  rw [ProbabilityTheory.variance_eq_sub hf] at hv
  exact hv

private lemma part_nonneg (i : ι) (f : X (Ω:=Ω) → ℝ) : 0 ≤ part μ i f :=
  integral_nonneg fun _ => sq_nonneg _

/-- A finite sequence of projections leaves only the squared approximation error. -/
theorem cylinder_estimate (hK : 0 ≤ K) (hw : ∀ j i, 1 ≤ W j i)
    (hs : ∀ i, ∑ j, 1/W j i ≤ K)
    (s : Finset ι) (F : J → X (Ω:=Ω) → ℝ) (hF : ∀ j, MemLp (F j) 2 (P μ))
    (g : X (Ω:=Ω) → ℝ) (hg : MemLp g 2 (P μ)) (hu : Uses s g) :
    Var μ (fun x => ∑ j, F j x) ≤
      K * (∑ j, (Var μ (F j) + ∑ i ∈ s, (W j i - 1) * part μ i (F j))) +
        ∫ x, ((∑ j, F j x) - g x)^2 ∂P μ := by
  induction s using Finset.induction_on generalizing F g with
  | empty =>
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (P μ)
    have he : g = fun _ => g x := funext fun y => hu y x (by simp)
    let S := fun y => ∑ j, F j y
    have hS : MemLp S 2 (P μ) := memLp_finsetSum Finset.univ (fun j _ => hF j)
    have hv : Var μ S ≤ ∫ y, (S y - g y)^2 ∂P μ := by
      have h := ProbabilityTheory.variance_sub_const hS.aestronglyMeasurable (g x)
      have hm : MemLp (fun y => S y - g x) 2 (P μ) := hS.sub (memLp_const (g x))
      rw [ProbabilityTheory.variance_eq_sub hm,
        ProbabilityTheory.variance_eq_sub hS] at h
      rw [he]
      exact h.ge.trans (sub_le_self _ (sq_nonneg _))
    simp only [Finset.sum_empty, add_zero]
    exact hv.trans (le_add_of_nonneg_left (mul_nonneg hK
      (Finset.sum_nonneg fun j _ => var_nonneg μ (hF j))))
  | @insert i s hi ih =>
    let S := fun x => ∑ j, F j x
    have hS : MemLp S 2 (P μ) := memLp_finsetSum Finset.univ (fun j _ => hF j)
    have he : (∫ x, ((∑ j, smooth μ i (F j) x) - smooth μ i g x)^2 ∂P μ) ≤
        ∫ x, (S x - g x)^2 ∂P μ := by
      refine le_trans (le_of_eq ?_) (smooth_contract μ i (hS.sub hg))
      apply integral_congr_ae
      filter_upwards [smooth_sum μ i F hF, smooth_sub μ i hS hg] with x hx hy
      change ((∑ j, smooth μ i (F j) x) - smooth μ i g x)^2 =
        (smooth μ i (fun x => S x - g x) x)^2
      rw [hy]
      change smooth μ i S x = _ at hx
      rw [hx]
    have h₁ := ih (F := fun j => smooth μ i (F j)) (g := smooth μ i g)
      (fun j => smooth_L2 μ i (hF j)) (smooth_L2 μ i hg) (remove μ hu)
    have h₂ := weighted_part μ (fun j => hw j i) (hs i) i F hF
    rw [variance_split μ i hS, var_congr μ (smooth_sum μ i F hF)]
    refine (add_le_add h₁ h₂).trans ?_
    rw [add_right_comm, ← mul_add, ← Finset.sum_add_distrib]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ => part_budget μ hw s i hi (F j) (hF j) j) hK) he

/-- Indicators of measurable cylinders approximate arbitrary indicators in L². -/
lemma cylinder_indicator (c : ℝ) {s : Set (X (Ω:=Ω))} (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X (Ω:=Ω) → ℝ, eLpNorm (g - s.indicator fun _ => c) 2 (P μ) ≤ ε ∧
      MemLp g 2 (P μ) ∧ ∃ I, Uses I g := by
  have hc : 0 < ε / ‖c‖ₑ := ENNReal.div_pos hε eNorm_ne_top
  have hcover : ∃ D : Set (Set (X (Ω:=Ω))), D.Countable ∧ D ⊆ measurableCylinders Ω ∧
      P μ (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (univ_mem_measurableCylinders Ω),
      by simp⟩
  obtain ⟨t,ht,he⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hs (ENNReal.pow_pos hc 2)
  have htm := MeasurableSet.of_mem_measurableCylinders ht
  refine ⟨t.indicator fun _ => c, ?_, (memLp_const c).indicator htm.nullMeasurableSet, ?_⟩
  · rw [eLpNorm_indicator_sub_indicator _ htm.nullMeasurableSet hs.nullMeasurableSet,
      eLpNorm_indicator_const (htm.symmDiff hs).nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat]
    apply ENNReal.mul_le_of_le_div'
    refine (ENNReal.rpow_le_rpow he.le (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2:ℝ)*(1/2) = 1 by norm_num, ENNReal.rpow_one]
  · obtain ⟨I,T,_,rfl⟩ := (mem_measurableCylinders t).mp ht
    refine ⟨I, ?_⟩
    intro x y hxy
    have h : I.restrict x = I.restrict y := funext fun i => hxy i i.property
    simp only [Set.indicator, cylinder, Set.mem_preimage, h]

/-- Cylinder functions are L² dense even with uncountably many coordinates. -/
lemma approximate {f : X (Ω:=Ω) → ℝ} (hf : MemLp f 2 (P μ)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : X (Ω:=Ω) → ℝ, eLpNorm (f - g) 2 (P μ) ≤ ε ∧
      MemLp g 2 (P μ) ∧ ∃ I, Uses I g := by
  refine MemLp.induction_dense ENNReal.ofNat_ne_top
    (fun g => MemLp g 2 (P μ) ∧ ∃ I, Uses I g)
    (fun c _ hs _ _ h => cylinder_indicator μ c hs h) ?_ hf hε
  rintro f g ⟨hf, I, hI⟩ ⟨hg, J, hJ⟩
  refine ⟨hf.add hg, I ∪ J, ?_⟩
  intro x y hxy
  simp only [Pi.add_apply, hI x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
    hJ x y (fun i hi => hxy i (Finset.mem_union_right _ hi))]

/-- Convert squared integral errors to the square of the extended L² norm. -/
lemma error_eq {f : X (Ω:=Ω) → ℝ} (hf : MemLp f 2 (P μ)) :
    ENNReal.ofReal (∫ x, f x ^ 2 ∂P μ) = eLpNorm f 2 (P μ) ^ 2 := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _),
    eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp_rw [← Real.eNorm_of_nonneg (sq_nonneg _), eNorm_pow]
  simpa only [ENNReal.rpow_two] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ := P μ) (f := f) (q := 2) (by norm_num))

/-- Coordinate parts equal the literal outer integral of the resampled variance. -/
lemma part_eq (i : ι) {f : X (Ω:=Ω) → ℝ} (hf : MemLp f 2 (P μ)) :
    ENNReal.ofReal (part μ i f) =
      ∫⁻ x, ProbabilityTheory.evariance (fun a => f (update x i a)) (μ i) ∂P μ := by
  have hr := hf.comp_measurePreserving (replace_preserving μ i)
  have hi : Integrable (fun x => ∫ a, (f (update x i a) - smooth μ i f x)^2 ∂μ i) (P μ) := by
    have h := ((replace_preserving μ i).integrable_comp_of_integrable
      (hf.sub (smooth_L2 μ i hf)).integrable_sq).integral_prod_left
    simpa only [Function.comp_apply, Pi.sub_apply, smooth_same] using h
  rw [part_eq_conditional μ i hf, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [hr.integrable_sq.prod_right_ae, hr.aestronglyMeasurable.prodMk_left] with x hx hm
  have hx' : MemLp (fun a => f (update x i a)) 2 (μ i) :=
    (memLp_two_iff_integrable_sq hm).mpr hx
  rw [← ProbabilityTheory.ofReal_variance hx', ProbabilityTheory.variance_eq_integral hx'.aemeasurable] <;> rfl

/-- The product variance in the finite-coordinate argument is the ordinary variance. -/
lemma var_eq {f : X (Ω:=Ω) → ℝ} (hf : MemLp f 2 (P μ)) :
    ENNReal.ofReal (Var μ f) = ProbabilityTheory.evariance f (P μ) := by
  rw [← ProbabilityTheory.ofReal_variance hf, ProbabilityTheory.variance_eq_sub hf] <;> rfl

/-- Weighted product estimate in extended variance, with no restriction on the index type. -/
theorem weighted (hw : ∀ j i, 1 ≤ W j i) (hs : ∀ i, ∑ j, 1/W j i ≤ K)
    (F : J → X (Ω:=Ω) → ℝ) (hF : ∀ j, MemLp (F j) 2 (P μ)) :
    ProbabilityTheory.evariance (fun x => ∑ j, F j x) (P μ) ≤
      ENNReal.ofReal K * ∑ j, (ProbabilityTheory.evariance (F j) (P μ) +
        ∑' i, ENNReal.ofReal (W j i - 1) *
          ∫⁻ x, ProbabilityTheory.evariance (fun a => F j (update x i a)) (μ i) ∂P μ) := by
  let S := fun x => ∑ j, F j x
  have hS : MemLp S 2 (P μ) := memLp_finsetSum Finset.univ (fun j _ => hF j)
  rcases isEmpty_or_nonempty ι with hi | hi
  · obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (P μ)
    have he : S = fun _ => S x := funext fun y =>
      congrArg S (funext fun i => isEmptyElim i)
    rw [← var_eq μ hS, he, var_const, ENNReal.ofReal_zero]
    exact bot_le
  let i : ι := Classical.choice hi
  have hK : 0 ≤ K := (Finset.sum_nonneg
    (fun j _ => one_div_nonneg.mpr (zero_le_one.trans (hw j i)))).trans (hs i)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hp : 0 < (ε : ℝ≥0∞) ^ (1/2:ℝ) :=
    ENNReal.rpow_pos_of_nonneg (ENNReal.coe_pos.mpr hε) (by norm_num)
  obtain ⟨g, he, hg, s, hu⟩ := approximate μ hS hp.ne'
  have hd := cylinder_estimate μ hK hw hs s F hF g hg hu
  rw [← var_eq μ hS]
  refine (ENNReal.ofReal_le_ofReal hd).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
  · have hn (j : J) (i : ι) : 0 ≤ (W j i - 1) * part μ i (F j) :=
      mul_nonneg (sub_nonneg.mpr (hw j i)) (part_nonneg μ _ _)
    rw [ENNReal.ofReal_mul hK, ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
      (fun j _ => add_nonneg (var_nonneg μ (hF j)) (Finset.sum_nonneg (s := s) fun i _ => hn j i))]
    apply mul_le_mul_right
    apply Finset.sum_le_sum
    intro j _
    refine ENNReal.ofReal_add_le.trans (add_le_add (var_eq μ (hF j)).le ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn j i)]
    refine le_trans ?_ (ENNReal.sum_le_tsum s)
    apply Finset.sum_le_sum
    intro l _
    rw [ENNReal.ofReal_mul (sub_nonneg.mpr (hw j l)), part_eq μ l (hF j)]
  · change ENNReal.ofReal (∫ x, (S - g) x ^ 2 ∂P μ) ≤ (ε : ℝ≥0∞)
    rw [error_eq μ (hS.sub hg)]
    refine (pow_le_pow_left he 2).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1/2:ℝ)*2 = 1 by norm_num, ENNReal.rpow_one]

end Q19.Product
