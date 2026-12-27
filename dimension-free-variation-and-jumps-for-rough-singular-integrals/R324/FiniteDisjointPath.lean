module

public import Mathlib
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace MeasureTheory

theorem Integrable.bdd_mul_uniform {α 𝕜:Type*} [MeasurableSpace α] [NormedRing 𝕜]
    {μ:Measure α} {f g:α→𝕜} (hg:Integrable g μ) (hf:AEStronglyMeasurable f μ)
    (hB:∃ c:ℝ,∀ x,‖f x‖≤ c) : Integrable (fun x=>f x*g x) μ := by
  obtain ⟨c,hc⟩:=hB
  exact hg.bdd_mul hf (Filter.Eventually.of_forall hc)

end MeasureTheory
namespace R324
open MeasureTheory

theorem isProbabilityMeasure_map {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ:Measure α} [IsProbabilityMeasure μ] {f:α→β} (hf:AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

end R324
end

/-! ## R324.ActualOrthogonalHaar -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace
open scoped ENNReal NNReal Topology Classical Matrix
noncomputable section
def Ortho (d:ℕ):Type:=Matrix.orthogonalGroup (Fin d) ℝ
-- Use the actual subtype topology and group, not a formal abstract frame law.
abbrev O (d:ℕ):Type:=Matrix.orthogonalGroup (Fin d) ℝ
lemma ortho_entry_bound {d:ℕ}(Q:O d)(i j:Fin d):|Q i j|≤1:=by
  have he:star Q.val*Q.val=1:=Q.prop.1
  have h:=congr_fun (congr_fun he j) j
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at h
  have hsum:(∑ k:Fin d,(Q k j)^2)=1:=by
    simpa only [Matrix.star_apply,star_trivial,pow_two] using h
  have hB:(Q i j)^2≤∑ k:Fin d,(Q k j)^2:=Finset.single_le_sum (f:=fun k:Fin d=>(Q k j)^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  rw [hsum] at hB
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
lemma orthogonal_closed (d:ℕ):IsClosed (Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ)):=by
  have he:(Matrix.orthogonalGroup (Fin d) ℝ : Set (Matrix (Fin d) (Fin d) ℝ))={Q|star Q*Q=1}:=by
    ext Q
    exact Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ
  rw [he]
  refine isClosed_eq ?_ continuous_const
  apply continuous_matrix
  intro i j
  simp only [Matrix.mul_apply,Matrix.star_apply,star_trivial]
  fun_prop
instance orthogonal_compactSpace (d:ℕ):CompactSpace (O d):=by
  apply isCompact_iff_compactSpace.mp
  let C:Set (Matrix (Fin d) (Fin d) ℝ):={Q|∀ i j:Fin d,Q i j∈Icc (-1:ℝ) 1}
  have hC:IsCompact C:=by
    change IsCompact ({Q:Fin d→Fin d→ℝ|∀ i j,Q i j∈Icc (-1:ℝ) 1})
    exact isCompact_pi_infinite (fun i:Fin d=>isCompact_pi_infinite (fun j:Fin d=>(isCompact_Icc (a:=(-1:ℝ)) (b:=1))))
  apply hC.of_isClosed_subset (orthogonal_closed d)
  intro Q hQ
  intro i j
  exact abs_le.mp (ortho_entry_bound (⟨Q,hQ⟩:O d) i j)
instance orthoMeasurable (d:ℕ):MeasurableSpace (O d):=borel _
instance orthoBorel (d:ℕ):BorelSpace (O d):=⟨rfl⟩
def orthoHaar (d:ℕ):Measure (O d):=Measure.haarMeasure (⊤:PositiveCompacts (O d))
instance orthoHaar_probability (d:ℕ):IsProbabilityMeasure (orthoHaar d):=by
  constructor
  rw [orthoHaar,←PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self
instance orthoHaar_leftInvariant (d:ℕ):Measure.IsMulLeftInvariant (orthoHaar d):=by
  unfold orthoHaar;infer_instance
instance orthoSecondCountable (d:ℕ):SecondCountableTopology (O d):=by
  letI:SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ):=by change SecondCountableTopology (Fin d→Fin d→ℝ);infer_instance
  change SecondCountableTopology {Q:Matrix (Fin d) (Fin d) ℝ // Q∈Matrix.orthogonalGroup (Fin d) ℝ}
  exact Topology.IsEmbedding.subtypeVal.secondCountableTopology
instance orthoHaar_rightInvariant (d:ℕ):Measure.IsMulRightInvariant (orthoHaar d):=by
  constructor
  intro g
  let ν:=Measure.map (fun x:O d=>x*g) (orthoHaar d)
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map (measurable_id.mul_const g).aemeasurable
  letI:Measure.IsMulLeftInvariant ν:=isMulLeftInvariant_map_mul_right g
  have h:Measure.haarMeasure (⊤:PositiveCompacts (O d))=ν:=
    (Measure.haarMeasure_eq_iff _ ν).mpr (by rw [PositiveCompacts.coe_top];exact measure_univ)
  exact h.symm
end
end R324

end

/-! ## R324.ActualReflection -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
abbrev Vec (d:ℕ):Type:=Fin d→ℝ

lemma matrix_eq_of_mulVec_eq {d:ℕ}{M N:Matrix (Fin d) (Fin d) ℝ}
    (h:∀ v:Vec d,M *ᵥ v=N *ᵥ v):M=N:=by
  ext i j
  have H:=congrFun (h (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using H

def reflectMatrix {d:ℕ}(a:Vec d):Matrix (Fin d) (Fin d) ℝ:=
  fun i j=>(1:Matrix (Fin d) (Fin d) ℝ) i j-(2/(a ⬝ᵥ a))*a i*a j

lemma reflectMatrix_symmetric {d:ℕ}(a:Vec d):(reflectMatrix a)ᵀ=reflectMatrix a:=by
  ext i j
  change reflectMatrix a j i = reflectMatrix a i j
  unfold reflectMatrix
  congr 1
  · simp [Matrix.one_apply,eq_comm]
  · ring

lemma reflectMatrix_mulVec {d:ℕ}(a v:Vec d):
    reflectMatrix a *ᵥ v=v-(2/(a ⬝ᵥ a)*(a ⬝ᵥ v)) • a:=by
  funext i
  change (∑ j:Fin d,reflectMatrix a i j*v j)=v i-(2/(a⬝ᵥa)*(a⬝ᵥv))*a i
  unfold reflectMatrix
  rw [dotProduct]
  simp only [sub_mul,Finset.sum_sub_distrib]
  have h1:(∑ j:Fin d,(1:Matrix (Fin d) (Fin d) ℝ) i j*v j)=v i:=by
    simp [Matrix.one_apply]
  rw [h1]
  congr 1
  simp only [dotProduct]
  rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma reflectMatrix_involutive {d:ℕ}(a:Vec d)(ha:a≠0):
    reflectMatrix a*reflectMatrix a=1:=by
  have hd:(a ⬝ᵥ a)≠0:=fun h=>ha (dotProduct_self_eq_zero.mp h)
  apply matrix_eq_of_mulVec_eq
  intro v
  rw [←mulVec_mulVec,reflectMatrix_mulVec,reflectMatrix_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul]
  have hE:2/(a⬝ᵥa)*((a⬝ᵥv)-(2/(a⬝ᵥa)*(a⬝ᵥv)) • (a⬝ᵥa))= -(2/(a⬝ᵥa)*(a⬝ᵥv)):=by
    rw [smul_eq_mul]
    field_simp [hd]
    ring
  rw [hE,neg_smul,sub_neg_eq_add,sub_add_cancel]

def reflection {d:ℕ}(a:Vec d)(ha:a≠0):O d:=
  ⟨reflectMatrix a,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by
    have hS:star (reflectMatrix a)=(reflectMatrix a)ᵀ:=by ext i j;simp [Matrix.star_apply]
    rw [reflectMatrix_symmetric]
    exact reflectMatrix_involutive a ha)⟩

lemma dot_reflection_fixed {d:ℕ}(a v:Vec d)(ha:a≠0)(hv:a⬝ᵥv=0):
    (reflection a ha).val *ᵥ v=v:=by
  change reflectMatrix a *ᵥ v=v
  rw [reflectMatrix_mulVec,hv,mul_zero,zero_smul,sub_zero]

lemma reflection_maps_unit {d:ℕ}{v w:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1)(he:v≠w):
    (reflection (v-w) (sub_ne_zero.mpr he)).val *ᵥ v=w:=by
  change reflectMatrix (v-w) *ᵥ v=w
  rw [reflectMatrix_mulVec]
  have hDen:(v-w)⬝ᵥ(v-w)≠0:=fun h=>he (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h))
  have hE:2/((v-w)⬝ᵥ(v-w))*((v-w)⬝ᵥv)=1:=by
    apply (div_mul_eq_mul_div ..).trans
    apply (div_eq_iff hDen).mpr
    rw [sub_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_sub,hv,hw,dotProduct_comm w v]
    ring
  rw [hE,one_smul,sub_sub_cancel]

lemma ortho_transitive_unit {d:ℕ}{v w:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1):
    ∃ Q:O d,Q.val *ᵥ v=w:=by
  by_cases he:v=w
  · exact ⟨1,by simpa using he⟩
  · exact ⟨reflection (v-w) (sub_ne_zero.mpr he),reflection_maps_unit hv hw he⟩

lemma ortho_transitive_perp_unit {d:ℕ}{v w e:Vec d}(hv:v⬝ᵥv=1)(hw:w⬝ᵥw=1)
    (hve:v⬝ᵥe=0)(hwe:w⬝ᵥe=0):
    ∃ Q:O d,Q.val *ᵥ v=w∧Q.val *ᵥ e=e:=by
  by_cases he:v=w
  · exact ⟨1,by simpa using he,by simp⟩
  · have hA:(v-w)⬝ᵥe=0:=by rw [sub_dotProduct,hve,hwe,sub_self]
    exact ⟨reflection (v-w) (sub_ne_zero.mpr he),reflection_maps_unit hv hw he,dot_reflection_fixed _ _ _ hA⟩

lemma ortho_preserves_dot {d:ℕ}(Q:O d)(v w:Vec d):
    (Q.val *ᵥ v)⬝ᵥ(Q.val *ᵥ w)=v⬝ᵥw:=by
  have hS:star Q.val=Q.valᵀ:=by ext i j;simp [Matrix.star_apply]
  have h:Q.valᵀ*Q.val=1:=by simpa only [hS] using Q.prop.1
  rw [dotProduct_mulVec,←mulVec_transpose, mulVec_mulVec,h,one_mulVec,dotProduct_comm]
end
end R324

end

/-! ## R324.ActualSphereLaw -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def e0 (n:ℕ):Vec (n+2):=Pi.single (0:Fin (n+2)) 1
def e1 (n:ℕ):Vec (n+2):=Pi.single (1:Fin (n+2)) 1
@[simp] lemma e0_unit (n:ℕ):e0 n⬝ᵥe0 n=1:=by simp [e0,dotProduct_single_one]
@[simp] lemma e1_unit (n:ℕ):e1 n⬝ᵥe1 n=1:=by simp [e1,dotProduct_single_one]
@[simp] lemma e01_orth (n:ℕ):e0 n⬝ᵥe1 n=0:=by simp [e0,e1,dotProduct_single_one,Fin.zero_ne_one]
@[simp] lemma e10_orth (n:ℕ):e1 n⬝ᵥe0 n=0:=by rw [dotProduct_comm,e01_orth]
@[simp] lemma dot_e0 (w:Vec (n+2)):w⬝ᵥe0 n=w 0:=by simp [e0,dotProduct_single]
@[simp] lemma e0_dot (w:Vec (n+2)):e0 n⬝ᵥw=w 0:=by rw [dotProduct_comm,dot_e0]

lemma ortho_mulVec_continuous {d:ℕ}:Continuous (fun p:O d×Vec d=>p.1.val *ᵥ p.2):=by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finsetSum _
  intro j _
  have hQ:Continuous (fun Q:O d=>Q.val i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (hQ.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

lemma ortho_mulVec_measurable {d:ℕ}:Measurable (fun p:O d×Vec d=>p.1.val *ᵥ p.2):=
  ortho_mulVec_continuous.measurable

def sphereLaw (n:ℕ):Measure (Vec (n+2)):=
  Measure.map (fun Q:O (n+2)=>Q.val *ᵥ e0 n) (orthoHaar (n+2))

lemma ortho_fixed_vec_measurable {d:ℕ}(v:Vec d):Measurable (fun Q:O d=>Q.val *ᵥ v):=
  ortho_mulVec_measurable.comp (measurable_id.prodMk measurable_const)

lemma ortho_vec_fixed_measurable {d:ℕ}(Q:O d):Measurable (fun v:Vec d=>Q.val *ᵥ v):=
  ortho_mulVec_measurable.comp (measurable_const.prodMk measurable_id)

instance sphereLaw_probability (n:ℕ):IsProbabilityMeasure (sphereLaw n):=
  isProbabilityMeasure_map (ortho_fixed_vec_measurable (e0 n)).aemeasurable

lemma sphereLaw_ae_unit (n:ℕ):∀ᵐ w∂sphereLaw n,w⬝ᵥw=1:=by
  unfold sphereLaw
  rw [ae_map_iff (ortho_fixed_vec_measurable (e0 n)).aemeasurable]
  · exact Eventually.of_forall fun Q=>by rw [ortho_preserves_dot,e0_unit]
  · exact measurableSet_eq_fun (by unfold dotProduct;fun_prop) measurable_const

lemma sphereLaw_rotate (n:ℕ)(Q:O (n+2)):
    Measure.map (fun w:Vec (n+2)=>Q.val *ᵥ w) (sphereLaw n)=sphereLaw n:=by
  unfold sphereLaw
  rw [Measure.map_map (ortho_vec_fixed_measurable Q) (ortho_fixed_vec_measurable (e0 n))]
  have he:(fun R:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n)=(fun R:O (n+2)=>(Q*R).val *ᵥ e0 n):=by
    funext R
    change Q.val *ᵥ R.val *ᵥ e0 n=(Q.val*R.val) *ᵥ e0 n
    rw [mulVec_mulVec]
  change Measure.map (fun R:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n) _=_
  rw [he]
  change Measure.map ((fun R:O (n+2)=>R.val *ᵥ e0 n)∘ (fun R=>Q*R)) _=_
  rw [←Measure.map_map (ortho_fixed_vec_measurable (e0 n)) (show Measurable (fun R:O (n+2)=>Q*R) from measurable_const.mul measurable_id),
    map_mul_left_eq_self]

lemma sphereLaw_of_unit (n:ℕ){w:Vec (n+2)}(hw:w⬝ᵥw=1):
    Measure.map (fun Q:O (n+2)=>Q.val *ᵥ w) (orthoHaar (n+2))=sphereLaw n:=by
  obtain ⟨R,hR⟩:=ortho_transitive_unit (e0_unit n) hw
  unfold sphereLaw
  rw [←hR]
  have he:(fun Q:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n)=
      ((fun Q:O (n+2)=>Q.val *ᵥ e0 n) ∘ fun Q=>Q*R):=by
    funext Q
    change Q.val *ᵥ R.val *ᵥ e0 n=(Q.val*R.val) *ᵥ e0 n
    rw [mulVec_mulVec]
  rw [he,←Measure.map_map (ortho_fixed_vec_measurable (e0 n)) (show Measurable (fun Q:O (n+2)=>Q*R) from measurable_id.mul_const R),
    map_mul_right_eq_self]

/-- Haar pushforward is the unique invariant probability measure carried by
the real Euclidean unit sphere. This characterizes normalized surface law. -/
theorem sphereLaw_unique (n:ℕ)(μ:Measure (Vec (n+2))) [IsProbabilityMeasure μ]
    (hs:∀ᵐw∂μ,w⬝ᵥw=1)
    (hInv:∀Q:O (n+2),Measure.map (fun w:Vec (n+2)=>Q.val *ᵥ w) μ=μ):
    μ=sphereLaw n:=by
  ext s hsM
  let f:O (n+2)×Vec (n+2)→ℝ≥0∞:=
    fun p=>s.indicator (fun _=>1) (p.1.val *ᵥ p.2)
  have hf:Measurable f:=((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM).comp ortho_mulVec_measurable
  have h1(Q:O (n+2)):(∫⁻w,f (Q,w) ∂μ)=μ s:=by
    change (∫⁻w,s.indicator (fun _=>1) (Q.val *ᵥ w) ∂μ)=_
    rw [←lintegral_map ((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM) (ortho_vec_fixed_measurable Q),hInv Q]
    exact lintegral_indicator_one hsM
  have h2:∀ᵐ w∂μ,(∫⁻Q,f (Q,w) ∂orthoHaar (n+2))=sphereLaw n s:=by
    filter_upwards [hs] with w hw
    change (∫⁻Q,s.indicator (fun _=>1) (Q.val *ᵥ w) ∂orthoHaar (n+2))=_
    rw [←lintegral_map ((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM) (ortho_fixed_vec_measurable w),sphereLaw_of_unit n hw]
    exact lintegral_indicator_one hsM
  have h:=lintegral_lintegral_swap (μ:=orthoHaar (n+2)) (ν:=μ) (f:=fun Q w=>f (Q,w)) hf.aemeasurable
  simp_rw [h1,lintegral_const,measure_univ,mul_one] at h
  rw [lintegral_congr_ae h2,lintegral_const,measure_univ,mul_one] at h
  exact h
end
end R324

end

/-! ## R324.ActualPolarPlane -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def polarCoord (n:ℕ)(a:ℝ):Vec (n+2):=a • e0 n+Real.sqrt (1-a^2) • e1 n

lemma dot_self_nonneg {d:ℕ}(v:Vec d):0≤ v⬝ᵥv:=by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
lemma unit_coord_bound {w:Vec (n+2)}(hw:w⬝ᵥw=1):w 0^2≤1:=by
  rw [←hw]
  change w 0^2≤∑ i,w i*w i
  rw [pow_two]
  exact Finset.single_le_sum (f:=fun i=>w i*w i) (fun i _=>mul_self_nonneg _) (Finset.mem_univ 0)

lemma polarCoord_unit {a:ℝ}(ha:a^2≤1):polarCoord n a⬝ᵥpolarCoord n a=1:=by
  unfold polarCoord
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,e0_unit,e1_unit,e01_orth,e10_orth,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr ha)]

lemma polarCoord_e0 (a:ℝ):polarCoord n a⬝ᵥe0 n=a:=by
  unfold polarCoord
  simp [add_dotProduct,smul_dotProduct,smul_eq_mul,e0,e1,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one]

/-- Fixed stabilizer completion mapping the canonical polar vector
to any actual sphere point, without any measurable-selection premise. -/
lemma orthogonal_polar_completion {w:Vec (n+2)}(hw:w⬝ᵥw=1):
    ∃ R:O (n+2),R.val *ᵥ e0 n=e0 n∧R.val *ᵥ polarCoord n (w 0)=w:=by
  let v:=polarCoord n (w 0)
  have hv:v⬝ᵥv=1:=polarCoord_unit (unit_coord_bound hw)
  have hve:v⬝ᵥe0 n=w 0:=polarCoord_e0 _
  by_cases he:v=w
  · exact ⟨1,by simp,by simpa using he⟩
  · have hA:(v-w)⬝ᵥe0 n=0:=by rw [sub_dotProduct,hve,dot_e0,sub_self]
    exact ⟨reflection (v-w) (sub_ne_zero.mpr he),dot_reflection_fixed _ _ _ hA,reflection_maps_unit hv hw he⟩

def cosineLaw (n:ℕ):Measure ℝ:=Measure.map (fun w:Vec (n+2)=>w 0) (sphereLaw n)
instance cosineLaw_probability (n:ℕ):IsProbabilityMeasure (cosineLaw n):=
  isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable

lemma polarCoord_measurable:Measurable (polarCoord n):=by
  apply Continuous.measurable
  unfold polarCoord
  fun_prop

/-- The two independent uniform sphere vectors are represented by an
actual Haar frame and independently distributed polar coordinate. -/
theorem actual_independent_plane_lintegral
    (f:Vec (n+2)×Vec (n+2)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻Q:O (n+2),∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂cosineLaw n ∂orthoHaar (n+2))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=by
  have hA:Measurable (fun p:O (n+2)×ℝ=>f (p.1.val *ᵥ e0 n,p.1.val *ᵥ polarCoord n p.2)):=hf.comp
    (((ortho_fixed_vec_measurable (e0 n)).comp measurable_fst).prodMk
      (ortho_mulVec_measurable.comp (measurable_fst.prodMk (polarCoord_measurable.comp measurable_snd))))
  unfold cosineLaw
  have hSwap:∀Q:O (n+2),(∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂Measure.map (fun w:Vec (n+2)=>w 0) (sphereLaw n))=
      ∫⁻w:Vec (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0)) ∂sphereLaw n:=by
    intro Q
    exact lintegral_map (hf.comp (measurable_const.prodMk ((ortho_vec_fixed_measurable Q).comp polarCoord_measurable))) (measurable_pi_apply _)
  simp_rw [hSwap]
  have hB:Measurable (fun p:O (n+2)×Vec (n+2)=>f (p.1.val *ᵥ e0 n,p.1.val *ᵥ polarCoord n (p.2 0))):=
    hA.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  rw [lintegral_lintegral_swap hB.aemeasurable]
  have hE:∀ᵐw∂sphereLaw n,(∫⁻Q:O (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0)) ∂orthoHaar (n+2))=
      ∫⁻Q:O (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ w) ∂orthoHaar (n+2):=by
    filter_upwards [sphereLaw_ae_unit n] with w hw
    obtain ⟨R,hR0,hRw⟩:=orthogonal_polar_completion hw
    have hComp(Q:O (n+2)):f (Q.val *ᵥ e0 n,Q.val *ᵥ w)=
        f ((Q*R).val *ᵥ e0 n,(Q*R).val *ᵥ polarCoord n (w 0)):=by
      change f (Q.val *ᵥ e0 n,Q.val *ᵥ w)=f ((Q.val*R.val) *ᵥ e0 n,(Q.val*R.val) *ᵥ polarCoord n (w 0))
      rw [←mulVec_mulVec,←mulVec_mulVec,hR0,hRw]
    simp_rw [hComp]
    exact (lintegral_mul_right_eq_self (μ:=orthoHaar (n+2)) (fun Q=>f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0))) R).symm
  rw [lintegral_congr_ae hE]
  have hC:Measurable (fun p:Vec (n+2)×O (n+2)=>f (p.2.val *ᵥ e0 n,p.2.val *ᵥ p.1)):=
    hf.comp (((ortho_fixed_vec_measurable (e0 n)).comp measurable_snd).prodMk
      (ortho_mulVec_measurable.comp measurable_swap))
  rw [lintegral_lintegral_swap hC.aemeasurable]
  have hLast(Q:O (n+2)):(∫⁻w:Vec (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ w) ∂sphereLaw n)=
      ∫⁻v:Vec (n+2),f (Q.val *ᵥ e0 n,v) ∂sphereLaw n:=by
    have hm:Measurable (fun w:Vec (n+2)=>f (Q.val *ᵥ e0 n,w)):=hf.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_map hm (ortho_vec_fixed_measurable Q)).symm.trans (by rw [sphereLaw_rotate n Q])
  simp_rw [hLast]
  have hm:Measurable (fun u:Vec (n+2)=>∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n):=Measurable.lintegral_prod_right (f:=fun u v=>f (u,v)) hf
  exact (lintegral_map hm (ortho_fixed_vec_measurable (e0 n))).symm
end
end R324

end

/-! ## R324.ActualCircleRotation -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

instance circleMeasurable:MeasurableSpace Circle:=borel _
instance circleBorel:BorelSpace Circle:=⟨rfl⟩
def circleProb:Measure Circle:=Measure.haarMeasure (⊤:PositiveCompacts Circle)
instance circleProb_probability:IsProbabilityMeasure circleProb:=by
  constructor
  rw [circleProb,←PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self
instance circleProb_leftInvariant:Measure.IsMulLeftInvariant circleProb:=by unfold circleProb;infer_instance
instance circleProb_rightInvariant:Measure.IsMulRightInvariant circleProb:=by
  constructor
  intro g
  have he:(fun x:Circle=>x*g)=(fun x=>g*x):=funext fun _=>mul_comm _ _
  rw [he,map_mul_left_eq_self]

def circleVec (n:ℕ)(z:Circle):Vec (n+2):=(z:ℂ).re • e0 n+(z:ℂ).im • e1 n
lemma circleVec_unit (z:Circle):circleVec n z⬝ᵥcircleVec n z=1:=by
  unfold circleVec
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,e0_unit,e1_unit,e01_orth,e10_orth,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  have h:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith
lemma circleVec_measurable:Measurable (circleVec n):=by
  apply Continuous.measurable
  unfold circleVec
  have hc:Continuous (fun z:Circle=>(z:ℂ)):=continuous_subtype_val
  exact (Complex.continuous_re.comp hc).smul continuous_const |>.add ((Complex.continuous_im.comp hc).smul continuous_const)

def rotationRow (n:ℕ)(z:Circle)(i:Fin (n+2)):Vec (n+2):=
  if i=0 then (z:ℂ).re • e0 n-(z:ℂ).im • e1 n
  else if i=1 then (z:ℂ).im • e0 n+(z:ℂ).re • e1 n
  else Pi.single i 1

def rotationMatrix (n:ℕ)(z:Circle):Matrix (Fin (n+2)) (Fin (n+2)) ℝ:=
  rotationRow n z

lemma circle_rows_orthonormal (z:Circle)(i j:Fin (n+2)):
    rotationRow n z i⬝ᵥrotationRow n z j=(if i=j then 1 else 0):=by
  have h:=Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  unfold rotationRow
  by_cases hi0:i=0 <;> by_cases hj0:j=0 <;> by_cases hi1:i=1 <;> by_cases hj1:j=1
  all_goals
    try subst i
    try subst j
    simp_all [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add,
      smul_dotProduct,dotProduct_smul,smul_eq_mul,dotProduct_single_one,single_dotProduct,e0,e1,
      Pi.single_apply]
  all_goals try nlinarith
  all_goals try rfl
  all_goals try exact Ne.symm hj0
  all_goals try exact Ne.symm hj1
  by_cases he:i=j
  · subst j; rfl
  · rw [if_neg (Ne.symm he),if_neg he]

def circleRotation (n:ℕ)(z:Circle):O (n+2):=
  ⟨rotationMatrix n z,(Matrix.mem_orthogonalGroup_iff (Fin (n+2)) ℝ).mpr (by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    change (∑ k,rotationRow n z i k*star (rotationRow n z j k))=_
    simp only [star_trivial]
    exact circle_rows_orthonormal z i j)⟩

lemma circleRotation_mulVec (z w:Circle):
    (circleRotation n z).val *ᵥ circleVec n w=circleVec n (z*w):=by
  funext i
  change rotationRow n z i⬝ᵥcircleVec n w=circleVec n (z*w) i
  unfold rotationRow circleVec
  by_cases h0:i=0
  · subst i
    simp [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,sub_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      e0,e1,dotProduct_single_one,single_dotProduct,Complex.mul_re]
    ring
  · by_cases h1:i=1
    · subst i
      simp [Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        e0,e1,dotProduct_single_one,single_dotProduct,Complex.mul_im]
      ring
    · simp [h0,h1,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        e0,e1,dotProduct_single_one,single_dotProduct,Pi.single_apply]
lemma circleVec_one (n:ℕ):circleVec n 1=e0 n:=by simp [circleVec]
lemma circleRotation_e0 (z:Circle):(circleRotation n z).val *ᵥ e0 n=circleVec n z:=by
  rw [←circleVec_one n,circleRotation_mulVec,mul_one]

end
end R324

end

/-! ## R324.ActualCircleDensity -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter Real TopologicalSpace
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
local instance periodPositive : Fact (0<2*π):=⟨by positivity⟩

lemma circleHaar_eq_addCircle_map:
    Measure.map (AddCircle.toCircle (T:=2*π)) (@AddCircle.haarAddCircle (2*π) _)=circleProb:=by
  let F:AddCircle (2*π)→Circle:=AddCircle.toCircle
  let μ:Measure (AddCircle (2*π)):=AddCircle.haarAddCircle
  let ν:Measure Circle:=Measure.map F μ
  have hm:Measurable F:=AddCircle.continuous_toCircle.measurable
  haveI:IsProbabilityMeasure ν:=isProbabilityMeasure_map hm.aemeasurable
  haveI:Measure.IsMulLeftInvariant ν:=by
    constructor
    intro g
    obtain ⟨s,hs⟩:∃s:AddCircle (2*π),F s=g:=by
      use (AddCircle.homeomorphCircle (by positivity:2*π≠0)).symm g
      unfold F
      rw [←AddCircle.homeomorphCircle_apply (by positivity:2*π≠0)]
      exact Homeomorph.apply_symm_apply _ _
    have he:(fun t:AddCircle (2*π)=>g*F t)=F∘(fun t:AddCircle (2*π)=>s+t):=by
      funext t
      change g*F t=F (s+t)
      rw [←hs,show F (s+t)=F s*F t from AddCircle.toCircle_add _ _]
    change Measure.map (fun x:Circle=>g*x) (Measure.map F μ)=Measure.map F μ
    have hmul:Measurable (fun x:Circle=>g*x):=measurable_id.const_mul g
    have hadd:Measurable (fun t:AddCircle (2*π)=>s+t):=measurable_id.const_add s
    rw [Measure.map_map hmul hm]
    change Measure.map (fun t:AddCircle (2*π)=>g*F t) μ=_
    rw [he,←Measure.map_map hm hadd,map_add_left_eq_self]
  exact ((Measure.haarMeasure_eq_iff (⊤:PositiveCompacts Circle) ν).mpr (by rw [PositiveCompacts.coe_top];exact measure_univ)).symm

/-- Explicit true angular density for normalized multiplicative Haar.
No assumed polar-coordinate law is needed. -/
theorem circleHaar_exp_interval:
    Measure.map (fun t:ℝ=>Circle.exp t) ((ENNReal.ofReal (2*π))⁻¹ •
      (volume.restrict (Ioc (-π) π))) = circleProb:=by
  have hP:=AddCircle.measurePreserving_mk (2*π) (-π)
  have hI:Ioc (-π) (-π+2*π)=Ioc (-π) π:=by congr 1;ring
  rw [hI] at hP
  have hM:(Measure.map (fun t:ℝ=>(t:AddCircle (2*π))) (volume.restrict (Ioc (-π) π)))=
       ENNReal.ofReal (2*π) • (@AddCircle.haarAddCircle (2*π) _):=
    hP.map_eq.trans AddCircle.volume_eq_smul_haarAddCircle
  have he:(fun t:ℝ=>Circle.exp t)=AddCircle.toCircle (T:=2*π)∘(fun t:ℝ=>(t:AddCircle (2*π))):=by
    funext t
    rw [Function.comp_apply,AddCircle.toCircle_apply_mk,div_self (by positivity:2*π≠0),one_mul]
  rw [he,←Measure.map_map AddCircle.continuous_toCircle.measurable AddCircle.measurable_mk',
    Measure.map_smul,hM,smul_smul,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_smul,
    circleHaar_eq_addCircle_map]
  exact hP.measurable.aemeasurable
end
end R324

end

/-! ## R324.ActualCircleAntiConcentration -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma cos_sublevel_interval {t δ:ℝ}(ht:t∈Ioc (-π) π)(hδ:0≤δ)(h:|Real.cos t|≤δ):
    t∈Icc (π/2-π*δ/2) (π/2+π*δ/2) ∪ Icc (-π/2-π*δ/2) (-π/2+π*δ/2):=by
  have ht1:|t|≤π:=abs_le.mpr ⟨ht.1.le,ht.2⟩
  have ht2:abs (abs t - π/2)≤π/2:=abs_le.mpr ⟨by linarith [abs_nonneg t],by linarith⟩
  have hSin:=Real.mul_abs_le_abs_sin ht2
  rw [Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg,Real.cos_abs] at hSin
  have hh:abs (abs t - π/2)≤π*δ/2:=by
    have h₁:(2/π)*abs (abs t - π/2)≤δ:=hSin.trans h
    have h₂:abs (abs t - π/2)≤δ/(2/π):=(le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using h₁)
    rw [div_div_eq_mul_div] at h₂
    linarith
  obtain ⟨h1,h2⟩:=abs_le.mp hh
  by_cases ht0:0≤ t
  · left
    rw [abs_of_nonneg ht0] at h1 h2
    exact ⟨by linarith,by linarith⟩
  · right
    rw [abs_of_nonpos (le_of_not_ge ht0)] at h1 h2
    exact ⟨by linarith,by linarith⟩

/-- Normalized Haar small-coordinate estimate with the actual sharp
linear coefficient 1 (Jordan bound). -/
theorem actual_circle_small_real {δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (z:ℂ).re ≤ δ}≤ ENNReal.ofReal δ:=by
  let S:Set Circle:={z:Circle| abs (z:ℂ).re ≤ δ}
  have hSm:MeasurableSet S:=measurableSet_le (show Measurable (fun z:Circle=>(z:ℂ).re) from (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable).abs measurable_const
  change circleProb S≤_
  rw [←circleHaar_exp_interval,Measure.map_apply Circle.exp.continuous.measurable hSm,
    Measure.smul_apply,Measure.restrict_apply (Circle.exp.continuous.measurable hSm)]
  let U:=Icc (π/2-π*δ/2) (π/2+π*δ/2)
  let W:=Icc (-π/2-π*δ/2) (-π/2+π*δ/2)
  have hSub:((fun t:ℝ=>Circle.exp t) ⁻¹' S ∩ Ioc (-π) π)⊆U∪W:=by
    intro t ht
    have h:|Real.cos t|≤δ:=by
      have hh:|((Circle.exp t:Circle):ℂ).re|≤δ:=ht.1
      simpa [Circle.coe_exp,Complex.exp_mul_I,Complex.cos_ofReal_re] using hh
    exact cos_sublevel_interval ht.2 hδ h
  have hUW:volume (U∪W)≤ ENNReal.ofReal (2*π*δ):=by
    refine (measure_union_le U W).trans ?_
    unfold U W
    rw [Real.volume_Icc,Real.volume_Icc]
    have h1:π/2+π*δ/2-(π/2-π*δ/2)=π*δ:=by ring
    have h2:-π/2+π*δ/2-(-π/2-π*δ/2)=π*δ:=by ring
    rw [h1,h2,←ENNReal.ofReal_add (by positivity) (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hScale:(ENNReal.ofReal (2*π))⁻¹*ENNReal.ofReal (2*π*δ)=ENNReal.ofReal δ:=by
    have hE:ENNReal.ofReal (2*π*δ)=ENNReal.ofReal (2*π)*ENNReal.ofReal δ:=ENNReal.ofReal_mul (by positivity)
    rw [hE,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]
  change (ENNReal.ofReal (2*π))⁻¹*volume ((fun t:ℝ=>Circle.exp t) ⁻¹' S ∩ Ioc (-π) π)≤_
  exact (mul_le_mul_right ((measure_mono hSub).trans hUW) _).trans_eq hScale

/-- Rotation-invariant small scalar projection of a unit direction. -/
theorem actual_circle_small_dot (w:ℂ)(hw:‖w‖=1){δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (((z:ℂ)*w).re) ≤ δ}≤ ENNReal.ofReal δ:=by
  let u:Circle:=⟨w,by change w∈sphere (0:ℂ) 1; exact mem_sphere_zero_iff_norm.mpr hw⟩
  let S:Set Circle:={z:Circle| abs (z:ℂ).re ≤ δ}
  have hS:MeasurableSet S:=measurableSet_le (show Measurable (fun z:Circle=>(z:ℂ).re) from (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable).abs measurable_const
  change circleProb ((fun z:Circle=>z*u) ⁻¹' S)≤_
  have hm:Measurable (fun z:Circle=>z*u):=measurable_id.mul_const u
  rw [←Measure.map_apply hm hS,map_mul_right_eq_self]
  exact actual_circle_small_real hδ
end
end R324

end

/-! ## R324.ActualRadialOscillation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Interval
noncomputable section
set_option maxHeartbeats 2200000

def oscPhase (a t:ℝ):ℂ:=cexp ((a:ℂ)*(t:ℂ)*I)
lemma oscPhase_norm (a t:ℝ):‖oscPhase a t‖=1:=by unfold oscPhase;rw [Complex.norm_exp];simp
lemma oscPhase_continuous (a:ℝ):Continuous (oscPhase a):=by unfold oscPhase;fun_prop
lemma oscPhase_deriv (a t:ℝ):HasDerivAt (oscPhase a) ((a:ℂ)*I*oscPhase a t) t:=by
  have h:HasDerivAt (fun z:ℂ=>cexp ((a:ℂ)*z*I)) (cexp ((a:ℂ)*(t:ℂ)*I)*((a:ℂ)*I)) (t:ℂ):=by
    exact ((hasDerivAt_id (t:ℂ)).const_mul (a:ℂ) |>.mul_const I |>.cexp).congr_deriv (by simp)
  convert h.comp_ofReal using 1 <;> simp [oscPhase,mul_comm]
  funext x
  simp [oscPhase,mul_comm,mul_left_comm,mul_assoc]

lemma oscPhase_sub_one_le (a t:ℝ):‖oscPhase a t-1‖≤|a| * |t|:=by
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=oscPhase a) (f' := fun x:ℝ=>(a:ℂ)*I*oscPhase a x) (a := 0) (b := t)
    (fun x _=>oscPhase_deriv a x) ((continuous_const.mul (oscPhase_continuous a)).intervalIntegrable _ _)
  have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b := t)
    (f:=fun t=>(a:ℂ)*I*oscPhase a t) (C := |a|) (fun x _=>by rw [norm_mul,norm_mul,oscPhase_norm,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one,mul_one])
  rw [h] at hh
  simpa [oscPhase] using hh

def radialOscillation (a:ℝ):ℂ:=∫t in (1:ℝ)..2,(t:ℂ)⁻¹*oscPhase a t

lemma radialOscillation_uniform (a:ℝ):‖radialOscillation a‖≤1:=by
  unfold radialOscillation
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2)
    (C:=1) (f:=fun t:ℝ=>(t:ℂ)⁻¹*oscPhase a t) (fun x hx=>by
      change x∈uIoc (1:ℝ) 2 at hx
      rw [uIoc_of_le (by norm_num: (1:ℝ)≤2)] at hx
      rw [norm_mul,norm_inv,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith [hx.1])]
      exact inv_le_one_of_one_le₀ hx.1.le)
  simpa [show (2:ℝ)-1=1 by norm_num] using h

lemma radialOscillation_decay (a:ℝ):|a| * ‖radialOscillation a‖≤3:=by
  let b:ℂ:=(a:ℂ)*I
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase a t
  let g:ℝ→ℂ:=fun t=>((t:ℂ)^2)⁻¹*oscPhase a t
  have hb:∀t∈uIcc (1:ℝ) 2,HasDerivAt f (b*f t-g t) t:=by
    intro t ht
    rw [uIcc_of_le (by norm_num:(1:ℝ)≤2)] at ht
    have hpos:0<t:=zero_lt_one.trans_le ht.1
    have hInv:HasDerivAt (fun t:ℝ=>(t:ℂ)⁻¹) (-((t:ℂ)^2)⁻¹) t:=by
      convert ((hasDerivAt_id (t:ℂ)).inv (by change (t:ℂ)≠0;exact_mod_cast hpos.ne')).comp_ofReal using 1
      · rfl
      · change -((t:ℂ)^2)⁻¹ = -1 / (t:ℂ)^2
        ring
    convert hInv.mul (oscPhase_deriv a t) using 1
    unfold f g b
    ring
  have h1:ContinuousOn f (Icc (1:ℝ) 2):=by
    apply ContinuousOn.mul _ (oscPhase_continuous a).continuousOn
    exact Complex.continuous_ofReal.continuousOn.inv₀ fun t ht=>by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
  have h2:ContinuousOn g (Icc (1:ℝ) 2):=by
    apply ContinuousOn.mul _ (oscPhase_continuous a).continuousOn
    exact (Complex.continuous_ofReal.continuousOn.pow 2).inv₀ fun t ht=>pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans_le ht.1).ne')
  have hfi:=h1.intervalIntegrable_of_Icc (μ:=volume) (by norm_num)
  have hgi:=h2.intervalIntegrable_of_Icc (μ:=volume) (by norm_num)
  have hId:=intervalIntegral.integral_eq_sub_of_hasDerivAt hb ((hfi.const_mul b).sub hgi)
  rw [intervalIntegral.integral_sub (hfi.const_mul b) hgi,intervalIntegral.integral_const_mul] at hId
  change b*radialOscillation a- (∫t in (1:ℝ)..2,g t)=f 2-f 1 at hId
  have hNorm:‖b*radialOscillation a‖=|a| * ‖radialOscillation a‖:=by
    unfold b
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
  have hI:‖∫t in (1:ℝ)..2,g t‖≤1:=by
    have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b := 2) (C := 1) (f := g) (fun t ht=>by
      change t∈uIoc (1:ℝ) 2 at ht
      rw [uIoc_of_le (by norm_num:(1:ℝ)≤2)] at ht
      unfold g
      rw [norm_mul,norm_inv,norm_pow,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith [ht.1])]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ ht.1.le))
    simpa [show (2:ℝ)-1=1 by norm_num] using h
  have hF:∀t:ℝ,1≤ t→‖f t‖≤1:=by
    intro t ht
    unfold f
    rw [norm_mul,norm_inv,oscPhase_norm,Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ ht
  rw [←hNorm,show b*radialOscillation a=f 2-f 1+(∫t in (1:ℝ)..2,g t) from by linear_combination hId]
  calc
    _ ≤ ‖f 2-f 1‖+‖∫t in (1:ℝ)..2,g t‖ := norm_add_le _ _
    _ ≤ (‖f 2‖+‖f 1‖)+‖∫t in (1:ℝ)..2,g t‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ 3 := by linarith only [hF 1 le_rfl,hF 2 (by norm_num),hI]
end
end R324

end

/-! ## R324.ActualFourierParseval -/

@[expose] public section
namespace R324
open MeasureTheory Filter Set Complex Real
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]

lemma fourier_conj_inverse (f:V→ℂ)(x:V):
    𝓕 (fun y=>conj (f y)) x=conj (𝓕⁻ f x):=by
  rw [Real.fourier_eq',Real.fourierInv_eq',←integral_conj]
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  simp only [smul_eq_mul,map_mul,←Complex.exp_conj, map_mul,Complex.conj_I,Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- Actual Parseval pairing directly from Mathlib Fourier inversion and
Fubini. This is a true Euclidean Fourier statement, not an abstract
isometry premise. The domain currently consists of integrable data whose
comparison Fourier transform is integrable. -/
theorem actual_fourier_parseval_pair {f g:V→ℂ}(hf:Integrable f)(hg:Integrable g)
    (hG:Integrable (𝓕 g))(hgc:Continuous g):
    (∫ξ,𝓕 f ξ*conj (𝓕 g ξ))=∫x,f x*conj (g x):=by
  have hConj:Integrable (fun ξ=>conj (𝓕 g ξ)):=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hG
  have hFlip:(innerₗ V).flip=innerₗ V:=by ext x y;change ⟪y,x⟫ = ⟪x,y⟫;exact real_inner_comm _ _
  have H:=VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hConj
  rw [hFlip] at H
  change (∫ξ,𝓕 f ξ*conj (𝓕 g ξ))=∫x,f x*𝓕 (fun ξ=>conj (𝓕 g ξ)) x at H
  have he:∀x,𝓕 (fun ξ=>conj (𝓕 g ξ)) x=conj (g x):=fun x=>by
    rw [fourier_conj_inverse, hgc.fourierInv_fourier_eq hg hG]
  simp_rw [he] at H
  exact H

/-- Exact squared L² equality for smooth integrable Fourier pairs. -/
theorem actual_fourier_parseval_L2 {f:V→ℂ}(hf:Integrable f)(hF:Integrable (𝓕 f))
    (hc:Continuous f)(hBound:∃M:ℝ,∀x,‖f x‖≤ M):
    (∫ξ,‖𝓕 f ξ‖^2)=∫x,‖f x‖^2:=by
  obtain ⟨M,hM⟩:=hBound
  have hConj:Integrable (fun ξ=>conj (𝓕 f ξ)):=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have hPhi:∀ξ,‖𝓕 f ξ‖≤∫x,‖f x‖:=fun ξ=>VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hI1:Integrable (fun ξ=>𝓕 f ξ*conj (𝓕 f ξ)):=by
    simpa only [mul_comm] using (hF.bdd_mul_uniform hConj.aestronglyMeasurable
      ⟨∫x,‖f x‖,fun ξ=>by simpa using hPhi ξ⟩)
  have hconjf:Integrable (fun x=>conj (f x)):=Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  have hI2:Integrable (fun x=>f x*conj (f x)):=by
    simpa only [mul_comm] using (hf.bdd_mul_uniform hconjf.aestronglyMeasurable ⟨M,fun x=>by simpa using hM x⟩)
  have hP:=congrArg Complex.re (actual_fourier_parseval_pair hf hf hF hc)
  change RCLike.re (∫ξ,𝓕 f ξ*conj (𝓕 f ξ))=RCLike.re (∫x,f x*conj (f x)) at hP
  rw [←integral_re hI1,←integral_re hI2] at hP
  simpa only [Complex.mul_conj,RCLike.re_eq_complex_re,Complex.ofReal_re,RCLike.ofReal_re,Complex.normSq_eq_norm_sq] using hP
end
end R324

end

/-! ## R324.ActualSchwartzFourier -/

@[expose] public section
namespace R324
open MeasureTheory Filter Set Complex Real Module
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]

/-- Genuine Euclidean Fourier transform sends Schwartz space into itself.
The required all-orders norm decay is built from actual Fourier derivative
identities already in Mathlib, with zero-frequency case treated separately. -/
def actualSchwartzFourier (f:SchwartzMap V ℂ):SchwartzMap V ℂ where
  toFun:=𝓕 (f:V→ℂ)
  smooth':=by
    have h:=VectorFourier.contDiff_fourierIntegral (innerSL ℝ) (N:=⊤)
      (fun k _=>f.integrable_pow_mul volume k)
    exact h
  decay':=by
    intro k n
    let B:ℝ:=(2*π*‖innerSL ℝ (E:=V)‖)^n*(2*n+2)^k*
      ∑p∈Finset.range (n+1) ×ˢ Finset.range (k+1),∫x:V,‖x‖^p.1*‖iteratedFDeriv ℝ p.2 (f:V→ℂ) x‖
    have hB:0≤ B:=by unfold B;positivity
    refine ⟨B,?_⟩
    intro x
    have h:=VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le 
      (L:=innerSL ℝ) (μ:=volume) (K:=⊤) (N:=⊤) (f.smooth' )
      (fun i j _ _=>f.integrable_pow_mul_iteratedFDeriv volume i j)
      (k:=n) (n:=k) (by simp) (by simp) x x
    have he:(innerSL ℝ (E:=V)) x x=‖x‖^2:=real_inner_self_eq_norm_sq _
    rw [he,abs_of_nonneg (sq_nonneg _),←pow_mul] at h
    have h':‖x‖^(2*k)*‖iteratedFDeriv ℝ n (𝓕 (f:V→ℂ)) x‖≤‖x‖^k*B:=by
      have hL : (innerSL ℝ (E:=V)).toLinearMap₁₂=innerₗ V := rfl
      have hcoe : f.toFun = (f:V→ℂ) := rfl
      rw [hL,hcoe] at h
      simpa only [B,mul_assoc,FourierTransform.fourier, Real.instFourierTransform] using h
    by_cases hz:‖x‖^k=0
    · rw [hz,zero_mul]
      exact hB
    · have hp:0<‖x‖^k:=lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hz)
      rw [two_mul,pow_add,mul_assoc] at h'
      exact le_of_mul_le_mul_left h' hp

@[simp] lemma actualSchwartzFourier_apply (f:SchwartzMap V ℂ)(x:V):
    actualSchwartzFourier f x=𝓕 (f:V→ℂ) x:=rfl

lemma schwartz_fourier_integrable (f:SchwartzMap V ℂ):Integrable (𝓕 (f:V→ℂ)):=
  (actualSchwartzFourier f).integrable

theorem actual_schwartz_parseval (f:SchwartzMap V ℂ):
    (∫ξ,‖𝓕 (f:V→ℂ) ξ‖^2)=∫x,‖f x‖^2:=by
  apply actual_fourier_parseval_L2 f.integrable (schwartz_fourier_integrable f) f.continuous
  obtain ⟨M,hM⟩:=f.decay' 0 0
  exact ⟨M,fun x=>by change ‖f.toFun x‖≤ M; simpa using hM x⟩
end
end R324

end

/-! ## R324.ActualShiftMultiplier -/

@[expose] public section
namespace R324
open MeasureTheory Filter Set Complex Real
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]
variable {P:Type*}[MeasurableSpace P]

def shiftConvolution (ν:Measure P)(h:P→ℂ)(z:P→V)(f:V→ℂ)(x:V):ℂ:=
  ∫p,h p*f (x-z p) ∂ν

def shiftMultiplier (ν:Measure P)(h:P→ℂ)(z:P→V)(w:V):ℂ:=
  ∫p,h p*cexp (↑(-2*π*⟪z p,w⟫)*I) ∂ν

lemma shiftConvolution_pair_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f):
    Integrable (fun p:P×V=>h p.1*f (p.2-z p.1)) (ν.prod volume):=by
  have hm:Measurable (fun p:P×V=>h p.1*f (p.2-z p.1)):=
    (hmh.comp measurable_fst).mul (hmf.comp (measurable_snd.sub (hmz.comp measurable_fst)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨Eventually.of_forall (fun p=>(hf.comp_sub_right (z p)).const_mul (h p)),?_⟩
  change Integrable (fun p=>∫y:V,‖h p*f (y-z p)‖) ν
  have he:∀p:P,(∫y:V,‖h p*f (y-z p)‖)=‖h p‖*(∫y:V,‖f y‖):=by
    intro p
    simp only [norm_mul,integral_const_mul]
    rw [show (∫y:V,‖f (y-z p)‖)=∫y:V,‖f y‖ from integral_sub_right_eq_self (fun y=>‖f y‖) (z p)]
  simp_rw [he]
  exact hh.norm.mul_const _

lemma shiftConvolution_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f):
    Integrable (shiftConvolution ν h z f):=
  (shiftConvolution_pair_integrable ν hmh hh hmz hmf hf).integral_prod_right

lemma shiftConvolution_bound (ν:Measure P)(h:P→ℂ)(z:P→V)(f:V→ℂ)
    (hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:V):
    ‖shiftConvolution ν h z f x‖≤ M*(∫p,‖h p‖ ∂ν):=by
  unfold shiftConvolution
  have hI:Integrable (fun p=>h p*f (x-z p)) ν:=by
    simpa only [mul_comm,Function.comp_def,Pi.sub_apply] using hh.bdd_mul_uniform (hmf.comp (measurable_const.sub hmz)).aestronglyMeasurable
      ⟨M,fun p=>hM _⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono hI.norm (hh.norm.const_mul M)
  intro p
  change ‖h p*f (x-z p)‖≤ M*‖h p‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)

lemma shiftConvolution_continuous (ν:Measure P){h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hh:Integrable h ν)(hmz:Measurable z)(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    Continuous (shiftConvolution ν h z f):=by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ (hh.norm.mul_const M)
  · exact Eventually.of_forall (fun p=>((hf.continuousAt.comp (continuousAt_id.sub continuousAt_const)).const_mul _))
  · filter_upwards with y
    exact hh.aestronglyMeasurable.mul (hf.measurable.comp (measurable_const.sub hmz)).aestronglyMeasurable
  · filter_upwards with y
    exact Eventually.of_forall (fun p=>by rw [norm_mul];exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

lemma shiftMultiplier_measurable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}
    (hmh:Measurable h)(hmz:Measurable z):Measurable (shiftMultiplier ν h z):=by
  have hInner:Measurable (fun p:V×P=>⟪z p.2,p.1⟫):=
    continuous_inner.measurable.comp ((hmz.comp measurable_snd).prodMk measurable_fst)
  have hReal:Measurable (fun p:V×P=>-2*π*⟪z p.2,p.1⟫):=measurable_const.mul hInner
  have hComplex:Measurable (fun p:V×P=>(((-2*π*⟪z p.2,p.1⟫):ℝ):ℂ)*I):=
    (Complex.continuous_ofReal.measurable.comp hReal).mul_const I
  have H:Measurable (fun p:V×P=>h p.2*cexp (↑(-2*π*⟪z p.2,p.1⟫)*I)):=
    (hmh.comp measurable_snd).mul (continuous_exp.measurable.comp hComplex)
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable

lemma shiftMultiplier_bound (ν:Measure P){h:P→ℂ}{z:P→V}(w:V):
    ‖shiftMultiplier ν h z w‖≤∫p,‖h p‖ ∂ν:=by
  unfold shiftMultiplier
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun p=>by
    change ‖h p*cexp (↑(-2*π*⟪z p,w⟫)*I)‖=‖h p‖
    rw [norm_mul,Complex.norm_exp];simp))

/-- Literal Euclidean Fourier multiplier identity for averages of
translated functions against an arbitrary integrable complex weight.
All parameter integrability, Fubini and Haar change of variable explicit. -/
theorem actual_shiftConvolution_fourier (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hmf:Measurable f)(hf:Integrable f)(w:V):
    𝓕 (shiftConvolution ν h z f) w=shiftMultiplier ν h z w*𝓕 f w:=by
  let E:V→ℂ:=fun x=>cexp (↑(-2*π*⟪x,w⟫)*I)
  have hE:Continuous E:=by fun_prop
  have hEn:∀x,‖E x‖=1:=by intro x;unfold E;rw [Complex.norm_exp];simp
  have hEa:∀x y,E (x+y)=E x*E y:=by
    intro x y
    unfold E
    rw [←Complex.exp_add,inner_add_left]
    congr 1
    push_cast
    ring
  rw [Real.fourier_eq']
  change (∫x,E x*(∫p,h p*f (x-z p) ∂ν))=shiftMultiplier ν h z w*𝓕 f w
  simp_rw [←integral_const_mul]
  have hI:Integrable (fun p:P×V=>E p.2*(h p.1*f (p.2-z p.1))) (ν.prod volume):=by
    simpa only [mul_comm,Function.comp_def] using (shiftConvolution_pair_integrable ν hmh hh hmz hmf hf).bdd_mul_uniform
      (hE.measurable.comp measurable_snd).aestronglyMeasurable ⟨1,fun p=>le_of_eq (hEn _)⟩
  rw [←integral_prod_symm _ hI,integral_prod _ hI]
  have he:∀p,(∫x,E x*(h p*f (x-z p)))=h p*E (z p)*𝓕 f w:=by
    intro p
    calc
      _=∫x:V,E (x+z p)*(h p*f ((x+z p)-z p)):= (integral_add_right_eq_self _ _).symm
      _=∫x:V,(h p*E (z p))*(E x*f x):=by
        apply integral_congr_ae (Eventually.of_forall _)
        intro x
        rw [add_sub_cancel_right,hEa]
        ring
      _=_:=by rw [integral_const_mul,Real.fourier_eq'];rfl
  simp_rw [he,integral_mul_const]
  rfl

/-- Exact L² identity for a bounded continuous input with integrable
Fourier transform under a genuine finite translation receiver. -/
theorem actual_shiftConvolution_L2 (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hf:Integrable f)(hfc:Continuous f)
    (hF:Integrable (𝓕 f))(hBound:∃M:ℝ,∀x,‖f x‖≤ M):
    (∫x,‖shiftConvolution ν h z f x‖^2)=∫w,‖shiftMultiplier ν h z w‖^2*‖𝓕 f w‖^2:=by
  obtain ⟨M,hM⟩:=hBound
  have hA:Integrable (shiftConvolution ν h z f):=shiftConvolution_integrable ν hmh hh hmz hfc.measurable hf
  have hAc:Continuous (shiftConvolution ν h z f):=shiftConvolution_continuous ν hh hmz hfc hM
  have hAB:∃B:ℝ,∀x,‖shiftConvolution ν h z f x‖≤ B:=
    ⟨M*(∫p,‖h p‖ ∂ν),shiftConvolution_bound ν h z f hh hmz hfc.measurable hM⟩
  have hEq:∀w,𝓕 (shiftConvolution ν h z f) w=shiftMultiplier ν h z w*𝓕 f w:=
    actual_shiftConvolution_fourier ν hmh hh hmz hfc.measurable hf
  have hAf:Integrable (𝓕 (shiftConvolution ν h z f)):=by
    change Integrable (fun w=>𝓕 (shiftConvolution ν h z f) w)
    simp_rw [hEq]
    exact hF.bdd_mul_uniform (shiftMultiplier_measurable ν hmh hmz).aestronglyMeasurable ⟨_,shiftMultiplier_bound ν⟩
  have hP:=(actual_fourier_parseval_L2 hA hAf hAc hAB).symm
  simpa only [hEq,norm_mul,mul_pow] using hP
end
end R324

end

/-! ## R324.ActualMultiplierSquare -/

@[expose] public section
namespace R324
open MeasureTheory Filter Set Complex Real Finset
open scoped ENNReal NNReal Topology FourierTransform RealInnerProductSpace Complex ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][MeasurableSpace V][BorelSpace V]
  [FiniteDimensional ℝ V]
variable {I P:Type*}[MeasurableSpace P]

lemma shiftConvolution_square_integrable (ν:Measure P)[SigmaFinite ν]{h:P→ℂ}{z:P→V}{f:V→ℂ}
    (hmh:Measurable h)(hh:Integrable h ν)(hmz:Measurable z)(hf:Integrable f)(hfc:Continuous f)
    {M:ℝ}(hM:∀x,‖f x‖≤ M):
    Integrable (fun x=>‖shiftConvolution ν h z f x‖^2):=by
  have hi:Integrable (fun x=>‖shiftConvolution ν h z f x‖):=
    (shiftConvolution_integrable ν hmh hh hmz hfc.measurable hf).norm
  have hB:=shiftConvolution_bound ν h z f hh hmz hfc.measurable hM
  simpa only [pow_two] using hi.bdd_mul_uniform hi.aestronglyMeasurable
    ⟨_,fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hB x⟩

/-- Actual finite Euclidean square-function receiver: a pointwise bound
on the genuine convolution Fourier multipliers controls the spatial
square sum with exactly the same constant. -/
theorem actual_shift_multiplier_square_bound (S:Finset I)(ν:I→Measure P)
    [∀ i,SigmaFinite (ν i)](h:I→P→ℂ)(z:I→P→V)
    (hmh:∀i∈S,Measurable (h i))(hh:∀i∈S,Integrable (h i) (ν i))
    (hmz:∀i∈S,Measurable (z i))(f:SchwartzMap V ℂ)
    {B:ℝ}(hB:∀w:V,∑i∈S,‖shiftMultiplier (ν i) (h i) (z i) w‖^2≤ B):
    (∫x,∑i∈S,‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2)≤ B*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hBound:∀x,‖f x‖≤ M:=fun x=>by change ‖f.toFun x‖≤ M; simpa using hM x
  have hI:∀i∈S,Integrable (fun x=>‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2):=
    fun i hi=>shiftConvolution_square_integrable _ (hmh i hi) (hh i hi) (hmz i hi) f.integrable f.continuous hBound
  have hFi:Integrable (fun w=>‖𝓕 (f:V→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hFbound:∀w,‖𝓕 (f:V→ℂ) w‖≤∫x,‖f x‖:=fun w=>VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  have hF2:Integrable (fun w=>‖𝓕 (f:V→ℂ) w‖^2):=by
    simpa only [pow_two] using hFi.bdd_mul_uniform hFi.aestronglyMeasurable
      ⟨_,fun w=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hFbound w⟩
  have hJ:∀i∈S,Integrable (fun w=>‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2):=by
    intro i hi
    have hm:AEStronglyMeasurable (fun w:V=>‖shiftMultiplier (ν i) (h i) (z i) w‖^2) volume:=((shiftMultiplier_measurable (ν i) (hmh i hi) (hmz i hi)).norm.pow_const (2:ℕ)).aestronglyMeasurable
    refine hF2.bdd_mul_uniform hm ⟨(∫p,‖h i p‖ ∂ν i)^2,fun w=>?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (shiftMultiplier_bound (ν i) w) 2
  rw [integral_finsetSum S hI]
  have he:∀i∈S,(∫x,‖shiftConvolution (ν i) (h i) (z i) (f:V→ℂ) x‖^2)=
      ∫w,‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2:=fun i hi=>
    actual_shiftConvolution_L2 _ (hmh i hi) (hh i hi) (hmz i hi) f.integrable f.continuous
      (schwartz_fourier_integrable f) ⟨M,hBound⟩
  rw [Finset.sum_congr rfl he,←integral_finsetSum S hJ,←actual_schwartz_parseval f,←integral_const_mul]
  apply integral_mono (integrable_finsetSum S hJ) (hF2.const_mul B)
  intro w
  change (∑i∈S,‖shiftMultiplier (ν i) (h i) (z i) w‖^2*‖𝓕 (f:V→ℂ) w‖^2)≤_
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hB w) (sq_nonneg _)
end
end R324

end

/-! ## R324.ActualAngularMultiplierDecay -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000

lemma radialOscillation_measurable:Measurable radialOscillation:=by
  unfold radialOscillation
  simp_rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2)]
  have h:Measurable (fun p:ℝ×ℝ=>(p.2:ℂ)⁻¹*oscPhase p.1 p.2):=
    (Complex.continuous_ofReal.measurable.comp measurable_snd).inv.mul
      (show Measurable (fun p:ℝ×ℝ=>oscPhase p.1 p.2) by unfold oscPhase;fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (1:ℝ) 2))).measurable

lemma radialOscillation_sub_zero_le (a:ℝ):‖radialOscillation a-radialOscillation 0‖≤|a|:=by
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase a t
  let g:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase 0 t
  have hC(b:ℝ):ContinuousOn (fun t:ℝ=>(t:ℂ)⁻¹*oscPhase b t) (Icc (1:ℝ) 2):=
    (Complex.continuous_ofReal.continuousOn.inv₀ fun t ht=>by exact_mod_cast (zero_lt_one.trans_le ht.1).ne').mul
      (oscPhase_continuous b).continuousOn
  have hf:IntervalIntegrable f volume 1 2:=(hC a).intervalIntegrable_of_Icc (by norm_num)
  have hg:IntervalIntegrable g volume 1 2:=(hC 0).intervalIntegrable_of_Icc (by norm_num)
  change ‖(∫t in (1:ℝ)..2,f t)-(∫t in (1:ℝ)..2,g t)‖≤_
  rw [←intervalIntegral.integral_sub hf hg]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2) (C:=|a|) (f:=fun t=>f t-g t)
    (fun t ht=>by
      change t∈uIoc (1:ℝ) 2 at ht
      rw [uIoc_of_le (by norm_num:(1:ℝ)≤2)] at ht
      have hp:0<t:=zero_lt_one.trans ht.1
      change ‖(t:ℂ)⁻¹*oscPhase a t-(t:ℂ)⁻¹*oscPhase 0 t‖≤|a|
      rw [←mul_sub,show oscPhase 0 t=1 by simp [oscPhase],norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left (oscPhase_sub_one_le a t) (inv_nonneg.mpr hp.le)).trans_eq ?_
      rw [abs_of_pos hp]
      field_simp)
  simpa [show (2:ℝ)-1=1 by norm_num] using h

lemma angularProjection_measurable (w:ℂ):Measurable (fun z:Circle=>((z:ℂ)*w).re):=
  Complex.continuous_re.measurable.comp (((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).mul continuous_const).measurable)

lemma angularProjection_abs_le_one (w:ℂ)(hw:‖w‖=1)(z:Circle):|((z:ℂ)*w).re|≤1:=by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Circle.norm_coe,hw,one_mul])

def angularAnnulusMultiplier (K:Circle→ℂ)(s:ℝ)(w:ℂ):ℂ:=
  ∫z,K z*radialOscillation (s*((z:ℂ)*w).re) ∂circleProb

lemma angularAnnulusMultiplier_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Integrable (fun z=>K z*radialOscillation (s*((z:ℂ)*w).re)) circleProb:=by
  have hm:Measurable (fun z:Circle=>radialOscillation (s*((z:ℂ)*w).re)):=
    radialOscillation_measurable.comp (measurable_const.mul (angularProjection_measurable w))
  simpa only [mul_comm] using hK.bdd_mul_uniform hm.aestronglyMeasurable ⟨1,fun z=>radialOscillation_uniform _⟩

/-- Actual mean-zero low-frequency cancellation. -/
theorem angularAnnulusMultiplier_low {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(s:ℝ)(w:ℂ)(hw:‖w‖=1):
    ‖angularAnnulusMultiplier K s w‖≤|s| * (∫z,‖K z‖ ∂circleProb):=by
  have hI:=angularAnnulusMultiplier_integrable hK s w
  have hB:Integrable (fun z=>K z*radialOscillation 0) circleProb:=hK.mul_const _
  have he:angularAnnulusMultiplier K s w=
      ∫z,K z*(radialOscillation (s*((z:ℂ)*w).re)-radialOscillation 0) ∂circleProb:=by
    simp_rw [mul_sub]
    rw [integral_sub hI hB,integral_mul_const,hZero,zero_mul,sub_zero]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono ((hI.sub hB).norm.congr (Eventually.of_forall fun z=>by simp [mul_sub]))
    (hK.norm.const_mul |s|)
  intro z
  change ‖K z*(radialOscillation (s*((z:ℂ)*w).re)-radialOscillation 0)‖≤|s| * ‖K z‖
  rw [norm_mul,mul_comm |s|]
  refine mul_le_mul_of_nonneg_left ((radialOscillation_sub_zero_le _).trans ?_) (norm_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (angularProjection_abs_le_one w hw z)

/-- Actual angular square bound from arc density and radial oscillation.
The split δ=s^{-2/3} reproduces the DHL exponent -1/3 without any
unproved geometric distribution estimate. -/
theorem actual_angular_radial_square {s:ℝ}(hs:1≤ s)(w:ℂ)(hw:‖w‖=1):
    (∫⁻z,ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2) ∂circleProb)≤
      ENNReal.ofReal (10*s^(-2/3:ℝ)):=by
  have hs0:0<s:=zero_lt_one.trans_le hs
  let δ:=s^(-2/3:ℝ)
  have hδ:0<δ:=Real.rpow_pos_of_pos hs0 _
  let A:Set Circle:={z|abs (((z:ℂ)*w).re)≤δ}
  have hA:MeasurableSet A:=measurableSet_le (angularProjection_measurable w).abs measurable_const
  have hAM:circleProb A≤ ENNReal.ofReal δ:=actual_circle_small_dot w hw hδ.le
  have hRad:∀z:Circle,z∉A→‖radialOscillation (s*((z:ℂ)*w).re)‖^2≤9*δ:=by
    intro z hz
    have hZ:δ < |((z:ℂ)*w).re|:=lt_of_not_ge hz
    have hr:=radialOscillation_decay (s*((z:ℂ)*w).re)
    rw [abs_mul,abs_of_pos hs0] at hr
    have hN:‖radialOscillation (s*((z:ℂ)*w).re)‖≤3/(s*δ):=
      (le_div_iff₀ (mul_pos hs0 hδ)).2 (by
        calc
          _=s*δ*‖radialOscillation (s*((z:ℂ)*w).re)‖:=by ring
          _≤ s * |((z:ℂ)*w).re| *‖radialOscillation (s*((z:ℂ)*w).re)‖:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ.le hs0.le) (norm_nonneg _)
          _≤3:=hr)
    have hE:(3/(s*δ))^2=9*δ:=by
      have hp:s*δ=s^(1/3:ℝ):=by unfold δ;nth_rw 1 [←Real.rpow_one s];rw [←Real.rpow_add hs0];congr 1;ring
      rw [hp,div_pow,←Real.rpow_natCast (s^(1/3:ℝ)) 2,←Real.rpow_mul hs0.le]
      -- inverse power normalization
      unfold δ
      rw [div_eq_mul_inv,←Real.rpow_neg hs0.le]
      congr 2 <;> norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq hE
  have hPoint:∀z:Circle,ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2)≤
      A.indicator (fun _=>1:Circle→ℝ≥0∞) z + ENNReal.ofReal (9*δ):=by
    intro z
    by_cases hz:z∈A
    · rw [Set.indicator_of_mem hz]
      apply le_trans _ le_self_add
      exact ENNReal.ofReal_le_one.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (radialOscillation_uniform _) 2)
    · rw [Set.indicator_of_notMem hz,zero_add]
      exact ENNReal.ofReal_le_ofReal (hRad z hz)
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hA),lintegral_indicator hA]
  have hAint:(∫⁻_z:Circle,1 ∂circleProb.restrict A)=circleProb A:=by
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [hAint,lintegral_const,measure_univ,mul_one]
  refine (add_le_add_left hAM _).trans_eq ?_
  rw [←ENNReal.ofReal_add hδ.le (by positivity)]
  congr 1
  change δ+9*δ=10*δ
  ring
end
end R324

end

/-! ## R324.ActualAngularMultiplierHigh -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1800000

theorem actual_angularAnnulusMultiplier_high {K:Circle→ℂ}(hmK:Measurable K)
    {s:ℝ}(hs:1≤ s)(w:ℂ)(hw:‖w‖=1):
    ENNReal.ofReal ‖angularAnnulusMultiplier K s w‖≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ)*
        (ENNReal.ofReal (10*s^(-2/3:ℝ)))^(1/2:ℝ):=by
  let F:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖K z‖
  let G:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal ‖radialOscillation (s*((z:ℂ)*w).re)‖
  have hF:Measurable F:=hmK.norm.ennreal_ofReal
  have hG:Measurable G:=(radialOscillation_measurable.comp (measurable_const.mul (angularProjection_measurable w))).norm.ennreal_ofReal
  have hH:(2:ℝ).HolderConjugate 2:=Real.HolderConjugate.two_two
  have hHolder:=ENNReal.lintegral_mul_le_Lp_mul_Lq circleProb hH hF.aemeasurable hG.aemeasurable
  have hM:(∫⁻z,F z*G z ∂circleProb)≤(∫⁻z,(F z)^(2:ℝ) ∂circleProb)^(1/2:ℝ)*
      (∫⁻z,(G z)^(2:ℝ) ∂circleProb)^(1/2:ℝ):=hHolder
  have hF2:∀z,F z^(2:ℝ)=ENNReal.ofReal (‖K z‖^2):=by
    intro z
    unfold F
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hG2:∀z,G z^(2:ℝ)=ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2):=by
    intro z
    unfold G
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  simp_rw [hF2,hG2] at hM
  have hK:ENNReal.ofReal ‖angularAnnulusMultiplier K s w‖≤∫⁻z,F z*G z ∂circleProb:=by
    rw [ofReal_norm,angularAnnulusMultiplier]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z=>?_ )
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
  have hS:=ENNReal.rpow_le_rpow (actual_angular_radial_square hs w hw) (by norm_num:0≤(1/2:ℝ))
  exact hK.trans (hM.trans (mul_le_mul_right hS _))
end
end R324

end

/-! ## R324.ActualCirclePairDensity -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1700000

lemma unit_mul_conj_eq_one {u:ℂ}(hu:‖u‖=1):u*conj u=1:=by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

lemma unit_conj_eq_inv {u:ℂ}(hu:‖u‖=1):conj u=u⁻¹:=by
  have hn:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  apply (mul_right_cancel₀ hn)
  rw [mul_comm (conj u),unit_mul_conj_eq_one hu,inv_mul_cancel₀ hn]

/-- Exact chord-product identity behind the conditional pair density.
It avoids differentiating the angular projection near its endpoints. -/
lemma unit_real_difference_chord_product {u v:ℂ}(hu:‖u‖=1)(hv:‖v‖=1):
    2 * |u.re-v.re|=‖u-v‖*‖u*v-1‖:=by
  have hn:u≠0:=by intro h;rw [h,norm_zero] at hu;norm_num at hu
  have hm:v≠0:=by intro h;rw [h,norm_zero] at hv;norm_num at hv
  have he:((2*(u.re-v.re):ℝ):ℂ)*(u*v)=(u-v)*(u*v-1):=by
    have hr:((2*u.re:ℝ):ℂ)=u+conj u:=by apply Complex.ext <;> simp <;> ring
    have hs:((2*v.re:ℝ):ℂ)=v+conj v:=by apply Complex.ext <;> simp <;> ring
    have hr':((2*(u.re-v.re):ℝ):ℂ)=((2*u.re:ℝ):ℂ)-((2*v.re:ℝ):ℂ):=by push_cast;ring
    rw [hr',hr,hs,unit_conj_eq_inv hu,unit_conj_eq_inv hv]
    field_simp [hn,hm]
    <;> ring
  have hh:=congrArg norm he
  rw [norm_mul,norm_mul,hu,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),norm_mul] at hh
  simpa using hh

lemma circle_pair_sublevel_subset (w:ℂ)(hw:‖w‖=1)(y:Circle){δ:ℝ}(hδ:0≤δ):
    {z:Circle| abs (((z:ℂ)*w).re-((y:ℂ)*w).re) ≤ δ} ⊆
      {z:Circle| abs (((z:ℂ)*(w*conj ((y:ℂ)*w)*I)).re) ≤ Real.sqrt (2*δ)} ∪
      {z:Circle| abs (((z:ℂ)*(w*((y:ℂ)*w)*I)).re) ≤ Real.sqrt (2*δ)}:=by
  intro z hz
  let u:ℂ:=(z:ℂ)*w
  let v:ℂ:=(y:ℂ)*w
  have hu:‖u‖=1:=by unfold u;rw [norm_mul,Circle.norm_coe,hw,one_mul]
  have hv:‖v‖=1:=by unfold v;rw [norm_mul,Circle.norm_coe,hw,one_mul]
  have hP:‖u-v‖*‖u*v-1‖≤2*δ:=by
    rw [←unit_real_difference_chord_product hu hv]
    exact mul_le_mul_of_nonneg_left hz (by norm_num)
  have hAlt:‖u-v‖≤ Real.sqrt (2*δ)∨‖u*v-1‖≤ Real.sqrt (2*δ):=by
    by_contra h
    push_neg at h
    have hPos:0<‖u-v‖:=lt_of_le_of_lt (Real.sqrt_nonneg _) h.1
    have hh:Real.sqrt (2*δ)*Real.sqrt (2*δ)<‖u-v‖*‖u*v-1‖:=
      (mul_le_mul_of_nonneg_right h.1.le (Real.sqrt_nonneg _)).trans_lt (mul_lt_mul_of_pos_left h.2 hPos)
    rw [←pow_two,Real.sq_sqrt (by positivity)] at hh
    exact (not_lt_of_ge hP) hh
  rcases hAlt with h|h
  · left
    have he:u*conj v*I=(u-v)*conj v*I+I:=by
      have hv1:=unit_mul_conj_eq_one hv
      calc
        _=(u-v)*conj v*I+(v*conj v)*I:=by ring
        _=_:=by rw [hv1,one_mul]
    change |((z:ℂ)*(w*conj v*I)).re|≤_
    have hAssoc:(z:ℂ)*(w*conj v*I)=u*conj v*I:=by unfold u;ring
    rw [hAssoc]
    rw [he,Complex.add_re,Complex.I_re,add_zero]
    have hN:‖(u-v)*conj v*I‖=‖u-v‖:=by rw [norm_mul,norm_mul,Complex.norm_conj,hv,Complex.norm_I,mul_one,mul_one]
    exact (Complex.abs_re_le_norm _).trans (hN.trans_le h)
  · right
    have he:u*v*I=(u*v-1)*I+I:=by ring
    change |((z:ℂ)*(w*v*I)).re|≤_
    have hAssoc:(z:ℂ)*(w*v*I)=u*v*I:=by unfold u;ring
    rw [hAssoc]
    rw [he,Complex.add_re,Complex.I_re,add_zero]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,Complex.norm_I,mul_one];exact h)

/-- Actual conditional Haar small-difference bound. Uniform in the
second point, including angular projection endpoints. -/
theorem actual_circle_pair_small (w:ℂ)(hw:‖w‖=1)(y:Circle){δ:ℝ}(hδ:0≤δ):
    circleProb {z:Circle| abs (((z:ℂ)*w).re-((y:ℂ)*w).re) ≤ δ}≤
      ENNReal.ofReal (2*Real.sqrt (2*δ)):=by
  have h1:‖w*conj ((y:ℂ)*w)*I‖=1:=by
    rw [norm_mul,norm_mul,Complex.norm_conj,norm_mul,Circle.norm_coe,hw,Complex.norm_I];norm_num
  have h2:‖w*((y:ℂ)*w)*I‖=1:=by
    rw [norm_mul,norm_mul,norm_mul,Circle.norm_coe,hw,Complex.norm_I];norm_num
  refine (measure_mono (circle_pair_sublevel_subset w hw y hδ)).trans ?_
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (actual_circle_small_dot _ h1 (Real.sqrt_nonneg _))
    (actual_circle_small_dot _ h2 (Real.sqrt_nonneg _))).trans_eq ?_
  rw [←ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  congr 1
  ring
end
end R324

end

/-! ## R324.ActualProjectedPhase -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 3200000

def projectedPhaseAverage (K:Circle→ℂ)(s:ℝ)(w:ℂ)(t:ℝ):ℂ:=
  ∫z,K z*oscPhase (s*((z:ℂ)*w).re) t ∂circleProb

lemma oscPhase_mul_conj (a b t:ℝ):oscPhase a t*conj (oscPhase b t)=oscPhase (a-b) t:=by
  unfold oscPhase
  rw [←Complex.exp_conj,←Complex.exp_add]
  congr 1
  simp
  push_cast
  ring

lemma projectedPhaseAverage_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ)(t:ℝ):
    Integrable (fun z=>K z*oscPhase (s*((z:ℂ)*w).re) t) circleProb:=by
  have hm:Measurable (fun z:Circle=>oscPhase (s*((z:ℂ)*w).re) t):=
    (show Continuous (fun a:ℝ=>oscPhase a t) by unfold oscPhase;fun_prop).measurable.comp
      (measurable_const.mul (angularProjection_measurable w))
  simpa only [mul_comm] using hK.bdd_mul_uniform hm.aestronglyMeasurable ⟨1,fun z=>le_of_eq (oscPhase_norm _ _)⟩

lemma oscPhase_joint_continuous:Continuous (fun p:ℝ×ℝ=>oscPhase p.1 p.2):=by
  unfold oscPhase
  exact continuous_exp.comp (((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)

lemma projectedPhaseAverage_continuous {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Continuous (projectedPhaseAverage K s w):=by
  apply continuous_iff_continuousAt.mpr
  intro t
  unfold projectedPhaseAverage
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hK.norm
  · exact Eventually.of_forall (fun z=>(continuous_const.mul (oscPhase_continuous (s*((z:ℂ)*w).re))).continuousAt)
  · exact Eventually.of_forall (fun u=>(projectedPhaseAverage_integrable hK s w u).aestronglyMeasurable)
  · exact Eventually.of_forall (fun u=>Eventually.of_forall fun z=>by rw [norm_mul,oscPhase_norm,mul_one])

lemma projectedPhaseAverage_measurable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Measurable (projectedPhaseAverage K s w):=(projectedPhaseAverage_continuous hK s w).measurable

lemma projectedPhaseAverage_bound {K:Circle→ℂ}(s:ℝ)(w:ℂ)(t:ℝ):
    ‖projectedPhaseAverage K s w t‖≤∫z,‖K z‖ ∂circleProb:=by
  unfold projectedPhaseAverage
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall fun z=>by
    change ‖K z*oscPhase (s*((z:ℂ)*w).re) t‖=‖K z‖
    rw [norm_mul,oscPhase_norm,mul_one]))

lemma projectedPhaseAverage_cancel {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(s t:ℝ)(w:ℂ)(hw:‖w‖=1):
    ‖projectedPhaseAverage K s w t‖≤ abs s*abs t*(∫z,‖K z‖ ∂circleProb):=by
  have hI:=projectedPhaseAverage_integrable hK s w t
  have he:projectedPhaseAverage K s w t=∫z,K z*(oscPhase (s*((z:ℂ)*w).re) t-1) ∂circleProb:=by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hI hK,hZero,sub_zero]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono ((hI.sub hK).norm.congr (Eventually.of_forall fun z=>by simp [mul_sub]))
    (hK.norm.const_mul _)
  intro z
  change ‖K z*(oscPhase (s*((z:ℂ)*w).re) t-1)‖≤ abs s*abs t*‖K z‖
  rw [norm_mul,mul_comm (abs s*abs t)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (oscPhase_sub_one_le _ t).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (angularProjection_abs_le_one w hw z)) (abs_nonneg _)

lemma projectedPhaseAverage_square (K:Circle→ℂ)(hmK:Measurable K)(hK:Integrable K circleProb)
    (s:ℝ)(w:ℂ)(t:ℝ):
    projectedPhaseAverage K s w t*conj (projectedPhaseAverage K s w t)=
      ∫p:Circle×Circle,K p.1*conj (K p.2)*oscPhase (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) t ∂circleProb.prod circleProb:=by
  let f:Circle→ℂ:=fun z=>K z*oscPhase (s*((z:ℂ)*w).re) t
  have hf:Integrable f circleProb:=projectedPhaseAverage_integrable hK s w t
  have hcf:Integrable (fun z=>conj (f z)) circleProb:=Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  change (∫z,f z ∂circleProb)*conj (∫z,f z ∂circleProb)=_
  rw [←integral_conj]
  have hs:(∫z,f z ∂circleProb)*(∫z,conj (f z) ∂circleProb)=
      ∫p:Circle×Circle,f p.1*conj (f p.2) ∂circleProb.prod circleProb:=by
    rw [integral_prod _ (hf.mul_prod hcf)]
    simp_rw [integral_const_mul,integral_mul_const]
  rw [hs]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p
  unfold f
  rw [map_mul]
  have hEq:oscPhase (s*((p.1:ℂ)*w).re) t*conj (oscPhase (s*((p.2:ℂ)*w).re) t)=
      oscPhase (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) t:=by rw [oscPhase_mul_conj,mul_sub]
  calc
    _=K p.1*conj (K p.2)*(oscPhase (s*((p.1:ℂ)*w).re) t*conj (oscPhase (s*((p.2:ℂ)*w).re) t)):=by ring
    _=_:=by rw [hEq]

end
end R324

end

/-! ## R324.ActualEuclideanAnnulusMultiplier -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

abbrev Plane:=EuclideanSpace ℝ (Fin 2)
def euclideanCircle (z:Circle):Plane:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![(z:ℂ).re,(z:ℂ).im]
def planeComplex (ξ:Plane):ℂ:=⟨ξ 0,ξ 1⟩
lemma planeComplex_norm (ξ:Plane):‖planeComplex ξ‖=‖ξ‖:=by
  apply sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ),Fin.sum_univ_two]
  simp [planeComplex,Real.norm_eq_abs,sq_abs,pow_two]
lemma circle_inner_planeComplex (z:Circle)(ξ:Plane):⟪euclideanCircle z,ξ⟫=((z:ℂ)*conj (planeComplex ξ)).re:=by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [euclideanCircle,planeComplex,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

def annulusParamMeasure:Measure (Circle×ℝ):=circleProb.prod (volume.restrict (Ioc (1:ℝ) 2))
def annulusWeight (K:Circle→ℂ)(p:Circle×ℝ):ℂ:=K p.1*(p.2:ℂ)⁻¹
def annulusShift (R:ℝ)(p:Circle×ℝ):Plane:=(R*p.2)•euclideanCircle p.1

lemma annulusWeight_measurable {K:Circle→ℂ}(hK:Measurable K):Measurable (annulusWeight K):=
  (hK.comp measurable_fst).mul ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv)
lemma annulusWeight_integrable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    Integrable (annulusWeight K) annulusParamMeasure:=by
  have hi:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Ioc (1:ℝ) 2)):=by
    apply (integrable_const (1:ℝ)).mono' (Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable) -- bounded radial domain
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖≤1
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1])]
    exact inv_le_one_of_one_le₀ hr.1.le
  exact hK.mul_prod hi
lemma annulusShift_measurable (R:ℝ):Measurable (annulusShift R):=by
  unfold annulusShift euclideanCircle
  apply (measurable_const.mul measurable_snd).smul
  apply ((PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable.comp _)
  exact measurable_pi_iff.mpr (fun i=>by
    fin_cases i
    · exact (Complex.continuous_re.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable.comp measurable_fst
    · exact (Complex.continuous_im.comp (show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val)).measurable.comp measurable_fst)

def actualAnnularSymbol (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℂ:=
  shiftMultiplier annulusParamMeasure (annulusWeight K) (annulusShift R) ξ

/-- Actual Fourier annular symbol equals the previous angular oscillatory
integral, including the Fourier 2π phase, radial weight dr/r, and unit
frequency direction. -/
theorem annularSymbol_angular_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    actualAnnularSymbol K R ξ=
      angularAnnulusMultiplier K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=by
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hw:∀z:Circle,(2*π*R*‖ξ‖)*((z:ℂ)*w).re= -2*π*R*⟪euclideanCircle z,ξ⟫:=by
    intro z
    rw [circle_inner_planeComplex]
    unfold w
    -- division by a positive real is real scalar multiplication
    have he:(z:ℂ)*(-conj (planeComplex ξ)/(‖ξ‖:ℂ))=-(z*conj (planeComplex ξ))*(↑‖ξ‖:ℂ)⁻¹:=by
      rw [div_eq_mul_inv]
      ring
    rw [he,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    field_simp [hξ.ne']
    <;> ring
  unfold actualAnnularSymbol shiftMultiplier angularAnnulusMultiplier
  have hm:Measurable (fun p:Circle×ℝ=>cexp (↑(-2*π*⟪annulusShift R p,ξ⟫)*I)):=by
    have he:Measurable (fun p:Circle×ℝ=>⟪annulusShift R p,ξ⟫):=
      continuous_inner.measurable.comp ((annulusShift_measurable R).prodMk measurable_const)
    exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul he)).mul_const I)
  have hi:Integrable (fun p:Circle×ℝ=>annulusWeight K p*cexp (↑(-2*π*⟪annulusShift R p,ξ⟫)*I)) annulusParamMeasure:=by
    simpa only [mul_comm] using (annulusWeight_integrable hmK hK).bdd_mul_uniform hm.aestronglyMeasurable ⟨1,fun p=>by rw [Complex.norm_exp];simp⟩
  rw [annulusParamMeasure,integral_prod _ hi]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change (∫r in Ioc (1:ℝ) 2,annulusWeight K (z,r)*cexp (↑(-2*π*⟪annulusShift R (z,r),ξ⟫)*I))=
      K z*radialOscillation ((2*π*R*‖ξ‖)*((z:ℂ)*w).re)
  unfold radialOscillation
  rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2),←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  unfold annulusWeight annulusShift oscPhase
  simp only [inner_smul_left,starRingEnd_apply,star_trivial]
  rw [hw]
  push_cast
  ring_nf
end
end R324

end

/-! ## R324.ActualDyadicDecaySummation -/

@[expose] public section
namespace R324
open Finset Set Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Uniform finite dyadic two-tail summation. The index set may be any
finite subset of Z, so this is not a fixed-scale truncation claim. -/
theorem dyadic_two_tail_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A B q:ℝ≥0∞)
    (hL:∀j,j<k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k≤ j→a j≤ B*q^((j-k).toNat)):
    ∑j∈S,a j≤2*A+B*(1-q)⁻¹:=by
  let L:=S.filter (fun j=>j<k)
  let R:=S.filter (fun j=>¬j<k)
  have hSum:(∑j∈L,a j)+(∑j∈R,a j)=∑j∈S,a j:=Finset.sum_filter_add_sum_filter_not S _ a
  have hL1:(∑j∈L,a j)≤ A*(∑'n:ℕ,((2:ℝ≥0∞)⁻¹)^n):=by
    calc
      _≤∑j∈L,A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=
        Finset.sum_le_sum (fun j hj=>hL j (Finset.mem_filter.mp hj).2)
      _=A*(∑j∈L,((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)):=by rw [Finset.mul_sum]
      _=A*(∑n∈L.image (fun j=>(k-j-1).toNat),((2:ℝ≥0∞)⁻¹)^n):=by
        rw [Finset.sum_image]
        intro i hi j hj h
        have hi0:0≤ k-i-1:=by have H: i<k:=(Finset.mem_filter.mp hi).2;omega
        have hj0:0≤ k-j-1:=by have H: j<k:=(Finset.mem_filter.mp hj).2;omega
        have hEq:=congrArg (fun n:ℕ=>(n:ℤ)) h
        simp only [Int.toNat_of_nonneg hi0,Int.toNat_of_nonneg hj0] at hEq
        omega
      _≤_:=mul_le_mul_right (ENNReal.sum_le_tsum _) _
  have hR1:(∑j∈R,a j)≤ B*(∑'n:ℕ,q^n):=by
    calc
      _≤∑j∈R,B*q^((j-k).toNat):=
        Finset.sum_le_sum (fun j hj=>hR j (le_of_not_gt (Finset.mem_filter.mp hj).2))
      _=B*(∑j∈R,q^((j-k).toNat)):=by rw [Finset.mul_sum]
      _=B*(∑n∈R.image (fun j=>(j-k).toNat),q^n):=by
        rw [Finset.sum_image]
        intro i hi j hj h
        have hi0:0 ≤ i-k:=sub_nonneg.mpr (le_of_not_gt (Finset.mem_filter.mp hi).2)
        have hj0:0 ≤ j-k:=sub_nonneg.mpr (le_of_not_gt (Finset.mem_filter.mp hj).2)
        have hEq:=congrArg (fun n:ℕ=>(n:ℤ)) h
        simp only [Int.toNat_of_nonneg hi0,Int.toNat_of_nonneg hj0] at hEq
        omega
      _≤_:=mul_le_mul_right (ENNReal.sum_le_tsum _) _
  rw [ENNReal.tsum_geometric,show (1-(2:ℝ≥0∞)⁻¹)⁻¹=2 by norm_num,mul_comm A 2] at hL1
  rw [ENNReal.tsum_geometric] at hR1
  rw [←hSum]
  exact add_le_add hL1 hR1

lemma dyadicFrequency_base (ρ:ℝ)(hρ:0<ρ):∃k:ℤ,1≤(2:ℝ)^k*ρ∧(2:ℝ)^k*ρ<2:=by
  obtain ⟨m,hm⟩:=exists_mem_Ico_zpow hρ (by norm_num:1<(2:ℝ))
  refine ⟨-m,?_ ,?_⟩
  · rw [zpow_neg,←div_eq_inv_mul]
    exact (one_le_div (zpow_pos (by norm_num) _)).mpr hm.1
  · rw [zpow_neg,←div_eq_inv_mul]
    exact (div_lt_iff₀ (zpow_pos (by norm_num) _)).mpr (by simpa [zpow_add₀ (by norm_num: (2:ℝ)≠0),mul_comm] using hm.2)
end
end R324

end

/-! ## R324.ActualAnnularSymbolEstimates -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma normalizedPlaneDirection_norm {ξ:Plane}(hξ:0<‖ξ‖):
    ‖-conj (planeComplex ξ)/(‖ξ‖:ℂ)‖=1:=by
  rw [norm_div,norm_neg,Complex.norm_conj,planeComplex_norm,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self hξ.ne']

lemma annularSymbol_at_zero {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(R:ℝ):actualAnnularSymbol K R 0=0:=by
  unfold actualAnnularSymbol shiftMultiplier
  simp only [inner_zero_right,mul_zero,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rw [annulusParamMeasure,integral_prod _ (annulusWeight_integrable hmK hK)]
  unfold annulusWeight
  simp_rw [integral_const_mul]
  rw [integral_mul_const,hZero,zero_mul]

lemma annularSymbol_low {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0){R:ℝ}(hR:0≤ R){ξ:Plane}(hξ:0<‖ξ‖):
    ‖actualAnnularSymbol K R ξ‖≤(2*π*R*‖ξ‖)*(∫z,‖K z‖ ∂circleProb):=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  exact (angularAnnulusMultiplier_low hK hZero _ _ (normalizedPlaneDirection_norm hξ)).trans_eq
    (by rw [abs_of_nonneg (by positivity)])

lemma annularSymbol_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖)(hR:1≤2*π*R*‖ξ‖):
    ENNReal.ofReal ‖actualAnnularSymbol K R ξ‖≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ)*
      (ENNReal.ofReal (10*(2*π*R*‖ξ‖)^(-2/3:ℝ)))^(1/2:ℝ):=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  exact actual_angularAnnulusMultiplier_high hmK hR _ (normalizedPlaneDirection_norm hξ)

def annularL1 (K:Circle→ℂ):ℝ≥0∞:=ENNReal.ofReal (∫z,‖K z‖ ∂circleProb)
def annularL2 (K:Circle→ℂ):ℝ≥0∞:=
  (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)^(1/2:ℝ) * ENNReal.ofReal (Real.sqrt 10)
def annularHighRatio:ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))

lemma annularHighRatio_lt_one:annularHighRatio<1:=by
  unfold annularHighRatio
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

/-- True Fourier absolute sum of arbitrarily many dyadic annuli for a
mean-zero L² angular atom. Frequency-zero treated separately. The bound
can subsequently be refined to log atom cost by using the uniform L1
bound in the middle regime. -/
theorem actual_annular_dyadic_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*annularL1 K+annularL2 K*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  let ρ:ℝ:=2*π*‖ξ‖
  have hρ:0<ρ:=by unfold ρ;positivity
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base ρ hρ
  apply dyadic_two_tail_sum (k:=k)
  · intro j hj
    have hL:=annularSymbol_low hmK hK hZero (R:=(2:ℝ)^j) (by positivity) hξpos
    have hNum:2*π*(2:ℝ)^j*‖ξ‖≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
      let n:ℕ:=(k-j-1).toNat
      have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
      have hjk:j=k-1-(n:ℤ):=by omega
      have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
        rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
        field_simp
        <;> ring
      have hPos:0≤(2:ℝ)⁻¹^n:=by positivity
      calc
        _=(2:ℝ)^j*ρ:=by unfold ρ;ring
        _=_:=he
        _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hk2.le hPos]
    refine (ENNReal.ofReal_le_ofReal hL).trans ?_
    rw [ENNReal.ofReal_mul (by positivity),annularL1,mul_comm]
    apply mul_le_mul_right
    have hh:=ENNReal.ofReal_le_ofReal hNum
    rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh
  · intro j hj
    let n:ℕ:=(j-k).toNat
    have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
    have hjk:j=k+(n:ℤ):=by omega
    have hF:2*π*(2:ℝ)^j*‖ξ‖≥(2:ℝ)^n:=by
      calc
        (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk1
        _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
        _=_:=by unfold ρ;ring
    have hS:1≤2*π*(2:ℝ)^j*‖ξ‖:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
    refine (annularSymbol_high hmK hK (R:=(2:ℝ)^j) hξpos hS).trans ?_
    have he:(10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ)≤ Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n:=by
      rw [Real.mul_rpow (by norm_num:0≤(10:ℝ)) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^n) hF (by norm_num: -2/3*(1/2:ℝ)≤0)
      rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) n, mul_comm (n:ℝ),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast] at hh
      norm_num at hh ⊢
      exact hh
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    unfold annularL2 annularHighRatio
    have hP:ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n=
        ENNReal.ofReal (Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n):=by
      rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    have hh:ENNReal.ofReal ((10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ))≤
        ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n:=
      (ENNReal.ofReal_le_ofReal he).trans_eq hP.symm
    exact (mul_le_mul_right hh _).trans_eq (mul_assoc _ _ _).symm
end
end R324

end

/-! ## R324.ActualCircularShift -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

def circularShift (r:ℝ)(z:Circle):Plane:=r•euclideanCircle z
lemma circularShift_measurable (r:ℝ):Measurable (circularShift r):=by
  have h:Measurable (fun z:Circle=>(z,(1:ℝ))):=measurable_id.prodMk measurable_const
  have H:Measurable (fun z:Circle=>r • euclideanCircle z) := by
    simpa [annulusShift,Function.comp_def] using (annulusShift_measurable r).comp h
  exact H

def circularConvolution (K:Circle→ℂ)(r:ℝ)(f:Plane→ℂ)(x:Plane):ℂ:=
  shiftConvolution circleProb K (circularShift r) f x

def circularSymbol (K:Circle→ℂ)(r:ℝ)(ξ:Plane):ℂ:=
  shiftMultiplier circleProb K (circularShift r) ξ

lemma circularShift_joint_measurable:Measurable (fun p:ℝ×Circle=>circularShift p.1 p.2):=by
  have h:Measurable (fun p:ℝ×Circle=>(p.2,p.1)):=(measurable_snd.prodMk measurable_fst)
  simpa [annulusShift,circularShift,Function.comp_def] using (annulusShift_measurable 1).comp h

lemma circularSymbol_joint_measurable {K:Circle→ℂ}(hK:Measurable K):
    Measurable (fun p:ℝ×Plane=>circularSymbol K p.1 p.2):=by
  let F:(ℝ×Plane)×Circle→ℂ:=fun p=>K p.2*cexp (↑(-2*π*⟪circularShift p.1.1 p.2,p.1.2⟫)*I)
  have hShift:Measurable (fun p:(ℝ×Plane)×Circle=>circularShift p.1.1 p.2):=
    circularShift_joint_measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hInner:Measurable (fun p:(ℝ×Plane)×Circle=>⟪circularShift p.1.1 p.2,p.1.2⟫):=
    continuous_inner.measurable.comp (hShift.prodMk (measurable_snd.comp measurable_fst))
  have hF:Measurable F:=(hK.comp measurable_snd).mul (continuous_exp.measurable.comp
     ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hInner)).mul_const I))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma circularConvolution_joint_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hK:Measurable K)(hf:Measurable f):
    Measurable (fun p:ℝ×Plane=>circularConvolution K p.1 f p.2):=by
  let F:(ℝ×Plane)×Circle→ℂ:=fun p=>K p.2*f (p.1.2-circularShift p.1.1 p.2)
  have hShift:Measurable (fun p:(ℝ×Plane)×Circle=>circularShift p.1.1 p.2):=
    circularShift_joint_measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hF:Measurable F:=(hK.comp measurable_snd).mul
    (hf.comp ((measurable_snd.comp measurable_fst).sub hShift))
  exact (hF.stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma circularSymbol_at_zero (K:Circle→ℂ)(r:ℝ):circularSymbol K r 0=∫z,K z ∂circleProb:=by
  unfold circularSymbol shiftMultiplier
  simp

theorem circularSymbol_phase_eq (K:Circle→ℂ)(R t:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    circularSymbol K (R*t) ξ=projectedPhaseAverage K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)) t:=by
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hw:∀z:Circle,(2*π*R*‖ξ‖)*((z:ℂ)*w).re= -2*π*R*⟪euclideanCircle z,ξ⟫:=by
    intro z
    rw [circle_inner_planeComplex]
    unfold w
    have he:(z:ℂ)*(-conj (planeComplex ξ)/(‖ξ‖:ℂ))=-(z*conj (planeComplex ξ))*(↑‖ξ‖:ℂ)⁻¹:=by
      rw [div_eq_mul_inv];ring
    rw [he,←Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re]
    field_simp [hξ.ne']
    <;> ring
  unfold circularSymbol shiftMultiplier projectedPhaseAverage
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  unfold circularShift oscPhase
  simp only [inner_smul_left,starRingEnd_apply,star_trivial]
  change K z*cexp (↑(-2*π*(R*t*⟪euclideanCircle z,ξ⟫))*I)=
    K z*cexp (↑((2*π*R*‖ξ‖)*((z:ℂ)*w).re)*(t:ℂ)*I)
  rw [hw]
  push_cast
  ring_nf
end
end R324

end

/-! ## R324.ActualGaussianPlane -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2200000

def gaussianCoords (p:ℝ×ℝ):Plane:=(WithLp.equiv 2 (Fin 2→ℝ)).symm ![p.1,p.2]
lemma gaussianCoords_measurable:Measurable gaussianCoords:=by
  unfold gaussianCoords
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable.comp
  exact measurable_pi_iff.mpr (fun i=>by
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd)
lemma gaussianCoords_inner (p:ℝ×ℝ)(ξ:Plane):⟪gaussianCoords p,ξ⟫=p.1*ξ 0+p.2*ξ 1:=by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [gaussianCoords]
  ring
lemma gaussianCoords_add (p q:ℝ×ℝ):gaussianCoords (p+q)=gaussianCoords p+gaussianCoords q:=by
  unfold gaussianCoords
  ext i
  fin_cases i <;> rfl
lemma gaussianCoords_neg (p:ℝ×ℝ):gaussianCoords (-p)=-gaussianCoords p:=by
  unfold gaussianCoords
  ext i
  fin_cases i <;> rfl

def planeGaussian (v:ℝ≥0):Measure Plane:=
  Measure.map gaussianCoords ((gaussianReal 0 v).prod (gaussianReal 0 v))
instance planeGaussian_probability (v:ℝ≥0):IsProbabilityMeasure (planeGaussian v):=
  isProbabilityMeasure_map gaussianCoords_measurable.aemeasurable

lemma gaussianReal_fourier_phase (v:ℝ≥0)(w:ℝ):
    (∫x,cexp (↑(-2*π*x*w)*I) ∂gaussianReal 0 v)=((Real.exp (-2*π^2*(v:ℝ)*w^2)):ℂ):=by
  have h:=complexMGF_id_gaussianReal (μ:=0) (v:=v) ((-2:ℂ)*(π:ℂ)*(w:ℂ)*I)
  unfold complexMGF at h
  have hE:∀x:ℝ,cexp (↑(-2*π*x*w)*I)=cexp ((-2:ℂ)*(π:ℂ)*(w:ℂ)*I*(x:ℂ)):=by
    intro x
    congr 1
    push_cast
    ring
  simp_rw [hE]
  simp only [id_eq] at h ⊢
  rw [h,Complex.ofReal_exp]
  congr 1
  push_cast
  rw [mul_pow,mul_pow,mul_pow,Complex.I_sq]
  ring

def gaussianMultiplier (v:ℝ≥0)(ξ:Plane):ℂ:=shiftMultiplier (planeGaussian v) (fun _=>1) id ξ

theorem actual_gaussianMultiplier (v:ℝ≥0)(ξ:Plane):
    gaussianMultiplier v ξ=((Real.exp (-2*π^2*(v:ℝ)*‖ξ‖^2)):ℂ):=by
  unfold gaussianMultiplier shiftMultiplier planeGaussian
  simp only [one_mul,id_eq]
  have hM:Measurable (fun z:Plane=>cexp (↑(-2*π*⟪z,ξ⟫)*I)):=by
    have hI:Measurable (fun z:Plane=>⟪z,ξ⟫):=continuous_inner.measurable.comp (measurable_id.prodMk measurable_const)
    exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hI)).mul_const I)
  rw [integral_map gaussianCoords_measurable.aemeasurable hM.aestronglyMeasurable]
  simp_rw [gaussianCoords_inner]
  have hP:∀p:ℝ×ℝ,cexp (↑(-2*π*(p.1*ξ 0+p.2*ξ 1))*I)=
      cexp (↑(-2*π*p.1*ξ 0)*I)*cexp (↑(-2*π*p.2*ξ 1)*I):=by
    intro p
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hP]
  have hI (w:ℝ):Integrable (fun x:ℝ=>cexp (↑(-2*π*x*w)*I)) (gaussianReal 0 v):=by
    apply (integrable_const (1:ℝ)).mono' (show Continuous (fun x:ℝ=>cexp (↑(-2*π*x*w)*I)) by fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [Complex.norm_exp];simp
  rw [integral_prod _ ((hI (ξ 0)).mul_prod (hI (ξ 1)))]
  simp_rw [integral_const_mul,integral_mul_const,gaussianReal_fourier_phase,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  rw [PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ),Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]
  ring

lemma planeGaussian_symmetric (v:ℝ≥0):Measure.map (fun x:Plane=>-x) (planeGaussian v)=planeGaussian v:=by
  unfold planeGaussian
  rw [Measure.map_map (by fun_prop) gaussianCoords_measurable]
  have he:((fun x:Plane=>-x)∘gaussianCoords)=gaussianCoords∘(fun p:ℝ×ℝ=>(-p.1,-p.2)):=by
    funext p
    exact (gaussianCoords_neg p).symm
  rw [he]
  have hcomp : (gaussianCoords ∘ fun p:ℝ×ℝ=>(-p.1,-p.2)) = gaussianCoords ∘ Prod.map (fun a:ℝ=>-a) (fun b:ℝ=>-b) := rfl
  rw [hcomp,←Measure.map_map gaussianCoords_measurable (by fun_prop)]
  change Measure.map gaussianCoords (Measure.map (Prod.map (fun a:ℝ=>-a) (fun b:ℝ=>-b)) ((gaussianReal 0 v).prod (gaussianReal 0 v)))=_
  rw [←Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  simp [gaussianReal_map_neg]
end
end R324

end

/-! ## R324.ActualGaussianSemigroup -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2300000

lemma planeGaussian_charFun (v:ℝ≥0)(ξ:Plane):
    charFun (planeGaussian v) ξ=((Real.exp (-(v:ℝ)*‖ξ‖^2/2)):ℂ):=by
  let c:ℝ:=-(2*π)⁻¹
  have hc:0<2*π:=by positivity
  have hEq:charFun (planeGaussian v) ξ=gaussianMultiplier v (c•ξ):=by
    unfold charFun gaussianMultiplier shiftMultiplier
    simp only [id_eq,one_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro x
    rw [inner_smul_right]
    change cexp (↑⟪x,ξ⟫*I)=cexp (↑(-2*π*(c*⟪x,ξ⟫))*I)
    have he:-2*π*(c*⟪x,ξ⟫)=⟪x,ξ⟫:=by
      unfold c
      field_simp [Real.pi_ne_zero] <;> ring
    rw [he]
  rw [hEq,actual_gaussianMultiplier,norm_smul,Real.norm_eq_abs,abs_of_neg (by unfold c;exact neg_lt_zero.mpr (inv_pos.mpr hc))]
  congr 2
  unfold c
  field_simp [Real.pi_ne_zero]
  <;> ring

/-- The actual normalized isotropic two-dimensional Gaussian probability
is a genuine convolution semigroup, including zero variance. -/
theorem planeGaussian_conv (u v:ℝ≥0):(planeGaussian u).conv (planeGaussian v)=planeGaussian (u+v):=by
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_conv,planeGaussian_charFun,planeGaussian_charFun,planeGaussian_charFun,←Complex.ofReal_mul,←Real.exp_add]
  congr 2
  push_cast
  ring

def heatConvolution (v:ℝ≥0)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∫z,f (x-z) ∂planeGaussian v
lemma heatConvolution_eq_shift (v:ℝ≥0)(f:Plane→ℂ):
    heatConvolution v f=shiftConvolution (planeGaussian v) (fun _=>1) id f:=by
  funext x
  simp [heatConvolution,shiftConvolution]
lemma heatConvolution_integrable (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f):
    Integrable (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact shiftConvolution_integrable (planeGaussian v) measurable_const (integrable_const _) measurable_id hmf hf
lemma heatConvolution_continuous (v:ℝ≥0){f:Plane→ℂ}(hf:Continuous f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    Continuous (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact shiftConvolution_continuous (planeGaussian v) (integrable_const _) measurable_id hf hM
lemma heatConvolution_bound (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    ‖heatConvolution v f x‖≤ M:=by
  rw [heatConvolution_eq_shift]
  have h:=shiftConvolution_bound (planeGaussian v) (fun _:Plane=>(1:ℂ)) id f (integrable_const _) measurable_id hmf hM x
  simpa using h
lemma heatConvolution_fourier (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f)(ξ:Plane):
    𝓕 (heatConvolution v f) ξ=(Real.exp (-2*π^2*(v:ℝ)*‖ξ‖^2):ℂ)*𝓕 f ξ:=by
  rw [heatConvolution_eq_shift,actual_shiftConvolution_fourier (planeGaussian v) measurable_const (integrable_const _) measurable_id hmf hf]
  exact congrArg (fun z:ℂ=>z*𝓕 f ξ) (actual_gaussianMultiplier v ξ)

theorem actual_heat_semigroup (u v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    heatConvolution u (heatConvolution v f) x=heatConvolution (u+v) f x:=by
  unfold heatConvolution
  have hF:Measurable (fun p:Plane×Plane=>f (x-p.1-p.2)):=
    hmf.comp ((measurable_const.sub measurable_fst).sub measurable_snd)
  have hI:Integrable (fun p:Plane×Plane=>f (x-p.1-p.2)) ((planeGaussian u).prod (planeGaussian v)):=
    (integrable_const M).mono' hF.aestronglyMeasurable (Eventually.of_forall fun _=>hM _)
  have hB:Integrable (fun z:Plane=>f (x-z)) ((planeGaussian u).conv (planeGaussian v)):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable (Eventually.of_forall fun _=>hM _)
  rw [←planeGaussian_conv,integral_conv (f:=fun z:Plane=>f (x-z)) hB]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  rw [sub_sub]
end
end R324

end

/-! ## R324.ActualHeatReal -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

def heatReal (v:ℝ≥0)(f:Plane→ℝ)(x:Plane):ℝ:=∫z,f (x-z) ∂planeGaussian v
lemma heatReal_measurable (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f):Measurable (heatReal v f):=by
  have h:Measurable (fun p:Plane×Plane=>f (p.1-p.2)):=hmf.comp (measurable_fst.sub measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=planeGaussian v)).measurable
lemma heatReal_integrable (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f):
    Integrable (heatReal v f):=by
  have hm:Measurable (fun p:Plane×Plane=>f (p.2-p.1)):=hmf.comp (measurable_snd.sub measurable_fst)
  have hi:Integrable (fun p:Plane×Plane=>f (p.2-p.1)) ((planeGaussian v).prod volume):=by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall (fun z=>hf.comp_sub_right z),?_⟩
    have he:∀z:Plane,(∫x:Plane,‖f (x-z)‖)=∫x:Plane,‖f x‖:=fun z=>integral_sub_right_eq_self (μ:=volume) (fun x:Plane=>‖f x‖) z
    simp_rw [he]
    exact integrable_const _
  exact hi.integral_prod_right
lemma heatReal_bound (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤ M)(x:Plane):
    |heatReal v f x|≤ M:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs] using hM (x-z))
  unfold heatReal
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm (integrable_const M) ?_).trans_eq (by simp))
  exact fun z=>by simpa [Real.norm_eq_abs] using hM (x-z)

theorem actual_heatReal_semigroup (u v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤ M)(x:Plane):
    heatReal u (heatReal v f) x=heatReal (u+v) f x:=by
  unfold heatReal
  have hB:Integrable (fun z:Plane=>f (x-z)) ((planeGaussian u).conv (planeGaussian v)):=
    (integrable_const M).mono' (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun z=>by simpa [Real.norm_eq_abs] using hM (x-z))
  rw [←planeGaussian_conv,integral_conv (f:=fun z:Plane=>f (x-z)) hB]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  apply integral_congr_ae (Eventually.of_forall _)
  intro y
  rw [sub_sub]

lemma heatReal_zero (f:Plane→ℝ)(x:Plane):heatReal 0 f x=f x:=by
  have hG:planeGaussian 0=Measure.dirac 0:=by
    unfold planeGaussian
    simp [gaussianReal]
    rw [Measure.dirac_prod_dirac,Measure.map_dirac' gaussianCoords_measurable]
    congr 1
    unfold gaussianCoords
    ext i
    fin_cases i <;> rfl
  unfold heatReal
  rw [hG,integral_dirac]
  simp

lemma heatReal_ofReal (v:ℝ≥0){f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤ M)(x:Plane):
    ((heatReal v f x:ℝ):ℂ)=heatConvolution v (fun z=>(f z:ℂ)) x:=by
  unfold heatReal heatConvolution
  exact integral_ofReal.symm
end
end R324

end

/-! ## R324.ActualFiniteIndependentFiber -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {P:Type*}[MeasurableSpace P][TopologicalSpace P]
variable {n:ℕ}

lemma pi_insertNth_update (i:Fin (n+1))(a:P)(b:Fin n→P)(t:P):
    (i.insertNth (α:=fun _=>P) t b : Fin (n+1)→P)=Function.update (i.insertNth (α:=fun _=>P) a b) i t:=by
  funext j
  rcases i.eq_self_or_eq_succAbove j with h|⟨l,hl⟩
  · subst j
    simp
  · subst j
    rw [Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _),Fin.insertNth_apply_succAbove]

/-- Exact zero-mean receiver for one independently sampled coordinate
of a finite actual product probability space. -/
theorem actual_pi_fiber_integral_zero (ν:Fin (n+1)→Measure P)[∀i,IsProbabilityMeasure (ν i)]
    (i:Fin (n+1))(a:P)(F:(Fin (n+1)→P)→ℝ)
    (hF:Integrable F (Measure.pi ν))
    (hZero:∀z:Fin (n+1)→P,(∫t,F (Function.update z i t) ∂ν i)=0):
    (∫z,F z ∂Measure.pi ν)=0:=by
  let e: P×(Fin n→P) ≃ᵐ (Fin (n+1)→P):=(MeasurableEquiv.piFinSuccAbove (fun _=>P) i).symm
  have hMP:MeasurePreserving e ((ν i).prod (Measure.pi fun j=>ν (i.succAbove j))) (Measure.pi ν):=
    (measurePreserving_piFinSuccAbove ν i).symm
  have hi:Integrable (F∘e) ((ν i).prod (Measure.pi fun j=>ν (i.succAbove j))):=
    (hMP.integrable_comp hF.aestronglyMeasurable).2 hF
  rw [←hMP.integral_comp' F]
  change (∫p,(F∘e) p ∂(ν i).prod (Measure.pi fun j=>ν (i.succAbove j)))=0
  rw [integral_prod_symm _ hi]
  have hE:∀z:Fin n→P,(∫t,F (e (t,z)) ∂ν i)=0:=by
    intro z
    have he:∀t:P,e (t,z)=Function.update (i.insertNth (α:=fun _=>P) a z) i t:=by
      intro t
      change i.insertNth (α:=fun _=>P) t z=_
      exact pi_insertNth_update i a z t
    simp_rw [he]
    exact hZero _
  change (∫z:Fin n→P,(∫t,F (e (t,z)) ∂ν i) ∂Measure.pi (fun j=>ν (i.succAbove j)))=0
  simp [hE]
end
end R324

end

/-! ## R324.FiniteDisjointPath -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}
abbrev Time (N:ℕ):Type:=Fin (N+1)
abbrev Interval (N:ℕ):Type:=Time N×Time N

/-- A finite family of ordered, mutually disjoint intervals. Adjacent
endpoints are allowed; this is the exact source disjoint convention. -/
def DisjointFamily (S:Finset (Interval N)):Prop:=
  (∀p∈S,p.1<p.2) ∧ ∀p∈S,∀q∈S,p≠q→p.2≤ q.1∨q.2≤ p.1

lemma disjointFamily_subset {S T:Finset (Interval N)}(h:DisjointFamily S)(hT:T⊆S):DisjointFamily T:=
  ⟨fun p hp=>h.1 p (hT hp),fun p hp q hq hne=>h.2 p (hT hp) q (hT hq) hne⟩

lemma disjointFamily_empty (N:ℕ):DisjointFamily (∅:Finset (Interval N)):=by simp [DisjointFamily]

variable {E:Type*}[NormedAddCommGroup E]
def FiniteJumpFamily (a:Time N→E)(lam:ℝ)(S:Finset (Interval N)):Prop:=
  DisjointFamily S ∧∀p∈S,lam<‖a p.2-a p.1‖

/-- Literal finite N_lam via maximum over all genuine disjoint families. -/
def allFamilies (N:ℕ):Finset (Finset (Interval N)):=(Finset.univ:Finset (Interval N)).powerset
lemma mem_allFamilies (S:Finset (Interval N)):S∈allFamilies N:=Finset.mem_powerset.mpr (Finset.subset_univ _)

def finiteJumpCount (a:Time N→E)(lam:ℝ):ℕ:=
  ((allFamilies N).filter (FiniteJumpFamily a lam)).sup Finset.card

lemma finiteJumpCount_ge {a:Time N→E}{lam:ℝ}{S:Finset (Interval N)}(h:FiniteJumpFamily a lam S):
    S.card≤ finiteJumpCount a lam:=Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨mem_allFamilies _,h⟩)

lemma finiteJumpCount_antitone (a:Time N→E):Antitone (finiteJumpCount a):=by
  intro lam t ht
  unfold finiteJumpCount
  apply Finset.sup_mono
  intro S hS
  have h:FiniteJumpFamily a t S:=(Finset.mem_filter.mp hS).2
  exact Finset.mem_filter.mpr ⟨mem_allFamilies _,h.1,fun p hp=>ht.trans_lt (h.2 p hp)⟩

/-- Actual finite power variation, indexed by all disjoint intervals. -/
def finiteVariationPower (a:Time N→E)(r:ℝ):ℝ≥0∞:=
  ((allFamilies N).filter DisjointFamily).sup (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^r))

def finiteVariation (a:Time N→E)(r:ℝ):ℝ≥0∞:=finiteVariationPower a r^(1/r)

lemma finiteVariationPower_ge {a:Time N→E}{r:ℝ}{S:Finset (Interval N)}(h:DisjointFamily S):
    (∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^r))≤ finiteVariationPower a r:=by
  unfold finiteVariationPower
  have hm:S∈(allFamilies N).filter DisjointFamily:=Finset.mem_filter.mpr ⟨mem_allFamilies _,h⟩
  exact Finset.le_sup (f:=fun T:Finset (Interval N)=>∑p∈T,ENNReal.ofReal (‖a p.2-a p.1‖^r)) hm

lemma finiteJumpCount_variation_power {a:Time N→E}{r lam:ℝ}(hr:0<r)(hlam:0<lam):
    ENNReal.ofReal (lam^r)*(finiteJumpCount a lam:ℝ≥0∞)≤ finiteVariationPower a r:=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily a lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he]
  have h:FiniteJumpFamily a lam S:=(Finset.mem_filter.mp hS).2
  refine le_trans ?_ (finiteVariationPower_ge (r:=r) h.1)
  have hC:(∑p∈S,ENNReal.ofReal (lam^r))=ENNReal.ofReal (lam^r)*(S.card:ℝ≥0∞):=by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [←hC]
  apply Finset.sum_le_sum
  intro p hp
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hlam.le (h.2 p hp).le hr.le)

lemma finiteJumpFamily_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ)(S:Finset (Interval N)):
    MeasurableSet {x:X|FiniteJumpFamily (a x) lam S}:=by
  have h: {x:X|FiniteJumpFamily (a x) lam S}=
      (if DisjointFamily S then ⋂p∈S,{x:X|lam<‖a x p.2-a x p.1‖} else ∅):=by
    ext x
    unfold FiniteJumpFamily
    split_ifs with H <;> simp [H]
  rw [h]
  split_ifs
  · exact MeasurableSet.biInter S.finite_toSet.countable fun p hp=>measurableSet_lt measurable_const ((ha p.2).sub (ha p.1)).norm
  · exact MeasurableSet.empty

lemma finiteJumpCount_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ):
    Measurable (fun x=>finiteJumpCount (a x) lam):=by
  classical
  unfold finiteJumpCount
  have hC(S:Finset (Finset (Interval N))):Measurable (fun x=>(S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card):=by
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℕ)))
    | @insert T S hT ih=>
      have he:(fun x=>((insert T S).filter (FiniteJumpFamily (a x) lam)).sup Finset.card)=
          fun x=>if FiniteJumpFamily (a x) lam T then max T.card ((S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card)
            else (S.filter (FiniteJumpFamily (a x) lam)).sup Finset.card:=by
        funext x
        by_cases h:FiniteJumpFamily (a x) lam T
        · rw [Finset.filter_insert,if_pos h,if_pos h,Finset.sup_insert]
        · rw [Finset.filter_insert,if_neg h,if_neg h]
      rw [he]
      exact Measurable.ite (finiteJumpFamily_measurable a ha lam T) (measurable_const.max ih) ih
  exact hC _
end
end R324

end
