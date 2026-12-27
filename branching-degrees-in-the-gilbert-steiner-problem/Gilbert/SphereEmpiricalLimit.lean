module

public import Gilbert.SubsetVariance
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Gilbert.MainResult
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! ## Gilbert.SphereUniform -/

@[expose] public section
open Set MeasureTheory Metric Filter
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 1600000
abbrev UnitSphere (q:ℕ) := sphere (0:Space q) 1
def surfaceMeasure (q:ℕ) : Measure (UnitSphere q) := (volume : Measure (Space q)).toSphere
def uniformSphere (q:ℕ) : Measure (UnitSphere q) :=
  ((surfaceMeasure q) univ)⁻¹ • surfaceMeasure q

lemma sphere_norm {q:ℕ} (w:UnitSphere q) : ‖(w:Space q)‖=1 := mem_sphere_zero_iff_norm.mp w.property

lemma surface_pos {q:ℕ} (hq:0<q) : 0<surfaceMeasure q univ := by
  unfold surfaceMeasure
  rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr hq.ne') (measure_ball_pos volume (0:Space q) zero_lt_one).ne'
lemma surface_ne_top (q:ℕ) : surfaceMeasure q univ≠∞ := by unfold surfaceMeasure;exact measure_ne_top _ _
lemma uniform_probability {q:ℕ} (hq:0<q) : IsProbabilityMeasure (uniformSphere q) := by
  constructor
  unfold uniformSphere
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (surface_pos hq).ne' (surface_ne_top q)]

def sphereNeg {q:ℕ} (w:UnitSphere q) : UnitSphere q :=
  ⟨-(w:Space q),mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,sphere_norm])⟩
@[simp] lemma sphereNeg_val {q:ℕ} (w:UnitSphere q) : (sphereNeg w:Space q)=-(w:Space q) := rfl
@[simp] lemma sphereNeg_invol {q:ℕ} (w:UnitSphere q) : sphereNeg (sphereNeg w)=w := by ext; simp
lemma sphereNeg_cont {q:ℕ} : Continuous (sphereNeg (q:=q)) :=
  (continuous_subtype_val.neg).subtype_mk _

lemma sphereNeg_cone {q:ℕ} (s:Set (UnitSphere q)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' ((sphereNeg (q:=q)) ⁻¹' s)) =
      (fun x:Space q=> -x) '' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r,hr,y,⟨w,hw,hw'⟩,hy⟩:=hx
    refine ⟨r • (sphereNeg w:Space q),⟨r,hr,(sphereNeg w:Space q),⟨sphereNeg w,hw,rfl⟩,rfl⟩,?_⟩
    subst y;change -(r • -(w:Space q))=x;rw [smul_neg,neg_neg];exact hy
  · rintro ⟨y,⟨r,hr,z,⟨w,hw,hw'⟩,hy⟩,hxy⟩
    refine ⟨r,hr,(sphereNeg w:Space q),⟨sphereNeg w,by simpa using hw,rfl⟩,?_⟩
    subst z;change r • -(w:Space q)=x;rw [smul_neg];change r • (w:Space q)=y at hy;rw [hy];exact hxy

theorem uniform_neg_map (q:ℕ) :
    (uniformSphere q).map sphereNeg=uniformSphere q := by
  unfold uniformSphere
  rw [Measure.map_smul _ sphereNeg_cont.measurable.aemeasurable]
  congr 1
  apply Measure.ext
  intro s hs
  unfold surfaceMeasure
  rw [Measure.map_apply sphereNeg_cont.measurable hs,Measure.toSphere_apply' _ (sphereNeg_cont.measurable hs),
    Measure.toSphere_apply' _ hs,sphereNeg_cone]
  congr 1
  -- volume invariant under reflection
  let T := Ioo (0:ℝ) 1 • (Subtype.val '' s : Set (Space q))
  have he : (fun x:Space q=>-x) '' T = (fun x:Space q=>-x) ⁻¹' T := by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩;simpa using hy
    · intro hx;exact ⟨-x,hx,neg_neg _⟩
  change volume ((fun x:Space q=>-x) '' T)=volume T
  rw [he,← measurableEmbedding_neg.map_apply (volume:Measure (Space q)) T,Measure.map_neg_eq_self]
end GS.SphericalEmpirical

end
end

/-! ## Gilbert.SphereHoeffding -/

@[expose] public section
open Set Filter MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 2200000

lemma bounded_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {X:Ω→ℝ} (hX:Measurable X) (R:ℝ) (hr:∀ x,|X x| ≤ R) : Integrable X μ :=
  (integrable_const R).mono' hX.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs];exact hr x)

lemma boundedExp_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {X:Ω→ℝ} (hX:Measurable X) (R s:ℝ) (hr:∀ x,|X x| ≤ R) :
    Integrable (fun x=>Real.exp (s*X x)) μ := by
  apply bounded_integrable μ ((Real.continuous_exp.measurable).comp (measurable_const.mul hX)) (Real.exp (|s| * R))
  intro x
  rw [Function.comp_apply,abs_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  exact (le_abs_self _).trans (by change |s*X x| ≤ |s| * R; rw [abs_mul];exact mul_le_mul_of_nonneg_left (hr x) (abs_nonneg _))

/-- Direct probability-space bounded-variable MGF, via convexity of exp
on the chord and the exact mean-zero identity. -/
theorem bounded_mgf_measure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X:Ω→ℝ) (hX:Measurable X) (R:ℝ) (hR:0<R) (bounds:∀ x,X x∈Icc (0:ℝ) R) (s:ℝ) :
    (∫ x,Real.exp (s*(X x-∫ y,X y ∂μ)) ∂μ) ≤ Real.exp (s^2*R^2/2) := by
  let u:=∫ y,X y ∂μ
  let Y (x:Ω):=X x-u
  have hXi : Integrable X μ := bounded_integrable μ hX R (fun x=>by rw [abs_of_nonneg (bounds x).1];exact (bounds x).2)
  have hu0:0 ≤ u := integral_nonneg fun x=>(bounds x).1
  have hu1:u ≤ R := by have H:=integral_mono hXi (integrable_const R) (fun x=>(bounds x).2);simpa using H
  have hY:Measurable Y := hX.sub measurable_const
  have hYi:Integrable Y μ := hXi.sub (integrable_const u)
  have hY0 : ∫ x,Y x ∂μ=0 := by
    change (∫ x,X x-u ∂μ)=0
    rw [integral_sub hXi (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,sub_self]
  have hYr (x:Ω) : |Y x| ≤ R := by unfold Y;exact abs_le.mpr ⟨by linarith [(bounds x).1],by linarith [(bounds x).2]⟩
  let A (x:Ω):=(1+Y x/R)/2
  let B (x:Ω):=(1-Y x/R)/2
  have ha (x:Ω):0 ≤ A x := by
    dsimp[A];have H: -1 ≤ Y x/R := (le_div_iff₀ hR).mpr (by linarith [(abs_le.mp (hYr x)).1]);linarith
  have hb (x:Ω):0 ≤ B x := by
    dsimp[B];have H: Y x/R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith [(abs_le.mp (hYr x)).2]);linarith
  have hab (x:Ω):A x+B x=1 := by dsimp[A,B];ring
  have hp (x:Ω) : Real.exp (s*Y x) ≤ A x*Real.exp (s*R)+B x*Real.exp (-s*R) := by
    have H := convexOn_exp.2 (Set.mem_univ (s*R)) (Set.mem_univ (-s*R)) (ha x) (hb x) (hab x)
    simp only [smul_eq_mul] at H
    rw [show A x*(s*R)+B x*(-s*R)=s*Y x by dsimp[A,B];field_simp [hR.ne'];ring] at H
    exact H
  have haI : Integrable A μ := by
    exact ((integrable_const 1).add (hYi.div_const R)).div_const 2
  have hbI : Integrable B μ := by
    exact ((integrable_const 1).sub (hYi.div_const R)).div_const 2
  have hAi : ∫ x,A x ∂μ=1/2 := by
    unfold A
    rw [integral_div,integral_add (integrable_const _) (hYi.div_const _),integral_div,hY0]
    simp
  have hBi : ∫ x,B x ∂μ=1/2 := by
    unfold B
    rw [integral_div,integral_sub (integrable_const _) (hYi.div_const _),integral_div,hY0]
    simp
  have hInt := integral_mono (boundedExp_integrable μ hY R s hYr)
    ((haI.mul_const _).add (hbI.mul_const _)) hp
  change (∫ x,Real.exp (s*Y x) ∂μ) ≤ ∫ x,A x*Real.exp (s*R)+B x*Real.exp (-s*R) ∂μ at hInt
  rw [integral_add (haI.mul_const _) (hbI.mul_const _),integral_mul_const,integral_mul_const,hAi,hBi] at hInt
  apply hInt.trans
  have HH := Real.cosh_le_exp_half_sq (s*R)
  rw [Real.cosh_eq,show -(s*R)= -s*R by ring,mul_pow] at HH
  linarith

def sampleMeasure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (k:ℕ) : Measure (Fin k→Ω) :=
  Measure.pi (fun _=>μ)
instance {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (k:ℕ) :
    IsProbabilityMeasure (sampleMeasure μ k) := by unfold sampleMeasure;infer_instance

theorem iid_average_tail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (k:ℕ) (X:Ω→ℝ) (hX:Measurable X) (R δ:ℝ) (hR:0<R) (hδ:0<δ) (bounds:∀ x,X x∈Icc (0:ℝ) R) :
    (sampleMeasure μ k).real {ω | (k:ℝ)*((∫ x,X x ∂μ)+δ) ≤ ∑ i,X (ω i)} ≤ Real.exp (-(k:ℝ)*δ^2/(2*R^2)) := by
  let u:=∫ x,X x ∂μ
  let Y (x:Ω):=X x-u
  let s:=δ/R^2
  let S:= {ω:Fin k→Ω | (k:ℝ)*(u+δ) ≤ ∑ i,X (ω i)}
  let F (ω:Fin k→Ω):=Real.exp (s*∑ i,Y (ω i))
  have hs:0<s := div_pos hδ (sq_pos_of_pos hR)
  have hY:Measurable Y := hX.sub measurable_const
  have hXi : Integrable X μ := bounded_integrable μ hX R (fun x=>by rw [abs_of_nonneg (bounds x).1];exact (bounds x).2)
  have hu0:0 ≤ u := integral_nonneg fun x=>(bounds x).1
  have hu1:u ≤ R := by have H:=integral_mono hXi (integrable_const R) (fun x=>(bounds x).2);simpa using H
  have hYr (x:Ω) : |Y x| ≤ R := by unfold Y;exact abs_le.mpr ⟨by linarith [(bounds x).1],by linarith [(bounds x).2]⟩
  have hFm : Measurable F := (Real.continuous_exp.measurable).comp
    (measurable_const.mul (Finset.measurable_sum _ (fun i _=>hY.comp (measurable_pi_apply i))))
  have hFi : Integrable F (sampleMeasure μ k) := by
    apply bounded_integrable (sampleMeasure μ k) hFm (Real.exp (s*(k:ℝ)*R))
    intro ω
    unfold F
    rw [abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    have H : ∑ i,Y (ω i) ≤ (k:ℝ)*R :=
      (Finset.sum_le_sum (g:=fun _=>R) fun i _=>(abs_le.mp (hYr (ω i))).2).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left H hs.le).trans_eq (by ring)
  have hS:MeasurableSet S := measurableSet_le measurable_const (Finset.measurable_sum _ fun i _=>hX.comp (measurable_pi_apply i))
  have hF (ω:Fin k→Ω) (hω:ω∈S) : Real.exp (s*((k:ℝ)*δ)) ≤ F ω := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hs.le
    dsimp[Y];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    change (k:ℝ)*(u+δ) ≤ ∑ i,X (ω i) at hω
    linarith
  have H := (setIntegral_ge_of_const_le hS (measure_ne_top _ _) hF hFi.integrableOn).trans
    (setIntegral_le_integral hFi (Eventually.of_forall fun x=>(Real.exp_pos _).le))
  have he (ω:Fin k→Ω) : F ω=∏ i,Real.exp (s*Y (ω i)) := by
    unfold F;rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [he] at H
  rw [sampleMeasure,integral_fintype_prod_eq_prod (fun _ x=>Real.exp (s*Y x)),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have H1 := H.trans (pow_le_pow_left₀ (integral_nonneg fun _=>(Real.exp_pos _).le) (bounded_mgf_measure μ X hX R hR bounds s) k)
  change (sampleMeasure μ k).real S ≤ _
  apply (mul_le_mul_iff_of_pos_right (Real.exp_pos (s*((k:ℝ)*δ)))).mp
  rw [←Real.exp_nat_mul] at H1
  rw [←Real.exp_add]
  -- H1 has exp(s*kδ) multiplied by measure, need commute
  have hEq : -(k:ℝ)*δ^2/(2*R^2)+s*((k:ℝ)*δ)=(k:ℝ)*(s^2*R^2/2) := by
    dsimp[s];field_simp [hR.ne'];ring
  rw [hEq]
  simpa [sampleMeasure,smul_eq_mul,mul_comm] using! H1
end GS.SphericalEmpirical

end
end

/-! ## Gilbert.SpherePositive -/

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace ENNReal
noncomputable section
namespace GS.SphericalEmpirical
open GS.JointLower
set_option maxHeartbeats 2000000

def sphY {q:ℕ} (v:Fin q→ℝ) (w:UnitSphere q) : ℝ :=
  Real.sqrt q * ∑ i,v i*(w:Space q) i
def sphPositive {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (w:UnitSphere q) :=
  max (sphY v w-b) 0
def sphPair {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (w:UnitSphere q) :=
  (sphPositive v b w+sphPositive v b (sphereNeg w))/2
def sphMean {q:ℕ} (v:Fin q→ℝ) (b:ℝ) :=
  ∫ w,sphPositive v b w ∂uniformSphere q

lemma sphere_coord_bound {q:ℕ} (w:UnitSphere q) (j:Fin q) :
    |(w:Space q) j| ≤ 1 := by
  rw [←Real.norm_eq_abs,←sphere_norm w]
  exact PiLp.norm_apply_le _ _
lemma sphY_cont {q:ℕ} (v:Fin q→ℝ) : Continuous (sphY v) := by
  unfold sphY
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp ((EuclideanSpace.equiv (Fin q) ℝ).continuous.comp continuous_subtype_val))
lemma sphPositive_cont {q:ℕ} (v:Fin q→ℝ) (b:ℝ) : Continuous (sphPositive v b) :=
  ((sphY_cont v).sub continuous_const).max continuous_const
lemma sphPair_cont {q:ℕ} (v:Fin q→ℝ) (b:ℝ) : Continuous (sphPair v b) :=
  ((sphPositive_cont v b).add ((sphPositive_cont v b).comp sphereNeg_cont)).div_const 2

lemma sqrt_nat_upper {q:ℕ} (hq:0<q) : Real.sqrt q ≤ (q:ℝ) := by
  have H:(1:ℝ) ≤ q := by exact_mod_cast hq
  exact (Real.sqrt_le_left (Nat.cast_nonneg q)).mpr (by nlinarith)

lemma sphY_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) (w:UnitSphere q) :
    |sphY v w| ≤ (q:ℝ)^2 := by
  have h : |∑ i,v i*(w:Space q) i| ≤ q := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i:Fin q,(1:ℝ) := Finset.sum_le_sum (fun i _=>by
        rw [abs_mul];exact mul_le_one₀ (hv i) (abs_nonneg _) (sphere_coord_bound w i))
      _ = _ := by simp
  unfold sphY
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),sq]
  exact mul_le_mul (sqrt_nat_upper hq) h (abs_nonneg _) (Nat.cast_nonneg _)

lemma sphPositive_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) {b B:ℝ}
    (hb:|b| ≤ B) (w:UnitSphere q) : sphPositive v b w∈Icc (0:ℝ) ((q:ℝ)^2+B) := by
  have h:=abs_le.mp (sphY_bound hq hv w)
  have hB:=abs_le.mp hb
  have B0:(0:ℝ) ≤ B := (abs_nonneg b).trans hb
  unfold sphPositive
  exact ⟨le_max_right _ _,max_le (by linarith [h.2,hB.1]) (by positivity)⟩

lemma sphPair_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) {b B:ℝ}
    (hb:|b| ≤ B) (w:UnitSphere q) : sphPair v b w∈Icc (0:ℝ) ((q:ℝ)^2+B) := by
  have h:=sphPositive_bound hq hv hb w
  have h':=sphPositive_bound hq hv hb (sphereNeg w)
  unfold sphPair
  exact ⟨by linarith [h.1,h'.1],by linarith [h.2,h'.2]⟩

lemma sphere_mean_pair {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) (b:ℝ) :
    ∫ w,sphPair v b w ∂uniformSphere q = sphMean v b := by
  letI := uniform_probability hq
  have hI : Integrable (sphPositive v b) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPositive_cont v b).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPositive_bound hq hv (by rfl) w).1]
      exact (sphPositive_bound hq hv (by rfl) w).2)
  have hIN : Integrable (fun w=>sphPositive v b (sphereNeg w)) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) ((sphPositive_cont v b).comp sphereNeg_cont).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPositive_bound hq hv (by rfl) (sphereNeg w)).1]
      exact (sphPositive_bound hq hv (by rfl) (sphereNeg w)).2)
  have hEq : (∫ w,sphPositive v b (sphereNeg w) ∂uniformSphere q)=sphMean v b := by
    rw [←integral_map sphereNeg_cont.measurable.aemeasurable (sphPositive_cont v b).measurable.aestronglyMeasurable,uniform_neg_map]
    rfl
  change (∫ w,(sphPositive v b w+sphPositive v b (sphereNeg w))/2 ∂uniformSphere q)=_
  rw [integral_div,integral_add hI hIN,hEq]
  change (sphMean v b+sphMean v b)/2=sphMean v b
  ring

lemma sphY_diff {q:ℕ} (hq:0<q) {v v':Fin q→ℝ} {δ:ℝ}
    (hδ:0 ≤ δ) (hv:∀ i,|v i-v' i| ≤ δ) (w:UnitSphere q) :
    |sphY v w-sphY v' w| ≤ (q:ℝ)^2*δ := by
  unfold sphY
  rw [←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),←Finset.sum_sub_distrib]
  have H := Finset.abs_sum_le_sum_abs (s:=Finset.univ) (f:=fun i=>v i*(w:Space q) i-v' i*(w:Space q) i)
  have H' : ∑ i,|v i*(w:Space q) i-v' i*(w:Space q) i| ≤ (q:ℝ)*δ := by
    calc
      _ ≤ ∑ _i:Fin q,δ := Finset.sum_le_sum (fun i _=>by
        rw [←sub_mul,abs_mul];exact (mul_le_mul (hv i) (sphere_coord_bound w i) (abs_nonneg _) hδ).trans_eq (mul_one _))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt q*((q:ℝ)*δ) := mul_le_mul_of_nonneg_left (H.trans H') (Real.sqrt_nonneg _)
    _ ≤ (q:ℝ)*((q:ℝ)*δ) := mul_le_mul_of_nonneg_right (sqrt_nat_upper hq) (by positivity)
    _ = _ := by ring

lemma sphPair_diff {q:ℕ} (hq:0<q) {v v':Fin q→ℝ} {b b' δ δb:ℝ} (hδ:0 ≤ δ)
    (hv:∀ i,|v i-v' i| ≤ δ) (hb:|b-b'| ≤ δb) (w:UnitSphere q) :
    |sphPair v b w-sphPair v' b' w| ≤ (q:ℝ)^2*δ+δb := by
  have hp (x:UnitSphere q) : |sphPositive v b x-sphPositive v' b' x| ≤ (q:ℝ)^2*δ+δb := by
    have H:=positivePart_lip (sphY v x-b) (sphY v' x-b')
    change |sphPositive v b x-sphPositive v' b' x| ≤ _ at H
    apply H.trans
    rw [show sphY v x-b-(sphY v' x-b')=(sphY v x-sphY v' x)-(b-b') by ring]
    exact (abs_sub _ _).trans (add_le_add (sphY_diff hq hδ hv x) hb)
  unfold sphPair
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  rw [show sphPositive v b w+sphPositive v b (sphereNeg w)-(sphPositive v' b' w+sphPositive v' b' (sphereNeg w))=
      (sphPositive v b w-sphPositive v' b' w)+(sphPositive v b (sphereNeg w)-sphPositive v' b' (sphereNeg w)) by ring]
  exact (abs_add_le _ _).trans (by linarith [hp w,hp (sphereNeg w)])

end GS.SphericalEmpirical

end
end

/-! ## Gilbert.SphereEmpiricalNet -/

@[expose] public section
open Set Filter MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace ENNReal Topology Classical
noncomputable section
namespace GS.SphericalEmpirical
open GS.JointLower
set_option maxHeartbeats 2200000

def scalarGridVal (B:ℝ) {M:ℕ} (i:Fin (2*M+1)) : ℝ := B*((i:ℝ)/M-1)
lemma scalarGrid_bound {B:ℝ} (hB:0<B) {M:ℕ} (hM:0<M) (i:Fin (2*M+1)) :
    |scalarGridVal B i| ≤ B := by
  unfold scalarGridVal
  rw [abs_mul,abs_of_pos hB]
  have H := gridVal_bound (q:=1) hM (fun _=>i) 0
  exact (mul_le_mul_of_nonneg_left H hB.le).trans_eq (mul_one _)

lemma scalarGrid_exists {B b:ℝ} (hB:0<B) (hb:|b| ≤ B) {M:ℕ} (hM:0<M) :
    ∃ i:Fin (2*M+1),|b-scalarGridVal B i| ≤ B/M := by
  have H:|b/B| ≤ 1 := by rw [abs_div,abs_of_pos hB];exact (div_le_one hB).mpr hb
  obtain ⟨g,hg⟩ := exists_grid (q:=1) hM (fun _=>b/B) (fun _=>H)
  refine ⟨g 0,?_⟩
  have he : b-scalarGridVal B (g 0)=B*(b/B-gridVal g 0) := by
    unfold scalarGridVal gridVal;field_simp [hB.ne'] <;> ring
  rw [he,abs_mul,abs_of_pos hB]
  exact (mul_le_mul_of_nonneg_left (hg 0) hB.le).trans_eq (by ring)

def sphereGridM (q:ℕ) (B ξ:ℝ) : ℕ := ⌈8*((q:ℝ)^2+B)/ξ⌉₊+1
lemma sphereGridM_pos (q:ℕ) (B ξ:ℝ) : 0<sphereGridM q B ξ := by unfold sphereGridM;omega
lemma sphereGrid_error (q:ℕ) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    (q:ℝ)^2*(1/(sphereGridM q B ξ:ℝ))+B/(sphereGridM q B ξ:ℝ) ≤ ξ/8 := by
  have hp:0<(sphereGridM q B ξ:ℝ) := Nat.cast_pos.mpr (sphereGridM_pos _ _ _)
  have H : 8*((q:ℝ)^2+B)/ξ ≤ (sphereGridM q B ξ:ℝ) :=
    (Nat.le_ceil _).trans (by unfold sphereGridM;push_cast;linarith)
  have H' := (div_le_iff₀ hξ).mp H
  rw [show (q:ℝ)^2*(1/(sphereGridM q B ξ:ℝ))+B/(sphereGridM q B ξ:ℝ)=
    ((q:ℝ)^2+B)/(sphereGridM q B ξ:ℝ) by ring]
  exact (div_le_iff₀ hp).mpr (by nlinarith only [H'])

def empiricalGood (q k:ℕ) (B ξ:ℝ) : Set (Fin k→UnitSphere q) :=
  {ω | ∀ (v:UnitSphere q) (b:{b:ℝ // |b| ≤ B}),
    (∑ i,sphPair (fun j=>(v:Space q) j) b.val (ω i))/(k:ℝ) ≤ sphMean (fun j=>(v:Space q) j) b.val+ξ}

lemma empiricalGood_closed (q k:ℕ) (B ξ:ℝ) : IsClosed (empiricalGood q k B ξ) := by
  have he : empiricalGood q k B ξ =
      ⋂ v:UnitSphere q,⋂ b:{b:ℝ // |b| ≤ B},
        {ω | (∑ i,sphPair (fun j=>(v:Space q) j) b.val (ω i))/(k:ℝ) ≤ sphMean (fun j=>(v:Space q) j) b.val+ξ} := by
    ext ω;simp [empiricalGood]
  rw [he]
  apply isClosed_iInter;intro v;apply isClosed_iInter;intro b
  exact isClosed_le ((continuous_finsetSum _ fun i _=>(sphPair_cont _ _).comp (continuous_apply i)).div_const _) continuous_const

def gridBad {q k M:ℕ} (B ξ:ℝ) (z:Grid q M×Fin (2*M+1)) : Set (Fin k→UnitSphere q) :=
    {ω | (k:ℝ)*(sphMean (gridVal z.1) (scalarGridVal B z.2)+ξ/2) ≤ ∑ i,sphPair (gridVal z.1) (scalarGridVal B z.2) (ω i)}

lemma gridBad_measure {q k M:ℕ} (hq:0<q) (hM:0<M) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (z:Grid q M×Fin (2*M+1)) :
    (sampleMeasure (uniformSphere q) k).real (gridBad (q:=q) (k:=k) B ξ z) ≤ Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) := by
  letI := uniform_probability hq
  have H := iid_average_tail (uniformSphere q) k (sphPair (gridVal z.1) (scalarGridVal B z.2))
    (sphPair_cont _ _).measurable ((q:ℝ)^2+B) (ξ/2)
    (by positivity) (by positivity) (sphPair_bound hq (gridVal_bound hM z.1) (scalarGrid_bound hB hM z.2))
  rw [sphere_mean_pair hq (gridVal_bound hM z.1)] at H
  exact H

lemma outside_grid_good {q k:ℕ} (hq:0<q) (hk:0<k) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (ω:Fin k→UnitSphere q)
    (hgood:∀ z:Grid q (sphereGridM q B ξ)×Fin (2*sphereGridM q B ξ+1),ω∉gridBad B ξ z) :
    ω∈empiricalGood q k B ξ := by
  classical
  letI := uniform_probability hq
  let M:=sphereGridM q B ξ
  have hM:0<M := sphereGridM_pos _ _ _
  have hMp:0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hkR:0<(k:ℝ) := Nat.cast_pos.mpr hk
  intro v b
  let V (i:Fin q):=(v:Space q) i
  have hV (i:Fin q):|V i| ≤ 1 := sphere_coord_bound v i
  obtain ⟨g,hg⟩:=exists_grid hM V hV
  obtain ⟨i,hi⟩:=scalarGrid_exists hB b.property hM
  let W:=gridVal g
  let b':=scalarGridVal B i
  have hW (j:Fin q):|W j| ≤ 1 := gridVal_bound hM g j
  have hb':|b'| ≤ B := scalarGrid_bound hB hM i
  let E:ℝ := (q:ℝ)^2*(1/(M:ℝ))+B/(M:ℝ)
  have hE:E ≤ ξ/8 := sphereGrid_error q hB hξ
  have hδ:0 ≤ 1/(M:ℝ) := by positivity
  have diff (x:UnitSphere q): |sphPair V b.val x-sphPair W b' x| ≤ E :=
    sphPair_diff hq hδ hg hi x
  have hpoint (x:UnitSphere q):sphPair V b.val x ≤ sphPair W b' x+E := by linarith [(abs_le.mp (diff x)).2]
  have hpoint' (x:UnitSphere q):sphPair W b' x ≤ sphPair V b.val x+E := by linarith [(abs_le.mp (diff x)).1]
  have hI : Integrable (sphPair V b.val) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPair_cont _ _).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPair_bound hq hV b.property w).1];exact (sphPair_bound hq hV b.property w).2)
  have hI' : Integrable (sphPair W b') (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPair_cont _ _).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPair_bound hq hW hb' w).1];exact (sphPair_bound hq hW hb' w).2)
  have hmean := integral_mono hI' (hI.add (integrable_const E)) hpoint'
  change (∫ x,sphPair W b' x ∂uniformSphere q) ≤ ∫ x,sphPair V b.val x+E ∂uniformSphere q at hmean
  rw [integral_add hI (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    sphere_mean_pair hq hW,sphere_mean_pair hq hV] at hmean
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hpoint (ω j))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at hsum
  have H : (∑ j,sphPair W b' (ω j)) < (k:ℝ)*(sphMean W b'+ξ/2) :=
    lt_of_not_ge (hgood (g,i))
  change (∑ j,sphPair V b.val (ω j))/(k:ℝ) ≤ sphMean V b.val+ξ
  apply (div_le_iff₀ hkR).mpr
  have hm := mul_le_mul_of_nonneg_left hmean hkR.le
  have he := mul_le_mul_of_nonneg_left hE hkR.le
  calc
    _ ≤ (∑ j,sphPair W b' (ω j))+(k:ℝ)*E := hsum
    _ ≤ (k:ℝ)*(sphMean W b'+ξ/2)+(k:ℝ)*E := add_le_add_left H.le _
    _ ≤ (k:ℝ)*((sphMean V b.val+E)+ξ/2)+(k:ℝ)*E :=
      add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left hmean _) hkR.le) _
    _ = (sphMean V b.val+ξ/2+2*E)*(k:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hE,hξ]) hkR.le

theorem empirical_failure_bound {q k:ℕ} (hq:0<q) (hk:0<k) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    (sampleMeasure (uniformSphere q) k).real (empiricalGood q k B ξ)ᶜ ≤ ((2*(sphereGridM q B ξ:ℝ)+1)^(q+1))*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) := by
  classical
  letI := uniform_probability hq
  let M:=sphereGridM q B ξ
  let Z:=Grid q M×Fin (2*M+1)
  let μ:=sampleMeasure (uniformSphere q) k
  have hM:0<M := sphereGridM_pos _ _ _
  have hs : (empiricalGood q k B ξ)ᶜ ⊆ ⋃ z∈(Finset.univ:Finset Z),gridBad (q:=q) (k:=k) B ξ z := by
    intro ω hω
    by_contra! H
    apply hω
    apply outside_grid_good hq hk hB hξ ω
    intro z h
    apply H
    exact Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨Finset.mem_univ _,h⟩⟩
  have H := (measureReal_mono (μ:=μ) hs (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (μ:=μ) Finset.univ (gridBad B ξ))
  apply H.trans
  apply (Finset.sum_le_sum (fun z _=>gridBad_measure hq hM hB hξ z)).trans_eq
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  rw [pow_succ]
  rfl
end GS.SphericalEmpirical

end
end

/-! ## Gilbert.SphereEmpiricalLimit -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 2200000

/-- Original logarithmic growth hypothesis gives every fixed polynomial lower
bound on the independent half-count, with no upper or nonzero hypothesis
on k at finitely many early indices. -/
theorem sample_superpoly (q k:ℕ→ℕ) (hq:Tendsto q atTop atTop)
    (hlog:Tendsto (fun j=>Real.log (2*(k j:ℝ))/Real.log (q j:ℝ)) atTop atTop)
    (R:ℕ) {C:ℝ} (hC:0<C) :
    ∀ᶠ j in atTop,C*(q j:ℝ)^R ≤ k j := by
  have hqR:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hqR.eventually (eventually_ge_atTop (max 2 (2*C))),
    hlog.eventually (eventually_ge_atTop (((R+1:ℕ):ℝ)))] with j hqj hlogj
  have hq2:(2:ℝ) ≤ q j := (le_max_left _ _).trans hqj
  have hqC:2*C ≤ (q j:ℝ) := (le_max_right _ _).trans hqj
  have hqp:0<(q j:ℝ) := by linarith
  have hlq:0<Real.log (q j:ℝ) := Real.log_pos (by linarith)
  have hk0:0<k j := by
    by_contra! H
    have hk:k j=0 := by omega
    rw [hk] at hlogj
    norm_num at hlogj
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have h := (le_div_iff₀ hlq).mp hlogj
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul,Real.exp_log hqp,Real.exp_log (by positivity : 0<2*(k j:ℝ)),pow_succ] at he
  have Hd := mul_le_mul_of_nonneg_left hqC (pow_nonneg hqp.le R)
  nlinarith only [he,Hd]

def sphereBudgetConstant (B ξ:ℝ) := 8*(1+B)^2*(2*(2*(8*(1+B)/ξ+2)+1)+1)/ξ^2

lemma sphereBudget_decay {q k:ℕ} (hq:0<q) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (hbig:sphereBudgetConstant B ξ*(q:ℝ)^7 ≤ k) :
    ((2*(sphereGridM q B ξ:ℝ)+1)^(q+1))*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) ≤ Real.exp (-(q:ℝ)) := by
  let Q:ℝ:=q
  let M:=sphereGridM q B ξ
  let R:=Q^2+B
  let D:=8*(1+B)/ξ+2
  let K:=2*(2*D+1)+1
  have Q1:1 ≤ Q := by dsimp[Q];exact_mod_cast hq
  have Q0:0<Q := by dsimp[Q];positivity
  have Q2:1 ≤ Q^2 := one_le_pow₀ Q1
  have R0:0<R := by dsimp[R];positivity
  have hR:R ≤ (1+B)*Q^2 := by dsimp[R];nlinarith [mul_nonneg hB.le (sub_nonneg.mpr Q2)]
  have hM : (M:ℝ) ≤ 8*R/ξ+2 := by
    dsimp[M,sphereGridM,R,Q]
    push_cast
    have H:=Nat.ceil_lt_add_one (show 0 ≤ 8*((q:ℝ)^2+B)/ξ by positivity)
    linarith
  have hM' : (M:ℝ) ≤ D*Q^2 := by
    have H:=mul_le_mul_of_nonneg_left hR (show 0 ≤ 8/ξ by positivity)
    calc
      _ ≤ 8*R/ξ+2 := hM
      _ = (8/ξ)*R+2 := by ring
      _ ≤ (8/ξ)*((1+B)*Q^2)+2*Q^2 := add_le_add H (by simpa using (mul_le_mul_of_nonneg_left Q2 (by norm_num:0 ≤ (2:ℝ))))
      _ = _ := by dsimp[D];ring
  have hbase : 0<2*(M:ℝ)+1 := by positivity
  have hlog : Real.log (2*(M:ℝ)+1) ≤ (2*D+1)*Q^2 := by
    have H:=Real.log_le_sub_one_of_pos hbase
    nlinarith [hM',Q2]
  have hD : 0<D:=by dsimp[D];positivity
  have hK:0<K:=by dsimp[K];positivity
  have hEntropy : (Q+1)*Real.log (2*(M:ℝ)+1) ≤ 2*(2*D+1)*Q^3 := by
    have H:=mul_le_mul_of_nonneg_left hlog (show 0 ≤ Q+1 by positivity)
    have HH:=mul_le_mul_of_nonneg_left (show Q+1 ≤ 2*Q by linarith)
      (show 0 ≤ (2*D+1)*Q^2 by positivity)
    calc
      _ ≤ (Q+1)*((2*D+1)*Q^2) := H
      _ = (2*D+1)*Q^2*(Q+1) := by ring
      _ ≤ (2*D+1)*Q^2*(2*Q) := HH
      _ = _ := by ring
  have hDens : 2*R^2 ≤ 2*(1+B)^2*Q^4 := by
    have H:=pow_le_pow_left₀ R0.le hR 2
    nlinarith only [H]
  have hC : 8*(1+B)^2*K/ξ^2*Q^7 ≤ (k:ℝ) := by simpa only [sphereBudgetConstant,Q,K,D] using hbig
  have hNeg : K*Q^3 ≤ (k:ℝ)*(ξ/2)^2/(2*R^2) := by
    apply (le_div_iff₀ (by positivity : 0<2*R^2)).mpr
    have H:=mul_le_mul_of_nonneg_left hDens (show 0 ≤ K*Q^3 by positivity)
    have H' := mul_le_mul_of_nonneg_right hC (sq_nonneg (ξ/2))
    have he : 8*(1+B)^2*K/ξ^2*Q^7*(ξ/2)^2 = K*Q^3*(2*(1+B)^2*Q^4) := by
      field_simp [hξ.ne'];ring
    rw [he] at H'
    exact H.trans H'
  change (2*(M:ℝ)+1)^(q+1)*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*R^2)) ≤ Real.exp (-Q)
  rw [←Real.exp_log hbase,←Real.exp_nat_mul,←Real.exp_add,Nat.cast_add,Nat.cast_one]
  apply Real.exp_le_exp.mpr
  have H := sub_le_sub hEntropy hNeg
  have HQ : Q ≤ Q^3 := by nlinarith [mul_nonneg Q0.le (sub_nonneg.mpr Q2)]
  have hh : 2*(2*D+1)*Q^3-K*Q^3= -Q^3 := by dsimp[K];ring
  rw [hh] at H
  change (Q+1)*Real.log (2*(M:ℝ)+1)+ -(k:ℝ)*(ξ/2)^2/(2*R^2) ≤ -Q
  calc
    _ = (Q+1)*Real.log (2*(M:ℝ)+1)-(k:ℝ)*(ξ/2)^2/(2*R^2) := by ring
    _ ≤ -Q^3 := H
    _ ≤ -Q := neg_le_neg HQ

def empiricalGoodAntipodal (q k:ℕ) (B ξ:ℝ) : Set (Fin k→UnitSphere q) :=
  {ω | ∀ (v:Space q),‖v‖=1→∀ b:ℝ,|b| ≤ B →
    (∑ i:Fin k×Bool,max (Real.sqrt q*inner ℝ v
      (if i.2 then (ω i.1:Space q) else -(ω i.1:Space q))-b) 0)/(2*(k:ℝ)) ≤ (∫ w:UnitSphere q,max (Real.sqrt q*inner ℝ v (w:Space q)-b) 0 ∂uniformSphere q)+ξ}

lemma sphY_actual {q:ℕ} (v:Space q) (w:UnitSphere q) :
    sphY (fun i=>v i) w=Real.sqrt q*inner ℝ v (w:Space q) := by
  rw [sphY,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  congr 1
  apply Finset.sum_congr rfl;intro i _;change v i*(w:Space q) i=(w:Space q) i*v i;ring

lemma antipodal_sum_eq {q k:ℕ} (hk:0<k) (v:Space q) (b:ℝ) (ω:Fin k→UnitSphere q) :
    (∑ i:Fin k×Bool,max (Real.sqrt q*inner ℝ v
      (if i.2 then (ω i.1:Space q) else -(ω i.1:Space q))-b) 0)/(2*(k:ℝ)) =
      (∑ i,sphPair (fun j=>v j) b (ω i))/(k:ℝ) := by
  have hkR:0<(k:ℝ) := Nat.cast_pos.mpr hk
  rw [Fintype.sum_prod_type]
  have he (i:Fin k) : (∑ j:Bool,max (Real.sqrt q*inner ℝ v (if j then (ω i:Space q) else -(ω i:Space q))-b) 0)=
      2*sphPair (fun j=>v j) b (ω i) := by
    rw [Fintype.sum_bool,sphPair,sphPositive,sphPositive,sphY_actual,sphY_actual,sphereNeg_val]
    simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false]
    ring
  simp_rw [he,←Finset.mul_sum]
  field_simp [hkR.ne'] <;> ring

lemma empiricalGood_eq_antipodal (q k:ℕ) (hk:0<k) (B ξ:ℝ) :
    empiricalGood q k B ξ=empiricalGoodAntipodal q k B ξ := by
  ext ω
  change (∀ v:UnitSphere q,∀ b:{b:ℝ // |b| ≤ B},_) ↔
    (∀ v:Space q,‖v‖=1→∀ b:ℝ,|b| ≤ B→_)
  constructor
  · intro H v hv b hb
    have h := H ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩ ⟨b,hb⟩
    change (∑ i,sphPair (fun j=>v j) b (ω i))/(k:ℝ) ≤ sphMean (fun j=>v j) b+ξ at h
    rw [antipodal_sum_eq hk]
    simpa only [sphMean,sphPositive,sphY_actual] using h
  · intro H v b
    have h := H (v:Space q) (sphere_norm v) b.val b.property
    rw [antipodal_sum_eq hk] at h
    simpa only [sphMean,sphPositive,sphY_actual] using h

/-- Literal Lemma 4.2: with the actual product of normalized Euclidean
sphere surface measures, the probability of simultaneous empirical
positive-part inequalities tends to one for every fixed B,ξ>0.
The sample cardinal n is 2*k exactly, and the event contains all unit
directions and every real threshold |b| ≤ B. -/
theorem empirical_antipodal_sphere_limit (q k:ℕ→ℕ)
    (hq:Tendsto q atTop atTop)
    (hlog:Tendsto (fun j=>Real.log (2*(k j:ℝ))/Real.log (q j:ℝ)) atTop atTop)
    {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    Tendsto (fun j=>(sampleMeasure (uniformSphere (q j)) (k j)).real
      (empiricalGoodAntipodal (q j) (k j) B ξ)) atTop (𝓝 1) := by
  have hC : 0<sphereBudgetConstant B ξ := by unfold sphereBudgetConstant;positivity
  have hbig := sample_superpoly q k hq hlog 7 hC
  have hkp := sample_superpoly q k hq hlog 0 (show 0<(1:ℝ) by norm_num)
  have hqR : Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hE : Tendsto (fun j=>Real.exp (-(q j:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hqR
  have hlo : Tendsto (fun j=>1-Real.exp (-(q j:ℝ))) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),hkp,hbig] with j hj hkj H
    have hqp:0<q j := by omega
    have hK:0<k j := by
      have h1: (1:ℝ) ≤ k j := by simpa only [pow_zero,mul_one] using hkj
      exact Nat.cast_pos.mp (by linarith : 0<(k j:ℝ))
    letI:=uniform_probability hqp
    rw [←empiricalGood_eq_antipodal (q j) (k j) hK]
    have hg:=empirical_failure_bound hqp hK hB hξ
    have hbound:=sphereBudget_decay hqp hB hξ H
    have h := hg.trans hbound
    rw [measureReal_compl (empiricalGood_closed _ _ _ _).measurableSet,measureReal_def,measure_univ,ENNReal.toReal_one] at h
    linarith
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ))] with j hj
    letI:=uniform_probability (by omega : 0<q j)
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by rw [measureReal_def,measure_univ,ENNReal.toReal_one])
-- Auxiliary axiom audit in scripts/auxiliary.json
end GS.SphericalEmpirical

end
end
