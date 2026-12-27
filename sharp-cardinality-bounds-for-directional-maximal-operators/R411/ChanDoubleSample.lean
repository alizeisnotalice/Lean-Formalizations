module

public import R411.FourierIntegralBridge
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.Algebra.Module.Cardinality
public import R411.GeometryPolyhedronReceiver
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Combinatorics.SetFamily.Shatter

/-! ## R411.GeometryGeneralPosition -/

@[expose] public section
namespace R411
open Set Filter Metric Polynomial
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Full finite general position means every subset of size at most d+1
is affinely independent, not just distinct labelled directions. -/
def geometryGeneralPosition {d : ℕ} {Q : Type} (y : Q→DVec d) : Prop :=
  ∀ k : ℕ,k≤d+1→∀ e : Fin k ↪ Q,AffineIndependent ℝ (y ∘ e)

def geometryMomentPath {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) (t : ℝ) (q : Q) : DVec d :=
  y q+t•((WithLp.equiv 2 _).symm (fun i : Fin d=>u q^(i.val+1))-y q)

lemma geometryMomentPath_apply {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) (t : ℝ) (q : Q) (i : Fin d) :
    geometryMomentPath y u t q i=y q i+t*(u q^(i.val+1)-y q i) := rfl

lemma geometryMomentPath_continuous {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) :
    Continuous (geometryMomentPath y u) := by
  apply continuous_pi
  intro q
  exact continuous_const.add (continuous_id.smul continuous_const)

@[simp] lemma geometryMomentPath_zero {d : ℕ} {Q : Type} (y : Q→DVec d) (u : Q→ℝ) :
    geometryMomentPath y u 0=y := by funext q; simp [geometryMomentPath]

def geometryMomentMatrix {d k : ℕ} {Q : Type} (hk : k≤d+1) (y : Q→DVec d)
    (e : Fin k ↪ Q) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j=>if h : j.val=0 then 1 else y (e i) ⟨j.val-1,by omega⟩

def geometryMomentPolyMatrix {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) : Matrix (Fin k) (Fin k) ℝ[X] :=
  fun i j=>if h : j.val=0 then 1 else
    C (y (e i) ⟨j.val-1,by omega⟩)+X*C (u (e i)^j.val-y (e i) ⟨j.val-1,by omega⟩)

lemma geometryMomentPolyMatrix_eval {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) (t : ℝ) :
    (geometryMomentPolyMatrix hk y u e).map (eval t)=geometryMomentMatrix hk (geometryMomentPath y u t) e := by
  ext i j
  change eval t (geometryMomentPolyMatrix hk y u e i j) = geometryMomentMatrix hk (geometryMomentPath y u t) e i j
  unfold geometryMomentPolyMatrix geometryMomentMatrix
  split_ifs with h
  · simp
  · rw [eval_add,eval_mul,eval_C,eval_X,eval_C,geometryMomentPath_apply,show j.val-1+1=j.val by omega]

lemma geometryMomentMatrix_one {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (e : Fin k ↪ Q) :
    geometryMomentMatrix hk (geometryMomentPath y u 1) e=Matrix.vandermonde (u ∘ e) := by
  ext i j
  unfold geometryMomentMatrix Matrix.vandermonde
  simp only [Matrix.of_apply,Function.comp_apply]
  split_ifs with h
  · rw [h,pow_zero]
  · rw [geometryMomentPath_apply,show j.val-1+1=j.val by omega]
    ring

lemma geometryMomentPoly_det_ne_zero {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (u : Q→ℝ) (hu : Function.Injective u) (e : Fin k ↪ Q) :
    (geometryMomentPolyMatrix hk y u e).det≠0 := by
  intro H
  have HH := congrArg (eval (1:ℝ)) H
  change (evalRingHom (1:ℝ)) _=(evalRingHom (1:ℝ)) _ at HH
  rw [RingHom.map_det,map_zero] at HH
  change ((geometryMomentPolyMatrix hk y u e).map (eval (1:ℝ))).det=0 at HH
  rw [geometryMomentPolyMatrix_eval,geometryMomentMatrix_one] at HH
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr (hu.comp e.injective)) HH

lemma geometryMomentMatrix_independent {d k : ℕ} {Q : Type} (hk : k≤d+1)
    (y : Q→DVec d) (e : Fin k ↪ Q) (h : (geometryMomentMatrix hk y e).det≠0) :
    AffineIndependent ℝ (y ∘ e) := by
  rw [affineIndependent_iff_of_fintype]
  intro v hv0 hv i
  rw [Finset.weightedVSub_eq_linear_combination _ hv0] at hv
  have H : Matrix.vecMul v (geometryMomentMatrix hk y e)=0 := by
    ext j
    simp only [Matrix.vecMul,dotProduct,Pi.zero_apply,geometryMomentMatrix]
    by_cases hj : j.val=0
    · simpa [hj] using! hv0
    · have HH := congrArg (EuclideanSpace.proj ⟨j.val-1,by omega⟩) hv
      rw [map_sum,map_zero] at HH
      simp only [map_smul,smul_eq_mul,Function.comp_apply] at HH
      simpa [hj] using! HH
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero h H) i

/-- Generic perturbations really are dense for finite labelled arbitrary
input configurations. Along a moment-curve interpolation every
minor determinant is a nonzero univariate polynomial; only finitely
many scalar perturbation parameters are excluded. -/
theorem geometryGeneralPosition_dense_box {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (hy : ∀ a j,|y a j|≤1) :
    y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ geometryGeneralPosition z} := by
  let u (q : Q) : ℝ := ((Fintype.equivFin Q q).val:ℝ)
  have hu : Function.Injective u := by
    intro x z h
    apply (Fintype.equivFin Q).injective
    apply Fin.val_injective
    unfold u at h
    exact_mod_cast h
  let Bad := ⋃ k : Fin (d+2),⋃ e : Fin k.val ↪ Q,
    {t : ℝ | IsRoot (geometryMomentPolyMatrix (show k.val≤d+1 by omega) y u e).det t}
  have hBad : Bad.Finite := by
    exact finite_iUnion (fun k=>finite_iUnion (fun e=>finite_setOf_isRoot
      (geometryMomentPoly_det_ne_zero (show k.val≤d+1 by omega) y u hu e)))
  have hDense : Dense Badᶜ := hBad.countable.dense_compl ℝ
  let V : Set (Q→DVec d) := {z | ∀ a j,|z a j|<2}
  have hV : IsOpen V := by
    rw [show V=⋂ a : Q,⋂ j : Fin d,{z : Q→DVec d | |z a j|<2} by ext z; simp [V]]
    exact isOpen_iInter_of_finite (fun a=>isOpen_iInter_of_finite (fun j=>
      isOpen_lt (((EuclideanSpace.proj j).continuous.comp (continuous_apply a)).abs) continuous_const))
  have hY : y∈V := fun a j=>(hy a j).trans_lt (by norm_num)
  let φ := geometryMomentPath y u
  have hφ : Continuous φ := geometryMomentPath_continuous y u
  let T := φ ⁻¹' V ∩ Badᶜ
  have h00 : (0:ℝ)∈φ ⁻¹' V := by simpa [φ] using! hY
  have hT : (0:ℝ)∈closure T := by
    apply _root_.mem_closure_iff.2
    intro W hW h0W
    have hO : IsOpen (W∩φ ⁻¹' V) := hW.inter (hV.preimage hφ)
    obtain ⟨t,ht,hB⟩ := hDense.inter_open_nonempty _ hO ⟨0,h0W,h00⟩
    exact ⟨t,ht.1,ht.2,hB⟩
  have hSub : φ '' T⊆{z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ geometryGeneralPosition z} := by
    rintro z ⟨t,ht,rfl⟩
    have hGood : φ t∈V := ht.1
    refine ⟨fun a j=>(hGood a j).le,?_⟩
    intro k hk e
    let k' : Fin (d+2) := ⟨k,by omega⟩
    have hR : ¬IsRoot (geometryMomentPolyMatrix hk y u e).det t := by
      intro hR
      apply ht.2
      apply mem_iUnion.mpr
      refine ⟨k',mem_iUnion.mpr ⟨e,?_⟩⟩
      exact hR
    apply geometryMomentMatrix_independent hk _ e
    intro H
    apply hR
    change (evalRingHom t) _=0
    rw [RingHom.map_det]
    change ((geometryMomentPolyMatrix hk y u e).map (eval t)).det=0
    rw [geometryMomentPolyMatrix_eval]
    exact H
  apply closure_mono hSub
  have H := image_closure_subset_closure_image hφ (show φ 0∈φ '' closure T from ⟨0,hT,rfl⟩)
  simpa [φ] using! H

end
end R411

end

/-! ## R411.GeometryGenericReceiver -/

@[expose] public section
namespace R411
open Set
noncomputable section
set_option maxHeartbeats 1200000

/-- The remaining geometric problem is the existence of the actual
Chan hierarchy only on finite generic points. Generic density, facet
comparison, Fourier estimates and analytic assembly are all internal. -/
def ActualChanGenericPolyhedronHierarchy (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<S ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤2)→ geometryGeneralPosition y→
      Nonempty (ActualPolyhedronTreeData d b bcap S B F Ccross q Q y)

theorem actualPolyhedronGeometricDensity_of_generic {d : ℕ}
    (h : ActualChanGenericPolyhedronHierarchy d) : ActualPolyhedronGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,hG⟩:=h
  refine ⟨b,bcap,S,B,F,Ccross,hb,hcap,hS,hF,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (geometryGeneralPosition_dense_box y hy)
  rintro z ⟨hz,hgen⟩
  exact ⟨hz,hG q hq hc z hz hgen⟩

/-- The exact three paper conclusions, with ONLY a purely finite convex
geometric hierarchy assertion on generic directions remaining. The
uniform branching cap is independent of the synchronous scale b. -/
theorem paper_R411_main_from_generic_polyhedron_hierarchy
    (h : ∀ d : ℕ,2≤d→ActualChanGenericPolyhedronHierarchy d) :
    PaperR411MainTheorems :=
  paper_R411_main_from_one_ingredient (fun d hd=>
    actualSmoothGeometricDensity_of_polyhedron (actualPolyhedronGeometricDensity_of_generic (h d hd)))

end
end R411

end

/-! ## R411.GeometryPolytopeVertices -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def geometryActive {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) : Finset (Fin F) :=
  Finset.univ.filter (fun i=>c i+inner ℝ (a i) x=0)

def geometryActiveSpan {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) : Submodule ℝ (DVec d) :=
  Submodule.span ℝ (a '' (geometryActive a c x : Set (Fin F)))

def geometryVertices {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) : Set (DVec d) :=
  {x | x∈geometryPolytope a c ∧ geometryActiveSpan a c x=⊤}

lemma geometryActive_mem {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) (x : DVec d) (i : Fin F) :
    i∈geometryActive a c x↔c i+inner ℝ (a i) x=0 := by simp [geometryActive]

lemma geometryActive_annihilator {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (x : DVec d) (h : geometryActiveSpan a c x≠⊤) :
    ∃ v : DVec d,v≠0 ∧ ∀ i∈geometryActive a c x,inner ℝ (a i) v=0 := by
  let U := geometryActiveSpan a c x
  have hU : Uᗮ ≠ ⊥ := fun hh=>h (U.orthogonal_eq_bot_iff.mp hh)
  obtain ⟨v,hv,hv0⟩ := (Submodule.ne_bot_iff _).mp hU
  exact ⟨v,hv0,fun i hi=>U.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_image_of_mem a hi)) hv⟩

lemma geometryPolytope_negative_slope {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (x v : DVec d) (hx : x∈geometryPolytope a c) (hv : v≠0) :
    ∃ i : Fin F,inner ℝ (a i) v<0 := by
  by_contra! H
  have hN : 0<‖v‖ := norm_pos_iff.mpr hv
  have hR0 : 0≤R := (norm_nonneg _).trans (hR x hx)
  let t := (R+‖x‖+1)/‖v‖
  have ht : 0≤t := by dsimp [t]; positivity
  have hy : x+t•v∈geometryPolytope a c := by
    intro i
    rw [inner_add_right,real_inner_smul_right,← add_assoc]
    exact add_nonneg (hx i) (mul_nonneg ht (H i))
  have Hnorm := norm_sub_le (x+t•v) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at Hnorm
  have hT : t*‖v‖=R+‖x‖+1 := div_mul_cancel₀ _ hN.ne'
  linarith [hR _ hy]

lemma geometryPolytope_step {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (x v : DVec d) (hx : x∈geometryPolytope a c) (hv : v≠0)
    (hA : ∀ i∈geometryActive a c x,inner ℝ (a i) v=0) :
    ∃ t : ℝ,0<t ∧ x+t•v∈geometryPolytope a c ∧
      geometryActive a c x ⊂ geometryActive a c (x+t•v) := by
  let I : Finset (Fin F) := Finset.univ.filter (fun i=>inner ℝ (a i) v<0)
  obtain ⟨i,hi⟩ := geometryPolytope_negative_slope a c R hR x v hx hv
  have hI : I.Nonempty := ⟨i,by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let f (i : Fin F) := (c i + inner ℝ (a i) x)/(-inner ℝ (a i) v)
  obtain ⟨l,hl,hmin⟩ := I.exists_min_image f hI
  have hneg : inner ℝ (a l) v<0 := (Finset.mem_filter.mp hl).2
  have hmargin : 0<c l+inner ℝ (a l) x := by
    apply lt_of_le_of_ne (hx l)
    intro h
    have HH := hA l ((geometryActive_mem a c x l).mpr h.symm)
    linarith
  have ht : 0<f l := div_pos hmargin (neg_pos.mpr hneg)
  refine ⟨f l,ht,?_,?_⟩
  · intro j
    rw [inner_add_right,real_inner_smul_right,← add_assoc]
    by_cases h : inner ℝ (a j) v<0
    · have H := (le_div_iff₀ (neg_pos.mpr h)).mp (hmin j (by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      linarith
    · exact add_nonneg (hx j) (mul_nonneg ht.le (le_of_not_gt h))
  · rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_,?_⟩
    · intro j hj
      rw [geometryActive_mem,inner_add_right,real_inner_smul_right,hA j hj,mul_zero,add_zero]
      exact (geometryActive_mem a c x j).mp hj
    · intro H
      have H1 : l∈geometryActive a c (x+f l•v) := by
        rw [geometryActive_mem,inner_add_right,real_inner_smul_right]
        have E : f l*(-inner ℝ (a l) v)=c l+inner ℝ (a l) x :=
          div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
        rw [mul_neg] at E
        linarith
      rw [← H] at H1
      exact hneg.ne (hA l H1)

/-- A bounded finite half-space polytope equals the convex hull of the
points whose active normals span. This is a full proof (not a call to a
polyhedral representation theorem): each nonvertex splits on the
opposite sides of a null-active direction, increasing active count. -/
theorem geometryPolytope_eq_convexHull_vertices {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R) :
    geometryPolytope a c=convexHull ℝ (geometryVertices a c) := by
  apply Subset.antisymm
  · have H (m : ℕ) : ∀ x∈geometryPolytope a c,
          F-(geometryActive a c x).card=m→x∈convexHull ℝ (geometryVertices a c) := by
      induction m using Nat.strong_induction_on with
      | ind m IH =>
        intro x hx hm
        by_cases hz : geometryActiveSpan a c x=⊤
        · exact subset_convexHull ℝ _ ⟨hx,hz⟩
        · obtain ⟨v,hv,hA⟩ := geometryActive_annihilator a c x hz
          obtain ⟨s,hs,hx₁,hS₁⟩ := geometryPolytope_step a c R hR x v hx hv hA
          obtain ⟨t,ht,hx₂,hS₂⟩ := geometryPolytope_step a c R hR x (-v) hx
            (neg_ne_zero.mpr hv) (fun i hi=>by rw [inner_neg_right,hA i hi,neg_zero])
          have hcard (z : DVec d) : (geometryActive a c z).card≤F :=
            (Finset.card_le_univ _).trans (by simp)
          have hlt₁ : F-(geometryActive a c (x+s•v)).card < m := by
            have hh := Finset.card_lt_card hS₁
            have h1 := hcard (x+s•v)
            omega
          have hlt₂ : F-(geometryActive a c (x+t•(-v))).card < m := by
            have hh := Finset.card_lt_card hS₂
            have h2 := hcard (x+t•(-v))
            omega
          have h1 := IH _ hlt₁ _ hx₁ rfl
          have h2 := IH _ hlt₂ _ hx₂ rfl
          let p := t/(s+t)
          let q := s/(s+t)
          have hp : 0≤p := div_nonneg ht.le (by positivity)
          have hq : 0≤q := div_nonneg hs.le (by positivity)
          have hpq : p+q=1 := by dsimp [p,q]; field_simp <;> ring
          have hpqs : p*s=q*t := by dsimp [p,q]; ring
          have H := (convex_convexHull ℝ (geometryVertices a c)) h1 h2 hp hq hpq
          have E : p•(x+s•v)+q•(x+t•(-v))=x := by
            rw [smul_add,smul_add,smul_smul,smul_smul,smul_neg,hpqs]
            calc
              _=(p+q)•x := by rw [add_smul]; abel
              _=x := by rw [hpq,one_smul]
          simpa only [E] using! H
    exact fun x hx=>H _ x hx rfl
  · exact convexHull_min (fun x hx=>hx.1) (geometryPolytope_convex _ _)

/-- Distinct vertices have different active-index sets. Thus a polytope
with F half spaces has at most 2^F vertices, even if many constraints
are redundant, tangent or coincident. -/
theorem geometryVertices_active_injective {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    Function.Injective (fun x : geometryVertices a c=>geometryActive a c x.val) := by
  intro x y hxy
  apply Subtype.ext
  have hs : geometryActiveSpan a c x.val=⊤ := x.property.2
  have H : x.val-y.val∈(geometryActiveSpan a c x.val)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i,hi,rfl⟩ := hw
      have Hx := (geometryActive_mem a c x.val i).mp hi
      have hi' : i∈geometryActive a c y.val := by
        rw [← show geometryActive a c x.val=geometryActive a c y.val from hxy]
        exact hi
      have Hy := (geometryActive_mem a c y.val i).mp hi'
      rw [inner_sub_right]
      linarith
    | zero => simp
    | add w z hw hz hw' hz' => rw [inner_add_left,hw',hz',add_zero]
    | smul r w hw hw' => rw [real_inner_smul_left,hw',mul_zero]
  rw [hs,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at H
  exact sub_eq_zero.mp H

theorem geometryVertices_finite {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ) :
    (geometryVertices a c).Finite :=
by
  letI : Finite (geometryVertices a c) := Finite.of_injective _ (geometryVertices_active_injective a c)
  exact Set.toFinite _

end
end R411

end

/-! ## R411.GeometrySimplexCover -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Extend an affinely independent finite subset within a full affine
span; unlike arbitrary ambient extension, all extra vertices remain
within the original finite generating set. -/
theorem geometryAffineExtend {d : ℕ} {s u : Set (DVec d)}
    (hsu : s⊆u) (hne : s.Nonempty) (hs : AffineIndependent ℝ ((↑):s→DVec d))
    (hu : affineSpan ℝ u=⊤) :
    ∃ t : Set (DVec d),s⊆t ∧ t⊆u ∧ AffineIndependent ℝ ((↑):t→DVec d) ∧ affineSpan ℝ t=⊤ := by
  obtain ⟨p,hp⟩:=hne
  let T := (fun q : DVec d=>q-ᵥp) '' (u\{p})
  let S := (fun q : DVec d=>q-ᵥp) '' (s\{p})
  have hST : S⊆T := Set.image_mono (diff_subset_diff_left hsu)
  have hS : LinearIndepOn ℝ id S := by
    rw [← linearIndependent_subtype_iff]
    exact (affineIndependent_set_iff_linearIndependent_vsub ℝ hp).mp hs
  let W := hS.extend hST
  have hSW : S⊆W := hS.subset_extend hST
  have hWT : W⊆T := hS.extend_subset hST
  have hW : LinearIndepOn ℝ id W := hS.linearIndepOn_extend hST
  have hT : Submodule.span ℝ T=⊤ := by
    have H := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (DVec d) (DVec d) hu
    rw [vectorSpan_eq_span_vsub_set_right_ne ℝ (hsu hp)] at H
    exact H
  have hWtop : Submodule.span ℝ W=⊤ := (hS.span_extend_eq_span hST).trans hT
  let t := {p} ∪ (fun v : DVec d=>v+ᵥp) '' W
  have h0 : ∀ v : DVec d,v∈W→v≠0 := by
    intro v hv
    obtain ⟨q,hq,rfl⟩:=hWT hv
    exact vsub_ne_zero.mpr hq.2
  have hInd : AffineIndependent ℝ ((↑):t→DVec d) := by
    rw [← linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ h0 p]
    rw [linearIndependent_subtype_iff]
    exact hW
  refine ⟨t,?_,?_,hInd,affineSpan_singleton_union_vadd_eq_top_of_span_eq_top p (by simpa only [Subtype.range_coe] using! hWtop)⟩
  · intro q hq
    by_cases hqp : q=p
    · exact Or.inl hqp
    · exact Or.inr ⟨q-ᵥp,hSW ⟨q,⟨hq,hqp⟩,rfl⟩,vsub_vadd _ _⟩
  · intro q hq
    rcases hq with hq|⟨v,hv,rfl⟩
    · exact (mem_singleton_iff.mp hq) ▸ hsu hp
    · obtain ⟨r,hr,rfl⟩ := hWT hv
      change (r -ᵥ p) +ᵥ p ∈ u
      rw [vsub_vadd]
      exact hr.1

/-- A finite generating vertex set with full affine span yields a
uniform finite list of actual full-dimensional simplex vertex tuples.
Every point of its convex hull is covered with nonnegative
barycentric weights; zero weights are permitted on faces. -/
theorem geometryFiniteVertexSimplexCover {d V : ℕ} (hV : 0<V)
    (v : Fin V→DVec d) (hspan : affineSpan ℝ (range v)=⊤) :
    ∃ z : (Fin (d+1)→Fin V)→Fin (d+1)→DVec d,
      (∀ q,AffineIndependent ℝ (z q)) ∧ (∀ q l,z q l∈range v) ∧
      ∀ x∈convexHull ℝ (range v),∃ q,∃ lam : Fin (d+1)→ℝ,
        (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z q l := by
  have H (x : DVec d) (hx : x∈convexHull ℝ (range v)) :
      ∃ (q : Fin (d+1)→Fin V) (lam : Fin (d+1)→ℝ),
      AffineIndependent ℝ (v ∘ q) ∧ (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•v (q l) := by
    rw [convexHull_eq_union] at hx
    simp only [mem_iUnion,exists_prop] at hx
    obtain ⟨t,ht,hInd,hx⟩:=hx
    have htne : (t : Set (DVec d)).Nonempty := by
      by_contra! h
      rw [h,convexHull_empty] at hx
      exact hx
    obtain ⟨U,hTU,hUV,hU,hUtop⟩ := geometryAffineExtend ht htne hInd hspan
    have hfin : U.Finite := (finite_range v).subset hUV
    letI : Fintype U := hfin.fintype
    have hcard : Fintype.card U=d+1 := by
      have E := (hU.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp (by simpa using! hUtop)
      simpa [finrank_euclideanSpace_fin] using! E
    let e : Fin (d+1)≃U := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨q,hq⟩ : ∃ q : Fin (d+1)→Fin V,∀ l,v (q l)=(e l).val := by
      have HH (l : Fin (d+1)) : (e l).val∈range v := hUV (e l).property
      choose q hq using HH
      exact ⟨q,hq⟩
    have hInd' : AffineIndependent ℝ (v ∘ q) := by
      have HH := hU.comp_embedding e.toEmbedding
      change AffineIndependent ℝ (fun l=> (e l).val) at HH
      simpa only [Function.comp_def,hq] using! HH
    have hRange : range (v ∘ q)=U := by
      ext u
      constructor
      · rintro ⟨l,rfl⟩
        rw [Function.comp_apply,hq]
        exact (e l).property
      · intro hu
        refine ⟨e.symm ⟨u,hu⟩,?_⟩
        rw [Function.comp_apply,hq,e.apply_symm_apply]
    have hx' := (convexHull_mono hTU) hx
    rw [← hRange] at hx'
    let B : AffineBasis (Fin (d+1)) ℝ (DVec d) :=
      ⟨v ∘ q,hInd',by rw [hRange]; exact hUtop⟩
    have hL : ∀ l,0≤B.coord l x := by
      rw [← show convexHull ℝ (range B)=convexHull ℝ (range (v ∘ q)) by rfl,
        B.convexHull_eq_nonneg_coord] at hx'
      exact hx'
    refine ⟨q,fun l=>B.coord l x,hInd',hL,B.sum_coord_apply_eq_one _,?_⟩
    have HB := B.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (B.sum_coord_apply_eq_one x)] at HB
    exact HB.symm
  letI : Nonempty (Fin V) := ⟨⟨0,hV⟩⟩
  obtain ⟨q₀,lam₀,hq₀,_,_,_⟩:=H (v ⟨0,hV⟩) (subset_convexHull _ _ (mem_range_self _))
  let z (q : Fin (d+1)→Fin V) := if AffineIndependent ℝ (v ∘ q) then v ∘ q else v ∘ q₀
  refine ⟨z,?_,?_,?_⟩
  · intro q
    unfold z
    split_ifs with h <;> assumption
  · intro q l
    unfold z
    split_ifs <;> exact mem_range_self _
  · intro x hx
    obtain ⟨q,lam,hq,hL,hSum,hEq⟩:=H x hx
    exact ⟨q,lam,hL,hSum,by simpa [z,hq,Function.comp_apply] using! hEq⟩


/-- Explicit cardinal bound and padded vertex enumeration with no
duplicate-related loss. -/
theorem geometryVertices_enum {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (hne : (geometryVertices a c).Nonempty) :
    ∃ v : Fin (2^F)→DVec d,range v=geometryVertices a c := by
  letI : Fintype (geometryVertices a c) := (geometryVertices_finite a c).fintype
  have hcard : Fintype.card (geometryVertices a c)≤2^F := by
    have H := Fintype.card_le_of_injective _ (geometryVertices_active_injective a c)
    simpa [Fintype.card_finset] using! H
  obtain ⟨z,hz⟩:=hne
  let e := Fintype.equivFin (geometryVertices a c)
  let v (i : Fin (2^F)) : DVec d :=
    if h : i.val < Fintype.card (geometryVertices a c) then (e.symm ⟨i.val,h⟩).val else z
  refine ⟨v,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    unfold v
    split_ifs
    · exact (e.symm _).property
    · exact hz
  · intro hx
    let j := e ⟨x,hx⟩
    refine ⟨⟨j.val,j.isLt.trans_le hcard⟩,?_⟩
    unfold v
    rw [dif_pos j.isLt]
    change (e.symm (e ⟨x,hx⟩)).val=x
    rw [e.symm_apply_apply]

/-- Full dimensional bounded finite half-space polyhedron has a
uniformly bounded cover by genuine full simplices, with no
triangulation-existence assumption. -/
theorem geometryPolytope_simplexCover {d F : ℕ} (a : Fin F→DVec d) (c : Fin F→ℝ)
    (R : ℝ) (hR : ∀ x∈geometryPolytope a c,‖x‖≤R)
    (hint : (interior (geometryPolytope a c)).Nonempty) :
    ∃ z : Fin ((2^F)^(d+1))→Fin (d+1)→DVec d,
      (∀ q,AffineIndependent ℝ (z q)) ∧
      (∀ q l,z q l∈closure (interior (geometryPolytope a c))) ∧
      ∀ x∈geometryPolytope a c,∃ q,∃ lam : Fin (d+1)→ℝ,
        (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z q l := by
  have HE := geometryPolytope_eq_convexHull_vertices a c R hR
  have hne := hint.mono interior_subset
  rw [HE] at hne
  have hV : (geometryVertices a c).Nonempty := by
    by_contra! h
    rw [h,convexHull_empty] at hne
    exact not_nonempty_empty hne
  obtain ⟨v,hv⟩ := geometryVertices_enum a c hV
  have hspan : affineSpan ℝ (range v)=⊤ := by
    rw [hv,← affineSpan_convexHull,← HE]
    exact affineSpan_eq_top_of_nonempty_interior (by simpa [(geometryPolytope_convex a c).convexHull_eq] using! hint)
  obtain ⟨z,hz,hV',hCover⟩ :=
    geometryFiniteVertexSimplexCover (by positivity : 0 < 2^F) v hspan
  have hcard : Fintype.card (Fin (d+1)→Fin (2^F))=(2^F)^(d+1) := by simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨z ∘ e,fun i=>hz _,?_,?_⟩
  · intro q l
    rw [Function.comp_apply]
    have H := hV' (e q) l
    rw [hv] at H
    rw [(geometryPolytope_convex a c).closure_interior_eq_closure_of_nonempty_interior hint,
        (geometryPolytope_closed a c).closure_eq]
    exact H.1
  · intro x hx
    rw [HE,← hv] at hx
    obtain ⟨q,lam,hL,hSum,hEq⟩:=hCover x hx
    exact ⟨e.symm q,lam,hL,hSum,by simpa [Function.comp_apply] using! hEq⟩

end
end R411

end

/-! ## R411.GeometryChanRaw -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Pure finite tree data. There is no analytic estimate or simplex
triangulation field. Nonterminal cells have enough assigned generic
points to ensure nonempty interior. -/
structure ActualChanRawTree (d b bcap B F : ℕ) (Ccross q : ℝ)
    (Q : Type) [Fintype Q] (y : Q→DVec d) where
  J : ℕ
  hJ : (b:ℝ)^J≤q
  I : ℕ→Type
  instI : ∀ j,Fintype (I j)
  C : ∀ j,I j→Set (DVec d)
  leaf : ∀ j,I j→Bool
  par : ∀ j,I (j+1)→I j
  path : Q→∀ j,I j
  hpath : ∀ a j,par j (path a (j+1))=path a j
  hEnd : ∀ a,leaf (J+1) (path a (J+1))=true
  L : ℕ→ℕ
  hcross : letI := instI; ∀ j≤J,∀ ξ,(Finset.univ.filter fun i : I j=>
      ξ∈(if j=0 then univ else if leaf j i then ∅ else actualCrossMask (C j i))).card≤L j
  hbranch : letI := instI; ∀ j≤J,∀ i : I j,(Finset.univ.filter fun k : I (j+1)=>par j k=i).card≤bcap
  hL : ∀ j≤J,(L j:ℝ)≤1+Ccross*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q))
  hCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=false→(Fintype.card {a : Q //path a (j+1)=i}:ℝ)≤2*q/(b:ℝ)^j
  hLeafCard : ∀ j≤J,∀ i : I (j+1),leaf (j+1) i=true→Fintype.card {a : Q //path a (j+1)=i}≤B
  A : ∀ j,I (j+1)→Fin F→DVec d
  c : ∀ j,I (j+1)→Fin F→ℝ
  hA : ∀ j i l,A j i l≠0
  hC : ∀ j i,leaf (j+1) i=false→C (j+1) i=geometryPolytope (A j i) (c j i)
  hbounded : ∀ j i,leaf (j+1) i=false→∃ R : ℝ,∀ x∈C (j+1) i,‖x‖≤R
  hMem : ∀ a j,leaf (j+1) (path a (j+1))=false→y a∈C (j+1) (path a (j+1))
  hNonleafCard : ∀ j i,leaf (j+1) i=false→d+1≤Fintype.card {a : Q //path a (j+1)=i}

lemma geometryChanRaw_interior {d b bcap B F : ℕ} {Ccross q : ℝ} {Q : Type} [Fintype Q]
    {y : Q→DVec d} (hy : geometryGeneralPosition y)
    (T : ActualChanRawTree d b bcap B F Ccross q Q y)
    (j : ℕ) (i : T.I (j+1)) (hl : T.leaf (j+1) i=false) :
    (interior (T.C (j+1) i)).Nonempty := by
  let Q' := {a : Q //T.path a (j+1)=i}
  have hc : Fintype.card (Fin (d+1))≤Fintype.card Q' := by simpa [Q'] using! T.hNonleafCard j i hl
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let f : Fin (d+1) ↪ Q := e.trans (Function.Embedding.subtype _)
  have hInd := hy _ le_rfl f
  have hSpan : affineSpan ℝ (range (y ∘ f))=⊤ :=
    hInd.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])
  have hSubset : range (y ∘ f)⊆T.C (j+1) i := by
    rintro x ⟨l,rfl⟩
    have H := T.hMem (f l) j (by change T.leaf (j+1) (T.path (e l).val (j+1))=false; rw [(e l).property]; exact hl)
    change y (e l).val∈T.C (j+1) i
    change y (e l).val∈T.C (j+1) (T.path (e l).val (j+1)) at H
    simpa only [(e l).property] using! H
  have hConv : Convex ℝ (T.C (j+1) i) := by
    rw [T.hC j i hl]
    exact geometryPolytope_convex _ _
  exact (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hSpan).mono
    (interior_mono (convexHull_min hSubset hConv))

theorem geometryChanRaw_to_polyhedron {d b bcap B F : ℕ} {Ccross q : ℝ} {Q : Type}
    [Fintype Q] {y : Q→DVec d} (hy : geometryGeneralPosition y)
    (T : ActualChanRawTree d b bcap B F Ccross q Q y) :
    Nonempty (ActualPolyhedronTreeData d b bcap ((2^F)^(d+1)) B F Ccross q Q y) := by
  let S := (2^F)^(d+1)
  have hS : 0<S := by unfold S; positivity
  obtain ⟨base⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (DVec d)) := by
    apply AffineBasis.exists_affineBasis_of_finiteDimensional
    simp [finrank_euclideanSpace_fin]
  have H (j : ℕ) (i : T.I (j+1)) :
      ∃ z : Fin S→Fin (d+1)→DVec d,
         (∀ s,AffineIndependent ℝ (z s)) ∧
         (T.leaf (j+1) i=false→∀ s l,z s l∈closure (interior (T.C (j+1) i))) ∧
         (T.leaf (j+1) i=false→∀ x∈T.C (j+1) i,∃ s,∃ lam : Fin (d+1)→ℝ,
           (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧ x=∑ l,lam l•z s l) := by
    by_cases hl : T.leaf (j+1) i=false
    · have hInt := geometryChanRaw_interior hy T j i hl
      obtain ⟨R,hR⟩:=T.hbounded j i hl
      rw [T.hC j i hl] at hInt hR
      obtain ⟨z,hz,hV,hCover⟩ := geometryPolytope_simplexCover (T.A j i) (T.c j i) R hR hInt
      rw [T.hC j i hl]
      exact ⟨z,hz,fun _=>hV,fun _=>hCover⟩
    · exact ⟨fun _=>base,fun _=>base.ind,fun h=>False.elim (hl h),fun h=>False.elim (hl h)⟩
  choose z hz hV hCover using H
  have Hlam (a : Q) (j : ℕ) : ∃ s : Fin S,∃ lam : Fin (d+1)→ℝ,
      (∀ l,0≤lam l) ∧ ∑ l,lam l=1 ∧
      (T.leaf (j+1) (T.path a (j+1))=false→y a=∑ l,lam l•z j (T.path a (j+1)) s l) := by
    by_cases hl : T.leaf (j+1) (T.path a (j+1))=false
    · obtain ⟨s,lam,hL,hSum,hEq⟩:=hCover j (T.path a (j+1)) hl (y a) (T.hMem a j hl)
      exact ⟨s,lam,hL,hSum,fun _=>hEq⟩
    · exact ⟨⟨0,hS⟩,Pi.single 0 1,fun l=>by simp [Pi.single_apply]; split_ifs <;> norm_num,
       by simp,fun h=>False.elim (hl h)⟩
  choose tri lam hlam hsum hy' using Hlam
  let D : ActualMikhlinTreeData d b bcap S B Ccross q Q y := {
    J:=T.J
    hJ:=T.hJ
    I:=T.I
    instI:=T.instI
    C:=T.C
    leaf:=T.leaf
    par:=T.par
    path:=T.path
    hpath:=T.hpath
    hEnd:=T.hEnd
    z:=z
    hz:=hz
    hVert:=fun j i s h l=>hV j i h s l
    tri:=tri
    lam:=lam
    hlam:=hlam
    hsum:=hsum
    hy:=hy'
    L:=T.L
    hcross:=T.hcross
    hbranch:=T.hbranch
    hL:=T.hL
    hCard:=T.hCard
    hLeafCard:=T.hLeafCard
  }
  exact ⟨{D:=D,A:=T.A,c:=T.c,hA:=T.hA,hC:=T.hC}⟩

def ActualChanRawHierarchy (d : ℕ) : Prop :=
  ∃ (b bcap B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<F ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤2)→ geometryGeneralPosition y→
      Nonempty (ActualChanRawTree d b bcap B F Ccross q Q y)

theorem actualChanGenericPolyhedron_of_raw {d : ℕ} (h : ActualChanRawHierarchy d) :
    ActualChanGenericPolyhedronHierarchy d := by
  obtain ⟨b,bcap,B,F,Ccross,hb,hcap,hF,hC,hG⟩:=h
  refine ⟨b,bcap,(2^F)^(d+1),B,F,Ccross,hb,hcap,by positivity,hF,hC,?_⟩
  intro Q instQ q hq hc y hy hgen
  obtain ⟨T⟩ := hG q hq hc y hy hgen
  exact geometryChanRaw_to_polyhedron hgen T

theorem paper_R411_main_from_raw_Chan_hierarchy
    (h : ∀ d : ℕ,2≤d→ActualChanRawHierarchy d) :
    PaperR411MainTheorems :=
  paper_R411_main_from_generic_polyhedron_hierarchy (fun d hd=>actualChanGenericPolyhedron_of_raw (h d hd))

end
end R411

end

/-! ## R411.GeometryTestSlice -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

def geometryTestSign {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) : ℝ :=
  if 0≤actualChartEval ξ (y a) then 1 else -1

def geometryTestNormal {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) :=
  geometryTestSign y ξ a • actualChartDirection (y a)

def geometryTestSum {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d) (ξ : DVec (d+1)) :=
  ∑ a : Q,geometryTestNormal y ξ a

lemma geometryTestNormal_inner {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ η : DVec (d+1)) (a : Q) :
    inner ℝ (geometryTestNormal y ξ a) η=geometryTestSign y ξ a * actualChartEval η (y a) := by
  rw [geometryTestNormal,real_inner_smul_left,real_inner_comm,← actualChartEval_eq_inner]

lemma geometryTestNormal_self {d : ℕ} {Q : Type} (y : Q→DVec d) (ξ : DVec (d+1)) (a : Q) :
    inner ℝ (geometryTestNormal y ξ a) ξ=|actualChartEval ξ (y a)| := by
  rw [geometryTestNormal_inner,geometryTestSign]
  split_ifs with h
  · rw [one_mul,abs_of_nonneg h]
  · rw [neg_one_mul,abs_of_neg (lt_of_not_ge h)]

def geometryTestSlice {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d) (ξ : DVec (d+1)) :
    Set (DVec (d+1)) :=
  {η | (∀ a,0 ≤ inner ℝ (geometryTestNormal y ξ a) η) ∧ inner ℝ (geometryTestSum y ξ) η=1}

lemma geometryTestSlice_bound {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e)) (ξ : DVec (d+1)) :
    ∃ R : ℝ,∀ η∈geometryTestSlice y ξ,‖η‖≤R := by
  let B := actualSimplexCoordinates (y ∘ e) he
  refine ⟨‖(B.symm : DVec (d+1)→L[ℝ]DVec (d+1))‖ * Real.sqrt (d+1:ℕ),?_⟩
  intro η hη
  have hSum : (∑ a : Q,inner ℝ (geometryTestNormal y ξ a) η)=1 := by
    rw [← sum_inner]
    exact hη.2
  have hBound (a : Q) : |actualChartEval η (y a)|≤1 := by
    have H := (Finset.single_le_sum (f:=fun a : Q=>inner ℝ (geometryTestNormal y ξ a) η)
      (fun b _=>hη.1 b) (Finset.mem_univ a))
    change inner ℝ (geometryTestNormal y ξ a) η≤_ at H
    rw [hSum,geometryTestNormal_inner] at H
    have h0 := hη.1 a
    rw [geometryTestNormal_inner] at h0
    unfold geometryTestSign at H h0
    split_ifs at H h0 with h
    · rw [abs_of_nonneg (by linarith : 0≤actualChartEval η (y a))]
      linarith
    · rw [abs_of_nonpos (by linarith : actualChartEval η (y a)≤0)]
      linarith
  have hB : ‖B η‖≤Real.sqrt (d+1:ℕ) := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    have H (i : Fin (d+1)) : ‖B η i‖^2≤1 := by
      rw [Real.norm_eq_abs,actualSimplexCoordinates_apply]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hBound (e i)) 2).trans_eq (by norm_num)
    exact (Finset.sum_le_sum (fun i _=>H i)).trans_eq (by simp)
  calc
    ‖η‖=‖B.symm (B η)‖ := by rw [B.symm_apply_apply]
    _ ≤ ‖(B.symm : DVec (d+1)→L[ℝ]DVec (d+1))‖*‖B η‖ := ContinuousLinearMap.le_opNorm (B.symm : DVec (d+1)→L[ℝ]DVec (d+1)) (B η)
    _ ≤ _ := mul_le_mul_of_nonneg_left hB (norm_nonneg _)

lemma geometryTestSlice_contains_scaled {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e))
    (ξ : DVec (d+1)) (hξ : ξ≠0) :
    ∃ r : ℝ,0<r ∧ r•ξ∈geometryTestSlice y ξ := by
  let t := inner ℝ (geometryTestSum y ξ) ξ
  have hs : t=∑ a : Q,|actualChartEval ξ (y a)| := by
    unfold t geometryTestSum
    rw [sum_inner]
    simp_rw [geometryTestNormal_self]
  have ht : 0<t := by
    rw [hs]
    apply lt_of_le_of_ne (Finset.sum_nonneg (fun a _=>abs_nonneg _))
    intro hh
    have H (a : Q) : actualChartEval ξ (y a)=0 := by
      have hh' := Finset.single_le_sum (f:=fun b : Q=>|actualChartEval ξ (y b)|)
        (fun b _=>abs_nonneg _) (Finset.mem_univ a)
      rw [← hh] at hh'
      exact abs_eq_zero.mp (le_antisymm hh' (abs_nonneg _))
    let B := actualSimplexCoordinates (y ∘ e) he
    apply hξ
    apply B.injective
    ext i
    rw [map_zero]
    exact (actualSimplexCoordinates_apply (y ∘ e) he ξ i).trans (H (e i))
  refine ⟨t⁻¹,inv_pos.mpr ht,?_⟩
  constructor
  · intro a
    rw [real_inner_smul_right,geometryTestNormal_self]
    exact mul_nonneg (inv_nonneg.mpr ht.le) (abs_nonneg _)
  · rw [real_inner_smul_right]
    exact inv_mul_cancel₀ ht.ne'

/-- Strict-sign crossing transfer for any sign-compatible convex
decomposition. If a test is tangent at the assigned boundary point,
that point is instead registered as a true hyperplane incidence. -/
theorem geometryTest_cross_or_incidence {d : ℕ} {Q I : Type} [Fintype Q] [Fintype I]
    (y : Q→DVec d) (ξ : DVec (d+1)) (r : ℝ) (hr : 0<r)
    (η : I→DVec (d+1)) (hη : ∀ i,η i∈geometryTestSlice y ξ)
    (lam : I→ℝ) (hL : ∀ i,0≤lam i) (hEq : r•ξ=∑ i,lam i•η i)
    (C : Set (DVec d)) (a : Q) (ha : y a∈closure (interior C))
    (hcross : ξ∈actualCrossMask C) :
    ∃ i,η i∈actualCrossMask C ∨ actualChartEval (η i) (y a)=0 := by
  have H (z : DVec d) : r*actualChartEval ξ z=∑ i,lam i*actualChartEval (η i) z := by
    have HH := congrArg (fun w : DVec (d+1)=>inner ℝ w (actualChartDirection z)) hEq
    simpa only [real_inner_smul_left,sum_inner,← actualChartEval_eq_inner] using! HH
  obtain ⟨x,hx,z,hz,hneg,hpos⟩ := hcross
  by_cases h : 0≤actualChartEval ξ (y a)
  · have Hneg : ∑ i,lam i*actualChartEval (η i) x<0 := by rw [← H x]; exact mul_neg_of_pos_of_neg hr hneg
    obtain ⟨i,hi⟩ : ∃ i,actualChartEval (η i) x<0 := by
      by_contra! hn
      exact (not_lt_of_ge (Finset.sum_nonneg (fun i _=>mul_nonneg (hL i) (hn i)))) Hneg
    have hp := (hη i).1 a
    rw [geometryTestNormal_inner,geometryTestSign,if_pos h,one_mul] at hp
    rcases eq_or_lt_of_le hp with hp|hp
    · exact ⟨i,Or.inr hp.symm⟩
    · exact ⟨i,Or.inl (actualCrossMask_of_opposite_boundary (subset_closure hx) ha hi hp)⟩
  · have Hpos : 0<∑ i,lam i*actualChartEval (η i) z := by rw [← H z]; exact mul_pos hr hpos
    obtain ⟨i,hi⟩ : ∃ i,0 < actualChartEval (η i) z := by
      by_contra! hn
      have HH : (∑ i,lam i*actualChartEval (η i) z)≤0 := Finset.sum_nonpos (fun i _=>mul_nonpos_of_nonneg_of_nonpos (hL i) (hn i))
      exact (not_lt_of_ge HH) Hpos
    have hp := (hη i).1 a
    rw [geometryTestNormal_inner,geometryTestSign,if_neg h,neg_one_mul] at hp
    have hp' : actualChartEval (η i) (y a)≤0 := by linarith
    rcases eq_or_lt_of_le hp' with hp'|hp'
    · exact ⟨i,Or.inr hp'⟩
    · exact ⟨i,Or.inl (actualCrossMask_of_opposite_boundary ha (subset_closure hz) hp' hi)⟩

end
end R411

end

/-! ## R411.GeometryTestVertices -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2200000

def geometryTestConstraintNormal {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ : DVec (d+1)) : Q⊕Bool→DVec (d+1)
  | Sum.inl a => geometryTestNormal y ξ a
  | Sum.inr false => geometryTestSum y ξ
  | Sum.inr true => -geometryTestSum y ξ

def geometryTestConstraintOffset {Q : Type} : Q⊕Bool→ℝ
  | Sum.inl _ => 0
  | Sum.inr false => -1
  | Sum.inr true => 1

def geometryTestConstraintA {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (ξ : DVec (d+1)) :
    Fin (Fintype.card (Q⊕Bool))→DVec (d+1) :=
  geometryTestConstraintNormal y ξ ∘ (Fintype.equivFin (Q⊕Bool)).symm

def geometryTestConstraintC (Q : Type) [Fintype Q] :
    Fin (Fintype.card (Q⊕Bool))→ℝ :=
  geometryTestConstraintOffset ∘ (Fintype.equivFin (Q⊕Bool)).symm

lemma geometryTestSlice_polytope {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ : DVec (d+1)) :
    geometryPolytope (geometryTestConstraintA y ξ) (geometryTestConstraintC Q)=geometryTestSlice y ξ := by
  ext η
  unfold geometryPolytope geometryTestSlice
  constructor
  · intro h
    constructor
    · intro a
      have H := h (Fintype.equivFin (Q⊕Bool) (Sum.inl a))
      simpa [geometryTestConstraintA,geometryTestConstraintC,geometryTestConstraintNormal,geometryTestConstraintOffset] using! H
    · have H1 := h (Fintype.equivFin (Q⊕Bool) (Sum.inr false))
      have H2 := h (Fintype.equivFin (Q⊕Bool) (Sum.inr true))
      simp only [geometryTestConstraintC,geometryTestConstraintA,Function.comp_apply,Equiv.symm_apply_apply,
        geometryTestConstraintOffset,geometryTestConstraintNormal,inner_neg_left] at H1 H2
      linarith
  · intro h i
    unfold geometryTestConstraintA geometryTestConstraintC
    simp only [Function.comp_apply]
    cases H : (Fintype.equivFin (Q⊕Bool)).symm i with
    | inl a => simpa [geometryTestConstraintOffset,geometryTestConstraintNormal] using! h.1 a
    | inr b => cases b <;> simp [geometryTestConstraintOffset,geometryTestConstraintNormal,inner_neg_left,h.2]

def geometryTestPlane {d : ℕ} {Q : Type} (y : Q→DVec d) (η : DVec (d+1)) : Prop :=
  η≠0 ∧ ∃ e : Fin d ↪ Q,∀ i,actualChartEval η (y (e i))=0

/-- Vertex of the bounded sign chamber lies on at least d labelled
hyperplanes, since the normalization equality contributes only one
independent active normal. -/
theorem geometryTestSlice_vertex {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (ξ η : DVec (d+1))
    (hη : η∈geometryVertices (geometryTestConstraintA y ξ) (geometryTestConstraintC Q)) :
    geometryTestPlane y η := by
  have hS : η∈geometryTestSlice y ξ := geometryTestSlice_polytope y ξ ▸ hη.1
  have hη0 : η≠0 := by
    intro H
    have HH := hS.2
    rw [H,inner_zero_right] at HH
    norm_num at HH
  let A : Finset Q := Finset.univ.filter (fun a=>inner ℝ (geometryTestNormal y ξ a) η=0)
  let B : Finset (DVec (d+1)) := insert (geometryTestSum y ξ) (A.image (geometryTestNormal y ξ))
  have hSub : geometryActiveSpan (geometryTestConstraintA y ξ) (geometryTestConstraintC Q) η≤
      Submodule.span ℝ (B : Set (DVec (d+1))) := by
    apply Submodule.span_le.mpr
    rintro v ⟨i,hi,rfl⟩
    have H := (geometryActive_mem _ _ _ _).mp hi
    unfold geometryTestConstraintA geometryTestConstraintC at H
    unfold geometryTestConstraintA
    simp only [Function.comp_apply] at H ⊢
    cases E : (Fintype.equivFin (Q⊕Bool)).symm i with
    | inl a =>
      rw [E] at H
      change 0+inner ℝ (geometryTestNormal y ξ a) η=0 at H
      have hA : a∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
      rw [geometryTestConstraintNormal]
      exact Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA))
    | inr b =>
      cases b
      · exact Submodule.subset_span (Finset.mem_insert_self _ _)
      · exact (Submodule.span ℝ (B : Set (DVec (d+1)))).neg_mem
          (Submodule.subset_span (Finset.mem_insert_self _ _))
  rw [hη.2] at hSub
  have hTop := top_le_iff.mp hSub
  have H := finrank_span_finset_le_card (R:=ℝ) B
  change Module.finrank ℝ (Submodule.span ℝ (B : Set (DVec (d+1))))≤B.card at H
  rw [hTop,finrank_top,finrank_euclideanSpace_fin] at H
  have hCard : B.card≤A.card+1 := by
    unfold B
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hAC : d≤A.card := by omega
  have hc : Fintype.card (Fin d)≤Fintype.card A := by simpa using! hAC
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le hc
  let f : Fin d ↪ Q := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨hη0,f,?_⟩
  intro i
  have E := (Finset.mem_filter.mp (e i).property).2
  rw [geometryTestNormal_inner,geometryTestSign] at E
  change actualChartEval η (y (e i).val)=0
  split_ifs at E <;> linarith

/-- Finite Carathéodory sign-compatible decomposition into test
directions through d labels. No generic-position assumption on ξ or
the cell endpoints is needed. -/
theorem geometryTestSlice_decompose {d : ℕ} {Q : Type} [Fintype Q] (y : Q→DVec d)
    (e : Fin (d+1) ↪ Q) (he : AffineIndependent ℝ (y ∘ e))
    (ξ : DVec (d+1)) (hξ : ξ≠0) :
    ∃ (I : Type) (_ : Fintype I) (r : ℝ) (η : I→DVec (d+1)) (lam : I→ℝ),
      0<r ∧ Fintype.card I≤d+2 ∧
      (∀ i,η i∈geometryTestSlice y ξ) ∧ (∀ i,geometryTestPlane y (η i)) ∧
      (∀ i,0≤lam i) ∧ r•ξ=∑ i,lam i•η i := by
  obtain ⟨r,hr,hR⟩:=geometryTestSlice_contains_scaled y e he ξ hξ
  obtain ⟨R,hBound⟩:=geometryTestSlice_bound y e he ξ
  let A := geometryTestConstraintA y ξ
  let c := geometryTestConstraintC Q
  have hPoly : geometryPolytope A c=geometryTestSlice y ξ := geometryTestSlice_polytope _ _
  have hEq := geometryPolytope_eq_convexHull_vertices A c R (fun x hx=>hBound x (hPoly ▸ hx))
  rw [← hPoly,hEq] at hR
  obtain ⟨I,instI,η,lam,hVert,hInd,hLam,hSum,hX⟩:=eq_pos_convex_span_of_mem_convexHull hR
  have hCard0 := hInd.card_le_finrank_succ
  have hdim := Submodule.finrank_le (vectorSpan ℝ (range η))
  rw [finrank_euclideanSpace_fin] at hdim
  have hCard : Fintype.card I≤d+2 := by omega
  refine ⟨I,instI,r,η,lam,hr,hCard,?_,?_,fun i=>(hLam i).le,hX.symm⟩
  · intro i
    have hi := (hVert (mem_range_self i)).1
    exact hPoly ▸ hi
  · intro i
    exact geometryTestSlice_vertex y ξ (η i) (hVert (mem_range_self i))
end
end R411

end

/-! ## R411.GeometryTestFamily -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma geometryLiftedIndependent {d : ℕ} {I : Type} [Fintype I] (y : I→DVec d)
    (hy : AffineIndependent ℝ y) : LinearIndependent ℝ (fun i=>actualChartDirection (y i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have h0 := congrArg (EuclideanSpace.proj (0:Fin (d+1))) ha
  simp only [map_sum,map_smul,map_zero,smul_eq_mul] at h0
  change (∑ i,a i*actualChartDirection (y i) 0)=0 at h0
  simp only [actualChartDirection_zero_apply,mul_one] at h0
  have h1 : ∑ i,a i•y i=0 := by
    ext j
    have H := congrArg (EuclideanSpace.proj j.succ) ha
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at H
    change (∑ i,a i*actualChartDirection (y i) j.succ)=0 at H
    simp only [actualChartDirection_succ_apply] at H
    change (EuclideanSpace.proj j) (∑ i,a i•y i)=0
    rw [map_sum]
    simpa only [map_smul,smul_eq_mul] using! H
  intro i
  exact hy.eq_zero_of_sum_eq_zero h0 h1 i (Finset.mem_univ i)

lemma geometryTestPlane_zero_card {d : ℕ} {Q : Type} [Fintype Q]
    (y : Q→DVec d) (hy : geometryGeneralPosition y) (ξ : DVec (d+1)) (hξ : ξ≠0) :
    (Finset.univ.filter (fun a : Q=>actualChartEval ξ (y a)=0)).card≤d := by
  by_contra! H
  let A := Finset.univ.filter (fun a : Q=>actualChartEval ξ (y a)=0)
  have hcard : Fintype.card (Fin (d+1))≤Fintype.card A := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact Nat.succ_le_of_lt H
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : Fin (d+1) ↪ Q := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  let B := actualSimplexCoordinates (y ∘ f) (hy _ le_rfl f)
  apply hξ
  apply B.injective
  ext i
  rw [map_zero]
  exact (actualSimplexCoordinates_apply (y ∘ f) (hy _ le_rfl f) ξ i).trans
    (Finset.mem_filter.mp (e i).property).2

def geometryTestOrthogonal {d : ℕ} {Q : Type} (y : Q→DVec d) (e : Fin d ↪ Q) :
    Submodule ℝ (DVec (d+1)) :=
  (Submodule.span ℝ (range (fun i=>actualChartDirection (y (e i)))) )ᗮ

lemma geometryTestOrthogonal_dim {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    Module.finrank ℝ (geometryTestOrthogonal y e)=1 := by
  have hI := geometryLiftedIndependent (y ∘ e) (hy d (by omega) e)
  have H := finrank_span_eq_card hI
  let K := Submodule.span ℝ (range (fun i=>actualChartDirection (y (e i))))
  have H' : Module.finrank ℝ K=d := by simpa [K,Function.comp_apply] using! H
  have h := K.finrank_add_finrank_orthogonal
  rw [H',finrank_euclideanSpace_fin] at h
  change d+Module.finrank ℝ (geometryTestOrthogonal y e)=d+1 at h
  omega

lemma geometryTestOrthogonal_ne_bot {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestOrthogonal y e≠⊥ := by
  intro H
  have h := geometryTestOrthogonal_dim y hy e
  rw [H,finrank_bot] at h
  omega

def geometryTestFamily {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) : DVec (d+1) :=
  Classical.choose ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))

lemma geometryTestFamily_mem {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestFamily y hy e∈geometryTestOrthogonal y e :=
  (Classical.choose_spec ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))).1

lemma geometryTestFamily_ne_zero {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (e : Fin d ↪ Q) :
    geometryTestFamily y hy e≠0 :=
  (Classical.choose_spec ((Submodule.ne_bot_iff _).mp (geometryTestOrthogonal_ne_bot y hy e))).2

lemma geometryTestPlane_scalar {d : ℕ} {Q : Type} (y : Q→DVec d)
    (hy : geometryGeneralPosition y) (ξ : DVec (d+1)) (hξ : geometryTestPlane y ξ) :
    ∃ e : Fin d ↪ Q,∃ c : ℝ,c≠0 ∧ ξ=c•geometryTestFamily y hy e := by
  obtain ⟨hξ,e,he⟩:=hξ
  let K := geometryTestOrthogonal y e
  let v := geometryTestFamily y hy e
  have hv : v∈K := geometryTestFamily_mem y hy e
  have hv0 : v≠0 := geometryTestFamily_ne_zero y hy e
  have hK : K=(ℝ ∙ v) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    rw [finrank_span_singleton hv0]
    exact (geometryTestOrthogonal_dim y hy e).symm
  have hw : ξ∈K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩:=ha
      rw [real_inner_comm,← actualChartEval_eq_inner,he i]
    | zero=> simp
    | add a b ha hb hA hB=>rw [inner_add_left,hA,hB,add_zero]
    | smul r a ha hA=>rw [real_inner_smul_left,hA,mul_zero]
  rw [hK] at hw
  obtain ⟨c,hc⟩:=Submodule.mem_span_singleton.mp hw
  refine ⟨e,c,?_,hc.symm⟩
  intro H
  rw [H,zero_smul] at hc
  exact hξ hc.symm

lemma geometryCrossMask_neg {d : ℕ} (C : Set (DVec d)) (ξ : DVec (d+1)) :
    -ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  constructor <;> rintro ⟨a,ha,b,hb,hA,hB⟩
  · rw [actualChartEval_eq_inner,inner_neg_left] at hA hB
    exact ⟨b,hb,a,ha,by rw [actualChartEval_eq_inner]; linarith,
      by rw [actualChartEval_eq_inner]; linarith⟩
  · rw [actualChartEval_eq_inner] at hA hB
    exact ⟨b,hb,a,ha,by rw [actualChartEval_eq_inner,inner_neg_left];linarith,
      by rw [actualChartEval_eq_inner,inner_neg_left];linarith⟩

lemma geometryCrossMask_nonzero_smul {d : ℕ} (C : Set (DVec d)) (c : ℝ) (hc : c≠0)
    (ξ : DVec (d+1)) : c•ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  rcases lt_or_gt_of_ne hc with h|h
  · rw [show c•ξ=-((-c)•ξ) by rw [neg_smul,neg_neg],geometryCrossMask_neg]
    exact actualCrossMask_pos_smul C (-c) (by linarith) ξ
  · exact actualCrossMask_pos_smul C c h ξ

/-- Actual Chan finite-test reduction with strict interior crossings.
Any nonzero test direction through d labels is proportional to a member
of the finite family indexed by d-tuples. Boundary incidences are
charged separately (at most d per test direction). -/
theorem geometryTestFamily_bound {d : ℕ} {Q I : Type} [Fintype Q] [Fintype I]
    (y : Q→DVec d) (hy : geometryGeneralPosition y)
    (e : Fin (d+1) ↪ Q) (C : I→Set (DVec d))
    (p : I ↪ Q) (hp : ∀ i,y (p i)∈closure (interior (C i))) (L : ℕ)
    (hL : ∀ g : Fin d ↪ Q,(Finset.univ.filter (fun i : I=>geometryTestFamily y hy g∈actualCrossMask (C i))).card≤L)
    (ξ : DVec (d+1)) :
    (Finset.univ.filter (fun i : I=>ξ∈actualCrossMask (C i))).card≤(d+2)*(L+d) := by
  by_cases hξ : ξ=0
  · subst ξ
    have H (i : I) : (0:DVec (d+1))∉actualCrossMask (C i) := by
      rintro ⟨a,ha,b,hb,hA,hB⟩
      simp [actualChartEval_eq_inner] at hA
    simp [H]
  · obtain ⟨J,instJ,r,η,lam,hr,hJ,hSlice,hTest,hLam,hEq⟩:=
      geometryTestSlice_decompose y e (hy _ le_rfl e) ξ hξ
    let S (j : J) := Finset.univ.filter (fun i : I=>η j∈actualCrossMask (C i))
    let T (j : J) := Finset.univ.filter (fun i : I=>actualChartEval (η j) (y (p i))=0)
    have hS (j : J) : (S j).card≤L := by
      obtain ⟨g,c,hc,hEq'⟩:=geometryTestPlane_scalar y hy (η j) (hTest j)
      unfold S
      simp_rw [hEq',geometryCrossMask_nonzero_smul _ _ hc]
      exact hL g
    have hT (j : J) : (T j).card≤d := by
      refine (Finset.card_le_card_of_injOn (f:=p) ?_ ?_).trans
        (geometryTestPlane_zero_card y hy (η j) (hTest j).1)
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
      · intro i _ k _ h
        exact p.injective h
    have hCov : Finset.univ.filter (fun i : I=>ξ∈actualCrossMask (C i))⊆
        Finset.univ.biUnion (fun j : J=>S j∪T j) := by
      intro i hi
      obtain ⟨j,hj⟩:=geometryTest_cross_or_incidence y ξ r hr η hSlice lam hLam hEq (C i) (p i) (hp i) (Finset.mem_filter.mp hi).2
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ _,Finset.mem_union.mpr ?_⟩
      exact hj.imp (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        (fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    refine (Finset.card_le_card hCov).trans ?_
    have H := Finset.card_biUnion_le_card_mul Finset.univ (fun j : J=>S j∪T j) (L+d)
      (fun j _=>(Finset.card_union_le _ _).trans (Nat.add_le_add (hS j) (hT j)))
    exact H.trans (by simp only [Finset.card_univ]; exact Nat.mul_le_mul_right _ hJ)


theorem geometryTestFamily_card (d : ℕ) (Q : Type) [Fintype Q] :
    Fintype.card (Fin d ↪ Q)≤(Fintype.card Q)^d := by
  have H := Fintype.card_le_of_injective (fun e : Fin d ↪ Q=>(e:Fin d→Q))
    (fun a b h=>Function.Embedding.ext (fun i=>congrFun h i))
  simpa using! H
end
end R411

end

/-! ## R411.ChanDeterministicReweight -/

@[expose] public section
namespace R411
universe u
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- A local weighted receiver records the true number of new crossings
of each hyperplane and the actual parent it belongs to. It is an
abstract combinatorial interface for the cutting lemma, not an asserted
existence of geometric cuts. -/
structure ChanLocalWeightedReceiver (H I : Type) [Fintype H] (b k : ℕ)
    (cross : I→H→Bool) (d : ℕ) (A : ℝ) where
  Result : I→Type u
  crossings : ∀ i,Result i→H→ℕ
  X : I→(H→ℝ)→ℝ
  hX : ∀ i w,0≤X i w
  hXsum : ∀ (s : Finset I) (w : H→ℝ), (∀ h,0<w h)→
    (∑ i∈s,X i w)≤(∑ h,w h)^d
  hResult : ∀ i (w : H→ℝ), (∀ h,0<w h)→
    ∃ t : Result i,
      (∀ h,cross i h=false→crossings i t h=0) ∧
      (∑ h,w h*((1+(b:ℝ)⁻¹)^(crossings i t h)-1))≤
        A*(X i w)^((d:ℝ)⁻¹)+
        ((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if cross i h then 1 else 0))

def chanGrowth (b k : ℕ) (hit : Bool) (ell : ℕ) : ℝ :=
  (1+(b:ℝ)⁻¹)^ell * if hit then ((1+(b:ℝ)⁻¹)^k)⁻¹ else 1

lemma chanGrowth_pos (b k : ℕ) (hb : 0<b) (hit : Bool) (ell : ℕ) : 0<chanGrowth b k hit ell := by
  unfold chanGrowth
  split_ifs <;> positivity

/-- Exact penalty cancellation: the entire weighted parent-crossing
mass disappears from the potential increment. This is a deterministic
replacement for the random permutation and Chernoff bound. -/
theorem chanPenalty_cancel {H : Type} [Fintype H] {b k : ℕ} (hb : 0<b)
    (w : H→ℝ) (hit : H→Bool) (ell : H→ℕ) (M : ℝ)
    (hM : 0≤M) (h0 : ∀ h,hit h=false→ell h=0)
    (h : (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))≤
      M+((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if hit h then 1 else 0))) :
    (∑ h,w h*chanGrowth b k (hit h) (ell h))≤(∑ h,w h)+M := by
  let ρ := (1+(b:ℝ)⁻¹)^k
  have hn : 0≤(b:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  have hρ : 1≤ρ := one_le_pow₀ (by linarith)
  have hρ0 : 0<ρ := lt_of_lt_of_le zero_lt_one hρ
  have E (h : H) : w h*chanGrowth b k (hit h) (ell h)=
      w h+ρ⁻¹*(w h*((1+(b:ℝ)⁻¹)^ell h-1)-(ρ-1)*(w h*(if hit h then 1 else 0))) := by
    cases H : hit h
    · simp [chanGrowth,H,h0 h H]
    · simp only [chanGrowth,H,if_true,mul_one]
      have hh : ρ⁻¹*ρ=1 := inv_mul_cancel₀ hρ0.ne'
      change w h*((1+(b:ℝ)⁻¹)^ell h*ρ⁻¹)=w h+ρ⁻¹*(w h*((1+(b:ℝ)⁻¹)^ell h-1)-(ρ-1)*w h)
      linarith only [congrArg (fun z : ℝ=>w h*z) hh]
  simp_rw [E]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  have HH : (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))-(ρ-1)*(∑ h,w h*(if hit h then 1 else 0))≤M := by
    exact sub_le_iff_le_add.2 (by simpa [ρ] using! h)
  have hρinv : ρ⁻¹≤1 := inv_le_one_of_one_le₀ hρ
  exact add_le_add_right ((mul_le_mul_of_nonneg_left HH (inv_nonneg.mpr hρ0.le)).trans
    (mul_le_of_le_one_left hM hρinv)) _

/-- Greedily choose the remaining parent with the smallest actual local
weighted vertex count. Its cost is at most W/(number parents)^(1/d). -/
lemma chanMinVertexCost {H I : Type} [Fintype H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hd : 0<d) (s : Finset I) (hs : s.Nonempty) (w : H→ℝ) (hw : ∀ h,0<w h)
    (hW : 0<∑ h,w h) :
    ∃ i∈s,(R.X i w)^((d:ℝ)⁻¹)≤(∑ h,w h)/(s.card:ℝ)^((d:ℝ)⁻¹) := by
  obtain ⟨i,hi,hmin⟩:=s.exists_min_image (fun i=>R.X i w) hs
  have H : (s.card:ℝ)*R.X i w≤(∑ h,w h)^d := by
    calc
      _=∑ j∈s,R.X i w := by simp [nsmul_eq_mul]
      _≤∑ j∈s,R.X j w := Finset.sum_le_sum (fun j hj=>hmin j hj)
      _≤_ := R.hXsum s w hw
  have hs0 : (0:ℝ)< s.card := by exact_mod_cast hs.card_pos
  have hh : R.X i w≤(∑ h,w h)^d/(s.card:ℝ) := (le_div_iff₀ hs0).2 (by convert H using 1; ring)
  refine ⟨i,hi,?_⟩
  have HH := Real.rpow_le_rpow (R.hX i w) hh (inv_nonneg.mpr (by positivity : (0:ℝ)≤d))
  rw [Real.div_rpow (by positivity) hs0.le,← Real.rpow_natCast,← Real.rpow_mul hW.le,
     mul_inv_cancel₀ (by exact_mod_cast hd.ne' : (d:ℝ)≠0),Real.rpow_one] at HH
  exact HH

/-- A complete deterministic finite weighted refinement budget given the
local X-sensitive cutting receiver. The choices are genuine individual
parent outputs, and every parent is processed once. -/
theorem chanDeterministicWeightedRefinement {H I : Type} [Fintype H] [Nonempty H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hb : 0<b) (hd : 0<d) (hA : 0≤A) (s : Finset I)
    (w : H→ℝ) (hw : ∀ h,0<w h) :
    ∃ t : ∀ i : s,R.Result i.val,
      (∀ (i : s) h,cross i.val h=false→R.crossings i.val (t i) h=0) ∧
      (∑ h,w h*∏ i : s,chanGrowth b k (cross i.val h) (R.crossings i.val (t i) h))≤
        (∑ h,w h)*∏ j∈Finset.range s.card,(1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) := by
  classical
  induction s using Finset.strongInductionOn generalizing w
  rename_i s IH
  by_cases hs : s.Nonempty
  · have hW : 0<∑ h,w h := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
    obtain ⟨i,hi,hMin⟩:=chanMinVertexCost cross R hd s hs w hw hW
    obtain ⟨t,h0,hRes⟩:=R.hResult i w hw
    let w' (h : H) := w h*chanGrowth b k (cross i h) (R.crossings i t h)
    have hw' : ∀ h,0<w' h := fun h=>mul_pos (hw h) (chanGrowth_pos b k hb _ _)
    have hUpdate : (∑ h,w' h)≤(∑ h,w h)*(1+A/(s.card:ℝ)^((d:ℝ)⁻¹)) := by
      have H := chanPenalty_cancel hb w (cross i) (R.crossings i t) (A*(R.X i w)^((d:ℝ)⁻¹))
        (mul_nonneg hA (Real.rpow_nonneg (R.hX i w) _)) h0 hRes
      refine H.trans ?_
      rw [mul_add,mul_one]
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left hMin hA).trans_eq (by ring)
    let u := s.erase i
    have hu : u⊂s := Finset.erase_ssubset hi
    obtain ⟨z,hz,hRec⟩:=IH u hu w' hw'
    let Z (l : s) : R.Result l.val := if h : l.val=i then h.symm ▸ t else
      z ⟨l.val,Finset.mem_erase.mpr ⟨h,l.property⟩⟩
    refine ⟨Z,?_,?_⟩
    · intro l h hhit
      unfold Z
      split_ifs with hli
      · subst hli
        exact h0 _ hhit
      · exact hz ⟨l.val,Finset.mem_erase.mpr ⟨hli,l.property⟩⟩ h hhit
    have hProd (h : H) :
        (∏ l : s,chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)) =
        chanGrowth b k (cross i h) (R.crossings i t h)*
          ∏ l : u,chanGrowth b k (cross l.val h) (R.crossings l.val (z l) h) := by
      let x : s := ⟨i,hi⟩
      let f (l : s) := chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)
      have hx : x∈(Finset.univ : Finset s) := Finset.mem_univ x
      rw [← Finset.mul_prod_erase _ _ hx]
      have hF : f x=chanGrowth b k (cross i h) (R.crossings i t h) := by simp [f,Z,x]
      change f x * (∏ l∈Finset.univ.erase x,f l)=_
      rw [hF]
      congr 1
      apply Finset.prod_bij (fun l hl=>⟨l.val,Finset.mem_erase.mpr
        ⟨fun he=> (Finset.mem_erase.mp hl).1 (Subtype.ext he),l.property⟩⟩)
      · intro l hl
        exact Finset.mem_univ _
      · intro l₁ l₂ h₁ h₂ he
        exact Subtype.ext (congrArg (fun q : ↥u=>q.val) he)
      · intro l hl
        refine ⟨⟨l.val,(Finset.mem_erase.mp l.property).2⟩,?_,rfl⟩
        exact Finset.mem_erase.mpr ⟨fun he=>(Finset.mem_erase.mp l.property).1 (congrArg Subtype.val he),Finset.mem_univ _⟩
      · intro l hl
        have hne : l.val≠i := fun he=>(Finset.mem_erase.mp hl).1 (Subtype.ext he)
        simp only [f,Z,dif_neg hne]
    have hE : (∑ h,w h*∏ l : s,chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)) =
      ∑ h,w' h*∏ l : u,chanGrowth b k (cross l.val h) (R.crossings l.val (z l) h) := by
      simp_rw [hProd,← mul_assoc]
      rfl
    rw [hE]
    refine hRec.trans ?_
    have hPos : 0≤∏ j∈Finset.range u.card,(1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) :=
      Finset.prod_nonneg (fun j hj=>by positivity)
    refine (mul_le_mul_of_nonneg_right hUpdate hPos).trans_eq ?_
    have hcard : u.card+1=s.card := Finset.card_erase_add_one hi
    conv_rhs => rw [← hcard,Finset.prod_range_succ]
    have H : (u.card+1:ℕ)=s.card := hcard
    simp only [H]
    ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    letI : IsEmpty (↑(∅ : Finset I)) := inferInstance
    exact ⟨fun i=>isEmptyElim i,fun i=>isEmptyElim i,by simp⟩

end
end R411

end

/-! ## R411.ChanCrossingBudget -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma chanGrowth_log {b k : ℕ} (hb : 0<b) (hit : Bool) (ell : ℕ) :
    Real.log (chanGrowth b k hit ell)=
      ((ell:ℝ)-(if hit then (k:ℝ) else 0))*Real.log (1+(b:ℝ)⁻¹) := by
  have H : 0<1+(b:ℝ)⁻¹ := by positivity
  unfold chanGrowth
  cases hit
  · simp [Real.log_pow]
  · simp only [if_true]
    rw [Real.log_mul (pow_ne_zero _ H.ne') (inv_ne_zero (pow_ne_zero _ H.ne')),Real.log_inv,
      Real.log_pow,Real.log_pow]
    ring

lemma chanLog_lower {b : ℕ} (hb : 0<b) :
    (2*(b:ℝ))⁻¹≤Real.log (1+(b:ℝ)⁻¹) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hb1 : 1≤(b:ℝ) := by exact_mod_cast hb
  have H := Real.le_log_one_add_of_nonneg (inv_nonneg.mpr hb'.le)
  refine le_trans ?_ H
  have hx0 : 0≤(b:ℝ)⁻¹ := inv_nonneg.mpr hb'.le
  have hx1 : (b:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hb1
  rw [show (2*(b:ℝ))⁻¹=(b:ℝ)⁻¹/2 by field_simp <;> ring,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hx0 (show 0≤2-(b:ℝ)⁻¹ by linarith)]

/-- True finite deterministic crossing-count estimate from the local
cutting receiver. The penalty count and log factor are kept exactly. -/
theorem chanDeterministicCrossings {H I : Type} [Fintype H] [Nonempty H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hb : 0<b) (hd : 0<d) (hA : 0≤A) (s : Finset I) :
    ∃ t : ∀ i : s,R.Result i.val,
      (∀ (i : s) h,cross i.val h=false→R.crossings i.val (t i) h=0) ∧
      ∀ h : H, (∑ i : s,(R.crossings i.val (t i) h:ℝ))≤
        (∑ i : s,if cross i.val h then (k:ℝ) else 0)+
        2*(b:ℝ)*(Real.log (Fintype.card H:ℝ)+
          ∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) := by
  obtain ⟨t,h0,hW⟩:=chanDeterministicWeightedRefinement cross R hb hd hA s (fun _=>1) (fun _=>by norm_num)
  refine ⟨t,h0,?_⟩
  intro h
  let p (h : H) := ∏ i : s,chanGrowth b k (cross i.val h) (R.crossings i.val (t i) h)
  have hp (h : H) : 0<p h :=
    Finset.prod_pos (fun i _=>chanGrowth_pos b k hb _ _)
  let f (j : ℕ) := 1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)
  have hf (j : ℕ) : 0<f j := by unfold f; positivity
  have hF := (Finset.single_le_sum (f:=p) (fun a _=>(hp a).le) (Finset.mem_univ h))
  have hM : p h≤(Fintype.card H:ℝ)*∏ j∈Finset.range s.card,f j := by
    refine hF.trans ?_
    simpa [p,f] using! hW
  have hlog := Real.log_le_log (hp h) hM
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr (fun j _=>(hf j).ne'))] at hlog
  unfold p at hlog
  rw [Real.log_prod (fun i _=>(chanGrowth_pos b k hb _ _).ne')] at hlog
  simp_rw [chanGrowth_log hb] at hlog
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,Real.log_prod (fun j _=>(hf j).ne')] at hlog
  have hLF : (∑ j∈Finset.range s.card,Real.log (f j))≤
      ∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹) := by
    apply Finset.sum_le_sum
    intro j hj
    have H := Real.log_le_sub_one_of_pos (hf j)
    unfold f at H
    linarith
  let B := Real.log (Fintype.card H:ℝ)+∑ j∈Finset.range s.card,A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)
  have hB : 0≤B := add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg (fun j _=>by positivity))
  have hlog' : ((∑ i : s,(R.crossings i.val (t i) h:ℝ))-(∑ i : s,if cross i.val h then (k:ℝ) else 0))*
      Real.log (1+(b:ℝ)⁻¹)≤B := hlog.trans (add_le_add_right hLF _)
  have hlower := chanLog_lower hb
  have hL0 : 0<Real.log (1+(b:ℝ)⁻¹) := (by positivity : 0<(2*(b:ℝ))⁻¹).trans_le hlower
  have hD := (le_div_iff₀ hL0).2 hlog'
  have hB' : B/Real.log (1+(b:ℝ)⁻¹)≤2*(b:ℝ)*B := by
    rw [div_eq_mul_inv,mul_comm (2*(b:ℝ))]
    apply mul_le_mul_of_nonneg_left _ hB
    have H := inv_le_inv₀ hL0 (by positivity : 0<(2*(b:ℝ))⁻¹)
    rw [inv_inv] at H
    exact H.mpr hlower
  have H := hD.trans hB'
  linarith

/-- Elementary exact integral comparison for the deterministic
vertex-count cost. In the application d≥2 the denominator is at least
one half, yielding the desired t^(1−1/d). -/
lemma chanReciprocalPower_sum (d n : ℕ) (hd : 2≤d) :
    (∑ j∈Finset.range n,((j+1:ℕ):ℝ)^(-(d:ℝ)⁻¹))≤
      2*(n:ℝ)^(1-(d:ℝ)⁻¹) := by
  have hd' : (2:ℝ)≤d := by exact_mod_cast hd
  let s := (d:ℝ)⁻¹
  have hs0 : 0≤ s := by unfold s; positivity
  have hs1 : s≤1/2 := by
    unfold s
    have hh : 0<(d:ℝ) := by linarith
    simpa using! (inv_le_inv₀ hh (by norm_num : 0<(2:ℝ))).2 hd'
  have hs : 0<1-s := by linarith
  rcases n with _|n
  · simp
    positivity
  · rw [Finset.sum_range_succ']
    simp only [zero_add,Nat.cast_one,Real.one_rpow]
    have hAnti : AntitoneOn (fun x : ℝ=>x^(-s)) (Icc 1 (1+(n:ℝ))) := by
      intro a ha b hb hab
      exact Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
    have H := hAnti.sum_le_integral (a:=n)
    have HI : (∑ j∈Finset.range n,((j+1+1:ℕ):ℝ)^(-s))≤∫ x in (1:ℝ)..1+n,x^(-s) := by
      convert H using 2 <;> push_cast <;> ring_nf
    rw [integral_rpow (Or.inl (by linarith : -1 < -s))] at HI
    rw [Real.one_rpow,show -s+1=1-s by ring] at HI
    have hP : 0≤(1+(n:ℝ))^(1-s) := Real.rpow_nonneg (by positivity) _
    have HS : 1+(∑ j∈Finset.range n,((j+1+1:ℕ):ℝ)^(-s))≤2*(1+(n:ℝ))^(1-s) := by
      have H0 := (le_div_iff₀ hs).mp HI
      nlinarith [mul_nonneg (show 0≤1-2*s by linarith) hP]
    convert HS using 1 <;> dsimp [s] <;> push_cast <;> ring_nf

end
end R411

end

/-! ## R411.ChanRecurrence -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Synchronous recurrence collapse without multiplying a geometric
crossing constant at each level. A smaller parent exponent β0<β<α
allows large fixed branching b to absorb the entire parent term. -/
theorem chanRecurrence_collapse (α β γ : ℝ) (hγ : 0≤γ) (hγβ : γ<β) (hβα : β<α)
    (C₀ C₁ : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) :
    ∃ b : ℕ,2≤b ∧ ∃ K : ℝ,0<K ∧
      ∀ (N : ℝ) (L : ℕ→ℝ),1≤N→L 0≤1→
      (∀ j,L (j+1)≤C₀*((b:ℝ)^(j+1))^α+
        C₁*(b:ℝ)^γ*L j+C₀*(b:ℝ)*Real.log (2+N))→
      ∀ j,L j≤K*(((b:ℝ)^j)^α+((b:ℝ)^j)^β*Real.log (2+N)) := by
  have hβ : 0<β := lt_of_le_of_lt hγ hγβ
  have hα : 0<α := hβ.trans hβα
  have hδ : 0<β-γ := sub_pos.mpr hγβ
  obtain ⟨b,hb'⟩ := exists_nat_gt (max 2 ((2*C₁+1)^((β-γ)⁻¹)))
  have hb : 2≤b := by exact_mod_cast (show (2:ℝ)≤b by linarith [le_max_left (2:ℝ) ((2*C₁+1)^((β-γ)⁻¹))])
  have hbR : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hb1 : 1≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hB0 : (2*C₁+1)^((β-γ)⁻¹)≤(b:ℝ) := (le_max_right _ _).trans hb'.le
  have hB := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB0 hδ.le
  rw [← Real.rpow_mul (by positivity : 0≤2*C₁+1),inv_mul_cancel₀ hδ.ne',Real.rpow_one] at hB
  have hAbs : C₁*(b:ℝ)^γ≤(b:ℝ)^β/2 := by
    have H := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hbR.le γ)
    rw [← Real.rpow_add hbR,show β-γ+γ=β by ring] at H
    nlinarith [Real.rpow_nonneg hbR.le γ]
  let K := 2*(C₀*(b:ℝ)+C₀+1)
  refine ⟨b,hb,K,by unfold K; positivity,?_⟩
  intro N L hN hL hRec j
  have hLog : 0≤Real.log (2+N) := Real.log_nonneg (by linarith)
  have hK : 0<K := by unfold K; positivity
  have hK0 : C₀≤K/2 := by unfold K; nlinarith
  have hK1 : C₀*(b:ℝ)≤K/2 := by unfold K; linarith
  induction j with
  | zero =>
    simpa only [pow_zero,Real.one_rpow,one_mul] using
      hL.trans (show 1≤K*(1+Real.log (2+N)) by unfold K; nlinarith [mul_nonneg h₀ hbR.le,mul_nonneg h₀ hLog])
  | succ j IH =>
    have hT0 : 0<(b:ℝ)^j := pow_pos hbR _
    have hT1 : 1≤(b:ℝ)^(j+1) := one_le_pow₀ hb1
    have hTα : 0≤((b:ℝ)^j)^α := Real.rpow_nonneg hT0.le _
    have hTβ : 0≤((b:ℝ)^j)^β := Real.rpow_nonneg hT0.le _
    have hTα' : ((b:ℝ)^j)^α*(b:ℝ)^α=((b:ℝ)^(j+1))^α := by rw [pow_succ,Real.mul_rpow hT0.le hbR.le]
    have hTβ' : ((b:ℝ)^j)^β*(b:ℝ)^β=((b:ℝ)^(j+1))^β := by rw [pow_succ,Real.mul_rpow hT0.le hbR.le]
    have hBα : (b:ℝ)^β≤(b:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hb1 hβα.le
    have hPα : C₁*(b:ℝ)^γ*(K*((b:ℝ)^j)^α)≤K*((b:ℝ)^(j+1))^α/2 := by
      calc
        _≤((b:ℝ)^β/2)*(K*((b:ℝ)^j)^α) := mul_le_mul_of_nonneg_right hAbs (mul_nonneg hK.le hTα)
        _≤((b:ℝ)^α/2)*(K*((b:ℝ)^j)^α) := by gcongr
        _=_ := by rw [← hTα']; ring
    have hPβ : C₁*(b:ℝ)^γ*(K*((b:ℝ)^j)^β*Real.log (2+N))≤
        K*((b:ℝ)^(j+1))^β*Real.log (2+N)/2 := by
      calc
        _≤((b:ℝ)^β/2)*(K*((b:ℝ)^j)^β*Real.log (2+N)) :=
          mul_le_mul_of_nonneg_right hAbs (mul_nonneg (mul_nonneg hK.le hTβ) hLog)
        _=_ := by rw [← hTβ']; ring
    have hFα : C₀*((b:ℝ)^(j+1))^α≤K*((b:ℝ)^(j+1))^α/2 := by
      linarith [mul_le_mul_of_nonneg_right hK0 (Real.rpow_nonneg (pow_nonneg hbR.le (j+1)) α)]
    have hFβ : C₀*(b:ℝ)*Real.log (2+N)≤K*((b:ℝ)^(j+1))^β*Real.log (2+N)/2 := by
      have H := Real.one_le_rpow hT1 hβ.le
      have H' := le_mul_of_one_le_right (by positivity : 0≤K/2) H
      nlinarith [mul_le_mul_of_nonneg_right (hK1.trans H') hLog]
    have hI := mul_le_mul_of_nonneg_left IH (mul_nonneg h₁ (Real.rpow_nonneg hbR.le γ))
    linarith [hRec j,hI,hPα,hPβ,hFα,hFβ]

end
end R411

end

/-! ## R411.ChanVertexWeight -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Unique intersection of d labelled affine hyperplanes. All
multiplicities remain explicitly in the weight product. Degenerate
tuples that do not have a unique common point are excluded. -/
def chanVertexPoint {d : ℕ} {H : Type} (a : H→DVec d) (c : H→ℝ) (g : Fin d→H) :
    Option (DVec d) :=
  if h : ∃! x : DVec d,∀ j, c (g j)+inner ℝ (a (g j)) x=0 then
    some (Classical.choose h.exists) else none

def chanVertexWeight {d : ℕ} {H : Type} [Fintype H] (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (w : H→ℝ) : ℝ :=
  ∑ g : Fin d→H,if ∃ x∈interior C,chanVertexPoint a c g=some x then ∏ j,w (g j) else 0

lemma chanVertexWeight_nonneg {d : ℕ} {H : Type} [Fintype H] (a : H→DVec d) (c : H→ℝ)
    (C : Set (DVec d)) (w : H→ℝ) (hw : ∀ h,0≤w h) : 0≤chanVertexWeight a c C w := by
  unfold chanVertexWeight
  apply Finset.sum_nonneg
  intro g hg
  split_ifs
  · exact Finset.prod_nonneg (fun j _=>hw _)
  · exact le_rfl

/-- Exact finite weighted vertex count budget over all disjoint cell
interiors. The factor W^d includes the ordered multiplicities of every
d-tuple, so neither generic arrangement nor probabilistic assumptions
are needed. -/
theorem chanVertexWeight_sum_le {d : ℕ} {H I : Type} [Fintype H]
    (a : H→DVec d) (c : H→ℝ) (C : I→Set (DVec d)) (s : Finset I)
    (hC : ∀ i∈s,∀ j∈s,i≠j→Disjoint (interior (C i)) (interior (C j)))
    (w : H→ℝ) (hw : ∀ h,0≤w h) :
    (∑ i∈s,chanVertexWeight a c (C i) w)≤(∑ h,w h)^d := by
  unfold chanVertexWeight
  rw [Finset.sum_comm]
  have hTuple (g : Fin d→H) :
      (∑ i∈s,if ∃ x∈interior (C i),chanVertexPoint a c g=some x then ∏ j,w (g j) else 0)≤
        ∏ j,w (g j) := by
    by_cases he : ∃ i∈s,∃ x∈interior (C i),chanVertexPoint a c g=some x
    · obtain ⟨i,hi,x,hx,hp⟩:=he
      have hZero (j : I) (hj : j∈s) (hne : j≠i) :
          ¬∃ z∈interior (C j),chanVertexPoint a c g=some z := by
        rintro ⟨z,hz,he⟩
        rw [hp] at he
        have hEq := Option.some.inj he
        subst z
        exact Set.disjoint_left.mp (hC j hj i hi hne) hz hx
      rw [← Finset.sum_erase_add _ _ hi]
      have H : (∑ j∈s.erase i,if ∃ z∈interior (C j),chanVertexPoint a c g=some z then ∏ l,w (g l) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [if_neg (hZero j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)]
      rw [H,zero_add,if_pos ⟨x,hx,hp⟩]
    · have H : (∑ i∈s,if ∃ z∈interior (C i),chanVertexPoint a c g=some z then ∏ j,w (g j) else 0)=0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [if_neg (fun h=>he ⟨i,hi,h⟩)]
      rw [H]
      exact Finset.prod_nonneg (fun j _=>hw _)
  refine (Finset.sum_le_sum (fun g _=>hTuple g)).trans_eq ?_
  have H := Finset.sum_pow' (Finset.univ : Finset H) w d
  simpa using! H.symm

end
end R411

end

/-! ## R411.ChanConflictTransfer -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1300000

/-- Quantitative linearization of the finite multiplicative update,
using an actual crossing-degree cap B*b. -/
lemma chanGrowth_linearized (b ell : ℕ) (hb : 0<b) (B : ℝ) (hCap : (ell:ℝ)≤B*b) :
    (1+(b:ℝ)⁻¹)^ell-1≤Real.exp B*((ell:ℝ)/(b:ℝ)) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  let r := 1+(b:ℝ)⁻¹
  have hr : 0≤r := by unfold r; positivity
  have hR (j : ℕ) (hj : j∈Finset.range ell) : r^j≤Real.exp B := by
    have H : r≤Real.exp ((b:ℝ)⁻¹) := by
      unfold r
      exact Real.add_one_le_exp _ |> (by simpa [add_comm] using! ·)
    calc
      _≤(Real.exp ((b:ℝ)⁻¹))^j := pow_le_pow_left₀ hr H _
      _=Real.exp ((j:ℝ)*(b:ℝ)⁻¹) := by rw [Real.exp_nat_mul]
      _≤Real.exp B := by
        apply Real.exp_le_exp.mpr
        rw [← div_eq_mul_inv,div_le_iff₀ hb']
        have hj' : (j:ℝ)≤ell := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact hj'.trans hCap
  change r^ell-1≤_
  rw [← geom_sum_mul]
  have hS : (∑ j∈Finset.range ell,r^j)≤(ell:ℝ)*Real.exp B := by
    exact (Finset.sum_le_sum hR).trans_eq (by simp [nsmul_eq_mul])
  have hDiff : r-1=(b:ℝ)⁻¹ := by unfold r; ring
  rw [hDiff]
  refine (mul_le_mul_of_nonneg_right hS (inv_nonneg.mpr hb'.le)).trans_eq ?_
  ring

/-- Crossing-mass upper bounds from the cutting lemma imply the exact
penalty-cancelling interface. A ceiling choice of k consumes the
lower-dimensional term; no random order of parents is required. -/
theorem chanConflict_to_penalty {H : Type} [Fintype H] (b k : ℕ) (hb : 0<b)
    (w : H→ℝ) (hw : ∀ h,0≤w h) (hit : H→Bool) (ell : H→ℕ)
    (B A D X : ℝ) (hA : 0≤A) (hD : 0≤D) (hX : 0≤X)
    (hCap : ∀ h,(ell h:ℝ)≤B*b)
    (hK : Real.exp B*D≤(k:ℝ)/(b:ℝ))
    (hC : (∑ h,w h*((ell h:ℝ)/(b:ℝ)))≤A*X+
      D*(∑ h,w h*(if hit h then 1 else 0))) :
    (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))≤
      (Real.exp B*A)*X+((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if hit h then 1 else 0)) := by
  have hb' : 0<(b:ℝ) := by exact_mod_cast hb
  have hE : 0≤Real.exp B := (Real.exp_pos _).le
  have H : ∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1)≤
      ∑ h,Real.exp B*(w h*((ell h:ℝ)/(b:ℝ))) := by
    apply Finset.sum_le_sum
    intro h hh
    simpa only [← mul_assoc,mul_comm (w h) (Real.exp B)] using
      mul_le_mul_of_nonneg_left (chanGrowth_linearized b (ell h) hb B (hCap h)) (hw h)
  rw [← Finset.mul_sum] at H
  have hk : (k:ℝ)/(b:ℝ)≤(1+(b:ℝ)⁻¹)^k-1 := by
    have hh := one_add_mul_le_pow (show (-2:ℝ)≤(b:ℝ)⁻¹ by linarith [inv_nonneg.mpr hb'.le]) k
    rw [← div_eq_mul_inv] at hh
    linarith
  have hSum : 0≤∑ h,w h*(if hit h then 1 else 0) :=
    Finset.sum_nonneg (fun h _=>mul_nonneg (hw h) (by split_ifs <;> norm_num))
  refine H.trans ((mul_le_mul_of_nonneg_left hC hE).trans ?_)
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hK.trans hk) hSum) _

end
end R411

end

/-! ## R411.ChanCuttingVC -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def chanSignPattern {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) (x : DVec n) : Finset H :=
  Finset.univ.filter (fun h=>0 < inner ℝ (a h) x)

def chanSignFamily {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) : Finset (Finset H) :=
  Finset.univ.filter (fun s=>∃ x : DVec n,chanSignPattern a x=s)

lemma chanSignPattern_mem {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) (x : DVec n) :
    chanSignPattern a x∈chanSignFamily a := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,rfl⟩

/-- Dual halfspace sign patterns have VC dimension at most the actual
ambient linear dimension. The proof uses the linear relation with the
sign chosen by the coefficient; strict/zero signs are not conflated. -/
theorem chanSignFamily_shattered_independent {n : ℕ} {H : Type} [Fintype H]
    (a : H→DVec n) (s : Finset H) (hs : (chanSignFamily a).Shatters s) :
    LinearIndependent ℝ (fun i : s=>a i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hNonpos (v : s→ℝ) (hv : ∑ i,v i•a i.val=0) (i : s) : v i≤0 := by
    by_contra! h
    let t := s.filter (fun h=>∃ h' : s,h'.val=h ∧ 0<v h')
    have ht : t⊆s := Finset.filter_subset _ _
    obtain ⟨u,hu,he⟩:=hs ht
    obtain ⟨x,hx⟩ := (Finset.mem_filter.mp hu).2
    have hSign (j : s) : j.val∈chanSignPattern a x↔0<v j := by
      rw [hx,← show j.val∈s ∩ u↔j.val∈u by simp [j.property],he]
      simp only [t,Finset.mem_filter,j.property,true_and]
      constructor
      · rintro ⟨z,hz,hq⟩
        exact (Subtype.ext hz : z=j) ▸ hq
      · intro hq
        exact ⟨j,rfl,hq⟩
    have hp (j : s) : 0≤v j*inner ℝ (a j.val) x := by
      by_cases h : 0<v j
      · exact mul_nonneg h.le ((Finset.mem_filter.mp ((hSign j).mpr h)).2.le)
      · have H : ¬0 < inner ℝ (a j.val) x := fun hh=>h ((hSign j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
        exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (le_of_not_gt H)
    have hp' : 0<v i*inner ℝ (a i.val) x := mul_pos h
      (Finset.mem_filter.mp ((hSign i).mpr h)).2
    have hSum : ∑ j,v j*inner ℝ (a j.val) x=0 := by
      have H := congrArg (fun z : DVec n=>inner ℝ z x) hv
      simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using! H
    have Hpos := Finset.single_le_sum (f:=fun j : s=>v j*inner ℝ (a j.val) x)
      (fun j _=>hp j) (Finset.mem_univ i)
    rw [hSum] at Hpos
    exact (not_lt_of_ge Hpos) hp'
  have hNeg : (∑ i,(-w i)•a i.val)=0 := by simp only [neg_smul,Finset.sum_neg_distrib,hw,neg_zero]
  intro i
  linarith [hNonpos w hw i,hNonpos (fun i=>-w i) hNeg i]

theorem chanSignFamily_vcDim {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSignFamily a).vcDim≤n := by
  apply Finset.sup_le
  intro s hs
  have h := chanSignFamily_shattered_independent a s (Finset.mem_shatterer.mp hs)
  have H := h.fintype_card_le_finrank
  simpa [finrank_euclideanSpace_fin] using! H

theorem chanSignFamily_card {n : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSignFamily a).card≤∑ k∈Finset.range (n+1),(Fintype.card H).choose k := by
  have h := Finset.card_le_card_shatterer (chanSignFamily a)
  have H := Finset.card_shatterer_le_sum_vcDim (𝒜:=chanSignFamily a)
  refine h.trans (H.trans (Finset.sum_le_sum_of_subset ?_))
  intro k hk
  have hk' := Finset.mem_Iic.mp hk
  have hh:=chanSignFamily_vcDim a
  exact Finset.mem_range.mpr (by omega)

/-- Strict vertex-sign crossing patterns of k-tuples: every range is
the intersection of the union of positive and the union of negative
patterns. This is the combinatorial shatter growth required for a
weighted simplex-crossing epsilon net. -/
def chanSimplexSignCross {n k : ℕ} {H : Type} [Fintype H]
    (a : H→DVec n) (x : Fin k→DVec n) : Finset H :=
  Finset.univ.filter (fun h=>(∃ j,0 < inner ℝ (a h) (x j)) ∧ (∃ j,inner ℝ (a h) (x j)<0))

def chanSimplexCrossFamily {n k : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    Finset (Finset H) := Finset.univ.filter (fun s=>∃ x : Fin k→DVec n,chanSimplexSignCross a x=s)

theorem chanSimplexCrossFamily_card {n k : ℕ} {H : Type} [Fintype H] (a : H→DVec n) :
    (chanSimplexCrossFamily (k:=k) a).card≤
      (∑ j∈Finset.range (n+1),(Fintype.card H).choose j)^(2*k) := by
  let P := chanSignFamily a
  let N := chanSignFamily (fun h=>-a h)
  let T := (Finset.univ : Finset (Fin k→P)) ×ˢ (Finset.univ : Finset (Fin k→N))
  let f (p : (Fin k→P)×(Fin k→N)) : Finset H :=
    (Finset.univ.biUnion (fun j : Fin k=>(p.1 j).val)) ∩
      (Finset.univ.biUnion (fun j : Fin k=>(p.2 j).val))
  have hSub : chanSimplexCrossFamily (k:=k) a⊆T.image f := by
    intro s hs
    obtain ⟨x,rfl⟩ := (Finset.mem_filter.mp hs).2
    let p : Fin k→P := fun j=>⟨chanSignPattern a (x j),chanSignPattern_mem a (x j)⟩
    let m : Fin k→N := fun j=>⟨chanSignPattern (fun h=>-a h) (x j),chanSignPattern_mem _ _⟩
    apply Finset.mem_image.mpr
    refine ⟨(p,m),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,?_⟩
    ext h
    simp [f,p,m,chanSignPattern,chanSimplexSignCross,inner_neg_left]
  have hc := (Finset.card_le_card hSub).trans Finset.card_image_le
  have hCard : T.card=P.card^k*N.card^k := by simp [T,Fintype.card_coe]
  rw [hCard] at hc
  have H1 := chanSignFamily_card a
  have H2 := chanSignFamily_card (fun h=>-a h)
  refine hc.trans ?_
  rw [show 2*k=k+k by omega,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left H1 _) (Nat.pow_le_pow_left H2 _)

end
end R411

end

/-! ## R411.ChanSamplingTail -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def chanHitCount {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) : ℝ :=
  ∑ j : Fin N,if x j∈R then 1 else 0

/-- Exact finite exponential moment of the iid hit count. This is the
counting version, so rational weights can be represented by integer
copies without measure-theoretic assumptions. -/
lemma chanHit_exp_sum {H : Type} [Fintype H] (N : ℕ) (R : Finset H) :
    (∑ x : Fin N→H,Real.exp (-chanHitCount R x))=
      (∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0)))^N := by
  have H := Finset.sum_pow' (Finset.univ : Finset H)
    (fun h=>Real.exp (-(if h∈R then (1:ℝ) else 0))) N
  rw [Fintype.piFinset_univ] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro x hx
  rw [chanHitCount,← Finset.sum_neg_distrib,Real.exp_sum]

theorem chanHit_lower_count {H : Type} [Fintype H] (N : ℕ) (R : Finset H) (τ : ℝ) :
    ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)).card:ℝ)≤
      Real.exp τ*(∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0)))^N := by
  rw [← chanHit_exp_sum,Finset.mul_sum]
  let S := Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)
  calc
    _=∑ x∈S,(1:ℝ) := by simp [S]
    _≤∑ x∈S,Real.exp τ*Real.exp (-chanHitCount R x) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Real.exp_add,← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have H := (Finset.mem_filter.mp hx).2
      linarith
    _≤∑ x : Fin N→H,Real.exp τ*Real.exp (-chanHitCount R x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _=>by positivity)

lemma chanHit_exp_single_sum {H : Type} [Fintype H] (R : Finset H) :
    (∑ h : H,Real.exp (-(if h∈R then (1:ℝ) else 0))) =
      (Fintype.card H:ℝ)-(R.card:ℝ)*(1-Real.exp (-1)) := by
  simp_rw [apply_ite (fun x : ℝ=>-x),apply_ite Real.exp,neg_zero,Real.exp_zero]
  rw [Finset.sum_ite]
  have hRcard : ((Finset.univ.filter (fun h : H=>h∈R)).card:ℝ)=(R.card:ℝ) := by
    rw [show Finset.univ.filter (fun h : H=>h∈R)=R by ext x; simp]
  have H' : ((Finset.univ.filter (fun h : H=>h∉R)).card:ℝ)=(Fintype.card H:ℝ)-(R.card:ℝ) := by
    rw [show Finset.univ.filter (fun h : H=>h∉R)=Finset.univ\R by ext x; simp]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R),Finset.card_univ,Nat.cast_sub (Finset.card_le_univ R)]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [hRcard,H',mul_one]
  ring

/-- A heavy set is hit at least N/(4r) times by at least half of all
length-N samples if N≥4r. Used in the second sample of the finite
double-sampling epsilon-net argument. -/
theorem chanHeavyRange_half_samples {H : Type} [Fintype H] [Nonempty H]
    (N : ℕ) (R : Finset H) (r : ℝ) (hr : 0<r)
    (hHeavy : (Fintype.card H:ℝ)/r≤R.card) (hN : 4*r≤N) :
    ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<(N:ℝ)/(4*r))).card:ℝ)≤
      (Fintype.card H:ℝ)^N/2 := by
  let K := (Fintype.card H:ℝ)
  have hK : 0<K := by unfold K; exact_mod_cast Fintype.card_pos
  let p := (R.card:ℝ)/K
  have hp0 : 0≤p := by unfold p; positivity
  have hp1 : p≤1 := by unfold p; rw [div_le_one hK]; unfold K; exact_mod_cast Finset.card_le_univ R
  have hp : r⁻¹≤p := by
    unfold p
    apply (le_div_iff₀ hK).2
    simpa [K,div_eq_mul_inv,mul_comm] using! hHeavy
  have he : Real.exp (-1:ℝ)≤1/2 := by
    rw [Real.exp_neg]
    have H := Real.add_one_le_exp (1:ℝ)
    simpa [one_div] using! (inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0<(2:ℝ))).2 (by linarith)
  let τ := (N:ℝ)/(4*r)
  have hBound := chanHit_lower_count N R τ
  rw [chanHit_exp_single_sum] at hBound
  change ((Finset.univ.filter (fun x : Fin N→H=>chanHitCount R x<τ)).card:ℝ)≤
    Real.exp τ*(K-(R.card:ℝ)*(1-Real.exp (-1)))^N at hBound
  have hS0 : 0≤1-p*(1-Real.exp (-1)) := by
    have HH := mul_le_mul_of_nonneg_left hp1 (by linarith : 0≤1-Real.exp (-1))
    linarith [Real.exp_pos (-1:ℝ)]
  have hS1 : 1-p*(1-Real.exp (-1))≤Real.exp (-p/2) := by
    have HH := Real.add_one_le_exp (-p/2)
    nlinarith [mul_le_mul_of_nonneg_left he hp0]
  have hSk : K-(R.card:ℝ)*(1-Real.exp (-1))=K*(1-p*(1-Real.exp (-1))) := by
    dsimp [p]
    field_simp [hK.ne'] <;> ring
  rw [hSk,mul_pow] at hBound
  refine hBound.trans ?_
  have HH := pow_le_pow_left₀ hS0 hS1 N
  have HH' := mul_le_mul_of_nonneg_left HH (mul_nonneg (Real.exp_pos τ).le (pow_nonneg hK.le N))
  rw [← Real.exp_nat_mul] at HH'
  refine (show Real.exp τ*(K^N*(1-p*(1-Real.exp (-1)))^N)≤
      (K^N)*Real.exp (τ+(N:ℝ)*(-p/2)) by
      calc
        _=(Real.exp τ*K^N)*(1-p*(1-Real.exp (-1)))^N := by ring
        _≤(Real.exp τ*K^N)*Real.exp ((N:ℝ)*(-p/2)) := HH'
        _=_ := by rw [Real.exp_add]; ring).trans ?_
  have hτ : 1≤τ := (one_le_div (by positivity)).2 hN
  have hP : τ+(N:ℝ)*(-p/2)≤-1 := by
    have H := mul_le_mul_of_nonneg_left hp (by positivity : 0≤(N:ℝ)/2)
    have hEq : (N:ℝ)/2*r⁻¹=2*τ := by unfold τ; field_simp [hr.ne'] <;> ring
    rw [hEq] at H
    linarith
  have hExp := (Real.exp_le_exp.mpr hP).trans he
  exact (mul_le_mul_of_nonneg_left hExp (pow_nonneg hK.le N)).trans_eq (by ring)

end
end R411

end

/-! ## R411.ChanSwapCount -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def chanSwapFirst {H : Type} {N : ℕ} (x y : Fin N→H) (σ : Fin N→Bool) : Fin N→H :=
  fun j=>if σ j then y j else x j

def chanSwapSecond {H : Type} {N : ℕ} (x y : Fin N→H) (σ : Fin N→Bool) : Fin N→H :=
  fun j=>if σ j then x j else y j

def chanPoolPattern {H : Type} {N : ℕ} (x y : Fin N→H) (R : Finset H) :
    Finset (Fin N×Bool) :=
  Finset.univ.filter (fun p=> (if p.2 then y p.1 else x p.1)∈R)

def chanOccupied {N : ℕ} (P : Finset (Fin N×Bool)) : Finset (Fin N) :=
  Finset.univ.filter (fun j=>(j,false)∈P∨(j,true)∈P)

def chanSwapGood {N : ℕ} (P : Finset (Fin N×Bool)) (m : ℕ) : Finset (Fin N→Bool) :=
  Finset.univ.filter (fun σ=>(∀ j,(j,σ j)∉P)∧m≤(Finset.univ.filter (fun j=>(j,!σ j)∈P)).card)

lemma chanSwapGood_occupied {N m : ℕ} {P : Finset (Fin N×Bool)}
    {σ : Fin N→Bool} (h : σ∈chanSwapGood P m) :
    (Finset.univ.filter (fun j=>(j,!σ j)∈P))=chanOccupied P := by
  have hMiss := (Finset.mem_filter.mp h).2.1
  ext j
  simp only [chanOccupied,Finset.mem_filter,Finset.mem_univ,true_and]
  cases E : σ j <;> have HH := hMiss j <;> simp [E] at HH ⊢
  · intro h; exact False.elim (HH h)
  · intro h; exact False.elim (HH h)

/-- For a fixed pool intersection pattern, at least m bits are forced
if one sample misses and the other receives m hits. The exact number
of admissible swaps is at most 2^(N−m). -/
theorem chanSwapGood_count {N : ℕ} (P : Finset (Fin N×Bool)) (m : ℕ) :
    (chanSwapGood P m).card≤2^(N-m) := by
  let O := chanOccupied P
  let S := chanSwapGood P m
  by_cases hS : S.Nonempty
  · obtain ⟨σ,hσ⟩ := hS
    have hm : m≤O.card := by
      have H := (Finset.mem_filter.mp hσ).2.2
      rw [chanSwapGood_occupied hσ] at H
      exact H
    let U := Finset.univ\O
    let f (σ : Fin N→Bool) (j : U) := σ j.val
    have hInj : Set.InjOn f (S : Set (Fin N→Bool)) := by
      intro σ₁ h₁ σ₂ h₂ he
      funext j
      have h1 := (Finset.mem_filter.mp h₁).2.1 j
      have h2 := (Finset.mem_filter.mp h₂).2.1 j
      by_cases hj : j∈O
      · have HO := (Finset.mem_filter.mp hj).2
        cases A : σ₁ j <;> cases B : σ₂ j <;> simp [A,B] at h1 h2 ⊢
        · exact False.elim (HO.elim h1 h2)
        · exact False.elim (HO.elim h2 h1)
      · let j' : U := ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩
        exact congrFun he j'
    have H := Finset.card_le_card_of_injOn (t:=Finset.univ) (f:=f)
      (fun σ _=>Finset.mem_univ _) hInj
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] at H
    have hU : U.card=N-O.card := by
      unfold U
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ O),Finset.card_univ,Fintype.card_fin]
    rw [hU] at H
    exact H.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left hm N))
  · change S.card≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Exact swap involution on the two samples with the swap mask retained.
The counting proof can therefore transfer between un-swapped and
swapped pair events without any independence claim. -/
def chanSwapEquiv (H : Type) (N : ℕ) :
    ((Fin N→H)×(Fin N→H))×(Fin N→Bool) ≃
      ((Fin N→H)×(Fin N→H))×(Fin N→Bool) where
  toFun p := ((chanSwapFirst p.1.1 p.1.2 p.2,chanSwapSecond p.1.1 p.1.2 p.2),p.2)
  invFun p := ((chanSwapFirst p.1.1 p.1.2 p.2,chanSwapSecond p.1.1 p.1.2 p.2),p.2)
  left_inv := by intro p; rcases p with ⟨⟨x,y⟩,σ⟩; ext j <;> simp [chanSwapFirst,chanSwapSecond] <;> split_ifs <;> rfl
  right_inv := by intro p; rcases p with ⟨⟨x,y⟩,σ⟩; ext j <;> simp [chanSwapFirst,chanSwapSecond] <;> split_ifs <;> rfl

end
end R411

end

/-! ## R411.ChanDoubleSample -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma chanHitCount_card {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) :
    chanHitCount R x=((Finset.univ.filter (fun j=>x j∈R)).card:ℝ) := by
  unfold chanHitCount
  rw [Finset.sum_boole]

def chanMisses {H : Type} {N : ℕ} (R : Finset H) (x : Fin N→H) : Prop :=
  ∀ j,x j∉R

def chanBadFirst {H : Type} [Fintype H] (N : ℕ) (A : Finset (Finset H)) :
    Finset (Fin N→H) := Finset.univ.filter (fun x=>∃ R∈A,chanMisses R x)

def chanBadPair {H : Type} [Fintype H] (N m : ℕ) (A : Finset (Finset H)) :
    Finset ((Fin N→H)×(Fin N→H)) :=
  Finset.univ.filter (fun p=>∃ R∈A,chanMisses R p.1∧m≤(Finset.univ.filter (fun j=>p.2 j∈R)).card)

lemma chanCardPairFiber {U V : Type} [Fintype U] [Fintype V] (P : U×V→Prop) :
    (Finset.univ.filter P).card=∑ u : U,(Finset.univ.filter (fun v : V=>P (u,v))).card := by
  calc
    _=(∑ p : U×V,if P p then (1:ℕ) else 0) := (Finset.sum_boole P _).symm
    _=∑ u : U,∑ v : V,if P (u,v) then (1:ℕ) else 0 := Fintype.sum_prod_type _
    _=_ := by simp [Finset.sum_boole]

/-- Lower estimate for paired bad samples: for every missed heavy
range at least half of the independent second samples have m hits. -/
theorem chanDoubleSample_lower {H : Type} [Fintype H] [Nonempty H] (N m : ℕ)
    (A : Finset (Finset H)) (r : ℝ) (hr : 0<r)
    (hHeavy : ∀ R∈A,(Fintype.card H:ℝ)/r≤R.card)
    (hN : 4*r≤N) (hm : (m:ℝ)≤(N:ℝ)/(4*r)) :
    (chanBadFirst N A).card*Fintype.card (Fin N→H)≤2*(chanBadPair N m A).card := by
  let f (x : Fin N→H) := (Finset.univ.filter (fun y : Fin N→H=>
       (∃ R∈A,chanMisses R x∧m≤(Finset.univ.filter (fun j=>y j∈R)).card))).card
  have hF (x : Fin N→H) (hx : x∈chanBadFirst N A) : Fintype.card (Fin N→H)≤2*f x := by
    obtain ⟨R,hR,hMiss⟩ := (Finset.mem_filter.mp hx).2
    let S := Finset.univ.filter (fun y : Fin N→H=>m≤(Finset.univ.filter (fun j=>y j∈R)).card)
    let T := Finset.univ.filter (fun y : Fin N→H=>¬m≤(Finset.univ.filter (fun j=>y j∈R)).card)
    have hSub : T⊆Finset.univ.filter (fun y : Fin N→H=>chanHitCount R y<(N:ℝ)/(4*r)) := by
      intro y hy
      have H := lt_of_not_ge (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [chanHitCount_card]
        exact (Nat.cast_lt.mpr H).trans_le hm⟩
    have hT := chanHeavyRange_half_samples N R r hr (hHeavy R hR) hN
    have hcard : T.card+S.card=Fintype.card (Fin N→H) := by
      unfold S T
      rw [add_comm,Finset.card_filter_add_card_filter_not,Finset.card_univ]
    have hHalf : Fintype.card (Fin N→H)≤2*S.card := by
      have hTC := Finset.card_le_card hSub
      have H' : (T.card:ℝ)≤(Fintype.card H:ℝ)^N/2 := (Nat.cast_le.mpr hTC).trans hT
      rw [← Nat.cast_pow,← Fintype.card_pi_const,← hcard,Nat.cast_add] at H'
      have HH : T.card≤S.card := by exact_mod_cast (show (T.card:ℝ)≤S.card by linarith)
      omega
    refine hHalf.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R,hR,hMiss,(Finset.mem_filter.mp hy).2⟩
  have hPair : (chanBadPair N m A).card=∑ x : Fin N→H,f x := by
    unfold chanBadPair f
    convert (chanCardPairFiber (U:=Fin N→H) (V:=Fin N→H) (fun p=>∃ R∈A,chanMisses R p.1∧m≤(Finset.univ.filter (fun j=>p.2 j∈R)).card)) using 1
    · apply congrArg Finset.card; ext p; simp
    · apply Finset.sum_congr rfl; intro x hx; apply congrArg Finset.card;ext y;simp
  rw [hPair,Finset.mul_sum]
  calc
    _=∑ x∈chanBadFirst N A,Fintype.card (Fin N→H) := by simp [nsmul_eq_mul]
    _≤∑ x∈chanBadFirst N A,2*f x := Finset.sum_le_sum hF
    _≤∑ x : Fin N→H,2*f x := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Upper estimate using the exact swap involution and only the number
of distinct intersection patterns on a pool of 2N labels. -/
theorem chanDoubleSample_upper {H : Type} [Fintype H] (N m M : ℕ)
    (A : Finset (Finset H))
    (hPatterns : ∀ x y : Fin N→H,(A.image (chanPoolPattern x y)).card≤M) :
    (chanBadPair N m A).card*2^N≤(Fintype.card (Fin N→H))^2*M*2^(N-m) := by
  let U := ((Fin N→H)×(Fin N→H))
  let V := (Fin N→Bool)
  let E := chanSwapEquiv H N
  let S := (Finset.univ : Finset (U×V)).filter (fun p=>p.1∈chanBadPair N m A)
  let T := (Finset.univ : Finset (U×V)).filter (fun p=>(E p).1∈chanBadPair N m A)
  have hEq : T.card=S.card := by
    have H : T.image E=S := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hq).2⟩
      · intro hp
        exact Finset.mem_image.mpr ⟨E.symm p,Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,by rw [E.apply_symm_apply]; exact (Finset.mem_filter.mp hp).2⟩,E.apply_symm_apply p⟩
    rw [← H,Finset.card_image_of_injective _ E.injective]
  have hS : S.card=(chanBadPair N m A).card*2^N := by
    rw [show S=(chanBadPair N m A)×ˢ(Finset.univ : Finset V) by ext p; simp [S],
      Finset.card_product,Finset.card_univ]
    simp [V,Fintype.card_fun]
  let g (p : U) := (Finset.univ.filter (fun σ : V=>(E (p,σ)).1∈chanBadPair N m A)).card
  have hT : T.card=∑ p : U,g p := by
    unfold T g
    convert (chanCardPairFiber (U:=U) (V:=V) (fun p=>(E p).1∈chanBadPair N m A)) using 1
    · apply congrArg Finset.card;ext p;simp
    · apply Finset.sum_congr rfl;intro p hp;apply congrArg Finset.card;ext σ;simp
  have hg (p : U) : g p≤M*2^(N-m) := by
    let F := A.image (chanPoolPattern p.1 p.2)
    have hSub : Finset.univ.filter (fun σ : V=>(E (p,σ)).1∈chanBadPair N m A)⊆
        F.biUnion (fun P=>chanSwapGood P m) := by
      intro σ hσ
      obtain ⟨R,hR,hMiss,hCount⟩ := (Finset.mem_filter.mp ((Finset.mem_filter.mp hσ).2)).2
      apply Finset.mem_biUnion.mpr
      refine ⟨chanPoolPattern p.1 p.2 R,Finset.mem_image_of_mem _ hR,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      constructor
      · intro j hj
        have H := hMiss j
        exact H ((Finset.mem_filter.mp hj).2)
      · have HE : Finset.univ.filter (fun j=>(j,!σ j)∈chanPoolPattern p.1 p.2 R)=
          Finset.univ.filter (fun j=>chanSwapSecond p.1 p.2 σ j∈R) := by
          ext j
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          unfold chanPoolPattern
          simp only [Finset.mem_filter,Finset.mem_univ,true_and]
          unfold chanSwapSecond
          cases A : σ j <;> simp [A]
        rwa [HE]
    exact (Finset.card_le_card hSub).trans ((Finset.card_biUnion_le_card_mul F _ _ (fun P _=>chanSwapGood_count P m)).trans (Nat.mul_le_mul_right _ (hPatterns p.1 p.2)))
  rw [← hS,← hEq,hT]
  have H := Finset.sum_le_sum (s:=(Finset.univ : Finset U)) (fun p _=>hg p)
  refine H.trans_eq ?_
  simp [U,nsmul_eq_mul,Fintype.card_prod,pow_two,mul_assoc]


/-- Exact finite epsilon-net failure bound, combining both double
sampling inequalities. If 8M≤2^m, at least three quarters of all first
samples hit every heavy range. -/
theorem chanDoubleSample_net {H : Type} [Fintype H] [Nonempty H]
    (N m M : ℕ) (A : Finset (Finset H)) (r : ℝ) (hr : 0<r)
    (hHeavy : ∀ R∈A,(Fintype.card H:ℝ)/r≤R.card)
    (hN : 4*r≤N) (hm : (m:ℝ)≤(N:ℝ)/(4*r)) (hmN : m≤N)
    (hPatterns : ∀ x y : Fin N→H,(A.image (chanPoolPattern x y)).card≤M)
    (hGrowth : 8*M≤2^m) :
    4*(chanBadFirst N A).card≤Fintype.card (Fin N→H) := by
  let K := Fintype.card (Fin N→H)
  let B := (chanBadFirst N A).card
  have hK : 0<K := Fintype.card_pos
  have H1 := chanDoubleSample_lower N m A r hr hHeavy hN hm
  have H2 := chanDoubleSample_upper N m M A hPatterns
  have H3 : B*K*2^N≤2*(K^2*M*2^(N-m)) := by
    calc
      _≤(2*(chanBadPair N m A).card)*2^N := Nat.mul_le_mul_right _ H1
      _=2*((chanBadPair N m A).card*2^N) := by ring
      _≤_ := Nat.mul_le_mul_left _ H2
  have HB : B*K*2^m*2^(N-m)≤2*(K^2*M)*2^(N-m) := by
    rw [mul_assoc (B*K),← pow_add,Nat.add_sub_of_le hmN]
    convert H3 using 1 <;> ring
  have H4 := Nat.le_of_mul_le_mul_right HB (by positivity : 0<2^(N-m))
  have H5 : B*2^m*K≤(2*K*M)*K := by convert H4 using 1 <;> ring
  have H6 := Nat.le_of_mul_le_mul_right H5 hK
  have H7 : 4*B*2^m≤K*2^m := by
    calc
      _=4*(B*2^m) := by ring
      _≤4*(2*K*M) := Nat.mul_le_mul_left _ H6
      _=K*(8*M) := by ring
      _≤_ := Nat.mul_le_mul_left _ hGrowth
  exact Nat.le_of_mul_le_mul_right H7 (by positivity : 0<2^m)

end
end R411

end
