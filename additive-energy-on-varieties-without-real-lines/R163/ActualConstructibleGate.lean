module

public import R163.ActualGenericFiberOpen
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! ## R163.ActualProjectiveDegree -/

@[expose] public section

/-! Genuine projective closure via homogeneous vanishing polynomials, with
actual normalized projective points and generic complementary hyperplane
sections. The degree is expressed by cardinality on a nonempty Zariski-open
set of section parameters, not as a bound on arbitrary affine fibers. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000

/-- The unique representative whose first nonzero homogeneous coordinate is one. -/
def ProjectiveNormalized {n:ℕ} (x: ComplexCoords (n+1)) : Prop :=
  ∃ i: Fin (n+1), x i=1∧∀ j < i, x j=0

theorem normalized_projective_nonzero {n:ℕ} {x: ComplexCoords (n+1)} (hx: ProjectiveNormalized x):x≠0 := by
  obtain ⟨i,hi,_⟩:=hx
  intro he
  rw [he] at hi
  exact zero_ne_one hi

/-- Every nonzero homogeneous vector has its normalized representative. -/
theorem normalized_projective_exists {n:ℕ} {x:ComplexCoords (n+1)} (hx:x≠0):
    ∃ a:ℂ,a≠0∧ProjectiveNormalized (a • x) := by
  classical
  let S:=Finset.univ.filter (fun i:Fin (n+1)=>x i≠0)
  have hS:S.Nonempty:=by
    by_contra! H
    apply hx
    funext i
    by_contra hi
    have hm : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    rw [H] at hm
    exact Finset.notMem_empty i hm
  let i:=S.min' hS
  have hi:x i≠0:=(Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨(x i)⁻¹,inv_ne_zero hi,⟨i,?_,?_⟩⟩
  · change (x i)⁻¹*x i=1
    exact inv_mul_cancel₀ hi
  · intro j hj
    have hj0:x j=0:=by
      by_contra hjn
      have hjS:j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjn⟩
      exact (not_le_of_gt hj) (Finset.min'_le S j hjS)
    change (x i)⁻¹*x j=0
    rw [hj0,mul_zero]

/-- Normalized representatives are unique within a scalar equivalence class. -/
theorem normalized_projective_unique {n:ℕ} {x y:ComplexCoords (n+1)}
    (hx:ProjectiveNormalized x) (hy:ProjectiveNormalized y) {a:ℂ} (ha:a≠0) (he:y=a • x):x=y := by
  obtain ⟨i,hi,hiz⟩:=hx
  obtain ⟨j,hj,hjz⟩:=hy
  have hji:i=j:=by
    rcases lt_trichotomy i j with hij|hij|hij
    · have h:=hjz i hij
      rw [he] at h
      change a*x i=0 at h
      rw [hi,mul_one] at h
      exact False.elim (ha h)
    · exact hij
    · have h:=hiz j hij
      rw [he] at hj
      change a*x j=1 at hj
      rw [h,mul_zero] at hj
      exact False.elim (zero_ne_one hj)
  subst j
  have ha1:a=1:=by
    rw [he] at hj
    change a*x i=1 at hj
    rwa [hi,mul_one] at hj
  rw [he,ha1,one_smul]

/-- Genuine projective closure of the affine locus, in the normalized model of projective space. -/
def actualProjectiveClosure {n:ℕ} (V: Set (ComplexCoords n)) : Set (ComplexCoords (n+1)) :=
  {z | ProjectiveNormalized z ∧ ∀ (m:ℕ) (H: CoordRing (n+1)),
    H.IsHomogeneous m  →  (∀ x∈V,MvPolynomial.eval (Fin.cons (α:=fun _=>ℂ) 1 x) H=0) → MvPolynomial.eval z H=0}

def projectiveSection {n d:ℕ} (V: Set (ComplexCoords n)) (C: Fin d → ComplexCoords (n+1)) :
    Set (ComplexCoords (n+1)) :=
  {z∈actualProjectiveClosure V | ∀ i: Fin d,∑ j: Fin (n+1),C i j*z j=0}

def sectionParameters {n d:ℕ} (C: Fin d → ComplexCoords (n+1)) : ComplexCoords (d*(n+1)) :=
  fun u=>C (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2

/-- Standard geometric degree upper bound: on a nonempty principal
Zariski-open set of coefficient matrices of complementary hyperplanes,
the actual projective section is finite with no more than B distinct
projective points. This is the generic-intersection degree convention. -/
def ProjectiveDegreeLE {n:ℕ} (V: Set (ComplexCoords n)) (d B:ℕ) : Prop :=
  ∃ H: CoordRing (d*(n+1)),H≠0∧
    ∀ C: Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0  → 
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B

def affineSectionParameters {n d:ℕ} (M: Fin d → RealCoords n) (y: ComplexCoords d) :
    Fin d → ComplexCoords (n+1) :=
  fun i=>Fin.cons (α:=fun _=>ℂ) (-y i) (realEmbed (M i))

theorem affine_projective_embedding_inj (n:ℕ):
    Function.Injective (fun x: ComplexCoords n=>Fin.cons (α:=fun _=>ℂ) (1:ℂ) x):=by
  intro x y h
  exact (Fin.cons_inj.mp h).2

theorem affine_embedding_projectiveClosure {n:ℕ} {V: Set (ComplexCoords n)} {x: ComplexCoords n} (hx:x∈V):
    Fin.cons (α:=fun _=>ℂ) (1:ℂ) x∈actualProjectiveClosure V := by
  refine ⟨⟨0,rfl,?_⟩,fun m H hH hzero=>hzero x hx⟩
  intro j hj
  exact False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)

theorem projective_degree_controls_generic_affine_sections {n d B:ℕ} {V: Set (ComplexCoords n)}
    (H: CoordRing (d*(n+1)))
    (hH:∀ C: Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0  → 
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M: Fin d → RealCoords n) (y: ComplexCoords d)
    (hy: MvPolynomial.eval (sectionParameters (affineSectionParameters M y)) H≠0):
    (V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧
      (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{y}
  let f:=fun x: ComplexCoords n=>Fin.cons (α:=fun _=>ℂ) (1:ℂ) x
  let S:=projectiveSection V (affineSectionParameters M y)
  have hs:f '' T⊆S:=by
    rintro z ⟨x,hx,rfl⟩
    refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
    intro i
    simp only [S,f,affineSectionParameters,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one]
    have H:=congrFun (show complexMatrixProjection M x=y from hx.2) i
    change (∑ j: Fin n,(M i j:ℂ)*x j)=y i at H
    change -y i + (∑ j: Fin n,(M i j:ℂ)*x j)=0
    rw [H];ring
  obtain ⟨hSf,hSc⟩:=hH (affineSectionParameters M y) hy
  have hf:=affine_projective_embedding_inj n
  have hTf: T.Finite:=(hSf.subset hs).of_finite_image hf.injOn
  exact ⟨hTf, (by rw [←Set.ncard_image_of_injective T hf];exact (Set.ncard_le_ncard hs hSf).trans hSc)⟩

theorem section_coeff_matrix_open {n d:ℕ} (H: CoordRing (d*(n+1))) (y: ComplexCoords d):
    IsOpen {M: Fin d → RealCoords n | MvPolynomial.eval (sectionParameters (affineSectionParameters M y)) H≠0} := by
  have hcont: Continuous (fun M: Fin d → RealCoords n=>sectionParameters (affineSectionParameters M y)):=by
    apply continuous_pi
    intro u
    let i: Fin d:=(finProdFinEquiv.symm u).1
    let j: Fin (n+1):=(finProdFinEquiv.symm u).2
    change Continuous (fun M: Fin d → RealCoords n=>Fin.cons (α:=fun _=>ℂ) (-y i) (realEmbed (M i)) j)
    cases j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp hcont) continuous_const

theorem section_coeff_y_open {n d:ℕ} (H: CoordRing (d*(n+1))) (M: Fin d → RealCoords n):
    IsOpen {y: RealCoords d | MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0} := by
  have hcont: Continuous (fun y: RealCoords d=>sectionParameters (affineSectionParameters M (realEmbed y))):=by
    apply continuous_pi
    intro u
    let i: Fin d:=(finProdFinEquiv.symm u).1
    let j: Fin (n+1):=(finProdFinEquiv.symm u).2
    change Continuous (fun y: RealCoords d=>Fin.cons (α:=fun _=>ℂ) (-(y i:ℂ)) (realEmbed (M i)) j)
    cases j using Fin.cases with
    | zero => exact (Complex.continuous_ofReal.comp (continuous_apply i)).neg
    | succ j => exact continuous_const
  exact isOpen_ne_fun ((MvPolynomial.continuous_eval H).comp hcont) continuous_const

theorem real_generic_section_exists {n d:ℕ} {H: CoordRing (d*(n+1))} (hH: H≠0):
    ∃ (M: Fin d → RealCoords n) (y: RealCoords d),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 := by
  obtain ⟨w,hw⟩:∃ w: RealCoords (d*(n+1)),MvPolynomial.eval (realEmbed w) H≠0:=by
    by_contra! h
    exact hH (complexPoly_eq_zero_of_real_eval H h)
  let M: Fin d → RealCoords n:=fun i j=>w (finProdFinEquiv (i,j.succ))
  let y: RealCoords d:=fun i=> -w (finProdFinEquiv (i,0))
  refine ⟨M,y,?_⟩
  have he:sectionParameters (affineSectionParameters M (realEmbed y))=realEmbed w:=by
    funext u
    obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
    simp only [sectionParameters,Equiv.symm_apply_apply,affineSectionParameters]
    cases j using Fin.cases with
    | zero => simp [y,realEmbed]
    | succ j => rfl
  rwa [he]

end
end R163.Actual

end

/-! ## R163.ActualProjectiveBridge -/

@[expose] public section

/-! Degree conversion from genuine generic complementary projective
sections. The actual separating equations retain degree B; a coarse
affine budget B^(2^n−1) then follows from independently established
finite systems. This is sufficient to prove the original polynomial
dependence of the ultimate energy estimates. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def twistedProjectionRows {n k:ℕ} (a:RealCoords n) (M:Fin k → RealCoords n)
    (c:RealCoords (k+1)) : Fin k → RealCoords n :=
  fun i j=>M i j-c i.succ/c 0*a j

theorem twistedProjectionRows_projection {n k:ℕ} (a:RealCoords n) (M:Fin k → RealCoords n)
    (c:RealCoords (k+1)):
    complexMatrixProjection (twistedProjectionRows a M c)=
      (hypersurfaceFiberLine c).comp (complexMatrixProjection (Fin.cons a M)) := by
  apply LinearMap.ext
  intro x;funext i
  change (∑ j:Fin n,((M i j-c i.succ/c 0*a j:ℝ):ℂ)*x j)=
    (∑ j:Fin n,(M i j:ℂ)*x j)-(c i.succ:ℂ)/(c 0:ℂ)*(∑ j:Fin n,(a j:ℂ)*x j)
  push_cast
  rw [Finset.mul_sum]
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _;ring

theorem actual_projective_extra_image_degree {n k B:ℕ} {V:Set (ComplexCoords n)}
    (H:CoordRing (k*(n+1)))
    (hH:∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M:Fin k → RealCoords n) (y0:RealCoords k)
    (hM:MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0)
    (a:RealCoords n) {p:CoordRing (k+1)} (hp:Prime p)
    (himage:(complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0}) :
    p.totalDegree≤B := by
  let c0:RealCoords (k+1):=Fin.cons (1:ℝ) (fun _:Fin k=>0)
  let F:=twistedProjectionRows a M
  have hF0:F c0=M:=by
    funext i j
    simp [F,c0,twistedProjectionRows]
  have hc0:c0 0≠0:=by simp [c0]
  have hF:ContinuousAt F c0:=by
    apply continuousAt_pi.mpr;intro i
    apply continuousAt_pi.mpr;intro j
    exact continuousAt_const.sub (((continuous_apply i.succ).continuousAt.div
      (continuous_apply 0).continuousAt hc0).mul continuousAt_const)
  let U: Set (Fin k → RealCoords n):={M'|MvPolynomial.eval (sectionParameters (affineSectionParameters M' (realEmbed y0))) H≠0}
  have hU:IsOpen U:=section_coeff_matrix_open H (realEmbed y0)
  have hpre:F⁻¹'U∈𝓝 c0:=hF (hU.mem_nhds (by rw [hF0];exact hM))
  obtain ⟨W,hWsub,hWopen,hcW⟩:=mem_nhds_iff.mp hpre
  obtain ⟨c,hcW',hc,htop⟩:=exists_real_linear_direction_in_open hp.ne_zero W hWopen ⟨c0,hcW⟩
  let N:=F c
  have hN:N∈U:=hWsub hcW'
  obtain ⟨G,hG,HG⟩:=actual_hypersurface_generic_fiber_open hp c hc htop
  let U':Set (RealCoords k):={y|MvPolynomial.eval (sectionParameters (affineSectionParameters N (realEmbed y))) H≠0}
  have hU':IsOpen U':=section_coeff_y_open H N
  have hU'ne:U'.Nonempty:=⟨y0,hN⟩
  obtain ⟨y,hyU,hyG⟩:∃ y∈U',MvPolynomial.eval (realEmbed y) G≠0:=by
    by_contra! H'
    exact hG (complexPoly_zero_of_real_open G U' hU' hU'ne H')
  obtain ⟨hS,hSc⟩:=HG (realEmbed y) hyG
  let π':=complexMatrixProjection (Fin.cons a M)
  let L:=hypersurfaceFiberLine c
  let S:={z | MvPolynomial.eval z p=0}∩L⁻¹'{realEmbed y}
  let R:=V∩(complexMatrixProjection N)⁻¹'{realEmbed y}
  have hproj:complexMatrixProjection N=L.comp π':=twistedProjectionRows_projection a M c
  have hRS:π' '' R=S:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨himage ▸ (show π' x∈π' '' V from ⟨x,hx.1,rfl⟩),?_⟩
      have Hx:complexMatrixProjection N x=realEmbed y:=hx.2
      rwa [hproj] at Hx
    · intro hz
      obtain ⟨x,hx,hxz⟩:=himage.symm ▸ hz.1
      refine ⟨x,⟨hx,?_⟩,hxz⟩
      change complexMatrixProjection N x=realEmbed y
      rw [hproj,LinearMap.comp_apply,hxz]
      exact hz.2
  obtain ⟨hR,hRc⟩:=projective_degree_controls_generic_affine_sections H hH N (realEmbed y) hyU
  have h:=Set.ncard_image_le (f:=π') hR
  rw [hRS,hSc] at h
  exact h.trans hRc

theorem actual_projective_lowDegree_separating {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B) {x:ComplexCoords n} (hx:x∉V):
    ∃ p:CoordRing n,p.totalDegree≤B∧p∈MvPolynomial.vanishingIdeal ℂ V∧MvPolynomial.eval x p≠0 := by
  obtain ⟨H,hH,hdeg⟩:=hB
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n k hV hd U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let T:=V∩(complexMatrixProjection M)⁻¹'{complexMatrixProjection M x}
  have hTf:T.Finite:=linearNormalization_finite_fibers g M hM hgint _
  have hxT:x∉T:=fun h=>hx h.1
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hTf hxT
  let W:Fin (k+1) → RealCoords n:=Fin.cons a M
  obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hM hgint a
  refine ⟨realLinearPullback W p,(realLinearPullback_degree W p).trans
    (actual_projective_extra_image_degree H hdeg M y0 hMU a hp himage),?_ ,?_⟩
  · intro y hy
    change MvPolynomial.eval y (realLinearPullback W p) = 0
    rw [realLinearPullback_eval]
    change complexMatrixProjection (Fin.cons a M) y∈{z | MvPolynomial.eval z p=0}
    rw [←himage]
    exact ⟨y,hy,rfl⟩
  · rw [realLinearPullback_eval]
    intro h
    have h' : complexMatrixProjection W x∈(complexMatrixProjection W) '' V := by
      change complexMatrixProjection (Fin.cons a M) x∈(complexMatrixProjection (Fin.cons a M)) '' V
      rw [himage]
      exact h
    obtain ⟨y,hy,he⟩ := h'
    have hyT : y∈T := ⟨hy,by
      have H := congrArg Fin.tail he
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    have H := congrFun he 0
    change (∑ j:Fin n,(a j:ℂ)*y j) = ∑ j:Fin n,(a j:ℂ)*x j at H
    exact ha y hyT H.symm

theorem actual_projective_lowDegree_equations {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B):
    ∃ (m:ℕ) (P:Fin m → CoordRing n),systemZeros P=V∧∀ i,(P i).totalDegree≤B := by
  classical
  let S := {p : CoordRing n | p.totalDegree≤B∧p∈MvPolynomial.vanishingIdeal ℂ V}
  let I := Ideal.span S
  have hIV : I≤MvPolynomial.vanishingIdeal ℂ V := Ideal.span_le.mpr (fun p hp=>hp.2)
  have hzero : MvPolynomial.zeroLocus ℂ I=V := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      obtain ⟨p,hp,hpV,hpx⟩ := actual_projective_lowDegree_separating hV hd hB hn
      exact hpx (hx p (Ideal.subset_span (show p∈S from ⟨hp,hpV⟩)))
    · intro x hx p hp
      exact hIV hp x hx
  obtain ⟨A,hAf,hA⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (R:=CoordRing n) (M:=CoordRing n) I)
  have hA' : (hAf.toFinset : Set (CoordRing n))⊆Submodule.span (CoordRing n) S := by
    rw [hAf.coe_toFinset]
    change A⊆(I : Set (CoordRing n))
    rw [←hA]
    exact Submodule.subset_span
  obtain ⟨F,hFS,hAF⟩ := Submodule.subset_span_finite_of_subset_span hA'
  have hspan : Ideal.span (F:Set (CoordRing n))=I := by
    apply le_antisymm
    · exact Ideal.span_mono hFS
    · change I≤Submodule.span (CoordRing n) ↑F
      rw [←hA,Submodule.span_le]
      rw [←hAf.coe_toFinset]
      exact hAF
  let P : Fin F.card → CoordRing n := fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,P,?_,fun i=>(hFS (F.equivFin.symm i).2).1⟩
  rw [←hzero,←hspan,complex_zeroLocus_span]
  ext x
  constructor
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2

end
end R163.Actual

end

/-! ## R163.ActualProjectiveMain -/

@[expose] public section

/-! Main theorem with the manuscript's genuine total projective degree
convention. The intermediate affine budget has polynomial inflation,
which is absorbed in the existential degree exponent. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def ProjectiveIrredBudget {n:ℕ} (k B:ℕ) (V:Set (ComplexCoords n)) : Prop :=
  IsIrreducibleAlgebraic V∧complexDimension V=(k:WithBot ℕ∞)∧1≤B∧ProjectiveDegreeLE V k B

/-- Finite irreducible algebraic cover of dimension at most k, whose
component degrees in the generic projective intersection convention
sum to at most B. The cover can consist of the irreducible components;
allowing redundant components only strengthens the conclusion. -/
def ProjectiveVarietyBudget {n:ℕ} (k B:ℕ) (V:Set (ComplexCoords n)) : Prop :=
  ∃ (m:ℕ) (part:Fin m → Set (ComplexCoords n)) (d b:Fin m → ℕ),
    V=⋃ i,part i ∧ (∀ i,d i≤k∧ProjectiveIrredBudget (d i) (b i) (part i))∧∑ i,b i≤B

theorem projectiveIrred_to_affine {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V):
    IrredBudget k (B^(2^n-1)) V := by
  obtain ⟨m,P,hPV,hP⟩:=actual_projective_lowDegree_equations hV.1 hV.2.1 hV.2.2.2
  refine ⟨hV.1,hV.2.1,Nat.one_le_pow _ _ (by have hb:=hV.2.2.1;omega),?_⟩
  rw [←hPV]
  exact equations_finite_section_degree P hV.2.2.1 hP

theorem projectiveVariety_to_affine {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V):
    VarietyBudget k (B^(2^n)) V := by
  obtain ⟨m,P,d,b,hV,hP,hB⟩:=hV
  let b' := fun i=>b i^(2^n-1)
  refine ⟨m,P,d,b',hV,fun i=>⟨(hP i).1,projectiveIrred_to_affine (hP i).2⟩,?_⟩
  have hm:m≤B:=by
    calc m=∑ _i:Fin m, (1:ℕ):=by simp
      _≤∑ i,b i:=Finset.sum_le_sum (fun i _=>(hP i).2.2.2.1)
      _≤B:=hB
  have hb:∀ i,b i≤B:=fun i=>(Finset.single_le_sum (fun j _=>Nat.zero_le (b j)) (Finset.mem_univ i)).trans hB
  calc
    ∑ i,b' i≤∑ _i:Fin m,B^(2^n-1):=Finset.sum_le_sum (fun i _=>Nat.pow_le_pow_left (hb i) _)
    _=m*B^(2^n-1):=by simp
    _≤B*B^(2^n-1):=Nat.mul_le_mul_right _ hm
    _=B^(2^n):=by rw [mul_comm,←pow_succ]; congr 1; have H:0<(2:ℕ)^n:=pow_pos (by decide) _;omega

/-- R163 Version 10 Theorem 1.1, first assertion, actual arbitrary complex
affine varieties in the generic projective degree convention, and all
finite real inputs with no real affine line in the locus. -/
theorem R163_V10_theorem_1_1_eps (n k:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ B:ℕ,1≤B→∀ V:Set (ComplexCoords n),ProjectiveVarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(R163.PolyWall.exponent k+ε) := by
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional n k ε hε
  refine ⟨C,((2:ℕ)^n:ℝ)*L,hC,mul_nonneg (by positivity) hL,?_⟩
  intro B hB V hV hl A hA
  have h:=H (B^(2^n)) (Nat.one_le_pow _ _ (by omega)) V (projectiveVariety_to_affine hV) hl A hA
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity : (0:ℝ)≤B)] at h
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

/-- R163 Version 10 Theorem 1.1, second assertion, identical dimension
exponent with a logarithmic factor and constants depending only on n,k,B. -/
theorem R163_V10_theorem_1_1_log (n k B:ℕ) (hk:3≤k) (hB:1≤B):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ V:Set (ComplexCoords n),ProjectiveVarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
          (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent k)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional n k (B^(2^n)) hk (Nat.one_le_pow _ _ (by omega))
  exact ⟨C,L,hC,hL,fun V hV hl A hA=> H V (projectiveVariety_to_affine hV) hl A hA⟩

end
end R163.Actual

end

/-! ## R163.ActualQuadraticApplications -/

@[expose] public section

/-! Actual spherical and elliptic-paraboloid consequences of the main
energy theorem, without imposing the dimension/degree bound as a
hypothesis on these concrete sets. A polynomial-in-dimension fixed
budget suffices for the original uniform-in-A applications. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem affine_univ_budget (n:ℕ):IrredBudget n 1 (univ:Set (ComplexCoords n)) := by
  refine ⟨⟨?_,?_⟩,?_,le_rfl,?_⟩
  · rw [show IsAlgebraic (univ:Set (ComplexCoords n)) ↔ (univ:Set (ComplexCoords n))=MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ univ) from Iff.rfl,
      actual_vanishingIdeal_univ,MvPolynomial.zeroLocus_bot]
    rfl
  · rw [actual_vanishingIdeal_univ]
    exact (by infer_instance)
  · change ringKrullDim (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n)))=_
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
  · intro L z hf
    apply (Set.ncard_le_one hf).mpr
    intro x hx y hy
    by_contra hne
    let f (t:ℂ):ComplexCoords n:=x+t • (y-x)
    have hfi:Function.Injective f:=by
      intro a b hab
      have H:a • (y-x)=b • (y-x):=add_left_cancel hab
      exact smul_left_injective ℂ (by simpa [sub_eq_zero,eq_comm] using hne) H
    have hfSub:f '' (univ:Set ℂ)⊆(univ:Set (ComplexCoords n))∩L⁻¹'{z}:=by
      rintro _ ⟨r,_,rfl⟩
      refine ⟨mem_univ _,?_⟩
      change L (f r)=z
      have hx':L x=z:=hx.2
      have hy':L y=z:=hy.2
      simp [f,map_add,map_smul,map_sub,hx',hy']
    exact ((Set.infinite_univ.image hfi.injOn).mono hfSub) hf

theorem real_identity_projection (n:ℕ):
    realMatrixProjection (fun i j:Fin n=>if j=i then 1 else 0)=LinearMap.id := by
  apply LinearMap.ext
  intro x;funext i
  change (∑ j:Fin n,(if j=i then (1:ℝ) else 0)*x j)=x i
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  · simp

/-- General actual fixed-degree hypersurface budget for real polynomial q,
as an immediate geometric application of the previously proved pure wall
degree receiver starting at the full affine space. -/
theorem real_polynomial_hypersurface_budget {n D:ℕ} (q:MvPolynomial (Fin (n+1)) ℝ)
    (hq:q≠0) (hD:1≤D) (hqD:q.totalDegree≤D):
    ∃ V:Set (ComplexCoords (n+1)),VarietyBudget n (D^(4^(n+1)-1)) V∧
      realPart V={x | MvPolynomial.eval x q=0} := by
  let M:Fin (n+1) → RealCoords (n+1):=fun i j=>if j=i then 1 else 0
  let V0:Set (ComplexCoords (n+1)):=univ
  let g:=Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ V0)
  have hgi:Function.Injective g:=((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ _)).1
  have hgin:g.IsIntegral:=isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _)
  have hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)):=by
    intro i
    rw [show realLinearForm (M i)=MvPolynomial.X i from realLinearForm_basis i]
    rfl
  let V:=actualWall V0 (complexMatrixProjection M) q
  refine ⟨V,?_,?_⟩
  · simpa only [one_mul] using (actual_wall_coarse_budget (affine_univ_budget (n+1)) (by omega) hD g M hgi hgin hg q hq hqD)
  · change realPart (actualWall V0 (complexMatrixProjection M) q)=_
    rw [actualWall_realPart (realMatrixProjection M).toContinuousLinearMap _ (matrixProjection_real_compatible M) q]
    ext x
    change realEmbed x∈V0 ∧ MvPolynomial.eval (realMatrixProjection M x) q=0 ↔ MvPolynomial.eval x q=0
    rw [real_identity_projection]
    simp [V0]

def unitSpherePoly (n:ℕ):MvPolynomial (Fin n) ℝ :=
  (∑ i:Fin n,MvPolynomial.X i ^ 2)-1

theorem unitSpherePoly_ne_zero (n:ℕ):unitSpherePoly n≠0 := by
  intro h
  have H:=congrArg (MvPolynomial.eval (fun _:Fin n=>(0:ℝ))) h
  simp [unitSpherePoly] at H

theorem unitSpherePoly_degree_le (n:ℕ):(unitSpherePoly n).totalDegree≤2 := by
  unfold unitSpherePoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact totalDegree_finsetSum_le (fun i _=>(totalDegree_pow _ _).trans (by simp))
  · simp

theorem unitSpherePoly_real (n:ℕ):{x | MvPolynomial.eval x (unitSpherePoly n)=0}=unitSphere n := by
  ext x
  simp [unitSpherePoly,unitSphere,sub_eq_zero]

def ellipticParaboloidPoly (n:ℕ):MvPolynomial (Fin (n+1)) ℝ :=
  MvPolynomial.X (Fin.last n)-(∑ i:Fin n,MvPolynomial.X i.castSucc ^ 2)

theorem ellipticParaboloidPoly_ne_zero (n:ℕ):ellipticParaboloidPoly n≠0 := by
  classical
  intro h
  let x:Fin (n+1) → ℝ:=fun j=>if j=Fin.last n then 1 else 0
  have H:=congrArg (MvPolynomial.eval x) h
  have hx:∀ i:Fin n,x i.castSucc=0:=by
    intro i
    simp [x,Fin.castSucc_ne_last]
  simp [ellipticParaboloidPoly,x,hx,Fin.castSucc_ne_last] at H

theorem ellipticParaboloidPoly_degree_le (n:ℕ):(ellipticParaboloidPoly n).totalDegree≤2 := by
  unfold ellipticParaboloidPoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · simp
  · exact totalDegree_finsetSum_le (fun i _=>(totalDegree_pow _ _).trans (by simp))

theorem ellipticParaboloidPoly_real (n:ℕ):{x | MvPolynomial.eval x (ellipticParaboloidPoly n)=0}=ellipticParaboloid n := by
  ext x
  simp [ellipticParaboloidPoly,ellipticParaboloid,sub_eq_zero]

theorem actual_unitSphere_energy_eps (n:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C>0,∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n+ε) := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (unitSpherePoly (n+1)) (unitSpherePoly_ne_zero _) (by decide:1≤2) (unitSpherePoly_degree_le _)
  rw [unitSpherePoly_real] at hS
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional (n+1) n ε hε
  let B:ℕ:=2^(4^(n+1)-1)
  refine ⟨C*(B:ℝ)^L,by positivity,?_⟩
  intro A hA
  exact H B (Nat.one_le_pow _ _ (by decide)) V hV (hS.symm ▸ unitSphere_no_real_line _) A (hS.symm ▸ hA)

theorem actual_unitSphere_energy_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
        (addEnergy A:ℝ)≤C*(A.card:ℝ)^R163.PolyWall.exponent n*(Real.log (2+A.card))^L := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (unitSpherePoly (n+1)) (unitSpherePoly_ne_zero _) (by decide:1≤2) (unitSpherePoly_degree_le _)
  rw [unitSpherePoly_real] at hS
  let B:ℕ:=2^(4^(n+1)-1)
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional (n+1) n B hn (Nat.one_le_pow _ _ (by decide))
  exact ⟨C,L,hC,hL,fun A hA=>H V hV (hS.symm ▸ unitSphere_no_real_line _) A (hS.symm ▸ hA)⟩

theorem actual_ellipticParaboloid_energy_eps (n:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C>0,∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n+ε) := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (ellipticParaboloidPoly n) (ellipticParaboloidPoly_ne_zero _) (by decide:1≤2) (ellipticParaboloidPoly_degree_le _)
  rw [ellipticParaboloidPoly_real] at hS
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_epsilon_unconditional (n+1) n ε hε
  let B:ℕ:=2^(4^(n+1)-1)
  refine ⟨C*(B:ℝ)^L,by positivity,?_⟩
  intro A hA
  exact H B (Nat.one_le_pow _ _ (by decide)) V hV (hS.symm ▸ ellipticParaboloid_no_real_line _) A (hS.symm ▸ hA)

theorem actual_ellipticParaboloid_energy_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
        (addEnergy A:ℝ)≤C*(A.card:ℝ)^R163.PolyWall.exponent n*(Real.log (2+A.card))^L := by
  obtain ⟨V,hV,hS⟩:=real_polynomial_hypersurface_budget (ellipticParaboloidPoly n) (ellipticParaboloidPoly_ne_zero _) (by decide:1≤2) (ellipticParaboloidPoly_degree_le _)
  rw [ellipticParaboloidPoly_real] at hS
  let B:ℕ:=2^(4^(n+1)-1)
  obtain ⟨C,L,hC,hL,H⟩:=actual_energy_log_unconditional (n+1) n B hn (Nat.one_le_pow _ _ (by decide))
  exact ⟨C,L,hC,hL,fun A hA=>H V hV (hS.symm ▸ ellipticParaboloid_no_real_line _) A (hS.symm ▸ hA)⟩

end
end R163.Actual

end

/-! ## R163.ActualExactProjectiveProjection -/

@[expose] public section

/-! Exact B-cardinality real normalization from the genuine projective
degree bound. The generic-section parameter gate used in the original
low-degree separator argument also applies to every finite fiber of a
single selected normalization, using one real row separating that fiber.
-/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem real_row_injective_on_finite {n:ℕ} {T:Set (ComplexCoords n)} (hT:T.Finite):
    ∃ a:RealCoords n,Set.InjOn (fun z:ComplexCoords n=>∑ i:Fin n,(a i:ℂ)*z i) T := by
  let P: Set (ComplexCoords n×ComplexCoords n):=(T×ˢT)∩{p|p.1≠p.2}
  let D:= (fun p:ComplexCoords n×ComplexCoords n=>p.1-p.2) '' P
  have hP:P.Finite:=(hT.prod hT).subset inter_subset_left
  have hD:D.Finite:=hP.image _
  have h0:(0:ComplexCoords n)∉D:=by
    rintro ⟨p,hp,he⟩
    exact hp.2 (sub_eq_zero.mp he)
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hD h0
  refine ⟨a,?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hm:x-y∈D:=⟨(x,y),⟨⟨hx,hy⟩,hne⟩,rfl⟩
  have H:=ha (x-y) hm
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hxy,sub_self] at H
  exact H rfl

theorem linePoly_degree_le {n:ℕ} (a v:ComplexCoords n) (p:CoordRing n):
    (linePoly a v p).natDegree≤p.totalDegree := by
  classical
  let F:=MvPolynomial.eval₂Hom Polynomial.C (fun i:Fin n=>Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i))
  change (F p).natDegree≤_
  have he:F p=∑ m∈p.support,F (MvPolynomial.monomial m (p.coeff m)):=by rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
  apply (Polynomial.natDegree_mul_le).trans
  rw [Polynomial.natDegree_C,zero_add]
  apply (Polynomial.natDegree_prod_le _ _).trans
  have hsum:∑ i:Fin n,((Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i))^m i).natDegree≤∑ i,m i:=by
    apply Finset.sum_le_sum
    intro i _
    have hi:(Polynomial.C (a i)+Polynomial.X*Polynomial.C (v i)).natDegree≤1:=by
      apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    rw [Polynomial.natDegree_pow]
    simpa using Nat.mul_le_mul_left (m i) hi
  apply hsum.trans
  have hh:m.sum (fun _ e=>e)=∑ i,m i:=Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←hh]
  exact MvPolynomial.le_totalDegree hm
  exact fun _=>pow_zero _

/-- An actual normalization satisfying one genuine generic projective
section gate has every complex affine fiber of cardinality at most B. -/
theorem exact_projective_normalization_fiber {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (H:CoordRing (k*(n+1)))
    (hH:∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M:Fin k → RealCoords n) (y0:RealCoords k)
    (hM:MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0)
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V))
    (hi:g.IsIntegral) (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (y:ComplexCoords k):
    (V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧
      (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{y}
  have hT:T.Finite:=linearNormalization_finite_fibers g M hg hi y
  obtain ⟨a,ha⟩:=real_row_injective_on_finite hT
  obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hg hi a
  have hB:=actual_projective_extra_image_degree H hH M y0 hM a hp himage
  let f:=fun x:ComplexCoords n=>∑ i:Fin n,(a i:ℂ)*x i
  let A:ComplexCoords (k+1):=Fin.cons 0 y
  let v:ComplexCoords (k+1):=Fin.cons 1 (fun _:Fin k=>0)
  let Q:=linePoly A v p
  let S: Set ℂ:={t | Q.IsRoot t}
  let π':=complexMatrixProjection (Fin.cons a M)
  have hline:∀ t:ℂ,A+t • v=Fin.cons t y:=by
    intro t
    funext i
    cases i using Fin.cases <;> simp [A,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hf: f '' T=S:=by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      change Q.eval (f x)=0
      rw [show Q=linePoly A v p from rfl,linePoly_eval,hline]
      have Hx:Fin.cons (f x) y=π' x:=by
        funext i
        cases i using Fin.cases with
        | zero=>rfl
        | succ i=>exact (congrFun (show complexMatrixProjection M x=y from hx.2) i).symm
      rw [Hx]
      change π' x∈{z | MvPolynomial.eval z p=0}
      rw [←himage]
      exact ⟨x,hx.1,rfl⟩
    · intro ht
      have Ht:Q.eval t=0:=ht
      rw [show Q=linePoly A v p from rfl,linePoly_eval,hline] at Ht
      have Ht':Fin.cons t y ∈ π' '' V:=himage.symm ▸ Ht
      obtain ⟨x,hx,hxt⟩:=Ht'
      refine ⟨x,⟨hx,?_⟩,congrFun hxt 0⟩
      have Ht'' := congrArg Fin.tail hxt
      rw [extraProjection_tail] at Ht''
      exact Ht''
  have hSf:S.Finite:=hf ▸ hT.image f
  have hQ:Q≠0:=by
    intro hQ
    have he:S=univ:=by ext t; simp [S,hQ,Polynomial.IsRoot]
    exact Set.infinite_univ (he ▸ hSf)
  have hSt:S.ncard≤p.totalDegree:=(polynomial_root_ncard_le hQ).trans (linePoly_degree_le A v p)
  have hncard:T.ncard=S.ncard:=by rw [←hf,Set.InjOn.ncard_image ha]
  exact ⟨hT,hncard ▸ hSt.trans hB⟩

/-- Literal source normalization statement: actual real linear projection
onto C^k, all complex fibers finite with at most B distinct points. -/
theorem actual_projective_exact_projection {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V):
    ∃ (M:Fin k → RealCoords n), (complexMatrixProjection M) '' V=univ∧
      ∀ y:ComplexCoords k,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧
        (V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B := by
  obtain ⟨H,hH,hdeg⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n k hV.1 hV.2.1 U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  refine ⟨M,?_,fun y=>exact_projective_normalization_fiber hV.1 hV.2.1 H hdeg M y0 hMU g hgint hM y⟩
  rw [integral_linear_image_eq_kernelZeroLocus hV.1.1 g M hM hgint,
    (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
  rfl

end
end R163.Actual

end

/-! ## R163.ActualQuadraticProjectiveDegree -/

@[expose] public section

/-! Direct generic projective degree upper bound two for an actual
quadric. A complementary section is parameterized by the two free
homogeneous coordinates using the adjugate of a generically nonsingular
minor. One nonzero polynomial gate excludes the point at infinity in
this parameterization and ensures a nonzero quadratic in the ratio. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Matrix
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def sectionMinor {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Matrix (Fin n) (Fin n) R :=
  fun i j=>C i j.succ.succ

def sectionFreeFirst {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Fin n → R:=fun i=>C i 0

def sectionFreeSecond {R:Type*} {n:ℕ} (C:Fin n → Fin (n+2) → R):Fin n → R:=fun i=>C i (Fin.succ 0)

def sectionKernelVector {R:Type*} [CommRing R] {n:ℕ}
    (C:Fin n → Fin (n+2) → R) (s t:R):Fin (n+2) → R :=
  Fin.cons ((sectionMinor C).det*s)
    (Fin.cons ((sectionMinor C).det*t)
      (-((sectionMinor C).adjugate *ᵥ (s • sectionFreeFirst C+t • sectionFreeSecond C))))

theorem sectionKernelVector_linear {n:ℕ} (C:Fin n → ComplexCoords (n+2)) (s t:ℂ):
    sectionKernelVector C s t=s • sectionKernelVector C 1 0+t • sectionKernelVector C 0 1 := by
  funext i
  cases i using Fin.cases with
  | zero=>simp [sectionKernelVector,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_comm]
  | succ i=>
    cases i using Fin.cases with
    | zero=>simp [sectionKernelVector,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_comm]
    | succ i=>
      simp only [sectionKernelVector,Fin.cons_succ,one_smul,zero_smul,add_zero,zero_add,
        Matrix.mulVec_add,Matrix.mulVec_smul,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring

theorem actual_section_kernel_relation {n:ℕ} (C:Fin n → ComplexCoords (n+2))
    (z:ComplexCoords (n+2)) (hz:∀ i:Fin n,∑ j:Fin (n+2),C i j*z j=0):
    (sectionMinor C).det • z=sectionKernelVector C (z 0) (z (Fin.succ 0)) := by
  let A:=sectionMinor C
  let w:ComplexCoords n:=fun i=>z i.succ.succ
  have hw:A *ᵥ w=-(z 0 • sectionFreeFirst C+z (Fin.succ 0) • sectionFreeSecond C):=by
    funext i
    have H:=hz i
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at H
    change ∑ j:Fin n,C i j.succ.succ*z j.succ.succ=-(z 0*C i 0+z (Fin.succ 0)*C i (Fin.succ 0))
    linear_combination H
  have he:A.adjugate *ᵥ (A *ᵥ w)= A.det • w:=by
    rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_one_eq_diagonal]
    simp
  rw [hw] at he
  have he' : -(A.adjugate *ᵥ (z 0 • sectionFreeFirst C+z (Fin.succ 0) • sectionFreeSecond C))=A.det • w:=by
    rwa [Matrix.mulVec_neg] at he
  funext i
  cases i using Fin.cases with
  | zero=>rfl
  | succ i=>
    cases i using Fin.cases with
    | zero=>rfl
    | succ i=>exact (congrFun he' i).symm

def actualQuadForm {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):ℂ :=
  ∑ i:Fin n,∑ j:Fin n,Q i j*z i*z j

def actualQuadPoly {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):CoordRing n :=
  ∑ i:Fin n,∑ j:Fin n,MvPolynomial.C (Q i j)*MvPolynomial.X i*MvPolynomial.X j

theorem actualQuadPoly_eval {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):
    MvPolynomial.eval z (actualQuadPoly Q)=actualQuadForm Q z:=by
  simp [actualQuadForm,actualQuadPoly]

theorem actualQuadPoly_homogeneous {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):
    (actualQuadPoly Q).IsHomogeneous 2 := by
  unfold actualQuadPoly
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  exact ((MvPolynomial.isHomogeneous_C (Fin n) (Q i j)).mul (MvPolynomial.isHomogeneous_X ℂ i)).mul (MvPolynomial.isHomogeneous_X ℂ j)

theorem actualQuadPoly_degree {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ):
    (actualQuadPoly Q).totalDegree≤2:=by
  unfold actualQuadPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X]
  have H: (MvPolynomial.C (Q i j)*MvPolynomial.X i).totalDegree≤1:=by
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  omega

theorem actualQuadForm_smul {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (a:ℂ) (z:ComplexCoords n):
    actualQuadForm Q (a • z)=a^2*actualQuadForm Q z:=by
  unfold actualQuadForm
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;ring

theorem actualQuadForm_parallelogram {n:ℕ} (Q:Matrix (Fin n) (Fin n) ℂ) (u v:ComplexCoords n):
    actualQuadForm Q (u+v)+actualQuadForm Q (u-v)-2*actualQuadForm Q u=2*actualQuadForm Q v:=by
  unfold actualQuadForm
  simp only [Pi.add_apply,Pi.sub_apply,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _;ring

/-- The actual projective section has at most two points whenever the
determinant and the quadratic on the second kernel vector are nonzero. -/
theorem actual_projective_quad_section {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0) (C:Fin n → ComplexCoords (n+2))
    (hdet:(sectionMinor C).det≠0) (hv:actualQuadForm Q (sectionKernelVector C 0 1)≠0):
    (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤2 := by
  let S:=projectiveSection V C
  let a:=sectionKernelVector C 1 0
  let b:=sectionKernelVector C 0 1
  let d:ℂ:=(sectionMinor C).det
  have hd:d≠0:=hdet
  let P:=linePoly a b (actualQuadPoly Q)
  have hP:P≠0:=by
    intro he
    have h (t:ℂ):actualQuadForm Q (a+t • b)=0:=by
      have H:=congrArg (Polynomial.eval t) he
      rwa [Polynomial.eval_zero,show P=linePoly a b (actualQuadPoly Q) from rfl,linePoly_eval,actualQuadPoly_eval] at H
    have h0:actualQuadForm Q a=0:=by simpa using h 0
    have h1:actualQuadForm Q (a+b)=0:=by simpa using h 1
    have hm1:actualQuadForm Q (a-b)=0:=by simpa [sub_eq_add_neg] using h (-1)
    have H:=actualQuadForm_parallelogram Q a b
    rw [h0,h1,hm1] at H
    apply hv
    change actualQuadForm Q b=0
    linear_combination -H/2
  have hfor (z:ComplexCoords (n+2)) (hz:z∈S):
      d • z=z 0 • a+z (Fin.succ 0) • b ∧ actualQuadForm Q z=0 := by
    have h1:=actual_section_kernel_relation C z hz.2
    rw [sectionKernelVector_linear] at h1
    refine ⟨h1,?_⟩
    rw [←actualQuadPoly_eval]
    exact hz.1.2 2 (actualQuadPoly Q) (actualQuadPoly_homogeneous Q) (fun x hx=>by rw [actualQuadPoly_eval];exact hV x hx)
  have hfirst : ∀ (z:ComplexCoords (n+2)), z∈S → ¬ (z (0:Fin (n+2)) = (0:ℂ)) := by
    intro z hz
    by_contra! hz0
    have H := (hfor z hz).1
    have hQ := (hfor z hz).2
    rw [hz0,zero_smul,zero_add] at H
    have hv0 : z (Fin.succ 0)=0 := by
      have h:=congrArg (actualQuadForm Q) H
      rw [actualQuadForm_smul,actualQuadForm_smul,hQ,mul_zero] at h
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_right hv)
    have hz' : d • z=0 := by rw [hv0,zero_smul] at H; exact H
    exact (normalized_projective_nonzero hz.1.1) ((smul_eq_zero.mp hz').resolve_left hd)
  let f := fun z:ComplexCoords (n+2)=>z (Fin.succ 0)/z 0
  have hratio (z:ComplexCoords (n+2)) (hz:z∈S):
      d • z=z 0 • (a+f z • b):=by
    rw [(hfor z hz).1,smul_add,smul_smul]
    congr 1
    have h0:=hfirst z hz
    simp [f,div_eq_mul_inv,h0,mul_assoc,mul_comm,mul_left_comm]
  have hf: Set.InjOn f S := by
    intro x hx y hy he
    have hx0:=hfirst x hx
    have hy0:=hfirst y hy
    have Hx:=hratio x hx
    have Hy:=hratio y hy
    rw [←he] at Hy
    have Hx' : x=(x 0/d) • (a+f x • b):=by
      have H:=congrArg (fun w:ComplexCoords (n+2)=>d⁻¹ • w) Hx
      simp only [smul_smul,inv_mul_cancel₀ hd,one_smul] at H
      simpa [div_eq_mul_inv,mul_comm] using H
    have Hy' : y=(y 0/d) • (a+f x • b):=by
      have H:=congrArg (fun w:ComplexCoords (n+2)=>d⁻¹ • w) Hy
      simp only [smul_smul,inv_mul_cancel₀ hd,one_smul] at H
      simpa [div_eq_mul_inv,mul_comm] using H
    apply normalized_projective_unique hx.1.1 hy.1.1 (div_ne_zero hy0 hx0)
    calc
      y=(y 0/d) • (a+f x • b):=Hy'
      _=((y 0/x 0)*(x 0/d)) • (a+f x • b):=by
        congr 1
        field_simp
      _=(y 0/x 0) • ((x 0/d) • (a+f x • b)):=by rw [smul_smul]
      _=(y 0/x 0) • x:=congrArg (fun w:ComplexCoords (n+2)=>(y 0/x 0) • w) Hx'.symm
  have hs:f '' S⊆{t | P.IsRoot t}:=by
    rintro t ⟨z,hz,rfl⟩
    change P.eval (f z)=0
    rw [show P=linePoly a b (actualQuadPoly Q) from rfl,linePoly_eval,actualQuadPoly_eval]
    have H:=congrArg (actualQuadForm Q) (hratio z hz)
    rw [actualQuadForm_smul,actualQuadForm_smul,(hfor z hz).2,mul_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ (hfirst z hz))
  have hfin:=Polynomial.finite_setOf_isRoot hP
  have hSf:S.Finite:=(hfin.subset hs).of_finite_image hf
  refine ⟨hSf,?_⟩
  rw [←Set.InjOn.ncard_image hf]
  exact (Set.ncard_le_ncard hs hfin).trans ((polynomial_root_ncard_le hP).trans ((linePoly_degree_le a b _).trans (actualQuadPoly_degree Q)))

theorem sectionKernelVector_map {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S)
    {n:ℕ} (C:Fin n → Fin (n+2) → R) (s t:R):
    (fun j=>f (sectionKernelVector C s t j))=
      sectionKernelVector (fun i j=>f (C i j)) (f s) (f t) := by
  have hA:f.mapMatrix (sectionMinor C)=sectionMinor (fun i j=>f (C i j)):=rfl
  have hdet:=f.map_det (sectionMinor C)
  rw [hA] at hdet
  have hadj:=f.map_adjugate (sectionMinor C)
  rw [hA] at hadj
  funext j
  cases j using Fin.cases with
  | zero=>simp only [sectionKernelVector,Fin.cons_zero,map_mul,hdet]
  | succ j=>
    cases j using Fin.cases with
    | zero=>simp only [sectionKernelVector,Fin.cons_succ,Fin.cons_zero,map_mul,hdet]
    | succ j=>
      simp only [sectionKernelVector,Fin.cons_succ,Pi.neg_apply,map_neg,Matrix.mulVec,dotProduct,
        map_sum,map_mul,Pi.add_apply,map_add,Pi.smul_apply,smul_eq_mul,sectionFreeFirst,sectionFreeSecond]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [show f ((sectionMinor C).adjugate j i)=(sectionMinor (fun i j=>f (C i j))).adjugate j i from
        congrFun (congrFun hadj j) i]

def symbolicSection (n:ℕ):Fin n → Fin (n+2) → CoordRing (n*(n+2)) :=
  fun i j=>MvPolynomial.X (finProdFinEquiv (i,j))

theorem symbolicSection_eval {n:ℕ} (C:Fin n → ComplexCoords (n+2)) (i:Fin n) (j:Fin (n+2)):
    MvPolynomial.eval (sectionParameters C) (symbolicSection n i j)=C i j:=by
  simp [symbolicSection,sectionParameters]

def quadraticSectionGate {n:ℕ} (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ):CoordRing (n*(n+2)) :=
  let P:=symbolicSection n
  let b:=sectionKernelVector P 0 1
  (sectionMinor P).det*(∑ i:Fin (n+2),∑ j:Fin (n+2),MvPolynomial.C (Q i j)*b i*b j)

theorem quadraticSectionGate_eval {n:ℕ} (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (C:Fin n → ComplexCoords (n+2)):
    MvPolynomial.eval (sectionParameters C) (quadraticSectionGate Q)=
      (sectionMinor C).det*actualQuadForm Q (sectionKernelVector C 0 1) := by
  let f:=MvPolynomial.eval (sectionParameters C)
  have hA:f.mapMatrix (sectionMinor (symbolicSection n))=sectionMinor C:=by
    ext i j
    exact symbolicSection_eval C i j.succ.succ
  have hdet:=f.map_det (sectionMinor (symbolicSection n))
  rw [hA] at hdet
  have hK:=sectionKernelVector_map f (symbolicSection n) 0 1
  simp only [show (fun i j=>f (symbolicSection n i j)) = C from by funext i j;exact symbolicSection_eval C i j,map_zero,map_one] at hK
  unfold quadraticSectionGate actualQuadForm
  change f ((sectionMinor (symbolicSection n)).det*(∑ i:Fin (n+2),∑ j:Fin (n+2),
    MvPolynomial.C (Q i j)*sectionKernelVector (symbolicSection n) 0 1 i*sectionKernelVector (symbolicSection n) 0 1 j))=_
  simp only [map_mul,map_sum,hdet]
  simp only [f,MvPolynomial.eval_C,congrFun hK]

theorem projective_degree_quadric_le_two {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0)
    (hex:∃ C:Fin n → ComplexCoords (n+2),(sectionMinor C).det≠0∧
       actualQuadForm Q (sectionKernelVector C 0 1)≠0):
    ProjectiveDegreeLE V n 2 := by
  refine ⟨quadraticSectionGate Q,?_,?_⟩
  · obtain ⟨C,hdet,hv⟩:=hex
    intro he
    have H:=quadraticSectionGate_eval Q C
    rw [he,map_zero] at H
    exact mul_ne_zero hdet hv H.symm
  · intro C hC
    rw [quadraticSectionGate_eval] at hC
    exact actual_projective_quad_section Q hV C (left_ne_zero_of_mul hC) (right_ne_zero_of_mul hC)

/-- The simple free-coordinate witness works whenever the second
homogeneous diagonal coefficient is nonzero. -/
theorem projective_degree_quadric_le_two_diag {n:ℕ} {V:Set (ComplexCoords (n+1))}
    (Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    (hV:∀ x∈V,actualQuadForm Q (Fin.cons (1:ℂ) x)=0)
    (hq:Q (Fin.succ 0) (Fin.succ 0)≠0):
    ProjectiveDegreeLE V n 2 := by
  apply projective_degree_quadric_le_two Q hV
  let C:Fin n → ComplexCoords (n+2):=fun i=>Fin.cons 0 (Fin.cons 0 (fun j:Fin n=>if i=j then 1 else 0))
  have hA:sectionMinor C=1:=by ext i j; rfl
  have hb:sectionKernelVector C 0 1=Pi.single (Fin.succ (0:Fin (n+1))) 1:=by
    have h0:sectionFreeFirst C=0:=rfl
    have h1:sectionFreeSecond C=0:=rfl
    funext j
    cases j using Fin.cases with
    | zero=>simp [sectionKernelVector,hA,Pi.single_apply]
    | succ j=>
      cases j using Fin.cases with
      | zero=>simp [sectionKernelVector,hA,Pi.single_apply]
      | succ j=>
        have hne:j.succ.succ≠(Fin.succ (0:Fin (n+1))):=by
          intro h
          have H:=congrArg Fin.val h
          simp at H
        have hne1:j.succ.succ≠(1:Fin (n+2)):=hne
        simp [sectionKernelVector,hA,h0,h1,Pi.single_apply,hne1]
  refine ⟨C,by rw [hA,Matrix.det_one];exact one_ne_zero,?_⟩
  rw [hb]
  simpa [actualQuadForm,Pi.single_apply,mul_ite,ite_mul] using hq


theorem actualQuadForm_diagonal {n:ℕ} (d:Fin n → ℂ) (z:ComplexCoords n):
    actualQuadForm (Matrix.diagonal d) z=∑ i:Fin n,d i*(z i)^2 := by
  unfold actualQuadForm
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · simp [pow_two,mul_assoc]
  · intro j _ hj
    simp [Matrix.diagonal_apply,Ne.symm hj]
  · simp

theorem actualQuadForm_add {n:ℕ} (Q R:Matrix (Fin n) (Fin n) ℂ) (z:ComplexCoords n):
    actualQuadForm (Q+R) z=actualQuadForm Q z+actualQuadForm R z:=by
  unfold actualQuadForm
  simp [add_mul,Finset.sum_add_distrib]

theorem actualQuadForm_single {n:ℕ} (i j:Fin n) (z:ComplexCoords n):
    actualQuadForm (fun u v=>if u=i then (if v=j then 1 else 0) else 0) z=z i*z j:=by
  unfold actualQuadForm
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb;simp [hb]
    · simp
  · intro a _ ha;simp [ha]
  · simp

/-- Actual affine complex unit sphere. -/
def complexUnitSphere (n:ℕ):Set (ComplexCoords n):={z | ∑ i:Fin n,(z i)^2=1}

theorem unitSphere_projective_degree_le_two (n:ℕ):
    ProjectiveDegreeLE (complexUnitSphere (n+1)) n 2 := by
  let d:Fin (n+2) → ℂ:=Fin.cons (-1) (fun _:Fin (n+1)=>1)
  let Q:Matrix (Fin (n+2)) (Fin (n+2)) ℂ:=Matrix.diagonal d
  apply projective_degree_quadric_le_two_diag Q
  · intro x hx
    rw [show Q=Matrix.diagonal d from rfl,actualQuadForm_diagonal,Fin.sum_univ_succ]
    change (∑ i:Fin (n+1),(x i)^2)=1 at hx
    simp [d,hx]
  · simp [Q,d]

/-- Actual complex elliptic paraboloid (last affine coordinate is the
sum of squares of the previous coordinates). -/
def complexEllipticParaboloid (n:ℕ):Set (ComplexCoords (n+1)):=
  {z | z (Fin.last n)=∑ i:Fin n,(z i.castSucc)^2}

def paraboloidHomogeneousDiag (n:ℕ):Fin (n+2) → ℂ:=
  Fin.cons 0 (fun i:Fin (n+1)=>if i=Fin.last n then 0 else -1)

def paraboloidHomogeneousMatrix (n:ℕ):Matrix (Fin (n+2)) (Fin (n+2)) ℂ:=
  Matrix.diagonal (paraboloidHomogeneousDiag n)+(show Matrix (Fin (n+2)) (Fin (n+2)) ℂ from fun u v=>if u=0 then (if v=Fin.last (n+1) then 1 else 0) else 0)

theorem paraboloidHomogeneous_eval (n:ℕ) (x:ComplexCoords (n+1)):
    actualQuadForm (paraboloidHomogeneousMatrix n) (Fin.cons 1 x)=
      x (Fin.last n)-∑ i:Fin n,(x i.castSucc)^2 := by
  rw [paraboloidHomogeneousMatrix,actualQuadForm_add,actualQuadForm_diagonal,
    actualQuadForm_single,Fin.sum_univ_succ]
  simp only [paraboloidHomogeneousDiag,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,
    ←Fin.succ_last,one_mul]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last,Finset.sum_neg_distrib,sub_eq_add_neg,add_comm]

theorem ellipticParaboloid_projective_degree_le_two (n:ℕ) (hn:1≤n):
    ProjectiveDegreeLE (complexEllipticParaboloid n) n 2 := by
  apply projective_degree_quadric_le_two_diag (paraboloidHomogeneousMatrix n)
  · intro x hx
    rw [paraboloidHomogeneous_eval,sub_eq_zero]
    exact hx
  · have h0:(0:Fin (n+1))≠Fin.last n:=by
      intro h
      have H:=congrArg Fin.val h
      simp at H
      omega
    change paraboloidHomogeneousMatrix n (Fin.succ 0) (Fin.succ 0) ≠ 0
    change (Matrix.diagonal (paraboloidHomogeneousDiag n)) (Fin.succ 0) (Fin.succ 0) +
        (if (Fin.succ (0:Fin (n+1)))=0 then
          (if Fin.succ (0:Fin (n+1))=Fin.last (n+1) then 1 else 0) else 0) ≠ 0
    rw [Matrix.diagonal_apply_eq, if_neg (Fin.succ_ne_zero _),add_zero]
    unfold paraboloidHomogeneousDiag
    rw [Fin.cons_succ,if_neg h0]
    exact neg_ne_zero.mpr one_ne_zero


end
end R163.Actual

end

/-! ## R163.ActualQuadraticIrreducibility -/

@[expose] public section

namespace R163.Actual
open Set Ideal MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

theorem monic_quadratic_irreducible_of_nonsquare {R:Type*} [CommRing R] [IsDomain R]
    (q:R) (h:∀ a:R,a^2≠ -q): Irreducible (Polynomial.X^2+Polynomial.C q:Polynomial R) := by
  let P:Polynomial R:=Polynomial.X^2+Polynomial.C q
  have hP: P.natDegree=2:=by
    unfold P
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt,Polynomial.natDegree_X_pow]
    simp
  have hPm:P.Monic:=by
    unfold P
    exact (Polynomial.monic_X_pow 2).add_of_left (by have H: (Polynomial.C q).degree≤0:=Polynomial.degree_C_le; simpa using H.trans_lt (by decide:(0:WithBot ℕ)<2))
  rw [irreducible_iff]
  refine ⟨fun hu=>by have HH:=Polynomial.natDegree_eq_zero_of_isUnit hu;change P.natDegree=0 at HH;omega,?_⟩
  intro a b hab
  change P=a*b at hab
  have ha:a≠0:=fun ha=>hPm.ne_zero (by rw [hab,ha,zero_mul])
  have hb:b≠0:=fun hb=>hPm.ne_zero (by rw [hab,hb,mul_zero])
  have hdeg:a.natDegree+b.natDegree=2:=by rw [←Polynomial.natDegree_mul ha hb,←hab,hP]
  by_cases ha0:a.natDegree=0
  · left
    have hu:=hPm.isUnit_leadingCoeff_of_dvd (show a∣P from ⟨b,hab⟩)
    have hh:=Polynomial.eq_C_of_natDegree_eq_zero ha0
    rw [Polynomial.leadingCoeff,ha0] at hu
    rw [hh]
    exact Polynomial.isUnit_C.mpr hu
  by_cases hb0:b.natDegree=0
  · right
    have hu:=hPm.isUnit_leadingCoeff_of_dvd (show b∣P from ⟨a,hab.trans (mul_comm a b)⟩)
    have hh:=Polynomial.eq_C_of_natDegree_eq_zero hb0
    rw [Polynomial.leadingCoeff,hb0] at hu
    rw [hh]
    exact Polynomial.isUnit_C.mpr hu
  exfalso
  obtain ⟨a1,a0,haeq⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show a.natDegree≤1 from by omega)
  obtain ⟨b1,b0,hbeq⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one (show b.natDegree≤1 from by omega)
  have H:P=Polynomial.C (a1*b1)*Polynomial.X^2+Polynomial.C (a1*b0+a0*b1)*Polynomial.X+Polynomial.C (a0*b0):=by
    rw [hab,haeq,hbeq]
    simp only [map_mul,map_add]
    ring
  have H0:=congrArg (fun p:Polynomial R=>p.coeff 0) H
  have H1:=congrArg (fun p:Polynomial R=>p.coeff 1) H
  have H2:=congrArg (fun p:Polynomial R=>p.coeff 2) H
  simp only [P,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_C,Polynomial.coeff_X] at H0 H1 H2
  norm_num at H0 H1 H2
  apply h (a0*b1)
  linear_combination a0*b1*(-H1) + a0*b0*H2 + H0

def sphereComplexPoly (n:ℕ):CoordRing n:=(∑ i:Fin n,MvPolynomial.X i^2)-1

theorem sphereComplexPoly_eval (n:ℕ) (x:ComplexCoords n):
    MvPolynomial.eval x (sphereComplexPoly n)=(∑ i:Fin n,(x i)^2)-1:=by simp [sphereComplexPoly]

theorem sphere_equation_nonsquare {n:ℕ} (hn:0<n) :
    ∀ a:CoordRing n,a^2≠ -(sphereComplexPoly n):=by
  intro a he
  let i:Fin n:=⟨0,hn⟩
  let x:ComplexCoords n:=Pi.single i 1
  have heval: MvPolynomial.eval x (sphereComplexPoly n)=0:=by
    rw [sphereComplexPoly_eval]
    have H:(∑ j:Fin n,(x j)^2)=1:=by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro j _ hj;simp [x,Pi.single_apply,hj]
      · simp
    rw [H,sub_self]
  have ha:=congrArg (MvPolynomial.eval x) he
  rw [map_pow,map_neg,heval,neg_zero] at ha
  have ha0:=sq_eq_zero_iff.mp ha
  have H:=congrArg (MvPolynomial.pderiv i) he
  have hD: MvPolynomial.eval x (MvPolynomial.pderiv i (sphereComplexPoly n))=2 := by
    unfold sphereComplexPoly
    simp only [map_sub,MvPolynomial.pderiv_pow,map_sum,MvPolynomial.pderiv_one,sub_zero]
    simp only [map_mul,map_pow,map_natCast,MvPolynomial.eval_X,MvPolynomial.pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hj;simp [hj,Ne.symm hj]
    · simp
  rw [MvPolynomial.pderiv_pow,map_neg] at H
  have H':=congrArg (MvPolynomial.eval x) H
  simp [map_mul,map_pow,ha0,hD] at H'

theorem sphereComplexPoly_prime {n:ℕ} (hn:0<n):
    Prime (sphereComplexPoly (n+1)) := by
  let e:=MvPolynomial.finSuccEquiv ℂ n
  have he:e (sphereComplexPoly (n+1))=Polynomial.X^2+Polynomial.C (sphereComplexPoly n):=by
    unfold sphereComplexPoly
    rw [Fin.sum_univ_succ]
    simp only [map_sub,map_add,map_sum,map_pow,map_one,e,MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ]
    simp only [←map_pow,←map_sum,←Polynomial.C_1,←map_sub]
    simp [MvPolynomial.C_1,sub_eq_add_neg,add_comm]
    ring
  apply (MulEquiv.irreducible_iff e).mp _ |>.prime
  rw [he]
  exact monic_quadratic_irreducible_of_nonsquare _ (sphere_equation_nonsquare hn)

def paraboloidComplexPoly (n:ℕ):CoordRing (n+1):=
  MvPolynomial.X (Fin.last n)-∑ i:Fin n,MvPolynomial.X i.castSucc^2

theorem paraboloidComplexPoly_eval (n:ℕ) (x:ComplexCoords (n+1)):
    MvPolynomial.eval x (paraboloidComplexPoly n)=x (Fin.last n)-∑ i:Fin n,(x i.castSucc)^2:=by
  simp [paraboloidComplexPoly]

theorem paraboloidComplexPoly_prime (n:ℕ):Prime (paraboloidComplexPoly n) := by
  let e:=MvPolynomial.renameEquiv ℂ (Fin.revPerm (n:=n+1))
  let f:=MvPolynomial.finSuccEquiv ℂ n
  have hfe:f (e (paraboloidComplexPoly n))=Polynomial.X-Polynomial.C (∑ i:Fin n,MvPolynomial.X i.rev^2):=by
    unfold paraboloidComplexPoly
    simp only [map_sub,map_sum,map_pow,e,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
      Fin.revPerm_apply,Fin.rev_last,Fin.rev_castSucc]
    simp only [f,MvPolynomial.finSuccEquiv_X_zero,MvPolynomial.finSuccEquiv_X_succ,←map_pow,←map_sum]
  have hp:Prime (f (e (paraboloidComplexPoly n))) := by
    rw [hfe]
    exact Polynomial.prime_X_sub_C _
  exact (MulEquiv.prime_iff e).mp ((MulEquiv.prime_iff f).mp hp)

theorem prime_hypersurface_projective_budget {n B:ℕ} {V:Set (ComplexCoords (n+1))}
    {p:CoordRing (n+1)} (hp:Prime p) (he:V={x|MvPolynomial.eval x p=0})
    (hB:1≤B) (hdegree:ProjectiveDegreeLE V n B) : ProjectiveIrredBudget n B V := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  have hI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hVI:V=MvPolynomial.zeroLocus ℂ I:=by
    rw [he,show I=Ideal.span {p} by rfl,complex_zeroLocus_span]
    ext x
    simp
  have hVvan:MvPolynomial.vanishingIdeal ℂ V=I:=by
    rw [hVI]
    letI:I.IsPrime:=hI
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
  refine ⟨⟨hVI.symm ▸ actual_zeroLocus_algebraic _,hVvan.symm ▸ hI⟩,?_,hB,hdegree⟩
  change ringKrullDim (CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ V)=_
  rw [hVvan]
  exact prime_hypersurface_dim hp

/-- Actual single irreducible sphere and elliptic paraboloid of
dimension n and genuine generic projective degree at most two. -/
theorem complexUnitSphere_projective_budget (n:ℕ) (hn:0<n):
    ProjectiveIrredBudget n 2 (complexUnitSphere (n+1)) := by
  apply prime_hypersurface_projective_budget (sphereComplexPoly_prime hn) _ (by decide)
    (unitSphere_projective_degree_le_two n)
  ext x
  simp [complexUnitSphere,sphereComplexPoly_eval,sub_eq_zero]

theorem complexEllipticParaboloid_projective_budget (n:ℕ) (hn:0<n):
    ProjectiveIrredBudget n 2 (complexEllipticParaboloid n) := by
  apply prime_hypersurface_projective_budget (paraboloidComplexPoly_prime n) _ (by decide)
    (ellipticParaboloid_projective_degree_le_two n (by omega))
  ext x
  simp [complexEllipticParaboloid,paraboloidComplexPoly_eval,sub_eq_zero]

theorem complexUnitSphere_realPart (n:ℕ):realPart (complexUnitSphere n)=unitSphere n := by
  ext x
  change (∑ i:Fin n,(x i:ℂ)^2)=1 ↔ (∑ i:Fin n,(x i)^2)=1
  norm_cast

theorem complexEllipticParaboloid_realPart (n:ℕ):realPart (complexEllipticParaboloid n)=ellipticParaboloid n := by
  ext x
  change (x (Fin.last n):ℂ)=∑ i:Fin n,(x i.castSucc:ℂ)^2 ↔ x (Fin.last n)=∑ i:Fin n,(x i.castSucc)^2
  norm_cast

theorem projectiveIrred_to_variety {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:ProjectiveIrredBudget k B V):
    ProjectiveVarietyBudget k B V := by
  refine ⟨1,fun _=>V,fun _=>k,fun _=>B,?_,fun i=>⟨le_rfl,hV⟩,?_⟩
  · rw [Set.iUnion_const]
  · simp

theorem actual_sphere_projective_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆unitSphere (n+1)→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=R163_V10_theorem_1_1_log (n+1) n 2 hn (by decide)
  let V:=complexUnitSphere (n+1)
  have hV:ProjectiveVarietyBudget n 2 V:=projectiveIrred_to_variety (complexUnitSphere_projective_budget n (by omega))
  have he:realPart V=unitSphere (n+1):=complexUnitSphere_realPart _
  exact ⟨C,L,hC,hL,fun A hA=> H V hV (he.symm ▸ unitSphere_no_real_line _) A (he.symm ▸ hA)⟩

theorem actual_paraboloid_projective_log (n:ℕ) (hn:3≤n):
    ∃ C L:ℝ,0<C∧0≤L∧∀ A:Finset (RealCoords (n+1)),(A:Set (RealCoords (n+1)))⊆ellipticParaboloid n→
      (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent n)*(Real.log (2+A.card))^L := by
  obtain ⟨C,L,hC,hL,H⟩:=R163_V10_theorem_1_1_log (n+1) n 2 hn (by decide)
  let V:=complexEllipticParaboloid n
  have hV:ProjectiveVarietyBudget n 2 V:=projectiveIrred_to_variety (complexEllipticParaboloid_projective_budget n (by omega))
  have he:realPart V=ellipticParaboloid n:=complexEllipticParaboloid_realPart _
  exact ⟨C,L,hC,hL,fun A hA=> H V hV (he.symm ▸ ellipticParaboloid_no_real_line _) A (he.symm ▸ hA)⟩


end
end R163.Actual

end

/-! ## R163.ActualProjectiveTranslation -/

@[expose] public section

/-! Actual projective-degree invariance under affine translations. The
homogeneous lift fixes the hyperplane at infinity pointwise and preserves
the normalized representative convention. The induced section-parameter
map is an invertible linear shear. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def projectiveTranslate {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1)):ComplexCoords (n+1):=
  Fin.cons (z 0) (fun i=>z i.succ+t i*z 0)

theorem projectiveTranslate_neg {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1)):
    projectiveTranslate (-t) (projectiveTranslate t z)=z:=by
  funext i
  cases i using Fin.cases <;> simp [projectiveTranslate,Pi.neg_apply]
  <;> ring

theorem projectiveTranslate_injective {n:ℕ} (t:ComplexCoords n):
    Function.Injective (projectiveTranslate t):=by
  intro x y h
  have H:=congrArg (projectiveTranslate (-t)) h
  rwa [projectiveTranslate_neg,projectiveTranslate_neg] at H

theorem projectiveTranslate_normalized {n:ℕ} (t:ComplexCoords n) {z:ComplexCoords (n+1)}
    (hz:ProjectiveNormalized z):ProjectiveNormalized (projectiveTranslate t z) := by
  obtain ⟨i,hi,hiz⟩:=hz
  by_cases h:i=0
  · subst i
    exact ⟨0,hi,fun j hj=>False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)⟩
  · have h0:z 0=0:=hiz 0 (Fin.pos_iff_ne_zero.mpr h)
    have he:projectiveTranslate t z=z:=by
      funext j
      cases j using Fin.cases <;> simp [projectiveTranslate,h0]
    rw [he]
    exact ⟨i,hi,hiz⟩

def projectiveTranslatePullback {n:ℕ} (t:ComplexCoords n):CoordRing (n+1)→ₐ[ℂ]CoordRing (n+1):=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0) (fun i=>MvPolynomial.X i.succ+MvPolynomial.C (t i)*MvPolynomial.X 0))

theorem projectiveTranslatePullback_eval {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1))
    (H:CoordRing (n+1)):
    MvPolynomial.eval z (projectiveTranslatePullback t H)=MvPolynomial.eval (projectiveTranslate t z) H:=by
  have he:(MvPolynomial.aeval z).comp (projectiveTranslatePullback t)=MvPolynomial.aeval (projectiveTranslate t z):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases <;> simp [projectiveTranslatePullback,projectiveTranslate]
  exact congrArg (fun f:CoordRing (n+1)→ₐ[ℂ]ℂ=>f H) he

theorem projectiveTranslatePullback_homogeneous {n m:ℕ} (t:ComplexCoords n) {H:CoordRing (n+1)}
    (hH:H.IsHomogeneous m): (projectiveTranslatePullback t H).IsHomogeneous m:=by
  change (MvPolynomial.eval₂ MvPolynomial.C _ H).IsHomogeneous m
  let g:Fin (n+1) → CoordRing (n+1):=Fin.cons (MvPolynomial.X 0) (fun i=>MvPolynomial.X i.succ+MvPolynomial.C (t i)*MvPolynomial.X 0)
  have hg:∀ i,(g i).IsHomogeneous 1:=by
    intro i
    cases i using Fin.cases with
    | zero=>exact MvPolynomial.isHomogeneous_X ℂ 0
    | succ j=>
      change (MvPolynomial.X j.succ+MvPolynomial.C (t j)*MvPolynomial.X 0).IsHomogeneous 1
      exact (MvPolynomial.isHomogeneous_X ℂ j.succ).add
        ((MvPolynomial.isHomogeneous_C (Fin (n+1)) (t j)).mul (MvPolynomial.isHomogeneous_X ℂ 0))
  have h:=hH.eval₂ MvPolynomial.C g (fun a=>MvPolynomial.isHomogeneous_C (Fin (n+1)) a) hg
  simpa only [one_mul] using h

theorem projectiveTranslate_affine {n:ℕ} (t x:ComplexCoords n):
    projectiveTranslate t (Fin.cons (1:ℂ) x)=Fin.cons 1 (x+t):=by
  funext j
  cases j using Fin.cases <;> simp [projectiveTranslate,Pi.add_apply]

theorem projective_closure_translation_subset {n:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n)):
    projectiveTranslate t '' actualProjectiveClosure V ⊆ actualProjectiveClosure (translated V t):=by
  rintro z ⟨x,hx,rfl⟩
  refine ⟨projectiveTranslate_normalized t hx.1,?_⟩
  intro m H hH hz
  rw [←projectiveTranslatePullback_eval]
  apply hx.2 m _ (projectiveTranslatePullback_homogeneous t hH)
  intro u hu
  rw [projectiveTranslatePullback_eval,projectiveTranslate_affine]
  apply hz
  change u+t-t∈V
  simpa using hu

theorem translated_neg_cancel {n:ℕ} (V:Set (ComplexCoords n)) (t:ComplexCoords n):
    translated (translated V t) (-t)=V:=by
  ext x
  simp [translated,sub_eq_add_neg,add_assoc]

theorem projective_closure_translation {n:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n)):
    projectiveTranslate t '' actualProjectiveClosure V = actualProjectiveClosure (translated V t):=by
  apply le_antisymm (projective_closure_translation_subset t V)
  intro x hx
  have H:=projective_closure_translation_subset (-t) (translated V t)
    (show projectiveTranslate (-t) x∈_ from ⟨x,hx,rfl⟩)
  rw [translated_neg_cancel] at H
  refine ⟨projectiveTranslate (-t) x,H,?_⟩
  simpa using projectiveTranslate_neg (-t) x

def translatedSectionRows {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)):
    Fin d → ComplexCoords (n+1):=
  fun i=>Fin.cons (C i 0+∑ j:Fin n,C i j.succ*t j) (Fin.tail (C i))

theorem translatedSectionRows_neg {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)):
    translatedSectionRows (-t) (translatedSectionRows t C)=C:=by
  funext i j
  cases j using Fin.cases with
  | zero=>simp [translatedSectionRows,Fin.tail,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  | succ j=>rfl

theorem translatedSectionRows_eval {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1))
    (z:ComplexCoords (n+1)) (i:Fin d):
    (∑ j:Fin (n+1),C i j*projectiveTranslate t z j)=
      ∑ j:Fin (n+1),translatedSectionRows t C i j*z j := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [projectiveTranslate,translatedSectionRows,Fin.cons_zero,Fin.cons_succ,Fin.tail,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  have he:(∑ x:Fin n,C i x.succ*(t x*z 0))=∑ x:Fin n,C i x.succ*t x*z 0:=
    Finset.sum_congr rfl (fun j _=>by ring)
  rw [he];ring

theorem projective_section_translation {n d:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n))
    (C:Fin d → ComplexCoords (n+1)):
    projectiveTranslate t '' projectiveSection V (translatedSectionRows t C)=projectiveSection (translated V t) C:=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨projective_closure_translation t V ▸ (show projectiveTranslate t x∈projectiveTranslate t '' actualProjectiveClosure V from ⟨x,hx.1,rfl⟩),?_⟩
    intro i
    rw [translatedSectionRows_eval]
    exact hx.2 i
  · intro hz
    have hx:=hz.1
    rw [←projective_closure_translation t V] at hx
    obtain ⟨x,hx,hxz⟩:=hx
    refine ⟨x,⟨hx,?_⟩,hxz⟩
    intro i
    rw [←translatedSectionRows_eval,hxz]
    exact hz.2 i

def translationParamPoly {n d:ℕ} (t:ComplexCoords n) (u:Fin (d*(n+1))):CoordRing (d*(n+1)):=
  let i:Fin d:=(finProdFinEquiv.symm u).1
  let j:Fin (n+1):=(finProdFinEquiv.symm u).2
  Fin.cases
    (MvPolynomial.X (finProdFinEquiv (i,0))+∑ k:Fin n,MvPolynomial.X (finProdFinEquiv (i,k.succ))*MvPolynomial.C (t k))
    (fun k=>MvPolynomial.X (finProdFinEquiv (i,k.succ))) j

theorem translationParamPoly_eval {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)) (u:Fin (d*(n+1))):
    MvPolynomial.eval (sectionParameters C) (translationParamPoly t u)=sectionParameters (translatedSectionRows t C) u := by
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
  simp only [translationParamPoly,sectionParameters,Equiv.symm_apply_apply]
  cases j using Fin.cases <;> simp [translatedSectionRows,Fin.tail,sectionParameters]

def projectiveTranslationGate {n d:ℕ} (t:ComplexCoords n) (H:CoordRing (d*(n+1))):
    CoordRing (d*(n+1)):=MvPolynomial.aeval (translationParamPoly t) H

theorem projectiveTranslationGate_eval {n d:ℕ} (t:ComplexCoords n) (H:CoordRing (d*(n+1))) (C:Fin d → ComplexCoords (n+1)):
    MvPolynomial.eval (sectionParameters C) (projectiveTranslationGate t H)=
      MvPolynomial.eval (sectionParameters (translatedSectionRows t C)) H:=by
  have he:(MvPolynomial.aeval (sectionParameters C)).comp (MvPolynomial.aeval (translationParamPoly t))=
      MvPolynomial.aeval (sectionParameters (translatedSectionRows t C)):=by
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact translationParamPoly_eval t C u
  exact congrArg (fun f:CoordRing (d*(n+1))→ₐ[ℂ]ℂ=>f H) he

theorem actual_projective_degree_translation {n d B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveDegreeLE V d B) (t:ComplexCoords n):ProjectiveDegreeLE (translated V t) d B := by
  obtain ⟨H,hH,hgen⟩:=hV
  refine ⟨projectiveTranslationGate t H,?_,?_⟩
  · intro hzero
    apply hH
    apply MvPolynomial.funext
    intro x
    let C:Fin d → ComplexCoords (n+1):=fun i j=>x (finProdFinEquiv (i,j))
    have hx:sectionParameters C=x:=by
      funext u
      obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
      simp [C,sectionParameters]
    rw [←hx,map_zero]
    have H0:=projectiveTranslationGate_eval t H (translatedSectionRows (-t) C)
    rw [hzero,map_zero] at H0
    have H1 : translatedSectionRows t (translatedSectionRows (-t) C)=C:=by
      simpa using translatedSectionRows_neg (-t) C
    rwa [H1,eq_comm] at H0
  · intro C hC
    rw [projectiveTranslationGate_eval] at hC
    obtain ⟨hS,hSc⟩:=hgen _ hC
    rw [←projective_section_translation]
    exact ⟨hS.image _,by rw [Set.ncard_image_of_injective _ (projectiveTranslate_injective t)];exact hSc⟩

end
end R163.Actual

end

/-! ## R163.ActualProjectiveCurveBezout -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem actual_projective_curve_Bezout {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (t:RealCoords n) (ht:t≠0)
    (hI:(V∩translated V (realEmbed t)).Finite):
    (V∩translated V (realEmbed t)).ncard≤B^2 := by
  classical
  let I := V∩translated V (realEmbed t)
  have hIf : I.Finite := hI
  obtain ⟨H,hH,hgen⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin 1→RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n 1 hV.1 hV.2.1 U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let π := complexMatrixProjection M
  have hsurj : π '' V=Set.univ := linearNormalization_surjective hV.1.1 g M hM hgint hgi
  letI : Infinite (ComplexCoords 1) :=
    Infinite.of_injective (fun z : ℂ=>fun _ : Fin 1=>z) (fun a b h=>congrFun h 0)
  obtain ⟨w,hw⟩ := (hIf.image π).exists_notMem
  have hy0 : w-π (realEmbed t)∈π '' V := by rw [hsurj]; trivial
  obtain ⟨y,hy,hye⟩ := hy0
  let x := y+realEmbed t
  have hxπ : π x=w := by simp [x,map_add,hye]
  have hxW : x∈translated V (realEmbed t) := by
    change x-realEmbed t∈V
    simpa [x] using hy
  have hxV : x∉V := by
    intro hx
    exact hw ⟨x,⟨hx,hxW⟩,hxπ⟩
  let T := V∩π ⁻¹' {π x}
  have hTf : T.Finite := linearNormalization_finite_fibers g M hM hgint _
  obtain ⟨a,ha,haI⟩ := exists_real_row_joint_separating hTf hIf (fun h=>hxV h.1)
  let π' := complexMatrixProjection (Fin.cons a M)
  obtain ⟨p,hp,himage⟩ := integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgint a
  have hPd : p.totalDegree≤B := actual_projective_extra_image_degree H hgen M y0 hMU a hp himage
  have hpI : InjOn π' I := by
    intro u hu v hv he
    apply haI hu hv
    exact congrFun he 0
  have hpx : MvPolynomial.eval (π' x) p≠0 := by
    intro hz
    have H : π' x∈π' '' V := by
      rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage]
      exact hz
    obtain ⟨z,hz,he⟩ := H
    have hzT : z∈T := ⟨hz,by
      have H := congrArg Fin.tail he
      change Fin.tail (complexMatrixProjection (Fin.cons a M) z)=
        Fin.tail (complexMatrixProjection (Fin.cons a M) x) at H
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha z hzT (congrFun he 0).symm
  let q := translatePoly (π' (realEmbed t)) p
  have hq : Prime q := translatePoly_prime _ hp
  have hqzero (z : ComplexCoords n) (hz : z∈translated V (realEmbed t)) :
      MvPolynomial.eval (π' z) q=0 := by
    change z-realEmbed t∈V at hz
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H : π' (z-realEmbed t)∈π' '' V := ⟨_,hz,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact H
  have hnotdiv : ¬p∣q := by
    rintro ⟨r,hr⟩
    have hu : IsUnit r := (hq.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_unit
    have hev : MvPolynomial.eval (π' x) q=0 := hqzero x hxW
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' x))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  let J := π' '' I
  have hJ : J.Finite := hIf.image _
  let F := hJ.toFinset
  have hF : ∀ z∈F, MvPolynomial.eval z p=0∧MvPolynomial.eval z q=0 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := hJ.mem_toFinset.mp hz
    have H : π' u∈π' '' V := ⟨u,hu.1,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact ⟨H,hqzero u hu.2⟩
  have hc := actual_plane_bezout hp hq.ne_zero hnotdiv F hF
  have hcard : F.card=I.ncard := (Set.ncard_eq_toFinset_card J hJ).symm.trans (Set.InjOn.ncard_image hpI)
  rw [hcard] at hc
  rw [Nat.pow_two]
  exact hc.trans (Nat.mul_le_mul hPd ((translatePoly_degree _ _).trans hPd))


theorem actual_projective_curve_translation_bound {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    (V∩translated V (realEmbed t)).Finite∧(V∩translated V (realEmbed t)).ncard≤B^2 := by
  have hfin: (V∩translated V (realEmbed t)).Finite := by
    apply actual_zero_dim_finite (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _))
    apply dim_le_zero_of_add_one_le_one
    simpa [hV.2.1] using translated_inter_dimension_drop hV.1 hp hl ht
  exact ⟨hfin,actual_projective_curve_Bezout hV t ht hfin⟩

/-- The actual dimension inequality of the source translation lemma, for
every dimension k>0 (the additional exact degree inequality is proved
above only in the curve case). -/
theorem actual_projective_translation_dimension {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    complexDimension (V∩translated V (realEmbed t))+1≤(k:WithBot ℕ∞) := by
  simpa [hV.2.1] using translated_inter_dimension_drop hV.1 hp hl ht

end
end R163.Actual

end

/-! ## R163.ActualQuadraticExactDegree -/

@[expose] public section

/-! The degree-two upper bound for the concrete quadrics is sharp:
a genuine irreducible variety of projective degree at most one is
defined by affine-linear equations, so two distinct real points force
a full real line. The exact source quadrics are line-free and each has
two explicit distinct real points. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000

theorem projective_degree_not_le_one_linefree {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hl:¬ContainsRealLine (realPart V))
    {x y:RealCoords n} (hx:x∈realPart V) (hy:y∈realPart V) (hxy:x≠y):
    ¬ProjectiveDegreeLE V k 1 := by
  intro hB
  obtain ⟨m,P,hP,hPd⟩:=actual_projective_lowDegree_equations hV hd hB
  apply hl
  refine ⟨x,y-x,(sub_ne_zero.mpr (Ne.symm hxy)),?_⟩
  intro t
  change realEmbed (x+t • (y-x))∈V
  rw [←hP]
  intro i
  let q:=linePoly (realEmbed x) (realEmbed (y-x)) (P i)
  have hqdeg:q.natDegree≤1:=(linePoly_degree_le _ _ _).trans (hPd i)
  have h0:q.eval 0=0:=by
    rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,zero_smul,add_zero]
    have H:realEmbed x∈systemZeros P:=hP.symm ▸ hx
    exact H i
  have h1:q.eval 1=0:=by
    rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,one_smul]
    have he:realEmbed x+realEmbed (y-x)=realEmbed y:=by
      funext j;simp [realEmbed,Pi.add_apply,Pi.sub_apply]
    rw [he]
    have H:realEmbed y∈systemZeros P:=hP.symm ▸ hy
    exact H i
  have hq:q=0:=by
    obtain ⟨a,b,he⟩:=Polynomial.exists_eq_X_add_C_of_natDegree_le_one hqdeg
    rw [he] at h0 h1
    simp at h0 h1
    have ha:a=0:=by simpa [h0] using h1
    simp [he,ha,h0]
  have H:=congrArg (Polynomial.eval (t:ℂ)) hq
  rw [show q=linePoly (realEmbed x) (realEmbed (y-x)) (P i) from rfl,linePoly_eval,Polynomial.eval_zero] at H
  have he:realEmbed x+(t:ℂ) • realEmbed (y-x)=realEmbed (x+t • (y-x)):=by
    funext j;simp [realEmbed,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rwa [he] at H

theorem complexUnitSphere_projective_degree_exact_two (n:ℕ) (hn:0<n):
    ProjectiveDegreeLE (complexUnitSphere (n+1)) n 2 ∧¬ProjectiveDegreeLE (complexUnitSphere (n+1)) n 1 := by
  have hV:=complexUnitSphere_projective_budget n hn
  refine ⟨hV.2.2.2,?_⟩
  let x:RealCoords (n+1):=Pi.single (0:Fin (n+1)) (1:ℝ)
  let y:RealCoords (n+1):= -x
  have hx:x∈unitSphere (n+1):=by simp [unitSphere,x,Pi.single_apply,ite_pow]
  have hy:y∈unitSphere (n+1):=by simpa [unitSphere,y,Pi.neg_apply,neg_sq] using hx
  have hxy:x≠y:=by
    intro h
    have H:=congrFun h 0
    norm_num [x,y] at H
  have he:=complexUnitSphere_realPart (n+1)
  exact projective_degree_not_le_one_linefree hV.1 hV.2.1 (he.symm ▸ unitSphere_no_real_line _)
    (he.symm ▸ hx) (he.symm ▸ hy) hxy

theorem complexEllipticParaboloid_projective_degree_exact_two (n:ℕ) (hn:0<n):
    ProjectiveDegreeLE (complexEllipticParaboloid n) n 2∧¬ProjectiveDegreeLE (complexEllipticParaboloid n) n 1 := by
  have hV:=complexEllipticParaboloid_projective_budget n hn
  refine ⟨hV.2.2.2,?_⟩
  let x:RealCoords (n+1):=0
  let i:Fin n:=⟨0,hn⟩
  let y:RealCoords (n+1):=Fin.snoc (Pi.single i (1:ℝ)) 1
  have hx:x∈ellipticParaboloid n:=by simp [ellipticParaboloid,x]
  have hy:y∈ellipticParaboloid n:=by simp [ellipticParaboloid,y,Pi.single_apply,ite_pow]
  have hxy:x≠y:=by
    intro h
    have H:=congrFun h (Fin.last n)
    norm_num [x,y] at H
  have he:=complexEllipticParaboloid_realPart n
  exact projective_degree_not_le_one_linefree hV.1 hV.2.1 (he.symm ▸ ellipticParaboloid_no_real_line _)
    (he.symm ▸ hx) (he.symm ▸ hy) hxy

end
end R163.Actual

end

/-! ## R163.ActualProjectiveFiniteSets -/

@[expose] public section

/-! Point degree exactly one, yielding projective total-degree budget
for arbitrary finite actual loci. In particular the dimension-one
case of the original affine translation Bézout lemma is now exact in
the original total projective degree convention. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem point_projective_closure {n:ℕ} (x:ComplexCoords n):
    actualProjectiveClosure ({x}:Set (ComplexCoords n))={Fin.cons (1:ℂ) x} := by
  ext z
  constructor
  · intro hz
    obtain ⟨hnorm,hvan⟩:=hz
    have hcoord:∀ i:Fin n,z i.succ=x i*z 0:=by
      intro i
      let p:CoordRing (n+1):=MvPolynomial.X i.succ-MvPolynomial.C (x i)*MvPolynomial.X 0
      have hp:p.IsHomogeneous 1:=(MvPolynomial.isHomogeneous_X ℂ i.succ).sub
        ((MvPolynomial.isHomogeneous_C (Fin (n+1)) (x i)).mul (MvPolynomial.isHomogeneous_X ℂ 0))
      have hzero:∀ y∈({x}:Set (ComplexCoords n)),MvPolynomial.eval (Fin.cons 1 y) p=0:=by
        intro y hy
        have h:y=x:=hy
        subst y
        simp [p]
      have H:=hvan 1 p hp hzero
      simpa [p,sub_eq_zero] using H
    have hz0:z 0≠0:=by
      intro h0
      apply normalized_projective_nonzero hnorm
      funext i
      cases i using Fin.cases with
      | zero=>exact h0
      | succ i=>simp [hcoord,h0]
    obtain ⟨i,hi,hiz⟩:=hnorm
    have hi0:i=0:=by
      by_contra h
      exact hz0 (hiz 0 (Fin.pos_iff_ne_zero.mpr h))
    subst i
    apply mem_singleton_iff.mpr
    funext i
    cases i using Fin.cases with
    | zero=>exact hi
    | succ i=>simp [hcoord,hi]
  · intro hz
    have h:z=Fin.cons (1:ℂ) x:=hz
    rw [h]
    exact affine_embedding_projectiveClosure (V:={x}) (mem_singleton x)

theorem point_projective_degree_le_one {n:ℕ} (x:ComplexCoords n):
    ProjectiveDegreeLE ({x}:Set (ComplexCoords n)) 0 1 := by
  refine ⟨1,one_ne_zero,?_⟩
  intro C hC
  have h:projectiveSection ({x}:Set (ComplexCoords n)) C={Fin.cons (1:ℂ) x}:=by
    unfold projectiveSection
    rw [point_projective_closure]
    ext z
    simp
  rw [h]
  exact ⟨finite_singleton _,by simp⟩

theorem actual_point_isAlgebraic {n:ℕ} (x:ComplexCoords n):IsAlgebraic ({x}:Set (ComplexCoords n)) := by
  change {x}=MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ {x})
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _)
  intro y hy
  apply mem_singleton_iff.mpr
  funext i
  have hp:MvPolynomial.X i-MvPolynomial.C (x i)∈MvPolynomial.vanishingIdeal ℂ {x}:=by
    rw [mem_complex_point_ideal]
    simp
  have H:=hy _ hp
  simpa [sub_eq_zero] using H

theorem actual_point_projective_irred_budget {n:ℕ} (x:ComplexCoords n):
    ProjectiveIrredBudget 0 1 ({x}:Set (ComplexCoords n)) := by
  haveI:(MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n))).IsMaximal:=inferInstance
  letI:Field (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n))):=Ideal.Quotient.field _
  refine ⟨⟨actual_point_isAlgebraic x,Ideal.IsMaximal.isPrime inferInstance⟩,?_,le_rfl,point_projective_degree_le_one x⟩
  exact ringKrullDim_eq_zero_of_field _

theorem actual_finite_projective_budget {n:ℕ} {S:Set (ComplexCoords n)} (hS:S.Finite):
    ProjectiveVarietyBudget 0 S.ncard S := by
  classical
  let F:=hS.toFinset
  let x:Fin F.card → ComplexCoords n:=fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,fun i=>{x i},fun _=>0,fun _=>1,?_,fun i=>⟨le_rfl,actual_point_projective_irred_budget (x i)⟩,?_⟩
  · ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨F.equivFin ⟨z,hS.mem_toFinset.mpr hz⟩,by simp [x]⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.mp hz
      have he:z=x i:=hi
      rw [he]
      exact hS.mem_toFinset.mp (F.equivFin.symm i).2
  · simpa [F,Set.ncard_eq_toFinset_card S hS]

theorem actual_projective_curve_translation_total_degree {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ProjectiveVarietyBudget 0 (B^2) (V∩translated V (realEmbed t)) := by
  obtain ⟨hfin,hB⟩:=actual_projective_curve_translation_bound hV hp hl ht
  obtain ⟨m,P,d,b,hP,hpart,hdeg⟩:=actual_finite_projective_budget hfin
  exact ⟨m,P,d,b,hP,hpart,hdeg.trans hB⟩

end
end R163.Actual

end

/-! ## R163.ActualConstructibleGate -/

@[expose] public section

/-! Constructible gate transfer for actual complex affine parameters.
Chevalley's theorem is used through its genuine finite-presentation ring
homomorphism statement; the complex-point realization of the image is
proved by the Nullstellensatz, not an assumed constructible image for
arbitrary sets. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 150000

/-- Evaluation at an actual complex point gives its prime ideal. -/
def coordEvalSpec {ι:Type*} (x:ι→ℂ):PrimeSpectrum (MvPolynomial ι ℂ):=
  ⟨RingHom.ker (MvPolynomial.eval x),RingHom.ker_isPrime (MvPolynomial.eval x)⟩

@[simp] theorem coordEvalSpec_mem {ι:Type*} (x:ι→ℂ) (p:MvPolynomial ι ℂ):
    p∈(coordEvalSpec x).asIdeal↔MvPolynomial.eval x p=0 := Iff.rfl

/-- The actual complex points of a basic constructible tuple. -/
theorem coordEvalSpec_mem_basic {ι:Type*} (x:ι→ℂ)
    (C:PrimeSpectrum.BasicConstructibleSetData (MvPolynomial ι ℂ)):
    coordEvalSpec x∈C.toSet ↔
       (∀ i,MvPolynomial.eval x (C.g i)=0) ∧ MvPolynomial.eval x C.f≠0 := by
  unfold PrimeSpectrum.BasicConstructibleSetData.toSet
  rw [Set.mem_diff,PrimeSpectrum.mem_zeroLocus,PrimeSpectrum.mem_zeroLocus]
  simp only [Set.range_subset_iff,Set.singleton_subset_iff]
  change ((∀ i, MvPolynomial.eval x (C.g i)=0) ∧ MvPolynomial.eval x C.f≠0) ↔ _
  rfl

/-- If no actual real point of a nonempty Euclidean open set belongs to a
constructible bad locus, all complex points of the bad locus lie in a single
proper polynomial hypersurface. The finite basic-constructible description
gives an explicit product of nonzero equations. -/
theorem actual_constructible_real_open_gate {n:ℕ}
    (s:Set (PrimeSpectrum (CoordRing n))) (hs:IsConstructible s)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hbad:∀ x∈U,coordEvalSpec (realEmbed x)∉s):
    ∃ H:CoordRing n,H≠0∧∀ x:ComplexCoords n,coordEvalSpec x∈s→MvPolynomial.eval x H=0 := by
  classical
  obtain ⟨S,hS⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  have Hlocal : ∀ c : S,∃ p:CoordRing n,p≠0∧
      ∀ x:ComplexCoords n,coordEvalSpec x∈c.1.toSet→MvPolynomial.eval x p=0 := by
    intro c
    by_cases h : ∃ i,c.1.g i≠0
    · obtain ⟨i,hi⟩ := h
      refine ⟨c.1.g i,hi,fun x hx=>((coordEvalSpec_mem_basic x c.1).mp hx).1 i⟩
    · push_neg at h
      have hf:c.1.f=0 := by
        by_contra hn
        obtain ⟨x,hx,hxne⟩:∃ x∈U,MvPolynomial.eval (realEmbed x) c.1.f≠0:=by
          by_contra! H
          exact hn (complexPoly_zero_of_real_open c.1.f U hU hUn H)
        apply hbad x hx
        rw [←hS]
        apply Set.mem_iUnion₂.mpr
        exact ⟨c.1,c.2,(coordEvalSpec_mem_basic (realEmbed x) c.1).mpr
          ⟨fun i=>by rw [h i,map_zero],hxne⟩⟩
      refine ⟨1,one_ne_zero,?_⟩
      intro x hx
      have H:=((coordEvalSpec_mem_basic x c.1).mp hx).2
      rw [hf,map_zero] at H
      exact (H rfl).elim
  choose p hp hpzero using Hlocal
  let H:=∏ c:S,p c
  have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun c _=>hp c)
  refine ⟨H,hH,?_⟩
  intro x hx
  rw [←hS] at hx
  obtain ⟨c,hc,hcx⟩:=Set.mem_iUnion₂.mp hx
  rw [show H=∏ c:S,p c from rfl,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,hc⟩:S)) (hpzero ⟨c,hc⟩ x hcx)

/-- Projection onto the parameter variables (right summand). -/
def rightParameterHom (m n:ℕ):CoordRing m→+* MvPolynomial (Fin n ⊕ Fin m) ℂ:=
  (MvPolynomial.rename Sum.inr).toRingHom

theorem rightParameterHom_finitePresentation (m n:ℕ):
    (rightParameterHom m n).FinitePresentation := by
  let E:=MvPolynomial.sumAlgEquiv ℂ (Fin n) (Fin m)
  let f:CoordRing m→+* MvPolynomial (Fin n) (CoordRing m):=MvPolynomial.C
  have hf:f.FinitePresentation := by
    change (algebraMap (CoordRing m) (MvPolynomial (Fin n) (CoordRing m))).FinitePresentation
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  let g: MvPolynomial (Fin n) (CoordRing m)→+* MvPolynomial (Fin n ⊕ Fin m) ℂ :=
    E.symm.toAlgHom.toRingHom
  have hg:g.FinitePresentation := by
    apply RingHom.FinitePresentation.of_surjective g E.symm.surjective
    rw [(RingHom.injective_iff_ker_eq_bot g).mp E.symm.injective]
    exact Submodule.fg_bot
  have hgf:g.comp f=rightParameterHom m n := by
    have H:E.toAlgHom.toRingHom.comp (rightParameterHom m n)=f:=by
      exact congrArg AlgHom.toRingHom (MvPolynomial.sumAlgEquiv_comp_rename_inr
        (R:=ℂ) (S₁:=Fin n) (S₂:=Fin m))
    apply RingHom.ext
    intro p
    apply E.injective
    change E (E.symm (f p))=E (rightParameterHom m n p)
    rw [E.apply_symm_apply]
    exact (congrArg (fun T:CoordRing m→+* MvPolynomial (Fin n) (CoordRing m)=>T p) H).symm
  rw [←hgf]
  exact RingHom.FinitePresentation.comp hg hf

theorem rightParameterHom_comap_eval {m n:ℕ}
    (x:ComplexCoords m) (y:ComplexCoords n):
    PrimeSpectrum.comap (rightParameterHom m n) (coordEvalSpec (Sum.elim y x)) =
      coordEvalSpec x := by
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval (Sum.elim y x) (MvPolynomial.rename Sum.inr p)=0 ↔ MvPolynomial.eval x p=0
  rw [MvPolynomial.eval_rename]
  rfl

/-- Chevalley's image of a constructible spectrum locus has exactly the
expected actual complex parameter points. Every prime ideal over an
evaluation point can be specialized to a complex point preserving the
chosen basic constructible inequation by the Nullstellensatz. -/
theorem rightParameterHom_complex_image {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) ℂ)))
    (hs:IsConstructible s) (x:ComplexCoords m):
    coordEvalSpec x∈PrimeSpectrum.comap (rightParameterHom m n) '' s ↔
      ∃ y:ComplexCoords n,coordEvalSpec (Sum.elim y x)∈s := by
  constructor
  · rintro ⟨J,hJ,hparam⟩
    obtain ⟨S,hS⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
    rw [←hS] at hJ
    obtain ⟨c,hc,hJc⟩:=Set.mem_iUnion₂.mp hJ
    have hp:∀ i,c.g i∈J.asIdeal:=fun i=>hJc.1 ⟨i,rfl⟩
    have hf:c.f∉J.asIdeal:=fun H=>hJc.2 (Set.singleton_subset_iff.mpr H)
    letI : J.asIdeal.IsPrime:=J.isPrime
    obtain ⟨w,hw,hfw⟩:∃ w∈MvPolynomial.zeroLocus ℂ J.asIdeal,MvPolynomial.eval w c.f≠0 := by
      by_contra! H
      have hv:c.f∈MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J.asIdeal):=H
      rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)] at hv
      exact hf hv
    have hwparam:∀ i:Fin m,w (Sum.inr i)=x i := by
      intro i
      have hmem: MvPolynomial.X i-MvPolynomial.C (x i)∈
          (coordEvalSpec x).asIdeal:=by rw [coordEvalSpec_mem];simp
      rw [←hparam] at hmem
      have hmem':MvPolynomial.rename Sum.inr (MvPolynomial.X i-MvPolynomial.C (x i))∈J.asIdeal:=hmem
      have he:=hw _ hmem'
      simp only [map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at he
      exact he
    let y:ComplexCoords n:=fun i=>w (Sum.inl i)
    have he:Sum.elim y x=w:=by
      funext i
      cases i with
      | inl i=>rfl
      | inr i=>exact (hwparam i).symm
    refine ⟨y,?_⟩
    rw [he,←hS]
    exact Set.mem_iUnion₂.mpr ⟨c,hc,(coordEvalSpec_mem_basic w c).mpr
      ⟨fun i=>hw _ (hp i),hfw⟩⟩
  · rintro ⟨y,hy⟩
    exact ⟨coordEvalSpec (Sum.elim y x),hy,rightParameterHom_comap_eval x y⟩


/-- A genuine existential polynomial parameter projection, with proper
generic gate when all witnesses are excluded on a nonempty real open set. -/
theorem actual_constructible_projection_real_open_gate {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n ⊕ Fin m) ℂ)))
    (hs:IsConstructible s) (U:Set (RealCoords m)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hbad:∀ x∈U,∀ y:ComplexCoords n,coordEvalSpec (Sum.elim y (realEmbed x))∉s):
    ∃ H:CoordRing m,H≠0∧∀ x:ComplexCoords m,∀ y:ComplexCoords n,
      coordEvalSpec (Sum.elim y x)∈s→MvPolynomial.eval x H=0 := by
  let t:=PrimeSpectrum.comap (rightParameterHom m n) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image
    (rightParameterHom_finitePresentation m n) hs
  obtain ⟨H,hH,hh⟩:=actual_constructible_real_open_gate t ht U hU hUn
    (fun x hx H=>by
      obtain ⟨y,hy⟩:=(rightParameterHom_complex_image s hs (realEmbed x)).mp H
      exact hbad x hx y hy)
  exact ⟨H,hH,fun x y hy=>hh x ((rightParameterHom_complex_image s hs x).mpr ⟨y,hy⟩)⟩

theorem actual_constructible_comap_preimage {A B:Type*} [CommRing A] [CommRing B]
    (f:A→+* B) {s:Set (PrimeSpectrum A)} (hs:IsConstructible s):
    IsConstructible (PrimeSpectrum.comap f ⁻¹' s) := by
  obtain ⟨S,rfl⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  rw [←PrimeSpectrum.ConstructibleSetData.toSet_map]
  exact (S.map f).isConstructible_toSet

theorem coordEvalSpec_rename {ι κ:Type*} (f:ι→κ) (x:κ→ℂ):
    PrimeSpectrum.comap (MvPolynomial.rename f).toRingHom (coordEvalSpec x) =
      coordEvalSpec (x∘f) := by
  apply PrimeSpectrum.ext
  ext p
  change MvPolynomial.eval x (MvPolynomial.rename f p)=0 ↔ MvPolynomial.eval (x∘f) p=0
  rw [MvPolynomial.eval_rename]

/-- The coordinate renaming selecting witness i among r joint witnesses. -/
def chooseWitnessVar {r n m:ℕ} (i:Fin r):Fin n ⊕ Fin m→Fin (r*n)⊕Fin m :=
  Sum.map (fun j=>finProdFinEquiv (i,j)) id

def witnessCoords {r n:ℕ} (z:ComplexCoords (r*n)) (i:Fin r):ComplexCoords n:=
  fun j=>z (finProdFinEquiv (i,j))

theorem chooseWitnessVar_eval {r n m:ℕ} (i:Fin r) (z:ComplexCoords (r*n)) (x:ComplexCoords m):
    (Sum.elim z x)∘chooseWitnessVar (m:=m) i=Sum.elim (witnessCoords z i) x := by
  funext j
  cases j <;> rfl

/-- Spectrum locus of r distinct actual points in the same constructible
fiber. All r labels are constrained by the original locus s, and each
pair of different labels differs in at least one actual coordinate.
The finite unions of basic opens are essential: no multiplicities or
assumed injectivity of a projection are substituted. -/
def distinctWitnessLocus {n m:ℕ} (r:ℕ)
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))):
    Set (PrimeSpectrum (MvPolynomial (Fin (r*n)⊕Fin m) ℂ)) :=
  (⋂ i:Fin r,PrimeSpectrum.comap (MvPolynomial.rename (chooseWitnessVar (n:=n) (m:=m) i)).toRingHom ⁻¹' s)
    ∩ ⋂ p:{p:Fin r×Fin r // p.1≠p.2},⋃ j:Fin n,
      (↑(PrimeSpectrum.basicOpen ((MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.1,j))) : MvPolynomial (Fin (r*n)⊕Fin m) ℂ)-
        MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.2,j))))) : Set (PrimeSpectrum (MvPolynomial (Fin (r*n)⊕Fin m) ℂ)))

theorem distinctWitnessLocus_constructible {n m:ℕ} (r:ℕ)
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))) (hs:IsConstructible s):
    IsConstructible (distinctWitnessLocus r s) := by
  unfold distinctWitnessLocus
  exact (IsConstructible.iInter (fun i=>actual_constructible_comap_preimage _ hs)).inter
    (IsConstructible.iInter (fun p=>IsConstructible.iUnion (fun j=>PrimeSpectrum.isConstructible_basicOpen)))

theorem distinctWitnessLocus_eval {r n m:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ)))
    (z:ComplexCoords (r*n)) (x:ComplexCoords m):
    coordEvalSpec (Sum.elim z x)∈distinctWitnessLocus r s ↔
      (∀ i:Fin r,coordEvalSpec (Sum.elim (witnessCoords z i) x)∈s) ∧
      Function.Injective (witnessCoords (r:=r) (n:=n) z) := by
  unfold distinctWitnessLocus
  rw [Set.mem_inter_iff]
  have hA:(coordEvalSpec (Sum.elim z x)∈
      ⋂ i:Fin r,PrimeSpectrum.comap (MvPolynomial.rename (chooseWitnessVar (n:=n) (m:=m) i)).toRingHom ⁻¹' s) ↔
      ∀ i:Fin r,coordEvalSpec (Sum.elim (witnessCoords z i) x)∈s := by
    simp only [Set.mem_iInter,Set.mem_preimage,coordEvalSpec_rename,chooseWitnessVar_eval]
  rw [hA,Set.mem_iInter]
  constructor
  · rintro ⟨ha,H⟩
    refine ⟨ha,?_⟩
    intro i j h
    by_contra hne
    obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (H ⟨(i,j),hne⟩)
    change MvPolynomial.eval (Sum.elim z x)
      (MvPolynomial.X (Sum.inl (finProdFinEquiv (i,k)))-
       MvPolynomial.X (Sum.inl (finProdFinEquiv (j,k))))≠0 at hk
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X] at hk
    exact hk (sub_eq_zero.mpr (congrFun h k))
  · rintro ⟨ha,H⟩
    refine ⟨ha,?_⟩
    intro p
    apply Set.mem_iUnion.mpr
    obtain ⟨k,hk⟩:∃ k:Fin n,witnessCoords z p.1.1 k≠witnessCoords z p.1.2 k:=by
      by_contra hno
      have he:∀ k:Fin n,witnessCoords z p.1.1 k=witnessCoords z p.1.2 k:=by
        intro k
        by_contra hne
        exact hno ⟨k,hne⟩
      exact p.2 (H (funext he))
    refine ⟨k,?_⟩
    change MvPolynomial.eval (Sum.elim z x)
      (MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.1,k)))-
       MvPolynomial.X (Sum.inl (finProdFinEquiv (p.1.2,k))))≠0
    rw [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_X]
    exact sub_ne_zero.mpr hk

/-- Encode any r-tuple of complex points by the genuine joint coordinate
parameter. This is an exact bijective indexing convention. -/
def packWitness {r n:ℕ} (w:Fin r → ComplexCoords n):ComplexCoords (r*n):=
  fun j=>w (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

theorem witnessCoords_pack {r n:ℕ} (w:Fin r → ComplexCoords n):
    witnessCoords (packWitness w)=w:=by
  funext i j
  simp [witnessCoords,packWitness]

/-- Finite cardinal bound iff there are no B+1 distinct points in the set. -/
theorem finite_ncard_le_iff_no_many {α:Type*} [Nonempty α] (S:Set α) (B:ℕ):
    S.Finite∧S.ncard≤B ↔
      ¬∃ f:Fin (B+1)→α,(∀ i,f i∈S)∧Function.Injective f := by
  rw [←Set.encard_le_coe_iff_finite_ncard_le]
  constructor
  · intro h
    rintro ⟨f,hf,hi⟩
    have H:Set.encard (Set.univ:Set (Fin (B+1)))≤S.encard:=
      Set.encard_le_encard_of_injOn (fun i _=>hf i) hi.injOn
    have hB:(B+1:ℕ∞)≤S.encard:=by simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using H
    exact (not_le_of_gt (show (B:ℕ∞)<(B+1:ℕ∞) by exact_mod_cast Nat.lt_succ_self B)) (hB.trans h)
  · intro h
    by_contra hnot
    have H:=lt_of_not_ge hnot
    have hlarge:(B+1:ℕ∞)≤S.encard:=by
      by_cases hS:S.Finite
      · have hn:B<S.ncard:=by
          rw [←hS.cast_ncard_eq] at H
          exact_mod_cast H
        rw [←hS.cast_ncard_eq]
        exact_mod_cast Nat.succ_le_of_lt hn
      · rw [Set.Infinite.encard_eq (show S.Infinite from hS)]
        exact le_top
    have Hle:Set.encard (Set.univ:Set (Fin (B+1)))≤S.encard:=by simpa [Set.encard_univ,ENat.card_eq_coe_fintype_card] using hlarge
    obtain ⟨f,hf,hi⟩:=
      (Set.finite_univ:Set.Finite (Set.univ:Set (Fin (B+1)))).exists_injOn_of_encard_le Hle
    exact h ⟨f,fun i=>hf (Set.mem_univ i),fun i j he=>hi (Set.mem_univ i) (Set.mem_univ j) he⟩

/-- Generic complex fiber cardinal bound for a real-parameter constructible
family: a finite bound on a nonempty real Euclidean open set is inherited
by all complex parameters outside one nonzero polynomial gate. -/
theorem actual_constructible_generic_fiber_bound {m n:ℕ}
    (s:Set (PrimeSpectrum (MvPolynomial (Fin n⊕Fin m) ℂ))) (hs:IsConstructible s)
    (B:ℕ) (U:Set (RealCoords m)) (hU:IsOpen U) (hUn:U.Nonempty)
    (hgood:∀ x∈U,({y:ComplexCoords n|coordEvalSpec (Sum.elim y (realEmbed x))∈s}).Finite ∧
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y (realEmbed x))∈s}).ncard≤B):
    ∃ H:CoordRing m,H≠0∧∀ x:ComplexCoords m,MvPolynomial.eval x H≠0→
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y x)∈s}).Finite ∧
      ({y:ComplexCoords n|coordEvalSpec (Sum.elim y x)∈s}).ncard≤B := by
  let S:=distinctWitnessLocus (B+1) s
  have hS:IsConstructible S:=distinctWitnessLocus_constructible _ _ hs
  obtain ⟨H,hH,Hgate⟩:=actual_constructible_projection_real_open_gate S hS U hU hUn
    (fun x hx z hz=>by
      obtain ⟨ha,hi⟩:=(distinctWitnessLocus_eval s z (realEmbed x)).mp hz
      exact (finite_ncard_le_iff_no_many _ _).mp (hgood x hx) ⟨_,ha,hi⟩)
  refine ⟨H,hH,fun x hx=>(finite_ncard_le_iff_no_many _ _).mpr ?_⟩
  rintro ⟨w,hw,hi⟩
  let z:=packWitness w
  have hz:coordEvalSpec (Sum.elim z x)∈S:=
    (distinctWitnessLocus_eval s z x).mpr (by rw [show witnessCoords z=w from witnessCoords_pack w]; exact ⟨hw,hi⟩)
  exact hx (Hgate x z hz)

end
end R163.Actual

end
