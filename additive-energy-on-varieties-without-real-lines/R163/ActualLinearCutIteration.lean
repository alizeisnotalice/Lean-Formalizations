module

public import R163.ActualConstructibleGate
public import R163.ActualWallBudgetCoarse
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! ## R163.ActualProjectiveSectionConstructible -/

@[expose] public section

/-! Actual projective sections form a constructible family. In particular
a uniform cardinal bound on any nonempty real Euclidean open box of
complementary hyperplane coefficients suffices for the original projective
degree bound, with a nonzero complex polynomial gate. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 100000

theorem mvPolynomial_spec_zeroLocus_constructible {ι:Type*} [Finite ι]
    (S:Set (MvPolynomial ι ℂ)):
    IsConstructible (PrimeSpectrum.zeroLocus S) := by
  have hf:(Ideal.span S).FG:=IsNoetherian.noetherian _
  rw [←PrimeSpectrum.zeroLocus_span,←isConstructible_compl]
  exact (PrimeSpectrum.isRetrocompact_zeroLocus_compl_of_fg hf).isConstructible
    (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

def projectiveNormalizedLocus (n:ℕ):Set (PrimeSpectrum (CoordRing (n+1))):=
  ⋃ i:Fin (n+1),PrimeSpectrum.zeroLocus ({MvPolynomial.X i-1} ∪
    {p |∃ j:Fin (n+1), j < i ∧ p=MvPolynomial.X j})

theorem projectiveNormalizedLocus_constructible (n:ℕ):
    IsConstructible (projectiveNormalizedLocus n) := by
  unfold projectiveNormalizedLocus
  exact IsConstructible.iUnion (fun i=>mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveNormalizedLocus_eval {n:ℕ} (z:ComplexCoords (n+1)):
    coordEvalSpec z∈projectiveNormalizedLocus n ↔ ProjectiveNormalized z := by
  unfold projectiveNormalizedLocus ProjectiveNormalized
  simp only [Set.mem_iUnion,PrimeSpectrum.mem_zeroLocus,Set.union_subset_iff,
    Set.singleton_subset_iff,coordEvalSpec_mem,map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero]
  constructor
  · rintro ⟨i,hi,hz⟩
    have hi' : MvPolynomial.eval z (MvPolynomial.X i-1)=0 := hi
    rw [map_sub,MvPolynomial.eval_X,map_one,sub_eq_zero] at hi'
    exact ⟨i,hi',fun j hj=>by
      have H := hz (show MvPolynomial.X j ∈ {p|∃ j:Fin (n+1),j < i ∧ p=MvPolynomial.X j}
        from ⟨j,hj,rfl⟩)
      change MvPolynomial.eval z (MvPolynomial.X j)=0 at H
      simpa using H⟩
  · rintro ⟨i,hi,hz⟩
    refine ⟨i,?_,?_⟩
    · change MvPolynomial.eval z (MvPolynomial.X i-1)=0
      simp [hi]
    · rintro _ ⟨j,hj,rfl⟩
      change MvPolynomial.eval z (MvPolynomial.X j)=0
      simpa using hz j hj

/-- The actual homogeneous equations vanishing on the affine image. -/
def projectiveHomogeneousEquations {n:ℕ} (V:Set (ComplexCoords n)):Set (CoordRing (n+1)):=
  {p|∃ m:ℕ,p.IsHomogeneous m ∧
    ∀ x∈V,MvPolynomial.eval (Fin.cons (α:=fun _=>ℂ) 1 x) p=0}

def projectiveClosureLocus {n:ℕ} (V:Set (ComplexCoords n)):
    Set (PrimeSpectrum (CoordRing (n+1))) :=
  projectiveNormalizedLocus n ∩ PrimeSpectrum.zeroLocus (projectiveHomogeneousEquations V)

theorem projectiveClosureLocus_constructible {n:ℕ} (V:Set (ComplexCoords n)):
    IsConstructible (projectiveClosureLocus V) :=
  (projectiveNormalizedLocus_constructible n).inter (mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveClosureLocus_eval {n:ℕ} (V:Set (ComplexCoords n)) (z:ComplexCoords (n+1)):
    coordEvalSpec z∈projectiveClosureLocus V ↔ z∈actualProjectiveClosure V := by
  unfold projectiveClosureLocus actualProjectiveClosure
  rw [Set.mem_inter_iff,projectiveNormalizedLocus_eval,PrimeSpectrum.mem_zeroLocus]
  constructor
  · rintro ⟨hn,hz⟩
    exact ⟨hn,fun m H hH hzero=>hz ⟨m,hH,hzero⟩⟩
  · rintro ⟨hn,hz⟩
    refine ⟨hn,?_⟩
    intro H hH
    obtain ⟨m,hm,hzero⟩:=hH
    exact hz m H hm hzero

/-- Inverse of the section-parameter vectorization. -/
def sectionMatrix {n d:ℕ} (y:ComplexCoords (d*(n+1))):
    Fin d → ComplexCoords (n+1):=
  fun i j=>y (finProdFinEquiv (i,j))

theorem sectionMatrix_parameters {n d:ℕ} (C:Fin d → ComplexCoords (n+1)):
    sectionMatrix (sectionParameters C)=C := by
  funext i j
  simp [sectionMatrix,sectionParameters]

/-- Polynomial for one hyperplane equation, jointly in the actual witness
and the actual flattened matrix parameters. -/
def sectionEquation {n d:ℕ} (i:Fin d):
    MvPolynomial (Fin (n+1) ⊕ Fin (d*(n+1))) ℂ :=
  ∑ j:Fin (n+1),MvPolynomial.X (Sum.inr (finProdFinEquiv (i,j)))*MvPolynomial.X (Sum.inl j)

theorem sectionEquation_eval {n d:ℕ} (z:ComplexCoords (n+1))
    (y:ComplexCoords (d*(n+1))) (i:Fin d):
    MvPolynomial.eval (Sum.elim z y) (sectionEquation i)=
      ∑ j:Fin (n+1),sectionMatrix y i j*z j := by
  simp [sectionEquation,sectionMatrix,map_sum]

/-- The exact projective section family viewed as a constructible subset of
the spectrum of the joint witness/section-coefficient ring. -/
def projectiveSectionLocus {n d:ℕ} (V:Set (ComplexCoords n)):
    Set (PrimeSpectrum (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ)) :=
  (PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom ⁻¹' projectiveClosureLocus V)
    ∩PrimeSpectrum.zeroLocus (Set.range (sectionEquation (n:=n) (d:=d)))

theorem projectiveSectionLocus_constructible {n d:ℕ} (V:Set (ComplexCoords n)):
    IsConstructible (projectiveSectionLocus (d:=d) V) :=
  (actual_constructible_comap_preimage _ (projectiveClosureLocus_constructible V)).inter
    (mvPolynomial_spec_zeroLocus_constructible _)

theorem projectiveSectionLocus_eval {n d:ℕ} (V:Set (ComplexCoords n))
    (z:ComplexCoords (n+1)) (y:ComplexCoords (d*(n+1))):
    coordEvalSpec (Sum.elim z y)∈projectiveSectionLocus (d:=d) V ↔
      z∈projectiveSection V (sectionMatrix y) := by
  unfold projectiveSectionLocus projectiveSection
  rw [Set.mem_inter_iff,Set.mem_preimage,coordEvalSpec_rename]
  have he:(Sum.elim z y)∘Sum.inl=z:=rfl
  rw [he,projectiveClosureLocus_eval,PrimeSpectrum.mem_zeroLocus]
  simp only [Set.range_subset_iff]
  change (z∈actualProjectiveClosure V ∧ ∀ i:Fin d,
    MvPolynomial.eval (Sum.elim z y) (sectionEquation i)=0) ↔
      z∈actualProjectiveClosure V ∧ ∀ i:Fin d,∑ j,sectionMatrix y i j*z j=0
  simp only [sectionEquation_eval]

/-- Exact original generic projective degree gate from a genuine real
Euclidean open patch of sections. It does not assume all affine
projections are uniformly finite; it concerns projective sections of
the actual homogeneous closure and arbitrary complex coefficients
off the proven nonzero polynomial gate. -/
theorem projective_degree_of_real_open_sections {n d B:ℕ} {V:Set (ComplexCoords n)}
    (U:Set (RealCoords (d*(n+1)))) (hU:IsOpen U) (hUn:U.Nonempty)
    (H:∀ y∈U,(projectiveSection V (sectionMatrix (realEmbed y))).Finite∧
      (projectiveSection V (sectionMatrix (realEmbed y))).ncard≤B):
    ProjectiveDegreeLE V d B := by
  let s:=projectiveSectionLocus (d:=d) V
  have hs:=projectiveSectionLocus_constructible (d:=d) V
  have he:∀ y:ComplexCoords (d*(n+1)),
      {z:ComplexCoords (n+1)|coordEvalSpec (Sum.elim z y)∈s}=
      projectiveSection V (sectionMatrix y):=fun y=>Set.ext (fun z=>projectiveSectionLocus_eval V z y)
  obtain ⟨G,hG,hbound⟩:=actual_constructible_generic_fiber_bound s hs B U hU hUn (fun y hy=>by
    rw [he]
    exact H y hy)
  refine ⟨G,hG,fun C hC=>?_⟩
  have h:=hbound (sectionParameters C) hC
  rw [he,sectionMatrix_parameters] at h
  exact h

end
end R163.Actual

end

/-! ## R163.ActualProjectiveCenter -/

@[expose] public section

/-! Actual affine homogenization and unnormalized projective cone. -/
namespace R163.Actual
open Set Ideal MvPolynomial Matrix
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def affineHomogenize {n:ℕ} (p:CoordRing n):CoordRing (n+1):=
  ∑ r ∈ Finset.range (p.totalDegree+1),
    MvPolynomial.X 0^(p.totalDegree-r) *
      MvPolynomial.rename Fin.succ (homogeneousComponent r p)

theorem affineHomogenize_homogeneous {n:ℕ} (p:CoordRing n):
    (affineHomogenize p).IsHomogeneous p.totalDegree := by
  apply IsHomogeneous.sum
  intro r hr
  have hle:r≤p.totalDegree:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h: p.totalDegree-r+r=p.totalDegree:=Nat.sub_add_cancel hle
  have hh := (MvPolynomial.isHomogeneous_X_pow (R:=ℂ) (0:Fin (n+1)) (p.totalDegree-r)).mul
    ((homogeneousComponent_isHomogeneous r p).rename_isHomogeneous (f:=Fin.succ))
  simpa only [h] using hh

theorem affineHomogenize_eval_one {n:ℕ} (p:CoordRing n) (x:ComplexCoords n):
    MvPolynomial.eval (Fin.cons (1:ℂ) x) (affineHomogenize p)=MvPolynomial.eval x p := by
  simp only [affineHomogenize,map_sum,map_mul,map_pow,MvPolynomial.eval_X,Fin.cons_zero,
    one_pow,one_mul,MvPolynomial.eval_rename]
  change (∑ r∈Finset.range (p.totalDegree+1),
    MvPolynomial.eval x (homogeneousComponent r p))=_
  rw [←map_sum,sum_homogeneousComponent]

theorem affineHomogenize_eval_zero {n:ℕ} (p:CoordRing n) (x:ComplexCoords n):
    MvPolynomial.eval (Fin.cons (0:ℂ) x) (affineHomogenize p)=
      MvPolynomial.eval x (homogeneousComponent p.totalDegree p) := by
  simp only [affineHomogenize,map_sum,map_mul,map_pow,MvPolynomial.eval_X,Fin.cons_zero,
    MvPolynomial.eval_rename]
  rw [Finset.sum_eq_single p.totalDegree]
  · simp <;> rfl
  · intro r hr hne
    have hlt:r<p.totalDegree:=lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt),zero_mul]
  · simp

def ProjectiveConePred {n:ℕ} (V:Set (ComplexCoords n)) (z:ComplexCoords (n+1)):Prop:=
  ∀ (m:ℕ) (H: CoordRing (n+1)), H.IsHomogeneous m →
    (∀ x∈V,MvPolynomial.eval (Fin.cons (1:ℂ) x) H=0) → MvPolynomial.eval z H=0

theorem projective_cone_affine_iff {n:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (x:ComplexCoords n):
    ProjectiveConePred V (Fin.cons (1:ℂ) x) ↔ x∈V := by
  constructor
  · intro hx
    rw [hV]
    intro p hp
    have h:=hx p.totalDegree (affineHomogenize p) (affineHomogenize_homogeneous p)
      (by intro y hy; rw [affineHomogenize_eval_one];exact hp y hy)
    rwa [affineHomogenize_eval_one] at h
  · intro hx m H hH hzero
    exact hzero x hx

theorem homogeneous_eval_smul {n m:ℕ} {p:CoordRing n} (hp:p.IsHomogeneous m)
    (t:ℂ) (x:ComplexCoords n):
    MvPolynomial.eval (t • x) p=t^m*MvPolynomial.eval x p := by
  rw [←p.support_sum_monomial_coeff]
  simp only [map_sum,Finset.mul_sum,MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  have he:d.sum (fun _ e=>e)=m:=by
    have h:=hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] using h
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have he' : (∑ i:Fin n,d i)=m:=by
    rw [←he]; exact (Finsupp.sum_fintype d (fun (_:Fin n) e=>e) (fun _=>rfl)).symm
  rw [he'];ring

theorem linearComponentPoly_homogeneous {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k) (i:Fin k):
    (linearComponentPoly π i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j hj
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem complexLinearPullback_homogeneous {n k m:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    {q:CoordRing k} (hq:q.IsHomogeneous m): (complexLinearPullback π q).IsHomogeneous m := by
  unfold complexLinearPullback
  simpa only [one_mul] using hq.aeval (linearComponentPoly π) (linearComponentPoly_homogeneous π)

def projectiveLinearLift {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k):
    ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (k+1) where
  toFun z:=Fin.cons (z 0) (π (Fin.tail z))
  map_add' x y:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun (map_add π (Fin.tail x) (Fin.tail y)) j
  map_smul' t x:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun (map_smul π t (Fin.tail x)) j

theorem projectiveLinearLift_cons {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (a:ℂ) (x:ComplexCoords n):
    projectiveLinearLift π (Fin.cons a x)=Fin.cons a (π x) := rfl

theorem projective_cone_linear_image {n k:ℕ} {V:Set (ComplexCoords n)}
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k) {z:ComplexCoords (n+1)}
    (hz:ProjectiveConePred V z):
    ProjectiveConePred (π '' V) (projectiveLinearLift π z) := by
  intro m H hH hzero
  rw [←complexLinearPullback_eval]
  apply hz m _ (complexLinearPullback_homogeneous _ hH)
  intro x hx
  rw [complexLinearPullback_eval,projectiveLinearLift_cons]
  exact hzero (π x) ⟨x,hx,rfl⟩

/-- For a genuine real monic elimination direction, the associated line
at infinity has no nonzero element in the actual projective cone. -/
theorem actual_monic_center_avoids {n:ℕ} {V:Set (ComplexCoords (n+1))}
    {p:CoordRing (n+1)} (hp:p∈MvPolynomial.vanishingIdeal ℂ V)
    (c:RealCoords (n+1)) (hc:c 0≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0)
    {x:ComplexCoords (n+1)} (hx:ProjectiveConePred V (Fin.cons (0:ℂ) x))
    (hπ:hypersurfaceFiberLine c x=0): x=0 := by
  have h:=hx p.totalDegree (affineHomogenize p) (affineHomogenize_homogeneous p)
    (by intro z hz; rw [affineHomogenize_eval_one];exact hp z hz)
  rw [affineHomogenize_eval_zero] at h
  have hcx:x=(x 0/(c 0:ℂ)) • realEmbed c:=by
    conv_lhs => rw [hypersurfaceFiberLine_reconstruct hc hπ]
    funext i
    cases i using Fin.cases <;> simp [Pi.smul_apply,smul_eq_mul,realEmbed,mul_comm]
  rw [hcx,homogeneous_eval_smul (homogeneousComponent_isHomogeneous p.totalDegree p)] at h
  have hscalar:(x 0/(c 0:ℂ))^p.totalDegree=0:= (mul_eq_zero.mp h).resolve_right htop
  have hzero:x 0/(c 0:ℂ)=0:=by
    by_contra hn
    exact pow_ne_zero _ hn hscalar
  exact hcx.trans (by rw [hzero,zero_smul])

/-! Dense avoidance of actual projective centers by monic elimination. -/
theorem actual_projective_centers_dense (n k:ℕ) {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (U:Set (Fin k→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty) :
    ∃ (M:Fin k→RealCoords n),M∈U∧
      ∀ x:ComplexCoords n, ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0 := by
  induction n generalizing k with
  | zero =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    have hk:k=0:=by omega
    subst k
    obtain ⟨M,hM⟩:=hne
    exact ⟨M,hM,fun x _ _=>Subsingleton.elim x 0⟩
  | succ n ih =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    by_cases hk:k=n+1
    · subst k
      obtain ⟨M,hM,hdet⟩:=dense_nonsingular_minor _root_.id Function.injective_id U hU hne
      let A:Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=fun i j=>(M i j:ℂ)
      have hA : A.det≠0:=by
        have H:Complex.ofRealHom.mapMatrix (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=A:=rfl
        intro h
        apply hdet
        apply Complex.ofReal_injective
        change Complex.ofRealHom (Matrix.det (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ))=0
        exact (Complex.ofRealHom.map_det (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)).trans ((congrArg Matrix.det H).trans h)
      have hAi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)
      refine ⟨M,hM,?_⟩
      intro x hx hMx
      apply hAi
      change complexMatrixProjection M x=complexMatrixProjection M 0
      rw [hMx,map_zero]
    · have hkle:k≤n:=by omega
      let e:Fin k→Fin n:=Fin.castLE hkle
      have hei:Function.Injective e:=Fin.castLE_injective hkle
      obtain ⟨M0,hM0,hdet⟩:=dense_nonsingular_minor (Fin.succ ∘ e) (fun i j h=>hei (Fin.ext (by have hh:=congrArg Fin.val h; simp only [Function.comp_apply,Fin.val_succ] at hh;omega))) U hU hne
      let T:Fin k→RealCoords n:=fun i j=>M0 i j.succ
      have hs:Function.Surjective (realMatrixProjection T):=real_minor_surjectivity hei T hdet
      obtain ⟨z,hz⟩:=hs (fun i=> -(M0 i 0))
      let c0:RealCoords (n+1):=Fin.cons 1 z
      let F (c:RealCoords (n+1)):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (T i)
      have hF0:F c0=M0:=by
        funext i j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero,c0,Fin.cons_succ,div_one]
          exact neg_eq_iff_eq_neg.mpr (congrFun hz i)
        | succ j => rfl
      have hc0:c0 0≠0:=by simp [c0]
      have hcont:ContinuousAt F c0:=by
        apply continuousAt_pi.mpr; intro i
        apply continuousAt_pi.mpr; intro j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero]
          simp_rw [←Finset.sum_div]
          exact (((continuous_finsetSum _ (fun l _ => continuous_const.mul (continuous_apply l.succ))).continuousAt).div (continuous_apply 0).continuousAt hc0).neg
        | succ j => exact continuousAt_const
      have hpre:F⁻¹'U∈𝓝 c0:=hcont (hU.mem_nhds (by rwa [hF0]))
      obtain ⟨W,hWsub,hWopen,hcW⟩:=mem_nhds_iff.mp hpre
      have hIn:(MvPolynomial.vanishingIdeal ℂ V)≠⊥:=by
        intro he
        have hVu:V=univ:=by rw [hV.1,he,MvPolynomial.zeroLocus_bot];rfl
        have hdim:complexDimension V=((n+1:ℕ):WithBot ℕ∞):=by
          rw [hVu]
          change ringKrullDim (CoordRing (n+1)⧸MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords (n+1))))=_
          rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
        rw [hd] at hdim
        exact hk (by exact_mod_cast hdim)
      obtain ⟨p,hp,hp0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hIn
      obtain ⟨c,hcW',hc,htop⟩:=exists_real_linear_direction_in_open hp0 W hWopen ⟨c0,hcW⟩
      have hFc:F c∈U:=hWsub hcW'
      let W' := (hypersurfaceFiberLine c) '' V
      have hW':IsIrreducibleAlgebraic W'∧complexDimension W'=(k:WithBot ℕ∞):=
        actual_monic_projection_image hV hd hp c hc htop
      let G (M:Fin k→RealCoords n):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (M i)
      have hG:Continuous G:=by
        apply continuous_pi;intro i;apply continuous_pi;intro j
        cases j using Fin.cases with
        | zero =>
          simp only [G,elimLiftRow,Fin.cons_zero]
          exact (continuous_finsetSum _ (fun l _ => ((((continuous_apply l).comp (continuous_apply i)).mul continuous_const).div_const _))).neg
        | succ j => exact (continuous_apply j).comp (continuous_apply i)
      obtain ⟨M,hMU,hcenter⟩:=ih k hW'.1 hW'.2 (G⁻¹'U) (hG.isOpen_preimage _ hU) ⟨T,hFc⟩
      refine ⟨G M,hMU,?_⟩
      intro x hx hMx
      have hCone:=projective_cone_linear_image (hypersurfaceFiberLine c) hx
      rw [projectiveLinearLift_cons] at hCone
      have hzero:complexMatrixProjection M (hypersurfaceFiberLine c x)=0:=by
        change complexMatrixProjection (fun i=>elimLiftRow c (M i)) x=0 at hMx
        rwa [complexMatrixProjection_lift] at hMx
      exact actual_monic_center_avoids hp c (hc 0) htop hx (hcenter _ hCone hzero)


theorem actual_projective_centers_aux_closed {n:ℕ} (V:Set (ComplexCoords n)):
    IsClosed {x:ComplexCoords n | ProjectiveConePred V (Fin.cons 0 x)} := by
  have he : {x:ComplexCoords n | ProjectiveConePred V (Fin.cons 0 x)} =
      ⋂ (m:ℕ) (H:CoordRing (n+1)) (_:H.IsHomogeneous m)
        (_:∀ z∈V,MvPolynomial.eval (Fin.cons (1:ℂ) z) H=0),
        {x:ComplexCoords n | MvPolynomial.eval (Fin.cons (0:ℂ) x) H=0} := by
    ext x; simp [ProjectiveConePred]
  rw [he]
  refine isClosed_iInter (fun m=>isClosed_iInter (fun H=>isClosed_iInter (fun hH=>isClosed_iInter (fun hV=>?_))))
  have hc:Continuous (fun x:ComplexCoords n=>(Fin.cons (0:ℂ) x:ComplexCoords (n+1))):=by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero=>exact continuous_const
    | succ j=>exact continuous_apply j
  exact isClosed_eq ((MvPolynomial.continuous_eval H).comp hc) continuous_const

theorem projective_cone_smul {n:ℕ} {V:Set (ComplexCoords n)} {z:ComplexCoords (n+1)}
    (hz:ProjectiveConePred V z) (t:ℂ): ProjectiveConePred V (t • z) := by
  intro m H hH hzero
  rw [homogeneous_eval_smul hH,hz m H hH hzero,mul_zero]

theorem actual_projective_center_open {n k:ℕ} (V:Set (ComplexCoords n)):
    IsOpen {M:Fin k→RealCoords n | ∀ x:ComplexCoords n,
      ProjectiveConePred V (Fin.cons 0 x) → complexMatrixProjection M x=0 → x=0} := by
  let S:Set (ComplexCoords n):={x|ProjectiveConePred V (Fin.cons 0 x)} ∩ Metric.sphere 0 1
  have hS:IsCompact S:=(isCompact_sphere 0 1).of_isClosed_subset
    ((actual_projective_centers_aux_closed V).inter Metric.isClosed_sphere) inter_subset_right
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp hS
  let T:Set ((Fin k→RealCoords n)×S):={p|complexMatrixProjection p.1 p.2.1=0}
  have hc:Continuous (fun p:(Fin k→RealCoords n)×S=>complexMatrixProjection p.1 p.2.1) := by
    apply continuous_pi
    intro i
    change Continuous (fun p:(Fin k→RealCoords n)×S=>∑ j:Fin n,(p.1 i j:ℂ)*p.2.1 j)
    apply continuous_finsetSum
    intro j _
    exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  have hT:IsClosed T:=isClosed_eq hc continuous_const
  have hclosed:IsClosed ((Prod.fst:(Fin k→RealCoords n)×S→(Fin k→RealCoords n)) '' T):=
    isClosedMap_fst_of_compactSpace _ hT
  convert hclosed.isOpen_compl using 1
  ext M
  change (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x)→complexMatrixProjection M x=0→x=0) ↔ _
  constructor
  · intro H hM
    obtain ⟨⟨M',w⟩,hw,rfl⟩:=hM
    have hw0:=H w.1 w.2.1 hw
    have hs:=w.2.2
    simp [hw0] at hs
  · intro H x hx hMx
    by_contra hne
    let t:ℂ:=((‖x‖)⁻¹:ℝ)
    let w:ComplexCoords n:=t • x
    have hwcone:ProjectiveConePred V (Fin.cons 0 w):=by
      have Ht:=projective_cone_smul hx t
      have he:t • (Fin.cons (0:ℂ) x:ComplexCoords (n+1))=Fin.cons 0 w:=by
        funext j
        cases j using Fin.cases <;> simp [w,Pi.smul_apply]
      rwa [he] at Ht
    have hws:w∈Metric.sphere 0 1:=by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul]
      have hp:0<‖x‖:=norm_pos_iff.mpr hne
      have htn:‖t‖=‖x‖⁻¹:=by simp [t,abs_of_nonneg (le_of_lt hp)]
      rw [htn,inv_mul_cancel₀ (ne_of_gt hp)]
    let wS:S:=⟨w,⟨hwcone,hws⟩⟩
    apply H
    refine ⟨(M,wS),?_,rfl⟩
    change complexMatrixProjection M (t • x)=0
    rw [map_smul,hMx,smul_zero]

theorem actual_projective_section_affine_eq {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (M:Fin k→RealCoords n)
    (hM:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (y:ComplexCoords k):
    projectiveSection V (affineSectionParameters M y)=
      (fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' (V∩(complexMatrixProjection M)⁻¹'{y}) := by
  ext z
  constructor
  · intro hz
    have hz0:z 0≠0:=by
      intro hzero
      have he:z=Fin.cons (0:ℂ) (Fin.tail z):=by rw [←hzero];exact (Fin.cons_self_tail z).symm
      have hCone:ProjectiveConePred V (Fin.cons (0:ℂ) (Fin.tail z)):=he ▸ hz.1.2
      have hkernel:complexMatrixProjection M (Fin.tail z)=0:=by
        funext i
        have h:=hz.2 i
        rw [he,Fin.sum_univ_succ] at h
        simpa [affineSectionParameters,realEmbed,complexMatrixProjection] using h
      have htail:=hM _ hCone hkernel
      have hnz: z=0:=by rw [he,htail];funext i;cases i using Fin.cases <;> rfl
      exact normalized_projective_nonzero hz.1.1 hnz
    have hz1:z 0=1:=by
      obtain ⟨i,hi,hiz⟩:=hz.1.1
      have he:i=0:=by
        by_contra hn; exact hz0 (hiz 0 (Fin.pos_iff_ne_zero.mpr hn))
      rwa [he] at hi
    have he:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←hz1];exact (Fin.cons_self_tail z).symm
    have hCone:ProjectiveConePred V (Fin.cons (1:ℂ) (Fin.tail z)):=he ▸ hz.1.2
    refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp hCone,?_⟩,he.symm⟩
    change complexMatrixProjection M (Fin.tail z)=y
    funext i
    have h:=hz.2 i
    rw [he,Fin.sum_univ_succ] at h
    simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one] at h
    change (∑ j:Fin n,(M i j:ℂ)*Fin.tail z j)=y i
    change -y i + (∑ j:Fin n,(M i j:ℂ)*Fin.tail z j)=0 at h
    linear_combination h
  · rintro ⟨x,hx,rfl⟩
    refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
    intro i
    rw [Fin.sum_univ_succ]
    simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one]
    have H:=congrFun (show complexMatrixProjection M x=y from hx.2) i
    change -y i + (∑ j:Fin n,(M i j:ℂ)*x j)=0
    change (∑ j:Fin n,(M i j:ℂ)*x j)=y i at H
    linear_combination H

end
end R163.Actual

end

/-! ## R163.ActualArbitraryCutPurity -/

@[expose] public section

/-! Actual irreducible components of an arbitrary proper principal cut
have pure codimension one, rather than merely a dimension upper bound. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem finite_normalization_arbitrary_minprime_dim {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V)
    (g:CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V))
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    {F:CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V} (hF:F≠0)
    {P:Ideal (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)} (hP:P∈(Ideal.span {F}).minimalPrimes) :
    ringKrullDim ((CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)⧸P)=(k:WithBot ℕ∞) := by
  let R:=CoordRing (k+1)
  let S:=CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V
  letI : (MvPolynomial.vanishingIdeal ℂ V).IsPrime:=hV.2
  letI : IsDomain S:=Ideal.Quotient.isDomain _
  letI : Algebra R S:=g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=R) (A:=S) (fun a=>(g.commutes a).symm)
  letI : NoZeroSMulDivisors R S:=⟨fun {r x} h=>by
    rw [Algebra.smul_def] at h
    exact (mul_eq_zero.mp h).imp (fun hr=>hgi (hr.trans (map_zero (algebraMap R S)).symm)) id⟩
  letI : Algebra.IsIntegral R S:=⟨hgin⟩
  letI : Algebra.FiniteType R S:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  letI : Module.Finite R S:=Algebra.IsIntegral.finite
  letI : Algebra.HasGoingDown R S:=actual_goingDown_integrallyClosed R S
  letI : StrongNormalizationMonoid R:=UniqueFactorizationMonoid.normalizationMonoid
  haveI : P.IsPrime:=hP.1.1
  have hP0:P≠⊥:=by
    intro he
    have hFmem:=hP.1.2 (Ideal.subset_span (mem_singleton F))
    rw [he,Ideal.mem_bot] at hFmem
    exact hF hFmem
  let q:=P.comap (algebraMap R S)
  haveI:q.IsPrime:=Ideal.comap_isPrime _ _
  have hq0:q≠⊥:=by
    have hlt:(⊥:Ideal S)<P:=bot_lt_iff_ne_bot.mpr hP0
    have hcomp:=integral_comap_strictMono (algebraMap R S) hgin
      (show (⟨⊥,(by infer_instance)⟩:PrimeSpectrum S)<⟨P,hP.1.1⟩ from hlt)
    change (⊥:Ideal S).comap (algebraMap R S)<q at hcomp
    rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hgi] at hcomp
    exact bot_lt_iff_ne_bot.mp hcomp
  obtain ⟨p,hpq,hp⟩:= (show q.IsPrime from inferInstance).exists_mem_prime_of_ne_bot hq0
  let L:=Ideal.span ({p}:Set R)
  haveI:L.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hL0:L≠⊥:=by
    intro he
    have hmem:p∈L:=Ideal.subset_span (mem_singleton _)
    rw [he,Ideal.mem_bot] at hmem
    exact hp.ne_zero hmem
  have hLq:L≤q:=Ideal.span_le.mpr (singleton_subset_iff.mpr hpq)
  have heq:q=L:=by
    by_cases hne:q=L
    · exact hne
    exfalso
    have hlt:L<q:=lt_of_le_of_ne hLq (Ne.symm hne)
    haveI:P.LiesOver q:=⟨rfl⟩
    obtain ⟨P',hP'lt,hP'prime,hP'over⟩:=Ideal.exists_ideal_lt_liesOver_of_lt (R:=R) (S:=S) (p:=L) (q:=q) P hlt
    haveI:P'.IsPrime:=hP'prime
    haveI:P'.LiesOver L:=hP'over
    have hP'0:P'≠⊥:=by
      intro he
      have H: P'.comap (algebraMap R S)=L:=(P'.over_def L).symm
      rw [he,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hgi] at H
      exact hL0 H.symm
    have h1:P.height≤1:=Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have h2:P'.height<1:=(Ideal.height_le_iff.mp h1) _ hP'prime hP'lt
    letI:(⊥:Ideal S).IsPrime:=(by infer_instance)
    have H:=Ideal.height_add_one_le_of_lt_of_isPrime (I:=(⊥:Ideal S)) (J:=P') (bot_lt_iff_ne_bot.mpr hP'0)
    exact (not_le_of_gt h2) ((show (1:ℕ∞)≤(⊥:Ideal S).height+1 from by exact le_add_of_nonneg_left (zero_le)).trans H)
  let f:=Ideal.quotientMap P (algebraMap R S) le_rfl
  have hfi:Function.Injective f:=algebraMap_quotient_injective
  have hfint:f.IsIntegral:=hgin.quotient
  have he:=actual_integral_injective_dimension (R:=R⧸P.comap (algebraMap R S)) (S:=S⧸P) f hfint hfi
  change ringKrullDim (S⧸P)=ringKrullDim (R⧸q) at he
  rw [he,heq]
  exact prime_hypersurface_dim hp

theorem actual_arbitrary_cut_pure_cover {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=((k+1:ℕ):WithBot ℕ∞))
    (F:CoordRing n) (hF:F∉MvPolynomial.vanishingIdeal ℂ V) :
    ∃ (m:ℕ) (W:Fin m→Set (ComplexCoords n)),
      V∩{x|MvPolynomial.eval x F=0}=⋃ i,W i ∧
      ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(k:WithBot ℕ∞) ∧
        ∀ j:Fin m,i≠j→¬W i⊆W j := by
  let I:=MvPolynomial.vanishingIdeal ℂ V
  let S:=CoordRing n⧸I
  obtain ⟨M,hMU,g,hgi,hgin,hg⟩:=actual_normalization_dense n (k+1) hV hd univ isOpen_univ ⟨0,mem_univ _⟩
  let J:=Ideal.span ({Ideal.Quotient.mk I F}:Set S)
  let f:=Ideal.Quotient.mk I
  have hFQ:Ideal.Quotient.mk I F≠0:=fun h=>hF (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let hfin:=Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  let T:=hfin.toFinset
  let P:=fun i:Fin T.card=>(T.equivFin.symm i).val
  let W:=fun i:Fin T.card=>MvPolynomial.zeroLocus ℂ ((P i).comap f)
  have hP:∀ i,P i∈J.minimalPrimes:=fun i=>hfin.mem_toFinset.mp (T.equivFin.symm i).2
  have hW:V∩{x|MvPolynomial.eval x F=0}=MvPolynomial.zeroLocus ℂ (J.comap f):=by
    rw [show J=(span ({F}:Set (CoordRing n))).map f by simp [J,f,Ideal.map_span] <;> rfl,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ←RingHom.ker_eq_comap_bot,Ideal.mk_ker]
    ext x
    constructor
    · rintro ⟨hx,hFx⟩
      have h1:span {F}≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
        intro p hp
        rw [mem_singleton_iff.mp hp]
        change F∈MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n))
        rw [mem_complex_point_ideal]
        exact hFx)
      have h2:I≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n)):=MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (singleton_subset_iff.mpr hx)
      exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (sup_le h1 h2) (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x))
    · intro hx
      have hVx:x∈MvPolynomial.zeroLocus ℂ I:=MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_right hx
      have hFx:x∈MvPolynomial.zeroLocus ℂ (span ({F}:Set (CoordRing n))):=MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_left hx
      exact ⟨hV.1.symm ▸ hVx,hFx F (Ideal.subset_span (mem_singleton F))⟩
  refine ⟨T.card,W,?_,?_⟩
  · rw [hW]
    ext x
    constructor
    · intro hx
      let K:=MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords n))
      haveI : K.IsMaximal:=inferInstance
      have hJK:J.comap f≤K:=fun p hp=>by
        rw [mem_complex_point_ideal]
        exact hx p hp
      have hIK : I≤K := by
        apply le_trans _ hJK
        intro a ha
        change f a∈J
        rw [show f a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact J.zero_mem
      let K':=K.map f
      haveI : K'.IsPrime:=Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker];exact hIK)
      have hK' : K'.comap f=K:=by
        unfold K'
        rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr hIK]
      have hJK':J≤K' := by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact Ideal.mem_map_of_mem f (hJK hz)
      obtain ⟨P',hP',hPK⟩:=Ideal.exists_minimalPrimes_le hJK'
      let i:=T.equivFin ⟨P',hfin.mem_toFinset.mpr hP'⟩
      have he:P i=P':=by simp [P,i]
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈MvPolynomial.zeroLocus ℂ ((P i).comap f)
      rw [he]
      apply MvPolynomial.zeroLocus_anti_mono (K := ℂ) (Ideal.comap_mono hPK)
      rw [hK']
      exact MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x)
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (Ideal.comap_mono ((hP i).1.2)) hi
  · intro i
    haveI:(P i).IsPrime:=(hP i).1.1
    haveI:((P i).comap f).IsPrime:=Ideal.comap_isPrime (P i) f
    have hi : MvPolynomial.vanishingIdeal ℂ (W i)=(P i).comap f := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
    refine ⟨⟨actual_zeroLocus_algebraic _,hi.symm ▸ inferInstance⟩,?_,?_⟩
    · change ringKrullDim (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (W i))=_
      rw [hi,prime_quotient_comap_dimension I (P i) (hP i).1.1]
      exact finite_normalization_arbitrary_minprime_dim hV g hgi hgin hFQ (hP i)
    · intro j hij he
      have hsub:=MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) he
      haveI:(P j).IsPrime:=(hP j).1.1
      rw [hi,MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _] at hsub
      have hcomp:P j≤P i:=by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact hsub hz
      have heq:P i=P j:=le_antisymm ((hP i).2 (hP j).1 hcomp) hcomp
      apply hij
      apply T.equivFin.symm.injective
      exact Subtype.ext heq


theorem actual_cut_point_dimension_lower {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (F:CoordRing n) {x:ComplexCoords n} (hx:x∈V) (hFx:MvPolynomial.eval x F=0):
    ∃ (W:Set (ComplexCoords n)) (e:ℕ), IsIrreducibleAlgebraic W ∧
      x∈W ∧ W⊆V∩{z|MvPolynomial.eval z F=0} ∧ complexDimension W=(e:WithBot ℕ∞) ∧ d-1≤e := by
  by_cases hF:F∈MvPolynomial.vanishingIdeal ℂ V
  · exact ⟨V,d,hV,hx,fun y hy=>⟨hy,hF y hy⟩,hd,Nat.sub_le _ _⟩
  · cases d with
    | zero =>
      let J:=MvPolynomial.vanishingIdeal ℂ V ⊔ Ideal.span {F}
      have he:V∩{z|MvPolynomial.eval z F=0}=MvPolynomial.zeroLocus ℂ J:=by
        ext z
        constructor
        · rintro ⟨hz,hFz⟩
          have h1:Ideal.span {F}≤MvPolynomial.vanishingIdeal ℂ ({z}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
            intro a ha
            rw [mem_singleton_iff.mp ha]
            change F∈MvPolynomial.vanishingIdeal ℂ ({z}:Set (ComplexCoords n))
            rw [mem_complex_point_ideal]
            exact hFz)
          exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (sup_le (MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (singleton_subset_iff.mpr hz)) h1)
            (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {z} (mem_singleton z))
        · intro hz
          exact ⟨hV.1.symm ▸ MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_left hz,MvPolynomial.zeroLocus_anti_mono (K := ℂ) le_sup_right hz F (Ideal.subset_span (mem_singleton F))⟩
      have hAlg:IsAlgebraic (V∩{z|MvPolynomial.eval z F=0}):=he ▸ actual_zeroLocus_algebraic J
      obtain ⟨m,W,e,he,hWe⟩:=actual_finite_irred_cover hAlg
      obtain ⟨i,hi⟩:=mem_iUnion.mp (he ▸ (show x∈V∩{z|MvPolynomial.eval z F=0} from ⟨hx,hFx⟩))
      refine ⟨W i,e i,(hWe i).1,hi,?_,(hWe i).2.1,Nat.zero_le _⟩
      intro z hz
      rw [he]
      exact mem_iUnion.mpr ⟨i,hz⟩
    | succ d =>
      obtain ⟨m,W,hW,hWi⟩:=actual_arbitrary_cut_pure_cover hV hd F hF
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hW ▸ (show x∈V∩{z|MvPolynomial.eval z F=0} from ⟨hx,hFx⟩))
      refine ⟨W i,d,(hWi i).1,hi,?_,(hWi i).2.1,by omega⟩
      intro z hz
      rw [hW]
      exact mem_iUnion.mpr ⟨i,hz⟩

theorem actual_finite_cuts_point_dimension_lower {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (L:List (CoordRing n)) {x:ComplexCoords n} (hx:x∈V)
    (hL:∀ F∈L,MvPolynomial.eval x F=0):
    ∃ (W:Set (ComplexCoords n)) (e:ℕ), IsIrreducibleAlgebraic W ∧
      x∈W ∧ W⊆V ∧ (∀ z∈W,∀ F∈L,MvPolynomial.eval z F=0) ∧
      complexDimension W=(e:WithBot ℕ∞) ∧ d-L.length≤e := by
  induction L generalizing V d with
  | nil => exact ⟨V,d,hV,hx,le_rfl,by simp,hd,by simp⟩
  | cons F L ih =>
    obtain ⟨U,e,hU,hxU,hUV,he,hde⟩:=actual_cut_point_dimension_lower hV hd F hx (hL F (by simp))
    obtain ⟨W,f,hW,hxW,hWU,hWL,hf,hef⟩:=ih hU he hxU
      (fun Q hQ=>hL Q (List.mem_cons_of_mem _ hQ))
    refine ⟨W,f,hW,hxW,hWU.trans (hUV.trans inter_subset_left),?_,hf,?_⟩
    · intro z hz Q hQ
      rcases List.mem_cons.mp hQ with rfl|hQ
      · exact (hUV (hWU hz)).2
      · exact hWL z hz Q hQ
    · simp only [List.length_cons]
      omega

end
end R163.Actual

end

/-! ## R163.ActualAlgebraicProduct -/

@[expose] public section

/-! Actual products of irreducible complex affine loci: algebraicity,
irreducibility and dimensional lower bound from surjective projections. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def blockLeft {n m:ℕ} (z:ComplexCoords (n+m)):ComplexCoords n:=fun i=>z (Fin.castAdd m i)
def blockRight {n m:ℕ} (z:ComplexCoords (n+m)):ComplexCoords m:=fun i=>z (Fin.natAdd n i)
def blockPack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):ComplexCoords (n+m):=
  Fin.addCases x y

@[simp] theorem blockLeft_pack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):
    blockLeft (blockPack x y)=x:=by funext i;simp [blockLeft,blockPack]
@[simp] theorem blockRight_pack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):
    blockRight (blockPack x y)=y:=by funext i;simp [blockRight,blockPack]
@[simp] theorem blockPack_parts {n m:ℕ} (z:ComplexCoords (n+m)):
    blockPack (blockLeft z) (blockRight z)=z:=by
  funext i
  cases i using Fin.addCases <;> simp [blockPack,blockLeft,blockRight]

def actualProduct {n m:ℕ} (V:Set (ComplexCoords n)) (W:Set (ComplexCoords m)):
    Set (ComplexCoords (n+m)) := {z|blockLeft z∈V∧blockRight z∈W}

theorem actual_product_algebraic {n m:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsAlgebraic V) (hW:IsAlgebraic W): IsAlgebraic (actualProduct V W) := by
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _)
  intro z hz
  refine ⟨?_,?_⟩
  · rw [hV]
    intro p hp
    have H : MvPolynomial.rename (Fin.castAdd m) p ∈ MvPolynomial.vanishingIdeal ℂ (actualProduct V W):=by
      intro w hw
      change MvPolynomial.eval w (MvPolynomial.rename (Fin.castAdd m) p) = 0
      rw [MvPolynomial.eval_rename]
      exact hp _ hw.1
    have h : MvPolynomial.eval z (MvPolynomial.rename (Fin.castAdd m) p) = 0 := hz _ H
    rw [MvPolynomial.eval_rename] at h
    exact h
  · rw [hW]
    intro p hp
    have H : MvPolynomial.rename (Fin.natAdd n) p ∈ MvPolynomial.vanishingIdeal ℂ (actualProduct V W):=by
      intro w hw
      change MvPolynomial.eval w (MvPolynomial.rename (Fin.natAdd n) p) = 0
      rw [MvPolynomial.eval_rename]
      exact hp _ hw.2
    have h : MvPolynomial.eval z (MvPolynomial.rename (Fin.natAdd n) p) = 0 := hz _ H
    rw [MvPolynomial.eval_rename] at h
    exact h

def fixLeftPoly {n m:ℕ} (x:ComplexCoords n) (p:CoordRing (n+m)):CoordRing m:=
  MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.C (x i)) (fun j=>MvPolynomial.X j)) p
def fixRightPoly {n m:ℕ} (y:ComplexCoords m) (p:CoordRing (n+m)):CoordRing n:=
  MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.X i) (fun j=>MvPolynomial.C (y j))) p

theorem fixLeftPoly_eval {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m) (p:CoordRing (n+m)):
    MvPolynomial.eval y (fixLeftPoly x p)=MvPolynomial.eval (blockPack x y) p:=by
  have h:(MvPolynomial.aeval y).comp
      (MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.C (x i)) (fun j=>MvPolynomial.X j))) =
      MvPolynomial.aeval (blockPack x y):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.addCases <;> simp [blockPack]
  exact congrArg (fun f:CoordRing (n+m)→ₐ[ℂ]ℂ=>f p) h

theorem fixRightPoly_eval {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m) (p:CoordRing (n+m)):
    MvPolynomial.eval x (fixRightPoly y p)=MvPolynomial.eval (blockPack x y) p:=by
  have h:(MvPolynomial.aeval x).comp
      (MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.X i) (fun j=>MvPolynomial.C (y j)))) =
      MvPolynomial.aeval (blockPack x y):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.addCases <;> simp [blockPack]
  exact congrArg (fun f:CoordRing (n+m)→ₐ[ℂ]ℂ=>f p) h

theorem actual_product_irreducible {n m:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W):
    IsIrreducibleAlgebraic (actualProduct V W) := by
  refine ⟨actual_product_algebraic hV.1 hW.1,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩:=irred_nonempty_actual hV
    obtain ⟨y,hy⟩:=irred_nonempty_actual hW
    intro he
    have hz:blockPack x y∈actualProduct V W:=by change blockLeft _∈V∧blockRight _∈W;simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hy
    have h1:(1:CoordRing (n+m))∈MvPolynomial.vanishingIdeal ℂ (actualProduct V W):=by rw [he];trivial
    exact (one_ne_zero : (1:ℂ)≠0) (by simpa using h1 _ hz)
  · intro f g hfg
    by_cases h1:f∈MvPolynomial.vanishingIdeal ℂ (actualProduct V W)
    · exact Or.inl h1
    by_cases h2:g∈MvPolynomial.vanishingIdeal ℂ (actualProduct V W)
    · exact Or.inr h2
    exfalso
    change ¬∀ z∈actualProduct V W,MvPolynomial.eval z f=0 at h1
    push_neg at h1
    obtain ⟨z,hz,hfz⟩:=h1
    change ¬∀ z∈actualProduct V W,MvPolynomial.eval z g=0 at h2
    push_neg at h2
    obtain ⟨w,hw,hgw⟩:=h2
    have Hfg:fixRightPoly (blockRight z) f * fixRightPoly (blockRight w) g∈MvPolynomial.vanishingIdeal ℂ V:=by
      intro x hx
      change MvPolynomial.eval x (fixRightPoly (blockRight z) f * fixRightPoly (blockRight w) g) = 0
      have H:fixLeftPoly x f * fixLeftPoly x g∈MvPolynomial.vanishingIdeal ℂ W:=by
        intro y hy
        change MvPolynomial.eval y (fixLeftPoly x f * fixLeftPoly x g) = 0
        rw [map_mul,fixLeftPoly_eval,fixLeftPoly_eval,←map_mul]
        exact hfg _ (by change blockLeft (blockPack x y)∈V∧blockRight (blockPack x y)∈W;simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hy)
      rcases hW.2.mem_or_mem H with h1|h2
      · have hzero : MvPolynomial.eval (blockRight z) (fixLeftPoly x f) = 0 := h1 _ hz.2
        rw [map_mul,fixRightPoly_eval,←fixLeftPoly_eval,hzero,zero_mul]
      · have hzero : MvPolynomial.eval (blockRight w) (fixLeftPoly x g) = 0 := h2 _ hw.2
        rw [map_mul,fixRightPoly_eval,fixRightPoly_eval,←fixLeftPoly_eval x (blockRight w) g,hzero,mul_zero]
    rcases hV.2.mem_or_mem Hfg with h1|h2
    · have hzero : MvPolynomial.eval (blockLeft z) (fixRightPoly (blockRight z) f) = 0 := h1 _ hz.1
      exact hfz (by simpa [fixRightPoly_eval] using hzero)
    · have hzero : MvPolynomial.eval (blockLeft w) (fixRightPoly (blockRight w) g) = 0 := h2 _ hw.1
      exact hgw (by simpa [fixRightPoly_eval] using hzero)

def blockMap {n m d e:ℕ} (A:ComplexCoords n→ₗ[ℂ]ComplexCoords d)
    (B:ComplexCoords m→ₗ[ℂ]ComplexCoords e):
    ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords (d+e) where
  toFun z:=blockPack (A (blockLeft z)) (B (blockRight z))
  map_add' x y:=by
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Pi.add_apply,blockPack,Fin.addCases_left]
      exact congrFun (map_add A (blockLeft x) (blockLeft y)) j
    | right j =>
      simp only [Pi.add_apply,blockPack,Fin.addCases_right]
      exact congrFun (map_add B (blockRight x) (blockRight y)) j
  map_smul' t x:=by
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Pi.smul_apply,blockPack,Fin.addCases_left]
      exact congrFun (map_smul A t (blockLeft x)) j
    | right j =>
      simp only [Pi.smul_apply,blockPack,Fin.addCases_right]
      exact congrFun (map_smul B t (blockRight x)) j

theorem actual_product_dimension_ge {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞)):
    ((d+e:ℕ):WithBot ℕ∞)≤complexDimension (actualProduct V W) := by
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  obtain ⟨f,N,hfi,hfint,hN⟩:=actual_exact_linear_normalization hW he
  have hMsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hM hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  have hNsurj:complexMatrixProjection N '' W=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hW.1 f N hN hfint,
      (RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hfi,MvPolynomial.zeroLocus_bot]
    rfl
  let π:=blockMap (complexMatrixProjection M) (complexMatrixProjection N)
  have hπ:π '' actualProduct V W=univ:=by
    apply le_antisymm (subset_univ _)
    intro y hy
    obtain ⟨x,hx,hxp⟩:blockLeft y∈complexMatrixProjection M '' V:=hMsurj.symm ▸ mem_univ _
    obtain ⟨z,hz,hzp⟩:blockRight y∈complexMatrixProjection N '' W:=hNsurj.symm ▸ mem_univ _
    refine ⟨blockPack x z,?_,?_⟩
    · change blockLeft _∈V∧blockRight _∈W; simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hz
    · change blockPack (complexMatrixProjection M (blockLeft (blockPack x z))) (complexMatrixProjection N (blockRight (blockPack x z)))=y
      rw [blockLeft_pack,blockRight_pack,hxp,hzp,blockPack_parts]
  have hP:=actual_product_irreducible hV hW
  obtain ⟨a,ha⟩:=actual_irred_dim_nat hP
  rw [ha]
  by_cases H:d+e≤a
  · exact_mod_cast H
  exfalso
  have h':a<d+e:=Nat.lt_of_not_ge H
  obtain ⟨p,hp,hzero⟩:=actual_irred_image_polynomial hP ha h' π
  apply hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,hx,rfl⟩:y∈π '' actualProduct V W:=hπ.symm ▸ mem_univ _
  rw [map_zero]
  exact hzero x hx

theorem actual_irred_finite_dimension_zero {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)) (hfin:V.Finite):d=0 := by
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  have hsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hM hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  by_cases h:d=0
  · exact h
  exfalso
  have hdpos:0<d:=Nat.pos_of_ne_zero h
  have hF:(univ:Set (ComplexCoords d)).Finite:=hsurj ▸ hfin.image _
  have hI:Set.Infinite (univ:Set ℂ):=Set.infinite_univ
  apply hI
  have he : (fun x:ComplexCoords d=>x ⟨0,hdpos⟩) '' (univ:Set (ComplexCoords d))=univ:=by
    ext a
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact ⟨fun _=>a,rfl⟩
  exact he ▸ hF.image _

theorem actual_irred_finite_linear_fiber_dimension_le {n d r:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords r) (y:ComplexCoords r)
    (hfin:(V∩π⁻¹'{y}).Finite) (hne:(V∩π⁻¹'{y}).Nonempty):d≤r := by
  obtain ⟨x,hx⟩:=hne
  let P (i:Fin r):CoordRing n:=linearComponentPoly π i-MvPolynomial.C (y i)
  let L:=List.ofFn P
  have hL:∀ F∈L,MvPolynomial.eval x F=0:=by
    intro F hF
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hF
    rw [←hi]
    simp only [P,map_sub,linearComponentPoly_eval,MvPolynomial.eval_C]
    rw [show π x=y from hx.2,sub_self]
  obtain ⟨W,e,hW,hxW,hWV,hWL,he,hle⟩:=actual_finite_cuts_point_dimension_lower hV hd L hx.1 hL
  have hsubset:W⊆V∩π⁻¹'{y}:=by
    intro z hz
    refine ⟨hWV hz,?_⟩
    change π z=y
    funext i
    have h:=hWL z hz (P i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa [P,linearComponentPoly_eval,sub_eq_zero] using h
  have he0:=actual_irred_finite_dimension_zero hW he (hfin.subset hsubset)
  simp [L,he0] at hle
  omega

theorem actual_product_dimension {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞)):
    complexDimension (actualProduct V W)=((d+e:ℕ):WithBot ℕ∞) := by
  have hP:=actual_product_irreducible hV hW
  obtain ⟨a,ha⟩:=actual_irred_dim_nat hP
  have hl:=actual_product_dimension_ge hV hW hd he
  rw [ha] at hl ⊢
  have hle:d+e≤a:=by exact_mod_cast hl
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  obtain ⟨f,N,hfi,hfint,hN⟩:=actual_exact_linear_normalization hW he
  obtain ⟨x,hx⟩:=irred_nonempty_actual hV
  obtain ⟨y,hy⟩:=irred_nonempty_actual hW
  let π:=blockMap (complexMatrixProjection M) (complexMatrixProjection N)
  let u:=complexMatrixProjection M x
  let v:=complexMatrixProjection N y
  let T:=V∩(complexMatrixProjection M)⁻¹'{u}
  let S:=W∩(complexMatrixProjection N)⁻¹'{v}
  have hT:T.Finite:=linearNormalization_finite_fibers g M hM hgint _
  have hS:S.Finite:=linearNormalization_finite_fibers f N hN hfint _
  have hEq: actualProduct T S=actualProduct V W∩π⁻¹'{blockPack u v}:=by
    ext z
    change (blockLeft z∈V∧complexMatrixProjection M (blockLeft z)=u) ∧
      (blockRight z∈W∧complexMatrixProjection N (blockRight z)=v) ↔
      (blockLeft z∈V∧blockRight z∈W) ∧ π z=blockPack u v
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      refine ⟨⟨h1,h3⟩,?_⟩
      change blockPack _ _=blockPack u v
      rw [h2,h4]
    · rintro ⟨⟨h1,h3⟩,h4⟩
      have h2:=congrArg blockLeft h4
      have h4':=congrArg blockRight h4
      change blockLeft (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))=blockLeft (blockPack u v) at h2
      change blockRight (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))=blockRight (blockPack u v) at h4'
      exact ⟨⟨h1,by simpa using h2⟩,⟨h3,by simpa using h4'⟩⟩
  have hfin:(actualProduct T S).Finite:=by
    apply ((hT.prod hS).image (fun p:ComplexCoords n×ComplexCoords m=>blockPack p.1 p.2)).subset
    intro z hz
    exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩
  have hne:(actualProduct T S).Nonempty:=by
    refine ⟨blockPack x y,?_⟩
    change blockLeft (blockPack x y)∈T∧blockRight (blockPack x y)∈S
    rw [blockLeft_pack,blockRight_pack]
    exact ⟨⟨hx,rfl⟩,⟨hy,rfl⟩⟩
  have hau:=actual_irred_finite_linear_fiber_dimension_le hP ha π (blockPack u v) (hEq ▸ hfin) (hEq ▸ hne)
  exact_mod_cast le_antisymm hau hle

end
end R163.Actual

end

/-! ## R163.ActualTuplePower -/

@[expose] public section

/-! Recursively packed finite coordinate powers, with exact algebraic
dimension and independent real/complex coordinate witness maps. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def tupleAmbient (n:ℕ):ℕ → ℕ
  | 0=>0
  | r+1=>n+tupleAmbient n r

def tupleVar (n:ℕ):(r:ℕ) → Fin r → Fin n → Fin (tupleAmbient n r)
  | 0,i=>Fin.elim0 i
  | r+1,i=>Fin.cases (fun j=>Fin.castAdd (tupleAmbient n r) j)
      (fun h j=>Fin.natAdd n (tupleVar n r h j)) i

def tupleCoord {n r:ℕ} (z:ComplexCoords (tupleAmbient n r)) (i:Fin r):ComplexCoords n:=
  fun j=>z (tupleVar n r i j)

def tuplePack {n:ℕ}:(r:ℕ) → (Fin r → ComplexCoords n) → ComplexCoords (tupleAmbient n r)
  | 0,_=>0
  | r+1,x=>blockPack (x 0) (tuplePack r (fun i=>x i.succ))

def tuplePower {n:ℕ} (V:Set (ComplexCoords n)):(r:ℕ) → Set (ComplexCoords (tupleAmbient n r))
  | 0=>univ
  | r+1=>actualProduct V (tuplePower V r)

@[simp] theorem tupleCoord_pack {n:ℕ} (r:ℕ) (x:Fin r → ComplexCoords n):
    tupleCoord (tuplePack r x)=x := by
  induction r with
  | zero=>funext i;exact Fin.elim0 i
  | succ r ih=>
    funext i j
    cases i using Fin.cases with
    | zero=>
      change blockLeft (blockPack (x 0) (tuplePack r (fun h=>x h.succ))) j = x 0 j
      rw [blockLeft_pack]
    | succ i=>
      change blockRight (blockPack (x 0) (tuplePack r (fun h=>x h.succ))) (tupleVar n r i j)=x i.succ j
      rw [blockRight_pack]
      exact congrFun (congrFun (ih (fun h=>x h.succ)) i) j

@[simp] theorem tuplePack_coords {n:ℕ} (r:ℕ) (z:ComplexCoords (tupleAmbient n r)):
    tuplePack r (tupleCoord z)=z := by
  induction r with
  | zero=>funext i;exact Fin.elim0 i
  | succ r ih=>
    change blockPack (blockLeft z) (tuplePack r (tupleCoord (blockRight z)))=z
    rw [ih]
    exact blockPack_parts (n:=n) (m:=tupleAmbient n r) (z:ComplexCoords (n+tupleAmbient n r))

theorem tuplePower_membership {n:ℕ} (V:Set (ComplexCoords n)) (r:ℕ)
    (z:ComplexCoords (tupleAmbient n r)):
    z∈tuplePower V r ↔ ∀ i:Fin r,tupleCoord z i∈V := by
  induction r with
  | zero=>simp [tuplePower]
  | succ r ih=>
    change (blockLeft z∈V∧blockRight z∈tuplePower V r) ↔ _
    rw [ih]
    constructor
    · rintro ⟨h0,hr⟩ i
      cases i using Fin.cases with
      | zero=>exact h0
      | succ j=>exact hr j
    · intro H
      exact ⟨H 0,fun i=>H i.succ⟩

theorem tuplePower_finite {n:ℕ} {V:Set (ComplexCoords n)} (hV:V.Finite) (r:ℕ):
    (tuplePower V r).Finite := by
  induction r with
  | zero=>change (univ:Set (ComplexCoords 0)).Finite;exact Set.toFinite _
  | succ r ih=>
    apply ((hV.prod ih).image (fun p:ComplexCoords n×ComplexCoords (tupleAmbient n r)=>blockPack p.1 p.2)).subset
    intro z hz
    exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩

theorem tuplePower_irred_dim {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)) (r:ℕ):
    IsIrreducibleAlgebraic (tuplePower V r)∧
      complexDimension (tuplePower V r)=((r*d:ℕ):WithBot ℕ∞) := by
  induction r with
  | zero=>
    change IsIrreducibleAlgebraic (univ:Set (ComplexCoords 0))∧complexDimension (univ:Set (ComplexCoords 0))=_
    have hu:MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords 0))=⊥:=actual_vanishingIdeal_univ _
    refine ⟨⟨by unfold IsAlgebraic;rw [hu,zeroLocus_bot];rfl,hu.symm ▸ (by infer_instance)⟩,?_⟩
    unfold complexDimension
    rw [hu,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
    simp
  | succ r ih=>
    change IsIrreducibleAlgebraic (actualProduct V (tuplePower V r))∧_
    refine ⟨actual_product_irreducible hV ih.1,?_⟩
    change complexDimension (actualProduct V (tuplePower V r))=_
    rw [actual_product_dimension hV ih.1 hd ih.2]
    simp [Nat.succ_mul,add_comm]

end
end R163.Actual

end

/-! ## R163.ActualSpecialSectionBudget -/

@[expose] public section

/-! Cardinality cannot increase in an isolated finite affine section of a
genuine complex irreducible variety. A pencil with distinct labeled witnesses
and actual Krull dimension replaces unformalized analytic persistence. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def affineComplexSection {n k:ℕ} (V:Set (ComplexCoords n)) (C:Fin k → ComplexCoords (n+1)):
    Set (ComplexCoords n):={x∈V|∀ i:Fin k,C i 0+∑ j:Fin n,C i j.succ*x j=0}

theorem affineComplexSection_embedding {n k:ℕ} (V:Set (ComplexCoords n)) (C:Fin k → ComplexCoords (n+1)):
    (fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' affineComplexSection V C ⊆ projectiveSection V C := by
  rintro z ⟨x,hx,rfl⟩
  refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
  intro i
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using hx.2 i

def sectionPencil {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (t:ℂ):Fin k → ComplexCoords (n+1):=
  fun i j=>C0 i j+t*(C1 i j-C0 i j)

@[simp] theorem sectionPencil_zero {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)):
    sectionPencil C0 C1 0=C0:=by funext i j;simp [sectionPencil]
@[simp] theorem sectionPencil_one {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)):
    sectionPencil C0 C1 1=C1:=by funext i j;simp [sectionPencil]

def pencilTime {n r:ℕ} (z:ComplexCoords (tupleAmbient n r+1)):ℂ:=
  blockRight (m:=1) z 0

def pencilTimeVar (n r:ℕ):Fin (tupleAmbient n r+1):=Fin.natAdd (tupleAmbient n r) 0

def pencilPointCoord {n r:ℕ} (z:ComplexCoords (tupleAmbient n r+1)) (i:Fin r):ComplexCoords n:=
  tupleCoord (blockLeft (m:=1) z) i

def pencilPointVar (n r:ℕ) (i:Fin r) (j:Fin n):Fin (tupleAmbient n r+1):=
  Fin.castAdd 1 (tupleVar n r i j)

def pencilEntry {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin k) (j:Fin (n+1)):
    CoordRing (tupleAmbient n r+1):=
  MvPolynomial.C (C0 i j)+MvPolynomial.X (pencilTimeVar n r)*MvPolynomial.C (C1 i j-C0 i j)

theorem pencilEntry_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin k) (j:Fin (n+1))
    (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilEntry (r:=r) C0 C1 i j)=sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) i j := by
  simp [pencilEntry,pencilTimeVar,sectionPencil,pencilTime,blockRight]

def pencilEquation {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin r) (j:Fin k):
    CoordRing (tupleAmbient n r+1):=
  pencilEntry C0 C1 j 0+∑ l:Fin n,pencilEntry C0 C1 j l.succ * MvPolynomial.X (pencilPointVar n r i l)

theorem pencilEquation_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin r) (j:Fin k)
    (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilEquation C0 C1 i j)=
      sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) j 0+
        ∑ l:Fin n,sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) j l.succ*pencilPointCoord z i l := by
  simp only [pencilEquation,map_add,map_sum,map_mul,pencilEntry_eval,MvPolynomial.eval_X]
  rfl

def pencilRowPoly {n r:ℕ} (a:RealCoords n) (i:Fin r):CoordRing (tupleAmbient n r+1):=
  ∑ j:Fin n,MvPolynomial.C (a j:ℂ)*MvPolynomial.X (pencilPointVar n r i j)

theorem pencilRowPoly_eval {n r:ℕ} (a:RealCoords n) (i:Fin r) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilRowPoly a i)=∑ j:Fin n,(a j:ℂ)*pencilPointCoord z i j := by
  simp only [pencilRowPoly,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  rfl

def pencilDistinctPoly {n r:ℕ} (a:RealCoords n):CoordRing (tupleAmbient n r+1):=
  ∏ i:Fin r,∏ j:Fin r,if i=j then 1 else pencilRowPoly a i-pencilRowPoly a j

theorem pencilDistinctPoly_eval {n r:ℕ} (a:RealCoords n) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilDistinctPoly (r:=r) a)=
      ∏ i:Fin r,∏ j:Fin r,if i=j then 1 else
        (∑ l:Fin n,(a l:ℂ)*pencilPointCoord z i l)-(∑ l:Fin n,(a l:ℂ)*pencilPointCoord z j l) := by
  simp only [pencilDistinctPoly,map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases he:i=j <;> simp [he,pencilRowPoly_eval]

theorem irred_finite_polynomial_image_constant {n:ℕ} {W:Set (ComplexCoords n)}
    (hW:IsIrreducibleAlgebraic W) (P:CoordRing n)
    (hfin:((fun x=>MvPolynomial.eval x P) '' W).Finite):
    ∃ a:ℂ,∀ x∈W,MvPolynomial.eval x P=a := by
  let F:=hfin.toFinset
  have hprod:(∏ a∈F,(P-MvPolynomial.C a))∈MvPolynomial.vanishingIdeal ℂ W:=by
    intro x hx
    change MvPolynomial.eval x (∏ a∈F,(P-MvPolynomial.C a)) = 0
    rw [map_prod]
    have hm:MvPolynomial.eval x P∈F:=hfin.mem_toFinset.mpr ⟨x,hx,rfl⟩
    exact Finset.prod_eq_zero hm (by simp)
  haveI:(MvPolynomial.vanishingIdeal ℂ W).IsPrime:=hW.2
  obtain ⟨a,ha,haI⟩:=Ideal.IsPrime.prod_mem_iff.mp hprod
  refine ⟨a,fun x hx=>?_⟩
  have H : MvPolynomial.eval x (P - MvPolynomial.C a) = 0 := haI x hx
  simpa [sub_eq_zero] using H

theorem pencilTime_infinite {n r e:ℕ} {W:Set (ComplexCoords (tupleAmbient n r+1))}
    (hW:IsIrreducibleAlgebraic W) (he:complexDimension W=(e:WithBot ℕ∞)) (hepos:0<e)
    (x0:ComplexCoords (tupleAmbient n r+1)) (hx0:x0∈W) (ht0:pencilTime (n:=n) (r:=r) x0=0)
    (hfinite: (W∩{z|pencilTime (n:=n) (r:=r) z=0}).Finite):
    ((pencilTime (n:=n) (r:=r)) '' W).Infinite := by
  intro hfin
  obtain ⟨a,ha⟩:=irred_finite_polynomial_image_constant hW (MvPolynomial.X (pencilTimeVar n r))
    (show ((fun z=>MvPolynomial.eval z (MvPolynomial.X (pencilTimeVar n r))) '' W).Finite from by
      simp only [MvPolynomial.eval_X]
      change ((pencilTime (n:=n) (r:=r)) '' W).Finite
      exact hfin)
  have htval:MvPolynomial.eval x0 (MvPolynomial.X (pencilTimeVar n r))=0:=by
    simpa only [MvPolynomial.eval_X,pencilTime,pencilTimeVar,blockRight] using ht0
  have ha0:a=0:=(ha x0 hx0).symm.trans htval
  have hsub:W⊆W∩{z|pencilTime (n:=n) (r:=r) z=0}:=by
    intro z hz
    exact ⟨hz,by simpa [pencilTime,pencilTimeVar,blockRight,ha0] using ha z hz⟩
  exact (Nat.ne_of_gt hepos) (actual_irred_finite_dimension_zero hW he (hfinite.subset hsub))

def pencilGoodPoly {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1))
    (H:CoordRing (k*(n+1))):CoordRing (tupleAmbient n r+1):=
  MvPolynomial.aeval (fun u=>pencilEntry (r:=r) C0 C1 (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) H

theorem pencilGoodPoly_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1))
    (H:CoordRing (k*(n+1))) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilGoodPoly C0 C1 H)=
      MvPolynomial.eval (sectionParameters (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z))) H := by
  have he:(MvPolynomial.aeval z).comp
      (MvPolynomial.aeval (fun u:Fin (k*(n+1))=>pencilEntry (r:=r) C0 C1 (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2))
      =MvPolynomial.aeval (sectionParameters (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z))) := by
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact pencilEntry_eval _ _ _ _ _
  exact congrArg (fun f:CoordRing (k*(n+1)) →ₐ[ℂ] ℂ=>f H) he

theorem pencilGoodPoly_not_vanishing {n k r:ℕ} {W:Set (ComplexCoords (tupleAmbient n r+1))}
    (C0 C1:Fin k → ComplexCoords (n+1)) (H:CoordRing (k*(n+1)))
    (h1:MvPolynomial.eval (sectionParameters C1) H≠0)
    (hInfinite:((pencilTime (n:=n) (r:=r)) '' W).Infinite):
    pencilGoodPoly (r:=r) C0 C1 H∉MvPolynomial.vanishingIdeal ℂ W := by
  let p:=linePoly (sectionParameters C0) (sectionParameters C1-sectionParameters C0) H
  have he:∀ t:ℂ,p.eval t=MvPolynomial.eval (sectionParameters (sectionPencil C0 C1 t)) H:=by
    intro t
    rw [show p=linePoly (sectionParameters C0) (sectionParameters C1-sectionParameters C0) H from rfl,linePoly_eval]
    rfl
  have hp:p≠0:=by
    intro hz
    have H0:=he 1
    rw [hz,Polynomial.eval_zero,sectionPencil_one] at H0
    exact h1 H0.symm
  intro hvan
  apply hInfinite
  apply (Polynomial.finite_setOf_isRoot hp).subset
  rintro t ⟨z,hz,rfl⟩
  change p.eval _=0
  rw [he,←pencilGoodPoly_eval]
  exact hvan z hz

theorem actual_special_affine_section_le {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B)
    (C0:Fin k → ComplexCoords (n+1)) (hfinite:(affineComplexSection V C0).Finite):
    (affineComplexSection V C0).ncard≤B := by
  have hNo:=finite_ncard_le_iff_no_many (affineComplexSection V C0) B
  suffices h:¬∃ f:Fin (B+1) → ComplexCoords n,(∀ i,f i∈affineComplexSection V C0)∧Function.Injective f from
    (hNo.mpr h).2
  rintro ⟨w,hw,hwi⟩
  let r:=B+1
  let A:=tupleAmbient n r
  obtain ⟨H,hH,hgate⟩:=hB
  obtain ⟨M,y,hgen⟩:=real_generic_section_exists hH
  let C1:=affineSectionParameters M (realEmbed y)
  let Vt:=actualProduct (tuplePower V r) (univ:Set (ComplexCoords 1))
  have hV1:IsIrreducibleAlgebraic (univ:Set (ComplexCoords 1)):=by
    have hu:=actual_vanishingIdeal_univ 1
    exact ⟨by unfold IsAlgebraic; rw [hu,zeroLocus_bot];rfl,hu.symm ▸ (by infer_instance)⟩
  have hd1:complexDimension (univ:Set (ComplexCoords 1))=(1:WithBot ℕ∞):=by
    unfold complexDimension
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
    rfl
  have hVtp:=tuplePower_irred_dim hV hd r
  have hVt:IsIrreducibleAlgebraic Vt:=actual_product_irreducible hVtp.1 hV1
  have hdt:complexDimension Vt=((r*k+1:ℕ):WithBot ℕ∞):=actual_product_dimension hVtp.1 hV1 hVtp.2 hd1
  let z0:ComplexCoords (A+1):=blockPack (tuplePack r w) (0:ComplexCoords 1)
  have hz0: z0∈Vt:=by
    change blockLeft z0∈tuplePower V r∧blockRight z0∈univ
    refine ⟨?_,mem_univ _⟩
    rw [show blockLeft z0=tuplePack r w from blockLeft_pack _ _,tuplePower_membership,tupleCoord_pack]
    exact fun i=>(hw i).1
  have htime0:pencilTime (n:=n) (r:=r) z0=0:=by simp [z0,pencilTime]
  have hpoint0:∀ i:Fin r,pencilPointCoord z0 i=w i:=by
    intro i
    unfold pencilPointCoord z0
    rw [blockLeft_pack,tupleCoord_pack]
  let P (l:Fin (r*k)):CoordRing (A+1):=pencilEquation C0 C1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  let L:=List.ofFn P
  have hL:∀ F∈L,MvPolynomial.eval z0 F=0:=by
    intro F hF
    obtain ⟨l,hl⟩:=List.mem_ofFn.mp hF
    rw [←hl]
    change MvPolynomial.eval z0 (pencilEquation (r:=r) C0 C1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)=0
    rw [pencilEquation_eval,htime0,sectionPencil_zero,hpoint0]
    exact (hw (finProdFinEquiv.symm l).1).2 (finProdFinEquiv.symm l).2
  obtain ⟨W,e,hW,hzW,hWV,hWL,he,hle⟩:=actual_finite_cuts_point_dimension_lower hVt hdt L hz0 hL
  have hepos:0<e:=by
    simp only [L,List.length_ofFn] at hle
    omega
  have hWpoints:∀ z∈W,∀ i:Fin r,pencilPointCoord z i∈affineComplexSection V (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z)):=by
    intro z hz i
    refine ⟨(tuplePower_membership V r (blockLeft (m:=1) z)).mp (hWV hz).1 i,?_⟩
    intro j
    have h:=hWL z hz (P (finProdFinEquiv (i,j))) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    simpa only [P,Equiv.symm_apply_apply,pencilEquation_eval] using h
  have hZeroFinite:(W∩{z|pencilTime (n:=n) (r:=r) z=0}).Finite:=by
    let S:=affineComplexSection V C0
    have hS: (tuplePower S r).Finite:=tuplePower_finite hfinite r
    apply ((hS.prod (finite_singleton (0:ComplexCoords 1))).image
      (fun p:ComplexCoords A×ComplexCoords 1=>blockPack p.1 p.2)).subset
    rintro z ⟨hz,ht⟩
    refine ⟨(blockLeft z,blockRight z),⟨?_,?_⟩,blockPack_parts z⟩
    · rw [tuplePower_membership]
      intro i
      have hm:=hWpoints z hz i
      change pencilTime (n:=n) (r:=r) z=0 at ht
      rw [ht,sectionPencil_zero] at hm
      exact hm
    · show blockRight z=0
      funext j
      have hj:j=0:=Subsingleton.elim _ _
      subst j
      exact ht
  have hInf:=pencilTime_infinite hW he hepos z0 hzW htime0 hZeroFinite
  obtain ⟨a,ha⟩:=real_row_injective_on_finite (Set.finite_range w)
  let D:=pencilDistinctPoly (r:=r) a
  have hD:D∉MvPolynomial.vanishingIdeal ℂ W:=by
    intro hvan
    have hzero:=hvan z0 hzW
    apply (show MvPolynomial.eval z0 D≠0 from by
      unfold D
      rw [pencilDistinctPoly_eval]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases he:i=j
      · simp [he]
      · simp only [he,ite_false,hpoint0]
        exact sub_ne_zero.mpr (fun H=>he (hwi (ha (mem_range_self i) (mem_range_self j) H)))) hzero
  let Q:=pencilGoodPoly (r:=r) C0 C1 H
  have hQ:Q∉MvPolynomial.vanishingIdeal ℂ W:=pencilGoodPoly_not_vanishing C0 C1 H hgen hInf
  have hDQ:D*Q∉MvPolynomial.vanishingIdeal ℂ W:=fun H=> (hW.2.mem_or_mem H).elim hD hQ
  change ¬∀ z∈W,MvPolynomial.eval z (D*Q)=0 at hDQ
  push_neg at hDQ
  obtain ⟨z,hz,hneq⟩:=hDQ
  rw [map_mul] at hneq
  have hdneq:=left_ne_zero_of_mul hneq
  have hqneq:=right_ne_zero_of_mul hneq
  let C:=sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z)
  have hgood:MvPolynomial.eval (sectionParameters C) H≠0:=by
    rw [←pencilGoodPoly_eval]
    exact hqneq
  have hinj:Function.Injective (pencilPointCoord (n:=n) (r:=r) z):=by
    intro i j he
    by_cases hij:i=j
    · exact hij
    exfalso
    unfold D at hdneq
    rw [pencilDistinctPoly_eval] at hdneq
    have hpri:=Finset.prod_ne_zero_iff.mp hdneq i (Finset.mem_univ i)
    have hprj:=Finset.prod_ne_zero_iff.mp hpri j (Finset.mem_univ j)
    exact hprj (by simp [hij,he])
  obtain ⟨hS,hSc⟩:=hgate C hgood
  have hEmbedding:=affineComplexSection_embedding V C
  let f:Fin r → ComplexCoords (n+1):=fun i=>Fin.cons (1:ℂ) (pencilPointCoord z i)
  have hfi:Function.Injective f:=(affine_projective_embedding_inj n).comp hinj
  exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mp ⟨hS,hSc⟩
    ⟨f,fun i=>hEmbedding ⟨pencilPointCoord z i,hWpoints z hz i,rfl⟩,hfi⟩

end
end R163.Actual

end

/-! ## R163.ActualGenericSectionCount -/

@[expose] public section

/-! Exact generic cardinality of the actual projective sections, through
the constructible dichotomy rather than multiplicity or a model field. -/
namespace R163.Actual
open Set Ideal MvPolynomial PrimeSpectrum Topology
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_constructible_generic_dichotomy {n:ℕ}
    (s:Set (PrimeSpectrum (CoordRing n))) (hs:IsConstructible s):
    ∃ H:CoordRing n,H≠0∧
      ((∀ x:ComplexCoords n,MvPolynomial.eval x H≠0→coordEvalSpec x∈s)∨
       (∀ x:ComplexCoords n,MvPolynomial.eval x H≠0→coordEvalSpec x∉s)) := by
  classical
  obtain ⟨S,hS⟩:=PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  by_cases h:∃ c:S,(∀ i,c.1.g i=0)∧c.1.f≠0
  · obtain ⟨c,hg,hf⟩:=h
    refine ⟨c.1.f,hf,Or.inl (fun x hx=>?_ )⟩
    rw [←hS]
    exact mem_iUnion₂.mpr ⟨c.1,c.2,(coordEvalSpec_mem_basic x c.1).mpr
      ⟨fun i=>by rw [hg i,map_zero],hx⟩⟩
  · have hlocal:∀ c:S,∃ p:CoordRing n,p≠0∧
        ∀ x:ComplexCoords n,coordEvalSpec x∈c.1.toSet→MvPolynomial.eval x p=0:=by
      intro c
      by_cases h':∃ i,c.1.g i≠0
      · obtain ⟨i,hi⟩:=h'
        exact ⟨c.1.g i,hi,fun x hx=>((coordEvalSpec_mem_basic x c.1).mp hx).1 i⟩
      · push_neg at h'
        have hf:c.1.f=0:=by
          by_cases hn:c.1.f=0
          · exact hn
          · exact (h ⟨c,h',hn⟩).elim
        refine ⟨1,one_ne_zero,?_⟩
        intro x hx
        have H:=((coordEvalSpec_mem_basic x c.1).mp hx).2
        rw [hf,map_zero] at H
        exact (H rfl).elim
    choose p hp hpzero using hlocal
    let H:=∏ c:S,p c
    have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun c _=>hp c)
    refine ⟨H,hH,Or.inr (fun x hx hsx=>?_)⟩
    rw [←hS] at hsx
    obtain ⟨c,hc,hcx⟩:=mem_iUnion₂.mp hsx
    apply hx
    rw [show H=∏ c:S,p c from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨c,hc⟩:S)) (hpzero ⟨c,hc⟩ x hcx)

theorem actual_generic_projective_threshold {n d:ℕ} (V:Set (ComplexCoords n)) (r:ℕ):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ((∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y H≠0 →
        ∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f)∨
       (∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y H≠0 →
        ¬∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f)) := by
  let s:=distinctWitnessLocus r (projectiveSectionLocus (d:=d) V)
  have hs:IsConstructible s:=distinctWitnessLocus_constructible _ _ (projectiveSectionLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (r*(n+1))) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image
    (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔
      ∃ f:Fin r → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V (sectionMatrix y))∧Function.Injective f:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (r*(n+1))) '' s from rfl,
      rightParameterHom_complex_image s hs]
    constructor
    · rintro ⟨z,hz⟩
      have h:=(distinctWitnessLocus_eval (projectiveSectionLocus (d:=d) V) z y).mp hz
      exact ⟨witnessCoords z,fun i=>(projectiveSectionLocus_eval _ _ _).mp (h.1 i),h.2⟩
    · rintro ⟨f,hf,hi⟩
      refine ⟨packWitness f,(distinctWitnessLocus_eval (projectiveSectionLocus (d:=d) V) _ _).mpr ?_⟩
      rw [witnessCoords_pack]
      exact ⟨fun i=>(projectiveSectionLocus_eval _ _ _).mpr (hf i),hi⟩
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,?_⟩
  rcases h with h|h
  · exact Or.inl (fun y hy=>(he y).mp (h y hy))
  · exact Or.inr (fun y hy H=>h y hy ((he y).mpr H))

theorem actual_generic_projective_count {n d B:ℕ} {V:Set (ComplexCoords n)} (hB:ProjectiveDegreeLE V d B):
    ∃ (b:ℕ) (G:CoordRing (d*(n+1))),b≤B∧G≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) G≠0 →
        (projectiveSection V C).Finite∧(projectiveSection V C).ncard=b := by
  obtain ⟨H,hH,hHs⟩:=hB
  choose P hP hth using fun r:Fin (B+2)=>actual_generic_projective_threshold (d:=d) V r.val
  let G:=H*(∏ r:Fin (B+2),P r)
  have hG:G≠0:=mul_ne_zero hH (Finset.prod_ne_zero_iff.mpr (fun r _=>hP r))
  have hfactor:∀ y:ComplexCoords (d*(n+1)),MvPolynomial.eval y G≠0 →
      MvPolynomial.eval y H≠0 ∧ ∀ r,MvPolynomial.eval y (P r)≠0 := by
    intro y hy
    change MvPolynomial.eval y (H*(∏ r:Fin (B+2),P r))≠0 at hy
    rw [map_mul,map_prod] at hy
    exact ⟨left_ne_zero_of_mul hy,fun r=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hy) r (Finset.mem_univ r)⟩
  obtain ⟨M,y,hy⟩:=real_generic_section_exists hG
  let C0:=affineSectionParameters M (realEmbed y)
  have hb0:=hHs C0 ((hfactor (sectionParameters C0) hy).1)
  let b:=(projectiveSection V C0).ncard
  refine ⟨b,G,hb0.2,hG,?_⟩
  intro C hC
  have hbC:=hHs C ((hfactor (sectionParameters C) hC).1)
  have hcomp:∀ a:Fin (B+2),
      (∃ f:Fin a.val → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V C0)∧Function.Injective f)↔
      (∃ f:Fin a.val → ComplexCoords (n+1),(∀ i,f i∈projectiveSection V C)∧Function.Injective f):=by
    intro a
    rcases hth a with h|h
    · constructor
      · intro _
        have H:=h (sectionParameters C) ((hfactor _ hC).2 a)
        rwa [sectionMatrix_parameters] at H
      · intro _
        have H:=h (sectionParameters C0) ((hfactor _ hy).2 a)
        rwa [sectionMatrix_parameters] at H
    · have H1:=h (sectionParameters C0) ((hfactor _ hy).2 a)
      have H2:=h (sectionParameters C) ((hfactor _ hC).2 a)
      rw [sectionMatrix_parameters] at H1 H2
      exact ⟨fun H=>(H1 H).elim,fun H=>(H2 H).elim⟩
  refine ⟨hbC.1,le_antisymm ?_ ?_⟩
  · have h0:=((finite_ncard_le_iff_no_many (projectiveSection V C0) b).mp ⟨hb0.1,le_rfl⟩)
    have hbound:b+1<B+2:=by have :=hb0.2;change b≤B at this;omega
    apply And.right ((finite_ncard_le_iff_no_many (projectiveSection V C) b).mpr ?_)
    intro hw
    exact h0 ((hcomp ⟨b+1,hbound⟩).mpr hw)
  · let c:=(projectiveSection V C).ncard
    have h0:=((finite_ncard_le_iff_no_many (projectiveSection V C) c).mp ⟨hbC.1,le_rfl⟩)
    have hbound:c+1<B+2:=by have :=hbC.2;change c≤B at this;omega
    apply And.right ((finite_ncard_le_iff_no_many (projectiveSection V C0) c).mpr ?_)
    intro hw
    exact h0 ((hcomp ⟨c+1,hbound⟩).mp hw)

theorem actual_good_center_normalization_with_gate {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    {H:CoordRing (d*(n+1))} (hH:H≠0):
    ∃ (M:Fin d → RealCoords n) (y:RealCoords d),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 ∧
      (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0) ∧
      ∀ v:ComplexCoords d,(V∩(complexMatrixProjection M)⁻¹'{v}).Finite ∧
        (V∩(complexMatrixProjection M)⁻¹'{v}).Nonempty := by
  obtain ⟨M0,y,hy⟩:=real_generic_section_exists hH
  let U:Set (Fin d → RealCoords n):={M|MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0}
  let S:Set (Fin d → RealCoords n):={M|∀ x:ComplexCoords n,
    ProjectiveConePred V (Fin.cons 0 x) → complexMatrixProjection M x=0 → x=0}
  obtain ⟨M1,hM1,hS1⟩:=actual_projective_centers_dense n d hV hd U (section_coeff_matrix_open H _) ⟨M0,hy⟩
  obtain ⟨M,hM,g,hgi,hgint,hg⟩:=actual_normalization_dense n d hV hd (U∩S)
    ((section_coeff_matrix_open H _).inter (actual_projective_center_open V)) ⟨M1,hM1,hS1⟩
  have hsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hg hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  refine ⟨M,y,hM.1,hM.2,fun v=>⟨linearNormalization_finite_fibers g M hg hgint v,?_⟩⟩
  obtain ⟨x,hx,he⟩:v∈complexMatrixProjection M '' V:=hsurj.symm ▸ mem_univ _
  exact ⟨x,hx,he⟩

theorem actual_affine_normalization_gen_bound {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):
    ∃ B:ℕ,∀ H:CoordRing (k*(n+1)),H≠0 →
      ∃ (M:Fin k → RealCoords n) (y:RealCoords k),
      MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0 ∧
      (projectiveSection V (affineSectionParameters M (realEmbed y))).Finite ∧
      (projectiveSection V (affineSectionParameters M (realEmbed y))).ncard≤B := by
  obtain ⟨m,P,hP,hPe⟩:=finite_equations_subfamily (MvPolynomial.vanishingIdeal ℂ V:Set (CoordRing n))
  let D:=1+∑ i:Fin m,(P i).totalDegree
  have hD:1≤D:=by simp [D]
  have hPd:∀ i,(P i).totalDegree≤D:=by
    intro i
    have h:(P i).totalDegree≤∑ j:Fin m,(P j).totalDegree:=Finset.single_le_sum (f:=fun j=>(P j).totalDegree) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    dsimp [D]
    omega
  refine ⟨D^(2^n-1),fun H hH=>?_⟩
  obtain ⟨M,y,hgate,hcenter,hfib⟩:=actual_good_center_normalization_with_gate hV hd hH
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let Q (i:Fin k):CoordRing n:=realLinearForm (M i)-MvPolynomial.C (y i:ℂ)
  let F:Fin (m+k) → CoordRing n:=Fin.addCases P Q
  have hF:∀ i,(F i).totalDegree≤D:=by
    intro i
    cases i using Fin.addCases with
    | left i=>simpa [F] using hPd i
    | right i=>
      simp only [F,Fin.addCases_right,Q]
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · exact (realLinearForm_degree _).trans hD
      · simp
  have hST:systemZeros F=T:=by
    ext x
    change (∀ i:Fin (m+k),MvPolynomial.eval x (F i)=0) ↔ x∈V∧complexMatrixProjection M x=realEmbed y
    constructor
    · intro h
      have hVx:x∈V:=by
        rw [hV.1]
        change x∈{x:ComplexCoords n|∀ p∈(MvPolynomial.vanishingIdeal ℂ V:Set (CoordRing n)),MvPolynomial.eval x p=0}
        rw [hPe]
        intro i
        simpa [F] using h (Fin.castAdd k i)
      refine ⟨hVx,?_⟩
      funext j
      have hj:=h (Fin.natAdd m j)
      simpa [F,Q,realLinearForm_eval,sub_eq_zero,realEmbed,complexMatrixProjection] using hj
    · rintro ⟨hx,hπ⟩ i
      cases i using Fin.addCases with
      | left i=>simpa [F] using hP i x hx
      | right j=>
        have hj:=congrFun hπ j
        simpa [F,Q,realLinearForm_eval,sub_eq_zero,realEmbed,complexMatrixProjection] using hj
  have hTf:T.Finite:=(hfib _).1
  have hB:=actual_finite_system_bound n (m+k) D hD F hF (hST.symm ▸ hTf)
  rw [hST] at hB
  refine ⟨M,y,hgate,?_⟩
  rw [actual_projective_section_affine_eq hV.1 M hcenter]
  exact ⟨hTf.image _,by rw [Set.ncard_image_of_injective T (affine_projective_embedding_inj n)];exact hB⟩

theorem actual_irred_has_projective_degree {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ B:ℕ,ProjectiveDegreeLE V d B := by
  obtain ⟨B,hB⟩:=actual_affine_normalization_gen_bound hV hd
  obtain ⟨H,hH,h⟩:=actual_generic_projective_threshold (d:=d) V (B+1)
  refine ⟨B,H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hy,hf,hb⟩:=hB H hH
    have hbad:=h (sectionParameters (affineSectionParameters M (realEmbed y))) hy
    rw [sectionMatrix_parameters] at hbad
    exact (((finite_ncard_le_iff_no_many (projectiveSection V (affineSectionParameters M (realEmbed y))) B).mp ⟨hf,hb⟩) hbad).elim
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mpr hnone

theorem actual_generic_no_infinity {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        ∀ z∈projectiveSection V C,z 0≠0 := by
  let s:=projectiveSectionLocus (d:=d) V ∩ PrimeSpectrum.zeroLocus
    ({MvPolynomial.X (Sum.inl (0:Fin (n+1)))}:Set (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ))
  have hs:IsConstructible s:=(projectiveSectionLocus_constructible V).inter (mvPolynomial_spec_zeroLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔ ∃ z∈projectiveSection V (sectionMatrix y),z 0=0:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s from rfl,
      rightParameterHom_complex_image s hs]
    apply exists_congr
    intro z
    change coordEvalSpec (Sum.elim z y)∈s ↔ _
    unfold s
    rw [mem_inter_iff,projectiveSectionLocus_eval,PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
    simp
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,fun C hC z hz hz0=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hG,hcenter,hf⟩:=actual_good_center_normalization_with_gate hV hd hH
    have hbad:coordEvalSpec (sectionParameters (affineSectionParameters M (realEmbed y)))∈t:=h _ hG
    obtain ⟨w,hw,hw0⟩:=(he _).mp hbad
    rw [sectionMatrix_parameters,actual_projective_section_affine_eq hV.1 M hcenter] at hw
    obtain ⟨x,hx,rfl⟩:=hw
    exact one_ne_zero hw0
  · apply h _ hC
    exact (he _).mpr ⟨z,by simpa only [sectionMatrix_parameters] using hz,hz0⟩

theorem projective_section_affine_eq_of_no_infty {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (C:Fin d → ComplexCoords (n+1)) (h0:∀ z∈projectiveSection V C,z 0≠0):
    projectiveSection V C=(fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' affineComplexSection V C := by
  apply le_antisymm _ (affineComplexSection_embedding V C)
  intro z hz
  have hz1:z 0=1:=by
    obtain ⟨i,hi,hiz⟩:=hz.1.1
    have hi0:i=0:=by
      by_cases he:i=0
      · exact he
      · exact (h0 z hz (hiz 0 (Fin.pos_iff_ne_zero.mpr he))).elim
    rwa [hi0] at hi
  have he:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←hz1];exact (Fin.cons_self_tail z).symm
  have hCone:ProjectiveConePred V (Fin.cons (1:ℂ) (Fin.tail z)):=he ▸ hz.1.2
  refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp hCone,?_⟩,he.symm⟩
  intro i
  have h:=hz.2 i
  rw [he,Fin.sum_univ_succ] at h
  simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using h

theorem actual_affine_sections_avoid_lowdim {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (hd:complexDimension V<(d:WithBot ℕ∞)):
    ∃ H:CoordRing (d*(n+1)),H≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        affineComplexSection V C=∅ := by
  let s:=projectiveSectionLocus (d:=d) V ∩ PrimeSpectrum.zeroLocus
    ({MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1}:Set (MvPolynomial (Fin (n+1)⊕Fin (d*(n+1))) ℂ))
  have hs:IsConstructible s:=(projectiveSectionLocus_constructible V).inter (mvPolynomial_spec_zeroLocus_constructible _)
  let t:=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s
  have ht:IsConstructible t:=PrimeSpectrum.isConstructible_comap_image (rightParameterHom_finitePresentation _ _) hs
  have he:∀ y:ComplexCoords (d*(n+1)),coordEvalSpec y∈t ↔ (affineComplexSection V (sectionMatrix y)).Nonempty:=by
    intro y
    rw [show t=PrimeSpectrum.comap (rightParameterHom (d*(n+1)) (n+1)) '' s from rfl,
      rightParameterHom_complex_image s hs]
    constructor
    · rintro ⟨z,hz⟩
      have hsec: z∈projectiveSection V (sectionMatrix y):=(projectiveSectionLocus_eval _ _ _).mp hz.1
      have h0:z 0=1:=by
        have H:= ((PrimeSpectrum.mem_zeroLocus _ _).mp hz.2) (Set.mem_singleton _)
        change MvPolynomial.eval (Sum.elim z y) (MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1)=0 at H
        simpa [sub_eq_zero] using H
      have hEq:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←h0];exact (Fin.cons_self_tail z).symm
      refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp (hEq ▸ hsec.1.2),?_⟩⟩
      intro j
      have h:=hsec.2 j
      rw [hEq,Fin.sum_univ_succ] at h
      simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using h
    · rintro ⟨x,hx⟩
      refine ⟨Fin.cons (1:ℂ) x,⟨(projectiveSectionLocus_eval _ _ _).mpr
        (affineComplexSection_embedding V _ ⟨x,hx,rfl⟩),?_⟩⟩
      rw [PrimeSpectrum.mem_zeroLocus,Set.singleton_subset_iff]
      change MvPolynomial.eval (Sum.elim (Fin.cons (1:ℂ) x) y) (MvPolynomial.X (Sum.inl (0:Fin (n+1)))-1)=0
      simp
  obtain ⟨H,hH,h⟩:=actual_constructible_generic_dichotomy t ht
  refine ⟨H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y0,hy0⟩:=real_generic_section_exists hH
    obtain ⟨F,hF,hFval⟩:=actual_image_polynomial_of_dim_lt hV hd (complexMatrixProjection M)
    let U:Set (RealCoords d):={y|MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y))) H≠0}
    have hU:IsOpen U:=section_coeff_y_open H M
    obtain ⟨y,hy,hyF⟩:∃ y∈U,MvPolynomial.eval (realEmbed y) F≠0:=by
      by_cases Hgood:∃ y∈U,MvPolynomial.eval (realEmbed y) F≠0
      · exact Hgood
      · push_neg at Hgood
        exact (hF (complexPoly_zero_of_real_open F U hU ⟨y0,hy0⟩ Hgood)).elim
    obtain ⟨z,hz⟩:=(he _).mp (h (sectionParameters (affineSectionParameters M (realEmbed y))) hy)
    rw [sectionMatrix_parameters] at hz
    have hyz:complexMatrixProjection M z=realEmbed y:=by
      funext i
      have H:=hz.2 i
      change -(y i:ℂ)+(∑ j:Fin n,(M i j:ℂ)*z j)=0 at H
      change (∑ j:Fin n,(M i j:ℂ)*z j)=(y i:ℂ)
      linear_combination H
    exact (hyF (hyz ▸ hFval z hz.1)).elim
  · apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    apply h (sectionParameters C) hC
    exact (he _).mpr (by simpa only [sectionMatrix_parameters] using hne)

theorem actual_generic_projective_count_positive {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)):
    ∃ (b:ℕ) (G:CoordRing (d*(n+1))),1≤b∧G≠0∧
      ∀ C:Fin d → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) G≠0 →
        (projectiveSection V C).Finite∧(projectiveSection V C).ncard=b := by
  obtain ⟨B,hB⟩:=actual_irred_has_projective_degree hV hd
  obtain ⟨b,G,hb,hG,hcount⟩:=actual_generic_projective_count hB
  obtain ⟨M,y,hgate,hcenter,hfib⟩:=actual_good_center_normalization_with_gate hV hd hG
  have H:=hcount (affineSectionParameters M (realEmbed y)) hgate
  have he:=actual_projective_section_affine_eq hV.1 M hcenter (realEmbed y)
  have hne:(projectiveSection V (affineSectionParameters M (realEmbed y))).Nonempty:=by rw [he];exact (hfib _).2.image _
  have hpos:0<b:=H.2 ▸ hne.ncard_pos H.1
  exact ⟨b,G,Nat.succ_le_of_lt hpos,hG,hcount⟩

def affineRowPoly {n:ℕ} (C:ComplexCoords (n+1)):CoordRing n:=
  MvPolynomial.C (C 0)+∑ j:Fin n,MvPolynomial.C (C j.succ)*MvPolynomial.X j

theorem affineRowPoly_eval {n:ℕ} (C:ComplexCoords (n+1)) (x:ComplexCoords n):
    MvPolynomial.eval x (affineRowPoly C)=C 0+∑ j:Fin n,C j.succ*x j:=by
  simp [affineRowPoly,map_sum]

theorem finite_pairwise_union_ncard {ι α:Type*} [Fintype ι] (S:ι → Set α)
    (hS:∀ i,(S i).Finite) (hpair:Pairwise (fun i j=>Disjoint (S i) (S j))):
    (⋃ i,S i).Finite∧(⋃ i,S i).ncard=∑ i,(S i).ncard := by
  classical
  let F:ι → Finset α:=fun i=>(hS i).toFinset
  let U:=Finset.univ.biUnion F
  have he:↑U=(⋃ i,S i):=by
    ext z
    simp [U,F,Set.Finite.mem_toFinset]
  have hf:(⋃ i,S i).Finite:=he ▸ U.finite_toSet
  refine ⟨hf,?_⟩
  have hc:U.card=∑ i,(F i).card:=by
    apply Finset.card_biUnion
    intro i hi j hj hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact Set.disjoint_left.mp (hpair hij) ((hS i).mem_toFinset.mp hz) ((hS j).mem_toFinset.mp hz')
  rw [←he,Set.ncard_coe_finset,hc]
  apply Finset.sum_congr rfl
  intro i hi
  exact (Set.ncard_eq_toFinset_card (S i) (hS i)).symm

theorem actual_linear_cut_degree_sum {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V)
    (a:ComplexCoords (n+1)) (ha:affineRowPoly a∉MvPolynomial.vanishingIdeal ℂ V):
    ProjectiveVarietyBudget k B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  obtain ⟨m,W,hW,hWi⟩:=actual_arbitrary_cut_pure_cover hV.1 hV.2.1 (affineRowPoly a) ha
  choose b G hb hG hcount using fun i=>actual_generic_projective_count_positive (hWi i).1 (hWi i).2.1
  choose E hE hInf using fun i=>actual_generic_no_infinity (hWi i).1 (hWi i).2.1
  have hPairs:∀ p:Fin m×Fin m,∃ H:CoordRing (k*(n+1)),H≠0∧
      ∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
        (p.1≠p.2 → affineComplexSection (W p.1∩W p.2) C=∅):=by
    intro p
    by_cases h:p.1=p.2
    · exact ⟨1,one_ne_zero,fun _ _ H=>(H h).elim⟩
    · have hAlg:=inter_algebraic (hWi p.1).1.1 (hWi p.2).1.1
      have hlt:=proper_dimension_drop (hWi p.1).1 hAlg
        ⟨inter_subset_left,fun H=>(hWi p.1).2.2 p.2 h (H.trans inter_subset_right)⟩
      rw [(hWi p.1).2.1] at hlt
      obtain ⟨H,hH,havoid⟩:=actual_affine_sections_avoid_lowdim hAlg (dim_lt_nat_of_add_one_le hlt)
      exact ⟨H,hH,fun C hC _=>havoid C hC⟩
  choose H hH hAvoid using hPairs
  let P:CoordRing (k*(n+1)):=(∏ i,G i)*(∏ i,E i)*(∏ p:Fin m×Fin m,H p)
  have hP:P≠0:=mul_ne_zero
    (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>hG i)) (Finset.prod_ne_zero_iff.mpr (fun i _=>hE i)))
    (Finset.prod_ne_zero_iff.mpr (fun p _=>hH p))
  obtain ⟨M,y,hgate⟩:=real_generic_section_exists hP
  let C:=affineSectionParameters M (realEmbed y)
  change MvPolynomial.eval (sectionParameters C) P≠0 at hgate
  unfold P at hgate
  simp only [map_mul,map_prod] at hgate
  have hGC:∀ i,MvPolynomial.eval (sectionParameters C) (G i)≠0:=fun i=>
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hgate)) i (Finset.mem_univ i)
  have hEC:∀ i,MvPolynomial.eval (sectionParameters C) (E i)≠0:=fun i=>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hgate)) i (Finset.mem_univ i)
  have hHC:∀ p:Fin m×Fin m,MvPolynomial.eval (sectionParameters C) (H p)≠0:=fun p=>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hgate) p (Finset.mem_univ p)
  let T:=fun i=>affineComplexSection (W i) C
  have hT:∀ i,(T i).Finite∧(T i).ncard=b i := by
    intro i
    have h:=hcount i C (hGC i)
    rw [projective_section_affine_eq_of_no_infty (hWi i).1.1 C (hInf i C (hEC i))] at h
    exact ⟨h.1.of_finite_image (affine_projective_embedding_inj n).injOn,
      (Set.ncard_image_of_injective (T i) (affine_projective_embedding_inj n)) ▸ h.2⟩
  have hpair:Pairwise (fun i j=>Disjoint (T i) (T j)):=by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hx'
    have hh:=hAvoid (i,j) C (hHC (i,j)) hij
    have hm:x∈affineComplexSection (W i∩W j) C:=⟨⟨hx.1,hx'.1⟩,hx.2⟩
    rw [hh] at hm
    exact hm
  have hUnion:=finite_pairwise_union_ncard T (fun i=>(hT i).1) hpair
  have he:affineComplexSection V (Fin.cons a C)=⋃ i,T i:=by
    ext x
    constructor
    · intro hx
      have hF:MvPolynomial.eval x (affineRowPoly a)=0:=by
        rw [affineRowPoly_eval]
        exact hx.2 0
      have hxW:x∈V∩{z|MvPolynomial.eval z (affineRowPoly a)=0}:=⟨hx.1,hF⟩
      rw [hW] at hxW
      obtain ⟨i,hi⟩:=mem_iUnion.mp hxW
      exact mem_iUnion.mpr ⟨i,hi,fun j=>hx.2 j.succ⟩
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hw:x∈V∩{z|MvPolynomial.eval z (affineRowPoly a)=0}:=hW.symm ▸ mem_iUnion.mpr ⟨i,hi.1⟩
      refine ⟨hw.1,?_⟩
      intro j
      cases j using Fin.cases with
      | zero=>exact (affineRowPoly_eval a x).symm ▸ hw.2
      | succ j=>exact hi.2 j
  have hs:=actual_special_affine_section_le hV.1 hV.2.1 hV.2.2.2 (Fin.cons a C) (he.symm ▸ hUnion.1)
  rw [he,hUnion.2] at hs
  have hsum:(∑ i,b i)≤B:=by simpa only [(hT _).2] using hs
  refine ⟨m,W,fun _=>k,b,hW,fun i=>⟨le_rfl,(hWi i).1,(hWi i).2.1,hb i,?_⟩,hsum⟩
  exact ⟨G i,hG i,fun C hC=>⟨(hcount i C hC).1,le_of_eq (hcount i C hC).2⟩⟩

end
end R163.Actual

end

/-! ## R163.ActualLinearCutIteration -/

@[expose] public section

/-! Arbitrary repeated affine hyperplane intersections preserve total
actual projective degree even when excess-dimensional components persist. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_irred_linear_cut_budget {n d B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget d B V) (a:ComplexCoords (n+1)):
    ProjectiveVarietyBudget d B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  by_cases ha:affineRowPoly a∈MvPolynomial.vanishingIdeal ℂ V
  · have he:V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}=V:=
      inter_eq_left.mpr (fun x hx=>ha x hx)
    rw [he]
    refine ⟨1,fun _=>V,fun _=>d,fun _=>B,?_,fun _=>⟨le_rfl,hV⟩,?_⟩
    · ext x; simp
    · simp
  · cases d with
    | zero=>
      have hfin:V.Finite:=actual_zero_dim_finite hV.1.1 (le_of_eq hV.2.1)
      obtain ⟨c,hc⟩:=irred_finite_polynomial_image_constant hV.1 (affineRowPoly a) (hfin.image _)
      have hc0:c≠0:=by intro h;exact ha (fun x hx=>hc x hx ▸ h)
      have he:V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hz⟩
        exact hc0 ((hc x hx).symm.trans hz)
      rw [he]
      exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,(fun i=>Fin.elim0 i),by simp⟩
    | succ d=>
      obtain ⟨m,W,e,b,he,hWe,hB⟩:=actual_linear_cut_degree_sum hV a ha
      exact ⟨m,W,e,b,he,fun i=>⟨(hWe i).1.trans (Nat.le_succ _),(hWe i).2⟩,hB⟩

theorem actual_projective_variety_linear_cut {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (a:ComplexCoords (n+1)):
    ProjectiveVarietyBudget k B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  classical
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  choose r P e c hP hPi hcb using fun i=>actual_irred_linear_cut_budget (hWi i).2 a
  let I:=Σ i:Fin m,Fin (r i)
  let E:=Fintype.equivFin I
  let Q:=fun j:Fin (Fintype.card I)=>P (E.symm j).1 (E.symm j).2
  let f:=fun j:Fin (Fintype.card I)=>e (E.symm j).1 (E.symm j).2
  let g:=fun j:Fin (Fintype.card I)=>c (E.symm j).1 (E.symm j).2
  refine ⟨Fintype.card I,Q,f,g,?_,?_ ,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hx0⟩
      rw [hW] at hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hxP:x∈W i∩{x|MvPolynomial.eval x (affineRowPoly a)=0}:=⟨hi,hx0⟩
      rw [hP i] at hxP
      obtain ⟨j,hj⟩:=mem_iUnion.mp hxP
      exact mem_iUnion.mpr ⟨E ⟨i,j⟩,by
        change x∈P (E.symm (E ⟨i,j⟩)).1 (E.symm (E ⟨i,j⟩)).2
        rw [Equiv.symm_apply_apply]
        exact hj⟩
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      let i:=(E.symm j).1
      have hxP:x∈W i∩{x|MvPolynomial.eval x (affineRowPoly a)=0}:=by
        rw [hP i]
        exact mem_iUnion.mpr ⟨(E.symm j).2,hj⟩
      exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hxP.1⟩,hxP.2⟩
  · intro j
    exact ⟨(hPi _ _).1.trans (hWi _).1,(hPi _ _).2⟩
  · have hsum:(∑ j,g j)=∑ i:Fin m,∑ j:Fin (r i),c i j:=by
      calc
        _=∑ u:I,c u.1 u.2:=Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
        _=_:=Fintype.sum_sigma _
    rw [hsum]
    exact (Finset.sum_le_sum (fun i _=>hcb i)).trans hb

theorem actual_projective_variety_linear_cuts {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (L:List (ComplexCoords (n+1))):
    ProjectiveVarietyBudget k B {x∈V|∀ a∈L,MvPolynomial.eval x (affineRowPoly a)=0} := by
  induction L generalizing V with
  | nil=>simpa using hV
  | cons a L ih=>
    have H:=ih (actual_projective_variety_linear_cut hV a)
    have he:{x∈V|∀ p∈a::L,MvPolynomial.eval x (affineRowPoly p)=0}=
        {x∈V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}|∀ p∈L,MvPolynomial.eval x (affineRowPoly p)=0}:=by
      ext x
      simp [List.mem_cons, and_assoc]
    rw [he]
    exact H

end
end R163.Actual

end
