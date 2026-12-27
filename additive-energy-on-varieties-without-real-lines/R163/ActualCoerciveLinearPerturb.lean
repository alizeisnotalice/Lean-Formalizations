module

public import R163.ActualLinearCutIteration
public import R163.ActualConstructibleGate
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Calculus.LagrangeMultipliers

/-! ## R163.ActualRegularProjection -/

@[expose] public section

/-! Genuine regular finite real-linear projections: separating one-coordinate
hypersurface polynomials have simple specialized roots above a common
generic real target. -/
namespace R163.Actual
open Set Ideal MvPolynomial Polynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
theorem actual_generic_squarefree_univariate {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    :
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
      (q.map (MvPolynomial.eval y)).Separable := by
  let A := CoordRing k
  letI : StrongNormalizationMonoid A := UniqueFactorizationMonoid.normalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let K := FractionRing A
  let f := algebraMap A K
  let Q := q.map f
  have hirr : Irreducible Q :=
    (hq.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hq
  have hsep := hirr.separable
  obtain ⟨u,v,huv⟩ := (Polynomial.separable_def Q).mp hsep
  obtain ⟨d,U,hd0,hU⟩ := fractionPoly_clear u
  obtain ⟨e,V,he,hV⟩ := fractionPoly_clear v
  have hde : d*e≠0 := mul_ne_zero hd0 he
  have hcleared : (Polynomial.C e*U)*q+(Polynomial.C d*V)*q.derivative=Polynomial.C (d*e) := by
    apply Polynomial.map_injective (f:=f) (IsFractionRing.injective A K)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
    rw [show Polynomial.map f U=Polynomial.C (f d)*u from hU,show Polynomial.map f V=Polynomial.C (f e)*v from hV,←Polynomial.derivative_map]
    change (Polynomial.C (f e)*(Polynomial.C (f d)*u))*Q+
      (Polynomial.C (f d)*(Polynomial.C (f e)*v))*Q.derivative=Polynomial.C (f (d*e))
    rw [map_mul,Polynomial.C_mul]
    calc
      _=Polynomial.C (f d)*Polynomial.C (f e)*(u*Q+v*Q.derivative) := by ring
      _=_ := by rw [huv,mul_one]
  refine ⟨d*e,hde,?_⟩
  intro y hy
  let ev := MvPolynomial.eval y
  let Qy := q.map ev
  have H := congrArg (Polynomial.map ev) hcleared
  simp only [Polynomial.map_add,Polynomial.map_mul] at H
  rw [Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,←Polynomial.derivative_map] at H
  change (Polynomial.C (ev e)*U.map ev)*Qy+(Polynomial.C (ev d)*V.map ev)*Qy.derivative=Polynomial.C (ev (d*e)) at H
  have hsep' : Qy.Separable := by
    rw [Polynomial.separable_def Qy]
    refine ⟨Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev e)*U.map ev),
      Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev d)*V.map ev),?_⟩
    calc
      _=Polynomial.C (ev (d*e))⁻¹*((Polynomial.C (ev e)*U.map ev)*Qy+
        (Polynomial.C (ev d)*V.map ev)*Qy.derivative) := by ring
      _=1 := by rw [H,←Polynomial.C_mul,inv_mul_cancel₀ hy,Polynomial.C_1]
  exact hsep'

theorem finSuccEquiv_pderiv_zero {k:ℕ} (p:CoordRing (k+1)):
    MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.pderiv 0 p)=
      (MvPolynomial.finSuccEquiv ℂ k p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [MvPolynomial.pderiv_C,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq=>simp [map_add,hp,hq,Polynomial.derivative_add]
  | mul_X p i hp=>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp]
    cases i using Fin.cases with
    | zero=>simp [MvPolynomial.pderiv_X_self,MvPolynomial.finSuccEquiv_X_zero]
    | succ i=>simp [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i),MvPolynomial.finSuccEquiv_X_succ]

theorem actual_prime_coordinate_hypersurface_regular {k:ℕ} {p:CoordRing (k+1)}
    (hp:Prime p) (hs:∀ y:ComplexCoords k,∃ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0):
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0 →
      ∀ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0 →
        MvPolynomial.eval (Fin.cons t y) (MvPolynomial.pderiv 0 p)≠0 := by
  let q:=MvPolynomial.finSuccEquiv ℂ k p
  have hq:Irreducible q:=(MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ k)).2 hp.irreducible
  have hd:q.natDegree≠0:=by
    intro he
    have heq:q=Polynomial.C (q.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero he
    have hz:q.coeff 0=0:=by
      apply MvPolynomial.funext
      intro y
      obtain ⟨t,ht⟩:=hs y
      rw [MvPolynomial.eval_eq_eval_mv_eval',show MvPolynomial.finSuccEquiv ℂ k p=q from rfl,heq,Polynomial.map_C,Polynomial.eval_C] at ht
      exact ht
    exact hq.ne_zero (by rw [heq,hz,Polynomial.C_0])
  obtain ⟨G,hG,hGS⟩:=actual_generic_squarefree_univariate q hq hd
  refine ⟨G,hG,fun y hy t ht=>?_⟩
  have hroot:Polynomial.eval t (q.map (MvPolynomial.eval y))=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval']
    exact ht
  rw [MvPolynomial.eval_eq_eval_mv_eval',finSuccEquiv_pderiv_zero,←Polynomial.derivative_map]
  have hsep:=hGS y hy
  obtain ⟨u,v,huv⟩:=(Polynomial.separable_def _).mp hsep
  intro hz
  change Polynomial.eval t (Polynomial.derivative (q.map (MvPolynomial.eval y)))=0 at hz
  have H:=congrArg (Polynomial.eval t) huv
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,hroot,zero_mul,hz,mul_zero,add_zero] at H
  exact (zero_ne_one : (0:ℂ)≠1) H

theorem actual_regular_real_normalization {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):
    ∃ (M:Fin k → RealCoords n) (y:RealCoords k) (p:Fin n → CoordRing (k+1)),
      (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0) ∧
      (V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).Finite ∧
      (∀ x∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) (p j)=0) ∧
      (∀ x∈V,complexMatrixProjection M x=realEmbed y → ∀ j:Fin n,
        MvPolynomial.eval (Fin.cons (x j) (realEmbed y)) (MvPolynomial.pderiv 0 (p j))≠0) := by
  let S:Set (Fin k → RealCoords n):={M|∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0}
  obtain ⟨M0,hM0,hcenter0⟩:=actual_projective_centers_dense n k hV hd univ isOpen_univ ⟨0,mem_univ _⟩
  obtain ⟨M,hM,g,hgi,hgint,hg⟩:=actual_normalization_dense n k hV hd S (actual_projective_center_open V) ⟨M0,hcenter0⟩
  have hsurj:complexMatrixProjection M '' V=univ:=linearNormalization_surjective hV.1 g M hg hgint hgi
  let a (j:Fin n):RealCoords n:=fun i=>if i=j then 1 else 0
  have ha:∀ j:Fin n,∀ x:ComplexCoords n,complexMatrixProjection (Fin.cons (a j) M) x=
      Fin.cons (x j) (complexMatrixProjection M x):=by
    intro j x
    funext i
    cases i using Fin.cases with
    | zero=>
      change (∑ l:Fin n,((a j l:ℝ):ℂ)*x l)=x j
      rw [Finset.sum_eq_single j]
      · simp [a]
      · intro l _ hne; simp [a,hne]
      · simp
    | succ j=>rfl
  have hP:∀ j:Fin n,∃ p:CoordRing (k+1), Prime p ∧
      (∀ x∈V,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) p=0) ∧
      ∀ y:ComplexCoords k,∃ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0:=by
    intro j
    obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hg hgint (a j)
    have hx:∀ x∈V,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) p=0:=by
      intro x hx
      rw [←ha j x]
      change complexMatrixProjection (Fin.cons (a j) M) x∈{z|MvPolynomial.eval z p=0}
      rw [←himage]
      exact ⟨x,hx,rfl⟩
    refine ⟨p,hp,hx,fun y=>?_⟩
    obtain ⟨x,hxV,hxy⟩:y∈complexMatrixProjection M '' V:=hsurj.symm ▸ mem_univ _
    exact ⟨x j,hxy ▸ hx x hxV⟩
  choose p hp hval honto using hP
  choose G hG hreg using fun j=>actual_prime_coordinate_hypersurface_regular (hp j) (honto j)
  let H:=∏ j:Fin n,G j
  have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>hG j)
  obtain ⟨y,hy⟩:∃ y:RealCoords k,MvPolynomial.eval (realEmbed y) H≠0:=by
    by_cases he:∃ y:RealCoords k,MvPolynomial.eval (realEmbed y) H≠0
    · exact he
    · push_neg at he
      exact (hH (complexPoly_eq_zero_of_real_eval _ he)).elim
  refine ⟨M,y,p,hM,linearNormalization_finite_fibers g M hg hgint _,(fun x hx j=>hval j x hx),?_⟩
  intro x hx hxy j
  have hGj:MvPolynomial.eval (realEmbed y) (G j)≠0:=by
    unfold H at hy
    rw [map_prod] at hy
    exact Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j)
  exact hreg j (realEmbed y) hGj (x j) (hxy ▸ hval j x hx)

/-- A continuous multivariate divided-difference ledger, with diagonal
values the actual partial derivatives. -/
theorem actual_polynomial_slopes {n:ℕ} (p:CoordRing n):
    ∃ L:Fin n → ComplexCoords n×ComplexCoords n → ℂ,
      (∀ j,Continuous (L j)) ∧
      (∀ x y:ComplexCoords n,MvPolynomial.eval x p-MvPolynomial.eval y p=
        ∑ j:Fin n,L j (x,y)*(x j-y j)) ∧
      (∀ j x,L j (x,x)=MvPolynomial.eval x (MvPolynomial.pderiv j p)) := by
  induction p using MvPolynomial.induction_on with
  | C c=>
    refine ⟨fun _ _=>0,fun _=>continuous_const,fun _ _=>by simp,fun _ _=>by simp [MvPolynomial.pderiv_C]⟩
  | add p q ihp ihq=>
    obtain ⟨A,hA,hAp,hAd⟩:=ihp
    obtain ⟨B,hB,hBq,hBd⟩:=ihq
    refine ⟨fun j z=>A j z+B j z,fun j=>(hA j).add (hB j),?_ ,?_⟩
    · intro x y
      rw [map_add,map_add]
      simp_rw [add_mul,Finset.sum_add_distrib,←hAp,←hBq]
      ring
    · intro j x
      simp [map_add,hAd,hBd]
  | mul_X p i ih=>
    obtain ⟨A,hA,hAp,hAd⟩:=ih
    let L:=fun j:Fin n=>fun z:ComplexCoords n×ComplexCoords n=>
      A j z*z.1 i+(if j=i then MvPolynomial.eval z.2 p else 0)
    refine ⟨L,?_ ,?_ ,?_⟩
    · intro j
      apply Continuous.add ((hA j).mul ((continuous_apply i).comp continuous_fst))
      by_cases he:j=i
      · simpa only [he,if_true,Function.comp_def] using (MvPolynomial.continuous_eval p).comp continuous_snd
      · simpa [he] using (continuous_const:Continuous (fun _:ComplexCoords n×ComplexCoords n=> (0:ℂ)))
    · intro x y
      simp only [map_mul,MvPolynomial.eval_X,L,add_mul,Finset.sum_add_distrib]
      have h1:(∑ j:Fin n,A j (x,y)*x i*(x j-y j))=(∑ j:Fin n,A j (x,y)*(x j-y j))*x i:=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h2:(∑ j:Fin n,(if j=i then MvPolynomial.eval y p else 0)*(x j-y j))=
          MvPolynomial.eval y p*(x i-y i):=by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [h1,h2,←hAp]
      ring
    · intro j x
      simp only [L,hAd,MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X]
      by_cases he:j=i
      · subst j; simp [MvPolynomial.pderiv_X_self]
      · simp [he,MvPolynomial.pderiv_X_of_ne (Ne.symm he)]

theorem continuous_complex_linear {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k):
    Continuous π := LinearMap.continuous_of_finiteDimensional π

theorem continuous_cons_complex {n:ℕ}:
    Continuous (fun p:ℂ×ComplexCoords n=>(Fin.cons p.1 p.2:ComplexCoords (n+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero=>exact continuous_fst
  | succ j=>exact (continuous_apply j).comp continuous_snd

/-- The genuine limiting secant direction at a regular fiber cannot
be a nonzero kernel direction of the fixed finite normalization. -/
theorem actual_regular_projection_no_kernel_secant {n k:ℕ} {V:Set (ComplexCoords n)}
    (M:Fin k → RealCoords n) (p:Fin n → CoordRing (k+1))
    (hp:∀ x∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) (p j)=0)
    (x0:ComplexCoords n)
    (hreg:∀ j:Fin n,MvPolynomial.eval (Fin.cons (x0 j) (complexMatrixProjection M x0)) (MvPolynomial.pderiv 0 (p j))≠0)
    (x y:ℕ → ComplexCoords n) (hx:∀ l,x l∈V) (hy:∀ l,y l∈V)
    (hxlim:Tendsto x atTop (𝓝 x0)) (hylim:Tendsto y atTop (𝓝 x0))
    (t:ℕ → ℂ) (u:ComplexCoords n)
    (hu:Tendsto (fun l=>t l • (x l-y l)) atTop (𝓝 u))
    (hkernel:complexMatrixProjection M u=0):u=0 := by
  funext j
  obtain ⟨L,hL,hDiff,hDiag⟩:=actual_polynomial_slopes (p j)
  let X (l:ℕ):ComplexCoords (k+1):=Fin.cons (x l j) (complexMatrixProjection M (x l))
  let Y (l:ℕ):ComplexCoords (k+1):=Fin.cons (y l j) (complexMatrixProjection M (y l))
  let Z:ComplexCoords (k+1):=Fin.cons (x0 j) (complexMatrixProjection M x0)
  have hX:Tendsto X atTop (𝓝 Z):=continuous_cons_complex.continuousAt.tendsto.comp
    (((continuous_apply j).continuousAt.tendsto.comp hxlim).prodMk_nhds ((continuous_complex_linear _).continuousAt.tendsto.comp hxlim))
  have hY:Tendsto Y atTop (𝓝 Z):=continuous_cons_complex.continuousAt.tendsto.comp
    (((continuous_apply j).continuousAt.tendsto.comp hylim).prodMk_nhds ((continuous_complex_linear _).continuousAt.tendsto.comp hylim))
  have hU:Tendsto (fun l=>t l • (X l-Y l)) atTop (𝓝 (Fin.cons (u j) (0:ComplexCoords k))) := by
    have he:∀ l,t l • (X l-Y l)=Fin.cons (t l*(x l j-y l j))
        (complexMatrixProjection M (t l • (x l-y l))) := by
      intro l
      funext i
      cases i using Fin.cases with
      | zero=>rfl
      | succ h=>simp [X,Y,Pi.smul_apply,Pi.sub_apply,map_sub,map_smul]
    simp_rw [he]
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.cases with
    | zero=>exact (continuous_apply j).continuousAt.tendsto.comp hu
    | succ h=>
      have H: Tendsto (fun l=>complexMatrixProjection M (t l • (x l-y l))) atTop (𝓝 (0:ComplexCoords k)):=by
        simpa only [hkernel,Function.comp_def] using (continuous_complex_linear (complexMatrixProjection M)).continuousAt.tendsto.comp hu
      exact (continuous_apply h).continuousAt.tendsto.comp H
  let A (l:ℕ):ℂ:=∑ i:Fin (k+1),L i (X l,Y l)*(t l • (X l-Y l)) i
  have hAz:∀ l,A l=0:=by
    intro l
    have hd:=hDiff (X l) (Y l)
    have hx0:=hp (x l) (hx l) j
    have hy0:=hp (y l) (hy l) j
    change MvPolynomial.eval (X l) (p j)=0 at hx0
    change MvPolynomial.eval (Y l) (p j)=0 at hy0
    rw [hx0,hy0,sub_self] at hd
    have he:A l=t l*(∑ i:Fin (k+1),L i (X l,Y l)*(X l i-Y l i)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [A,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [he,←hd,mul_zero]
  have hlim:Tendsto A atTop (𝓝 (∑ i:Fin (k+1),L i (Z,Z)*(Fin.cons (u j) (0:ComplexCoords k):ComplexCoords (k+1)) i)) := by
    apply tendsto_finsetSum
    intro i _
    exact ((hL i).continuousAt.tendsto.comp (hX.prodMk_nhds hY)).mul
      ((continuous_apply i).continuousAt.tendsto.comp hU)
  have hlim0:Tendsto A atTop (𝓝 (0:ℂ)):=by
    have he:A=(fun _=>0):=funext hAz
    rw [he]
    exact tendsto_const_nhds
  have he:=tendsto_nhds_unique hlim hlim0
  rw [Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at he
  rw [hDiag] at he
  exact (mul_eq_zero.mp he).resolve_left (hreg j)

end
end R163.Actual

end

/-! ## R163.ActualSectionCompactness -/

@[expose] public section

/-! Compactness of actual finite tuples of affine-section witnesses at a
projective center avoiding infinity. No analytic branch or fiber cardinality
assertion is assumed in the compactness receiver. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_cone_closed {n:ℕ} (V:Set (ComplexCoords n)):
    IsClosed {z:ComplexCoords (n+1)|ProjectiveConePred V z} := by
  have he:{z:ComplexCoords (n+1)|ProjectiveConePred V z}=
      ⋂ (m:ℕ) (H:CoordRing (n+1)) (_:H.IsHomogeneous m)
        (_:∀ x∈V,MvPolynomial.eval (Fin.cons (1:ℂ) x) H=0),
        {z:ComplexCoords (n+1)|MvPolynomial.eval z H=0}:=by
    ext z;simp [ProjectiveConePred]
  rw [he]
  refine isClosed_iInter (fun m=>isClosed_iInter (fun H=>isClosed_iInter (fun _=>isClosed_iInter (fun _=>?_))))
  exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const

theorem actual_algebraic_closed {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V):IsClosed V := by
  rw [hV]
  change IsClosed {x:ComplexCoords n|∀ p∈(MvPolynomial.vanishingIdeal ℂ V:Set (CoordRing n)),MvPolynomial.eval x p=0}
  rw [show {x:ComplexCoords n|∀ p∈(MvPolynomial.vanishingIdeal ℂ V:Set (CoordRing n)),MvPolynomial.eval x p=0} =
    ⋂ p:CoordRing n,⋂ (_:p∈MvPolynomial.vanishingIdeal ℂ V),{x:ComplexCoords n|MvPolynomial.eval x p=0} from by ext x;simp]
  exact isClosed_iInter (fun p=>isClosed_iInter (fun _=>isClosed_eq (MvPolynomial.continuous_eval _) continuous_const))

def unitVec {n:ℕ} (x:ComplexCoords n):ComplexCoords n:=((‖x‖⁻¹:ℝ):ℂ) • x

theorem unitVec_norm {n:ℕ} {x:ComplexCoords n} (hx:x≠0):‖unitVec x‖=1 := by
  have hp:0<‖x‖:=norm_pos_iff.mpr hx
  rw [unitVec,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ (ne_of_gt hp)]

theorem actual_section_tuple_subsequence {n k r:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (M:Fin k → RealCoords n) (y:ComplexCoords k)
    (hcenter:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (C:ℕ → (Fin k → ComplexCoords (n+1)))
    (hClim:Tendsto C atTop (𝓝 (affineSectionParameters M y)))
    (x:ℕ → Fin r → ComplexCoords n)
    (hx:∀ l i,x l i∈affineComplexSection V (C l)):
    ∃ (z:Fin r → ComplexCoords n) (φ:ℕ → ℕ),StrictMono φ ∧
      (∀ i,Tendsto (fun l=>x (φ l) i) atTop (𝓝 (z i))) ∧
      ∀ i,z i∈V∩(complexMatrixProjection M)⁻¹'{y} := by
  let U (l:ℕ) (i:Fin r):ComplexCoords (n+1):=unitVec (Fin.cons (1:ℂ) (x l i))
  have hxnorm:∀ l i,(Fin.cons (1:ℂ) (x l i):ComplexCoords (n+1))≠0:=by
    intro l i he
    exact (one_ne_zero : (1:ℂ)≠0) (congrFun he 0)
  let S:Set (Fin r → ComplexCoords (n+1)):=Set.pi univ (fun _=>Metric.sphere 0 1)
  have hS:IsCompact S:=isCompact_univ_pi (fun _=>isCompact_sphere _ _)
  have hUS:∀ l,U l∈S:=by
    intro l i _
    rw [Metric.mem_sphere,dist_zero_right]
    exact unitVec_norm (hxnorm l i)
  obtain ⟨u,huS,φ,hφ,hlim⟩:=hS.tendsto_subseq hUS
  have hUi:∀ i,Tendsto (fun l=>U (φ l) i) atTop (𝓝 (u i)):=fun i=>
    (tendsto_pi_nhds.mp hlim) i
  have hC':Tendsto (C∘φ) atTop (𝓝 (affineSectionParameters M y)):=hClim.comp hφ.tendsto_atTop
  have hCone:∀ i,ProjectiveConePred V (u i):=by
    intro i
    apply (actual_cone_closed V).mem_of_tendsto (hUi i)
    apply Eventually.of_forall
    intro l
    exact projective_cone_smul ((projective_cone_affine_iff hV _).mpr (hx (φ l) i).1) _
  have hSec:∀ i j,∑ a:Fin (n+1),affineSectionParameters M y j a*u i a=0:=by
    intro i j
    have ht:Tendsto (fun l=>∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a) atTop
        (𝓝 (∑ a:Fin (n+1),affineSectionParameters M y j a*u i a)):=by
      apply tendsto_finsetSum
      intro a ha
      exact (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC') j)) a)).mul
        ((tendsto_pi_nhds.mp (hUi i)) a)
    have hz:∀ l,(∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a)=0:=by
      intro l
      let t:ℂ:=((‖(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1))‖⁻¹:ℝ):ℂ)
      have he:(∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a)=
          t*(∑ a:Fin (n+1),C (φ l) j a*(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1)) a):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        change C (φ l) j a*(t*(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1)) a)=_
        ring
      rw [he,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_one]
      rw [(hx (φ l) i).2 j,mul_zero]
    have ht0:Tendsto (fun l=>∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a) atTop (𝓝 (0:ℂ)):=by
      simp_rw [hz];exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  have hu0:∀ i,u i 0≠0:=by
    intro i he
    have heu:u i=Fin.cons (0:ℂ) (Fin.tail (u i)):=by rw [←he];exact (Fin.cons_self_tail _).symm
    have hk:complexMatrixProjection M (Fin.tail (u i))=0:=by
      funext j
      have H:=hSec i j
      rw [heu,Fin.sum_univ_succ] at H
      simpa [affineSectionParameters,complexMatrixProjection,realEmbed] using H
    have htail:=hcenter _ (heu ▸ hCone i) hk
    have huZ:u i=0:=by rw [heu,htail];funext j;cases j using Fin.cases <;> rfl
    have h:=huS i (mem_univ _)
    simp [huZ] at h
  let z (i:Fin r):ComplexCoords n:=fun j=>u i j.succ/(u i 0)
  have hzlim:∀ i,Tendsto (fun l=>x (φ l) i) atTop (𝓝 (z i)):=by
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hr:Tendsto (fun l=>U (φ l) i j.succ/U (φ l) i 0) atTop (𝓝 (z i j)):=
      ((tendsto_pi_nhds.mp (hUi i)) j.succ).div ((tendsto_pi_nhds.mp (hUi i)) 0) (hu0 i)
    have he:∀ l,U (φ l) i j.succ/U (φ l) i 0=x (φ l) i j:=by
      intro l
      let t:ℂ:=((‖(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1))‖⁻¹:ℝ):ℂ)
      have ht:t≠0:=by unfold t;exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (hxnorm (φ l) i))
      change (t*x (φ l) i j)/(t*1)=x (φ l) i j
      rw [mul_one,mul_div_cancel_left₀ _ ht]
    simpa only [he] using hr
  refine ⟨z,φ,hφ,hzlim,?_⟩
  intro i
  have hzV:z i∈V:=(actual_algebraic_closed hV).mem_of_tendsto (hzlim i) (Eventually.of_forall (fun l=>(hx (φ l) i).1))
  refine ⟨hzV,?_⟩
  change complexMatrixProjection M (z i)=y
  funext j
  have H:=hSec i j
  rw [Fin.sum_univ_succ] at H
  simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ] at H
  change (∑ a:Fin n,(M j a:ℂ)*(u i a.succ/u i 0))=y j
  have he:(∑ a:Fin n,(M j a:ℂ)*(u i a.succ/u i 0))=
      (∑ a:Fin n,(M j a:ℂ)*u i a.succ)/u i 0:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he,div_eq_iff (hu0 i)]
  change -(y j)*u i 0 + ∑ a:Fin n,(M j a:ℂ)*u i a.succ=0 at H
  linear_combination H

theorem actual_regular_section_limit_injective {n k r:ℕ} {V:Set (ComplexCoords n)}
    (M:Fin k → RealCoords n) (y:ComplexCoords k) (P:Fin n → CoordRing (k+1))
    (hP:∀ z∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection M z)) (P j)=0)
    (hreg:∀ z∈V,complexMatrixProjection M z=y → ∀ j:Fin n,
      MvPolynomial.eval (Fin.cons (z j) y) (MvPolynomial.pderiv 0 (P j))≠0)
    (C:ℕ → (Fin k → ComplexCoords (n+1)))
    (hClim:Tendsto C atTop (𝓝 (affineSectionParameters M y)))
    (x:ℕ → Fin r → ComplexCoords n)
    (hx:∀ l i,x l i∈affineComplexSection V (C l)) (hinj:∀ l,Function.Injective (x l))
    (z:Fin r → ComplexCoords n)
    (hzlim:∀ i,Tendsto (fun l=>x l i) atTop (𝓝 (z i)))
    (hz:∀ i,z i∈V∩(complexMatrixProjection M)⁻¹'{y}):
    Function.Injective z := by
  intro i j hij
  by_cases he:i=j
  · exact he
  exfalso
  let D (l:ℕ):ComplexCoords n:=x l i-x l j
  have hD:∀ l,D l≠0:=fun l h=>he (hinj l (sub_eq_zero.mp h))
  let U (l:ℕ):ComplexCoords n:=unitVec (D l)
  have hU:∀ l,U l∈Metric.sphere (0:ComplexCoords n) 1:=by
    intro l
    rw [Metric.mem_sphere,dist_zero_right]
    exact unitVec_norm (hD l)
  obtain ⟨u,hu,φ,hφ,hulim⟩:=(isCompact_sphere (0:ComplexCoords n) 1).tendsto_subseq hU
  have hC':Tendsto (C∘φ) atTop (𝓝 (affineSectionParameters M y)):=hClim.comp hφ.tendsto_atTop
  have hker:complexMatrixProjection M u=0:=by
    funext a
    have hlim:Tendsto (fun l=>∑ b:Fin n,C (φ l) a b.succ*U (φ l) b) atTop
        (𝓝 (∑ b:Fin n,(M a b:ℂ)*u b)):=by
      apply tendsto_finsetSum
      intro b _
      have hC'':Tendsto (fun l=>C (φ l) a b.succ) atTop (𝓝 (M a b:ℂ)):=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC') a)) b.succ
      exact hC''.mul ((tendsto_pi_nhds.mp hulim) b)
    have hZero:∀ l,(∑ b:Fin n,C (φ l) a b.succ*U (φ l) b)=0:=by
      intro l
      have h1:=(hx (φ l) i).2 a
      have h2:=(hx (φ l) j).2 a
      have hEq:(∑ b:Fin n,C (φ l) a b.succ*D (φ l) b)=0:=by
        simp only [D,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
        linear_combination h1-h2
      let t:ℂ:=((‖D (φ l)‖⁻¹:ℝ):ℂ)
      have heq:(∑ b:Fin n,C (φ l) a b.succ*U (φ l) b)=
          t*(∑ b:Fin n,C (φ l) a b.succ*D (φ l) b):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        change C (φ l) a b.succ*(t*D (φ l) b)=_
        ring
      rw [heq,hEq,mul_zero]
    have hlim0:Tendsto (fun l=>∑ b:Fin n,C (φ l) a b.succ*U (φ l) b) atTop (𝓝 (0:ℂ)):=by
      simp_rw [hZero];exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  have hu0:u=0:=actual_regular_projection_no_kernel_secant M P hP (z i)
    (fun b=>by have H:=hreg (z i) (hz i).1 (hz i).2 b; rwa [show complexMatrixProjection M (z i)=y from (hz i).2])
    (fun l=>x (φ l) i) (fun l=>x (φ l) j)
    (fun l=>(hx (φ l) i).1) (fun l=>(hx (φ l) j).1)
    ((hzlim i).comp hφ.tendsto_atTop) (hij.symm ▸ ((hzlim j).comp hφ.tendsto_atTop))
    (fun l=>((‖D (φ l)‖⁻¹:ℝ):ℂ)) u hulim hker
  simp [hu0] at hu

end
end R163.Actual

end

/-! ## R163.ActualRegularSectionDegree -/

@[expose] public section

/-! A regular genuine finite complementary section computes an upper
bound for the actual projective degree. Only verified algebraic roots,
compact unit representatives, and actual secant limits enter. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_polynomial_good_parameter_sequence {n:ℕ} {H:CoordRing n} (hH:H≠0)
    (w0:RealCoords n):
    ∃ w:ℕ → RealCoords n,Tendsto w atTop (𝓝 w0)∧∀ l,MvPolynomial.eval (realEmbed (w l)) H≠0 := by
  have hnear:∀ l:ℕ,∃ w:RealCoords n,dist w w0<1/((l:ℝ)+1)∧MvPolynomial.eval (realEmbed w) H≠0:=by
    intro l
    have hp:0<1/((l:ℝ)+1):=by positivity
    let U:=Metric.ball w0 (1/((l:ℝ)+1))
    by_cases h:∃ w∈U,MvPolynomial.eval (realEmbed w) H≠0
    · exact h
    · push_neg at h
      exact (hH (complexPoly_zero_of_real_open H U Metric.isOpen_ball ⟨w0,Metric.mem_ball_self hp⟩ h)).elim
  choose w hw hval using hnear
  refine ⟨w,?_,hval⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) (fun l=>(hw l).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem actual_regular_section_calculates_degree_upper {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (M:Fin k → RealCoords n) (y:RealCoords k) (P:Fin n → CoordRing (k+1))
    (hcenter:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (hfinite:(V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).Finite)
    (hP:∀ z∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection M z)) (P j)=0)
    (hreg:∀ z∈V,complexMatrixProjection M z=realEmbed y → ∀ j:Fin n,
      MvPolynomial.eval (Fin.cons (z j) (realEmbed y)) (MvPolynomial.pderiv 0 (P j))≠0):
    ProjectiveDegreeLE V k (V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).ncard := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let B:=T.ncard
  let r:=B+1
  obtain ⟨G,hG,h⟩:=actual_generic_projective_threshold (d:=k) V r
  refine ⟨G,hG,fun C hC=>?_⟩
  rcases h with h|h
  · exfalso
    obtain ⟨E,hE,hEgen⟩:=actual_generic_no_infinity hV hd
    let w0:RealCoords (k*(n+1)):=fun u=>
      (Fin.cons (-y (finProdFinEquiv.symm u).1) (M (finProdFinEquiv.symm u).1):RealCoords (n+1)) (finProdFinEquiv.symm u).2
    have hw0:sectionMatrix (realEmbed w0)=affineSectionParameters M (realEmbed y):=by
      funext i j
      simp only [w0,sectionMatrix,realEmbed,affineSectionParameters,Equiv.symm_apply_apply]
      cases j using Fin.cases <;> simp [realEmbed]
    obtain ⟨w,hw,hwG⟩:=actual_polynomial_good_parameter_sequence (mul_ne_zero hG hE) w0
    let A(l:ℕ):Fin k → ComplexCoords (n+1):=sectionMatrix (realEmbed (w l))
    have hA:Tendsto A atTop (𝓝 (affineSectionParameters M (realEmbed y))):=by
      rw [←hw0]
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hw) (finProdFinEquiv (i,j)))
    have hW:∀ l,∃ x:Fin r → ComplexCoords n,(∀ i,x i∈affineComplexSection V (A l))∧Function.Injective x:=by
      intro l
      have hg:MvPolynomial.eval (realEmbed (w l)) G≠0:=left_ne_zero_of_mul (by simpa only [map_mul] using hwG l)
      have he:MvPolynomial.eval (realEmbed (w l)) E≠0:=right_ne_zero_of_mul (by simpa only [map_mul] using hwG l)
      have hPE:sectionParameters (sectionMatrix (realEmbed (w l)))=realEmbed (w l):=by
        funext u
        change realEmbed (w l) (finProdFinEquiv (finProdFinEquiv.symm u))=realEmbed (w l) u
        rw [Equiv.apply_symm_apply]
      have hC0:=hEgen (A l) (by simpa only [A,hPE] using he)
      obtain ⟨f,hf,hfi⟩:=h (realEmbed (w l)) hg
      have hEq:=projective_section_affine_eq_of_no_infty hV.1 (A l) hC0
      have hpre:∀ i:Fin r,∃ x∈affineComplexSection V (A l),Fin.cons (1:ℂ) x=f i:=by
        intro i
        have H:f i∈projectiveSection V (A l):=hf i
        rw [hEq] at H
        exact H
      choose x hx hxe using hpre
      refine ⟨x,hx,?_⟩
      intro i j hij
      apply hfi
      rw [←hxe i,←hxe j,hij]
    choose x hx hinj using hW
    obtain ⟨z,φ,hφ,hzlim,hz⟩:=actual_section_tuple_subsequence hV.1 M (realEmbed y) hcenter A hA x hx
    have hzi:=actual_regular_section_limit_injective M (realEmbed y) P hP hreg (A∘φ)
      (hA.comp hφ.tendsto_atTop) (x∘φ) (fun l i=>hx (φ l) i) (fun l=>hinj (φ l)) z hzlim hz
    exact ((finite_ncard_le_iff_no_many T B).mp ⟨hfinite,le_rfl⟩) ⟨z,hz,hzi⟩
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mpr hnone

end
end R163.Actual

end

/-! ## R163.ActualProductDegree -/

@[expose] public section

/-! The actual product has degree at most the product of the two actual
projective degrees; regular block sections supply the degree budget. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def blockLeftLinear (n m:ℕ):ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords n where
  toFun:=blockLeft
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def blockRightLinear (n m:ℕ):ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords m where
  toFun:=blockRight
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def blockMatrix {n m d e:ℕ} (M:Fin d → RealCoords n) (N:Fin e → RealCoords m):
    Fin (d+e) → RealCoords (n+m):=
  Fin.addCases (fun i=>Fin.addCases (M i) (fun _=>0)) (fun i=>Fin.addCases (fun _=>0) (N i))

theorem blockMatrix_projection {n m d e:ℕ} (M:Fin d → RealCoords n) (N:Fin e → RealCoords m):
    complexMatrixProjection (blockMatrix M N)=blockMap (complexMatrixProjection M) (complexMatrixProjection N) := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin (n+m),(blockMatrix M N i j:ℂ)*x j)=
    blockPack (complexMatrixProjection M (blockLeft x)) (complexMatrixProjection N (blockRight x)) i
  cases i using Fin.addCases <;> rw [Fin.sum_univ_add] <;> simp [blockMatrix,blockPack,blockLeft,blockRight,complexMatrixProjection]

theorem block_projection_cone_avoids {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (M:Fin d → RealCoords n) (N:Fin e → RealCoords m)
    (hM:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x)→complexMatrixProjection M x=0→x=0)
    (hN:∀ x:ComplexCoords m,ProjectiveConePred W (Fin.cons 0 x)→complexMatrixProjection N x=0→x=0):
    ∀ z:ComplexCoords (n+m),ProjectiveConePred (actualProduct V W) (Fin.cons 0 z)→
      complexMatrixProjection (blockMatrix M N) z=0→z=0 := by
  intro z hz hzero
  obtain ⟨x,hx⟩:=irred_nonempty_actual hV
  obtain ⟨y,hy⟩:=irred_nonempty_actual hW
  have hL:blockLeftLinear n m '' actualProduct V W=V:=by
    apply le_antisymm
    · rintro w ⟨z,hz,rfl⟩
      exact hz.1
    · intro z hz
      refine ⟨blockPack z y,?_,blockLeft_pack _ _⟩
      change blockLeft (blockPack z y)∈V∧blockRight (blockPack z y)∈W
      rw [blockLeft_pack,blockRight_pack]
      exact ⟨hz,hy⟩
  have hR:blockRightLinear n m '' actualProduct V W=W:=by
    apply le_antisymm
    · rintro w ⟨z,hz,rfl⟩
      exact hz.2
    · intro z hz
      refine ⟨blockPack x z,?_,blockRight_pack _ _⟩
      change blockLeft (blockPack x z)∈V∧blockRight (blockPack x z)∈W
      rw [blockLeft_pack,blockRight_pack]
      exact ⟨hx,hz⟩
  have hConeL:=projective_cone_linear_image (blockLeftLinear n m) hz
  have hConeR:=projective_cone_linear_image (blockRightLinear n m) hz
  rw [hL,projectiveLinearLift_cons] at hConeL
  rw [hR,projectiveLinearLift_cons] at hConeR
  rw [blockMatrix_projection] at hzero
  change blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z))=0 at hzero
  have h1:=congrArg blockLeft hzero
  have h2:=congrArg blockRight hzero
  rw [blockLeft_pack] at h1
  rw [blockRight_pack] at h2
  have hzL:=hM _ hConeL h1
  have hzR:=hN _ hConeR h2
  change blockLeft z=0 at hzL
  change blockRight z=0 at hzR
  rw [←blockPack_parts z,hzL,hzR]
  funext i
  cases i using Fin.addCases <;> simp [blockPack]

def liftLeftVar (d e:ℕ):Fin (d+1) → Fin (d+e+1):=
  Fin.cases 0 (fun j=>(Fin.castAdd e j).succ)

def liftRightVar (d e:ℕ):Fin (e+1) → Fin (d+e+1):=
  Fin.cases 0 (fun j=>(Fin.natAdd d j).succ)

theorem liftLeftVar_injective (d e:ℕ):Function.Injective (liftLeftVar d e):=by
  intro i j h
  cases i using Fin.cases with
  | zero=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      change (0:Fin (d+e+1))=(Fin.castAdd e j).succ at h
      exact (Fin.succ_ne_zero _ h.symm).elim
  | succ i=>
    cases j using Fin.cases with
    | zero=>
      change (Fin.castAdd e i).succ=(0:Fin (d+e+1)) at h
      exact (Fin.succ_ne_zero _ h).elim
    | succ j=>
      change (Fin.castAdd e i).succ=(Fin.castAdd e j).succ at h
      apply Fin.ext
      have H:=congrArg Fin.val h
      simp only [Fin.val_succ,Fin.coe_castAdd] at H ⊢
      omega

theorem liftRightVar_injective (d e:ℕ):Function.Injective (liftRightVar d e):=by
  intro i j h
  cases i using Fin.cases with
  | zero=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      change (0:Fin (d+e+1))=(Fin.natAdd d j).succ at h
      exact (Fin.succ_ne_zero _ h.symm).elim
  | succ i=>
    cases j using Fin.cases with
    | zero=>
      change (Fin.natAdd d i).succ=(0:Fin (d+e+1)) at h
      exact (Fin.succ_ne_zero _ h).elim
    | succ j=>
      change (Fin.natAdd d i).succ=(Fin.natAdd d j).succ at h
      apply Fin.ext
      have H:=congrArg Fin.val h
      simp only [Fin.val_succ,Fin.coe_natAdd] at H ⊢
      omega

theorem leftLift_eval {d e:ℕ} (p:CoordRing (d+1)) (t:ℂ) (z:ComplexCoords (d+e)):
    MvPolynomial.eval (Fin.cons t z) (MvPolynomial.rename (liftLeftVar d e) p)=
      MvPolynomial.eval (Fin.cons t (blockLeft z)) p:=by
  rw [MvPolynomial.eval_rename]
  have he:(Fin.cons t z:ComplexCoords (d+e+1)) ∘ liftLeftVar d e=Fin.cons t (blockLeft z):=by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]

theorem rightLift_eval {d e:ℕ} (p:CoordRing (e+1)) (t:ℂ) (z:ComplexCoords (d+e)):
    MvPolynomial.eval (Fin.cons t z) (MvPolynomial.rename (liftRightVar d e) p)=
      MvPolynomial.eval (Fin.cons t (blockRight z)) p:=by
  rw [MvPolynomial.eval_rename]
  have he:(Fin.cons t z:ComplexCoords (d+e+1)) ∘ liftRightVar d e=Fin.cons t (blockRight z):=by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]

theorem leftLift_pderiv_zero {d e:ℕ} (p:CoordRing (d+1)):
    MvPolynomial.pderiv 0 (MvPolynomial.rename (liftLeftVar d e) p)=
      MvPolynomial.rename (liftLeftVar d e) (MvPolynomial.pderiv 0 p):=
  MvPolynomial.pderiv_rename (liftLeftVar_injective d e) 0 p

theorem rightLift_pderiv_zero {d e:ℕ} (p:CoordRing (e+1)):
    MvPolynomial.pderiv 0 (MvPolynomial.rename (liftRightVar d e) p)=
      MvPolynomial.rename (liftRightVar d e) (MvPolynomial.pderiv 0 p):=
  MvPolynomial.pderiv_rename (liftRightVar_injective d e) 0 p

theorem actual_product_degree_le {n m d e B1 B2:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:ProjectiveIrredBudget d B1 V) (hW:ProjectiveIrredBudget e B2 W):
    ProjectiveIrredBudget (d+e) (B1*B2) (actualProduct V W) := by
  have hVW:=actual_product_irreducible hV.1 hW.1
  have hdd:=actual_product_dimension hV.1 hW.1 hV.2.1 hW.2.1
  obtain ⟨M,y,p,hM,hTf,hP,hreg⟩:=actual_regular_real_normalization hV.1 hV.2.1
  obtain ⟨N,v,q,hN,hSf,hQ,hreg'⟩:=actual_regular_real_normalization hW.1 hW.2.1
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let S:=W∩(complexMatrixProjection N)⁻¹'{realEmbed v}
  have hB1:T.ncard≤B1:=by
    have he:affineComplexSection V (affineSectionParameters M (realEmbed y))=T:=by
      ext x
      change (x∈V∧∀ i:Fin d,-(y i:ℂ)+(∑ j:Fin n,(M i j:ℂ)*x j)=0)↔
        x∈V∧complexMatrixProjection M x=realEmbed y
      constructor
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,?_⟩
        funext i
        have hh:=H i
        change (∑ j:Fin n,(M i j:ℂ)*x j)=(y i:ℂ)
        linear_combination hh
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,fun i=>?_⟩
        have hh:=congrFun H i
        change (∑ j:Fin n,(M i j:ℂ)*x j)=(y i:ℂ) at hh
        linear_combination hh
    have ht:T.Finite:=hTf
    have H:=actual_special_affine_section_le hV.1 hV.2.1 hV.2.2.2 _ (he.symm ▸ ht)
    rwa [he] at H
  have hB2:S.ncard≤B2:=by
    have he:affineComplexSection W (affineSectionParameters N (realEmbed v))=S:=by
      ext x
      change (x∈W∧∀ i:Fin e,-(v i:ℂ)+(∑ j:Fin m,(N i j:ℂ)*x j)=0)↔
        x∈W∧complexMatrixProjection N x=realEmbed v
      constructor
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,?_⟩
        funext i
        have hh:=H i
        change (∑ j:Fin m,(N i j:ℂ)*x j)=(v i:ℂ)
        linear_combination hh
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,fun i=>?_⟩
        have hh:=congrFun H i
        change (∑ j:Fin m,(N i j:ℂ)*x j)=(v i:ℂ) at hh
        linear_combination hh
    have hs:S.Finite:=hSf
    have H:=actual_special_affine_section_le hW.1 hW.2.1 hW.2.2.2 _ (he.symm ▸ hs)
    rwa [he] at H
  let A:=blockMatrix M N
  let b:RealCoords (d+e):=Fin.addCases y v
  have hb:realEmbed b=blockPack (realEmbed y) (realEmbed v):=by
    funext i
    cases i using Fin.addCases <;> simp [b,realEmbed,blockPack]
  let R:=actualProduct V W∩(complexMatrixProjection A)⁻¹'{realEmbed b}
  have hR:R=actualProduct T S:=by
    ext x
    change (blockLeft x∈V∧blockRight x∈W)∧complexMatrixProjection A x=realEmbed b ↔
      (blockLeft x∈V∧complexMatrixProjection M (blockLeft x)=realEmbed y)∧
      (blockRight x∈W∧complexMatrixProjection N (blockRight x)=realEmbed v)
    rw [show A=blockMatrix M N from rfl,blockMatrix_projection,hb]
    change (blockLeft x∈V∧blockRight x∈W)∧
      blockPack (complexMatrixProjection M (blockLeft x)) (complexMatrixProjection N (blockRight x))=
        blockPack (realEmbed y) (realEmbed v) ↔ _
    constructor
    · rintro ⟨⟨h1,h2⟩,he⟩
      have h3:=congrArg blockLeft he
      have h4:=congrArg blockRight he
      exact ⟨⟨h1,by simpa using h3⟩,⟨h2,by simpa using h4⟩⟩
    · rintro ⟨⟨h1,h3⟩,⟨h2,h4⟩⟩
      exact ⟨⟨h1,h2⟩,by rw [h3,h4]⟩
  have hpack:actualProduct T S=(fun x:ComplexCoords n×ComplexCoords m=>blockPack x.1 x.2) '' (T×ˢS):=by
    ext z
    constructor
    · intro hz
      exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      change blockLeft (blockPack x y)∈T∧blockRight (blockPack x y)∈S
      rw [blockLeft_pack,blockRight_pack]
      exact hxy
  have hfi:R.Finite:=by rw [hR,hpack];exact (hTf.prod hSf).image _
  have hB:R.ncard≤B1*B2:=by
    have hinj:Function.Injective (fun x:ComplexCoords n×ComplexCoords m=>blockPack x.1 x.2):=by
      intro a b h
      exact Prod.ext (by simpa using congrArg blockLeft h) (by simpa using congrArg blockRight h)
    rw [hR,hpack,Set.ncard_image_of_injective _ hinj]
    have he:(T×ˢ S).ncard=T.ncard*S.ncard:=by
      rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
      rw [Nat.card_congr (Equiv.Set.prod T S),Nat.card_prod]
    rw [he]
    exact Nat.mul_le_mul hB1 hB2
  let Q:Fin (n+m) → CoordRing (d+e+1):=Fin.addCases
    (fun j=>MvPolynomial.rename (liftLeftVar d e) (p j)) (fun j=>MvPolynomial.rename (liftRightVar d e) (q j))
  have hQval:∀ z∈actualProduct V W,∀ j:Fin (n+m),
      MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection A z)) (Q j)=0:=by
    intro z hz j
    rw [show A=blockMatrix M N from rfl,blockMatrix_projection]
    change MvPolynomial.eval (Fin.cons (z j)
      (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))) (Q j)=0
    cases j using Fin.addCases with
    | left j=>rw [show Q (Fin.castAdd m j)=_ from Fin.addCases_left j,leftLift_eval,blockLeft_pack];exact hP _ hz.1 j
    | right j=>rw [show Q (Fin.natAdd n j)=_ from Fin.addCases_right j,rightLift_eval,blockRight_pack];exact hQ _ hz.2 j
  have hQder:∀ z∈actualProduct V W,complexMatrixProjection A z=realEmbed b→∀ j:Fin (n+m),
      MvPolynomial.eval (Fin.cons (z j) (realEmbed b)) (MvPolynomial.pderiv 0 (Q j))≠0:=by
    intro z hz hEq j
    have hRz:z∈R:=⟨hz,hEq⟩
    rw [hR] at hRz
    rw [hb]
    cases j using Fin.addCases with
    | left j=>
      rw [show Q (Fin.castAdd m j)=_ from Fin.addCases_left j,leftLift_pderiv_zero,leftLift_eval,blockLeft_pack]
      exact hreg _ hRz.1.1 hRz.1.2 j
    | right j=>
      rw [show Q (Fin.natAdd n j)=_ from Fin.addCases_right j,rightLift_pderiv_zero,rightLift_eval,blockRight_pack]
      exact hreg' _ hRz.2.1 hRz.2.2 j
  obtain ⟨G,hG,hD⟩:=actual_regular_section_calculates_degree_upper hVW hdd A b Q
    (block_projection_cone_avoids hV.1 hW.1 M N hM hN) hfi hQval hQder
  refine ⟨hVW,hdd,Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have :=hV.2.2.1;omega) (by have :=hW.2.2.1;omega)),G,hG,?_⟩
  intro C hC
  exact ⟨(hD C hC).1,(hD C hC).2.trans hB⟩

end
end R163.Actual

end

/-! ## R163.ActualAffineBezoutFull -/

@[expose] public section

/-! Full actual nonproper affine Bezout in the original component-sum
projective degree convention, via the actual diagonal and arbitrary
hyperplane cuts. No complete intersection or smoothness assumption. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def diagonalLinear (n:ℕ):ComplexCoords n→ₗ[ℂ]ComplexCoords (n+n) where
  toFun z:=blockPack z z
  map_add' x y:=by
    funext i
    cases i using Fin.addCases <;> simp only [blockPack,Fin.addCases_left,Fin.addCases_right,Pi.add_apply]
  map_smul' t x:=by
    funext i
    cases i using Fin.addCases <;> simp only [blockPack,Fin.addCases_left,Fin.addCases_right,Pi.smul_apply, RingHom.id_apply]

def IsDiagonal {n:ℕ} (Z:Set (ComplexCoords (n+n))):Prop:=
  ∀ z∈Z,blockLeft z=blockRight z

theorem actual_linear_preimage_algebraic {n m:ℕ} {Z:Set (ComplexCoords m)}
    (hZ:IsAlgebraic Z) (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m):
    IsAlgebraic (π⁻¹'Z) := by
  apply le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _)
  intro x hx
  change π x∈Z
  rw [hZ]
  intro p hp
  have H:complexLinearPullback π p∈MvPolynomial.vanishingIdeal ℂ (π⁻¹'Z):=by
    intro z hz
    change MvPolynomial.eval z (complexLinearPullback π p) = 0
    rw [complexLinearPullback_eval]
    exact hp _ hz
  change MvPolynomial.eval (π x) p = 0
  rw [←complexLinearPullback_eval π p x]
  exact hx _ H

theorem actual_linear_image_irred_of_algebraic {n m:ℕ} {Z:Set (ComplexCoords n)}
    (hZ:IsIrreducibleAlgebraic Z) (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m)
    (hW:IsAlgebraic (π '' Z)):IsIrreducibleAlgebraic (π '' Z) := by
  refine ⟨hW,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨z,hz⟩:=irred_nonempty_actual hZ
    intro he
    have h1:(1:CoordRing m)∈MvPolynomial.vanishingIdeal ℂ (π '' Z):=by rw [he];trivial
    exact (one_ne_zero:(1:ℂ)≠0) (by simpa using h1 (π z) ⟨z,hz,rfl⟩)
  · intro p q hpq
    have H:complexLinearPullback π p * complexLinearPullback π q∈MvPolynomial.vanishingIdeal ℂ Z:=by
      intro z hz
      change MvPolynomial.eval z (complexLinearPullback π p * complexLinearPullback π q) = 0
      rw [map_mul,complexLinearPullback_eval,complexLinearPullback_eval,←map_mul]
      exact hpq _ ⟨z,hz,rfl⟩
    rcases hZ.2.mem_or_mem H with H|H
    · left
      rintro x ⟨z,hz,rfl⟩
      change MvPolynomial.eval (π z) p = 0
      rw [←complexLinearPullback_eval π p z]
      exact H z hz
    · right
      rintro x ⟨z,hz,rfl⟩
      change MvPolynomial.eval (π z) q = 0
      rw [←complexLinearPullback_eval π q z]
      exact H z hz

theorem actual_surjective_image_dimension_le {n m d e:ℕ} {Z:Set (ComplexCoords n)}
    {W:Set (ComplexCoords m)} (hZ:IsIrreducibleAlgebraic Z) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension Z=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞))
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m) (hπ:π '' Z=W):e≤d := by
  by_cases h:e≤d
  · exact h
  exfalso
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hW he
  have hsurj:complexMatrixProjection M '' W=univ:=linearNormalization_surjective hW.1 g M hM hgint hgi
  let L:=(complexMatrixProjection M).comp π
  have hL:L '' Z=univ:=by change (fun z=>complexMatrixProjection M (π z)) '' Z=univ;rw [←Set.image_image (f:=π) (g:=complexMatrixProjection M),hπ,hsurj]
  obtain ⟨p,hp,hpval⟩:=actual_irred_image_polynomial hZ hd (Nat.lt_of_not_ge h) L
  apply hp
  apply MvPolynomial.funext
  intro x
  obtain ⟨z,hz,rfl⟩:x∈L '' Z:=hL.symm ▸ mem_univ _
  rw [map_zero]
  exact hpval z hz

theorem diagonal_receiver_preimage {n:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z):
    blockLeftLinear n n '' Z=(diagonalLinear n)⁻¹'Z := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change blockPack (blockLeft z) (blockLeft z)∈Z
    have he: blockPack (blockLeft z) (blockLeft z)=z:=(congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)
    rwa [he]
  · intro hx
    exact ⟨diagonalLinear n x,hx,blockLeft_pack _ _⟩

theorem diagonal_receiver_reverse_image {n:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z):
    diagonalLinear n '' (blockLeftLinear n n '' Z)=Z := by
  rw [diagonal_receiver_preimage hZ]
  apply le_antisymm (image_preimage_subset _ _)
  intro z hz
  refine ⟨blockLeft z,?_ ,?_⟩
  · change blockPack (blockLeft z) (blockLeft z)∈Z
    have h: blockPack (blockLeft z) (blockLeft z)=z:=(congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)
    rwa [h]
  · change blockPack (blockLeft z) (blockLeft z)=z
    exact (congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)

def leftExtendRow {n:ℕ} (a:ComplexCoords (n+1)):ComplexCoords (n+n+1):=
  Fin.cons (a 0) (Fin.addCases (Fin.tail a) (fun _=>0))

theorem leftExtendRow_eval {n:ℕ} (a:ComplexCoords (n+1)) (z:ComplexCoords (n+n)):
    MvPolynomial.eval z (affineRowPoly (leftExtendRow a))=
      MvPolynomial.eval (blockLeft z) (affineRowPoly a) := by
  rw [affineRowPoly_eval,affineRowPoly_eval,Fin.sum_univ_add]
  simp only [leftExtendRow,blockLeft,Fin.cons_zero,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right,Fin.tail,zero_mul,Finset.sum_const_zero,add_zero]

theorem diagonal_receiver_section {n d:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z)
    (C:Fin d → ComplexCoords (n+1)):
    blockLeftLinear n n '' affineComplexSection Z (fun i=>leftExtendRow (C i))=
      affineComplexSection (blockLeftLinear n n '' Z) C := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,hz.1,rfl⟩,?_⟩
    intro i
    have he:MvPolynomial.eval z (affineRowPoly (leftExtendRow (C i)))=0:=by rw [affineRowPoly_eval];exact hz.2 i
    rw [leftExtendRow_eval,affineRowPoly_eval] at he
    exact he
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    intro i
    have he:MvPolynomial.eval z (affineRowPoly (leftExtendRow (C i)))=0:=by
      rw [leftExtendRow_eval,affineRowPoly_eval]
      exact h i
    rwa [affineRowPoly_eval] at he

theorem diagonal_receiver_degree {n d B:ℕ} {Z:Set (ComplexCoords (n+n))}
    (hZ:ProjectiveIrredBudget d B Z) (hdiag:IsDiagonal Z):
    ProjectiveIrredBudget d B (blockLeftLinear n n '' Z) := by
  let W:=blockLeftLinear n n '' Z
  have hWa:IsAlgebraic W:=by
    change IsAlgebraic (blockLeftLinear n n '' Z)
    rw [diagonal_receiver_preimage hdiag]
    exact actual_linear_preimage_algebraic hZ.1.1 _
  have hWi:=actual_linear_image_irred_of_algebraic hZ.1 (blockLeftLinear n n) hWa
  obtain ⟨e,he⟩:=actual_irred_dim_nat hWi
  have hle:=actual_surjective_image_dimension_le hZ.1 hWi hZ.2.1 he (blockLeftLinear n n) rfl
  have hge:=actual_surjective_image_dimension_le hWi hZ.1 he hZ.2.1 (diagonalLinear n) (diagonal_receiver_reverse_image hdiag)
  have hed:d=e:=le_antisymm hge hle
  have hdW:complexDimension W=(d:WithBot ℕ∞):=by rwa [hed]
  have hinj:InjOn (blockLeftLinear n n) Z:=by
    intro x hx y hy h
    change blockLeft x=blockLeft y at h
    calc
      x=blockPack (blockLeft x) (blockLeft x):=((congrArg (blockPack (blockLeft x)) (hdiag x hx)).trans (blockPack_parts x)).symm
      _=blockPack (blockLeft y) (blockLeft y):=congrArg (fun v=>blockPack v v) h
      _=y:=(congrArg (blockPack (blockLeft y)) (hdiag y hy)).trans (blockPack_parts y)
  obtain ⟨b,G,hb,hG,hcount⟩:=actual_generic_projective_count_positive hWi hdW
  obtain ⟨E,hE,hEgen⟩:=actual_generic_no_infinity hWi hdW
  refine ⟨hWi,hdW,hZ.2.2.1,G*E,mul_ne_zero hG hE,?_⟩
  intro C hC
  rw [map_mul] at hC
  have hC1:=hcount C (left_ne_zero_of_mul hC)
  have hC2:=hEgen C (right_ne_zero_of_mul hC)
  have heq:=projective_section_affine_eq_of_no_infty hWa C hC2
  have hAf:(affineComplexSection W C).Finite:=(heq ▸ hC1.1).of_finite_image (affine_projective_embedding_inj n).injOn
  let D:Fin d → ComplexCoords (n+n+1):=fun i=>leftExtendRow (C i)
  have hReceiver:=diagonal_receiver_section hdiag C
  have hInj:InjOn (blockLeftLinear n n) (affineComplexSection Z D):=hinj.mono (fun x hx=>hx.1)
  have hDf:(affineComplexSection Z D).Finite:=((hReceiver.symm ▸ hAf)).of_finite_image hInj
  have hDb:=actual_special_affine_section_le hZ.1 hZ.2.1 hZ.2.2.2 D hDf
  have hAfB:(affineComplexSection W C).ncard≤B:=by
    rw [←hReceiver,Set.InjOn.ncard_image hInj]
    exact hDb
  exact ⟨hC1.1,by rw [heq,Set.ncard_image_of_injective _ (affine_projective_embedding_inj n)];exact hAfB⟩

def diagonalRow (n:ℕ) (i:Fin n):ComplexCoords (n+n+1):=
  Fin.cons 0 (Fin.addCases (fun j=>if j=i then 1 else 0) (fun j=>if j=i then -1 else 0))

theorem diagonalRow_eval {n:ℕ} (i:Fin n) (z:ComplexCoords (n+n)):
    MvPolynomial.eval z (affineRowPoly (diagonalRow n i))=blockLeft z i-blockRight z i:=by
  rw [affineRowPoly_eval,Fin.sum_univ_add]
  simp only [diagonalRow,Fin.cons_zero,zero_add,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · simp [blockLeft,blockRight,sub_eq_add_neg]
  · intro j _ hj;simp [hj]
  · simp
  · intro j _ hj;simp [hj]
  · simp

theorem actual_affine_Bezout_full {n d e B1 B2:ℕ} {V W:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget d B1 V) (hW:ProjectiveIrredBudget e B2 W):
    ProjectiveVarietyBudget (d+e) (B1*B2) (V∩W) := by
  have hProd:=actual_product_degree_le hV hW
  have hBudget:ProjectiveVarietyBudget (d+e) (B1*B2) (actualProduct V W):=
    ⟨1,fun _=>actualProduct V W,fun _=>d+e,fun _=>B1*B2,by ext z;simp,fun _=>⟨le_rfl,hProd⟩,by simp⟩
  let L:=List.ofFn (diagonalRow n)
  let Z:={z∈actualProduct V W|∀ a∈L,MvPolynomial.eval z (affineRowPoly a)=0}
  have hZ:ProjectiveVarietyBudget (d+e) (B1*B2) Z:=actual_projective_variety_linear_cuts hBudget L
  have hdiag:IsDiagonal Z:=by
    intro z hz
    funext i
    have H:=hz.2 (diagonalRow n i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [diagonalRow_eval,sub_eq_zero] at H
    exact H
  have hImage:blockLeftLinear n n '' Z=V∩W:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change blockLeft z∈V∧blockLeft z∈W
      exact ⟨hz.1.1,by rw [hdiag z hz];exact hz.1.2⟩
    · rintro ⟨hx,hx'⟩
      refine ⟨blockPack x x,⟨?_,?_⟩,blockLeft_pack _ _⟩
      · change blockLeft (blockPack x x)∈V∧blockRight (blockPack x x)∈W
        rw [blockLeft_pack,blockRight_pack]
        exact ⟨hx,hx'⟩
      · intro a ha
        obtain ⟨i,hi⟩:=List.mem_ofFn.mp ha
        rw [←hi,diagonalRow_eval,blockLeft_pack,blockRight_pack,sub_self]
  obtain ⟨m,U,a,b,hU,hUi,hb⟩:=hZ
  let F:=fun i=>blockLeftLinear n n '' U i
  have hUiSub:∀ i,U i⊆Z:=by
    intro i z hz
    rw [hU]
    exact mem_iUnion.mpr ⟨i,hz⟩
  refine ⟨m,F,a,b,?_,fun i=>⟨(hUi i).1,diagonal_receiver_degree (hUi i).2 (fun z hz=>hdiag z (hUiSub i hz))⟩,hb⟩
  rw [←hImage,hU,Set.image_iUnion]


theorem actual_translation_vanishingIdeal_map {n:ℕ} (V:Set (ComplexCoords n)) (t:ComplexCoords n):
    MvPolynomial.vanishingIdeal ℂ (translated V t)=(MvPolynomial.vanishingIdeal ℂ V).map (translationEquiv t).toAlgHom.toRingHom := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective (translationEquiv t).toAlgHom.toRingHom (translationEquiv t).surjective]
  constructor
  · intro hp
    let q:=(translationEquiv t).symm p
    refine ⟨q,?_,(translationEquiv t).apply_symm_apply p⟩
    intro x hx
    change MvPolynomial.eval x (translatePoly (-t) p)=0
    rw [translatePoly_eval]
    apply hp
    change x-(-t)-t∈V
    simpa [sub_eq_add_neg,add_assoc] using hx
  · rintro ⟨p,hp,rfl⟩
    intro x hx
    change MvPolynomial.eval x (translatePoly t p)=0
    rw [translatePoly_eval]
    exact hp _ hx

theorem actual_translation_irred_dim_full {n:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (t:ComplexCoords n):
    IsIrreducibleAlgebraic (translated V t)∧complexDimension (translated V t)=complexDimension V := by
  have hmap:=actual_translation_vanishingIdeal_map V t
  haveI:(MvPolynomial.vanishingIdeal ℂ V).IsPrime:=hV.2
  let f:CoordRing n≃+*CoordRing n:=(translationEquiv t).toRingEquiv
  have he:MvPolynomial.vanishingIdeal ℂ (translated V t)=(MvPolynomial.vanishingIdeal ℂ V).map f.toRingHom:=hmap
  refine ⟨⟨translated_algebraic hV.1 t,?_⟩,?_⟩
  · rw [he]
    have hker:RingHom.ker f.toRingHom≤MvPolynomial.vanishingIdeal ℂ V:=by
      rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp f.injective]
      exact bot_le
    exact Ideal.map_isPrime_of_surjective f.surjective hker
  · unfold complexDimension
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (MvPolynomial.vanishingIdeal ℂ V) (MvPolynomial.vanishingIdeal ℂ (translated V t)) f he)).symm

theorem actual_translation_intersection_degree_full {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ProjectiveVarietyBudget k (B^2) (V∩translated V (realEmbed t)) := by
  have htrans:ProjectiveIrredBudget (k+1) B (translated V (realEmbed t)):= 
    ⟨(actual_translation_irred_dim_full hV.1 _).1,(actual_translation_irred_dim_full hV.1 _).2.trans hV.2.1,
      hV.2.2.1,actual_projective_degree_translation hV.2.2.2 _⟩
  obtain ⟨m,U,d,b,hU,hUi,hb⟩:=actual_affine_Bezout_full hV htrans
  have hdim:=translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hdim
  refine ⟨m,U,d,b,hU,fun i=>⟨?_,(hUi i).2⟩,by simpa [pow_two] using hb⟩
  have hsub:U i⊆V∩translated V (realEmbed t):=by
    intro x hx;rw [hU];exact mem_iUnion.mpr ⟨i,hx⟩
  have H:=actual_dimension_mono hsub
  rw [(hUi i).2.2.1] at H
  have HH:((d i:ℕ):WithBot ℕ∞)+1≤((k+1:ℕ):WithBot ℕ∞):=(add_le_add_left H 1).trans hdim
  rw [←Nat.cast_succ] at HH
  exact Nat.le_of_succ_le_succ (by exact_mod_cast HH)

end
end R163.Actual

end

/-! ## R163.ActualHypersurfaceDegreeFull -/

@[expose] public section

/-! Exact degree upper bound of a genuine prime affine hypersurface,
using rank-one finite affine fibers and the actual projective gate. -/
namespace R163.Actual
open Set Ideal MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_finite_hypersurface_line_bound {n:ℕ} (p:CoordRing (n+1))
    (π:ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords n) (hπ:Function.Surjective π)
    (y:ComplexCoords n)
    (hT:({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).Finite)
    (hne:({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).Nonempty):
    ({x|MvPolynomial.eval x p=0}∩π⁻¹'{y}).ncard≤p.totalDegree := by
  let K:=LinearMap.ker π
  have hdim:Module.finrank ℂ K=1:=by
    have H:=LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ,finrank_top] at H
    simp only [ComplexCoords,Module.finrank_pi,Fintype.card_fin] at H
    change n+Module.finrank ℂ K=n+1 at H
    omega
  letI:Nontrivial K:=Module.nontrivial_of_finrank_pos (by rw [hdim];decide)
  obtain ⟨v,hv⟩:=exists_ne (0:K)
  have hv0:(v:ComplexCoords (n+1))≠0:=fun h=>hv (Subtype.ext h)
  obtain ⟨x0,hx0⟩:=hne
  let f (t:ℂ):ComplexCoords (n+1):=x0+t • (v:ComplexCoords (n+1))
  let Q:=linePoly x0 (v:ComplexCoords (n+1)) p
  let S: Set ℂ:={t|Q.IsRoot t}
  have hfi:Function.Injective f:=by
    intro a b h
    have hn:∃ i:Fin (n+1),v.1 i≠0:=by
      by_cases H:∃ i:Fin (n+1),v.1 i≠0
      · exact H
      · push_neg at H; exact (hv0 (funext H)).elim
    obtain ⟨i,hi⟩:=hn
    have he:=congrFun h i
    change x0 i+a*v.1 i=x0 i+b*v.1 i at he
    exact mul_right_cancel₀ hi (add_left_cancel he)
  have he:f '' S={x|MvPolynomial.eval x p=0}∩π⁻¹'{y}:=by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,?_⟩
      · change MvPolynomial.eval (x0+t • (v:ComplexCoords (n+1))) p=0
        rw [←linePoly_eval]
        exact ht
      · change π (x0+t • (v:ComplexCoords (n+1)))=y
        rw [map_add,map_smul,show π v=0 from v.2,smul_zero,add_zero]
        exact hx0.2
    · rintro ⟨hz,hzY⟩
      have hkv:z-x0∈K:=by
        change π (z-x0)=0
        rw [map_sub,show π z=y from hzY,show π x0=y from hx0.2,sub_self]
      obtain ⟨t,ht⟩:=(finrank_eq_one_iff_of_nonzero' v hv).mp hdim ⟨z-x0,hkv⟩
      have ht':t • (v:ComplexCoords (n+1))=z-x0:=congrArg Subtype.val ht
      have hEq:f t=z:=by dsimp [f];rw [ht'];abel
      refine ⟨t,?_ ,hEq⟩
      change Q.eval t=0
      rw [show Q=linePoly x0 (v:ComplexCoords (n+1)) p from rfl,linePoly_eval,←show f t=x0+t • (v:ComplexCoords (n+1)) from rfl,hEq]
      exact hz
  have hQ:Q≠0:=by
    intro hz
    have hS:S=univ:=by ext t;simp [S,hz,Polynomial.IsRoot]
    have hf:(Set.range f).Finite:=by
      rw [←Set.image_univ,hS.symm,he]
      exact hT
    exact (Set.infinite_range_of_injective hfi) hf
  rw [←he,Set.ncard_image_of_injective _ hfi]
  exact (polynomial_root_ncard_le hQ).trans (linePoly_degree_le _ _ _)

theorem actual_prime_hypersurface_projective_budget {n:ℕ} {p:CoordRing (n+1)} (hp:Prime p):
    ProjectiveIrredBudget n p.totalDegree {x|MvPolynomial.eval x p=0} := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  let V:=MvPolynomial.zeroLocus ℂ I
  haveI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hV:IsIrreducibleAlgebraic V:=⟨actual_zeroLocus_algebraic _,(MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) I).symm ▸ inferInstance⟩
  have hd:complexDimension V=(n:WithBot ℕ∞):=by
    unfold complexDimension V
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)]
    exact prime_hypersurface_dim hp
  have he:V={x|MvPolynomial.eval x p=0}:=by
    ext x
    constructor
    · intro hx
      exact hx p (Ideal.subset_span (mem_singleton p))
    · intro hx
      have H:I≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords (n+1))):=Ideal.span_le.mpr (by
        intro q hq
        rw [mem_singleton_iff.mp hq]
        change p∈MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords (n+1)))
        rw [mem_complex_point_ideal]
        exact hx)
      exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) H (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x))
  rw [←he]
  have hpdeg:1≤p.totalDegree:=by
    by_cases h:p.totalDegree=0
    · have eq:=totalDegree_eq_zero_iff_eq_C.mp h
      have hne:p.coeff 0≠0:=fun hz=>hp.ne_zero (by rw [eq,hz,map_zero])
      exact (hp.not_unit (eq ▸ hne.isUnit.map MvPolynomial.C)).elim
    · omega
  refine ⟨hV,hd,hpdeg,?_⟩
  obtain ⟨H,hH,h⟩:=actual_generic_projective_threshold (d:=n) V (p.totalDegree+1)
  refine ⟨H,hH,fun C hC=>?_⟩
  rcases h with h|h
  · obtain ⟨M,y,hy,hcenter,hf⟩:=actual_good_center_normalization_with_gate hV hd hH
    have hsurj:Function.Surjective (complexMatrixProjection M):=fun t=>by
      obtain ⟨x,hx⟩:=(hf t).2
      exact ⟨x,hx.2⟩
    have hbound:=actual_finite_hypersurface_line_bound p (complexMatrixProjection M) hsurj (realEmbed y)
      (he ▸ (hf _).1) (he ▸ (hf _).2)
    have hT:(V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).ncard≤p.totalDegree:=by rwa [he]
    have H0:=h (sectionParameters (affineSectionParameters M (realEmbed y))) hy
    rw [sectionMatrix_parameters] at H0
    have hEq:=actual_projective_section_affine_eq hV.1 M hcenter (realEmbed y)
    have hf':(projectiveSection V (affineSectionParameters M (realEmbed y))).Finite:=by rw [hEq];exact (hf _).1.image _
    have hb':(projectiveSection V (affineSectionParameters M (realEmbed y))).ncard≤p.totalDegree:=by
      rw [hEq,Set.ncard_image_of_injective _ (affine_projective_embedding_inj _)];exact hT
    exact (((finite_ncard_le_iff_no_many _ _).mp ⟨hf',hb'⟩) H0).elim
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many _ _).mpr hnone

theorem actual_projective_budget_union {n d B1 B2:ℕ} {V W:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget d B1 V) (hW:ProjectiveVarietyBudget d B2 W):
    ProjectiveVarietyBudget d (B1+B2) (V∪W) := by
  obtain ⟨m,P,a,b,hP,hPi,hb⟩:=hV
  obtain ⟨r,Q,c,e,hQ,hQi,he⟩:=hW
  let S:Fin (m+r) → Set (ComplexCoords n):=Fin.addCases P Q
  refine ⟨m+r,S,Fin.addCases a c,Fin.addCases b e,?_,?_,?_⟩
  · ext x
    constructor
    · rintro (hx|hx)
      · rw [hP] at hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.castAdd r i,by simpa [S] using hi⟩
      · rw [hQ] at hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨Fin.natAdd m i,by
          change x∈S (Fin.natAdd m i)
          rw [show S (Fin.natAdd m i)=Q i from Fin.addCases_right i]
          exact hi⟩
    · rintro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      cases i using Fin.addCases with
      | left j=>exact Or.inl (hP.symm ▸ mem_iUnion.mpr ⟨j,by simpa [S] using hi⟩)
      | right j=>exact Or.inr (hQ.symm ▸ mem_iUnion.mpr ⟨j,by rw [show S (Fin.natAdd m j)=Q j from Fin.addCases_right j] at hi;exact hi⟩)
  · intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simpa only [Fin.addCases_left,S] using hPi j
    · simpa only [Fin.addCases_right,S] using hQi j
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right]
    exact add_le_add hb he

theorem actual_irred_product_cut_budget {n d B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget d B V) (L:List (CoordRing (n+1))) (hL:∀ p∈L,Prime p):
    ProjectiveVarietyBudget (d+n) (B*(L.map MvPolynomial.totalDegree).sum)
      (V∩{x|MvPolynomial.eval x L.prod=0}) := by
  induction L with
  | nil =>
    have he:V∩{x|MvPolynomial.eval x ([]:List (CoordRing (n+1))).prod=0}=∅:=by ext x;simp
    rw [he]
    exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,fun i=>Fin.elim0 i,by simp⟩
  | cons p L ih =>
    have hp:Prime p:=hL _ List.mem_cons_self
    have hQ:=actual_affine_Bezout_full hV (actual_prime_hypersurface_projective_budget hp)
    have hR:=ih (fun q hq=>hL _ (List.mem_cons_of_mem _ hq))
    have hUnion:=actual_projective_budget_union hQ hR
    have he:V∩{x|MvPolynomial.eval x (p::L).prod=0}=
        (V∩{x|MvPolynomial.eval x p=0})∪(V∩{x|MvPolynomial.eval x L.prod=0}):=by
      ext x
      simp [List.prod_cons,map_mul,mul_eq_zero,and_or_left]
    rw [he,List.map_cons,List.sum_cons,mul_add]
    exact hUnion

theorem actual_totalDegree_list_prod {n:ℕ} (L:List (CoordRing n)) (hL:∀ p∈L,p≠0):
    L.prod.totalDegree=(L.map MvPolynomial.totalDegree).sum := by
  induction L with
  | nil=>simp
  | cons p L ih=>
    have hL':∀ q∈L,q≠0:=fun q hq=>hL _ (List.mem_cons_of_mem _ hq)
    have hp:=hL p List.mem_cons_self
    have hprod:L.prod≠0:=List.prod_ne_zero (fun h=>hL' 0 h rfl)
    rw [List.prod_cons,MvPolynomial.totalDegree_mul_of_isDomain hp hprod,ih hL',List.map_cons,List.sum_cons]

theorem actual_polynomial_cut_degree_full {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget (k+1) B V) (F:CoordRing (n+1)) (hF:F∉MvPolynomial.vanishingIdeal ℂ V):
    ProjectiveVarietyBudget k (B*F.totalDegree) (V∩{x|MvPolynomial.eval x F=0}) := by
  have hFn:F≠0:=fun he=>hF (he ▸ Ideal.zero_mem _)
  letI:StrongNormalizationMonoid (CoordRing (n+1)):=UniqueFactorizationMonoid.normalizationMonoid
  let L:List (CoordRing (n+1)):=(UniqueFactorizationMonoid.normalizedFactors F).toList
  have hL:∀ p∈L,Prime p:=fun p hp=>UniqueFactorizationMonoid.prime_of_normalized_factor p (Multiset.mem_toList.mp hp)
  have hAssoc:Associated L.prod F:=by
    dsimp [L]
    rw [Multiset.prod_toList]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hFn
  have hFset:{x:ComplexCoords (n+1)|MvPolynomial.eval x F=0}={x|MvPolynomial.eval x L.prod=0}:=by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha⟩:=hAssoc.symm.dvd
      change MvPolynomial.eval x L.prod=0
      rw [ha,map_mul]
      exact mul_eq_zero.mpr (Or.inl hx)
    · intro hx
      obtain ⟨a,ha⟩:=hAssoc.dvd
      change MvPolynomial.eval x F=0
      rw [ha,map_mul]
      exact mul_eq_zero.mpr (Or.inl hx)
  have hDegree:(L.map MvPolynomial.totalDegree).sum≤F.totalDegree:=by
    rw [←actual_totalDegree_list_prod L (fun p hp=>(hL p hp).ne_zero)]
    obtain ⟨q,hq⟩:=hAssoc.dvd
    have hLn:L.prod≠0:=List.prod_ne_zero (fun h=>(hL 0 h).ne_zero rfl)
    have hqn:q≠0:=fun hz=>hFn (by rw [hq,hz,mul_zero])
    rw [hq,MvPolynomial.totalDegree_mul_of_isDomain hLn hqn]
    exact Nat.le_add_right _ _
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=actual_irred_product_cut_budget hV L hL
  rw [hFset]
  refine ⟨m,W,d,b,hW,fun i=>⟨?_,(hWi i).2⟩,hb.trans (Nat.mul_le_mul_left B hDegree)⟩
  have hAlg:IsAlgebraic (V∩{x|MvPolynomial.eval x F=0}):=by
    apply inter_algebraic hV.1.1
    have he:{x|MvPolynomial.eval x F=0}=MvPolynomial.zeroLocus ℂ (Ideal.span ({F}:Set (CoordRing (n+1)))):=by
      ext x
      constructor
      · intro hx
        have H:Ideal.span {F}≤MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords (n+1))):=Ideal.span_le.mpr (by
          intro q hq
          rw [mem_singleton_iff.mp hq]
          change F∈MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords (n+1)))
          rw [mem_complex_point_ideal]
          exact hx)
        exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) H (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x))
      · intro hx
        exact hx F (Ideal.subset_span (mem_singleton F))
    exact he.symm ▸ actual_zeroLocus_algebraic _
  have hdim:=proper_dimension_drop hV.1 hAlg ⟨inter_subset_left,fun H=>hF (fun x hx=>(H hx).2)⟩
  rw [hV.2.1] at hdim
  have hSub:W i⊆V∩{x|MvPolynomial.eval x F=0}:=by
    rw [hFset,hW]
    exact fun x hx=>mem_iUnion.mpr ⟨i,hx⟩
  have hh:=actual_dimension_mono hSub
  rw [(hWi i).2.2.1] at hh
  have HH:((d i:ℕ):WithBot ℕ∞)+1≤((k+1:ℕ):WithBot ℕ∞):=(add_le_add_left hh 1).trans hdim
  rw [←Nat.cast_succ] at HH
  exact Nat.le_of_succ_le_succ (by exact_mod_cast HH)

theorem actual_projective_budget_mono_degree {n d B C:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget d B V) (hBC:B≤C):ProjectiveVarietyBudget d C V := by
  obtain ⟨m,W,e,b,hW,hWi,hb⟩:=hV
  exact ⟨m,W,e,b,hW,hWi,hb.trans hBC⟩

theorem actual_projective_partition_wall_degree_full {n k B D:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V)
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords (k+1)) (hπ:π '' V=univ)
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) (hD:q.totalDegree≤D):
    ProjectiveVarietyBudget k (B*D) (actualWall V π q) := by
  cases n with
  | zero =>
    have H:=actual_irred_dimension_le_ambient hV.1 hV.2.1
    omega
  | succ n =>
    let F:=complexLinearPullback π (MvPolynomial.map Complex.ofRealHom q)
    have hF:F∉MvPolynomial.vanishingIdeal ℂ V:=by
      intro H
      have hq0:MvPolynomial.map Complex.ofRealHom q=0:=by
        apply MvPolynomial.funext
        intro y
        obtain ⟨x,hx,rfl⟩:y∈π '' V:=hπ.symm ▸ mem_univ _
        rw [map_zero,←complexLinearPullback_eval]
        exact H x hx
      exact hq (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa using hq0))
    have hFd:F.totalDegree≤D:=
      (aeval_linear_totalDegree (linearComponentPoly π) (linearComponentPoly_degree π) _).trans
        ((Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hD)
    have he:actualWall V π q=V∩{x|MvPolynomial.eval x F=0}:=by
      ext x
      simp [actualWall,F,complexLinearPullback_eval]
    rw [he]
    exact actual_projective_budget_mono_degree (actual_polynomial_cut_degree_full hV F hF) (Nat.mul_le_mul_left B hFd)

end
end R163.Actual

end

/-! ## R163.ActualPolynomialGenericFibers -/

@[expose] public section

/-! Polynomial incidence gates: generic finite fibers of every square
polynomial map, with no properness, dominance, smoothness assumptions.
For a map to higher dimension, a genuine nonzero annihilating polynomial. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def polyMap {n m:ℕ} (P:Fin m  → CoordRing n) (x:ComplexCoords n):ComplexCoords m :=
  fun i=>MvPolynomial.eval x (P i)

theorem eval_aeval_polyMap {n m:ℕ} (P:Fin m  → CoordRing n) (x:ComplexCoords n) (p:CoordRing m):
    MvPolynomial.eval x (MvPolynomial.aeval P p)=MvPolynomial.eval (polyMap P x) p:=by
  rw [MvPolynomial.aeval_eq_bind₁]
  change MvPolynomial.aeval x (MvPolynomial.bind₁ P p)=MvPolynomial.aeval (polyMap P x) p
  exact MvPolynomial.aeval_bind₁ x P p

theorem noninjective_polymap_relation {n m:ℕ} (P:Fin m  → CoordRing n)
    (h:¬ Function.Injective (MvPolynomial.aeval (R:=ℂ) P)):
    ∃ p:CoordRing m,p≠0 ∧ ∀ x,MvPolynomial.eval (polyMap P x) p=0:=by
  let f:=MvPolynomial.aeval (R:=ℂ) P
  obtain ⟨p,hp,hzero⟩:∃ p:CoordRing m,p≠0 ∧ f p=0:=by
    by_contra H
    apply h
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).2
    apply le_antisymm _ bot_le
    intro p hp
    by_contra hn
    exact H ⟨p,hn,hp⟩
  exact ⟨p,hp,fun x=>by rw [←eval_aeval_polyMap,hzero,map_zero]⟩

theorem polynomial_map_relation {n m:ℕ} (hm : n < m) (P:Fin m  → CoordRing n):
    ∃ p:CoordRing m,p≠0 ∧ ∀ x,MvPolynomial.eval (polyMap P x) p=0:=by
  apply noninjective_polymap_relation
  intro H
  have hi:AlgebraicIndependent ℂ P:=algebraicIndependent_iff_injective_aeval.mpr H
  have h:=hi.cardinalMk_le_trdeg
  rw [Cardinal.mk_fin,MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fin,Cardinal.lift_natCast] at h
  have h':m≤n:=by exact_mod_cast h
  omega

theorem actual_generic_polynomial_fibers {n:ℕ} (P:Fin n  → CoordRing n):
    ∃ G:CoordRing n,G≠0 ∧ ∀ y,MvPolynomial.eval y G≠0 → 
      ({x:ComplexCoords n|polyMap P x=y}:Set (ComplexCoords n)).Finite:=by
  classical
  by_cases h:Function.Injective (MvPolynomial.aeval (R:=ℂ) P)
  · choose p hp hp0 using fun i:Fin n=>polynomial_map_relation (Nat.lt_succ_self n)
      (Fin.cons (MvPolynomial.X i) P)
    let Q:Fin n → Polynomial (CoordRing n):=fun i=>MvPolynomial.finSuccEquiv ℂ n (p i)
    have hQ:∀ i,Q i≠0:=fun i h0=>hp i ((MvPolynomial.finSuccEquiv ℂ n).injective (h0.trans (map_zero _).symm))
    let G:=∏ i:Fin n,(Q i).leadingCoeff
    refine ⟨G,Finset.prod_ne_zero_iff.mpr (fun i _=>Polynomial.leadingCoeff_ne_zero.mpr (hQ i)),?_⟩
    intro y hy
    let R:Fin n → Polynomial ℂ:=fun i=>(Q i).map (MvPolynomial.eval y)
    have hlead:∀ i,MvPolynomial.eval y (Q i).leadingCoeff≠0:=by
      intro i hi
      apply hy
      rw [show G=∏ i:Fin n,(Q i).leadingCoeff from rfl,map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) hi
    have hR:∀ i,R i≠0:=by
      intro i hi
      have H:=congrArg (fun r:Polynomial ℂ=>r.coeff (Q i).natDegree) hi
      change ((Q i).map (MvPolynomial.eval y)).coeff (Q i).natDegree=(0:Polynomial ℂ).coeff (Q i).natDegree at H
      rw [Polynomial.coeff_map,Polynomial.coeff_zero,Polynomial.coeff_natDegree] at H
      exact hlead i H
    let S:Fin n → Set ℂ:=fun i=>{t|(R i).IsRoot t}
    have hS:∀ i,(S i).Finite:=fun i=>by
      exact Set.not_infinite.mp (fun H=>hR i ((R i).eq_zero_of_infinite_isRoot H))
    apply (Set.Finite.pi hS).subset
    intro x hx
    change x∈Set.univ.pi S
    intro i hi
    change (R i).IsRoot (x i)
    have H:=hp0 i x
    have he:polyMap (Fin.cons (MvPolynomial.X i) P) x=Fin.cons (x i) y:=by
      funext j
      cases j using Fin.cases
      · simp [polyMap]
      · rename_i j
        simpa [polyMap] using congrFun hx j
    rw [he,MvPolynomial.eval_eq_eval_mv_eval'] at H
    exact H
  · obtain ⟨G,hG,h0⟩:=noninjective_polymap_relation P h
    refine ⟨G,hG,fun y hy=>?_⟩
    have hE:({x:ComplexCoords n|polyMap P x=y}:Set (ComplexCoords n))=∅:=by
      ext x
      constructor
      · intro hx
        exact (hy (hx ▸ h0 x)).elim
      · simp
    rw [hE]
    exact Set.finite_empty

end
end R163.Actual

end

/-! ## R163.ActualMixedDegreeGate -/

@[expose] public section

/-! Mixed-degree Bezout for arbitrary polynomial cuts, and a finite
nonzero-gate count even with excess components on the gate's zero set. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_projective_univ_degree (n:ℕ):
    ProjectiveIrredBudget n 1 (univ:Set (ComplexCoords n)) := by
  have hU:=affine_univ_budget n
  refine ⟨hU.1,hU.2.1,le_rfl,?_⟩
  obtain ⟨B,G,hB,hG,hcount⟩:=actual_generic_projective_count_positive hU.1 hU.2.1
  obtain ⟨E,hE,hEn⟩:=actual_generic_no_infinity hU.1 hU.2.1
  refine ⟨G*E,mul_ne_zero hG hE,fun C hC=>?_⟩
  rw [map_mul] at hC
  have hf:=(hcount C (left_ne_zero_of_mul hC)).1
  have he:=projective_section_affine_eq_of_no_infty hU.1.1 C (hEn C (right_ne_zero_of_mul hC))
  have hF:(affineComplexSection (univ:Set (ComplexCoords n)) C).Finite:=
    ((he ▸ hf)).of_finite_image (affine_projective_embedding_inj n).injOn
  refine ⟨hf,?_⟩
  rw [he,Set.ncard_image_of_injective _ (affine_projective_embedding_inj n)]
  apply (Set.ncard_le_one hF).mpr
  intro x hx y hy
  by_contra hxy
  let f(t:ℂ):ComplexCoords n:=x+t • (y-x)
  have hfi:Function.Injective f:=by
    intro a b hab
    have H:a • (y-x)=b • (y-x):=add_left_cancel hab
    exact smul_left_injective ℂ (by simpa [sub_eq_zero,eq_comm] using hxy) H
  have hs:f '' (univ:Set ℂ)⊆affineComplexSection (univ:Set (ComplexCoords n)) C:=by
    rintro _ ⟨t,_,rfl⟩
    refine ⟨mem_univ _,fun i=>?_⟩
    have h1:=hx.2 i
    have h2:=hy.2 i
    simp only [f,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hh:(∑ j:Fin n,C i j.succ*(t*(y j)))=t*∑ j:Fin n,C i j.succ*y j:=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    have hh':(∑ j:Fin n,C i j.succ*(t*(x j)))=t*∑ j:Fin n,C i j.succ*x j:=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    rw [hh,hh']
    linear_combination (1-t)*h1+t*h2
  exact ((Set.infinite_univ.image hfi.injOn).mono hs) hF

theorem actual_irred_arbitrary_poly_cut {n d B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget d B V) (P:CoordRing (n+1)):
    ProjectiveVarietyBudget d (B*max 1 P.totalDegree) (V∩{x|MvPolynomial.eval x P=0}) := by
  by_cases hP:P∈MvPolynomial.vanishingIdeal ℂ V
  · have he:V∩{x|MvPolynomial.eval x P=0}=V:=inter_eq_left.mpr (fun x hx=>hP x hx)
    rw [he]
    exact ⟨1,fun _=>V,fun _=>d,fun _=>B,by ext x;simp,fun _=>⟨le_rfl,hV⟩,
      by simpa using Nat.mul_le_mul_left B (le_max_left 1 P.totalDegree)⟩
  · cases d with
    | zero=>
      have hfin:V.Finite:=actual_zero_dim_finite hV.1.1 (le_of_eq hV.2.1)
      obtain ⟨c,hc⟩:=irred_finite_polynomial_image_constant hV.1 P (hfin.image _)
      have hc0:c≠0:=by intro h;exact hP (fun x hx=>hc x hx ▸ h)
      have he:V∩{x|MvPolynomial.eval x P=0}=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hz⟩
        exact hc0 ((hc x hx).symm.trans hz)
      rw [he]
      exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,(fun i=>Fin.elim0 i),by simp⟩
    | succ d=>
      obtain ⟨m,W,e,b,hW,hWi,hb⟩:=actual_polynomial_cut_degree_full hV P hP
      exact ⟨m,W,e,b,hW,fun i=>⟨(hWi i).1.trans (Nat.le_succ _),(hWi i).2⟩,
        hb.trans (Nat.mul_le_mul_left B (le_max_right 1 _))⟩

theorem actual_projective_variety_poly_cut {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveVarietyBudget k B V) (P:CoordRing (n+1)):
    ProjectiveVarietyBudget k (B*max 1 P.totalDegree) (V∩{x|MvPolynomial.eval x P=0}) := by
  classical
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  choose r Q e c hQ hQi hcb using fun i=>actual_irred_arbitrary_poly_cut (hWi i).2 P
  let I:=Σ i:Fin m,Fin (r i)
  let E:=Fintype.equivFin I
  let S:=fun j:Fin (Fintype.card I)=>Q (E.symm j).1 (E.symm j).2
  let f:=fun j:Fin (Fintype.card I)=>e (E.symm j).1 (E.symm j).2
  let g:=fun j:Fin (Fintype.card I)=>c (E.symm j).1 (E.symm j).2
  refine ⟨Fintype.card I,S,f,g,?_,?_ ,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hx0⟩
      rw [hW] at hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hxQ:x∈W i∩{x|MvPolynomial.eval x P=0}:=⟨hi,hx0⟩
      rw [hQ i] at hxQ
      obtain ⟨j,hj⟩:=mem_iUnion.mp hxQ
      exact mem_iUnion.mpr ⟨E ⟨i,j⟩,by
        change x∈Q (E.symm (E ⟨i,j⟩)).1 (E.symm (E ⟨i,j⟩)).2
        rw [Equiv.symm_apply_apply]
        exact hj⟩
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      let i:=(E.symm j).1
      have hxQ:x∈W i∩{x|MvPolynomial.eval x P=0}:=by
        rw [hQ i]
        exact mem_iUnion.mpr ⟨(E.symm j).2,hj⟩
      exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hxQ.1⟩,hxQ.2⟩
  · intro j
    exact ⟨(hQi _ _).1.trans (hWi _).1,(hQi _ _).2⟩
  · have hsum:(∑ j,g j)=∑ i:Fin m,∑ j:Fin (r i),c i j:=by
      calc
        _=∑ u:I,c u.1 u.2:=Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
        _=_:=Fintype.sum_sigma _
    rw [hsum]
    calc
      _≤∑ i:Fin m,b i*max 1 P.totalDegree:=Finset.sum_le_sum (fun i _=>hcb i)
      _=(∑ i:Fin m,b i)*max 1 P.totalDegree:=by rw [Finset.sum_mul]
      _≤B*max 1 P.totalDegree:=Nat.mul_le_mul_right _ hb

theorem actual_projective_variety_poly_cuts {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveVarietyBudget k B V) (L:List (CoordRing (n+1))):
    ProjectiveVarietyBudget k (B*(L.map (fun P=>max 1 P.totalDegree)).prod)
      {x∈V|∀ P∈L,MvPolynomial.eval x P=0}:=by
  induction L generalizing V B with
  | nil=>simpa using hV
  | cons P L ih=>
    have H:=ih (actual_projective_variety_poly_cut hV P)
    have he:{x∈V|∀ p∈P::L,MvPolynomial.eval x p=0}=
        {x∈V∩{x|MvPolynomial.eval x P=0}|∀ p∈L,MvPolynomial.eval x p=0}:=by
      ext x
      simp [List.mem_cons, and_assoc]
    rw [he,List.map_cons,List.prod_cons,←mul_assoc]
    exact H

theorem actual_finite_nonzero_gate_irred {n:ℕ} {W:Set (ComplexCoords n)}
    (hW:IsIrreducibleAlgebraic W) (G:CoordRing n)
    (hfinite:(W∩{x|MvPolynomial.eval x G≠0}).Finite):
    (W∩{x|MvPolynomial.eval x G≠0}).Subsingleton:=by
  intro x hx y hy
  funext i
  let T:=hfinite.toFinset
  let P:=∏ z∈T,(MvPolynomial.X i-MvPolynomial.C (z i))
  have hP:P*G∈MvPolynomial.vanishingIdeal ℂ W:=by
    intro z hz
    change MvPolynomial.eval z (P*G)=0
    rw [map_mul]
    by_cases hg:MvPolynomial.eval z G=0
    · rw [hg,mul_zero]
    · have hm:z∈T:=hfinite.mem_toFinset.mpr ⟨hz,hg⟩
      have H:MvPolynomial.eval z P=0:=by
        rw [show P=∏ z∈T,(MvPolynomial.X i-MvPolynomial.C (z i)) from rfl,map_prod]
        exact Finset.prod_eq_zero hm (by simp)
      rw [H,zero_mul]
  haveI:(MvPolynomial.vanishingIdeal ℂ W).IsPrime:=hW.2
  have hG:G∉MvPolynomial.vanishingIdeal ℂ W:=fun H=>hx.2 (H x hx.1)
  have hP':P∈MvPolynomial.vanishingIdeal ℂ W:=(hW.2.mem_or_mem hP).resolve_right hG
  obtain ⟨z,hz,hzI⟩:=Ideal.IsPrime.prod_mem_iff.mp hP'
  have ha:=hzI x hx.1
  have hb:=hzI y hy.1
  simp only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero] at ha hb
  exact ha.trans hb.symm

theorem actual_finite_nonzero_gate_degree_le {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (G:CoordRing n)
    (hfinite:(V∩{x|MvPolynomial.eval x G≠0}).Finite):
    (V∩{x|MvPolynomial.eval x G≠0}).ncard≤B:=by
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  let U:=fun i:Fin m=>W i∩{x|MvPolynomial.eval x G≠0}
  have hU:∀ i,U i⊆V∩{x|MvPolynomial.eval x G≠0}:=by
    intro i x hx
    exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hx.1⟩,hx.2⟩
  have hUf:∀ i,(U i).Finite:=fun i=>hfinite.subset (hU i)
  have hUc:∀ i,(U i).ncard≤b i:=fun i=>
    ((Set.ncard_le_one (hUf i)).mpr (actual_finite_nonzero_gate_irred (hWi i).2.1 G (hUf i))).trans (hWi i).2.2.2.1
  have he:V∩{x|MvPolynomial.eval x G≠0}=⋃ i,U i:=by
    rw [hW]
    ext x
    simp [U,exists_and_right]
  let F:=Finset.univ.biUnion (fun i:Fin m=>(hUf i).toFinset)
  have hF:hfinite.toFinset=F:=by
    ext x
    simp only [F,Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
    change x∈V∩{x|MvPolynomial.eval x G≠0} ↔ ∃ i:Fin m,x∈U i
    rw [he,Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card _ hfinite,hF]
  apply (Finset.card_biUnion_le).trans
  exact (Finset.sum_le_sum (fun i _=>by rw [←Set.ncard_eq_toFinset_card _ (hUf i)];exact hUc i)).trans hb

end
end R163.Actual

end

/-! ## R163.ActualPolynomialLagrange -/

@[expose] public section

/-! Actual strictly differentiable polynomial gradients and constrained
maxima on a real polynomial level in a component of an open set. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem actual_poly_strict_gradient {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n):
    ∃ L:RealCoords n →L[ℝ] ℝ,HasStrictFDerivAt (fun y=>MvPolynomial.eval y P) L x∧
      ∀ i:Fin n,L (Pi.single i 1)=MvPolynomial.eval x (pderiv i P):=by
  induction P using MvPolynomial.induction_on with
  | C c=>exact ⟨0,by simpa using hasStrictFDerivAt_const (𝕜:=ℝ) c x,fun i=>by simp⟩
  | add p q hp hq=>
    obtain ⟨A,hA,hAp⟩:=hp
    obtain ⟨B,hB,hBp⟩:=hq
    exact ⟨A+B,by simpa only [map_add] using hA.fun_add hB,fun i=>by simp [hAp,hBp]⟩
  | mul_X p j hp=>
    obtain ⟨A,hA,hAp⟩:=hp
    let B:RealCoords n →L[ℝ] ℝ:=ContinuousLinearMap.proj j
    have hB:HasStrictFDerivAt (fun y:RealCoords n=>y j) B x:=hasStrictFDerivAt_apply j x
    refine ⟨MvPolynomial.eval x p • B + x j • A,by simpa only [map_mul,MvPolynomial.eval_X] using hA.fun_mul hB,?_⟩
    intro i
    rw [pderiv_mul]
    by_cases hi:j=i
    · subst j
      simp [B,Pi.single_eq_same,hAp,pderiv_X_self,smul_eq_mul]
      ring
    · simp [B,Pi.single_apply,hi,pderiv_X_of_ne hi,hAp,smul_eq_mul]
      ring

theorem actual_poly_lagrange {n:ℕ} (H Q:MvPolynomial (Fin n) ℝ) (x:RealCoords n)
    (hs:∃ i,MvPolynomial.eval x (pderiv i H)≠0)
    (hmax:IsLocalMaxOn (fun y=>MvPolynomial.eval y Q) {y|MvPolynomial.eval y H=MvPolynomial.eval x H} x):
    ∃ t:ℝ,∀ i:Fin n,MvPolynomial.eval x (pderiv i Q)=t*MvPolynomial.eval x (pderiv i H):=by
  obtain ⟨A,hA,hAp⟩:=actual_poly_strict_gradient H x
  obtain ⟨B,hB,hBp⟩:=actual_poly_strict_gradient Q x
  have hextr:IsLocalExtrOn (fun y=>MvPolynomial.eval y Q) {y|MvPolynomial.eval y H=MvPolynomial.eval x H} x:=Or.inr hmax
  obtain ⟨a,b,hab,h0⟩:=hextr.exists_multipliers_of_hasStrictFDerivAt_1d hA hB
  have hb:b≠0:=by
    intro he
    have ha:a≠0:=fun h=>hab (by ext <;> simp [h,he])
    obtain ⟨i,hi⟩:=hs
    have hh:=congrArg (fun L:RealCoords n →L[ℝ] ℝ=>L (Pi.single i 1)) h0
    change (a • A+b • B) (Pi.single i 1)=0 at hh
    simp [hAp,hBp,he,smul_eq_mul,ha,hi] at hh
  refine ⟨-a/b,fun i=>?_⟩
  have hh:=congrArg (fun L:RealCoords n →L[ℝ] ℝ=>L (Pi.single i 1)) h0
  change (a • A+b • B) (Pi.single i 1)=0 at hh
  simp only [_root_.add_apply,_root_.smul_apply,hAp,hBp,smul_eq_mul] at hh
  -- The single real multiplier, with no auxiliary regularity premise.
  field_simp
  nlinarith [hh]

theorem component_positive_local_max_on_closed {n:ℕ}
    (U S:Set (RealCoords n)) (hU:IsOpen U) (hS:IsClosed S)
    (f:RealCoords n→ℝ) (hf:Continuous f)
    (hpos:∀ x,0<f x→x∈U) (hcoerc:∃ R:ℝ,∀ x,R<‖x‖→f x≤0)
    {x:RealCoords n} (hxS:x∈S) (hx:0<f x):
    ∃ y∈connectedComponentIn U x,y∈S∧0<f y∧IsLocalMaxOn f S y := by
  let C:=connectedComponentIn U x
  let H:={z|f x≤f z}
  have hHc:IsClosed H:=isClosed_le continuous_const hf
  obtain ⟨R,hR⟩:=hcoerc
  have hHb:Bornology.IsBounded H:=(Metric.isBounded_closedBall (x:=(0:RealCoords n)) (r:=R)).subset (by
    intro y hy
    change f x≤f y at hy
    change dist y 0≤R
    rw [dist_zero_right]
    by_contra! hn
    exact not_lt_of_ge (hR y hn) (hx.trans_le hy))
  have hH:IsCompact H:=Metric.isCompact_iff_isClosed_bounded.mpr ⟨hHc,hHb⟩
  have hK:IsCompact ((H∩closure C)∩S):=(hH.inter_right isClosed_closure).inter_right hS
  have hxK:x∈(H∩closure C)∩S:=⟨⟨(show f x≤f x from le_rfl),subset_closure (mem_connectedComponentIn (hpos x hx))⟩,hxS⟩
  obtain ⟨y,hy,hymax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ hf.continuousOn
  have hfy:0<f y:=hx.trans_le hy.1.1
  have hyC:y∈C:=closure_component_inter_open hU (hpos y hfy) hy.1.2
  refine ⟨y,hyC,hy.2,hfy,?_⟩
  have hnear:C∈𝓝[S] y:=mem_nhdsWithin_of_mem_nhds (hU.connectedComponentIn.mem_nhds hyC)
  filter_upwards [hnear,eventually_mem_nhdsWithin (a:=y) (s:=S)] with z hzC hzS
  by_cases h:f x≤f z
  · exact hymax ⟨⟨h,subset_closure hzC⟩,hzS⟩
  · exact (le_of_lt (lt_of_not_ge h)).trans hy.1.1

end
end R163.Actual

end

/-! ## R163.ActualCriticalIncidence -/

@[expose] public section

/-! Algebraic incidence for the true Lagrange system. Finite fibers are
obtained by polynomial parameter gates, not by an assumed Morse theorem.
The projected critical-point count costs one low-degree equation, then
n−1 mixed-degree minors, not n high-degree equations. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def linearPerturb {R:Type*} [CommRing R] {n:ℕ} (a:Fin n → R):MvPolynomial (Fin n) R :=
  ∑ i:Fin n,MvPolynomial.C (a i)*MvPolynomial.X i

theorem linearPerturb_eval {R:Type*} [CommRing R] {n:ℕ} (a x:Fin n → R):
    MvPolynomial.eval x (linearPerturb a)=∑ i:Fin n,a i*x i:=by
  simp [linearPerturb]

theorem linearPerturb_degree {R:Type*} [CommRing R] [Nontrivial R] {n:ℕ} (a:Fin n → R):
    (linearPerturb a).totalDegree≤1:=by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simp)

theorem linearPerturb_deriv {R:Type*} [CommRing R] {n:ℕ} (a:Fin n → R) (i:Fin n):
    pderiv i (linearPerturb a)=MvPolynomial.C (a i):=by
  classical
  rw [linearPerturb,map_sum,Finset.sum_eq_single i]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ hj
    rw [pderiv_C_mul,pderiv_X_of_ne hj,mul_zero]
  · simp

theorem linearPerturb_map {n:ℕ} (a:RealCoords n):
    MvPolynomial.map Complex.ofRealHom (linearPerturb a)=linearPerturb (realEmbed a):=by
  simp [linearPerturb,realEmbed]

theorem actual_regular_gradient_gate {n:ℕ} (H:CoordRing n):
    ∃ G:CoordRing n,G≠0 ∧ ∀ b:ComplexCoords n,MvPolynomial.eval b G≠0 → 
      ({x:ComplexCoords n|∀ i,MvPolynomial.eval x (pderiv i (H+linearPerturb b))=0}:Set (ComplexCoords n)).Finite:=by
  obtain ⟨G,hG,hGf⟩:=actual_generic_polynomial_fibers (fun i:Fin n=> -pderiv i H)
  refine ⟨G,hG,fun b hb=> (hGf b hb).subset ?_⟩
  intro x hx
  change polyMap (fun i:Fin n=> -pderiv i H) x=b
  funext i
  have H0:=hx i
  simp only [map_add,linearPerturb_deriv,MvPolynomial.eval_C] at H0
  simp only [polyMap,map_neg]
  linear_combination -H0

def complexStationarySet {n:ℕ} (H Q:CoordRing n) (e:ℂ):Set (ComplexCoords n):=
  {x|MvPolynomial.eval x H=e ∧ ∃ t:ℂ,∀ i,MvPolynomial.eval x (pderiv i Q)=t*MvPolynomial.eval x (pderiv i H)}

def incidencePolys {n:ℕ} (H Q:CoordRing n):Fin (n+1)  → CoordRing (n+1):=
  Fin.cons (MvPolynomial.rename Fin.succ H)
    (fun i=>MvPolynomial.X 0*MvPolynomial.rename Fin.succ (pderiv i H)-
      MvPolynomial.rename Fin.succ (pderiv i Q))

theorem incidencePolys_eval {n:ℕ} (H Q:CoordRing n) (t:ℂ) (x:ComplexCoords n):
    polyMap (incidencePolys H Q) (Fin.cons t x)=Fin.cons (MvPolynomial.eval x H)
      (fun i=>t*MvPolynomial.eval x (pderiv i H)-MvPolynomial.eval x (pderiv i Q)):=by
  funext j
  cases j using Fin.cases with
  | zero=>simp [polyMap,incidencePolys,MvPolynomial.eval_rename,Function.comp_def]
  | succ i=>simp [polyMap,incidencePolys,MvPolynomial.eval_rename,Function.comp_def]

theorem actual_stationary_parameter_gate {n:ℕ} (H Q:CoordRing n):
    ∃ G:CoordRing (n+1),G≠0 ∧ ∀ (e:ℂ) (a:ComplexCoords n),
      MvPolynomial.eval (Fin.cons e a) G≠0 → (complexStationarySet H (Q+linearPerturb a) e).Finite:=by
  obtain ⟨G,hG,hGf⟩:=actual_generic_polynomial_fibers (incidencePolys H Q)
  refine ⟨G,hG,fun e a ha=>((hGf (Fin.cons e a) ha).image Fin.tail).subset ?_⟩
  intro x hx
  obtain ⟨hxe,t,ht⟩:=hx
  refine ⟨Fin.cons t x,?_ ,by simp [Fin.tail]⟩
  change polyMap (incidencePolys H Q) (Fin.cons t x)=Fin.cons e a
  rw [incidencePolys_eval,hxe]
  funext j
  cases j using Fin.cases with
  | zero=>simp
  | succ i=>
    simp only [Fin.cons_succ]
    have H0:=ht i
    simp only [map_add,linearPerturb_deriv,MvPolynomial.eval_C] at H0
    linear_combination -H0

def criticalMinor {n:ℕ} (H Q:CoordRing n) (i j:Fin n):CoordRing n:=
  pderiv i H*pderiv j Q-pderiv j H*pderiv i Q

theorem criticalMinor_degree {n:ℕ} (H Q:CoordRing n) (i j:Fin n):
    (criticalMinor H Q i j).totalDegree≤H.totalDegree+Q.totalDegree:=by
  apply (totalDegree_sub _ _).trans
  exact max_le (by exact (totalDegree_mul _ _).trans (Nat.add_le_add (pderiv_totalDegree_le H i) (pderiv_totalDegree_le Q j)))
    (by exact (totalDegree_mul _ _).trans (Nat.add_le_add (pderiv_totalDegree_le H j) (pderiv_totalDegree_le Q i)))

def pivotCriticalSet {n:ℕ} (H Q:CoordRing n) (e:ℂ) (i:Fin n):Set (ComplexCoords n):=
  {x|MvPolynomial.eval x H=e ∧ ∀ j≠i,MvPolynomial.eval x (criticalMinor H Q i j)=0}

theorem pivotCritical_nonzero_subset {n:ℕ} (H Q:CoordRing n) (e:ℂ) (i:Fin n):
    pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}⊆complexStationarySet H Q e := by
  rintro x ⟨⟨hx,hj⟩,hi⟩
  refine ⟨hx,MvPolynomial.eval x (pderiv i Q)/MvPolynomial.eval x (pderiv i H),?_⟩
  intro j
  change MvPolynomial.eval x (pderiv i H)≠0 at hi
  by_cases he:j=i
  · subst j
    field_simp [hi]
  · have H0:=hj j he
    simp only [criticalMinor,map_sub,map_mul,sub_eq_zero] at H0
    field_simp [hi]
    linear_combination H0

theorem actual_pivot_critical_bound {n:ℕ} (H Q:CoordRing (n+1)) (e:ℂ) (i:Fin (n+1))
    (hfin:(complexStationarySet H Q e).Finite) {E L:ℕ} (hE:1≤E) (hL:1≤L)
    (hHd:H.totalDegree≤E) (hMQ:H.totalDegree+Q.totalDegree≤L):
    let S:=pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}
    S.Finite ∧ S.ncard≤E*L^n:=by
  classical
  let Z:=pivotCriticalSet H Q e i
  let G:=pderiv i H
  let S:=Z∩{x|MvPolynomial.eval x G≠0}
  have hf:S.Finite:=hfin.subset (pivotCritical_nonzero_subset H Q e i)
  let J:Finset (Fin (n+1)):=Finset.univ.erase i
  let A:List (CoordRing (n+1)):=(H-MvPolynomial.C e)::(J.toList.map (criticalMinor H Q i))
  have he:Z={x∈(univ:Set (ComplexCoords (n+1)))|∀ P∈A,MvPolynomial.eval x P=0}:=by
    ext x
    simp only [Z,pivotCriticalSet,mem_setOf_eq,A,List.mem_cons,List.mem_map,Finset.mem_toList,mem_univ,true_and]
    constructor
    · rintro ⟨hx,hj⟩ P (hP|⟨j,hJ,hP⟩)
      · rw [hP,map_sub,MvPolynomial.eval_C,hx,sub_self]
      · rw [←hP]
        exact hj j (Finset.mem_erase.mp hJ).1
    · intro hx
      have H0:=hx (H-MvPolynomial.C e) (Or.inl rfl)
      rw [map_sub,MvPolynomial.eval_C,sub_eq_zero] at H0
      refine ⟨H0,fun j hj=>hx _ (Or.inr ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩,rfl⟩)⟩
  have hU:ProjectiveVarietyBudget (n+1) 1 (univ:Set (ComplexCoords (n+1))):=
    ⟨1,fun _=>univ,fun _=>n+1,fun _=>1,by ext x;simp,fun _=>⟨le_rfl,actual_projective_univ_degree _⟩,by simp⟩
  have hB:=actual_projective_variety_poly_cuts hU A
  rw [←he,one_mul] at hB
  have hD:(A.map (fun P=>max 1 P.totalDegree)).prod≤E*L^n:=by
    simp only [A,List.map_cons,List.prod_cons,List.map_map,Function.comp_apply]
    apply Nat.mul_le_mul
    · exact max_le hE ((totalDegree_sub _ _).trans (by simpa using hHd))
    · have hh:∀ j∈J.toList,max 1 (criticalMinor H Q i j).totalDegree≤L:=
        fun j _=>max_le hL ((criticalMinor_degree H Q i j).trans hMQ)
      have hcard:J.toList.length=n:=by simp [J]
      have H0:∀ T:List (Fin (n+1)),(∀ j∈T,max 1 (criticalMinor H Q i j).totalDegree≤L)→
          (T.map ((fun P=>max 1 P.totalDegree) ∘ criticalMinor H Q i)).prod≤L^T.length:=by
        intro T ht
        induction T with
        | nil=>simp
        | cons j T ih=>
          simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ,Function.comp_apply]
          rw [mul_comm (L^T.length)]
          exact Nat.mul_le_mul (ht j List.mem_cons_self) (ih (fun k hk=>ht k (List.mem_cons_of_mem _ hk)))
      exact (H0 J.toList hh).trans_eq (congrArg (fun j:ℕ=>L^j) hcard)
  exact ⟨hf,(actual_finite_nonzero_gate_degree_le hB G hf).trans hD⟩

theorem actual_stationary_count {n:ℕ} (H Q:CoordRing (n+1)) (e:ℂ)
    (hfin:(complexStationarySet H Q e).Finite)
    (hreg:∀ x:ComplexCoords (n+1),MvPolynomial.eval x H=e→∃ i,MvPolynomial.eval x (pderiv i H)≠0)
    {E L:ℕ} (hE:1≤E) (hL:1≤L)
    (hHd:H.totalDegree≤E) (hMQ:H.totalDegree+Q.totalDegree≤L):
    (complexStationarySet H Q e).ncard≤(n+1)*E*L^n:=by
  classical
  let U:=fun i:Fin (n+1)=>pivotCriticalSet H Q e i∩{x|MvPolynomial.eval x (pderiv i H)≠0}
  have hU:∀ i,(U i).Finite∧(U i).ncard≤E*L^n:=fun i=>actual_pivot_critical_bound H Q e i hfin hE hL hHd hMQ
  have he:complexStationarySet H Q e=⋃ i,U i:=by
    ext x
    constructor
    · rintro ⟨hx,t,ht⟩
      obtain ⟨i,hi⟩:=hreg x hx
      refine mem_iUnion.mpr ⟨i,⟨⟨hx,fun j _=>?_⟩,hi⟩⟩
      simp only [criticalMinor,map_sub,map_mul,ht]
      ring
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact pivotCritical_nonzero_subset H Q e i hi
  let F:=Finset.univ.biUnion (fun i:Fin (n+1)=>(hU i).1.toFinset)
  have hF:hfin.toFinset=F:=by
    ext x
    simp only [F,Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
    change x∈complexStationarySet H Q e ↔ ∃ i:Fin (n+1),x∈U i
    rw [he,Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card _ hfin,hF]
  refine (Finset.card_biUnion_le).trans ?_
  calc
    _≤∑ i:Fin (n+1),E*L^n:=Finset.sum_le_sum (fun i _=>by rw [←Set.ncard_eq_toFinset_card _ (hU i).1];exact (hU i).2)
    _=_:=by simp [mul_assoc]

end
end R163.Actual

end

/-! ## R163.ActualCoerciveLinearPerturb -/

@[expose] public section

/-! Uniformly small linear perturbations of the true polynomial coercive
objective. Its positive components never leave the cut complement. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem actual_coercivePoly_degree {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (δ:ℝ):
    (coercivePoly P δ).totalDegree≤2*P.totalDegree+2:=by
  unfold coercivePoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_pow P 2).trans (by omega)
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply totalDegree_finsetSum_le
      intro i hi
      rw [totalDegree_X_pow]

theorem abs_le_one_add_evenpow (x:ℝ) (d:ℕ):|x|≤1+x^(2*d+2):=by
  have he:|x|^(2*d+2)=x^(2*d+2):=by
    rw [show 2*d+2=(d+1)*2 by ring,pow_mul,pow_mul,←abs_pow,sq_abs]
  rw [←he]
  by_cases H:|x|≤1
  · exact H.trans (by linarith [pow_nonneg (abs_nonneg x) (2*d+2)])
  · have hh:|x|≤|x|^(2*d+2):=by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤|x| from by linarith) (show 1≤2*d+2 from by omega)
    linarith

theorem linearPerturb_eval_abs_le {n:ℕ} (a x:RealCoords n) (d:ℕ):
    |MvPolynomial.eval x (linearPerturb a)|≤(n:ℝ)*‖a‖*(1+∑ i:Fin n,x i^(2*d+2)):=by
  rw [linearPerturb_eval]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum:∀ i:Fin n,|a i*x i|≤‖a‖*(1+∑ j:Fin n,x j^(2*d+2)):=by
    intro i
    rw [abs_mul]
    have ha:|a i|≤‖a‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
    have hxi:x i^(2*d+2)≤∑ j:Fin n,x j^(2*d+2):=Finset.single_le_sum (f:=fun j:Fin n=>x j^(2*d+2)) (fun j _=>by
      change 0≤x j^(2*d+2)
      rw [show 2*d+2=(d+1)*2 by ring,pow_mul]
      exact sq_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul ha ((abs_le_one_add_evenpow (x i) d).trans (add_le_add_right hxi 1)) (abs_nonneg _) (norm_nonneg _)
  calc
    _≤∑ i:Fin n,‖a‖*(1+∑ j:Fin n,x j^(2*d+2)):=Finset.sum_le_sum (fun i _=>hsum i)
    _=_:=by simp [mul_assoc]

theorem actual_coercive_linear_sandwich {n:ℕ} (P:MvPolynomial (Fin (n+1)) ℝ)
    (δ:ℝ) (hδ:0<δ) (a:RealCoords (n+1)) (ha:‖a‖<δ/(2*(n+1:ℝ)))
    (x:RealCoords (n+1)):
    MvPolynomial.eval x (coercivePoly P (2*δ))≤
        MvPolynomial.eval x (coercivePoly P δ+linearPerturb a) ∧ 
      MvPolynomial.eval x (coercivePoly P δ+linearPerturb a)≤
        MvPolynomial.eval x (coercivePoly P (δ/2)):=by
  have hA:0≤1+∑ i:Fin (n+1),x i^(2*P.totalDegree+2):=by linarith [even_sum_nonneg x P.totalDegree]
  have hn:0<(2*(n+1:ℝ)):=by positivity
  have ha':(n+1:ℝ)*‖a‖≤δ/2:=by
    have H:‖a‖*(2*(n+1:ℝ))<δ:=(lt_div_iff₀ hn).mp ha
    linarith
  have H:|MvPolynomial.eval x (linearPerturb a)|≤δ/2*(1+∑ i:Fin (n+1),x i^(2*P.totalDegree+2)):=
    (linearPerturb_eval_abs_le a x P.totalDegree).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_right ha' hA)
  have h1:=le_trans (le_abs_self _) H
  have h2:=le_trans (neg_le_abs _) H
  simp only [coercivePoly_eval,map_add]
  constructor <;> linarith [mul_nonneg hδ.le hA]

theorem actual_coercive_positive_at_finite {n:ℕ} {T:Type*} [Fintype T] [Nonempty T]
    (P:MvPolynomial (Fin (n+1)) ℝ) (x:T → RealCoords (n+1))
    (hx:∀ i,x i∈polynomialComplement P):
    ∃ δ:ℝ,0<δ ∧ ∀ i,0<MvPolynomial.eval (x i) (coercivePoly P (2*δ)):=by
  classical
  let A (z:RealCoords (n+1)):=1+∑ j:Fin (n+1),z j^(2*P.totalDegree+2)
  have hA:∀ z,0<A z:=fun z=>by dsimp [A];linarith [even_sum_nonneg z P.totalDegree]
  let r:T → ℝ:=fun i=>(MvPolynomial.eval (x i) P)^2/A (x i)
  have hr:∀ i,0<r i:=fun i=>div_pos (sq_pos_of_ne_zero (hx i)) (hA _)
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) r Finset.univ_nonempty
  let δ:=r i0/4
  have hδ:0<δ:=div_pos (hr i0) (by norm_num)
  refine ⟨δ,hδ,fun i=>?_⟩
  rw [coercivePoly_eval]
  have hh:2*δ<r i:=lt_of_lt_of_le (by dsimp [δ];linarith [hr i0]) (hmin i (Finset.mem_univ _))
  exact sub_pos.mpr ((lt_div_iff₀ (hA _)).mp hh)

end
end R163.Actual

end
