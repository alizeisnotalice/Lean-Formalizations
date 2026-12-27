module

public import R163.ActualHypersurface
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Data.ZMod.Basic

/-! ## R163.ActualGenericFiber -/

@[expose] public section

/-! Generic simple-root fibers of a genuine complex hypersurface. The
separation/degree argument uses actual finite roots, not multiplicity
or a formal placeholder for generic transverse sections. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem fractionPoly_clear {A : Type*} [CommRing A] [IsDomain A]
    (p : Polynomial (FractionRing A)) :
    ∃ (d : A) (a : Polynomial A),d≠0∧
      a.map (algebraMap A (FractionRing A))=Polynomial.C (algebraMap A (FractionRing A) d)*p := by
  induction p using Polynomial.induction_on' with
  | monomial n b =>
    obtain ⟨⟨c,d⟩,hd⟩ := IsLocalization.surj (nonZeroDivisors A) b
    refine ⟨d,Polynomial.monomial n c,mem_nonZeroDivisors_iff_ne_zero.mp d.2,?_⟩
    rw [Polynomial.map_monomial,Polynomial.C_mul_monomial]
    congr 1
    rw [←hd,mul_comm]
  | add p q hp hq =>
    obtain ⟨d,a,hd,ha⟩ := hp
    obtain ⟨e,b,he,hb⟩ := hq
    refine ⟨d*e,Polynomial.C e*a+Polynomial.C d*b,mul_ne_zero hd he,?_⟩
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_C,ha,hb,map_mul,Polynomial.C_mul]
    ring

/-- Genuine squarefree specialization for an irreducible nonconstant
polynomial with a nonzero constant leading coefficient. -/
theorem actual_generic_squarefree {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    {a : ℂ} (ha : a≠0) (hlc : q.leadingCoeff=MvPolynomial.C a) :
    ∃ y : ComplexCoords k,
      (q.map (MvPolynomial.eval y)).Separable∧(q.map (MvPolynomial.eval y)).natDegree=q.natDegree := by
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
  obtain ⟨y,hy⟩ : ∃ y : ComplexCoords k,MvPolynomial.eval y (d*e)≠0 := by
    by_contra h
    apply hde
    apply MvPolynomial.funext
    intro y
    exact (by simpa using (show MvPolynomial.eval y (d*e)=0 from
      not_ne_iff.mp (fun hn=>h ⟨y,hn⟩)))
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
  have hdeg : Qy.natDegree=q.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map,Polynomial.coeff_natDegree,hlc]
    simpa [ev] using ha
  exact ⟨y,hsep',hdeg⟩

theorem linearElim_eval_specialized {k : ℕ} (p : CoordRing (k+1)) (c : RealCoords (k+1))
    (y : ComplexCoords k) (t : ℂ) :
    Polynomial.eval t ((linearElimHom c p).map (MvPolynomial.eval y))=
      MvPolynomial.eval (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)) p := by
  rw [Polynomial.eval_map]
  have H : (Polynomial.eval₂RingHom (MvPolynomial.eval y) t).comp (linearElimHom c).toRingHom=
      MvPolynomial.eval (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change Polynomial.eval₂ (MvPolynomial.eval y) t (linearElimHom c (MvPolynomial.C z))=_
      simp [linearElimHom,linearSubst]
    · intro i
      change Polynomial.eval₂ (MvPolynomial.eval y) t (linearElimHom c (MvPolynomial.X i))=_
      cases i using Fin.cases
      · rw [linearElimHom_X_zero]
        simp
      · rw [linearElimHom_X_succ]
        simp
  exact congrArg (fun F : CoordRing (k+1)→+* ℂ=>F p) H

def hypersurfaceFiberLine {k : ℕ} (c : RealCoords (k+1)) : ComplexCoords (k+1)→ₗ[ℂ] ComplexCoords k :=
  {toFun := fun z i=>z i.succ-(c i.succ:ℂ)/(c 0:ℂ)*z 0
   map_add' := fun x y=>by funext i; simp [Pi.add_apply]; ring
   map_smul' := fun s x=>by funext i; simp [Pi.smul_apply,smul_eq_mul]; ring}

theorem hypersurfaceFiberLine_param {k : ℕ} {c : RealCoords (k+1)} (hc : c 0≠0)
    (y : ComplexCoords k) (t : ℂ) :
    hypersurfaceFiberLine c (Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t))=y := by
  have hc' : (c 0:ℂ)≠0 := by exact_mod_cast hc
  funext i
  change y i+(c i.succ:ℂ)*t-((c i.succ:ℂ)/(c 0:ℂ))*((c 0:ℂ)*t)=y i
  field_simp
  <;> ring

theorem hypersurfaceFiberLine_reconstruct {k : ℕ} {c : RealCoords (k+1)} (hc : c 0≠0)
    {y : ComplexCoords k} {z : ComplexCoords (k+1)} (h : hypersurfaceFiberLine c z=y) :
    z=Fin.cons ((c 0:ℂ)*(z 0/(c 0:ℂ))) (fun i=>y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ))) := by
  have hc' : (c 0:ℂ)≠0 := by exact_mod_cast hc
  funext i
  cases i using Fin.cases with
  | zero => change z 0=(c 0:ℂ)*(z 0/(c 0:ℂ)); field_simp
  | succ i =>
    have H := congrFun h i
    change z i.succ-(c i.succ:ℂ)/(c 0:ℂ)*z 0=y i at H
    change z i.succ=y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ))
    rw [←H]
    ring

/-- A hypersurface defined by a prime polynomial of total degree d has a
true finite affine fiber containing exactly d distinct complex points. -/
theorem actual_hypersurface_generic_fiber {k : ℕ} {p : CoordRing (k+1)} (hp : Prime p) :
    ∃ (L : ComplexCoords (k+1)→ₗ[ℂ] ComplexCoords k) (y : ComplexCoords k),
      ({x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}).Finite∧
      ({x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}).ncard=p.totalDegree := by
  obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hp.ne_zero
  let q := linearElimHom c p
  have hdq : q.natDegree=p.totalDegree := (linearElim_top hc htop).1
  have hq : Irreducible q := by
    change Irreducible (linearElimEquiv c (hc 0) p)
    exact (MulEquiv.irreducible_iff (linearElimEquiv c (hc 0))).2 hp.irreducible
  have hdeg : p.totalDegree≠0 := by
    intro h
    have ha := totalDegree_eq_zero_iff_eq_C.mp h
    have ha0 : p.coeff 0≠0 := by intro h0; exact hp.ne_zero (by rw [ha,h0,map_zero])
    exact hp.not_unit (ha.symm ▸ ha0.isUnit.map MvPolynomial.C)
  have hqc := linearElim_leadingCoeff hc htop
  obtain ⟨y,hy,hdy⟩ := actual_generic_squarefree q hq (hdq.symm ▸ hdeg) htop hqc
  let Q := q.map (MvPolynomial.eval y)
  let L := hypersurfaceFiberLine c
  let Z := {x | MvPolynomial.eval x p=0}∩L ⁻¹' {y}
  let W := {t : ℂ | Polynomial.IsRoot Q t}
  have hQ : Q≠0 := hy.ne_zero
  have hW : W.Finite := Polynomial.finite_setOf_isRoot hQ
  let φ : ℂ → ComplexCoords (k+1) := fun t=>Fin.cons ((c 0:ℂ)*t) (fun i=>y i+(c i.succ:ℂ)*t)
  have he : φ '' W=Z := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      refine ⟨?_,hypersurfaceFiberLine_param (hc 0) y t⟩
      change MvPolynomial.eval (φ t) p=0
      rw [←linearElim_eval_specialized p c y t]
      exact ht
    · intro hz
      have hrec := hypersurfaceFiberLine_reconstruct (hc 0) hz.2
      refine ⟨z 0/(c 0:ℂ),?_,hrec.symm⟩
      change Polynomial.IsRoot Q (z 0/(c 0:ℂ))
      rw [show Polynomial.IsRoot Q (z 0/(c 0:ℂ)) ↔ MvPolynomial.eval (φ (z 0/(c 0:ℂ))) p=0 from
        by unfold Polynomial.IsRoot Q q φ; rw [linearElim_eval_specialized]]
      change MvPolynomial.eval (Fin.cons ((c 0:ℂ)*(z 0/(c 0:ℂ))) (fun i=>y i+(c i.succ:ℂ)*(z 0/(c 0:ℂ)))) p=0
      rw [←hrec]
      exact hz.1
  have hinj : Function.Injective φ := by
    intro t u h
    have H := congrFun h 0
    change (c 0:ℂ)*t=(c 0:ℂ)*u at H
    exact mul_left_cancel₀ (by exact_mod_cast hc 0) H
  refine ⟨L,y,?_⟩
  change Z.Finite∧Z.ncard=p.totalDegree
  rw [←he]
  refine ⟨hW.image φ,?_⟩
  rw [Set.ncard_image_of_injective _ hinj]
  rw [show W=↑Q.roots.toFinset from by ext t; simp [W,Polynomial.mem_roots hQ]]
  have hroots : Q.natDegree=Q.roots.card := by simpa using Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits Q)
  rw [Set.ncard_coe_finset,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hy),←hroots,hdy,hdq]

end
end R163.Actual

end

/-! ## R163.ActualLowDegree -/

@[expose] public section

/-! Low-degree set-theoretic equations from actual real-linear finite
normalization, separation of a specified point over its true finite fiber,
and the generic simple-root degree test on the hypersurface image. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_exact_linear_normalization {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞)) :
    ∃ (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M : Fin k→RealCoords n),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := exists_real_linear_integral_inj (MvPolynomial.vanishingIdeal ℂ V) hV.2.ne_top
  have H := actual_integral_injective_dimension g.toRingHom hgint hgi
  rw [actual_polynomial_krullDim] at H
  change complexDimension V=(s:WithBot ℕ∞) at H
  have he : k=s := by rw [hd] at H; exact_mod_cast H
  subst s
  exact ⟨g,M,hgi,hgint,hM⟩

theorem extraProjection_tail {n k : ℕ} (a : RealCoords n) (M : Fin k→RealCoords n) (x : ComplexCoords n) :
    Fin.tail (complexMatrixProjection (Fin.cons a M) x)=complexMatrixProjection M x := rfl

theorem actual_extra_image_degree {n k B : ℕ} {V : Set (ComplexCoords n)} (hV : IrredBudget k B V)
    (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)) (M : Fin k→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (a : RealCoords n) {p : CoordRing (k+1)} (hp : Prime p)
    (himage : (complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0}) :
    p.totalDegree≤B := by
  obtain ⟨L,y,hfin,hcard⟩ := actual_hypersurface_generic_fiber hp
  let π := complexMatrixProjection M
  let π' := complexMatrixProjection (Fin.cons a M)
  let S := {z | MvPolynomial.eval z p=0}∩L ⁻¹' {y}
  let R := V∩(L.comp π') ⁻¹' {y}
  have he : π' '' R=S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨himage ▸ (show π' x∈π' '' V from ⟨x,hx.1,rfl⟩),hx.2⟩
    · intro hz
      obtain ⟨x,hx,hxz⟩ := himage.symm ▸ hz.1
      exact ⟨x,⟨hx,show L (π' x)=y from hxz ▸ hz.2⟩,hxz⟩
  have hR : R.Finite := by
    have hU : (⋃ z∈S,V∩π ⁻¹' {Fin.tail z}).Finite :=
      hfin.biUnion (fun z _=>linearNormalization_finite_fibers g M hg hi (Fin.tail z))
    apply hU.subset
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨π' x,mem_iUnion.mpr ⟨?_,hx.1,?_⟩⟩
    · exact he ▸ (show π' x∈π' '' R from ⟨x,hx,rfl⟩)
    · exact (extraProjection_tail a M x).symm
  have hB := hV.2.2.2 (L.comp π') y hR
  have H := Set.ncard_image_le (f:=π') hR
  rw [he,hcard] at H
  exact H.trans hB

/-- A real linear row separating an exterior point from every point of
the projected fiber. The polynomial product proof excludes all finitely
many bad rows at once. -/
theorem exists_real_row_separating_finite {n : ℕ} {T : Set (ComplexCoords n)}
    (hT : T.Finite) {x : ComplexCoords n} (hx : x∉T) :
    ∃ a : RealCoords n,∀ z∈T,
      (∑ j:Fin n,(a j:ℂ)*x j)≠∑ j:Fin n,(a j:ℂ)*z j := by
  classical
  let p (z : ComplexCoords n) : CoordRing n :=
    ∑ j:Fin n,MvPolynomial.C (x j-z j)*MvPolynomial.X j
  have hp (z : ComplexCoords n) (hz : z∈T) : p z≠0 := by
    have hne : x≠z := fun h=>hx (h ▸ hz)
    obtain ⟨i,hi⟩ : ∃ i : Fin n,x i≠z i := by
      by_contra h
      apply hne
      funext i
      by_contra! h'
      exact h ⟨i,h'⟩
    let y : ComplexCoords n := fun j=>if j=i then 1 else 0
    have hval : MvPolynomial.eval y (p z)=x i-z i := by
      simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,y]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hne; simp [hne]
      · simp
    intro h
    rw [h,map_zero] at hval
    exact hi (sub_eq_zero.mp hval.symm)
  let P := ∏ z∈hT.toFinset,p z
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun z hz=>hp z (hT.mem_toFinset.mp hz))
  obtain ⟨a,ha⟩ : ∃ a : RealCoords n,MvPolynomial.eval (realEmbed a) P≠0 := by
    by_contra h
    apply hP
    apply complexPoly_eq_zero_of_real_eval
    intro a
    exact not_ne_iff.mp (fun hne=>h ⟨a,hne⟩)
  refine ⟨a,?_⟩
  intro z hz he
  have hval : MvPolynomial.eval (realEmbed a) (p z)=0 := by
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,realEmbed,sub_mul,
      Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa [mul_comm] using he
  apply ha
  unfold P
  rw [map_prod]
  exact Finset.prod_eq_zero (hT.mem_toFinset.mpr hz) hval

def realLinearPullback {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) : CoordRing n :=
  MvPolynomial.aeval (fun i=>realLinearForm (M i)) p

theorem realLinearPullback_eval {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) (x : ComplexCoords n) :
    MvPolynomial.eval x (realLinearPullback M p)=MvPolynomial.eval (complexMatrixProjection M x) p := by
  have H : (MvPolynomial.eval x).comp (MvPolynomial.aeval (fun i=>realLinearForm (M i))).toRingHom=
      MvPolynomial.eval (complexMatrixProjection M x) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change MvPolynomial.eval x (MvPolynomial.aeval (fun i=>realLinearForm (M i)) (MvPolynomial.C z))=_
      simp
    · intro i
      change MvPolynomial.eval x (MvPolynomial.aeval (fun i=>realLinearForm (M i)) (MvPolynomial.X i))=_
      rw [MvPolynomial.aeval_X,realLinearForm_eval,MvPolynomial.eval_X]
      rfl
  exact congrArg (fun f : CoordRing s→+* ℂ=>f p) H

theorem realLinearForm_degree {n : ℕ} (a : RealCoords n) :
    (realLinearForm a).totalDegree≤1 := by
  unfold realLinearForm
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem realLinearPullback_degree {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) :
    (realLinearPullback M p).totalDegree≤p.totalDegree := by
  classical
  let F : CoordRing s →ₐ[ℂ] CoordRing n := MvPolynomial.aeval (fun i=>realLinearForm (M i))
  change (F p).totalDegree≤_
  have he : F p=∑ m∈p.support,F (MvPolynomial.monomial m (p.coeff m)) := by
    rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hsum : ∑ i : Fin s,(realLinearForm (M i)^m i).totalDegree≤∑ i,m i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (realLinearForm_degree (M i)))
  apply hsum.trans
  have he : m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←he]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

theorem actual_lowDegree_separating {n k B : ℕ} {V : Set (ComplexCoords n)} (hV : IrredBudget k B V)
    {x : ComplexCoords n} (hx : x∉V) :
    ∃ p : CoordRing n,p.totalDegree≤B∧p∈MvPolynomial.vanishingIdeal ℂ V∧MvPolynomial.eval x p≠0 := by
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV.1 hV.2.1
  let T := V∩(complexMatrixProjection M) ⁻¹' {complexMatrixProjection M x}
  have hTf : T.Finite := linearNormalization_finite_fibers g M hM hgint _
  have hxT : x∉T := fun h=>hx h.1
  obtain ⟨a,ha⟩ := exists_real_row_separating_finite hTf hxT
  let W : Fin (k+1)→RealCoords n := Fin.cons a M
  obtain ⟨p,hp,himage⟩ := integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgint a
  refine ⟨realLinearPullback W p,(realLinearPullback_degree W p).trans
    (actual_extra_image_degree hV g M hM hgint a hp himage),?_ ,?_⟩
  · intro y hy
    change MvPolynomial.eval y (realLinearPullback W p) = 0
    rw [realLinearPullback_eval]
    change complexMatrixProjection W y∈{z | MvPolynomial.eval z p=0}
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

/-- All actual set-theoretic equations of degree at most B generate the
vanishing zero locus; Noetherian finite generation selects finitely many
of those low-degree equations. Thus the exact original bridge is proved. -/
theorem actual_lowDegreeEquationBridge (n : ℕ) : LowDegreeEquationBridge n := by
  classical
  intro k B V hV
  let S := {p : CoordRing n | p.totalDegree≤B∧p∈MvPolynomial.vanishingIdeal ℂ V}
  let I := Ideal.span S
  have hIV : I≤MvPolynomial.vanishingIdeal ℂ V := Ideal.span_le.mpr (fun p hp=>hp.2)
  have hzero : MvPolynomial.zeroLocus ℂ I=V := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      obtain ⟨p,hp,hpV,hpx⟩ := actual_lowDegree_separating hV hn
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
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)

end
end R163.Actual

namespace R163.Actual
structure RemainingGeometricCountBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  partition : PolynomialPartitionBridge n C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingGeometricCountBridges.completeGeometry {n : ℕ} (G : RemainingGeometricCountBridges n) :
    GeometryBridges n :=
  ⟨G.C,G.C_pos,G.bezout,actual_realProjectionBridge n,G.partition,
    actual_lowDegreeEquationBridge n,G.wall,G.components⟩
end R163.Actual

end

/-! ## R163.ActualPlaneBezout -/

@[expose] public section

/-! Elementary finite filtered-polynomial proof of the plane Bézout
bound. The only inputs are genuine polynomial degrees, coprimality of
a prime factor, and interpolation on actual finite point sets. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

abbrev degreeSpace (n N : ℕ) := restrictTotalDegree (Fin n) ℂ N

def planeMonomialIndex (N : ℕ) := {m : Fin 2→₀ ℕ // m.sum (fun _ e=>e)≤N}

theorem plane_exponent_sum (m : Fin 2→₀ ℕ) : m.sum (fun _ e=>e)=m 0+m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]

def planeIndexEquiv (N : ℕ) : planeMonomialIndex N≃Σ i : Fin (N+1),Fin (N+1-i.val) where
  toFun m :=
    let h : m.val 0+m.val 1≤N := (plane_exponent_sum m.val).symm ▸ m.2
    ⟨⟨m.val 0,by omega⟩,⟨m.val 1,by change m.val 1<N+1-m.val 0; omega⟩⟩
  invFun u :=
    ⟨Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val (fun _ : Fin 1=>u.2.val)),by
      rw [plane_exponent_sum]
      change u.1.val+u.2.val≤N
      have h₁:=u.1.isLt
      have h₂:=u.2.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Finsupp.coe_equivFunOnFinite_symm]
  right_inv u := by
    rcases u with ⟨i,j⟩
    simp [Finsupp.coe_equivFunOnFinite_symm]
    exact (Fin.heq_ext_iff rfl).mpr rfl

theorem plane_triangular_double (N : ℕ) :
    2*(∑ i : Fin (N+1), (N+1-i.val))=(N+1)*(N+2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    have he (i : Fin (N+1)) : N+1+1-(i.val+1)=N+1-i.val := by omega
    simp_rw [he]
    nlinarith

/-- Actual dimension of each triangular bivariate degree filtration;
the doubled form avoids any rounding ambiguity. -/
theorem plane_degreeSpace_finrank_double (N : ℕ) :
    2*Module.finrank ℂ (degreeSpace 2 N)=(N+1)*(N+2) := by
  classical
  letI : Fintype (planeMonomialIndex N) := Fintype.ofEquiv _ (planeIndexEquiv N).symm
  have hdim : Module.finrank ℂ (degreeSpace 2 N)=Fintype.card (planeMonomialIndex N) :=
    Module.finrank_eq_card_basis (basisRestrictSupport ℂ {m : Fin 2→₀ ℕ | m.sum (fun _ e=>e)≤N})
  rw [hdim,Fintype.card_congr (planeIndexEquiv N),Fintype.card_sigma]
  simpa only [Fintype.card_fin] using plane_triangular_double N

def finiteEvaluation {n N : ℕ} (T : Finset (ComplexCoords n)) :
    degreeSpace n N →ₗ[ℂ] (T→ℂ) where
  toFun p x := MvPolynomial.eval x.val p.val
  map_add' p q := by funext x; exact map_add _ _ _
  map_smul' a p := by funext x; simp [Algebra.smul_def]

/-- True pointwise Lagrange interpolation on an arbitrary finite set,
degree no more than the cardinality (in fact one less if nonempty). -/
theorem finiteEvaluation_surjective {n N : ℕ} (T : Finset (ComplexCoords n)) (hTN : T.card≤N) :
    Function.Surjective (finiteEvaluation (N:=N) T) := by
  classical
  have hex : ∀ x:T, ∃ r : degreeSpace n N, ∀ y:T,
      finiteEvaluation T r y=if y=x then 1 else 0 := by
    intro x
    let S := (T.erase x.val : Set (ComplexCoords n))
    have hxS : x.val∉S := by simp [S]
    obtain ⟨a,ha⟩ := exists_real_row_separating_finite (T.erase x.val).finite_toSet hxS
    let L := realLinearForm a
    let l := fun z : ComplexCoords n=>MvPolynomial.eval z L
    let f := fun y : ComplexCoords n=>MvPolynomial.C ((l x.val-l y)⁻¹)*(L-MvPolynomial.C (l y))
    let r := ∏ y∈T.erase x.val,f y
    have hf (y : ComplexCoords n) : (f y).totalDegree≤1 := by
      unfold f
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)]; exact realLinearForm_degree a)
    have hr : r.totalDegree≤N := by
      unfold r
      refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (fun y hy=>hf y)).trans (by rw [Finset.sum_const, nsmul_eq_mul,mul_one]; exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hTN)
    refine ⟨⟨r,(mem_restrictTotalDegree _ _ _).2 hr⟩,?_⟩
    intro y
    change MvPolynomial.eval y.val r=_
    by_cases h : y=x
    · subst y
      rw [if_pos rfl]
      unfold r
      rw [map_prod]
      apply Finset.prod_eq_one
      intro z hz
      have hl : l x.val≠l z := by
        rw [show l x.val=MvPolynomial.eval x.val L from rfl,show l z=MvPolynomial.eval z L from rfl,
          realLinearForm_eval,realLinearForm_eval]
        exact ha z hz
      change MvPolynomial.eval x.val (f z)=1
      simp only [f,map_mul,MvPolynomial.eval_C,map_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hl)
    · rw [if_neg h]
      have hy : y.val∈T.erase x.val := Finset.mem_erase.mpr
        ⟨fun h'=>h (Subtype.ext h'),y.2⟩
      unfold r
      rw [map_prod]
      exact Finset.prod_eq_zero hy (by simp [f,l])
  choose r hr using hex
  intro b
  refine ⟨∑ x:T,b x•r x,?_⟩
  funext y
  rw [map_sum]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,hr]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

end
end R163.Actual

end

/-! ## R163.ActualPlaneBezoutBound -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

def degreeSpace_mul {n A B : ℕ} (p : CoordRing n) (h : p.totalDegree+A≤B) :
    degreeSpace n A →ₗ[ℂ] degreeSpace n B where
  toFun a := ⟨p*a.val,(mem_restrictTotalDegree _ _ _).2
    ((totalDegree_mul _ _).trans ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).1 a.2) _).trans h))⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := by apply Subtype.ext; change p*(c•a.val)=c•(p*a.val); simp [Algebra.smul_def]; ring

def planeMultiples {N : ℕ} (p q : CoordRing 2) (hp : p.totalDegree≤N) (hq : q.totalDegree≤N) :
    (degreeSpace 2 (N-p.totalDegree) × degreeSpace 2 (N-q.totalDegree)) →ₗ[ℂ] degreeSpace 2 N :=
  (degreeSpace_mul p (by omega)).coprod (degreeSpace_mul q (by omega))

theorem planeMultiples_apply {N : ℕ} (p q : CoordRing 2) (hp : p.totalDegree≤N) (hq : q.totalDegree≤N)
    (w : degreeSpace 2 (N-p.totalDegree)×degreeSpace 2 (N-q.totalDegree)) :
    (planeMultiples p q hp hq w).val=p*w.1.val+q*w.2.val := rfl

def planeSyzygyAmbient {N : ℕ} (p q : CoordRing 2) (hN : p.totalDegree+q.totalDegree≤N) :
    degreeSpace 2 (N-p.totalDegree-q.totalDegree) →ₗ[ℂ]
      degreeSpace 2 (N-p.totalDegree)×degreeSpace 2 (N-q.totalDegree) :=
  (degreeSpace_mul (A:=N-p.totalDegree-q.totalDegree) (B:=N-p.totalDegree) q (by omega)).prod
    (-(degreeSpace_mul (A:=N-p.totalDegree-q.totalDegree) (B:=N-q.totalDegree) p (by omega)))

def planeSyzygy {N : ℕ} (p q : CoordRing 2) (hN : p.totalDegree+q.totalDegree≤N) :
    degreeSpace 2 (N-p.totalDegree-q.totalDegree) →ₗ[ℂ]
      LinearMap.ker (planeMultiples (N:=N) p q (by omega) (by omega)) :=
  (planeSyzygyAmbient p q hN).codRestrict _ (fun r=>by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change p*(q*r.val)+q*(-(p*r.val))=0
    ring)

theorem planeSyzygy_surjective {N : ℕ} {p q : CoordRing 2} (hp : Prime p)
    (hq : q≠0) (hn : ¬p∣q) (hN : p.totalDegree+q.totalDegree≤N) :
    Function.Surjective (planeSyzygy p q hN) := by
  intro z
  let a := z.val.1.val
  let b := z.val.2.val
  have hz : p*a+q*b=0 := by
    have H := congrArg Subtype.val ((LinearMap.mem_ker.mp z.2))
    exact H
  have hpd : p∣q*b := ⟨-a,by linear_combination hz⟩
  have hpb : p∣b := (hp.dvd_mul.mp hpd).resolve_left hn
  obtain ⟨r,hr⟩ := hpb
  have he : a= -(q*r) := by
    rw [hr] at hz
    have H : p*(a+q*r)=0 := by linear_combination hz
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp H).resolve_left hp.ne_zero)
  have hdeg : (-r).totalDegree≤N-p.totalDegree-q.totalDegree := by
    by_cases hr0 : r=0
    · rw [hr0,neg_zero,totalDegree_zero]; omega
    have ha : a.totalDegree≤N-p.totalDegree := (mem_restrictTotalDegree _ _ _).1 z.val.1.2
    rw [he,totalDegree_neg,totalDegree_mul_of_isDomain hq hr0] at ha
    rw [totalDegree_neg]
    omega
  refine ⟨⟨-r,(mem_restrictTotalDegree _ _ _).2 hdeg⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change q*(-r)=a
    rw [he,mul_neg]
  · apply Subtype.ext
    change -(p*(-r))=b
    rw [hr,mul_neg,neg_neg]

/-- Bézout without multiplicity for actual finite subsets of the common
zero locus of two true bivariate polynomials. The bound is the product
of their total degrees; no projective theorem is assumed. -/
theorem actual_plane_bezout {p q : CoordRing 2} (hp : Prime p) (hq : q≠0)
    (hn : ¬p∣q) (T : Finset (ComplexCoords 2))
    (hT : ∀ x∈T,MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0) :
    T.card≤p.totalDegree*q.totalDegree := by
  classical
  let d := p.totalDegree
  let e := q.totalDegree
  let N := T.card+d+e
  have hN : p.totalDegree+q.totalDegree≤N := by dsimp [N,d,e]; omega
  have hTN : T.card≤N := by dsimp [N]; omega
  let S := planeMultiples p q (N:=N) (by omega) (by omega)
  let E := finiteEvaluation (N:=N) T
  let K := planeSyzygy p q hN
  have hKs : Function.Surjective K := planeSyzygy_surjective hp hq hn hN
  have hKdim := LinearMap.finrank_range_le K
  have hrangeK := LinearMap.range_eq_top.mpr hKs
  rw [hrangeK,finrank_top] at hKdim
  have hKbound : Module.finrank ℂ (LinearMap.ker S)≤Module.finrank ℂ (degreeSpace 2 (N-d-e)) := hKdim
  have hSdim := LinearMap.finrank_range_add_finrank_ker S
  rw [Module.finrank_prod] at hSdim
  have hEs : Function.Surjective E := finiteEvaluation_surjective T hTN
  have hEdim := LinearMap.finrank_range_add_finrank_ker E
  rw [LinearMap.range_eq_top.mpr hEs,finrank_top,Module.finrank_pi,Fintype.card_coe] at hEdim
  have hSE : LinearMap.range S≤LinearMap.ker E := by
    rintro z ⟨w,rfl⟩
    rw [LinearMap.mem_ker]
    funext x
    change MvPolynomial.eval x.val (p*w.1.val+q*w.2.val)=0
    simp [map_add,map_mul,(hT x.val x.2).1,(hT x.val x.2).2]
  have hSEdim := Submodule.finrank_mono hSE
  have H : T.card+Module.finrank ℂ (degreeSpace 2 (N-d))+Module.finrank ℂ (degreeSpace 2 (N-e))
      ≤Module.finrank ℂ (degreeSpace 2 N)+Module.finrank ℂ (degreeSpace 2 (N-d-e)) := by
    change Module.finrank ℂ (LinearMap.range S)+Module.finrank ℂ (LinearMap.ker S)=
      Module.finrank ℂ (degreeSpace 2 (N-d))+Module.finrank ℂ (degreeSpace 2 (N-e)) at hSdim
    omega
  have H0 := plane_degreeSpace_finrank_double N
  have H1 := plane_degreeSpace_finrank_double (N-d)
  have H2 := plane_degreeSpace_finrank_double (N-e)
  have H3 := plane_degreeSpace_finrank_double (N-d-e)
  have h1 : N-d=T.card+e := by dsimp [N]; omega
  have h2 : N-e=T.card+d := by dsimp [N]; omega
  have h3 : N-d-e=T.card := by dsimp [N]; omega
  rw [h3,h1,h2] at H
  rw [h1] at H1
  rw [h2] at H2
  rw [h3] at H3
  have H' := Nat.mul_le_mul_left 2 H
  simp only [Nat.mul_add] at H'
  rw [H0,H1,H2,H3] at H'
  change T.card≤d*e
  dsimp [N] at H'
  nlinarith only [H']

end
end R163.Actual

end

/-! ## R163.ActualCurveBezout -/

@[expose] public section

/-! Actual affine curve Bézout: finite linear normalization, one separating
real row for both the exterior point and every point of the finite true
intersection, and the actual filtered bivariate Bézout inequality. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def translationHom {n : ℕ} (t : ComplexCoords n) : CoordRing n →ₐ[ℂ] CoordRing n :=
  MvPolynomial.aeval (fun i=>MvPolynomial.X i-MvPolynomial.C (t i))

theorem translationHom_apply {n : ℕ} (t : ComplexCoords n) (p : CoordRing n) :
    translationHom t p=translatePoly t p := rfl

theorem translationHom_comp_neg {n : ℕ} (t : ComplexCoords n) :
    (translationHom t).comp (translationHom (-t))=AlgHom.id ℂ (CoordRing n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [translationHom,map_sub]

def translationEquiv {n : ℕ} (t : ComplexCoords n) : CoordRing n ≃ₐ[ℂ] CoordRing n :=
  AlgEquiv.ofAlgHom (translationHom t) (translationHom (-t)) (translationHom_comp_neg t)
    (by convert translationHom_comp_neg (-t) using 1; simp)

theorem translatePoly_prime {n : ℕ} (t : ComplexCoords n) {p : CoordRing n} (hp : Prime p) :
    Prime (translatePoly t p) := by
  exact (MulEquiv.prime_iff (translationEquiv t)).2 hp

theorem exists_real_row_joint_separating {n : ℕ} {T I : Set (ComplexCoords n)}
    (hT : T.Finite) (hI : I.Finite) {x : ComplexCoords n} (hx : x∉T) :
    ∃ a : RealCoords n,
      (∀ z∈T,(∑ j:Fin n,(a j:ℂ)*x j)≠∑ j:Fin n,(a j:ℂ)*z j) ∧
      Set.InjOn (fun z : ComplexCoords n=>∑ j:Fin n,(a j:ℂ)*z j) I := by
  classical
  let D := ((fun z=>x-z) '' T) ∪
    (fun z : ComplexCoords n×ComplexCoords n=>z.1-z.2) '' {z ∈ I×ˢ I | z.1≠z.2}
  have hDf : D.Finite := (hT.image _).union ((hI.prod hI).subset (by intro z hz; exact hz.1) |>.image _)
  have h0 : (0:ComplexCoords n)∉D := by
    rintro (⟨z,hz,he⟩|⟨⟨u,v⟩,hz,he⟩)
    · exact hx ((sub_eq_zero.mp he) ▸ hz)
    · exact hz.2 (sub_eq_zero.mp he)
  obtain ⟨a,ha⟩ := exists_real_row_separating_finite hDf h0
  refine ⟨a,?_,?_⟩
  · intro z hz he
    have H := ha (x-z) (Or.inl ⟨z,hz,rfl⟩)
    apply H
    simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,he]
  · intro u hu v hv he
    by_contra hne
    have H := ha (u-v) (Or.inr ⟨(u,v),⟨⟨hu,hv⟩,hne⟩,rfl⟩)
    apply H
    simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,he]

theorem actual_curveBezout (n : ℕ) : CurveBezout n := by
  classical
  intro B V hV t ht hI
  let I := V∩translated V (realEmbed t)
  have hIf : I.Finite := hI
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV.1 hV.2.1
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
  have hPd : p.totalDegree≤B := actual_extra_image_degree hV g M hM hgint a hp himage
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

end
end R163.Actual

namespace R163.Actual

/-- Unconditional actual dimension-one theorem in the affine-section
degree convention. No polynomial partition, wall or real-component
count theorem occurs in this statement. -/
theorem actual_curve_energy_unconditional {n B : ℕ}
    (V : Set (ComplexCoords n)) (hV : VarietyBudget 1 B V)
    (hl : ¬ContainsRealLine (realPart V)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆realPart V) :
    addEnergy A≤2*B^6*A.card^2 :=
  realVariety_dim_one_bound (actual_curveBezout n) ⟨V,hV,rfl,hl⟩ A hA

/-- The only remaining analytic-geometric bridge parameters, in the actual
affine-section degree convention. Three of the original six are supplied
by Lean proofs, not assumed in this structure. -/
structure RemainingHigherGeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  partition : PolynomialPartitionBridge n C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingHigherGeometryBridges.completeGeometry {n : ℕ}
    (G : RemainingHigherGeometryBridges n) : GeometryBridges n :=
  ⟨G.C,G.C_pos,actual_curveBezout n,actual_realProjectionBridge n,G.partition,
    actual_lowDegreeEquationBridge n,G.wall,G.components⟩

theorem actual_energy_epsilon_remaining (n : ℕ) (G : RemainingHigherGeometryBridges n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon n G.completeGeometry k ε hε

theorem actual_energy_log_remaining (n : ℕ) (G : RemainingHigherGeometryBridges n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log n G.completeGeometry k B hk hB

end R163.Actual

end

/-! ## R163.ActualWallDimension -/

@[expose] public section

/-! Finite irreducible decomposition and strict dimension decrease of the
genuine polynomial-partition wall. This discharges the dimensional part of
the remaining wall bridge; its quantitative sum-of-degrees part requires
a separate theorem and is not implied by the following statements. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_dimension_mono {n : ℕ} {V W : Set (ComplexCoords n)} (hWV : W⊆V) :
    complexDimension W≤complexDimension V := by
  let I := MvPolynomial.vanishingIdeal ℂ V
  let J := MvPolynomial.vanishingIdeal ℂ W
  have hIJ : I≤J := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hWV
  let f : (CoordRing n⧸I)→+*(CoordRing n⧸J) := Ideal.Quotient.factor hIJ
  apply ringKrullDim_le_of_surjective f
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I a,rfl⟩

theorem actual_irred_dim_nat {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) : ∃ k : ℕ,complexDimension V=(k:WithBot ℕ∞) := by
  obtain ⟨s,hs,g,M,hgi,hint,hM⟩ := exists_real_linear_integral_inj _ hV.2.ne_top
  have H := actual_integral_injective_dimension g.toRingHom hint hgi
  rw [actual_polynomial_krullDim] at H
  exact ⟨s,H⟩

theorem actual_zeroLocus_algebraic {n : ℕ} (J : Ideal (CoordRing n)) :
    IsAlgebraic (MvPolynomial.zeroLocus ℂ J) :=
  le_antisymm (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) _) (MvPolynomial.zeroLocus_anti_mono (K := ℂ) (MvPolynomial.le_vanishingIdeal_zeroLocus (K := ℂ) J))

/-- Genuine finite irreducible decomposition over the complex numbers,
obtained from the finite set of minimal primes of the actual vanishing
ideal. The dimension of every component is a finite natural number. -/
theorem actual_finite_irred_cover {n : ℕ} {V : Set (ComplexCoords n)} (hV : IsAlgebraic V) :
    ∃ (m : ℕ) (P : Fin m→Set (ComplexCoords n)) (d : Fin m→ℕ),
      V=⋃ i,P i ∧
        ∀ i,IsIrreducibleAlgebraic (P i) ∧
          complexDimension (P i)=(d i:WithBot ℕ∞) ∧ complexDimension (P i)≤complexDimension V := by
  classical
  let I := MvPolynomial.vanishingIdeal ℂ V
  let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (CoordRing n) I
  let F := hfin.toFinset
  let J : Fin F.card → Ideal (CoordRing n) := fun i=>(F.equivFin.symm i).val
  let P := fun i=>MvPolynomial.zeroLocus ℂ (J i)
  have hJ (i : Fin F.card) : (J i).IsPrime ∧ I≤J i :=
    (hfin.mem_toFinset.mp (F.equivFin.symm i).2).1
  have hPir (i : Fin F.card) : IsIrreducibleAlgebraic (P i) := by
    letI : (J i).IsPrime := (hJ i).1
    exact ⟨actual_zeroLocus_algebraic _,(MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (J i)).symm ▸ (hJ i).1⟩
  have hPV (i : Fin F.card) : P i⊆V := by
    intro x hx
    rw [hV]
    exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) (hJ i).2 hx
  have hcov : V=⋃ i,P i := by
    ext x
    constructor
    · intro hx
      let Q := MvPolynomial.vanishingIdeal ℂ {x}
      letI : Q.IsMaximal := inferInstance
      have hIQ : I≤Q := MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) (singleton_subset_iff.mpr hx)
      obtain ⟨J',hJ',hJQ⟩ := Ideal.exists_minimalPrimes_le hIQ
      let i := F.equivFin ⟨J',hfin.mem_toFinset.mpr hJ'⟩
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈MvPolynomial.zeroLocus ℂ (J i)
      have he : J i=J' := by simp [J,i]
      rw [he]
      exact MvPolynomial.zeroLocus_anti_mono (K := ℂ) hJQ (MvPolynomial.zeroLocus_vanishingIdeal_le (k := ℂ) (K := ℂ) {x} (mem_singleton x))
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hPV i hi
  choose d hd using fun i=>actual_irred_dim_nat (hPir i)
  exact ⟨F.card,P,d,hcov,fun i=>⟨hPir i,hd i,actual_dimension_mono (hPV i)⟩⟩

def linearComponentPoly {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (i : Fin k) :
    CoordRing n :=
  ∑ j : Fin n,MvPolynomial.C (π (Pi.single j 1) i)*MvPolynomial.X j

theorem linearComponentPoly_eval {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (i : Fin k) (x : ComplexCoords n) :
    MvPolynomial.eval x (linearComponentPoly π i)=π x i := by
  classical
  have hx : (∑ j : Fin n,x j • (Pi.single j (1:ℂ):ComplexCoords n))=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hjn; simp [Ne.symm hjn]
    · simp
  have H := congrArg (fun y=>π y i) hx
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  simp only [linearComponentPoly,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  simpa only [mul_comm] using H

def complexLinearPullback {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (q : CoordRing k) :
    CoordRing n := MvPolynomial.aeval (linearComponentPoly π) q

theorem complexLinearPullback_eval {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (q : CoordRing k) (x : ComplexCoords n) :
    MvPolynomial.eval x (complexLinearPullback π q)=MvPolynomial.eval (π x) q := by
  have H : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (linearComponentPoly π))=MvPolynomial.aeval (π x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact linearComponentPoly_eval π i x
  exact congrArg (fun f : CoordRing k→ₐ[ℂ]ℂ=>f q) H

theorem actual_wall_algebraic_proper {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (hs : π '' V=univ) (q : MvPolynomial (Fin k) ℝ) (hq : q≠0) :
    IsAlgebraic (actualWall V π q) ∧ actualWall V π q ⊂ V := by
  let Q : CoordRing k := MvPolynomial.map Complex.ofRealHom q
  have hQ : Q≠0 := by
    intro he
    apply hq
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa [Q] using he
  let F := complexLinearPullback π Q
  have hz : {z | MvPolynomial.eval (π z) Q=0}=MvPolynomial.zeroLocus ℂ (Ideal.span {F}) := by
    rw [complex_zeroLocus_span]
    ext z
    simp only [mem_setOf_eq,mem_singleton_iff,forall_eq]
    rw [complexLinearPullback_eval]
  have hW : actualWall V π q=V∩MvPolynomial.zeroLocus ℂ (Ideal.span {F}) := by
    change V∩{z | MvPolynomial.eval (π z) Q=0}=_
    rw [hz]
  refine ⟨hW.symm ▸ inter_algebraic hV (actual_zeroLocus_algebraic _),inter_subset_left,?_⟩
  obtain ⟨y,hy⟩ : ∃ y : RealCoords k,MvPolynomial.eval (realEmbed y) Q≠0 := by
    by_contra h
    apply hQ
    apply complexPoly_eq_zero_of_real_eval
    intro y
    exact not_ne_iff.mp (fun hne=>h ⟨y,hne⟩)
  have hyt : realEmbed y∈π '' V := by rw [hs]; trivial
  obtain ⟨x,hx,hxy⟩ := hyt
  intro hsub
  have H := (hsub hx).2
  change MvPolynomial.eval (π x) Q=0 at H
  exact hy (hxy ▸ H)

/-- Actual finite irreducible decomposition and dimension of the genuine
wall. No degree-sum assertion is made. -/
theorem actual_wall_irred_dimension {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞))
    (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (hs : π '' V=univ)
    (q : MvPolynomial (Fin k) ℝ) (hq : q≠0) :
    ∃ (m : ℕ) (P : Fin m→Set (ComplexCoords n)) (d : Fin m→ℕ),
      actualWall V π q=⋃ i,P i ∧
        ∀ i,IsIrreducibleAlgebraic (P i) ∧ complexDimension (P i)=(d i:WithBot ℕ∞) ∧ d i+1≤k := by
  obtain ⟨hW,hprop⟩ := actual_wall_algebraic_proper hV.1 π hs q hq
  obtain ⟨m,P,d,hcov,hP⟩ := actual_finite_irred_cover hW
  refine ⟨m,P,d,hcov,fun i=>⟨(hP i).1,(hP i).2.1,?_⟩⟩
  have hsub : P i⊂V := lt_of_le_of_lt (by rw [hcov]; exact subset_iUnion P i) hprop
  have H := proper_dimension_drop hV (hP i).1.1 hsub
  rw [(hP i).2.1,hd] at H
  exact_mod_cast H

end
end R163.Actual

end

/-! ## R163.ActualHamSandwich -/

@[expose] public section

/-! Discrete polynomial ham sandwich from precisely one standard odd-map
zero statement (Borsuk–Ulam). No partition cell balance is assumed here.
The polynomial basis and finite-family sign cardinality transfer are
genuine and exact. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Standard continuous odd map theorem, formulated on arbitrary finite
real-coordinate spaces. This remains an explicit premise, not an axiom. -/
def FiniteOddZero : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β],
    Fintype.card β<Fintype.card α →
    ∀ F : (α→ℝ)→(β→ℝ),Continuous F → (∀ x,F (-x)= -(F x)) →
      ∃ x≠0,F x=0

def FinitePolynomialBisect : Prop :=
  ∀ k K m : ℕ, m<(K+1)^k →
    ∀ A : Fin m→Finset (RealCoords k),
      ∃ q : MvPolynomial (Fin k) ℝ,q≠0 ∧ q.totalDegree≤k*K ∧
        ∀ i, 2*((A i).filter (fun x=>0<MvPolynomial.eval x q)).card≤(A i).card ∧
          2*((A i).filter (fun x=>MvPolynomial.eval x q<0)).card≤(A i).card

abbrev RealPoly (k : ℕ) := MvPolynomial (Fin k) ℝ
abbrev CubeIndex (k K : ℕ) := Fin k→Fin (K+1)

def cubeExponent {k K : ℕ} (i : CubeIndex k K) : Fin k→₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j=>(i j).val)

theorem cubeExponent_injective (k K : ℕ) : Function.Injective (cubeExponent (k:=k) (K:=K)) := by
  intro i j h
  funext z
  apply Fin.ext
  have H := congrArg (fun m : Fin k→₀ ℕ=>m z) h
  simpa [cubeExponent,Finsupp.coe_equivFunOnFinite_symm] using H

def cubePolynomial {k K : ℕ} (c : CubeIndex k K→ℝ) : RealPoly k :=
  ∑ i,MvPolynomial.monomial (cubeExponent i) (c i)

theorem cubePolynomial_coeff {k K : ℕ} (c : CubeIndex k K→ℝ) (i : CubeIndex k K) :
    (cubePolynomial c).coeff (cubeExponent i)=c i := by
  classical
  unfold cubePolynomial
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hne
    rw [MvPolynomial.coeff_monomial]
    have hn : cubeExponent j≠cubeExponent i := fun h=>hne (cubeExponent_injective k K h)
    simp [hn,Ne.symm hn]
  · simp

theorem cubePolynomial_ne_zero {k K : ℕ} {c : CubeIndex k K→ℝ} (hc : c≠0) :
    cubePolynomial c≠0 := by
  intro h
  apply hc
  funext i
  have H := cubePolynomial_coeff c i
  rw [h,MvPolynomial.coeff_zero] at H
  exact H.symm

theorem cubePolynomial_degree {k K : ℕ} (c : CubeIndex k K→ℝ) :
    (cubePolynomial c).totalDegree≤k*K := by
  classical
  apply totalDegree_finsetSum_le
  intro i hi
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  calc
    _ ≤ ∑ _j : Fin k,K := Finset.sum_le_sum (fun j hj=>by
      change cubeExponent i j≤K
      simpa [cubeExponent,Finsupp.coe_equivFunOnFinite_symm] using Nat.le_of_lt_succ (i j).isLt)
    _ = _ := by simp

theorem cubePolynomial_neg {k K : ℕ} (c : CubeIndex k K→ℝ) :
    cubePolynomial (-c)= -(cubePolynomial c) := by
  simp [cubePolynomial,Pi.neg_apply,Finset.sum_neg_distrib]

theorem cubePolynomial_eval_continuous {k K : ℕ} (x : RealCoords k) :
    Continuous (fun c : CubeIndex k K→ℝ=>MvPolynomial.eval x (cubePolynomial c)) := by
  classical
  simp only [cubePolynomial,map_sum,MvPolynomial.eval_monomial]
  apply continuous_finsetSum
  intro i hi
  exact (continuous_apply i).mul continuous_const

/-- A continuous nonnegative score is positive precisely if more than half
the actual finite points are strictly above zero. The sum of products over
the strict-majority subsets avoids discontinuous sorting/medians. -/
def majorityScore {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ) : ℝ :=
  ∑ S ∈ A.powersetCard (A.card/2+1), ∏ x∈S, max (f x) 0

theorem majorityScore_nonneg {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ) :
    0 ≤ majorityScore A f := by
  apply Finset.sum_nonneg
  intro S hS
  exact Finset.prod_nonneg (fun x hx=>le_max_right _ _)

theorem majorityScore_pos_iff {α : Type*} [DecidableEq α] (A : Finset α)
    (f : α→ℝ) : 0 < majorityScore A f ↔ A.card<2*(A.filter (fun x=>0<f x)).card := by
  classical
  let P := A.filter (fun x=>0<f x)
  unfold majorityScore
  constructor
  · intro h
    by_contra H
    push_neg at H
    have hzero (S : Finset α) (hS : S∈A.powersetCard (A.card/2+1)) :
        ∏ x∈S,max (f x) 0=0 := by
      obtain ⟨hSA,hSC⟩ := Finset.mem_powersetCard.mp hS
      have hnsub : ¬S⊆P := fun hs=>by
        have Hc:=Finset.card_le_card hs
        change 2*P.card≤A.card at H
        omega
      obtain ⟨x,hx,hnx⟩ := Finset.not_subset.mp hnsub
      have hfx : f x≤0 := by
        by_contra hh
        exact hnx (Finset.mem_filter.mpr ⟨hSA hx,lt_of_not_ge hh⟩)
      exact Finset.prod_eq_zero hx (max_eq_right hfx)
    rw [Finset.sum_eq_zero hzero] at h
    exact (lt_irrefl 0 h)
  · intro h
    change A.card<2*P.card at h
    have hsize : A.card/2+1≤P.card := by omega
    obtain ⟨S,hSP,hSC⟩ := Finset.exists_subset_card_eq hsize
    have hS : S∈A.powersetCard (A.card/2+1) := Finset.mem_powersetCard.mpr ⟨hSP.trans (Finset.filter_subset _ _),hSC⟩
    apply Finset.sum_pos'
    · intro T hT; exact Finset.prod_nonneg (fun _ _=>le_max_right _ _)
    · refine ⟨S,hS,Finset.prod_pos ?_⟩
      intro x hx
      exact ((Finset.mem_filter.mp (hSP hx)).2).trans_le (le_max_left _ _)

theorem majorityScore_continuous {α X : Type*} [DecidableEq α] [TopologicalSpace X]
    (A : Finset α) (f : X→α→ℝ) (hf : ∀ x,Continuous (fun t=>f t x)) :
    Continuous (fun t=>majorityScore A (f t)) := by
  unfold majorityScore
  apply continuous_finsetSum
  intro S hS
  apply continuous_finsetProd
  intro x hx
  exact (hf x).max continuous_const

theorem majorityScore_zero_pair {α : Type*} [DecidableEq α] (A : Finset α) (f : α→ℝ)
    (h : majorityScore A f=majorityScore A (fun x=> -f x)) :
    2*(A.filter (fun x=>0<f x)).card≤A.card ∧ 2*(A.filter (fun x=>f x<0)).card≤A.card := by
  classical
  let P := A.filter (fun x=>0<f x)
  let N := A.filter (fun x=>f x<0)
  have hd : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro x hp hn
    exact (not_lt_of_ge (Finset.mem_filter.mp hp).2.le) (Finset.mem_filter.mp hn).2
  have hU : P∪N⊆A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hd] at hcard
  change 2*P.card≤A.card ∧ 2*N.card≤A.card
  have hneg : (A.filter (fun x=>0< -f x))=N := by ext x; simp [N]
  constructor
  · by_contra hP
    have hp : 0 < majorityScore A f := (majorityScore_pos_iff A f).2 (lt_of_not_ge hP)
    have hn := (majorityScore_pos_iff A (fun x=> -f x)).1 (h ▸ hp)
    rw [hneg] at hn
    have hP' : A.card<2*P.card := lt_of_not_ge hP
    omega
  · by_contra hN
    have hp : 0 < majorityScore A (fun x=> -f x) := (majorityScore_pos_iff _ _).2 (by rw [hneg]; exact lt_of_not_ge hN)
    have hn := (majorityScore_pos_iff A f).1 (h.symm ▸ hp)
    change A.card<2*P.card at hn
    omega

/-- Exact polynomial ham sandwich from the finite-dimensional odd-map
theorem. The latter is the sole topological premise of this module. -/
theorem actual_polynomial_bisector_of_odd_zero (H : FiniteOddZero) : FinitePolynomialBisect := by
  classical
  intro k K m hm A
  let F := fun (c : CubeIndex k K→ℝ) (i : Fin m)=>
    majorityScore (A i) (fun x=>MvPolynomial.eval x (cubePolynomial c))-
      majorityScore (A i) (fun x=> -MvPolynomial.eval x (cubePolynomial c))
  have hcard : Fintype.card (Fin m)<Fintype.card (CubeIndex k K) := by simpa [Fintype.card_fun] using hm
  have hcont : Continuous F := by
    apply continuous_pi
    intro i
    exact (majorityScore_continuous _ _ cubePolynomial_eval_continuous).sub
      (majorityScore_continuous _ _ (fun x=>(cubePolynomial_eval_continuous x).neg))
  have hodd (c : CubeIndex k K→ℝ) : F (-c)= -(F c) := by
    funext i
    simp only [F,cubePolynomial_neg,map_neg,neg_neg,Pi.neg_apply]
    ring
  obtain ⟨c,hc,hF⟩ := H (CubeIndex k K) (Fin m) hcard F hcont hodd
  refine ⟨cubePolynomial c,cubePolynomial_ne_zero hc,cubePolynomial_degree c,fun i=>?_⟩
  have Hi := congrFun hF i
  change majorityScore (A i) (fun x=>MvPolynomial.eval x (cubePolynomial c))-
      majorityScore (A i) (fun x=> -MvPolynomial.eval x (cubePolynomial c))=0 at Hi
  exact majorityScore_zero_pair _ _ (sub_eq_zero.mp Hi)

end
end R163.Actual

end

/-! ## R163.ActualTuckerChains -/

@[expose] public section

/-! Finite mod-two augmented simplex chains. Lists retain all
multiplicities; no topology theorem is asserted in this module. -/
namespace R163.Actual.Tucker
open scoped BigOperators
abbrev Parity := ZMod 2
abbrev Chain (V:Type*) := List (List V)
abbrev Cochain (V:Type*) := List V → Parity

def eval {V:Type*} (f:Cochain V) (C:Chain V) : Parity :=
  (C.map f).sum

def faces {V:Type*} : List V→Chain V
  | [] => []
  | a::s => s::(faces s).map (a::·)

def coboundary {V:Type*} (f:Cochain V) (s:List V) : Parity := eval f (faces s)
def boundary {V:Type*} (C:Chain V) : Chain V := C.flatMap faces

def cone {V:Type*} (v:V) (C:Chain V) : Chain V := C.map (v::·)

def chainEq {V:Type*} (C D:Chain V) : Prop := ∀ f:Cochain V,eval f C=eval f D

notation:50 C " ≡₂ " D => chainEq C D

lemma parity_twice (x:Parity) : x+x=0 := by
  have h : (2:Parity)=0 := by decide
  rw [←two_mul,h,zero_mul]

@[simp] theorem eval_nil {V:Type*} (f:Cochain V) : eval f []=0 := rfl
@[simp] theorem eval_cons {V:Type*} (f:Cochain V) (s:List V) (C:Chain V) :
    eval f (s::C)=f s+eval f C := rfl
@[simp] theorem eval_append {V:Type*} (f:Cochain V) (C D:Chain V) :
    eval f (C++D)=eval f C+eval f D := by simp [eval]
theorem eval_map {V W:Type*} (f:Cochain W) (g:List V→List W) (C:Chain V) :
    eval f (C.map g)=eval (fun s=>f (g s)) C := by simp [eval,List.map_map,Function.comp_def]
theorem eval_flatMap {V W:Type*} (f:Cochain W) (g:List V→Chain W) (C:Chain V) :
    eval f (C.flatMap g)=eval (fun s=>eval f (g s)) C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.flatMap_cons,eval_append,ih,eval_cons]
@[simp] theorem eval_boundary {V:Type*} (f:Cochain V) (C:Chain V) :
    eval f (boundary C)=eval (coboundary f) C := eval_flatMap f faces C
@[simp] theorem eval_cone {V:Type*} (f:Cochain V) (v:V) (C:Chain V) :
    eval f (cone v C)=eval (fun s=>f (v::s)) C := eval_map f _ C

@[simp] theorem coboundary_nil {V:Type*} (f:Cochain V) : coboundary f []=0 := rfl
@[simp] theorem coboundary_cons {V:Type*} (f:Cochain V) (v:V) (s:List V) :
    coboundary f (v::s)=f s+coboundary (fun t=>f (v::t)) s := by
  unfold coboundary
  rw [faces,eval_cons,eval_map]

theorem eval_add {V:Type*} (f g:Cochain V) (C:Chain V) :
    eval (fun s=>f s+g s) C=eval f C+eval g C := by
  induction C with
  | nil => simp
  | cons s C ih => simp only [eval_cons,ih]; abel

theorem coboundary_add {V:Type*} (f g:Cochain V) (s:List V) :
    coboundary (fun t=>f t+g t) s=coboundary f s+coboundary g s := eval_add f g (faces s)

theorem coboundary_square {V:Type*} (f:Cochain V) (s:List V) :
    coboundary (coboundary f) s=0 := by
  induction s generalizing f with
  | nil => rfl
  | cons v s ih =>
    rw [coboundary_cons]
    simp only [coboundary_cons]
    rw [coboundary_add,ih,add_zero,parity_twice]

theorem boundary_square {V:Type*} (C:Chain V) : boundary (boundary C) ≡₂ [] := by
  intro f
  simp only [eval_boundary,eval_nil]
  induction C with
  | nil => rfl
  | cons s C ih => rw [eval_cons,coboundary_square,ih,zero_add]

theorem boundary_cone {V:Type*} (v:V) (C:Chain V) :
    boundary (cone v C) ≡₂ C++cone v (boundary C) := by
  intro f
  simp only [eval_boundary,eval_cone,eval_append,coboundary_cons,eval_add]

theorem chainEq_append {V:Type*} {C D E F:Chain V} (h1:C≡₂D) (h2:E≡₂F) :
    C++E≡₂D++F := by intro f; simp only [eval_append,h1 f,h2 f]

theorem chainEq_flatMap {V W:Type*} (g:List V→Chain W) {C D:Chain V} (h:C≡₂D) :
    C.flatMap g≡₂D.flatMap g := by intro f; simp only [eval_flatMap]; exact h _

theorem chainEq_cone {V:Type*} (v:V) {C D:Chain V} (h:C≡₂D) :
    cone v C≡₂cone v D := by intro f; simp only [eval_cone]; exact h _

theorem chainEq_refl {V:Type*} (C:Chain V) : C≡₂C := fun _=>rfl

theorem chainEq_trans {V:Type*} {C D E:Chain V} (h:C≡₂D) (h':D≡₂E) : C≡₂E :=
  fun f=>(h f).trans (h' f)

theorem chainEq_cancel {V:Type*} (C:Chain V) : C++C≡₂[] := by
  intro f; simp only [eval_append,eval_nil,parity_twice]

theorem face_length {V:Type*} {s t:List V} (h:t∈faces s) : t.length+1=s.length := by
  induction s generalizing t with
  | nil => simp [faces] at h
  | cons a s ih =>
    simp only [faces,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨u,hu,rfl⟩
    · simp
    · simp only [List.length_cons]; have H:=ih hu; omega

theorem face_sublist {V:Type*} {s t:List V} (h:t∈faces s) : t.Sublist s := by
  induction s generalizing t with
  | nil => simp [faces] at h
  | cons a s ih =>
    simp only [faces,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨u,hu,rfl⟩
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    · exact List.Sublist.cons_cons _ (ih hu)

end R163.Actual.Tucker

end

/-! ## R163.ActualTuckerSubdivision -/

@[expose] public section

/-! Actual recursive simplex refinement with multiplicities retained modulo two.
For a center function on nonempty faces, subdivision is iterated coning.
Its chain-map identity follows from the augmented boundary square zero. -/
namespace R163.Actual.Tucker
open scoped BigOperators

variable {V:Type*}

def refine (b:List V→V) : ℕ→List V→Chain V
  | 0,s => [s]
  | k+1,s => cone (b s) ((faces s).flatMap (refine b k))

def subdivide (b:List V→V) (s:List V) : Chain V := refine b s.length s

@[simp] theorem subdivide_nil (b:List V→V) : subdivide b []=[[]] := rfl

theorem subdivide_cons (b:List V→V) (v:V) (s:List V) :
    subdivide b (v::s)=cone (b (v::s)) ((faces (v::s)).flatMap (subdivide b)) := by
  unfold subdivide
  rw [List.length_cons,refine]
  congr 1
  apply List.flatMap_congr
  intro t ht
  have h:=face_length ht
  rw [List.length_cons] at h
  rw [show t.length=s.length by omega]

theorem eval_congr_mem (f g:Cochain V) (C:Chain V) (h:∀ s∈C,f s=g s) :
    eval f C=eval g C := by
  unfold eval
  rw [List.map_congr_left h]

theorem boundary_single (s:List V) : boundary [s]=faces s := by simp [boundary]

theorem eval_faces_square (f:Cochain V) (s:List V) :
    eval f (boundary (faces s))=0 := by
  rw [←boundary_single s]
  exact boundary_square [s] f

theorem subdivide_chain_map (b:List V→V) (s:List V) :
    boundary (subdivide b s) ≡₂ (faces s).flatMap (subdivide b) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases s with
    | nil =>
      intro f
      simp [faces,boundary]
    | cons v s =>
      let t:=v::s
      let C:Chain V:=(faces t).flatMap (subdivide b)
      have H : boundary C ≡₂ [] := by
        intro f
        change eval f (boundary ((faces t).flatMap (subdivide b)))=0
        rw [eval_boundary,eval_flatMap]
        have he : eval (fun u=>eval (coboundary f) (subdivide b u)) (faces t)=
            eval (fun u=>eval f ((faces u).flatMap (subdivide b))) (faces t) := by
          apply eval_congr_mem
          intro u hu
          have hlu:=face_length hu
          have hlt : u.length<n := by change u.length+1=t.length at hlu; change t.length=n at hn; omega
          have hi:=ih u.length hlt u rfl f
          rwa [eval_boundary] at hi
        rw [he]
        simp only [eval_flatMap]
        exact coboundary_square (fun u=>eval f (subdivide b u)) t
      intro f
      change eval f (boundary (subdivide b (v::s)))=eval f C
      rw [subdivide_cons]
      change eval f (boundary (cone (b t) C))=eval f C
      rw [boundary_cone (b t) C f,eval_append,eval_cone,H]
      simp

def refineChain (b:List V→V) (C:Chain V) : Chain V := C.flatMap (subdivide b)

theorem refineChain_chain_map (b:List V→V) (C:Chain V) :
    boundary (refineChain b C) ≡₂ refineChain b (boundary C) := by
  intro f
  unfold refineChain boundary
  change eval f (boundary (C.flatMap (subdivide b)))=eval f ((C.flatMap faces).flatMap (subdivide b))
  simp only [eval_boundary,eval_flatMap]
  apply eval_congr_mem
  intro s hs
  have h:=subdivide_chain_map b s f
  simpa only [eval_boundary,eval_flatMap] using h

theorem refineChain_respects (b:List V→V) {C D:Chain V} (h:C≡₂D) :
    refineChain b C≡₂refineChain b D := chainEq_flatMap _ h

theorem refineChain_append (b:List V→V) (C D:Chain V) :
    refineChain b (C++D)=refineChain b C++refineChain b D := List.flatMap_append

theorem subdivide_length (b:List V→V) {s t:List V} (ht:t∈subdivide b s) :
    t.length=s.length := by
  induction hn:s.length using Nat.strong_induction_on generalizing s t with
  | ind n ih =>
    cases s with
    | nil => simp at ht hn; simp [ht,←hn]
    | cons v s =>
      rw [subdivide_cons,cone,List.mem_map] at ht
      obtain ⟨u,hu,rfl⟩:=ht
      obtain ⟨a,ha,hau⟩:=List.mem_flatMap.mp hu
      have hf:=face_length ha
      have ha' : a.length<n := by omega
      have H:=ih a.length ha' hau rfl
      simp only [List.length_cons] at *
      omega

end R163.Actual.Tucker

end

/-! ## R163.ActualTuckerHemisphere -/

@[expose] public section

/-! Abstract mod-two hemisphere chain with antipodal symmetry.
The proof does not postulate any topological degree. -/
namespace R163.Actual.Tucker
open scoped BigOperators

variable {V:Type*}
def mirror (g:V→V) (C:Chain V) : Chain V := C.map (List.map g)

theorem faces_map (g:V→V) (s:List V) :
    faces (s.map g)=mirror g (faces s) := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    simp only [List.map_cons,faces,ih,mirror,List.map_map,Function.comp_def]

theorem eval_mirror (g:V→V) (f:Cochain V) (C:Chain V) :
    eval f (mirror g C)=eval (fun s=>f (s.map g)) C := eval_map _ _ _

theorem boundary_append (C D:Chain V) :
    boundary (C++D)=boundary C++boundary D := List.flatMap_append

theorem mirror_append (g:V→V) (C D:Chain V) :
    mirror g (C++D)=mirror g C++mirror g D := List.map_append

theorem mirror_boundary (g:V→V) (C:Chain V) :
    boundary (mirror g C)=mirror g (boundary C) := by
  unfold boundary mirror
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  exact faces_map g s

theorem mirror_twice (g:V→V) (hg:Function.Involutive g) (C:Chain V) :
    mirror g (mirror g C)=C := by
  unfold mirror
  rw [List.map_map]
  have he : g∘g=id := funext hg
  have he' : (List.map g ∘ List.map g)=(id:List V→List V) := by
    funext s
    simp only [Function.comp_apply,id_eq]
    rw [List.map_map,he,List.map_id]
  rw [he',List.map_id]

theorem mirror_respects (g:V→V) {C D:Chain V} (h:C≡₂D) :
    mirror g C≡₂mirror g D := by intro f; rw [eval_mirror,eval_mirror]; exact h _

def hemisphere (g:V→V) (v:ℕ→V) : ℕ→Chain V
  | 0 => [[v 0]]
  | k+1 => cone (v (k+1)) (hemisphere g v k++mirror g (hemisphere g v k))

theorem hemisphere_pair_cycle (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (k:ℕ) :
    boundary (hemisphere g v k++mirror g (hemisphere g v k))≡₂([]:Chain V) := by
  induction k with
  | zero =>
    intro f
    simp [hemisphere,mirror,boundary,faces,parity_twice]
  | succ k ih =>
    let C:=hemisphere g v k++mirror g (hemisphere g v k)
    let C':=cone (v (k+1)) C
    have hC : boundary C'≡₂C := by
      intro f
      rw [boundary_cone _ _ f,eval_append,eval_cone,ih]
      simp
    intro f
    change eval f (boundary (C'++mirror g C'))=0
    rw [boundary_append,mirror_boundary,eval_append,hC f,mirror_respects g hC f]
    change eval f C+eval f (mirror g C)=0
    unfold C
    rw [mirror_append,mirror_twice g hg]
    simp only [eval_append]
    set a:=eval f (hemisphere g v k)
    set b:=eval f (mirror g (hemisphere g v k))
    rw [add_comm b a,parity_twice]

theorem hemisphere_boundary (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (k:ℕ) :
    boundary (hemisphere g v (k+1))≡₂hemisphere g v k++mirror g (hemisphere g v k) := by
  intro f
  rw [hemisphere,boundary_cone _ _ f,eval_append,eval_cone,hemisphere_pair_cycle g hg]
  simp

theorem hemisphere_length (g:V→V) (v:ℕ→V) {k:ℕ} {s:List V} (hs:s∈hemisphere g v k) :
    s.length=k+1 := by
  induction k generalizing s with
  | zero => simp [hemisphere] at hs; simp [hs]
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    rcases List.mem_append.mp ht with h|h
    · simp [ih h]
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
      simp [ih hu]

theorem subdivide_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s))
    (s:List V) : subdivide b (s.map g)=mirror g (subdivide b s) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases s with
    | nil => rfl
    | cons v s =>
      change subdivide b ((v::s).map g)=mirror g (subdivide b (v::s))
      rw [List.map_cons,subdivide_cons,subdivide_cons]
      rw [←List.map_cons,faces_map g]
      unfold mirror cone
      rw [List.map_map,List.flatMap_map,List.map_flatMap]
      have he : b (List.map g (v::s))=g (b (v::s)) := hb _
      rw [he]
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro u hu
      have hlen:=face_length hu
      have hi:=ih u.length (by omega) u rfl
      rw [hi]
      unfold mirror
      rw [List.map_map]
      rfl

theorem refineChain_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s)) (C:Chain V) :
    refineChain b (mirror g C)=mirror g (refineChain b C) := by
  unfold refineChain mirror
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  exact subdivide_mirror b g hb s

def iterRefine (b:List V→V) : ℕ→Chain V→Chain V
  | 0,C=>C
  | n+1,C=>refineChain b (iterRefine b n C)

theorem iterRefine_respects (b:List V→V) (n:ℕ) {C D:Chain V} (h:C≡₂D) :
    iterRefine b n C≡₂iterRefine b n D := by
  induction n with
  | zero => exact h
  | succ n ih => exact refineChain_respects b ih

theorem iterRefine_chain_map (b:List V→V) (n:ℕ) (C:Chain V) :
    boundary (iterRefine b n C)≡₂iterRefine b n (boundary C) := by
  induction n with
  | zero => exact chainEq_refl _
  | succ n ih =>
    rw [iterRefine,iterRefine]
    exact chainEq_trans (refineChain_chain_map _ _) (refineChain_respects b ih)

theorem iterRefine_append (b:List V→V) (n:ℕ) (C D:Chain V) :
    iterRefine b n (C++D)=iterRefine b n C++iterRefine b n D := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterRefine,ih,refineChain_append]

theorem iterRefine_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s)) (n:ℕ) (C:Chain V) :
    iterRefine b n (mirror g C)=mirror g (iterRefine b n C) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterRefine,ih,refineChain_mirror b g hb]

theorem iterRefine_length (b:List V→V) (n k:ℕ) (C:Chain V)
    (h:∀ s∈C,s.length=k) : ∀ s∈iterRefine b n C,s.length=k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s hs
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    exact (subdivide_length b hst).trans (ih t ht)

theorem refined_hemisphere_boundary (b:List V→V) (g:V→V) (hg:Function.Involutive g)
    (hb:∀ s,b (s.map g)=g (b s)) (v:ℕ→V) (N k:ℕ) :
    boundary (iterRefine b N (hemisphere g v (k+1)))≡₂
      iterRefine b N (hemisphere g v k)++mirror g (iterRefine b N (hemisphere g v k)) := by
  apply chainEq_trans (iterRefine_chain_map b N _)
  have h:=iterRefine_respects b N (hemisphere_boundary g hg v k)
  rw [iterRefine_append,iterRefine_mirror b g hb] at h
  exact h

end R163.Actual.Tucker

end

/-! ## R163.ActualTuckerLabels -/

@[expose] public section

/-! Mod-two alternating-sign cochains for the octahedral target.
Ranks are finite, signs are Bool, and every label multiplicity is retained. -/
namespace R163.Actual.Tucker
open scoped BigOperators

def Symmetric {V:Type*} (f:Cochain V) : Prop := ∀ ⦃s t:List V⦄,s.Perm t→f s=f t

theorem coboundary_symmetric {V:Type*} (f:Cochain V) (hf:Symmetric f) :
    Symmetric (coboundary f) := by
  intro s t hp
  induction hp generalizing f with
  | nil => rfl
  | cons v h ih =>
    simp only [coboundary_cons]
    rw [hf h]
    congr 1
    exact ih _ (by intro u w h; exact hf (h.cons v))
  | swap x y s =>
    simp only [coboundary_cons]
    have he : coboundary (fun t=>f (y::x::t)) s=coboundary (fun t=>f (x::y::t)) s := by
      apply eval_congr_mem
      intro t ht
      exact hf (List.Perm.swap x y t)
    rw [he]
    abel
  | trans h1 h2 ih1 ih2 =>
    exact (ih1 f hf).trans (ih2 f hf)

def altBool (b:Bool) : List Bool→Parity
  | []=>1
  | a::s=>if a=b then altBool (!b) s else 0

theorem coboundary_zero {V:Type*} (s:List V) : coboundary (fun _=>0) s=0 := by
  simp [coboundary,eval]

theorem altBool_coboundary (b:Bool) (s:List Bool) :
    coboundary (altBool b) s=altBool b s+altBool (!b) s := by
  induction s generalizing b with
  | nil => simp [altBool,parity_twice]
  | cons a s ih =>
    cases a <;> cases b <;>
      simp only [coboundary_cons,altBool,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        Bool.true_eq_false,if_true,if_false,ih,add_zero,zero_add,coboundary_zero] <;>
      first | rfl | rw [add_comm (altBool true s) (altBool false s),←add_assoc,parity_twice,zero_add] |
        rw [add_comm (altBool false s) (altBool true s),←add_assoc,parity_twice,zero_add] |
        rw [←add_assoc,parity_twice,zero_add]

abbrev Label (m:ℕ) := Fin m×Bool

def flipLabel {m:ℕ} (a:Label m) : Label m := (a.1,!a.2)
def labelCode {m:ℕ} (a:Label m) : ℕ := 2*a.1.val+(if a.2 then 1 else 0)

theorem labelCode_injective {m:ℕ} : Function.Injective (labelCode (m:=m)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [labelCode] at h ⊢ <;> omega

def sortLabels {m:ℕ} (s:List (Label m)) : List (Label m) :=
  s.mergeSort (fun a b=>decide (labelCode a≤labelCode b))

theorem sortLabels_perm {m:ℕ} (s:List (Label m)) : (sortLabels s).Perm s :=
  List.mergeSort_perm _ _

theorem sortLabels_ordered {m:ℕ} (s:List (Label m)) :
    (sortLabels s).Pairwise (fun a b=>labelCode a≤labelCode b) := by
  unfold sortLabels
  have h:=List.pairwise_mergeSort (le:=fun a b:Label m=>decide (labelCode a≤labelCode b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) s
  simpa only [decide_eq_true_eq] using h

theorem sortLabels_eq_of_ordered {m:ℕ} {s:List (Label m)}
    (h:s.Pairwise (fun a b=>labelCode a≤labelCode b)) : sortLabels s=s :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>labelCode_injective (le_antisymm h1 h2))
    (sortLabels_ordered s) h (sortLabels_perm s)

theorem sortLabels_eq_of_perm {m:ℕ} {s t:List (Label m)} (h:s.Perm t) : sortLabels s=sortLabels t :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2=>labelCode_injective (le_antisymm h1 h2))
    (sortLabels_ordered s) (sortLabels_ordered t) ((sortLabels_perm s).trans (h.trans (sortLabels_perm t).symm))

def altSorted {m:ℕ} (b:Bool) (s:List (Label m)) : Parity :=
  if (s.map Prod.fst).Nodup then altBool b (s.map Prod.snd) else 0

def alternating {m:ℕ} (b:Bool) (s:List (Label m)) : Parity := altSorted b (sortLabels s)

theorem alternating_symmetric {m:ℕ} (b:Bool) : Symmetric (alternating (m:=m) b) := by
  intro s t h; rw [alternating,alternating,sortLabels_eq_of_perm h]

theorem alternating_zero_of_rank_repeat {m:ℕ} (b:Bool) (s:List (Label m))
    (h:¬(s.map Prod.fst).Nodup) : alternating b s=0 := by
  unfold alternating altSorted
  have he:¬((sortLabels s).map Prod.fst).Nodup := fun h'=>h (((sortLabels_perm s).map Prod.fst).nodup_iff.mp h')
  rw [if_neg he]

theorem alternating_ordered {m:ℕ} (b:Bool) {s:List (Label m)}
    (h:s.Pairwise (fun a b=>labelCode a≤labelCode b)) : alternating b s=altSorted b s := by
  unfold alternating
  rw [sortLabels_eq_of_ordered h]

def NoOpposite {m:ℕ} (s:List (Label m)) : Prop :=
  ∀ a∈s,∀ b∈s,a.1=b.1→a=b

theorem rank_nodup_of_noOpposite {m:ℕ} {s:List (Label m)} (hs:NoOpposite s) (hn:s.Nodup) :
    (s.map Prod.fst).Nodup := (List.nodup_map_iff_inj_on hn).mpr hs

theorem perm_double_of_not_nodup {V:Type*} [DecidableEq V] {s:List V} (h:¬s.Nodup) :
    ∃ a t,s.Perm (a::a::t) := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases ha:a∈s
    · exact ⟨a,s.erase a,(List.perm_cons_erase ha).cons a⟩
    · have h' : ¬ s.Nodup := fun hn=>h (List.nodup_cons.mpr ⟨ha,hn⟩)
      obtain ⟨b,t,hp⟩:=ih h'
      refine ⟨b,a::t,(hp.cons a).trans ?_⟩
      exact (List.Perm.swap a b (b::t)).symm.trans ((List.Perm.swap a b t).symm.cons b)

theorem alternating_repeat_coboundary {m:ℕ} (b:Bool) (s:List (Label m))
    (h:¬s.Nodup) : coboundary (alternating b) s=0 := by
  obtain ⟨a,t,hp⟩:=perm_double_of_not_nodup h
  rw [coboundary_symmetric _ (alternating_symmetric _) hp]
  simp only [coboundary_cons]
  rw [←add_assoc,parity_twice,zero_add]
  apply (eval_congr_mem _ (fun _=>0) _ ?_).trans
  · unfold eval
    simp
  · intro u hu
    apply alternating_zero_of_rank_repeat
    simp [List.nodup_cons]

theorem coboundary_alt_rankDistinct {m:ℕ} (b:Bool) (s:List (Label m))
    (hs:s.Pairwise (fun a b=>labelCode a≤labelCode b)) (hn:(s.map Prod.fst).Nodup) :
    coboundary (alternating b) s=alternating b s+alternating (!b) s := by
  rw [alternating_ordered _ hs,alternating_ordered _ hs]
  simp only [altSorted,if_pos hn]
  have he : coboundary (alternating b) s=coboundary (fun t=>altBool b (t.map Prod.snd)) s := by
    apply eval_congr_mem
    intro t ht
    have ht':=face_sublist ht
    rw [alternating_ordered _ (List.Pairwise.sublist ht' hs)]
    unfold altSorted
    rw [if_pos ((ht'.map Prod.fst).nodup hn)]
  rw [he]
  have he' : coboundary (fun t=>altBool b (t.map Prod.snd)) s=coboundary (altBool b) (s.map Prod.snd) := by
    have hmap : ∀ (u:List (Label m)),faces (u.map Prod.snd)=(faces u).map (List.map Prod.snd) := by
      intro u
      induction u with
      | nil => rfl
      | cons v u ih =>
        simp only [List.map_cons,faces,ih,List.map_map,Function.comp_def]
    unfold coboundary
    rw [hmap,eval_map]
  rw [he',altBool_coboundary]

theorem alternating_coboundary {m:ℕ} (b:Bool) (s:List (Label m)) (hs:NoOpposite s) :
    coboundary (alternating b) s=alternating b s+alternating (!b) s := by
  by_cases hn:s.Nodup
  · let t:=sortLabels s
    have ht:=sortLabels_perm s
    have hd:=rank_nodup_of_noOpposite hs hn
    have hdt:=((ht.map Prod.fst).nodup_iff).mpr hd
    have hdδ:=coboundary_symmetric _ (alternating_symmetric (m:=m) b) ht
    rw [←hdδ,←alternating_symmetric b ht,←alternating_symmetric (!b) ht]
    exact coboundary_alt_rankDistinct b t (sortLabels_ordered s) hdt
  · have hd:¬(s.map Prod.fst).Nodup:=fun h=>hn (h.of_map _)
    rw [alternating_repeat_coboundary b s hn,alternating_zero_of_rank_repeat _ _ hd,alternating_zero_of_rank_repeat _ _ hd,add_zero]

end R163.Actual.Tucker

end

/-! ## R163.ActualTuckerParity -/

@[expose] public section

/-! Exact mod-two antipodal obstruction on arbitrarily iterated simplex
subdivisions. The finite obstruction includes repeated target labels. -/
namespace R163.Actual.Tucker
open scoped BigOperators

theorem altBool_flip (b:Bool) (s:List Bool) :
    altBool b (s.map Bool.not)=altBool (!b) s := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => cases a <;> cases b <;> simp [altBool,ih]

theorem rank_map_flip {m:ℕ} (s:List (Label m)) :
    (s.map flipLabel).map Prod.fst=s.map Prod.fst := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [flipLabel,ih]

theorem altSorted_flip {m:ℕ} (b:Bool) (s:List (Label m)) :
    altSorted b (s.map flipLabel)=altSorted (!b) s := by
  unfold altSorted
  rw [rank_map_flip]
  have he : (s.map flipLabel).map Prod.snd=(s.map Prod.snd).map Bool.not := by
    simp [List.map_map,Function.comp_def,flipLabel]
  rw [he,altBool_flip]

theorem rankStrict_of_sorted_rankDistinct {m:ℕ} (s:List (Label m))
    (hs:s.Pairwise (fun a b=>labelCode a≤labelCode b)) (hn:(s.map Prod.fst).Nodup) :
    s.Pairwise (fun a b=>a.1.val<b.1.val) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.pairwise_cons] at hs ⊢
    refine ⟨?_,ih hs.2 hn.2⟩
    intro b hb
    have hd : a.1≠b.1 := fun h=>hn.1 (List.mem_map.mpr ⟨b,hb,h.symm⟩)
    have hnv : a.1.val≠b.1.val := fun h=>hd (Fin.ext h)
    have hle:=hs.1 b hb
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    cases x <;> cases y <;> simp [labelCode] at hle hnv ⊢ <;> omega

theorem sorted_flip_of_rankStrict {m:ℕ} (s:List (Label m))
    (hs:s.Pairwise (fun a b=>a.1.val<b.1.val)) :
    (s.map flipLabel).Pairwise (fun a b=>labelCode a≤labelCode b) := by
  rw [List.pairwise_map]
  apply hs.imp
  rintro ⟨a,x⟩ ⟨b,y⟩ hab
  cases x <;> cases y <;> simp [flipLabel,labelCode] at hab ⊢ <;> omega

theorem alternating_flip {m:ℕ} (b:Bool) (s:List (Label m)) :
    alternating b (s.map flipLabel)=alternating (!b) s := by
  by_cases hn:(s.map Prod.fst).Nodup
  · let t:=sortLabels s
    have hp : t.Perm s := sortLabels_perm s
    have ht : t.Pairwise (fun a b=>labelCode a≤labelCode b) := sortLabels_ordered s
    have hnt : (t.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mpr hn
    have htf := sorted_flip_of_rankStrict t (rankStrict_of_sorted_rankDistinct t ht hnt)
    rw [←alternating_symmetric b (hp.map flipLabel),←alternating_symmetric (!b) hp]
    rw [alternating_ordered _ htf,alternating_ordered _ ht,altSorted_flip]
  · have hnf:¬((s.map flipLabel).map Prod.fst).Nodup := by rwa [rank_map_flip]
    rw [alternating_zero_of_rank_repeat _ _ hnf,alternating_zero_of_rank_repeat _ _ hn]

theorem alternating_singleton {m:ℕ} (a:Label m) :
    alternating true [a]+alternating false [a]=1 := by
  rcases a with ⟨i,b⟩
  cases b <;> rw [alternating_ordered _ (by simp),alternating_ordered _ (by simp)] <;> simp [altSorted,altBool]

theorem alternating_zero_of_too_long {m:ℕ} (b:Bool) (s:List (Label m)) (h:m<s.length) :
    alternating b s=0 := by
  apply alternating_zero_of_rank_repeat
  intro hn
  have H:=hn.length_le_card
  simp at H
  omega

def labelled {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) : Cochain V :=
  fun s=>alternating b (s.map lab)

theorem faces_map_general {V W:Type*} (g:V→W) (s:List V) :
    faces (s.map g)=(faces s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [faces,ih,List.map_map,Function.comp_def]

theorem labelled_coboundary {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (s:List V)
    (hs:NoOpposite (s.map lab)) :
    coboundary (labelled lab b) s=labelled lab b s+labelled lab (!b) s := by
  have H:=alternating_coboundary b (s.map lab) hs
  unfold coboundary at H ⊢
  rw [faces_map_general,eval_map] at H
  exact H

theorem labelled_mirror {V:Type*} {m:ℕ} (lab:V→Label m) (g:V→V) (b:Bool) (C:Chain V)
    (h:∀ s∈C,∀ x∈s,lab (g x)=flipLabel (lab x)) :
    eval (labelled lab b) (mirror g C)=eval (labelled lab (!b)) C := by
  rw [eval_mirror]
  apply eval_congr_mem
  intro s hs
  unfold labelled
  rw [List.map_map]
  have he : s.map (lab∘g)=(s.map lab).map flipLabel := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun x hx=>h s hs x hx
  rw [he,alternating_flip]

theorem labelled_eval_boundary {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (C:Chain V)
    (h:∀ s∈C,NoOpposite (s.map lab)) :
    eval (labelled lab b) (boundary C)=eval (labelled lab b) C+eval (labelled lab (!b)) C := by
  rw [eval_boundary,←eval_add]
  apply eval_congr_mem
  intro s hs
  exact labelled_coboundary lab b s (h s hs)

theorem eval_zero_of_length {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (C:Chain V)
    (h:∀ s∈C,m<s.length) :
    eval (labelled lab b) C=0 := by
  apply (eval_congr_mem _ (fun _=>0) _ ?_).trans
  · simp [eval]
  · intro s hs
    apply alternating_zero_of_too_long
    simpa using h s hs

theorem refineChain_singleton {V:Type*} (b:List V→V) (v:V) (h:b [v]=v) :
    refineChain b [[v]]=[[v]] := by
  simp [refineChain,subdivide_cons,faces,cone,h]

theorem iterRefine_singleton {V:Type*} (b:List V→V) (v:V) (h:b [v]=v) (N:ℕ) :
    iterRefine b N [[v]]=[[v]] := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [iterRefine,ih,refineChain_singleton b v h]

/-- Actual finite combinatorial antipodal obstruction. For every refinement
depth, antipodal labels with only m ranks force a complementary pair on a
simplex of the first m+1 hemispheres. The no-opposite hypothesis directly
contradicts parity; no Tucker or Borsuk-Ulam axiom is used. -/
theorem no_antipodal_rank_label {V:Type*} {m:ℕ}
    (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (b:List V→V)
    (hb:∀ s,b (s.map g)=g (b s)) (hbase:b [v 0]=v 0) (N:ℕ)
    (lab:V→Label m)
    (hflip:∀ k ≤ m,∀ s∈iterRefine b N (hemisphere g v k),∀ x∈s,lab (g x)=flipLabel (lab x))
    (hn:∀ k ≤ m,∀ s∈iterRefine b N (hemisphere g v k),NoOpposite (s.map lab)) : False := by
  let C:=fun k=>iterRefine b N (hemisphere g v k)
  have hbase' : eval (labelled lab true) (C 0)+eval (labelled lab false) (C 0)=1 := by
    unfold C
    rw [hemisphere,iterRefine_singleton b (v 0) hbase N]
    simp only [eval_cons,eval_nil,add_zero,labelled,List.map_cons,List.map_nil]
    exact alternating_singleton (lab (v 0))
  have hall : ∀ k ≤ m,eval (labelled lab true) (C k)+eval (labelled lab false) (C k)=1 := by
    intro k hk
    induction k with
    | zero => exact hbase'
    | succ k ih =>
      have hc : boundary (C (k+1))≡₂C k++mirror g (C k):=refined_hemisphere_boundary b g hg hb v N k
      have he : eval (labelled lab true) (boundary (C (k+1)))=
          eval (labelled lab true) (C (k+1))+eval (labelled lab false) (C (k+1)) :=
        labelled_eval_boundary lab true _ (hn (k+1) hk)
      rw [←he,hc _,eval_append]
      have hf : eval (labelled lab true) (mirror g (C k))=eval (labelled lab false) (C k) :=
        labelled_mirror lab g true _ (hflip k (by omega))
      rw [hf]
      exact ih (by omega)
  have hlen : ∀ s∈C m,m<s.length := by
    intro s hs
    have hd:=iterRefine_length b N (m+1) (hemisphere g v m) (fun t ht=>hemisphere_length g v ht) s hs
    omega
  have h:=hall m le_rfl
  rw [eval_zero_of_length lab true _ hlen,eval_zero_of_length lab false _ hlen,add_zero] at h
  exact (by decide : (0:Parity)≠1) h

end R163.Actual.Tucker

end
