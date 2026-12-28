module
public import R529.TangentJacobian

@[expose] public section
namespace R529
open MeasureTheory Set Filter Finset MvPolynomial
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {n m k d:ℕ}

def polynomialFiberMap (P:Fin m→Poly n)(x:Space n):Space m:=
  WithLp.toLp 2 (fun i=>MvPolynomial.eval x.ofLp (P i))

lemma polynomialFiberMap_smooth (P:Fin m→Poly n):ContDiff ℝ ⊤ (polynomialFiberMap P):=by
  apply contDiff_piLp'
  intro i
  exact (polynomial_eval_smooth (P i)).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).contDiff

def rowComponent (A:RadialMatrix n d)(p:RowSample n d)(x:Space n):ℝ:=
  Fin.cases (gaussianComponent A p.2.1 p.2.2 x) (fun j=>x j) p.1

def rowComponentMap (A:RadialMatrix n d)(p:Fin k→RowSample n d)(x:Space n):Space k:=
  WithLp.toLp 2 (fun i=>rowComponent A (p i) x)

lemma rowComponent_smooth (A:RadialMatrix n d)(hA:IsUnit A)(p:RowSample n d):
    ContDiff ℝ 1 (rowComponent A p):=by
  obtain ⟨tag,z,Z⟩:=p
  refine Fin.cases ?_ (fun i=>?_) tag
  · exact (gaussianComponent_contDiff A hA z Z).of_le (by simp)
  · exact contDiff_piLp_apply (p:=2) (i:=i)

lemma rowComponentMap_smooth (A:RadialMatrix n d)(hA:IsUnit A)(p:Fin k→RowSample n d):
    ContDiff ℝ 1 (rowComponentMap A p):=by
  apply contDiff_piLp'
  intro i
  exact rowComponent_smooth A hA (p i)

lemma rowComponent_hasFDerivAt (A:RadialMatrix n d)(hA:IsUnit A)(p:RowSample n d)(x:Space n):
    HasFDerivAt (rowComponent A p) (innerSL ℝ (sampleRow A 1 x.ofLp p)) x:=by
  obtain ⟨tag,z,Z⟩:=p
  refine Fin.cases ?_ (fun j=>?_) tag
  · exact gaussianComponent_hasFDerivAt A hA z Z x
  · have h:(innerSL ℝ (sampleRow A 1 x.ofLp (j.succ,(z,Z))))=
        PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin n=>ℝ) j:=by
      apply ContinuousLinearMap.ext
      intro v
      simp [sampleRow_succ,coordinateUnit,EuclideanSpace.inner_single_left]
    rw [h]
    exact (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin n=>ℝ) j).hasFDerivAt

lemma jacRows_component (A:RadialMatrix n d)(hA:IsUnit A)(p:Fin k→RowSample n d)(x:Space n):
    jacRows (rowComponentMap A p) x=fun i=>sampleRow A 1 x.ofLp (p i):=by
  funext i
  apply ext_inner_left ℝ
  intro v
  unfold jacRows
  rw [ContinuousLinearMap.adjoint_inner_right,real_inner_comm]
  change inner ℝ (EuclideanSpace.single i (1:ℝ)) (fderiv ℝ (rowComponentMap A p) x v)=_
  rw [EuclideanSpace.inner_single_left]
  simp only [one_mul]
  have H:=((rowComponentMap_smooth A hA p).differentiable (by simp)).differentiableAt.hasFDerivAt (x:=x)
  have hC:HasFDerivAt (rowComponent A (p i)) ((PiLp.proj (p:=2) (𝕜:=ℝ)
      (β:=fun _:Fin k=>ℝ) i) ∘L fderiv ℝ (rowComponentMap A p) x) x:=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin k=>ℝ) i).hasFDerivAt.comp x H
  have he:=hC.fderiv.symm.trans (rowComponent_hasFDerivAt A hA (p i) x).fderiv
  have hh:=congrArg (fun D:Space n→L[ℝ] ℝ=>D v) he
  simpa [real_inner_comm] using hh

def rowEquation (A:RadialMatrix n d)(p:RowSample n d)(t:ℝ):Poly n:=
  Fin.cases (gaussianEquation A p.2.1 p.2.2 t) (fun j=>X j-C t) p.1

def rowDegree (p:RowSample n d):ℕ:=if p.1=0 then 2*d else 1

def rowMultiplier (A:RadialMatrix n d)(p:RowSample n d)(t:ℝ)(x:Space n):ℝ:=
  Fin.cases (2*t*‖transformedEval A (x+WithLp.toLp 2 p.2.1)‖^2) (fun _=>1) p.1

lemma rowMultiplier_ne (A:RadialMatrix n d)(hA:IsUnit A)(p:RowSample n d)(t:ℝ)(x:Space n)
    (ht:p.1=0→t≠0):rowMultiplier A p t x≠0:=by
  obtain ⟨tag,z,Z⟩:=p
  revert ht
  refine Fin.cases ?_ (fun j=>?_) tag
  · intro ht
    apply mul_ne_zero
    · exact mul_ne_zero (by norm_num) (ht rfl)
    · exact pow_ne_zero _ (norm_ne_zero_iff.mpr (transformedEval_ne A hA _))
  · intro ht
    exact one_ne_zero

lemma rowEquation_degree (A:RadialMatrix n d)(p:RowSample n d)(t:ℝ):
    (rowEquation A p t).totalDegree≤rowDegree p:=by
  obtain ⟨tag,z,Z⟩:=p
  refine Fin.cases ?_ (fun j=>?_) tag
  · simpa [rowDegree,rowEquation] using gaussianEquation_degree A z Z t
  · simpa [rowDegree,rowEquation] using totalDegree_sub_C_le (X j:Poly n) t

lemma rowEquation_zero (A:RadialMatrix n d)(hA:IsUnit A)(p:RowSample n d)(t:ℝ)(x:Space n)
    (ht:rowComponent A p x=t):
    MvPolynomial.eval x.ofLp (rowEquation A p t)=0:=by
  obtain ⟨tag,z,Z⟩:=p
  revert ht
  refine Fin.cases ?_ (fun j=>?_) tag
  · intro ht
    change gaussianComponent A z Z x=t at ht
    rw [show rowEquation A (0,(z,Z)) t=gaussianEquation A z Z t from rfl,
      gaussianEquation_eval A hA z Z t x.ofLp]
    simpa only [WithLp.toLp_ofLp,ht,sub_self,mul_zero]
  · intro ht
    change x j=t at ht
    simp [rowEquation,ht]

lemma rowEquation_derivative (A:RadialMatrix n d)(hA:IsUnit A)(p:RowSample n d)(t:ℝ)(x:Space n)
    (ht:rowComponent A p x=t):
    HasFDerivAt (fun y:Space n=>MvPolynomial.eval y.ofLp (rowEquation A p t))
      (rowMultiplier A p t x • fderiv ℝ (rowComponent A p) x) x:=by
  obtain ⟨tag,z,Z⟩:=p
  revert ht
  refine Fin.cases ?_ (fun j=>?_) tag
  · intro ht
    change gaussianComponent A z Z x=t at ht
    rw [(rowComponent_hasFDerivAt A hA (0,(z,Z)) x).fderiv]
    exact gaussianEquation_hasFDerivAt A hA z Z t x ht
  · intro ht
    have H:=rowComponent_hasFDerivAt A hA (j.succ,(z,Z)) x
    rw [H.fderiv]
    simpa [rowEquation,rowMultiplier,rowComponent] using H.sub_const t

def combinedPolys (hm:m+k=n)(P:Fin m→Poly n)(A:RadialMatrix n d)
    (p:Fin k→RowSample n d)(t:Space k):Fin n→Poly n:=
  fun i=>Fin.addCases P (fun j=>rowEquation A (p j) (t j)) (i.cast hm.symm)

def combinedDegrees (hm:m+k=n)(P:Fin m→Poly n)(p:Fin k→RowSample n d):Fin n→ℕ:=
  fun i=>Fin.addCases (fun j=>(P j).totalDegree) (fun j=>rowDegree (p j)) (i.cast hm.symm)

lemma combinedPolys_degree (hm:m+k=n)(P:Fin m→Poly n)(A:RadialMatrix n d)
    (p:Fin k→RowSample n d)(t:Space k)(i:Fin n):
    (combinedPolys hm P A p t i).totalDegree≤combinedDegrees hm P p i:=by
  subst n
  refine Fin.addCases ?_ (fun j=>?_) i
  · intro j; simp [combinedPolys,combinedDegrees]
  · simpa [combinedPolys,combinedDegrees] using rowEquation_degree A (p j) (t j)

lemma combinedDegrees_product (hm:m+k=n)(P:Fin m→Poly n)(p:Fin k→RowSample n d):
    (∏i:Fin n,(combinedDegrees hm P p i+1))=
      (∏i:Fin m,((P i).totalDegree+1))*(∏j:Fin k,(rowDegree (p j)+1)):=by
  subst n
  rw [Fin.prod_univ_add]
  simp [combinedDegrees]

lemma combinedPolys_regular_zero (hm:m+k=n)(P:Fin m→Poly n)(A:RadialMatrix n d)(hA:IsUnit A)
    (p:Fin k→RowSample n d)(t:Space k)(x:Space n)
    (hP:polynomialFiberMap P x=0)
    (hU:rowComponentMap A p x=t)
    (hD:((fderiv ℝ (polynomialFiberMap P) x).prod (fderiv ℝ (rowComponentMap A p) x)).IsInvertible)
    (ht:∀i,(p i).1=0→t i≠0):
    x.ofLp∈regularPolynomialZeros (combinedPolys hm P A p t):=by
  let F:=polynomialSystem (combinedPolys hm P A p t)
  have hE:∀i,rowComponent A (p i) x=t i:=fun i=>congrArg (fun y:Space k=>y i) hU
  have hP0:∀i,MvPolynomial.eval x.ofLp (P i)=0:=fun i=>congrArg (fun y:Space m=>y i) hP
  refine ⟨?_,?_⟩
  · ext i
    change MvPolynomial.eval x.ofLp (combinedPolys hm P A p t i)=0
    unfold combinedPolys
    induction (i.cast hm.symm) using Fin.addCases with
    | left j => simpa using hP0 j
    | right j => simpa using rowEquation_zero A hA (p j) (t j) x (hE j)
  · let E:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)
    let D:=fderiv ℝ F x.ofLp ∘L (E:Space n→L[ℝ] Coord n)
    have hF:HasFDerivAt (fun y:Space n=>F y.ofLp) D x:=
      ((polynomialSystem_smooth _).differentiable (by simp)).differentiableAt.hasFDerivAt.comp x E.hasFDerivAt
    have hk:D.ker=⊥:=by
      rw [Submodule.eq_bot_iff]
      intro v hv
      have hDv:D v=0:=hv
      have hDP:(fderiv ℝ (polynomialFiberMap P) x) v=0:=by
        ext j
        let i:Fin n:=(Fin.castAdd k j).cast hm
        have hC:HasFDerivAt (fun y:Space n=>MvPolynomial.eval y.ofLp (P j))
            ((ContinuousLinearMap.proj i) ∘L D) x:=by
          simpa [Function.comp_def,F,polynomialSystem,combinedPolys,i] using (ContinuousLinearMap.proj i).hasFDerivAt.comp x hF
        have hD':HasFDerivAt (fun y:Space n=>MvPolynomial.eval y.ofLp (P j))
            ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin m=>ℝ) j) ∘L
              fderiv ℝ (polynomialFiberMap P) x) x:=
          (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin m=>ℝ) j).hasFDerivAt.comp x
            (((polynomialFiberMap_smooth P).differentiable (by simp)).differentiableAt.hasFDerivAt)
        have hh:=congrArg (fun c:Space n→L[ℝ] ℝ=>c v) (hD'.fderiv.symm.trans hC.fderiv)
        simpa [hDv] using hh
      have hDU:(fderiv ℝ (rowComponentMap A p) x) v=0:=by
        ext j
        let i:Fin n:=(Fin.natAdd m j).cast hm
        have hC:HasFDerivAt (fun y:Space n=>MvPolynomial.eval y.ofLp (rowEquation A (p j) (t j)))
            ((ContinuousLinearMap.proj i) ∘L D) x:=by
          simpa [Function.comp_def,F,polynomialSystem,combinedPolys,i] using (ContinuousLinearMap.proj i).hasFDerivAt.comp x hF
        have hD':HasFDerivAt (rowComponent A (p j))
            ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin k=>ℝ) j) ∘L
              fderiv ℝ (rowComponentMap A p) x) x:=
          (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _:Fin k=>ℝ) j).hasFDerivAt.comp x
            (((rowComponentMap_smooth A hA p).differentiable (by simp)).differentiableAt.hasFDerivAt)
        have hQ:=rowEquation_derivative A hA (p j) (t j) x (hE j)
        rw [hD'.fderiv] at hQ
        have hh:=congrArg (fun c:Space n→L[ℝ] ℝ=>c v) (hQ.fderiv.symm.trans hC.fderiv)
        have hZ:rowMultiplier A (p j) (t j) x * (fderiv ℝ (rowComponentMap A p) x v j)=0:=by
          simpa [hDv] using hh
        exact (mul_eq_zero.mp hZ).resolve_left (rowMultiplier_ne A hA _ _ _ (ht j))
      apply hD.injective
      change (fderiv ℝ (polynomialFiberMap P) x v,fderiv ℝ (rowComponentMap A p) x v)=
        ((fderiv ℝ (polynomialFiberMap P) x).prod (fderiv ℝ (rowComponentMap A p) x)) 0
      simp [hDP,hDU]
    have hr:Module.finrank ℝ (Space n)=Module.finrank ℝ (Coord n):=by simp
    have hsur:D.range=⊤:=LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).mp (LinearMap.ker_eq_bot.mp hk))
    have Hi:D.IsInvertible:=⟨ContinuousLinearEquiv.ofBijective D hk hsur,ContinuousLinearEquiv.coe_ofBijective D hk hsur⟩
    exact (ContinuousLinearMap.isInvertible_comp_equiv (e:=E)).mp Hi

lemma actual_row_preimage_count (hm:m+k=n)(P:Fin m→Poly n)(A:RadialMatrix n d)(hA:IsUnit A)
    (p:Fin k→RowSample n d)(t:Space k)(ht:∀i,(p i).1=0→t i≠0):
    ({x|polynomialFiberMap P x=0 ∧
        ((fderiv ℝ (polynomialFiberMap P) x).prod (fderiv ℝ (rowComponentMap A p) x)).IsInvertible ∧
        rowComponentMap A p x=t}:Set (Space n)).encard≤
      ((∏i:Fin m,((P i).totalDegree+1))*(∏j:Fin k,(rowDegree (p j)+1)):ℕ):=by
  have H:=actual_regularPolynomialZeros_encard (combinedPolys hm P A p t)
    (combinedDegrees hm P p) (combinedPolys_degree hm P A p t)
  rw [combinedDegrees_product] at H
  apply (Set.encard_le_encard_of_injOn (f:=fun x:Space n=>x.ofLp) ?_ ?_).trans H
  · intro x hx
    exact combinedPolys_regular_zero hm P A hA p t x hx.1 hx.2.2 hx.2.1 ht
  · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).injective.injOn

end
end R529
