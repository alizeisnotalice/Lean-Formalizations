module

public import R163.ActualHypersurface
public import R163.ActualWallBudgetCoarse
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.MvPolynomial
public import R163.ActualPolyInduction
public import R163.ActualConeAvoidance
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import R163.ActualTuckerParity
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Topology.Instances.Real.Lemmas

/-! ## R163.ActualPairPartition -/

@[expose] public section

namespace R163.Actual
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable


noncomputable def projectedCrossLabels {k:ℕ} (S U:Set (RealCoords k)) (v:RealCoords k) :
    Set (Set (RealCoords k)×Set (RealCoords k)) :=
  (fun y=>(connectedComponentIn U y,connectedComponentIn U (y-v))) '' (S∩U∩{y|y-v∈U})

/-- The proof's actual partition transfer. The continuous map and open
set U will be the real projection and complement of the partition
polynomial zero locus. Cell balance and real component bounds are genuine
geometric inputs rather than assumed additive energy inequalities. -/
theorem actual_pair_partition_transfer {n k : ℕ}
    (V : Set (RealCoords n)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆V)
    (π : RealCoords n →ₗ[ℝ] RealCoords k)
    (U : Set (RealCoords k)) (B : ℕ) {L K : ℝ}
    (hB : ∀ y, (A.filter (fun x => π x=y)).card≤B)
    (hbalance : ∀ z∈U, (((A.image π).filter (fun y => y∈connectedComponentIn U z)).card:ℝ)≤L)
    (hcross : ∀ t : RealCoords n, t≠0 →
      (projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)).Finite ∧
        ((projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)).ncard:ℝ)≤K) :
    ∃ (W : Finset (RealCoords n)) (I : Finset ℕ) (cell : ℕ→Finset (RealCoords n)),
      W=A.filter (fun x=>π x∉U) ∧ A=W∪I.biUnion cell ∧
      W⊆A ∧ (∀ i∈I,cell i⊆A) ∧ (I:Set ℕ).PairwiseDisjoint cell ∧
      (∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L) ∧
      (∀ t : RealCoords n,t≠0 →
        (((I ×ˢ I).filter (fun p => 0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤K) := by
  classical
  let Y := A.filter (fun x=>π x∈U)
  let J := Y.image (fun x => connectedComponentIn U (π x))
  let I := Finset.range J.card
  let label : ℕ→Set (RealCoords k) := fun i =>
    if hi : i<J.card then (J.equivFin.symm ⟨i,hi⟩).val else ∅
  let cell : ℕ→Finset (RealCoords n) := fun i =>
    A.filter (fun x => π x∈U ∧ connectedComponentIn U (π x)=label i)
  let W := A.filter (fun x=>π x∉U)
  have hlab : ∀ i∈I,label i∈J := by
    intro i hi
    have hh : i<J.card := Finset.mem_range.mp hi
    simp only [label,dif_pos hh]
    exact (J.equivFin.symm ⟨i,hh⟩).property
  have hinj : Set.InjOn label (I:Set ℕ) := by
    intro i hi j hj heq
    have hi' : i<J.card := Finset.mem_range.mp hi
    have hj' : j<J.card := Finset.mem_range.mp hj
    simp only [label,dif_pos hi',dif_pos hj'] at heq
    have hh : J.equivFin.symm ⟨i,hi'⟩=J.equivFin.symm ⟨j,hj'⟩ := Subtype.ext heq
    exact congrArg Fin.val (J.equivFin.symm.injective hh)
  have hcover : A=W∪I.biUnion cell := by
    ext x
    constructor
    · intro hx
      by_cases h : π x∈U
      · apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        have hj : connectedComponentIn U (π x)∈J :=
          Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩,rfl⟩
        let j := J.equivFin ⟨connectedComponentIn U (π x),hj⟩
        refine ⟨j.val,Finset.mem_range.mpr j.isLt,Finset.mem_filter.mpr ⟨hx,h,?_⟩⟩
        simp [label,j]
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hw | hy
      · exact (Finset.mem_filter.mp hw).1
      · obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hy
        exact (Finset.mem_filter.mp hx).1
  have hdisj : (I:Set ℕ).PairwiseDisjoint cell := by
    intro i hi j hj hij
    rw [Function.onFun,Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hinj hi hj ((Finset.mem_filter.mp hxi).2.2.symm.trans (Finset.mem_filter.mp hxj).2.2))
  have hsize : ∀ i∈I,((cell i).card:ℝ)≤(B:ℝ)*L := by
    intro i hi
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (hlab i hi)
    have hxU : π x∈U := (Finset.mem_filter.mp hx).2
    have hsub : (cell i).image π ⊆ (A.image π).filter (fun y=>y∈connectedComponentIn U (π x)) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      have hh := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,hh.1,rfl⟩,?_⟩
      rw [he,←hh.2.2]
      exact mem_connectedComponentIn hh.2.1
    have h1 : ((cell i).card:ℝ) ≤ (B:ℝ)*(((cell i).image π).card:ℝ) := by
      exact_mod_cast card_le_mul_image_card A (cell i) (Finset.filter_subset _ _) π B hB
    have h2 : (((cell i).image π).card:ℝ) ≤
        (((A.image π).filter (fun y=>y∈connectedComponentIn U (π x))).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (hbalance _ hxU)) (by positivity))
  refine ⟨W,I,cell,rfl,hcover,Finset.filter_subset _ _,fun i hi => Finset.filter_subset _ _,hdisj,hsize,?_⟩
  intro t ht
  obtain ⟨hf,hK⟩ := hcross t ht
  let T:=(I ×ˢ I).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)
  let f:=fun p:ℕ×ℕ=>(label p.1,label p.2)
  let S:=projectedCrossLabels (π '' (V∩{x|x-t∈V})) U (π t)
  have hf_in : ∀ p∈T,f p∈S := by
    intro p hp
    obtain ⟨hpI,hpos⟩:=Finset.mem_filter.mp hp
    unfold diffCount at hpos
    obtain ⟨⟨x,y⟩,hxy⟩:=Finset.card_pos.mp hpos
    obtain ⟨hpMem,hxy⟩:=Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hpMem
    obtain ⟨hxA,hxU,hxL⟩:=Finset.mem_filter.mp hx
    obtain ⟨hyA,hyU,hyL⟩:=Finset.mem_filter.mp hy
    have hyx:x-t=y:=by rw [←hxy];abel
    have hπyx:π x-π t=π y:=by rw [←map_sub,hyx]
    refine ⟨π x,⟨⟨?_,hxU⟩,?_⟩,?_⟩
    · refine ⟨x,⟨hA hxA,?_⟩,rfl⟩
      change x-t∈V
      rw [hyx]
      exact hA hyA
    · change π x-π t∈U
      rwa [hπyx]
    · change (connectedComponentIn U (π x),connectedComponentIn U (π x-π t))=_
      rw [hπyx,hxL,hyL]
  have hinj2: Set.InjOn f (T:Set (ℕ×ℕ)) := by
    intro p hp q hq he
    have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hq' := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hinj hp'.1 hq'.1 (congrArg Prod.fst he)) (hinj hp'.2 hq'.2 (congrArg Prod.snd he))
  have hh:T.card≤hf.toFinset.card := Finset.card_le_card_of_injOn f (fun p hp=>hf.mem_toFinset.mpr (hf_in p hp)) hinj2
  rw [←Set.ncard_eq_toFinset_card _ hf] at hh
  exact (by exact_mod_cast hh: (T.card:ℝ)≤(S.ncard:ℝ)).trans hK

end R163.Actual

end

/-! ## R163.ActualCriticalPoints -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem pderiv_totalDegree_le {K:Type*} [Field K] {n:ℕ}
    (P:MvPolynomial (Fin n) K) (i:Fin n) :
    (pderiv i P).totalDegree≤P.totalDegree := by
  conv_lhs => rw [←P.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pderiv_monomial]
  apply (totalDegree_monomial_le _ _).trans
  have h:=le_totalDegree hm
  -- The sum of the truncated exponents is no greater than the old sum.
  have hm' : (m - (Finsupp.single i 1 : Fin n →₀ ℕ)).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Finsupp.sum_fintype _ _ (fun _=>rfl)]
    exact Finset.sum_le_sum (fun j _=>by change m j - (Finsupp.single i 1 : Fin n →₀ ℕ) j ≤ m j; exact Nat.sub_le _ _)
  exact hm'.trans h

theorem eval_line_derivative {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) (i:Fin n) :
    HasDerivAt (fun t:ℝ=>MvPolynomial.eval (x+t • (Pi.single i (1:ℝ):RealCoords n)) P)
      (MvPolynomial.eval x (pderiv i P)) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const (x:=0) c)
  | add p q hp hq => simpa only [map_add,Pi.add_apply] using hp.fun_add hq
  | mul_X p j hp =>
    have hcoord : HasDerivAt (fun t:ℝ=>(x+t • (Pi.single i (1:ℝ):RealCoords n)) j) ((Pi.single i (1:ℝ):RealCoords n) j) 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,one_mul,id_eq] using
        (hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i (1:ℝ):RealCoords n) j) |>.const_add (x j)
    convert hp.mul hcoord using 1
    · ext t
      simp
    · simp only [pderiv_mul,pderiv_X,map_add,map_mul,MvPolynomial.eval_X,zero_smul,add_zero]
      have h: MvPolynomial.eval x (Pi.single (M:=fun _=>MvPolynomial (Fin n) ℝ) i 1 j)=(Pi.single i (1:ℝ):RealCoords n) j := by
        by_cases hij:j=i <;> simp [Pi.single_apply,hij,eq_comm]
      rw [h]

theorem localMax_P_partial_zero {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n)
    (h:IsLocalMax (fun y=>MvPolynomial.eval y P) x) (i:Fin n) : MvPolynomial.eval x (pderiv i P)=0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ (eval_line_derivative P x i)
  have hc:Continuous (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)):=continuous_const.add (continuous_id.smul continuous_const)
  have ht: (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) 0=x:=by simp
  have hc' : Tendsto (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) (𝓝 0) (𝓝 x) := by
    have hct:=hc.continuousAt (x:=0)
    change Tendsto _ (𝓝 (0:ℝ)) (𝓝 ((fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) 0)) at hct
    rw [ht] at hct
    exact hct
  have h' := hc'.eventually h
  change ∀ᶠ t in 𝓝 (0:ℝ), MvPolynomial.eval (x+t • (Pi.single i (1:ℝ):RealCoords n)) P ≤ MvPolynomial.eval (x+0 • (Pi.single i (1:ℝ):RealCoords n)) P
  simpa only [zero_smul,add_zero] using h'

theorem eval_growth {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) :
    |MvPolynomial.eval x P|≤(∑ m∈P.support,|P.coeff m|) * max 1 ‖x‖ ^ P.totalDegree := by
  conv_lhs => rw [←P.support_sum_monomial_coeff,map_sum]
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [MvPolynomial.eval_monomial,abs_mul, Finsupp.prod_fintype]
  rw [Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ j:Fin n,max 1 ‖x‖ ^ m j := by
      apply Finset.prod_le_prod₀ (fun _ _=>abs_nonneg _)
      intro j _
      rw [abs_pow]
      have hh : |x j| ≤ max 1 ‖x‖ := by
        simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm x j).trans (le_max_right (1:ℝ) ‖x‖))
      exact pow_le_pow_left₀ (abs_nonneg _) hh _
    _ = max 1 ‖x‖ ^ (∑ j:Fin n,m j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (le_max_left _ _)
      have he : m.sum (fun _ e=>e)=∑ j:Fin n,m j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
      rw [←he]
      exact le_totalDegree hm
  exact fun _=>pow_zero _

end
end R163.Actual

end

/-! ## R163.ActualComplementComponents -/

@[expose] public section

/-! True connected components bound for complements of actual real
polynomial zero sets. The coercive perturbation gives a finite power system
of critical points with an elementary dimension bound. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def polynomialComplement {n:ℕ} (P:MvPolynomial (Fin n) ℝ) : Set (RealCoords n) :=
    {x|MvPolynomial.eval x P≠0}

theorem polynomialComplement_open {n:ℕ} (P:MvPolynomial (Fin n) ℝ) : IsOpen (polynomialComplement P) :=
  isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const

theorem closure_component_inter_open {X:Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U:Set X} (hU:IsOpen U) {x y:X} (hy:y∈U) (h:y∈closure (connectedComponentIn U x)) :
    y∈connectedComponentIn U x := by
  have hcy:IsOpen (connectedComponentIn U y):=hU.connectedComponentIn
  obtain ⟨z,hzy,hzx⟩:=mem_closure_iff.mp h (connectedComponentIn U y) hcy (mem_connectedComponentIn hy)
  rw [connectedComponentIn_eq hzx,←connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hy

/-- A positive superlevel of a coercive receiver contains an interior
local maximum in every component that it meets. -/
theorem component_positive_local_max {n:ℕ}
    (U:Set (RealCoords n)) (hU:IsOpen U)
    (f:RealCoords n→ℝ) (hf:Continuous f)
    (hpos:∀ x,0<f x→x∈U) (hcoerc:∃ R:ℝ,∀ x,R<‖x‖→f x≤0)
    {x:RealCoords n} (hx:0<f x) :
    ∃ y∈connectedComponentIn U x,0<f y ∧ IsLocalMax f y := by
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
  have hK:IsCompact (H∩closure C):=hH.inter_right isClosed_closure
  have hxK:x∈H∩closure C:=⟨(show f x≤f x from le_rfl),subset_closure (mem_connectedComponentIn (hpos x hx))⟩
  obtain ⟨y,hy,hymax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ hf.continuousOn
  have hfy:0<f y:=hx.trans_le hy.1
  have hyC:y∈C:=closure_component_inter_open hU (hpos y hfy) hy.2
  refine ⟨y,hyC,hfy,?_⟩
  apply IsMaxOn.isLocalMax (s:=C) _ ((hU.connectedComponentIn (x:=x)).mem_nhds hyC)
  intro z hz
  by_cases h:f x≤f z
  · exact hymax ⟨h,subset_closure hz⟩
  · exact (le_of_lt (lt_of_not_ge h)).trans hy.1

def coercivePoly {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (ε:ℝ) : MvPolynomial (Fin n) ℝ :=
  P^2 - MvPolynomial.C ε * (1 + ∑ i:Fin n,MvPolynomial.X i^(2*P.totalDegree+2))

theorem coercivePoly_eval {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (ε:ℝ) (x:RealCoords n) :
    MvPolynomial.eval x (coercivePoly P ε)=
      (MvPolynomial.eval x P)^2 - ε*(1+∑ i:Fin n,x i^(2*P.totalDegree+2)) := by
  simp [coercivePoly]

theorem even_sum_nonneg {n:ℕ} (x:RealCoords n) (D:ℕ) :
    0≤∑ i:Fin n,x i^(2*D+2) := by
  apply Finset.sum_nonneg
  intro i _
  rw [show 2*D+2=(D+1)*2 by ring,pow_mul]
  exact sq_nonneg _

theorem coercivePoly_pos_subset {n:ℕ} (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) (x:RealCoords n) (hx:0<MvPolynomial.eval x (coercivePoly P ε)) :
    x∈polynomialComplement P := by
  intro hn
  rw [coercivePoly_eval,hn,zero_pow (by decide:2≠0),zero_sub] at hx
  have h:=even_sum_nonneg x P.totalDegree
  have hh:0≤ε*(1+∑ i:Fin n,x i^(2*P.totalDegree+2)):=mul_nonneg hε.le (by linarith)
  linarith

theorem coercivePoly_coercive {n:ℕ} [Nonempty (Fin n)] (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) :
    ∃ R:ℝ,∀ x:RealCoords n,R<‖x‖→MvPolynomial.eval x (coercivePoly P ε)≤0 := by
  let C:=∑ m∈P.support,|P.coeff m|
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let D:=P.totalDegree
  refine ⟨1+C^2/ε,?_⟩
  intro x hx
  have h1:1<‖x‖:=lt_of_le_of_lt (by have h:=div_nonneg (sq_nonneg C) hε.le; linarith) hx
  have hn:0<‖x‖:=by linarith
  have he0:=eval_growth P x
  rw [max_eq_right h1.le] at he0
  have he1:(MvPolynomial.eval x P)^2≤C^2*‖x‖^(2*D):=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) he0 2
    change |MvPolynomial.eval x P|^2≤(C*‖x‖^D)^2 at h
    rwa [sq_abs,mul_pow,←pow_mul,mul_comm D 2] at h
  obtain ⟨i,hi,hm⟩:=Finset.exists_mem_eq_sup (Finset.univ:Finset (Fin n)) Finset.univ_nonempty (fun j=>‖x j‖₊)
  have heq:‖x‖=|x i|:=by
    rw [Pi.norm_def,hm]
    exact Real.norm_eq_abs _
  have he2:‖x‖^(2*D+2)≤∑ j:Fin n,x j^(2*D+2):=by
    have h:=Finset.single_le_sum (f:=fun j:Fin n=>x j^(2*D+2)) (fun j _=>by change 0≤x j^(2*D+2); rw [show 2*D+2=(D+1)*2 by ring,pow_mul];exact sq_nonneg _) (Finset.mem_univ i)
    have heven : |x i|^(2*D+2)=x i^(2*D+2) := by
      rw [show 2*D+2=(D+1)*2 by ring,pow_mul,pow_mul,←abs_pow,sq_abs]
    rw [heq,heven]
    exact h
  have hratio:C^2≤ε*‖x‖^2:=by
    have hh:C^2/ε<‖x‖:=by linarith
    have hh':C^2<‖x‖*ε:=(div_lt_iff₀ hε).mp hh
    nlinarith [mul_nonneg hε.le (mul_nonneg hn.le (sub_nonneg.mpr h1.le))]
  have hfinal:C^2*‖x‖^(2*D)≤ε*(∑ j:Fin n,x j^(2*D+2)):=by
    calc
      _≤ε*‖x‖^2*‖x‖^(2*D):=mul_le_mul_of_nonneg_right hratio (pow_nonneg hn.le _)
      _=ε*‖x‖^(2*D+2):=by rw [mul_assoc,←pow_add,add_comm 2]
      _≤_:=mul_le_mul_of_nonneg_left he2 hε.le
  rw [coercivePoly_eval]
  change (MvPolynomial.eval x P)^2-ε*(1+∑ j:Fin n,x j^(2*D+2))≤0
  linarith [he1.trans hfinal]


theorem coercive_critical_receiver {n:ℕ} (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) :
    ∃ Q:Fin n → CoordRing n,(∀ i,(Q i).totalDegree<2*P.totalDegree+1) ∧
      ∀ x:RealCoords n,IsLocalMax (fun y=>MvPolynomial.eval y (coercivePoly P ε)) x→
        ∀ i,(realEmbed x i)^(2*P.totalDegree+1)=MvPolynomial.eval (realEmbed x) (Q i) := by
  let D:=P.totalDegree
  let K:=2*D+2
  let A:ℝ:=ε*K
  have hA:0<A:=mul_pos hε (by dsimp [K]; positivity)
  let Q':Fin n→MvPolynomial (Fin n) ℝ:=fun i=>MvPolynomial.C A⁻¹ * pderiv i (P^2)
  let Q:Fin n → CoordRing n:=fun i=>MvPolynomial.map Complex.ofRealHom (Q' i)
  refine ⟨Q,?_,?_⟩
  · intro i
    have h1 : (Q i).totalDegree≤(Q' i).totalDegree:=Finset.sup_mono (support_map_subset _ _)
    have h2 : (Q' i).totalDegree≤(pderiv i (P^2)).totalDegree:=(totalDegree_mul _ _).trans (by simp)
    have h3 := (pderiv_totalDegree_le (P^2) i).trans (totalDegree_pow P 2)
    change (pderiv i (P^2)).totalDegree≤2*D at h3
    omega
  · intro x hx i
    have h:=localMax_P_partial_zero (coercivePoly P ε) x hx i
    have hpow : pderiv i (∑ j:Fin n,(MvPolynomial.X j:MvPolynomial (Fin n) ℝ)^K)=
        (K:MvPolynomial (Fin n) ℝ)*MvPolynomial.X i^(K-1) := by
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · rw [pderiv_pow,pderiv_X_self,mul_one]
      · intro j hj hji
        rw [pderiv_pow,pderiv_X_of_ne hji,mul_zero]
      · simp
    change MvPolynomial.eval x (pderiv i (P^2-MvPolynomial.C ε*(1+∑ j:Fin n,MvPolynomial.X j^K)))=0 at h
    simp only [map_sub,pderiv_C_mul,map_add,pderiv_one,zero_add,hpow] at h
    simp only [map_sub,map_mul,MvPolynomial.eval_C,map_natCast,map_pow,MvPolynomial.eval_X] at h
    have hreal : x i^(2*D+1)=MvPolynomial.eval x (Q' i) := by
      simp only [Q',map_mul,MvPolynomial.eval_C]
      have he:K-1=2*D+1:=by dsimp [K]
      rw [he] at h
      apply (eq_inv_mul_iff_mul_eq₀ hA.ne').mpr
      dsimp only [A]
      linarith only [h]
    change (Complex.ofReal (x i))^(2*D+1)=MvPolynomial.eval (realEmbed x) (Q i)
    rw [←Complex.ofReal_pow]
    rw [hreal]
    rw [show Q i=MvPolynomial.map Complex.ofRealHom (Q' i) from rfl,MvPolynomial.eval_map]
    have h:=MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x (Q' i)
    change Complex.ofReal (MvPolynomial.eval x (Q' i))=MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed x) (Q' i) at h
    simpa only [RingHom.comp_id] using h

theorem finite_component_families_bound {n:ℕ} [Nonempty (Fin n)]
    (P:MvPolynomial (Fin n) ℝ) (T:Finset (Set (RealCoords n)))
    (hT:∀ C∈T,C∈componentsOf (polynomialComplement P)) :
    T.card≤(2*P.totalDegree+1)^n := by
  classical
  by_cases he:T.Nonempty
  · let U:=polynomialComplement P
    have hU:IsOpen U:=polynomialComplement_open P
    have hchoose : ∀ C:T,∃ x∈U,connectedComponentIn U x=C.val := by
      intro C
      exact hT C.val C.property
    choose x hx hxC using hchoose
    let D:=P.totalDegree
    let A:RealCoords n→ℝ:=fun z=>1+∑ i:Fin n,z i^(2*D+2)
    have hA:∀ z,0<A z := fun z=>by
      dsimp [A]
      linarith [even_sum_nonneg z D]
    let ratio:T→ℝ:=fun C=>(MvPolynomial.eval (x C) P)^2/A (x C)
    have hratio:∀ C,0<ratio C:=by
      intro C
      apply div_pos _ (hA _)
      exact sq_pos_of_ne_zero (hx C)
    haveI : Nonempty T:=⟨⟨he.choose,he.choose_spec⟩⟩
    obtain ⟨C0,h0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) ratio Finset.univ_nonempty
    let ε:=ratio C0/2
    have hε:0<ε:=half_pos (hratio _)
    have heval:∀ C,0<MvPolynomial.eval (x C) (coercivePoly P ε):=by
      intro C
      rw [coercivePoly_eval]
      have hh:ε<ratio C:=(half_lt_self (hratio _)).trans_le (hmin C (Finset.mem_univ C))
      have hh':ε*A (x C)<(MvPolynomial.eval (x C) P)^2:=(lt_div_iff₀ (hA _)).mp hh
      exact sub_pos.mpr hh'
    obtain ⟨Q,hQ,hcrit⟩:=coercive_critical_receiver P hε
    have hmax:∀ C:T,∃ y∈connectedComponentIn U (x C),0<MvPolynomial.eval y (coercivePoly P ε) ∧
        IsLocalMax (fun z=>MvPolynomial.eval z (coercivePoly P ε)) y:=fun C=>
      component_positive_local_max U hU _ (MvPolynomial.continuous_eval _)
        (coercivePoly_pos_subset P hε) (coercivePoly_coercive P hε) (heval C)
    choose y hy hypos hym using fun C=>hmax C
    let z:T → ComplexCoords n:=fun C=>realEmbed (y C)
    have hz:Function.Injective z:=by
      intro C C' hzz
      have heq:=realEmbed_injective hzz
      apply Subtype.ext
      rw [←hxC C,←hxC C',connectedComponentIn_eq (hy C),connectedComponentIn_eq (hy C'),heq]
    let Z:Finset (ComplexCoords n):=Finset.univ.image z
    have hZ:Z.card≤(2*D+1)^n:=power_system_finite_bound (by omega) Q hQ Z (by
      intro w hw i
      obtain ⟨C,_,rfl⟩:=Finset.mem_image.mp hw
      exact hcrit (y C) (hym C) i)
    rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_coe] at hZ
    exact hZ
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_complement_component_bound {n:ℕ} (P:MvPolynomial (Fin n) ℝ) :
    (componentsOf (polynomialComplement P)).Finite ∧
      (componentsOf (polynomialComplement P)).ncard≤(2*P.totalDegree+1)^n := by
  classical
  cases n with
  | zero =>
    let U:=polynomialComplement P
    have hsub:componentsOf U⊆{U}:=by
      rintro C ⟨x,hx,rfl⟩
      exact mem_singleton_iff.mpr ((Set.Subsingleton.isPreconnected ((Set.subsingleton_of_subsingleton : U.Subsingleton))).connectedComponentIn hx)
    have hfin: (componentsOf U).Finite:=(finite_singleton U).subset hsub
    exact ⟨hfin,by simpa using Set.ncard_le_ncard hsub (finite_singleton U)⟩
  | succ n =>
    let C:=componentsOf (polynomialComplement P)
    haveI : Nonempty (Fin (n+1)):=⟨0⟩
    have hfin:C.Finite:=by
      by_contra hn
      have hn' : C.Infinite := hn
      obtain ⟨T,hTC,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq hn' ((2*P.totalDegree+1)^(n+1)+1)
      have H:=finite_component_families_bound P hTf.toFinset (fun x hx=>hTC (hTf.mem_toFinset.mp hx))
      rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at H
      omega
    exact ⟨hfin,by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact finite_component_families_bound P hfin.toFinset (fun x hx=>hfin.mem_toFinset.mp hx)⟩

end
end R163.Actual

end

/-! ## R163.ActualFinalPartition -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

/-- All crossing assumptions reduced to a single genuine real hypersurface
label-pair cardinal estimate, no Barone–Basu general component theorem. -/
def RealHypersurfaceCrossing : Prop :=
    ∀ (n:ℕ) (F q:MvPolynomial (Fin (n+1)) ℝ),F≠0→∀ (v:RealCoords (n+1)) (D:ℕ),1≤D→q.totalDegree≤D→
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n

def crossingPower (n:ℕ):ℕ:=2^n*(2*n+1)

def crossingConstant (n:ℕ):ℝ:=(4*132^n:ℕ)

def finalPartitionConstant (n:ℕ):ℝ:=max (partitionConstant n) (crossingConstant n)

theorem finalPartitionConstant_pos (n:ℕ):0<finalPartitionConstant n:=(partitionConstant_pos n).trans_le (le_max_left _ _)

theorem actual_irred_dimension_le_ambient {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):k≤n := by
  have h:=actual_dimension_mono (show V⊆univ from subset_univ _)
  rw [hd] at h
  change (k:WithBot ℕ∞)≤ringKrullDim (CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n))) at h
  rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim] at h
  exact_mod_cast h

theorem crossing_numeric_bound {n k B D E:ℕ} (hk:k≤n) (hB:1≤B) (hE:E≤2*B^(2^n)) :
    (2*E)*(33*E^2*D)^k≤(4*132^n)*B^(crossingPower n)*D^k := by
  let H:ℕ:=2^n
  have h0:B^H≥1:=Nat.one_le_pow _ _ (by omega)
  have h1:E≤2*B^H:=hE
  calc
    _≤(2*(2*B^H))*(33*(2*B^H)^2*D)^k := by gcongr
    _=4*132^k*B^(H*(2*k+1))*D^k := by
      rw [show 33*(2*B^H)^2*D=132*((B^H)^2)*D by ring,
        mul_pow,mul_pow,←pow_mul,←pow_mul, mul_add,pow_add]
      ring
    _≤(4*132^n)*B^(H*(2*n+1))*D^k := by
      have hkk: H*(2*k+1)≤H*(2*n+1):=Nat.mul_le_mul_left _ (by omega)
      gcongr <;> norm_num <;> assumption
    _=_:=rfl

theorem actual_common_irred_projection {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:IrredBudget k B V) :
    ∃ (M:Fin k→RealCoords n)
      (g:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V)),
      Function.Injective g ∧ g.IsIntegral ∧
      (∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹' {y}).Finite ∧
        (V∩(complexMatrixProjection M)⁻¹' {y}).ncard≤B) ∧
      (∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n)) := by
  obtain ⟨m,P,hPV,hP⟩:=actual_lowDegreeEquationBridge n _ _ _ hV
  have hPVe:systemZeros P=V:=hPV.symm
  have hcover:PureSystemCover (d:=k) P (fun _ : Fin 1=>V):=⟨by rw [hPVe,Set.iUnion_const],fun _=>⟨hV.1,hV.2.1⟩⟩
  have hkn:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨M,hM,hfib,hQ⟩:=common_pure_normalization n k m 1 B hkn (by decide) hV.2.2.1 P hP _ hcover
  obtain ⟨g,hgi,hgin,hg⟩:=hM 0
  refine ⟨M,g,hgi,hgin,hg,?_,?_⟩
  · intro y
    have hf: (V∩(complexMatrixProjection M)⁻¹' {y}).Finite:=by rw [←hPVe];exact (hfib y).1
    exact ⟨hf,hV.2.2.2 _ y hf⟩
  · intro m Q hQd hsub
    exact hQ m Q hQd (hPVe.symm ▸ hsub)

theorem actual_projected_intersection_equation {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:IrredBudget k B V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (M:Fin k→RealCoords n)
    (hMQ:∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n))
    (t:RealCoords n) (ht:t≠0) :
    ∃ F:MvPolynomial (Fin k) ℝ,F≠0 ∧ F.totalDegree≤2*B^(2^n) ∧
      {x|MvPolynomial.eval x F=0}=realPart ((complexMatrixProjection M) '' (V∩translated V (realEmbed t))) := by
  obtain ⟨m,P,hPV,hP⟩:=actual_lowDegreeEquationBridge n _ _ _ hV
  let Q:Fin (m+m) → CoordRing n:=Fin.addCases P (fun i=>translatePoly (realEmbed t) (P i))
  have hQ:∀ i,(Q i).totalDegree≤B:=by
    intro i
    refine Fin.addCases (fun j=>by simpa [Q] using hP j) (fun j=>?_) i
    simpa only [Q,Fin.addCases_right] using (translatePoly_degree _ _).trans (hP j)
  have he:systemZeros Q=V∩translated V (realEmbed t):=by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔(x∈V∧x-realEmbed t∈V)
    rw [hPV]
    constructor
    · intro h
      exact ⟨fun i=>by simpa [Q] using h (Fin.castAdd m i),fun i=>by simpa only [Q,Fin.addCases_right,translatePoly_eval] using h (Fin.natAdd m i)⟩
    · rintro ⟨h1,h2⟩ i
      refine Fin.addCases (fun j=>by simpa [Q] using h1 j) (fun j=>?_) i
      simpa only [Q,Fin.addCases_right,translatePoly_eval] using h2 j
  obtain ⟨s,R,hR,hRd⟩:=hMQ _ Q hQ (he.symm ▸ inter_subset_left)
  rw [he] at hR
  let F:=sumSquaresEquation R
  have hF:{x|MvPolynomial.eval x F=0}=realPart ((complexMatrixProjection M) '' (V∩translated V (realEmbed t))) := by
    ext x
    change MvPolynomial.eval x F=0↔realEmbed x∈((complexMatrixProjection M) '' (V∩translated V (realEmbed t)))
    rw [show F=sumSquaresEquation R from rfl,sumSquaresEquation_zero_iff,hR]
    rfl
  have hdim:=translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hdim
  obtain ⟨p,hpn,hpzero⟩:=actual_image_polynomial_of_dim_lt (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _)) (dim_lt_nat_of_add_one_le hdim) (complexMatrixProjection M)
  have hFn:F≠0:=by
    intro h0
    apply hpn
    apply complexPoly_eq_zero_of_real_eval
    intro x
    have hx:x∈{x|MvPolynomial.eval x F=0}:=by simp [h0]
    rw [hF] at hx
    obtain ⟨y,hy,hyx⟩:=hx
    rw [←hyx]
    exact hpzero y hy
  exact ⟨F,hFn,sumSquaresEquation_degree _ hRd,hF⟩

theorem actual_projected_cross_bound {n k B D:ℕ} (H:RealHypersurfaceCrossing)
    {V:Set (ComplexCoords n)} (hV:IrredBudget k B V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)) (hk:2≤k) (hD:1≤D)
    (M:Fin k→RealCoords n)
    (hMQ:∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n))
    (q:MvPolynomial (Fin k) ℝ) (hq:q.totalDegree≤D) (t:RealCoords n) (ht:t≠0) :
    let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (realMatrixProjection M t)
    S.Finite ∧ (S.ncard:ℝ)≤finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^(k-1) := by
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  have hkn:j+1≤n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨F,hFn,hFd,hF⟩:=actual_projected_intersection_equation hV hp hl M hMQ t ht
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
  have hST:S⊆T := by
    apply image_mono
    intro x hx
    refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
    obtain ⟨y,hy,rfl⟩:=hx.1.1
    rw [hF]
    refine ⟨realEmbed y,⟨hy.1,?_⟩,matrixProjection_real_compatible M y⟩
    change realEmbed y-realEmbed t∈V
    rw [←realEmbed_sub]
    exact hy.2
  obtain ⟨hTf,hTc⟩:=H j F q hFn (π t) D hD hq
  have hnum:=crossing_numeric_bound (D:=D) (show j≤n from by omega) hV.2.2.1 hFd
  refine ⟨hTf.subset hST,?_⟩
  have hcard: (S.ncard:ℝ)≤crossingConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^j := by
    have hh: S.ncard≤(4*132^n)*B^(crossingPower n)*D^j:= (ncard_le_ncard hST hTf).trans (hTc.trans hnum)
    unfold crossingConstant
    exact_mod_cast hh
  calc _≤_ := hcard
    _≤_ := by simp only [Nat.add_sub_cancel];gcongr;exact le_max_right _ _

end
end R163.Actual

end

/-! ## R163.ActualRootLabels -/

@[expose] public section

/-! Root labels can be transported without globally choosing or ordering
the roots. Local sign changes give persistence, compactness of roots gives
the reverse inclusion. Hence the finite set of labels is locally constant. -/
namespace R163.Actual
open Set Filter
open scoped Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

def rootLabels {X A:Type*} (F:X×ℝ → ℝ) (L:X×ℝ → A) (z:X) : Set A :=
    (fun t:ℝ=>L (z,t)) '' {t:ℝ|F (z,t)=0}

theorem generic_root_labels_locally_constant {X A:Type*} [TopologicalSpace X]
    (F:X×ℝ → ℝ) (hF:Continuous F) (L:X×ℝ → A)
    (hfinite:∀ z,({t:ℝ|F (z,t)=0}:Set ℝ).Finite)
    (hbound:∀ z,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,F (w,t)=0→t∈Icc (-R) R)
    (hbracket:∀ z t,F (z,t)=0→∀ ε>0,∃ a b,
      t-ε<a ∧ a<b ∧ b<t+ε ∧ ((F (z,a)<0 ∧ 0<F (z,b))∨(F (z,b)<0 ∧ 0<F (z,a))))
    (hlabel:∀ z t,F (z,t)=0→∀ᶠ p in 𝓝 (z,t),L p=L (z,t)) :
    IsLocallyConstant (rootLabels F L) := by
  classical
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hlo:∀ᶠ w in 𝓝 z,rootLabels F L z⊆rootLabels F L w := by
    have h : ∀ᶠ w in 𝓝 z, ∀ t ∈ ({t:ℝ|F (z,t)=0}:Set ℝ), L (z,t)∈rootLabels F L w := (hfinite z).eventually_all.mpr ?_
    · filter_upwards [h] with w hw
      rintro v ⟨t,ht,rfl⟩
      exact hw t ht
    · intro t ht
      change F (z,t)=0 at ht
      obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (hlabel z t ht)
      obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hV
      obtain ⟨a,b,ha,hab,hb,hsigns⟩:=hbracket z t ht ε hε
      have hsub:Icc a b⊆V:=by
        intro x hx
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hca:Continuous (fun w=>F (w,a)):=hF.comp (continuous_id.prodMk continuous_const)
      have hcb:Continuous (fun w=>F (w,b)):=hF.comp (continuous_id.prodMk continuous_const)
      have he:∀ᶠ w in 𝓝 z,(F (w,a)<0∧0<F (w,b))∨(F (w,b)<0∧0<F (w,a)) := by
        rcases hsigns with h|h
        · filter_upwards [hca.continuousAt.eventually_lt continuousAt_const h.1,continuousAt_const.eventually_lt hcb.continuousAt h.2] with w h1 h2
          exact Or.inl ⟨h1,h2⟩
        · filter_upwards [hcb.continuousAt.eventually_lt continuousAt_const h.1,continuousAt_const.eventually_lt hca.continuousAt h.2] with w h1 h2
          exact Or.inr ⟨h1,h2⟩
      filter_upwards [hU,he] with w hw hw'
      have hcont:Continuous (fun t:ℝ=>F (w,t)):=hF.comp (continuous_const.prodMk continuous_id)
      have hzero:∃ x∈Icc a b,F (w,x)=0 := by
        rcases hw' with H|H
        · exact intermediate_value_Icc hab.le hcont.continuousOn ⟨H.1.le,H.2.le⟩
        · exact intermediate_value_Icc' hab.le hcont.continuousOn ⟨H.1.le,H.2.le⟩
      obtain ⟨x,hx,hFx⟩:=hzero
      have hp:(w,x)∈U×ˢ V:=⟨hw,hsub hx⟩
      exact ⟨x,hFx,hUV hp⟩
  have hup:∀ᶠ w in 𝓝 z,rootLabels F L w⊆rootLabels F L z := by
    obtain ⟨R,hR⟩:=hbound z
    let N:={p:X×ℝ|F p≠0∨L p∈rootLabels F L z}
    have hN:({z}:Set X)×ˢ Icc (-R) R⊆interior N := by
      rintro ⟨w,t⟩ ⟨hw,_⟩
      have he:w=z:=hw
      subst w
      rw [mem_interior_iff_mem_nhds]
      by_cases he:F (z,t)=0
      · have h := hlabel z t he
        filter_upwards [h] with p hp
        exact Or.inr (hp.symm ▸ (show L (z,t)∈rootLabels F L z from ⟨t,he,rfl⟩))
      · have h:=isOpen_ne_fun hF (continuous_const (y:=(0:ℝ)))
        exact Filter.mem_of_superset (h.mem_nhds he) (fun p hp=>Or.inl hp)
    obtain ⟨U,V,hU,hV,hz,hI,hUV⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hN
    filter_upwards [hU.mem_nhds (hz (mem_singleton z)),hR] with w hw hwR
    rintro a ⟨t,ht,rfl⟩
    have hp:(w,t)∈U×ˢ V:=⟨hw,hI (hwR t ht)⟩
    have he:=interior_subset (hUV hp)
    exact he.resolve_left (not_not.mpr ht)
  filter_upwards [hlo,hup] with w hw hw'
  exact Subset.antisymm hw' hw

theorem simple_root_bracket (p:Polynomial ℝ) {t:ℝ} (ht:p.eval t=0)
    (hd:p.derivative.eval t≠0) {ε:ℝ} (hε:0<ε) :
    ∃ a b,t-ε<a ∧ a<b ∧ b<t+ε ∧
      ((p.eval a<0∧0<p.eval b)∨(p.eval b<0∧0<p.eval a)) := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have hcont:Continuous (fun x:ℝ=>p.derivative.eval x):=p.derivative.continuous
    have hN:=isOpen_lt hcont (continuous_const (y:=(0:ℝ)))
    obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hN.mem_nhds hn)
    let s:=min δ ε/2
    have hs:0<s:=half_pos (lt_min hδ hε)
    have hsδ:s<δ:=by dsimp [s];linarith [min_le_left δ ε]
    have hsε:s<ε:=by dsimp [s];linarith [min_le_right δ ε]
    have hmono:StrictAntiOn (fun x=>p.eval x) (Icc (t-s) (t+s)):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuous.continuousOn
      intro x hx
      rw [p.deriv]
      apply hball
      have hx':x∈Icc (t-s) (t+s):=interior_subset hx
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    have h1:=hmono (left_mem_Icc.mpr (by linarith)) (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (show t-s<t from by linarith)
    have h2:=hmono (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (right_mem_Icc.mpr (by linarith)) (show t<t+s from by linarith)
    dsimp only at h1 h2
    rw [ht] at h1 h2
    exact ⟨t-s,t+s,by linarith,by linarith,by linarith,Or.inr ⟨h2,h1⟩⟩
  · have hcont:Continuous (fun x:ℝ=>p.derivative.eval x):=p.derivative.continuous
    have hN:=isOpen_lt (continuous_const (y:=(0:ℝ))) hcont
    obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hN.mem_nhds hp)
    let s:=min δ ε/2
    have hs:0<s:=half_pos (lt_min hδ hε)
    have hsδ:s<δ:=by dsimp [s];linarith [min_le_left δ ε]
    have hsε:s<ε:=by dsimp [s];linarith [min_le_right δ ε]
    have hmono:StrictMonoOn (fun x=>p.eval x) (Icc (t-s) (t+s)):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuous.continuousOn
      intro x hx
      rw [p.deriv]
      apply hball
      have hx':x∈Icc (t-s) (t+s):=interior_subset hx
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    have h1:=hmono (left_mem_Icc.mpr (by linarith)) (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (show t-s<t from by linarith)
    have h2:=hmono (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (right_mem_Icc.mpr (by linarith)) (show t<t+s from by linarith)
    dsimp only at h1 h2
    rw [ht] at h1 h2
    exact ⟨t-s,t+s,by linarith,by linarith,by linarith,Or.inl ⟨h1,h2⟩⟩

end
end R163.Actual

end

/-! ## R163.ActualRealLineParam -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

def realLineParam {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (t:ℝ) : RealCoords (n+1) :=
    Fin.cons (c 0*t) (fun i=>z i+c i.succ*t)

def realLineBase {n:ℕ} (c:RealCoords (n+1)) (x:RealCoords (n+1)) : RealCoords n :=
    fun i=>x i.succ-c i.succ/c 0*x 0

theorem realLineParam_reconstruct {n:ℕ} (c:RealCoords (n+1)) (hc:c 0≠0)
    (x:RealCoords (n+1)) :
    realLineParam c (realLineBase c x) (x 0/c 0)=x := by
  funext i
  cases i using Fin.cases
  · simp [realLineParam]; field_simp [hc]
  · simp [realLineParam,realLineBase];ring

theorem realLineParam_continuous {n:ℕ} (c:RealCoords (n+1)) :
    Continuous (fun w:RealCoords n×ℝ=>realLineParam c w.1 w.2) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · simpa [realLineParam,Pi.mul_apply] using continuous_const.fun_mul (continuous_snd (X:=RealCoords n) (Y:=ℝ))
  · simpa [realLineParam,Pi.add_apply,Pi.mul_apply,Function.comp_apply] using ((continuous_apply _).comp continuous_fst).fun_add (continuous_const.fun_mul (continuous_snd (X:=RealCoords n) (Y:=ℝ)))

end
end R163.Actual

end

/-! ## R163.ActualRealLinePoly -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 500000

def realLinePoly {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C
    (Fin.cons (Polynomial.C (c 0)*Polynomial.X)
      (fun i=>Polynomial.C (z i)+Polynomial.C (c i.succ)*Polynomial.X)) P

theorem realLinePoly_eval {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ) (t:ℝ):
    (realLinePoly c z P).eval t=MvPolynomial.eval (realLineParam c z t) P := by
  let f := MvPolynomial.eval₂Hom Polynomial.C (Fin.cons (Polynomial.C (c 0)*Polynomial.X)
      (fun i=>Polynomial.C (z i)+Polynomial.C (c i.succ)*Polynomial.X))
  have H:(Polynomial.evalRingHom t).comp f=MvPolynomial.eval (realLineParam c z t):=by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [f]
    · intro i
      cases i using Fin.cases <;> simp [realLineParam,f]
  exact congrArg (fun g:MvPolynomial (Fin (n+1)) ℝ →+*ℝ=>g P) H

theorem realLinePoly_map {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (P:MvPolynomial (Fin (n+1)) ℝ):
    (realLinePoly c z P).map Complex.ofRealHom=
      (linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).map (MvPolynomial.eval (realEmbed z)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    unfold realLinePoly
    rw [MvPolynomial.eval₂_C,Polynomial.map_C,MvPolynomial.map_C,MvPolynomial.algHom_C,
      Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Polynomial.map_C,MvPolynomial.eval_C]
  | add P Q hP hQ =>
    unfold realLinePoly at hP hQ ⊢
    rw [MvPolynomial.eval₂_add,Polynomial.map_add,hP,hQ,map_add,map_add,Polynomial.map_add]
  | mul_X P i hP =>
    unfold realLinePoly at hP ⊢
    rw [MvPolynomial.eval₂_mul,Polynomial.map_mul,hP,map_mul,map_mul,Polynomial.map_mul,MvPolynomial.eval₂_X,MvPolynomial.map_X]
    congr 1
    cases i using Fin.cases
    · simp only [Fin.cons_zero,linearElimHom_X_zero,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
        MvPolynomial.eval_C,Complex.ofRealHom_eq_coe]
    · simp only [Fin.cons_succ,linearElimHom_X_succ,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,MvPolynomial.eval_X,MvPolynomial.eval_C,realEmbed,Complex.ofRealHom_eq_coe]

end
end R163.Actual

end

/-! ## R163.ActualRealLineFamily -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

theorem realLinePoly_coeff_continuous {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ) (i:ℕ):
    Continuous (fun z:RealCoords n=>(realLinePoly c z P).coeff i) := by
  have hf:Continuous (fun z:RealCoords n=>realEmbed z):=continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i))
  have h := Complex.continuous_re.comp ((MvPolynomial.continuous_eval ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).coeff i)).comp hf)
  apply h.congr
  intro z
  have he:=congrArg (fun p:Polynomial ℂ=>p.coeff i) (realLinePoly_map c z P)
  simp only [Polynomial.coeff_map] at he
  change (MvPolynomial.eval (realEmbed z) ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).coeff i)).re=_
  rw [←he]
  rfl

theorem realLinePoly_exact_degree {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ)
    (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (MvPolynomial.map Complex.ofRealHom P).totalDegree (MvPolynomial.map Complex.ofRealHom P))≠0) :
    ∃ a:ℝ,a≠0 ∧ ∀ z:RealCoords n,(realLinePoly c z P).natDegree=P.totalDegree ∧
      (realLinePoly c z P).leadingCoeff=a := by
  let F:=MvPolynomial.map Complex.ofRealHom P
  let a:= (realLinePoly c (0:RealCoords n) P).leadingCoeff
  have hdegF:F.totalDegree=P.totalDegree:=by
    unfold F
    unfold MvPolynomial.totalDegree
    rw [support_map_of_injective _ Complex.ofReal_injective]
  have htop' := linearElim_top hc htop
  have hLC :(linearElimHom c F).leadingCoeff=MvPolynomial.C (MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)):=htop'.2
  have hn:(linearElimHom c F).leadingCoeff≠0:=by rw [hLC];exact C_ne_zero.mpr htop
  have hlead:∀ z:RealCoords n, (realLinePoly c z P).natDegree=P.totalDegree ∧
    Complex.ofReal (realLinePoly c z P).leadingCoeff=MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F) := by
    intro z
    have hc':MvPolynomial.eval (realEmbed z) (linearElimHom c F).leadingCoeff≠0:=by rw [hLC,MvPolynomial.eval_C];exact htop
    have he:=realLinePoly_map c z P
    have hnd:=congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hc',htop'.1,hdegF] at hnd
    have hle:=congrArg Polynomial.leadingCoeff he
    rw [Polynomial.leadingCoeff_map_of_injective Complex.ofReal_injective,Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hc',hLC,MvPolynomial.eval_C] at hle
    exact ⟨hnd,hle⟩
  refine ⟨a,?_,?_⟩
  · intro he
    have H:Complex.ofReal a=MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F):=(hlead 0).2
    rw [he,Complex.ofReal_zero] at H
    exact htop H.symm
  · intro z
    exact ⟨(hlead z).1,Complex.ofReal_injective ((hlead z).2.trans (hlead 0).2.symm)⟩

/-- Uniform local boundedness of all real roots in a coefficient-continuous
family of fixed degree and nonzero fixed leading coefficient. -/
theorem polynomial_family_roots_locally_bounded {X:Type*} [TopologicalSpace X]
    (p:X→Polynomial ℝ) (d:ℕ) (a:ℝ) (ha:a≠0)
    (hdegree:∀ z,(p z).natDegree=d) (hlead:∀ z,(p z).leadingCoeff=a)
    (hcoeff:∀ i,Continuous (fun z=>(p z).coeff i)) :
    ∀ z,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,(p w).eval t=0→t∈Icc (-R) R := by
  intro z
  let S:X→ℝ:=fun w=> (∑ i∈Finset.range d,‖(p w).coeff i‖)/‖a‖+1
  have hS:Continuous S:=by
    unfold S
    exact (continuous_finsetSum _ (fun i _=>(hcoeff i).norm)).div_const _ |>.add continuous_const
  refine ⟨S z+1,?_⟩
  have hh:∀ᶠ w in 𝓝 z,S w<S z+1:=hS.continuousAt.eventually_lt continuousAt_const (by linarith : S z<S z+1)
  filter_upwards [hh] with w hw t ht
  have hp:(p w)≠0:=by intro hn;exact ha (by rw [←hlead,hn,Polynomial.leadingCoeff_zero])
  have hroot:=Polynomial.IsRoot.norm_lt_cauchyBound hp (show (p w).IsRoot t from ht)
  have hC:((p w).cauchyBound:ℝ)≤S w := by
    unfold Polynomial.cauchyBound S
    push_cast
    rw [hdegree,hlead]
    gcongr
    change (↑((Finset.range d).sup (fun i=>‖(p w).coeff i‖₊):NNReal):ℝ)≤∑ i∈Finset.range d,((‖(p w).coeff i‖₊):ℝ)
    rw [←NNReal.coe_sum]
    exact_mod_cast (Finset.sup_le_iff.mpr (fun i hi=>Finset.single_le_sum (fun j _=>show (0:NNReal)≤‖(p w).coeff j‖₊ from zero_le) hi) :
      (Finset.range d).sup (fun i=>‖(p w).coeff i‖₊)≤∑ i∈Finset.range d,‖(p w).coeff i‖₊)
  have hlt:‖t‖<S z+1:=(by exact_mod_cast hroot : ‖t‖<((p w).cauchyBound:ℝ)).trans_le (hC.trans hw.le)
  rw [Real.norm_eq_abs,abs_lt] at hlt
  exact ⟨hlt.1.le,hlt.2.le⟩

end
end R163.Actual

end

/-! ## R163.ActualGoodRootCrossings -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem real_polynomial_roots_finite_bound (p:Polynomial ℝ) (hp:p≠0):
    ({t:ℝ|p.eval t=0}:Set ℝ).Finite ∧ ({t:ℝ|p.eval t=0}:Set ℝ).ncard≤p.natDegree := by
  classical
  have hset : {a:ℝ|p.eval a=0}=(p.roots.toFinset:Set ℝ) := by
    ext a; simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
  rw [hset,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,(Multiset.toFinset_card_le _).trans (by
    have h:=Polynomial.card_roots hp
    rw [Polynomial.degree_eq_natDegree hp] at h
    exact WithBot.coe_le_coe.mp h)⟩

def realCellPair {n:ℕ} (U:Set (RealCoords n)) (v y:RealCoords n) :
    Set (RealCoords n)×Set (RealCoords n) :=
    (connectedComponentIn U y,connectedComponentIn U (y-v))

theorem realCellPair_locally_constant_at {n:ℕ} (U:Set (RealCoords n)) (hU:IsOpen U)
    (v y:RealCoords n) (hy:y∈U) (hyv:y-v∈U) :
    ∀ᶠ z in 𝓝 y,realCellPair U v z=realCellPair U v y := by
  have h1:IsOpen (connectedComponentIn U y):=hU.connectedComponentIn
  have h2:IsOpen (connectedComponentIn U (y-v)):=hU.connectedComponentIn
  have hc:Continuous (fun z:RealCoords n=>z-v):=continuous_id.sub continuous_const
  have h3 := h2.mem_nhds (mem_connectedComponentIn hyv)
  have h3' : ∀ᶠ z in 𝓝 y,z-v∈connectedComponentIn U (y-v):=hc.continuousAt.eventually h3
  filter_upwards [h1.mem_nhds (mem_connectedComponentIn hy),h3'] with z hz hzy
  exact Prod.ext (connectedComponentIn_eq hz).symm (connectedComponentIn_eq hzy).symm

/-- True real hypersurface crossing label count over a good polynomial base.
All labels are connected components of the full original cuts, not signs. -/
theorem good_base_root_label_bound {n:ℕ} (c:RealCoords (n+1)) (q:MvPolynomial (Fin (n+1)) ℝ)
    (v:RealCoords (n+1)) (R:MvPolynomial (Fin n) ℝ)
    (p:RealCoords n→Polynomial ℝ) (d:ℕ) (a:ℝ)
    (ha:a≠0) (hdeg:∀ z,(p z).natDegree=d) (hlead:∀ z,(p z).leadingCoeff=a)
    (hcoeff:∀ i,Continuous (fun z=>(p z).coeff i))
    (hcontinuous:Continuous (fun zt:RealCoords n×ℝ=>(p zt.1).eval zt.2))
    (hgood:∀ z∈polynomialComplement R,∀ t,(p z).eval t=0→
        (p z).derivative.eval t≠0 ∧
        realLineParam c z t∈polynomialComplement q ∧
        realLineParam c z t-v∈polynomialComplement q) :
    let S:={ℓ|∃ z∈polynomialComplement R,∃ t,(p z).eval t=0 ∧
      ℓ=realCellPair (polynomialComplement q) v (realLineParam c z t)}
    S.Finite ∧ S.ncard≤d*(2*R.totalDegree+1)^n := by
  classical
  let G:=polynomialComplement R
  let U:=polynomialComplement q
  let F:G×ℝ→ℝ:=fun w=>(p w.1.val).eval w.2
  let L:G×ℝ→Set (RealCoords (n+1))×Set (RealCoords (n+1)):=fun w=>realCellPair U v (realLineParam c w.1.val w.2)
  let evalPoint:G×ℝ→RealCoords (n+1):=fun w=>realLineParam c w.1.val w.2
  have hmap:Continuous (fun w:G×ℝ=>(w.1.val,w.2)):= (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hF:Continuous F:=hcontinuous.comp hmap
  have hne:∀ z,p z≠0:=by intro z hz;exact ha (by rw [←hlead z,hz,Polynomial.leadingCoeff_zero])
  have hfinite:∀ z:G,({t:ℝ|F (z,t)=0}:Set ℝ).Finite:=fun z=>(real_polynomial_roots_finite_bound (p z.val) (hne z.val)).1
  have hbound:∀ z:G,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,F (w,t)=0→t∈Icc (-R) R :=
    polynomial_family_roots_locally_bounded (fun w:G=>p w.val) d a ha (fun z=>hdeg z.val) (fun z=>hlead z.val)
      (fun i=>(hcoeff i).comp continuous_subtype_val)
  have hbracket:∀ z:G,∀ t,F (z,t)=0→∀ ε>0,∃ a b,
      t-ε<a ∧ a<b ∧ b<t+ε ∧ ((F (z,a)<0 ∧ 0<F (z,b))∨(F (z,b)<0 ∧ 0<F (z,a))):=by
    intro z t ht ε hε
    exact simple_root_bracket (p z.val) ht (hgood z.val z.2 t ht).1 hε
  have hlabel:∀ z:G,∀ t,F (z,t)=0→∀ᶠ w in 𝓝 (z,t),L w=L (z,t) := by
    intro z t ht
    have h:=hgood z.val z.2 t ht
    have H:=realCellPair_locally_constant_at U (polynomialComplement_open q) v _ h.2.1 h.2.2
    have hEval:Continuous evalPoint:=(realLineParam_continuous c).comp hmap
    have Hc:Tendsto evalPoint (𝓝 (z,t)) (𝓝 (realLineParam c z.val t)):=hEval.continuousAt
    exact Hc.eventually H
  have hLc:=generic_root_labels_locally_constant F hF L hfinite hbound hbracket hlabel
  let T:=componentsOf G
  have hT:T.Finite:=(actual_complement_component_bound R).1
  let I:=hT.toFinset
  have hchoose:∀ C:I,∃ z:G,connectedComponentIn G z.val=C.val := by
    intro C
    obtain ⟨z,hz,he⟩:=hT.mem_toFinset.mp C.2
    exact ⟨⟨z,hz⟩,he⟩
  choose z hz using hchoose
  let W:=⋃ C:I,rootLabels F L (z C)
  have hfinW:W.Finite:=Set.finite_iUnion (fun C=> (hfinite (z C)).image _)
  have hcardW : W.ncard≤I.card*d := by
    let P : I→Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))) := fun C=>((hfinite (z C)).image (fun t:ℝ=>L (z C,t))).toFinset
    have he : hfinW.toFinset=Finset.univ.biUnion P := by
      ext a
      simp only [Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and,P,W,Set.mem_iUnion,rootLabels,Set.mem_setOf_eq,Set.mem_image]
    rw [Set.ncard_eq_toFinset_card _ hfinW,he]
    apply Finset.card_biUnion_le.trans
    calc _≤∑ C:I,d := Finset.sum_le_sum (fun C _=>by
          have h1 : (rootLabels F L (z C)).ncard≤({t:ℝ|F (z C,t)=0}:Set ℝ).ncard:=Set.ncard_image_le (hfinite (z C))
          rw [←Set.ncard_eq_toFinset_card _ ((hfinite (z C)).image (fun t:ℝ=>L (z C,t)))]
          exact h1.trans (by simpa [F,hdeg] using (real_polynomial_roots_finite_bound (p (z C).val) (hne (z C).val)).2))
      _=I.card*d:=by simp
  have hsub: {ℓ|∃ w∈G,∃ t,(p w).eval t=0 ∧ ℓ=realCellPair U v (realLineParam c w t)}⊆W := by
    rintro ℓ ⟨w,hw,t,ht,rfl⟩
    let w':G:=⟨w,hw⟩
    have hmem:connectedComponentIn G w∈I:=hT.mem_toFinset.mpr ⟨w,hw,rfl⟩
    let C:I:=⟨connectedComponentIn G w,hmem⟩
    have he:connectedComponentIn G (z C).val=connectedComponentIn G w:=hz C
    have hcomp:w'∈connectedComponent (z C) := by
      have H:w∈connectedComponentIn G (z C).val:=by rw [he];exact mem_connectedComponentIn hw
      rw [connectedComponentIn_eq_image (z C).2] at H
      obtain ⟨u,hu,hu'⟩:=H
      exact (Subtype.ext hu' : u=w') ▸ hu
    have H:=hLc.apply_eq_of_isPreconnected isPreconnected_connectedComponent (mem_connectedComponent : z C∈connectedComponent (z C)) hcomp
    apply mem_iUnion.mpr
    refine ⟨C,?_⟩
    rw [H]
    exact ⟨t,ht,rfl⟩
  exact ⟨hfinW.subset hsub,(ncard_le_ncard hsub hfinW).trans (by
    have hcard:I.card≤(2*R.totalDegree+1)^n:=by rw [←Set.ncard_eq_toFinset_card _ hT];exact (actual_complement_component_bound R).2
    exact hcardW.trans (by simpa only [mul_comm I.card d] using Nat.mul_le_mul_left d hcard))⟩

end
end R163.Actual

end

/-! ## R163.ActualCrossingResultant -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem weightedDegree_sub_C {n d:ℕ} {P:Polynomial (CoordRing n)}
    (hP:WeightedDegreeLE P d) (a:ℂ) :
    WeightedDegreeLE (P-Polynomial.C (MvPolynomial.C a)) d := by
  intro i hi
  by_cases he:i=0
  · subst i
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_zero]
    have hh:(P.coeff 0).totalDegree≤d:=by
      by_cases H:P.coeff 0=0
      · simp [H]
      · simpa using hP 0 H
    exact (Nat.add_zero _ ▸ (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)];exact hh))
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_of_ne_zero he,sub_zero] at hi ⊢
    exact hP i hi

theorem weightedDegree_derivative {n d:ℕ} {P:Polynomial (CoordRing n)}
    (hP:WeightedDegreeLE P d) :
    WeightedDegreeLE P.derivative (d-1) := by
  intro i hi
  rw [Polynomial.coeff_derivative] at hi ⊢
  have hn:P.coeff (i+1)≠0:=fun h=>hi (by rw [h,zero_mul])
  have hcast : ((i:CoordRing n)+1)=MvPolynomial.C ((i:ℂ)+1) := by simp
  rw [hcast]
  have hdeg:(P.coeff (i+1)*MvPolynomial.C ((i:ℂ)+1)).totalDegree≤(P.coeff (i+1)).totalDegree:=(totalDegree_mul _ _).trans (by rw [totalDegree_C,add_zero])
  have H:=hP _ hn
  omega

/-- Subtract a constant perturbation while retaining true monicity and degree. -/
theorem monic_normalized_sub {n d:ℕ} {P:Polynomial (CoordRing n)}
    {a:ℂ} (ha:a≠0) (hd:0<d) (hPd:P.natDegree=d)
    (hPa:P.leadingCoeff=MvPolynomial.C a) (ε:ℝ) :
    let f:=Polynomial.C (MvPolynomial.C a⁻¹)*(P-Polynomial.C (MvPolynomial.C (ε:ℂ)))
    f.Monic ∧ f.natDegree=d := by
  let Q:=P-Polynomial.C (MvPolynomial.C (ε:ℂ))
  have hCd:(Polynomial.C (MvPolynomial.C (ε:ℂ)):Polynomial (CoordRing n)).natDegree<P.natDegree:=by rw [Polynomial.natDegree_C,hPd];exact hd
  have hQd:Q.natDegree=d:=by rw [show Q=P-Polynomial.C (MvPolynomial.C (ε:ℂ)) from rfl,Polynomial.natDegree_sub_eq_left_of_natDegree_lt hCd,hPd]
  have hQa:Q.leadingCoeff=MvPolynomial.C a:=by
    have hdg : (Polynomial.C (MvPolynomial.C (ε:ℂ)):Polynomial (CoordRing n)).degree<P.degree := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [Polynomial.degree_eq_natDegree (by intro H;rw [H,Polynomial.natDegree_zero] at hPd;omega)]
      exact_mod_cast hCd
    rw [show Q=P-Polynomial.C (MvPolynomial.C (ε:ℂ)) from rfl,Polynomial.leadingCoeff_sub_of_degree_lt hdg,hPa]
  have hQn:Q≠0:=fun h=>by rw [h,Polynomial.natDegree_zero] at hQd;omega
  have hCna: (MvPolynomial.C a⁻¹:CoordRing n)≠0 := C_ne_zero.mpr (inv_ne_zero ha)
  let f:=Polynomial.C (MvPolynomial.C a⁻¹)*Q
  have hfdeg:f.natDegree=d:=by
    rw [show f=Polynomial.C (MvPolynomial.C a⁻¹)*Q from rfl,Polynomial.natDegree_C_mul hCna,hQd]
  refine ⟨?_,hfdeg⟩
  change f.leadingCoeff=1
  rw [show f=Polynomial.C (MvPolynomial.C a⁻¹)*Q from rfl,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,hQa,←map_mul,inv_mul_cancel₀ ha,map_one]

/-- A real polynomial receiver detecting all possible common roots between
a simple monic polynomial and the two genuine cut polynomials. -/
theorem resultant_gate {n d D:ℕ} {f g h:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d)
    (hfw:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) (hh:WeightedDegreeLE h D) :
    ∃ R:MvPolynomial (Fin n) ℝ,R.totalDegree≤2*(d*(d-1)+2*d*D) ∧
      ∀ z:RealCoords n,
      MvPolynomial.eval z R≠0 ↔
      (∀ t:ℂ,(f.map (MvPolynomial.eval (realEmbed z))).eval t=0→
          (f.derivative.map (MvPolynomial.eval (realEmbed z))).eval t≠0 ∧
          (g.map (MvPolynomial.eval (realEmbed z))).eval t≠0 ∧
          (h.map (MvPolynomial.eval (realEmbed z))).eval t≠0) := by
  let a:=sylvester d (d-1) f f.derivative
  let b:=sylvester d D f g
  let c:=sylvester d D f h
  let F:=a*b*c
  let R:=sumSquaresEquation (fun _ : Fin 1=>F)
  have hdeg:F.totalDegree≤d*(d-1)+2*d*D := by
    have ha := sylvester_weighted_degree hfw (weightedDegree_derivative hfw)
    have hb := sylvester_weighted_degree hfw hg
    have hc := sylvester_weighted_degree hfw hh
    have h1: F.totalDegree≤a.totalDegree+b.totalDegree+c.totalDegree := by
      unfold F
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _)
    change a.totalDegree≤_ at ha
    change b.totalDegree≤_ at hb
    change c.totalDegree≤_ at hc
    rw [Nat.mul_assoc, two_mul]
    omega
  refine ⟨R,sumSquaresEquation_degree _ (fun _=>hdeg),?_⟩
  intro z
  have ha:=sylvester_specialize_zero_iff hf hfd hd (weightedDegree_derivative hfw) (realEmbed z)
  have hb:=sylvester_specialize_zero_iff hf hfd hd hg (realEmbed z)
  have hc:=sylvester_specialize_zero_iff hf hfd hd hh (realEmbed z)
  change (MvPolynomial.eval z R≠0)↔_
  rw [ne_eq,sumSquaresEquation_zero_iff]
  simp only [Fin.forall_fin_one,R]
  change MvPolynomial.eval (realEmbed z) F≠0 ↔_
  unfold F
  simp only [map_mul,mul_ne_zero_iff]
  change (MvPolynomial.eval (realEmbed z) a≠0 ∧ MvPolynomial.eval (realEmbed z) b≠0) ∧ MvPolynomial.eval (realEmbed z) c≠0 ↔_
  constructor
  · rintro ⟨⟨ha',hb'⟩,hc'⟩ t ht
    refine ⟨fun h0=>ha' (ha.mpr ⟨t,ht,h0⟩),fun h0=>hb' (hb.mpr ⟨t,ht,h0⟩),fun h0=>hc' (hc.mpr ⟨t,ht,h0⟩)⟩
  · intro H
    refine ⟨⟨fun h0=>?_,fun h0=>?_⟩,fun h0=>?_⟩
    · obtain ⟨t,ht,ht'⟩:=ha.mp h0
      exact (H t ht).1 ht'
    · obtain ⟨t,ht,ht'⟩:=hb.mp h0
      exact (H t ht).2.1 ht'
    · obtain ⟨t,ht,ht'⟩:=hc.mp h0
      exact (H t ht).2.2 ht' 

end
end R163.Actual

end

/-! ## R163.ActualBadLevelGate -/

@[expose] public section

namespace R163.Actual
open Set Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def badLevels (A B C:Polynomial ℂ) : Set ℝ :=
    Complex.ofReal ⁻¹' (A.eval '' ({t:ℂ|A.derivative.eval t=0}∪{t:ℂ|B.eval t=0}∪{t:ℂ|C.eval t=0}))

theorem complexRoots_finite (P:Polynomial ℂ) (hP:P≠0):
    ({t:ℂ|P.eval t=0}:Set ℂ).Finite := by
  classical
  have hset : {a:ℂ|P.eval a=0}=(P.roots.toFinset:Set ℂ) := by
    ext a; simp [Polynomial.mem_roots hP, Polynomial.IsRoot.def]
  rw [hset];exact Finset.finite_toSet _

theorem badLevels_finite (A B C:Polynomial ℂ) (hA:0<A.natDegree) (hB:B≠0) (hC:C≠0):
    (badLevels A B C).Finite := by
  have hAd:A.derivative≠0:=by
    intro H
    have hh:=Polynomial.natDegree_eq_zero_of_derivative_eq_zero H
    omega
  exact (((complexRoots_finite _ hAd).union (complexRoots_finite _ hB)).union (complexRoots_finite _ hC)).image _ |>.preimage Complex.ofReal_injective.injOn

theorem outside_badLevels (A B C:Polynomial ℂ) {ε:ℝ} (hε:ε∉badLevels A B C)
    {a:ℂ} (ha:a≠0) :
    ∀ t:ℂ,(Polynomial.C a⁻¹*(A-Polynomial.C (ε:ℂ))).eval t=0→
      (Polynomial.C a⁻¹*(A-Polynomial.C (ε:ℂ))).derivative.eval t≠0 ∧
      B.eval t≠0 ∧ C.eval t≠0 := by
  intro t ht
  have ha':a⁻¹≠0:=inv_ne_zero ha
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub, mul_eq_zero,ha',false_or,sub_eq_zero] at ht
  have hnot:t∉({t:ℂ|A.derivative.eval t=0}∪{t:ℂ|B.eval t=0}∪{t:ℂ|C.eval t=0}) := fun h=>hε ⟨t,h,ht⟩
  simp only [mem_union,mem_setOf_eq,not_or] at hnot
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_sub,sub_zero,Polynomial.eval_mul,Polynomial.eval_C,mul_ne_zero_iff,ha',true_and]
  exact ⟨⟨ha',hnot.1.1⟩,hnot.1.2,hnot.2⟩

theorem normalized_eval_specialized {n:ℕ} (A:Polynomial (CoordRing n)) (a:ℂ) (ε:ℝ) (z:ComplexCoords n) :
    (Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ)))).map (MvPolynomial.eval z)=
      Polynomial.C a⁻¹*((A.map (MvPolynomial.eval z))-Polynomial.C (ε:ℂ)) := by
  simp

end
end R163.Actual

end

/-! ## R163.ActualCommonPerturbation -/

@[expose] public section

namespace R163.Actual
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Common small positive level, avoiding finitely many exceptional
values per chosen source, while preserving its actual local label.
Finite source list, arbitrary label type. -/
theorem finite_common_positive_perturbation {ι A:Type*} [Fintype ι] [Nonempty ι]
    (f:ι→ℝ→ℝ) (L:ι→ℝ→A) (x:ι→ℝ)
    (bad:ι→Set ℝ) (hbad:∀ i,(bad i).Finite)
    (hf:∀ i,Continuous (f i)) (hzero:∀ i,f i (x i)=0)
    (hnonneg:∀ i t,0≤f i t)
    (hzfinite:∀ i,({t:ℝ|f i t=0}:Set ℝ).Finite)
    (hL:∀ i,∀ᶠ t in 𝓝 (x i),L i t=L i (x i)) :
    ∃ ε:ℝ,0<ε ∧ ∀ i,ε∉bad i ∧ ∃ t,f i t=ε ∧ L i t=L i (x i) := by
  classical
  have hchoose:∀ i,∃ y:ℝ,x i<y ∧ 0<f i y ∧
      ∀ t∈Icc (x i) y,L i t=L i (x i) := by
    intro i
    obtain ⟨δ,hδ,hδL⟩:=Metric.mem_nhds_iff.mp (hL i)
    have hi:(Ioo (x i) (x i+δ):Set ℝ).Infinite:=Set.Ioo_infinite (by linarith)
    obtain ⟨y,hy⟩:=(hi.diff (hzfinite i)).nonempty
    have hfy:0<f i y:=lt_of_le_of_ne (hnonneg i y) (Ne.symm hy.2)
    refine ⟨y,hy.1.1,hfy,?_⟩
    intro t ht
    apply hδL
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2,hy.1.2]⟩
  choose y hy hfy hyL using hchoose
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset ι) (fun i=>f i (y i)) Finset.univ_nonempty
  let B:=⋃ i,bad i
  have hB:B.Finite:=Set.finite_iUnion hbad
  have hI:(Ioo (0:ℝ) (f i0 (y i0))).Infinite:=Set.Ioo_infinite (hfy i0)
  obtain ⟨ε,hε⟩:=(hI.diff hB).nonempty
  refine ⟨ε,hε.1.1,fun i=>⟨fun h=>hε.2 (mem_iUnion.mpr ⟨i,h⟩),?_⟩⟩
  have hle:ε≤f i (y i):=hε.1.2.le.trans (hmin i (Finset.mem_univ i))
  have hle0:f i (x i)≤ε:=by rw [hzero];exact hε.1.1.le
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc (hy i).le (hf i).continuousOn ⟨hle0,hle⟩
  exact ⟨t,he,hyL i t ht⟩

end
end R163.Actual

end

/-! ## R163.ActualHypersurfaceCrossing -/

@[expose] public section

namespace R163.Actual
open Set Polynomial MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_map_real_eval {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) :
    MvPolynomial.eval (realEmbed x) (MvPolynomial.map Complex.ofRealHom P)=Complex.ofReal (MvPolynomial.eval x P) := by
  rw [MvPolynomial.eval_map]
  have h:=MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x P
  change Complex.ofReal (MvPolynomial.eval x P)=MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed x) P at h
  simpa only [RingHom.comp_id] using h.symm

theorem actual_lineParam_complex {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (t:ℝ):
    Fin.cons ((c 0:ℂ)*(t:ℂ)) (fun i=>(realEmbed z) i+(c i.succ:ℂ)*(t:ℂ))=
      realEmbed (realLineParam c z t) := by
  funext i
  cases i using Fin.cases <;> simp [realEmbed,realLineParam]

theorem line_cut_eval {n:ℕ} (c:RealCoords (n+1)) (q:MvPolynomial (Fin (n+1)) ℝ)
    (z:RealCoords n) (t:ℝ) (v:RealCoords (n+1)) :
    (((linearElimHom c (translatePoly (realEmbed v) (MvPolynomial.map Complex.ofRealHom q))).map
      (MvPolynomial.eval (realEmbed z))).eval (t:ℂ))=
      Complex.ofReal (MvPolynomial.eval (realLineParam c z t-v) q) := by
  rw [linearElim_eval_specialized,actual_lineParam_complex,translatePoly_eval,←realEmbed_sub,actual_map_real_eval]

theorem line_polynomial_eval_complex {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ) (z:RealCoords n) (t:ℝ):
    ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).map (MvPolynomial.eval (realEmbed z))).eval (t:ℂ)=
      Complex.ofReal (MvPolynomial.eval (realLineParam c z t) P) := by
  rw [linearElim_eval_specialized,actual_lineParam_complex,actual_map_real_eval]

/-- The whole finite list of true label pairs on the original, possibly
singular hypersurface fits in a single simultaneous, regular-level
root receiver. -/
theorem actual_hypersurface_crossing_finite {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hq:q.totalDegree≤D)
    (T:Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))))
    (hT:∀ ℓ∈T,ℓ∈projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v) :
    T.card≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n := by
  classical
  by_cases hTN:T.Nonempty
  · let U:=polynomialComplement q
    have hchoose:∀ ℓ:T,∃ x:RealCoords (n+1),MvPolynomial.eval x F=0 ∧ x∈U ∧ x-v∈U ∧ realCellPair U v x=ℓ.val:=by
      intro ℓ
      obtain ⟨x,⟨⟨h1,h2⟩,h3⟩,he⟩:=hT ℓ.val ℓ.2
      exact ⟨x,h1,h2,h3,he⟩
    choose x hxF hxU hxv hxℓ using hchoose
    have hE:0<F.totalDegree:=by
      by_contra! hn
      have h0:F.totalDegree=0:=by omega
      have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have HH:=hxF ⟨hTN.choose,hTN.choose_spec⟩
      rw [he,MvPolynomial.eval_C] at HH
      exact hF (by rw [he,HH,map_zero])
    let P:=F^2
    have hP:P≠0:=pow_ne_zero _ hF
    let d:=P.totalDegree
    have hdE:d=2*F.totalDegree:=by
      unfold d P
      rw [pow_two,totalDegree_mul_of_isDomain hF hF]
      ring
    have hd:0<d:=by omega
    let Pc:=MvPolynomial.map Complex.ofRealHom P
    have hPc:Pc≠0:=fun h=>hP (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa [Pc] using h))
    have hPcdeg:Pc.totalDegree=d:=by
      unfold Pc d MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ Complex.ofReal_injective]
    obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hPc
    let a:=MvPolynomial.eval (realEmbed c) (homogeneousComponent Pc.totalDegree Pc)
    have ha:a≠0:=htop
    let A:=linearElimHom c Pc
    let B:=linearElimHom c (MvPolynomial.map Complex.ofRealHom q)
    let C:=linearElimHom c (translatePoly (realEmbed v) (MvPolynomial.map Complex.ofRealHom q))
    have hatop:=linearElim_top hc htop
    have hAd:A.natDegree=d:=hatop.1.trans hPcdeg
    have hAa:A.leadingCoeff=MvPolynomial.C a:=hatop.2
    have hAw:WeightedDegreeLE A d:=by rw [←hPcdeg];exact linearElim_weighted_degree _ _
    have hqd:(MvPolynomial.map Complex.ofRealHom q).totalDegree≤D:=(Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have hBw:WeightedDegreeLE B D:=weightedDegree_mono (linearElim_weighted_degree _ _) hqd
    have hCw:WeightedDegreeLE C D:=weightedDegree_mono (linearElim_weighted_degree _ _) ((translatePoly_degree _ _).trans hqd)
    let z:T→RealCoords n:=fun ℓ=>realLineBase c (x ℓ)
    let t0:T→ℝ:=fun ℓ=>x ℓ 0/c 0
    have hrec:∀ ℓ,realLineParam c (z ℓ) (t0 ℓ)=x ℓ:=fun ℓ=>realLineParam_reconstruct c (hc 0) _
    let A0:=fun ℓ:T=>A.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let B0:=fun ℓ:T=>B.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let C0:=fun ℓ:T=>C.map (MvPolynomial.eval (realEmbed (z ℓ)))
    have hA0:∀ ℓ,(A0 ℓ).natDegree=d:=by
      intro ℓ
      rw [show A0 ℓ=A.map (MvPolynomial.eval (realEmbed (z ℓ))) from rfl,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by rw [hAa,MvPolynomial.eval_C];exact ha),hAd]
    have hB0:∀ ℓ,B0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_polynomial_eval_complex c q (z ℓ) (t0 ℓ)
      change (B0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxU ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    have hC0:∀ ℓ,C0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_cut_eval c q (z ℓ) (t0 ℓ) v
      change (C0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxv ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    let bad:=fun ℓ:T=>badLevels (A0 ℓ) (B0 ℓ) (C0 ℓ)
    have hbad:∀ ℓ,(bad ℓ).Finite:=fun ℓ=>badLevels_finite _ _ _ (by rw [hA0];exact hd) (hB0 ℓ) (hC0 ℓ)
    let f:=fun ℓ:T=>fun t:ℝ=>MvPolynomial.eval (realLineParam c (z ℓ) t) P
    let L:=fun ℓ:T=>fun t:ℝ=>realCellPair U v (realLineParam c (z ℓ) t)
    haveI : Nonempty T:=⟨⟨hTN.choose,hTN.choose_spec⟩⟩
    have hcont:∀ ℓ,Continuous (fun t:ℝ=>realLineParam c (z ℓ) t):=fun ℓ=>(realLineParam_continuous c).comp (continuous_const.prodMk continuous_id)
    have hf:∀ ℓ,Continuous (f ℓ):=fun ℓ=>(MvPolynomial.continuous_eval P).comp (hcont ℓ)
    have hf0:∀ ℓ,f ℓ (t0 ℓ)=0:=by intro ℓ; change MvPolynomial.eval (realLineParam c (z ℓ) (t0 ℓ)) (F^2)=0;rw [hrec,map_pow,hxF,zero_pow (by decide)]
    have hfn:∀ ℓ t,0≤f ℓ t:=by intro ℓ t;change 0≤MvPolynomial.eval _ (F^2);rw [map_pow];exact sq_nonneg _
    have hff:∀ ℓ,({t:ℝ|f ℓ t=0}:Set ℝ).Finite:=by
      intro ℓ
      let p:=realLinePoly c (z ℓ) P
      have hp:p≠0:=by
        intro he
        have hh:=realLinePoly_map c (z ℓ) P
        change p.map Complex.ofRealHom=A0 ℓ at hh
        rw [he,Polynomial.map_zero] at hh
        have H:=hA0 ℓ
        rw [←hh,Polynomial.natDegree_zero] at H
        omega
      have he : {t:ℝ|f ℓ t=0}={t:ℝ|p.eval t=0}:=by ext t;change f ℓ t=0↔p.eval t=0;rw [realLinePoly_eval]
      rw [he]
      exact (real_polynomial_roots_finite_bound p hp).1
    have hL:∀ ℓ,∀ᶠ t in 𝓝 (t0 ℓ),L ℓ t=L ℓ (t0 ℓ):=by
      intro ℓ
      have H:=realCellPair_locally_constant_at U (polynomialComplement_open q) v (x ℓ) (hxU ℓ) (hxv ℓ)
      have hc':Tendsto (fun t:ℝ=>realLineParam c (z ℓ) t) (𝓝 (t0 ℓ)) (𝓝 (x ℓ)):=by
        have hh:ContinuousAt (fun t:ℝ=>realLineParam c (z ℓ) t) (t0 ℓ):=(hcont ℓ).continuousAt
        change Tendsto _ _ (𝓝 (realLineParam c (z ℓ) (t0 ℓ))) at hh
        rw [hrec] at hh;exact hh
      have H':=hc'.eventually H
      simpa only [L,hrec] using H'
    obtain ⟨ε,hε,hperturb⟩:=finite_common_positive_perturbation f L t0 bad hbad hf hf0 hfn hff hL
    let a1:=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ)))
    have ha1:=monic_normalized_sub ha hd hAd hAa ε
    have ha1w:WeightedDegreeLE a1 d:=weightedDegree_scale (weightedDegree_sub_C hAw (ε:ℂ)) _
    obtain ⟨R,hR,hgate⟩:=resultant_gate ha1.1 ha1.2 hd ha1w hBw hCw
    let p:=fun w:RealCoords n=>realLinePoly c w P-Polynomial.C ε
    obtain ⟨aR,haR,hp0⟩:=realLinePoly_exact_degree c P hc htop
    have hpdeg:∀ w,(p w).natDegree=d:=by
      intro w
      change (realLinePoly c w P-Polynomial.C ε).natDegree=d
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C,(hp0 w).1];exact hd),(hp0 w).1]
    have hplead:∀ w,(p w).leadingCoeff=aR:=by
      intro w
      have hlt:(Polynomial.C ε:Polynomial ℝ).degree<(realLinePoly c w P).degree:=by
        apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        rw [Polynomial.natDegree_C,Polynomial.degree_eq_natDegree (by intro he;exact haR (by rw [←(hp0 w).2,he,Polynomial.leadingCoeff_zero]))]
        exact_mod_cast hd.trans_eq (hp0 w).1.symm
      exact (Polynomial.leadingCoeff_sub_of_degree_lt hlt).trans (hp0 w).2
    have hpcoeff:∀ i,Continuous (fun w=>(p w).coeff i):=by
      intro i
      simpa only [p,Polynomial.coeff_sub,Pi.sub_apply] using (realLinePoly_coeff_continuous c P i).fun_sub (continuous_const (y:=(Polynomial.C ε).coeff i))
    have hpcont:Continuous (fun w:RealCoords n×ℝ=>(p w.1).eval w.2):=by
      have hh:Continuous (fun w:RealCoords n×ℝ=>MvPolynomial.eval (realLineParam c w.1 w.2) P - ε):=
        ((MvPolynomial.continuous_eval P).comp (realLineParam_continuous c)).sub continuous_const
      exact hh.congr (fun w=>by simp [p,realLinePoly_eval])
    have hpspec:∀ w:RealCoords n,a1.map (MvPolynomial.eval (realEmbed w))=
      Polynomial.C a⁻¹*(p w).map Complex.ofRealHom := by
      intro w
      rw [show a1=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ))) from rfl,normalized_eval_specialized]
      simp only [p,Polynomial.map_sub,Polynomial.map_C,realLinePoly_map]
      rfl
    have hgood:∀ w∈polynomialComplement R,∀ t,(p w).eval t=0→
      (p w).derivative.eval t≠0 ∧ realLineParam c w t∈U ∧ realLineParam c w t-v∈U := by
      intro w hw t ht
      have hroot:((a1.map (MvPolynomial.eval (realEmbed w))).eval (t:ℂ))=0:=by
        rw [hpspec,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,ht,map_zero,mul_zero]
      have HH:=(hgate w).mp hw (t:ℂ) hroot
      refine ⟨?_,?_,?_⟩
      · intro H
        apply HH.1
        rw [←Polynomial.derivative_map,hpspec,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_map,
          Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,H,map_zero,mul_zero]
      · intro H
        exact HH.2.1 ((line_polynomial_eval_complex c q w t).trans (by rw [H,Complex.ofReal_zero]))
      · intro H
        exact HH.2.2 ((line_cut_eval c q w t v).trans (by rw [H,Complex.ofReal_zero]))
    obtain ⟨hfinS,hcardS⟩:=good_base_root_label_bound c q v R p d aR haR hpdeg hplead hpcoeff hpcont hgood
    let S:={ℓ|∃ w∈polynomialComplement R,∃ t,(p w).eval t=0 ∧ ℓ=realCellPair U v (realLineParam c w t)}
    have hsub:(T:Set (Set (RealCoords (n+1))×Set (RealCoords (n+1))))⊆S := by
      intro ℓ hℓ
      let ℓ':T:=⟨ℓ,hℓ⟩
      obtain ⟨hbad',t,ht,hLt⟩:=hperturb ℓ'
      have hgate' : MvPolynomial.eval (z ℓ') R≠0 := by
        apply (hgate _).mpr
        have H:=outside_badLevels (A0 ℓ') (B0 ℓ') (C0 ℓ') hbad' ha
        rw [normalized_eval_specialized,←Polynomial.derivative_map,normalized_eval_specialized]
        exact H
      refine ⟨z ℓ',hgate',t,?_,?_⟩
      · change (realLinePoly c (z ℓ') P-Polynomial.C ε).eval t=0
        rw [Polynomial.eval_sub,realLinePoly_eval,Polynomial.eval_C]
        exact sub_eq_zero.mpr ht
      · change ℓ=L ℓ' t
        rw [hLt]
        change ℓ=realCellPair U v (realLineParam c (z ℓ') (t0 ℓ'))
        rw [hrec,hxℓ]
    have hcard := (Set.ncard_le_ncard hsub hfinS).trans hcardS
    rw [Set.ncard_coe_finset] at hcard
    apply hcard.trans
    rw [hdE]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hE1:1≤F.totalDegree:=by omega
    let E:=F.totalDegree
    have h1:E≤E^2:=by nlinarith
    have h2:E^2≤E^2*D:=by simpa using Nat.mul_le_mul_left (E^2) hD
    have h3:E*D≤E^2*D:=Nat.mul_le_mul_right D h1
    have h4:1≤E^2*D:=by exact le_trans (show 1≤E by exact hE1) (h1.trans h2)
    have h5: R.totalDegree≤2*(2*E*(2*E-1)+2*(2*E)*D):=by simpa only [hdE] using hR
    nlinarith [Nat.sub_le (2*E) 1, Nat.mul_le_mul_left (2*E) (Nat.sub_le (2*E) 1)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTN,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_hypersurface_crossing_bound {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hq:q.totalDegree≤D) :
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n := by
  classical
  let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
  let M:=(2*F.totalDegree)*(33*F.totalDegree^2*D)^n
  have hfin:S.Finite:=by
    by_contra hn
    have hn':S.Infinite:=hn
    obtain ⟨T,hT,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq hn' (M+1)
    have hh:=actual_hypersurface_crossing_finite F q hF v D hD hq hTf.toFinset (fun x hx=>hT (hTf.mem_toFinset.mp hx))
    rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at hh
    change M+1≤M at hh
    omega
  exact ⟨hfin,by rw [Set.ncard_eq_toFinset_card _ hfin]; exact actual_hypersurface_crossing_finite F q hF v D hD hq hfin.toFinset (fun x hx=> hfin.mem_toFinset.mp hx)⟩

end
end R163.Actual

end

/-! ## R163.ActualFullMain -/

@[expose] public section
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem realHypersurfaceCrossing_proved : RealHypersurfaceCrossing := by
  intro n F q hF v D hD hq
  exact actual_hypersurface_crossing_bound F q hF v D hD hq

/-- Complete actual geometric partition receiver. The coarse wall polynomial
budget and polynomial B exponent in the cell-crossing estimate suffice for
both original final energy rates; no abstract component count is assumed. -/
theorem actual_full_geometric_partition {n k B D:ℕ}
    (hk:2≤k) (hB:1≤B) (hD:4*B≤D)
    {S:Set (RealCoords n)} (hS:RealIrredBudget n k B S)
    (A:Finset (RealCoords n)) (hA:(A:Set (RealCoords n))⊆S):
    ∃ (W:Finset (RealCoords n)) (I:Finset ℕ) (cell:ℕ→Finset (RealCoords n)) (S_W:Set (RealCoords n)),
      A=W∪I.biUnion cell∧W⊆A∧(∀ i∈I,cell i⊆A)∧
      (I:Set ℕ).PairwiseDisjoint cell∧
      (∀ i∈I,((cell i).card:ℝ)≤finalPartitionConstant n*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^k)∧
      (∀ t:RealCoords n,t≠0→
        (((I×ˢI).filter (fun p=>0<diffCount (cell p.1) (cell p.2) t)).card:ℝ)≤
          finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^(k-1))∧
      RealVarietyBudget n (k-1) (B*D^(4^n-1)) S_W∧(W:Set (RealCoords n))⊆S_W:=by
  classical
  by_cases h0:A=∅
  · subst A
    exact ⟨∅,∅,fun _=>∅,∅,by simp,by simp,by simp,by simp [Set.PairwiseDisjoint],
      by simp,by intro t ht; simp;exact mul_nonneg (mul_nonneg (finalPartitionConstant_pos n).le (by positivity)) (by positivity),
      realVariety_empty _ _ _,by simp⟩
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨V,hV,rfl,hl⟩:=hS
  obtain ⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.mpr h0
  have hp:(realPart V).Nonempty:=⟨x,hA hx⟩
  have hkn:j+1≤n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨M,g,hgi,hgin,hg,hfib,hMQ⟩:=actual_common_irred_projection hV
  let π:=realMatrixProjection M
  let πC:=complexMatrixProjection M
  have hπ:∀ x,πC (realEmbed x)=realEmbed (π x):=matrixProjection_real_compatible M
  have hD1:1≤D:=by omega
  obtain ⟨q,hq0,hq,hbal⟩:=actual_polynomial_partition_unconditional n (j+1) B D V hV (A.image π) hk hD1
  let U:=polynomialComplement q
  have hbalance:∀ z∈U,(((A.image π).filter (fun y=>y∈connectedComponentIn U z)).card:ℝ)≤
      partitionConstant n*(A.card:ℝ)/(D:ℝ)^(j+1):=by
    intro z hz
    have hb:=hbal z hz
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_image_le) (partitionConstant_pos n).le) (by positivity))
  have hcross:∀ t:RealCoords n,t≠0→
      (projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)).Finite ∧
        ((projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)).ncard:ℝ)≤
          finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^((j+1)-1):=by
    intro t ht
    exact actual_projected_cross_bound realHypersurfaceCrossing_proved hV hp hl hk hD1 M hMQ q hq t ht
  have hFiberCard:∀ y,(A.filter (fun x=>π x=y)).card≤B:=
    projected_fiber_card A hA π.toContinuousLinearMap πC hπ B hfib
  obtain ⟨W,I,cell,hwall,hcover,hWA,hcell,hdis,hsize,hpair⟩:=
    actual_pair_partition_transfer (realPart V) A hA π U B hFiberCard hbalance hcross
  let VW:=actualWall V πC q
  have hVW:VarietyBudget j (B*D^(4^n-1)) VW:=
    actual_wall_coarse_budget hV (by omega) (by omega) g M hgi hgin hg q hq0 hq
  have hlW:¬ContainsRealLine (realPart VW):=lineFree_of_subset inter_subset_left hl
  have hwallSub:(W:Set (RealCoords n))⊆realPart VW:=by
    intro x hx
    rw [show VW=actualWall V πC q from rfl,actualWall_realPart π.toContinuousLinearMap πC hπ q]
    have hh:x∈A∧π x∉U:=by simpa only [hwall,Finset.mem_coe,Finset.mem_filter] using hx
    exact ⟨hA hh.1,not_not.mp hh.2⟩
  refine ⟨W,I,cell,realPart VW,hcover,hWA,hcell,hdis,?_,hpair,?_,hwallSub⟩
  · intro i hi
    have H:=hsize i hi
    calc
      _≤(B:ℝ)*(partitionConstant n*(A.card:ℝ)/(D:ℝ)^(j+1)):=H
      _=partitionConstant n*(B:ℝ)*(A.card:ℝ)/(D:ℝ)^(j+1):=by ring
      _≤_:=div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left (partitionConstant n) (crossingConstant n)) (Nat.cast_nonneg B)) (Nat.cast_nonneg A.card)) (pow_nonneg (Nat.cast_nonneg D) _)
  · change RealVarietyBudget n j (B*D^(4^n-1)) (realPart VW)
    exact ⟨VW,hVW,rfl,hlW⟩

/-- The actual induction instance, using a fixed degree exponent
crossingPower n only as a numerical parameter; the true spaces have dimension n. -/
def fullActualPartitioningInput (n:ℕ):R163.PolyWall.PartitioningInput (RealCoords n) where
  n:=crossingPower n
  wallPower:=4^n-1
  C_n:=finalPartitionConstant n
  hC_n_pos:=finalPartitionConstant_pos n
  IsVariety:=RealVarietyBudget n
  IsIrredVariety:=RealIrredBudget n
  mono_dim:=realVariety_mono_dim
  dim_zero_card_le:=realVariety_dim_zero_bound
  dim_one_energy_le:=by
    intro B S hS A hA
    obtain ⟨V,hV,rfl,hl⟩:=hS
    exact_mod_cast actual_curve_energy_unconditional V hV hl A hA
  decompose_irred:=by
    intro k B V hk hB hV A hA
    exact actual_decompose_range hk hB hV A hA
  partition:=by
    intro k B D V hk hB hD hV A hA
    exact actual_full_geometric_partition hk hB hD hV A hA

/-- Actual epsilon-loss theorem, with no external geometry hypothesis, in
the genuine finite affine-section degree convention. -/
theorem actual_energy_epsilon_unconditional (n k:ℕ) (ε:ℝ) (hε:0<ε):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ B:ℕ,1≤B→∀ V:Set (ComplexCoords n),VarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(R163.PolyWall.exponent k+ε):=by
  obtain ⟨C,L,hC,hL,H⟩:=R163.PolyWall.thm_1_1_eps (fullActualPartitioningInput n) k ε hε
  refine ⟨C,L,hC,hL,?_⟩
  intro B hB V hV hl A hA
  exact H B hB (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

/-- Actual logarithmic-loss theorem, with no external geometry hypothesis,
in the same genuine finite affine-section degree convention. -/
theorem actual_energy_log_unconditional (n k B:ℕ) (hk:3≤k) (hB:1≤B):
    ∃ C L:ℝ,0<C∧0≤L∧
      ∀ V:Set (ComplexCoords n),VarietyBudget k B V→
        ¬ContainsRealLine (realPart V)→∀ A:Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V→
          (addEnergy A:ℝ)≤C*(A.card:ℝ)^(R163.PolyWall.exponent k)*(Real.log (2+A.card))^L:=by
  obtain ⟨C,L,hC,hL,H⟩:=R163.PolyWall.thm_1_1_log (fullActualPartitioningInput n) k hk B hB
  refine ⟨C,L,hC,hL,?_⟩
  intro V hV hl A hA
  exact H (realPart V) (show RealVarietyBudget n k B (realPart V) from ⟨V,hV,rfl,hl⟩) A hA

end
end R163.Actual

end

/-! ## R163.ActualNormalizationDensity -/

@[expose] public section

/-! Real finite linear normalizations are dense in the real coefficient
space. This permits an independent genuine projective generic section
condition to be met, without assuming an affine degree budget. -/
namespace R163.Actual
open Set Ideal MvPolynomial RingHom Matrix
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem exists_real_linear_direction_in_open {n:ℕ} {p:CoordRing n} (hp:p≠0)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ c∈U,(∀ i,c i≠0)∧MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0 := by
  classical
  let q := (∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p
  have hq:q≠0:=mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i)) (topHomogeneous_ne_zero hp)
  obtain ⟨c,hcU,hc⟩ : ∃ c∈U,MvPolynomial.eval (realEmbed c) q≠0 := by
    by_contra! H
    exact hq (complexPoly_zero_of_real_open q U hU hne H)
  rw [show q=(∏ i:Fin n,MvPolynomial.X i)*homogeneousComponent p.totalDegree p from rfl,map_mul,map_prod] at hc
  simp only [MvPolynomial.eval_X] at hc
  refine ⟨c,hcU,?_,right_ne_zero_of_mul hc⟩
  intro i hi
  have hz : ∏ i:Fin n,realEmbed c i=0:=Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi])
  exact hc (by rw [hz,zero_mul])

theorem dense_nonsingular_minor {m n:ℕ} (e:Fin m→Fin n) (hei:Function.Injective e)
    (U:Set (Fin m→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ M∈U,Matrix.det (fun i j:Fin m=>M i (e j))≠0 := by
  obtain ⟨M0,hM0⟩:=hne
  let A:Matrix (Fin m) (Fin m) ℝ:=fun i j=>M0 i (e j)
  let f (t:ℝ):Fin m→RealCoords n:=fun i j=>M0 i j+(if j=e i then t else 0)
  have hf:Continuous f:=by
    apply continuous_pi;intro i;apply continuous_pi;intro j
    by_cases hj:j=e i
    · simpa [f,hj,Pi.add_apply] using (continuous_const.fun_add continuous_id : Continuous (fun t:ℝ=>M0 i j+t))
    · simpa [f,hj] using (continuous_const : Continuous (fun _:ℝ=>M0 i j))
  have hpre:=hf.isOpen_preimage U hU
  have h0:(0:ℝ)∈f⁻¹'U:=by simpa [f] using hM0
  obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hpre 0 h0
  let P:=(-A).charpoly
  have hP:P≠0:=(Matrix.charpoly_monic _).ne_zero
  obtain ⟨t,ht,htP⟩:∃ t∈Ioo (-ε) ε,P.eval t≠0:=by
    by_contra! H
    have hi := Set.Ioo_infinite (show -ε<ε from by linarith)
    exact hP (P.eq_zero_of_infinite_isRoot (hi.mono H))
  refine ⟨f t,hball (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt];exact ht),?_⟩
  rw [Matrix.eval_charpoly] at htP
  have he:(fun i j:Fin m=>f t i (e j):Matrix (Fin m) (Fin m) ℝ)=Matrix.scalar (Fin m) t-(-A):=by
    ext i j
    simp only [f,Matrix.sub_apply,Matrix.neg_apply,Matrix.scalar_apply,Matrix.diagonal_apply,A,sub_neg_eq_add]
    by_cases h:i=j
    · subst j
      simp only [if_pos rfl]
      change M0 i (e i)+t = t - -M0 i (e i)
      ring
    · have h':j≠i:=Ne.symm h
      simp [h,h',show e j≠e i from fun he=>h' (hei he)]
      change M0 i (e j) = - -M0 i (e j)
      simp
  rwa [he]

theorem real_minor_surjectivity {m n:ℕ} {e:Fin m→Fin n} (hei:Function.Injective e)
    (M:Fin m→RealCoords n)
    (hM:Matrix.det (fun i j:Fin m=>M i (e j))≠0):
    Function.Surjective (realMatrixProjection M) := by
  classical
  let A:Matrix (Fin m) (Fin m) ℝ:=fun i j=>M i (e j)
  have hA:IsUnit A:=(Matrix.isUnit_iff_isUnit_det A).mpr hM.isUnit
  have hi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr hA
  have hs:Function.Surjective A.mulVecLin:=LinearMap.injective_iff_surjective.mp hi
  intro y
  obtain ⟨w,hw⟩:=hs y
  let x:RealCoords n:=fun j=>∑ k:Fin m,if e k=j then w k else 0
  refine ⟨x,?_⟩
  ext i
  change ∑ j:Fin n,M i j*x j=y i
  simp only [x,Finset.mul_sum]
  rw [Finset.sum_comm]
  have H : ∀ k:Fin m,(∑ j:Fin n,M i j*(if e k=j then w k else 0))=M i (e k)*w k:= by
    intro k
    rw [Finset.sum_eq_single (e k)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [H]
  exact congrFun hw i

theorem real_square_normalization {n:ℕ} (M:Fin n→RealCoords n)
    (hM:Matrix.det (M:Matrix (Fin n) (Fin n) ℝ)≠0):
    ∃ g:CoordRing n→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n))),
      Function.Injective g∧g.IsIntegral∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  classical
  let A:Matrix (Fin n) (Fin n) ℂ:=fun i j=>(M i j:ℂ)
  have hA : A.det≠0:=by
    have H:Complex.ofRealHom.mapMatrix (M:Matrix (Fin n) (Fin n) ℝ)=A:=rfl
    intro h
    apply hM
    apply Complex.ofReal_injective
    change Complex.ofRealHom (Matrix.det (M:Matrix (Fin n) (Fin n) ℝ))=0
    exact (Complex.ofRealHom.map_det (M:Matrix (Fin n) (Fin n) ℝ)).trans ((congrArg Matrix.det H).trans h)
  have hAi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)
  have hAs:Function.Surjective A.mulVecLin:=LinearMap.injective_iff_surjective.mp hAi
  let L:=complexMatrixProjection M
  have hL:L=A.mulVecLin:=rfl
  let E:=LinearEquiv.ofBijective L (hL.symm ▸ ⟨hAi,hAs⟩)
  let f:CoordRing n→ₐ[ℂ]CoordRing n:=MvPolynomial.aeval (linearComponentPoly L)
  have hfi:Function.Injective f:=by
    intro p q hpq
    apply MvPolynomial.funext
    intro z
    obtain ⟨x,hx⟩:=hAs z
    have H:=congrArg (MvPolynomial.eval x) hpq
    change MvPolynomial.eval x (complexLinearPullback L p)=MvPolynomial.eval x (complexLinearPullback L q) at H
    rw [complexLinearPullback_eval,complexLinearPullback_eval,hL,hx] at H
    exact H
  have hfs:Function.Surjective f:=by
    intro q
    refine ⟨complexLinearPullback E.symm.toLinearMap q,?_⟩
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (complexLinearPullback L (complexLinearPullback E.symm.toLinearMap q))=_
    rw [complexLinearPullback_eval,complexLinearPullback_eval]
    exact congrArg (fun y=>MvPolynomial.eval y q) (E.symm_apply_apply x)
  let I:=MvPolynomial.vanishingIdeal ℂ (univ:Set (ComplexCoords n))
  let g:CoordRing n→ₐ[ℂ](CoordRing n⧸I):=(Ideal.Quotient.mkₐ ℂ I).comp f
  have hi:Function.Injective (Ideal.Quotient.mkₐ ℂ I):=
    ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ n)).1
  refine ⟨g,hi.comp hfi,isIntegral_of_surjective _ ((Ideal.Quotient.mkₐ_surjective ℂ _).comp hfs),?_⟩
  intro i
  change Ideal.Quotient.mk I (complexLinearPullback L (MvPolynomial.X i))=Ideal.Quotient.mk I (realLinearForm (M i))
  congr 1
  apply MvPolynomial.funext
  intro x
  rw [complexLinearPullback_eval,MvPolynomial.eval_X,realLinearForm_eval]
  rfl

/-- Arbitrarily close real finite linear normalizations of the actual
irreducible algebraic set, in the coefficient topology. -/
theorem actual_normalization_dense (n k:ℕ) {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (U:Set (Fin k→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty) :
    ∃ (M:Fin k→RealCoords n),M∈U∧
      ∃ g:CoordRing k→ₐ[ℂ](CoordRing n⧸MvPolynomial.vanishingIdeal ℂ V),
        Function.Injective g∧g.IsIntegral∧
        ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  induction n generalizing k with
  | zero =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    have hk:k=0:=by omega
    subst k
    have hV0:V=univ:=actual_full_dim_univ hV.1 hd
    rw [hV0]
    obtain ⟨M,hM⟩:=hne
    refine ⟨M,hM,Ideal.Quotient.mkₐ ℂ _,?_,isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _),fun i=>Fin.elim0 i⟩
    exact ((Ideal.Quotient.mk_bijective_iff_eq_bot _).mpr (actual_vanishingIdeal_univ 0)).1
  | succ n ih =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    by_cases hk:k=n+1
    · subst k
      have hV0:V=univ:=actual_full_dim_univ hV.1 hd
      rw [hV0]
      obtain ⟨M,hM,hdet⟩:=dense_nonsingular_minor _root_.id Function.injective_id U hU hne
      exact ⟨M,hM,real_square_normalization M (by exact hdet)⟩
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
      obtain ⟨M,hMU,g,hgi,hgin,hg⟩:=ih k hW'.1 hW'.2 (G⁻¹'U) (hG.isOpen_preimage _ hU) ⟨T,hFc⟩
      exact ⟨G M,hMU,actual_normalization_step_lift hV hp c hc htop M ⟨g,hgi,hgin,hg⟩⟩


end
end R163.Actual

end

/-! ## R163.ActualGenericFiberOpen -/

@[expose] public section

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_generic_squarefree_open {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    {a : ℂ} (ha : a≠0) (hlc : q.leadingCoeff=MvPolynomial.C a) :
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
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
  have hdeg : Qy.natDegree=q.natDegree := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map,Polynomial.coeff_natDegree,hlc]
    simpa [ev] using ha
  exact ⟨hsep',hdeg⟩

theorem actual_hypersurface_generic_fiber_open {k : ℕ} {p : CoordRing (k+1)} (hp : Prime p)
    (c:RealCoords (k+1)) (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0):
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
      ({x | MvPolynomial.eval x p=0}∩(hypersurfaceFiberLine c) ⁻¹' {y}).Finite∧
      ({x | MvPolynomial.eval x p=0}∩(hypersurfaceFiberLine c) ⁻¹' {y}).ncard=p.totalDegree := by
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
  obtain ⟨G,hG,hgen⟩ := actual_generic_squarefree_open q hq (hdq.symm ▸ hdeg) htop hqc
  refine ⟨G,hG,?_⟩
  intro y hy
  obtain ⟨hy,hdy⟩:=hgen y hy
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
