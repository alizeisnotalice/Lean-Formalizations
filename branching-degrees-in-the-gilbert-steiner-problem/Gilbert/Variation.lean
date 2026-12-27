module

public import Gilbert.MinSupport
public import Gilbert.Network

/-! ## Gilbert.Compress -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d) (w : Fin G.n→ℝ)
abbrev PosIndex := {j : Fin G.n // 0<w j}
abbrev posEquiv := Fintype.equivFin (G.PosIndex w)
def originalIndex (j : Fin (Fintype.card (G.PosIndex w))) : Fin G.n := ((G.posEquiv w).symm j).val

def compress : Network d where
  n := Fintype.card (G.PosIndex w)
  tail j := G.tail (G.originalIndex w j)
  head j := G.head (G.originalIndex w j)
  mass j := w (G.originalIndex w j)
  positive j := ((G.posEquiv w).symm j).property
  loopless j := G.loopless _
  simple i j h := (G.posEquiv w).symm.injective (Subtype.ext (G.simple _ _ h))

lemma support_sum {E : Type*} [AddCommMonoid E] (f : Fin G.n→E) (zero : ∀ j,¬0<w j → f j=0) :
    ∑ i : Fin (Fintype.card (G.PosIndex w)),f (G.originalIndex w i)=∑ j,f j := by
  classical
  rw [show (∑ i : Fin (Fintype.card (G.PosIndex w)),f (G.originalIndex w i)) =
    ∑ i : G.PosIndex w,f i.val from (G.posEquiv w).symm.sum_comp (fun i => f i.val)]
  have h := Fintype.sum_subtype_add_sum_subtype (fun j => 0<w j) f
  have empty : (∑ i:{j : Fin G.n // ¬0<w j}, f i.val)=0 :=
    Finset.sum_eq_zero (fun i _ => zero _ i.property)
  rwa [empty,add_zero] at h

lemma compress_boundary (wn : ∀ j,0≤w j) : (G.compress w).boundary=G.divergence w := by
  rw [←(G.compress w).original_divergence]
  apply G.support_sum w (fun i => w i • G.delta i)
  intro j h
  rw [le_antisymm (le_of_not_gt h) (wn j),zero_smul]

lemma compress_cost {p : ℝ} (hp : 0<p) (wn : ∀ j,0≤w j) :
    (G.compress w).cost p=G.weightedCost p w := by
  apply G.support_sum w (fun i => w i^p*G.edgeLength i)
  intro j h; rw [le_antisymm (le_of_not_gt h) (wn j), Real.zero_rpow hp.ne',zero_mul]

def extendLoad (v : Fin (G.compress w).n→ℝ) (j : Fin G.n) : ℝ :=
  if h : 0<w j then v ((G.posEquiv w) ⟨j,h⟩) else 0

lemma extend_on (v : Fin (G.compress w).n→ℝ) (j : Fin (G.compress w).n) :
    G.extendLoad w v (G.originalIndex w j) = v j := by
  unfold extendLoad
  have h : 0<w (G.originalIndex w j) := ((G.posEquiv w).symm j).property
  rw [dif_pos h]
  change v ((G.posEquiv w) ((G.posEquiv w).symm j))=v j
  exact congrArg v ((G.posEquiv w).apply_symm_apply j)

lemma extend_divergence (v : Fin (G.compress w).n→ℝ) :
    (G.compress w).divergence v=G.divergence (G.extendLoad w v) := by
  unfold divergence
  rw [←G.support_sum w (fun j=>G.extendLoad w v j • G.delta j)
    (fun j h => by simp [extendLoad,h])]
  apply Finset.sum_congr rfl
  intro j hj
  rw [G.extend_on w v j]
  rfl

lemma compress_independent (indep : G.independentOn w) : (G.compress w).IncidenceInjective := by
  intro v hv j
  have z := indep (G.extendLoad w v) (fun i hi => by simp [extendLoad,hi]) ((G.extend_divergence w v).symm.trans hv) (G.originalIndex w j)
  rwa [G.extend_on] at z

/-- Cost-nonincreasing forest reduction for every competing finite network;
the output graph consists of real edges of the input with optimal nonnegative
loads and has exactly the same atomic divergence. -/
theorem exists_independent_network {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∃ H : Network d,H.boundary=G.boundary ∧ H.cost p≤G.cost p ∧ H.IncidenceInjective := by
  obtain ⟨w,wn,wb,minimal⟩ := G.exists_load_minimizer hp
  refine ⟨G.compress w,(G.compress_boundary w wn).trans wb,?_,G.compress_independent w (G.minimizer_independent hp hp' w wn wb minimal)⟩
  rw [G.compress_cost w hp wn,←G.weightedCost_mass p]
  exact minimal _ (fun j => (G.positive j).le) G.original_divergence
end GS.Network

end
end

/-! ## Gilbert.GlobalCalibration -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d k : ℕ}

theorem sinkBoundary_eval (z : Space d) (x : Fin k→Space d) (m : Fin k→ℝ) (y : Space d) :
    Network.sinkBoundary z x m y = (∑ i,if x i=y then m i else 0) -
    (if z=y then ∑ i,m i else 0) := by
  classical
  by_cases h : z=y <;> simp only [Network.sinkBoundary,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Finsupp.sub_apply,Finsupp.single_apply,smul_eq_mul,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib,if_pos,if_neg,h,ite_true,ite_false,Finset.sum_const_zero] <;> simp [eq_comm] <;> simp [h]

/-- The calibration applies against ALL finite simple geometric competitors,
not just trees and not just competitors endowed with a routing certificate. -/
theorem global_calibration (G : Network d) (z : Space d) (x e : Fin k→Space d) (m : Fin k→ℝ)
    (kpos : 0<k) (mpos : ∀ i,0 < m i) (sep : ∀ i,x i≠z) {p : ℝ} (hp : 0<p) (hp' : p<1)
    (B : G.boundary=Network.sinkBoundary z x m)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    ∑ i,m i^p*⟪e i,x i-z⟫ ≤ G.cost p := by
  classical
  obtain ⟨H,hB,cost,ind⟩ := G.exists_independent_network hp hp'
  have eq : H.boundary=Network.sinkBoundary z x m := hB.trans B
  have posSum : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (mpos i).le)
    ⟨⟨0,kpos⟩,Finset.mem_univ _,mpos _⟩
  have source : H.IsOnlySource z := by
    constructor
    · rw [eq,sinkBoundary_eval]
      simpa [sep] using posSum
    · intro y yz
      rw [eq,sinkBoundary_eval,if_neg (Ne.symm yz),sub_zero]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> first | exact (mpos i).le | exact le_rfl)
  have sinks (i : Fin k) : 0<H.boundary (x i) := by
    rw [eq,sinkBoundary_eval,if_neg (sep i).symm,sub_zero]
    apply Finset.sum_pos'
    · intro j _; split_ifs <;> first | exact (mpos _).le | exact le_rfl
    · exact ⟨i,Finset.mem_univ _,by simpa using mpos i⟩
  exact ((H.routing_of_injective z x m ind source sinks eq).calibration e p test).trans cost
end GS

end
end

/-! ## Gilbert.Variation -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace GS.Network
variable {d : ℕ} (G : Network d)

def rename (f : Space d ≃ Space d) : Network d where
  n := G.n
  tail := fun j => f (G.tail j)
  head := fun j => f (G.head j)
  mass := G.mass
  positive := G.positive
  loopless j := fun eq => G.loopless j (f.injective eq)
  simple i j h := G.simple i j (by simpa using h)

theorem boundary_rename (f : Space d ≃ Space d) (x : Space d) :
    (G.rename f).boundary x = G.boundary (f.symm x) := by
  classical
  simp [boundary, rename, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Equiv.apply_eq_iff_eq_symm_apply] <;> rfl

theorem swap_preserves_boundary {v w : Space d} (hv : G.boundary v = 0) (hw : G.boundary w = 0) :
    (G.rename (Equiv.swap v w)).boundary = G.boundary := by
  classical
  ext x
  rw [boundary_rename]
  by_cases hx : x = v
  · subst x; simpa using hw.trans hv.symm
  by_cases hy : x = w
  · subst x; simpa using hv.trans hw.symm
  simp [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- Replace v by w at every endpoint, permitting w=v. At a nearby generic w
this is the actual cost of the network under the vertex-swap competitor. -/
def movedPoint (v w x : Space d) : Space d := by classical exact if x = v then w else x

def localCost (p : ℝ) (v w : Space d) : ℝ :=
  ∑ j, G.mass j ^ p * ‖movedPoint v w (G.head j) - movedPoint v w (G.tail j)‖

theorem localCost_self (p : ℝ) (v : Space d) : G.localCost p v v = G.cost p := by
  classical
  have mv (x : Space d) : movedPoint v v x = x := by by_cases h : x = v <;> simp [movedPoint,h]
  simp [localCost, cost, mv]

theorem localCost_min (p : ℝ) (v : Space d) (ho : G.IsOptimal p) (hv : G.boundary v = 0) :
    IsLocalMin (G.localCost p v) v := by
  classical
  change ∀ᶠ w in 𝓝 v, G.localCost p v v ≤ G.localCost p v w
  have f (x : Space d) : ∀ᶠ w in 𝓝 v, (Equiv.swap v w) x = movedPoint v w x := by
    by_cases hx : x = v
    · simp [hx, movedPoint]
    filter_upwards [eventually_ne_nhds (Ne.symm hx)] with w hw
    simp [hx, movedPoint, Equiv.swap_apply_of_ne_of_ne hx (Ne.symm hw)]
  have out : ∀ᶠ w in 𝓝 v, G.boundary w = 0 := by
    have hclosed : IsClosed (G.boundary.support : Set (Space d)) := G.boundary.support.finite_toSet.isClosed
    have ev : ∀ᶠ w in 𝓝 v, w ∉ G.boundary.support := hclosed.isOpen_compl.mem_nhds (Finsupp.notMem_support_iff.mpr hv)
    exact ev.mono (fun _ h => Finsupp.notMem_support_iff.mp h)
  filter_upwards [out, Filter.eventually_all.mpr (fun j => f (G.head j)),
    Filter.eventually_all.mpr (fun j => f (G.tail j))] with w hw hh ht
  have h := ho (G.rename (Equiv.swap v w)) (G.swap_preserves_boundary hv hw)
  rw [localCost_self]
  simpa only [cost, rename, hh, ht, localCost] using! h

/-- Differentiation of the true edge length, not the squared length. -/
theorem norm_path_deriv {f : ℝ → Space d} {u : Space d} {t : ℝ}
    (hf : HasDerivAt f u t) (hn : f t ≠ 0) :
    HasDerivAt (fun y => ‖f y‖) (⟪f t, u⟫ / ‖f t‖) t := by
  have hn' : ‖f t‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h := hf.norm_sq.sqrt (pow_ne_zero 2 hn')
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  field_simp <;> ring

def pointSpeed (v dir x : Space d) : Space d := by classical exact if x = v then dir else 0

theorem moved_deriv (v dir x : Space d) :
    HasDerivAt (fun t : ℝ => movedPoint v (v+t • dir) x) (pointSpeed v dir x) 0 := by
  classical
  by_cases hx : x = v
  · rw [show (fun t : ℝ=>movedPoint v (v+t•dir) x) = (fun t=>v+t•dir) by funext t; simp only [movedPoint,if_pos hx],pointSpeed,if_pos hx]
    have hd := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const dir)
    have hEq : ((fun _ : ℝ=>v) + (fun t : ℝ=>id t • dir)) = (fun t=>v+t•dir) := by funext t; rfl
    rw [hEq,zero_add,one_smul] at hd
    exact hd
  · simpa [movedPoint,pointSpeed,hx] using (hasDerivAt_const (0 : ℝ) x)

theorem balance_directional (p : ℝ) {v : Space d} (ho : G.IsOptimal p)
    (hv : G.boundary v = 0) (dir : Space d) :
    (∑ j, G.mass j ^ p * (⟪G.head j - G.tail j,
        pointSpeed v dir (G.head j) - pointSpeed v dir (G.tail j)⟫ / ‖G.head j - G.tail j‖)) = 0 := by
  classical
  have moved0 (x : Space d) : movedPoint v (v+(0:ℝ) • dir) x = x := by
    by_cases h : x = v <;> simp [movedPoint,h]
  have hder (j : Fin G.n) : HasDerivAt (fun t : ℝ=>movedPoint v (v+t•dir) (G.head j)-movedPoint v (v+t•dir) (G.tail j)) (pointSpeed v dir (G.head j)-pointSpeed v dir (G.tail j)) 0 :=
    (moved_deriv v dir (G.head j)).sub (moved_deriv v dir (G.tail j))
  have he (j : Fin G.n) := norm_path_deriv (hder j) (by
    simpa only [moved0, ne_eq, sub_eq_zero] using (G.loopless j).symm)
  simp only [moved0] at he
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => (he j).const_mul (G.mass j ^ p))
  have hmin := G.localCost_min p v ho hv
  have hc : ContinuousAt (fun t : ℝ => v + t • dir) 0 := by fun_prop
  have hpath : IsLocalMin (fun t : ℝ => G.localCost p v (v+t • dir)) 0 := by
    have hc' : Tendsto (fun t : ℝ => v+t • dir) (𝓝 0) (𝓝 v) := by simpa using hc.tendsto
    change ∀ᶠ t : ℝ in 𝓝 0, G.localCost p v (v+0 • dir) ≤ _
    simpa only [zero_smul, add_zero] using hc'.eventually (show ∀ᶠ w in 𝓝 v, G.localCost p v v ≤ G.localCost p v w from hmin)
  have hEq : (∑ i : Fin G.n,fun t : ℝ=>G.mass i ^ p * ‖movedPoint v (v+t•dir) (G.head i)-movedPoint v (v+t•dir) (G.tail i)‖) = (fun t=>G.localCost p v (v+t•dir)) := by
    funext t
    simp only [Finset.sum_apply,localCost]
  rw [hEq] at hsum
  exact hpath.hasDerivAt_eq_zero hsum
end GS.Network

end
end
