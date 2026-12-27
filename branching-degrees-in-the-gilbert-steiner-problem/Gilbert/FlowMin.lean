module

public import Gilbert.Network

/-! ## Gilbert.Conservation -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)
def delta (j : Fin G.n) : Space d →₀ ℝ := Finsupp.single (G.head j) 1 - Finsupp.single (G.tail j) 1
def divergence (w : Fin G.n → ℝ) : Space d →₀ ℝ := ∑ j, w j • G.delta j

lemma original_divergence : G.divergence G.mass = G.boundary := by
  classical
  unfold divergence boundary delta
  apply Finset.sum_congr rfl; intro j _
  simp only [smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma divergence_add (w u : Fin G.n → ℝ) :
    G.divergence (fun i => w i+u i) = G.divergence w + G.divergence u := by
  simp only [divergence,add_smul,Finset.sum_add_distrib]

lemma divergence_single (k : Fin G.n) :
    G.divergence (fun i => if k=i then (1:ℝ) else 0) = G.delta k := by
  classical
  simp only [divergence,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]

/-- Removing any nonzero nonnegative divergence-free circulation strictly
improves the transportation cost when p>0. No tree hypothesis is imposed. -/
theorem no_positive_circulation {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p)
    (w : Fin G.n → ℝ) (wn : ∀ i,0≤w i) (zero : G.divergence w=0) (k : Fin G.n) : w k=0 := by
  classical
  by_contra hn
  have wk : 0<w k := lt_of_le_of_ne (wn k) (Ne.symm hn)
  let A := 1+∑ i, w i/G.mass i
  have hsum := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => div_nonneg (wn i) (G.positive i).le)
  have hA : 0<A := by dsimp only [A]; linarith
  have less (i : Fin G.n) : w i/A<G.mass i := by
    have h := Finset.single_le_sum (s:=Finset.univ) (fun j _ => div_nonneg (wn j) (G.positive j).le) (Finset.mem_univ i)
    have h' : w i/G.mass i < A := by dsimp only [A]; linarith
    apply (div_lt_iff₀ hA).mpr
    linarith [(div_lt_iff₀ (G.positive i)).mp h']
  let N : Network d := {G with mass := fun i => G.mass i - w i/A, positive := fun i => sub_pos.mpr (less i)}
  have eqB : N.boundary = G.boundary := by
    rw [←N.original_divergence,←G.original_divergence]
    change (∑ i, (G.mass i-w i/A) • G.delta i)= _
    simp only [sub_smul,Finset.sum_sub_distrib,div_eq_inv_mul,←smul_smul,←Finset.smul_sum]
    change G.divergence G.mass - A⁻¹ • G.divergence w = _
    rw [zero,smul_zero,sub_zero]
  have improve : N.cost p < G.cost p := by
    apply Finset.sum_lt_sum
    · intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply Real.rpow_le_rpow (N.positive i).le _ hp.le
      change G.mass i - w i/A ≤ G.mass i
      exact sub_le_self _ (div_nonneg (wn i) hA.le)
    · refine ⟨k,Finset.mem_univ _,?_⟩
      apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr (G.loopless k).symm))
      apply Real.rpow_lt_rpow (N.positive k).le _ hp
      change G.mass k-w k/A<G.mass k
      linarith [div_pos wk hA]
  exact (not_lt_of_ge (opt N eqB)) improve

/-- Algebraic reachability: a nonnegative finite unit transport from z to x.
This is reflexive and closed under adjoining any one oriented edge. -/
def reachable (z x : Space d) : Prop := ∃ w : Fin G.n → ℝ,
  (∀ i,0≤w i) ∧ G.divergence w=Finsupp.single x 1-Finsupp.single z 1

lemma reachable_refl (z : Space d) : G.reachable z z := by
  refine ⟨fun _ => 0,fun _ => le_rfl,?_⟩
  simp [divergence]

lemma reachable_edge (z : Space d) (j : Fin G.n) (h : G.reachable z (G.tail j)) : G.reachable z (G.head j) := by
  classical
  obtain ⟨w,wn,div⟩ := h
  refine ⟨fun i => w i+(if j=i then 1 else 0),fun i => add_nonneg (wn i) (by split_ifs <;> norm_num),?_⟩
  rw [G.divergence_add,G.divergence_single,div]; unfold delta; abel

/-- No positive edge can point into the only source of an optimal network.
The cut is obtained from the nonnegative unit-transport reachability set. -/
theorem source_no_incoming {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p) {z : Space d}
    (hz : G.IsOnlySource z) (k : Fin G.n) : G.head k ≠ z := by
  classical
  intro hk
  let φ (x : Space d) : ℝ := if G.reachable z x then 0 else 1
  have step (i : Fin G.n) : φ (G.head i) ≤ φ (G.tail i) := by
    by_cases h : G.reachable z (G.tail i)
    · simp [φ,h,G.reachable_edge z i h]
    · simp [φ,h]; split_ifs <;> norm_num
  have nonneg : 0 ≤ Finsupp.linearCombination ℝ φ G.boundary := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_nonneg; intro x _
    by_cases h : G.reachable z x
    · simp [φ,h]
    · have hx : x≠z := by rintro rfl; exact h (G.reachable_refl x)
      simpa [φ,h] using hz.2 x hx
  have reachtail : G.reachable z (G.tail k) := by
    by_contra H
    rw [G.test_boundary] at nonneg
    have bad : (∑ j, G.mass j*(φ (G.head j)-φ (G.tail j))) < ∑ _j:Fin G.n, (0:ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (G.positive j).le (sub_nonpos.mpr (step j))
      · refine ⟨k,Finset.mem_univ _,?_⟩
        simp [φ,hk,G.reachable_refl z,H,G.positive k]
    simpa using not_lt_of_ge nonneg (by simpa only [Finset.sum_const_zero] using bad)
  obtain ⟨w,wn,div⟩ := reachtail
  let w' (i : Fin G.n) := w i + (if k=i then 1 else 0)
  have zdiv : G.divergence w'=0 := by
    dsimp only [w']; rw [G.divergence_add,G.divergence_single,div]; unfold delta; rw [hk]; abel
  have kill := G.no_positive_circulation hp opt w' (fun i => add_nonneg (wn i) (by split_ifs <;> norm_num)) zdiv k
  have eqp : w' k=w k+1 := by simp [w']
  linarith [wn k]
end GS.Network

end
end

/-! ## Gilbert.TreeCuts -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)
def IncidenceInjective : Prop := ∀ w : Fin G.n → ℝ, G.divergence w=0 → ∀ i,w i=0

lemma divergence_sub (w u : Fin G.n → ℝ) :
    G.divergence (fun i => w i-u i) = G.divergence w-G.divergence u := by
  simp only [divergence,sub_smul,Finset.sum_sub_distrib]
lemma divergence_of_same (hj : G.IncidenceInjective) (w u : Fin G.n → ℝ)
    (h : G.divergence w=G.divergence u) : w=u := by
  funext i; exact sub_eq_zero.mp (hj (fun i => w i-u i) (by rw [G.divergence_sub,h,sub_self]) i)
lemma test_divergence (w : Fin G.n → ℝ) (φ : Space d → ℝ) :
    Finsupp.linearCombination ℝ φ (G.divergence w) =
    ∑ j,w j*(φ (G.head j)-φ (G.tail j)) := by
  simp only [divergence,delta,map_sum,map_smul,map_sub,Finsupp.linearCombination_single,smul_eq_mul,one_mul]

lemma reachable_sink {z x : Space d} (hz : G.IsOnlySource z) (hx : 0<G.boundary x) : G.reachable z x := by
  classical
  by_contra h
  let φ (y : Space d) : ℝ := if G.reachable z y then 0 else 1
  have pos : 0<Finsupp.linearCombination ℝ φ G.boundary := by
    rw [Finsupp.linearCombination_apply,Finsupp.sum]
    apply Finset.sum_pos'
    · intro y _; by_cases h' : G.reachable z y
      · simp [φ,h']
      · have hz' : y≠z := fun e => h' (e ▸ G.reachable_refl z)
        simpa [φ,h'] using hz.2 y hz'
    · exact ⟨x,Finsupp.mem_support_iff.mpr hx.ne',by simpa [φ,h] using hx⟩
  rw [G.test_boundary] at pos
  apply (not_le.mpr pos)
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (G.positive i).le
  apply sub_nonpos.mpr
  by_cases h' : G.reachable z (G.tail i)
  · simp [φ,h',G.reachable_edge z i h']
  · simp [φ,h']; split_ifs <;> norm_num

/-- Algebraic connected component after deleting edge k: every signed path is
allowed in the remaining graph; a path is represented by its real edge counts. -/
def cutSide (k : Fin G.n) (x : Space d) : Prop := ∃ w : Fin G.n → ℝ, w k=0 ∧
    G.divergence w=Finsupp.single x 1-Finsupp.single (G.head k) 1

lemma cut_head (k : Fin G.n) : G.cutSide k (G.head k) := by refine ⟨fun _ => 0,rfl,?_⟩; simp [divergence]
lemma not_cut_tail (inj : G.IncidenceInjective) (k : Fin G.n) : ¬G.cutSide k (G.tail k) := by
  classical
  rintro ⟨w,zero,div⟩
  let u (i : Fin G.n) : ℝ := if k=i then 1 else 0
  have h : G.divergence (fun i => w i+u i)=0 := by
    rw [G.divergence_add,div,G.divergence_single]; unfold delta; abel
  have := inj _ h k
  simp only [zero,u,if_true,zero_add,one_ne_zero] at this

lemma cut_cross {k j : Fin G.n} (hne : j≠k) : G.cutSide k (G.head j) ↔ G.cutSide k (G.tail j) := by
  classical
  let u (i : Fin G.n) : ℝ := if j=i then 1 else 0
  constructor
  · rintro ⟨w,zero,div⟩
    refine ⟨fun i => w i-u i,by simp [u,zero,hne],?_⟩
    rw [G.divergence_sub,div,G.divergence_single]; unfold delta; abel
  · rintro ⟨w,zero,div⟩
    refine ⟨fun i => w i+u i,by simp [u,zero,hne],?_⟩
    rw [G.divergence_add,div,G.divergence_single]; unfold delta; abel

/-- Any nonnegative unit transport on an incidence-independent network is
automatically integral. The two cut indicators differ by exactly its edge load. -/
theorem unit_integral (inj : G.IncidenceInjective) {z x : Space d} (w : Fin G.n → ℝ)
    (wn : ∀ i,0≤w i) (h : G.divergence w=Finsupp.single x 1-Finsupp.single z 1) :
    ∀ k,w k=0 ∨ w k=1 := by
  classical
  intro k
  let φ (y : Space d) : ℝ := if G.cutSide k y then 1 else 0
  have T := G.test_divergence w φ
  rw [h] at T
  simp only [map_sub,Finsupp.linearCombination_single,smul_eq_mul,one_mul] at T
  have other (j : Fin G.n) (hjk : j≠k) : w j*(φ (G.head j)-φ (G.tail j))=0 := by
    simp only [φ,G.cut_cross hjk,sub_self,mul_zero]
  rw [Finset.sum_eq_single k (fun j _ hjk => other _ hjk) (by simp)] at T
  have mass : φ x-φ z=w k := by simpa only [φ,if_pos (G.cut_head k),if_neg (G.not_cut_tail inj k),sub_zero,mul_one] using T
  by_cases X : G.cutSide k x <;> by_cases Z : G.cutSide k z <;> simp [φ,X,Z] at mass <;> rcases (wn k).lt_or_eq with wk|wk <;> simp_all <;> linarith
end GS.Network

end
end

/-! ## Gilbert.TreeRouting -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d k : ℕ} (G : Network d) (z : Space d) (x : Fin k → Space d) (m : Fin k → ℝ)

def sinkBoundary : Space d →₀ ℝ :=
  ∑ i, m i • (Finsupp.single (x i) 1-Finsupp.single z 1)

/-- Kernel of the cycle-to-calibration construction: no hidden hypothesis of
optimality, path uniqueness, or integral splitting. A finite independent graph
with the stated divergence has a genuine unsplit, edge-by-edge sink routing. -/
noncomputable def routing_of_injective (inj : G.IncidenceInjective)
    (hz : G.IsOnlySource z) (hx : ∀ i,0<G.boundary (x i)) (hbound : G.boundary = sinkBoundary z x m) :
    Routing G k z x m := by
  classical
  have paths : ∀ i, ∃ w : Fin G.n→ℝ,(∀ j,0≤w j) ∧ G.divergence w=Finsupp.single (x i) 1-Finsupp.single z 1 :=
    fun i => G.reachable_sink hz (hx i)
  choose w wn hw using paths
  have integ (i : Fin k) := G.unit_integral inj (w i) (wn i) (hw i)
  let S (j : Fin G.n) := Finset.univ.filter (fun i => w i j=1)
  have hdiv : G.divergence (fun j => ∑ i,m i*w i j) = G.divergence G.mass := by
    rw [G.original_divergence,hbound]
    unfold divergence sinkBoundary
    simp only [Finset.sum_smul,mul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [←Finset.smul_sum]; change m i • G.divergence (w i) = _; rw [hw]
  have flows := G.divergence_of_same inj _ _ hdiv
  refine ⟨S,?_,?_⟩
  · intro j
    have := congrFun flows j
    rw [←this,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro i _
    rcases integ i j with h|h <;> simp [h]
  · intro i
    rw [←hw]
    unfold divergence
    apply Finset.sum_congr rfl; intro j _
    rcases integ i j with h|h <;> simp [S,h,delta]
end GS.Network

end
end

/-! ## Gilbert.FlowMin -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Set
namespace GS.Network
variable {d : ℕ} (G : Network d)
def edgeLength (j : Fin G.n) : ℝ := ‖G.head j-G.tail j‖
lemma edgeLength_pos (j : Fin G.n) : 0<G.edgeLength j := norm_pos_iff.mpr (sub_ne_zero.mpr (G.loopless j).symm)
def weightedCost (p : ℝ) (w : Fin G.n → ℝ) := ∑ j,w j^p * G.edgeLength j
lemma weightedCost_mass (p : ℝ) : G.weightedCost p G.mass = G.cost p := rfl
lemma cont_cost {p : ℝ} (hp : 0<p) : Continuous (G.weightedCost p) := by
  unfold weightedCost
  apply continuous_finsetSum
  intro i _
  exact (Real.continuous_rpow_const hp.le |>.comp (continuous_apply i)).mul continuous_const

lemma closed_divergence : IsClosed {w : Fin G.n → ℝ | G.divergence w=G.boundary} := by
  classical
  have id : {w : Fin G.n → ℝ | G.divergence w=G.boundary} =
      ⋂ x : Space d, {w : Fin G.n → ℝ | (G.divergence w) x=G.boundary x} := by
    ext w; simp only [Set.mem_setOf_eq,Set.mem_iInter,Finsupp.ext_iff]
  rw [id]; apply isClosed_iInter; intro x; apply isClosed_eq _ continuous_const
  simp only [divergence,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul]
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

/-- For any one competitor, minimize just over its own nonnegative edge loads,
with exactly the same boundary. This needs no a priori existence of a globally
optimal geometric network. Compactness comes from a cost sublevel and the true
positive euclidean lengths of the finitely many edges. -/
theorem exists_load_minimizer {p : ℝ} (hp : 0<p) :
    ∃ w : Fin G.n → ℝ, (∀ j,0≤w j) ∧ G.divergence w=G.boundary ∧
      ∀ u : Fin G.n → ℝ, (∀ j,0≤u j) → G.divergence u=G.boundary → G.weightedCost p w ≤ G.weightedCost p u := by
  classical
  let A := Set.Ici (0 : Fin G.n→ℝ) ∩ {w | G.divergence w=G.boundary} ∩ {w | G.weightedCost p w ≤ G.cost p}
  have closed : IsClosed A := (isClosed_Ici.inter G.closed_divergence).inter (isClosed_le (G.cont_cost hp) continuous_const)
  let M (j : Fin G.n) := (G.cost p/G.edgeLength j)^(1/p)
  have incl : A ⊆ Set.Icc 0 M := by
    intro w hw
    obtain ⟨⟨wn,div⟩,cost⟩ := hw
    refine ⟨wn,fun j => ?_⟩
    have q : w j^p*G.edgeLength j ≤ G.weightedCost p w := Finset.single_le_sum
      (fun i _ => mul_nonneg (Real.rpow_nonneg (wn i) _) (G.edgeLength_pos i).le) (Finset.mem_univ j)
    have h := (le_div_iff₀ (G.edgeLength_pos j)).mpr (q.trans cost)
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (wn j) _) h (le_of_lt (one_div_pos.mpr hp))
    rwa [←Real.rpow_mul (wn j),mul_one_div_cancel hp.ne',Real.rpow_one] at h'
  have hcompact := isCompact_Icc.of_isClosed_subset closed incl
  have hmass : G.mass∈A := ⟨⟨(fun i => (G.positive i).le),G.original_divergence⟩,(G.weightedCost_mass p).le⟩
  obtain ⟨w,⟨⟨wn,wb⟩,wc⟩,hw⟩ := hcompact.exists_isMinOn ⟨_,hmass⟩ (G.cont_cost hp).continuousOn
  refine ⟨w,wn,wb,?_⟩
  intro u un ub
  by_cases h : G.weightedCost p u≤G.cost p
  · exact hw ⟨⟨un,ub⟩,h⟩
  · exact wc.trans (le_of_not_ge h)
end GS.Network

end
end
