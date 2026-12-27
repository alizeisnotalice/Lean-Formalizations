module

public import Gilbert.Variation
public import Gilbert.Split

/-! ## Gilbert.Stars -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d k : ℕ}
def sourceStar (e : Fin k → Space d) (m : Fin k → ℝ) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) : Network d where
  n := k
  tail _ := 0
  head := e
  mass := m
  positive := mpos
  loopless i h := by have := unit i; rw [←h,norm_zero] at this; norm_num at this
  simple i j h := by rcases h with h|h; exact inj h.2; exact inj (h.2.trans h.1)

theorem sourceStar_boundary (e : Fin k → Space d) (m : Fin k→ℝ) (pos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) :
    (sourceStar e m pos unit inj).boundary = Network.sinkBoundary 0 e m := by
  simp only [sourceStar,Network.boundary,Network.sinkBoundary,smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one] <;> rfl

theorem sourceStar_cost (e : Fin k → Space d) (m : Fin k→ℝ) (pos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (p : ℝ) :
    (sourceStar e m pos unit inj).cost p = ∑ i,m i^p := by simp [sourceStar,Network.cost,unit] <;> rfl

theorem sourceStar_optimal (e : Fin k→Space d) (m : Fin k→ℝ) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hk : 0<k)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    (sourceStar e m mpos unit inj).IsOptimal p := by
  intro G B
  rw [sourceStar_boundary e m mpos unit inj] at B
  rw [sourceStar_cost]
  have sep (i : Fin k) : e i≠0 := by intro h; have := unit i; rw [h,norm_zero] at this; norm_num at this
  simpa only [sub_zero,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] using
    global_calibration G 0 e e m hk mpos sep hp hp' B test

theorem sink_move_boundary (e : Fin k→Space d) (m : Fin k→ℝ) (z : Space d) :
    Network.sinkBoundary 0 e m + Network.deltaMove z 0 (∑ i,m i) = Network.sinkBoundary z e m := by
  classical
  ext y
  rw [Finsupp.add_apply,sinkBoundary_eval,Network.deltaMove,Finsupp.sub_apply,Finsupp.single_apply,
    Finsupp.single_apply,sinkBoundary_eval]
  have h0 : y=(0:Space d) ↔ 0=y := eq_comm
  have hz : y=z ↔ z=y := eq_comm
  simp only [h0,hz]
  by_cases h : (0:Space d)=y <;> by_cases h' : z=y <;> simp [h,h'] <;> ring

theorem centralStar_optimal (e : Fin k→Space d) (m : Fin k→ℝ) (u : Space d) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hu : ‖u‖=1) (sep : ∀ i,e i≠-u) (hk : 0<k)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (bal : ∑ i,m i^p • e i = (∑ i,m i)^p • u)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    ∃ (G : Network d) (j : Fin G.n), G.IsOptimal p ∧ G.boundary=Network.sinkBoundary (-u) e m ∧
      G.tail j = -u ∧ G.head j=0 ∧ G.n=k+1 ∧ G.cost p=(∑ i,m i^p)+(∑ i,m i)^p ∧
      G.degree 0=k+1 ∧ G.outgoingMasses 0=Finset.univ.image m ∧
      (2≤k → G.IsSingleSourceStar (-u) 0) := by
  classical
  let F := sourceStar e m mpos unit inj
  have up : -u ≠ 0 := by intro h; have hh : u=0 := neg_eq_zero.mp h; rw [hh,norm_zero] at hu; norm_num at hu
  have mass : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (mpos i).le) ⟨⟨0,hk⟩,Finset.mem_univ _,mpos _⟩
  have fresh : F.noEdge (-u) 0 := by
    intro j h; rcases h with h|h
    · exact up h.1.symm
    · exact sep j h.2
  let G := F.append (-u) 0 (∑ i,m i) up mass fresh
  have bound : G.boundary=Network.sinkBoundary (-u) e m := by
    rw [show G.boundary=F.boundary+Network.deltaMove (-u) 0 (∑ i,m i) from F.append_boundary _ _ _ up mass fresh,
      sourceStar_boundary]
    exact sink_move_boundary _ _ _
  have cost : G.cost p = (∑ i,m i^p)+(∑ i,m i)^p := by
    rw [show G.cost p= F.cost p+(∑ i,m i)^p*‖0-(-u)‖ from F.append_cost _ _ _ p up mass fresh]
    simp only [sourceStar_cost,zero_sub,neg_neg,hu,mul_one,F]
  have e₀ (i : Fin k) : e i ≠ 0 := by intro eq; have E := unit i; rw [eq,norm_zero] at E; norm_num at E
  have all (j : Fin (k+1)) : (G.tail j = -u ∧ G.head j=0) ∨ (G.tail j=0 ∧ G.head j ≠ -u) :=
    Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun i => Or.inr ⟨rfl,sep i⟩) j
  have deg : G.degree 0=k+1 := by
    unfold Network.degree
    have un : (Finset.univ.filter fun j : Fin G.n => G.tail j=0 ∨ G.head j=0)=Finset.univ := by
      apply Finset.filter_true_of_mem
      intro j _; rcases all j with q|q; exact .inr q.2; exact .inl q.1
    rw [un,Finset.card_univ,Fintype.card_fin]; rfl
  have masses : G.outgoingMasses 0=Finset.univ.image m := by
    classical
    ext a
    simp only [Network.outgoingMasses,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,tail,ma⟩
      obtain rfl|⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exact False.elim (up tail)
      · exact ⟨i,ma⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.succ,rfl,rfl⟩
  have source : G.IsOnlySource (-u) := by
    constructor
    · rw [bound,sinkBoundary_eval]; simpa [sep] using mass
    · intro x hx; rw [bound,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact (mpos _).le | exact le_rfl
  have branch (h : 2≤k) : G.IsBranch 0 := by
    refine ⟨?_, by rw [deg]; omega⟩
    rw [bound,sinkBoundary_eval]; simp [e₀,up]
  refine ⟨G,(0:Fin (k+1)),?_,bound,rfl,rfl,rfl,cost,deg,masses,
    fun h => ⟨source,branch h,up,⟨(0:Fin (k+1)),rfl,rfl⟩,all⟩⟩
  intro H B; rw [cost]
  have h := global_calibration H (-u) e e m hk mpos sep hp hp' (B.trans bound) test
  apply le_trans _ h
  rw [show (∑ i,m i^p*⟪e i,e i-(-u)⟫) = (∑ i,m i^p)+⟪∑ i,m i^p • e i,u⟫ from by
    simp only [sub_neg_eq_add,inner_add_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_add,mul_one,
      Finset.sum_add_distrib,sum_inner,real_inner_smul_left]]
  rw [bal,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
end GS

end
end

/-! ## Gilbert.SplitTest -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter
namespace GS.Network
variable {d : ℕ} (G : Network d)

/-- Weighted *outward* unit vector of an edge incident to v, or zero otherwise. -/
def pull (p : ℝ) (v : Space d) (j : Fin G.n) : Space d := by
  classical exact if G.tail j = v then (G.mass j^p / ‖G.head j-G.tail j‖) • (G.head j-G.tail j)
    else if G.head j = v then -(G.mass j^p / ‖G.head j-G.tail j‖) • (G.head j-G.tail j) else 0

def totalPull (p : ℝ) (v : Space d) (I : Finset (Fin G.n)) : Space d := ∑ j ∈ I, G.pull p v j

theorem movedOn_deriv (I : Finset (Fin G.n)) (v u x : Space d) (j : Fin G.n) :
    HasDerivAt (fun t : ℝ => moveOn I v (v+t • u) j x)
      (if j ∈ I then pointSpeed v u x else 0) 0 := by
  by_cases h : j ∈ I
  · simpa [moveOn,h] using moved_deriv v u x
  · simpa [moveOn,h] using hasDerivAt_const (0:ℝ) x

theorem split_deriv (I : Finset (Fin G.n)) (v u : Space d) (p : ℝ) :
    HasDerivAt (fun t : ℝ => G.splitBaseCost I v (v+t • u) p) (-⟪G.totalPull p v I,u⟫) 0 := by
  classical
  have at0 (j : Fin G.n) (x : Space d) : moveOn I v (v+(0:ℝ) • u) j x = x := by
    by_cases h : j ∈ I <;> by_cases hx : x=v <;> simp [moveOn,movedPoint,h,hx]
  have per (j : Fin G.n) : HasDerivAt
      (fun t : ℝ => G.mass j ^ p * ‖moveOn I v (v+t • u) j (G.head j) - moveOn I v (v+t • u) j (G.tail j)‖)
      (if j ∈ I then -⟪G.pull p v j, u⟫ else 0) 0 := by
    have diff : HasDerivAt (fun t : ℝ=>moveOn I v (v+t•u) j (G.head j)-moveOn I v (v+t•u) j (G.tail j)) ((if j∈I then pointSpeed v u (G.head j) else 0)-(if j∈I then pointSpeed v u (G.tail j) else 0)) 0 :=
      (G.movedOn_deriv I v u (G.head j) j).sub (G.movedOn_deriv I v u (G.tail j) j)
    have hn : moveOn I v (v+(0:ℝ) • u) j (G.head j) - moveOn I v (v+(0:ℝ) • u) j (G.tail j) ≠ 0 := by
      rw [at0,at0,sub_ne_zero]; exact (G.loopless j).symm
    have hh := (norm_path_deriv diff hn).const_mul (G.mass j ^ p)
    simp only [at0] at hh
    convert hh using 1
    by_cases hj : j ∈ I <;> by_cases ht : G.tail j = v <;> by_cases hd : G.head j = v <;>
      first | exact ((G.loopless j) (ht.trans hd.symm)).elim
            | simp only [pull,pointSpeed,if_pos,if_neg,hj,ht,hd,ite_true,ite_false,zero_sub,sub_zero,sub_self,inner_zero_right,inner_zero_left,neg_zero,zero_div,mul_zero,real_inner_smul_left,inner_neg_right] <;> ring
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun j _ => per j)
  have hEq : (∑ j : Fin G.n,fun t : ℝ=>G.mass j ^ p * ‖moveOn I v (v+t • u) j (G.head j)-moveOn I v (v+t • u) j (G.tail j)‖) = (fun t=>G.splitBaseCost I v (v+t•u) p) := by
    funext t
    simp only [Finset.sum_apply,splitBaseCost]
  rw [hEq] at hsum
  convert hsum using 1
  simp only [totalPull,sum_inner, ← Finset.sum_neg_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem split_directional (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) (u : Space d) :
    ⟪G.totalPull p v I, u⟫ ≤ |G.netIn I v| ^ p * ‖u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  let c := |G.netIn I v| ^ p * ‖u‖
  let F (t : ℝ) := G.splitBaseCost I v (v+t • u) p + t*c
  have hd : HasDerivAt F (-⟪G.totalPull p v I,u⟫ + c) 0 := by
    exact (G.split_deriv I v u p).add (by simpa using (hasDerivAt_id (0:ℝ)).mul_const c)
  have hmin : ∀ᶠ t : ℝ in 𝓝[>] 0, F 0 ≤ F t := by
    filter_upwards [G.fresh_ray v u hu, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t h ht
    change 0 < t at ht
    have rel := G.split_cost I v (v+t • u) h.1 h.2 p opt
    change G.cost p ≤ G.splitBaseCost I v (v+t • u) p + |G.netIn I v|^p*‖v+t • u-v‖ at rel
    simpa [F,c,splitBaseSelf,add_sub_cancel_left,norm_smul, abs_of_pos ht, Real.norm_eq_abs,mul_left_comm,mul_assoc] using rel
  have hh : 0 ≤ -⟪G.totalPull p v I,u⟫ + c := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [hmin, (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t)] with t h ht
    simpa only [zero_add, smul_eq_mul] using mul_nonneg (inv_nonneg.mpr ht.le) (sub_nonneg.mpr h)
  change ⟪G.totalPull p v I,u⟫ ≤ c
  linarith

/-- Equation (2.1) of the paper, for arbitrary subsets of incident edges, at any
vertex of any optimal finite graph, including terminal vertices. -/
theorem split_test (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
    ‖G.totalPull p v I‖ ≤ |G.netIn I v| ^ p := by
  have h := G.split_directional p opt v I (G.totalPull p v I)
  rw [real_inner_self_eq_norm_sq] at h
  have pos := Real.rpow_nonneg (abs_nonneg (G.netIn I v)) p
  nlinarith [sq_nonneg (‖G.totalPull p v I‖ - |G.netIn I v|^p)]

end GS.Network

end
end

/-! ## Gilbert.LocalFamily -/

@[expose] public section
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Network
variable {d : ℕ} (G : Network d)

def outward (v : Space d) (j : Fin G.n) : Space d := by
  classical exact if G.tail j = v then (‖G.head j-G.tail j‖)⁻¹ • (G.head j-G.tail j)
    else if G.head j = v then -(‖G.head j-G.tail j‖)⁻¹ • (G.head j-G.tail j) else 0

def signedIn (v : Space d) (j : Fin G.n) : ℝ := by
  classical exact (if G.head j=v then G.mass j else 0) - (if G.tail j=v then G.mass j else 0)

lemma outward_unit (v : Space d) (j : Fin G.n) (hj : G.tail j=v ∨ G.head j=v) : ‖G.outward v j‖ = 1 := by
  classical
  have hn : ‖G.head j-G.tail j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (G.loopless j).symm)
  have hnn : 0 ≤ ‖G.head j-G.tail j‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  rcases hj with ht|hh
  · simp only [outward,if_pos ht,norm_smul,Real.norm_eq_abs,abs_of_nonneg hnn,inv_mul_cancel₀ hn]
  · have ht : G.tail j ≠ v := fun ht => G.loopless j (ht.trans hh.symm)
    simp only [outward,if_neg ht,if_pos hh,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg hnn,inv_mul_cancel₀ hn]

theorem pull_eq_weighted (v : Space d) (j : Fin G.n) (p : ℝ) :
    G.pull p v j = G.mass j ^ p • G.outward v j := by
  classical
  by_cases h : G.tail j = v <;> by_cases h' : G.head j=v <;>
    simp only [pull,outward,if_pos,if_neg,h,h',ite_true,ite_false,smul_smul,div_eq_mul_inv,
      mul_neg,neg_mul,smul_zero]

lemma netIn_sum (I : Finset (Fin G.n)) (v : Space d) : G.netIn I v = ∑ j ∈ I, G.signedIn v j := by
  classical
  rw [netIn, ← Finset.inter_univ I, Finset.inter_comm I, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro j _
  by_cases h : j ∈ I <;> simp [h,selectedIn,selectedOut,signedIn]

lemma boundary_signed (v : Space d) : G.boundary v = ∑ j, G.signedIn v j := by
  classical
  simp only [boundary,Finsupp.finsetSum_apply,Finsupp.sub_apply,Finsupp.single_apply,signedIn] <;> simp [eq_comm]

/-- Same object as the paper: b_i is signed flow and outward vectors have norm one
on incident edges. The choice of incoming minus outgoing does not affect |sum b_i|. -/
theorem split_weighted (p : ℝ) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
  ‖∑ j ∈ I, G.mass j^p • G.outward v j‖ ≤ |∑ j ∈ I, G.signedIn v j|^p := by
  simpa only [totalPull,G.pull_eq_weighted,G.netIn_sum] using G.split_test p opt v I

/-- Vector balance (not just its projection) at every nonterminal, for 0<p. -/
theorem balance_vector {p : ℝ} (hp : 0 < p) (opt : G.IsOptimal p) {v : Space d}
    (hv : G.boundary v = 0) : (∑ j, G.mass j^p • G.outward v j) = 0 := by
  have hl := G.split_weighted p opt v Finset.univ
  rw [← G.boundary_signed, hv, abs_zero, Real.zero_rpow hp.ne'] at hl
  exact norm_le_zero_iff.mp hl
theorem abs_signedIn_le (v : Space d) (j : Fin G.n) : |G.signedIn v j| ≤ G.mass j := by
  classical
  by_cases ht : G.tail j = v <;> by_cases hh : G.head j = v <;>
    simp [signedIn,ht,hh,abs_of_nonneg (G.positive j).le,(G.positive j).le]

theorem split_unsigned (p : ℝ) (hp : 0 ≤ p) (opt : G.IsOptimal p) (v : Space d) (I : Finset (Fin G.n)) :
  ‖∑ j ∈ I, G.mass j^p • G.outward v j‖ ≤ (∑ j ∈ I, G.mass j)^p := by
  apply (G.split_weighted p opt v I).trans
  apply Real.rpow_le_rpow (abs_nonneg _) _ hp
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => G.abs_signedIn_le v j))
end GS.Network

end
end
