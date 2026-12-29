module
public import R532.OS29.BranchApprox

@[expose] public section
namespace R532.OS29
open Set Filter Finset Metric
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem disjoint_open_intervals {a b c d:ℝ}(hab:a<b)(hcd:c<d)
    (h:Disjoint (Ioo a b) (Ioo c d)): b≤c∨d≤a:=by
  by_contra! hh
  have hlt:max a c<min b d:=max_lt (lt_min hab hh.2) (lt_min hh.1 hcd)
  obtain ⟨x,hx,hx'⟩:=exists_between hlt
  exact Set.disjoint_left.mp h
    ⟨(le_max_left _ _).trans_lt hx,hx'.trans_le (min_le_left _ _)⟩
    ⟨(le_max_right _ _).trans_lt hx,hx'.trans_le (min_le_right _ _)⟩

theorem monotone_interval_sum {ι:Type*}(g:ℝ→ℝ)(hg:Monotone g)(a b:ι→ℝ)
    (S:Finset ι){l r:ℝ}(hlr:l≤r)
    (hb:∀i∈S,l≤a i∧a i<b i∧b i≤r)
    (hd:(↑S:Set ι).PairwiseDisjoint (fun i=>Ioo (a i) (b i))):
    ∑i∈S,(g (b i)-g (a i))≤g r-g l:=by
  induction S using Finset.strongInductionOn generalizing l r with
  | _ S ih=>
    by_cases hS:S.Nonempty
    · obtain ⟨i,hi,hmin⟩:=S.exists_min_image a hS
      have hEr:∀j∈S.erase i,b i≤a j∧a j<b j∧b j≤r:=by
        intro j hj
        have hjS:=Finset.mem_of_mem_erase hj
        have hjne:=Finset.ne_of_mem_erase hj
        have hh:=disjoint_open_intervals (hb i hi).2.1 (hb j hjS).2.1 (hd hi hjS hjne.symm)
        refine ⟨?_,(hb j hjS).2.1,(hb j hjS).2.2⟩
        rcases hh with hh|hh
        · exact hh
        · exact False.elim (not_lt_of_ge (hh.trans (hmin j hjS)) (hb j hjS).2.1)
      have he:=ih (S.erase i) (Finset.erase_ssubset hi) (hb i hi).2.2 hEr
        (fun j hj k hk hjk=>hd (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk)
      rw [←Finset.sum_erase_add _ _ hi]
      linarith [hg (hb i hi).1]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
      exact sub_nonneg.mpr (hg hlr)

theorem branch_covered_increment {f:ℝ→ℝ}{s ε:ℝ}(hf:LipschitzWith 2 f)
    (D:BranchDecomposition f s ε):
    f 1-f 0-2*ε≤∑i,(f (D.b i)-f (D.a i)):=by
  let g:=fun x=>2*x-f x
  have hg:Monotone g:=by
    intro x y hxy
    have h:=hf.dist_le_mul y x
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    have hh: f y-f x≤2*(y-x):=(le_abs_self _).trans h
    dsimp [g]
    linarith
  have h:=monotone_interval_sum g hg D.a D.b Finset.univ (show (0:ℝ)≤1 by norm_num)
    (fun i _=>D.bounds i) (fun i hi j hj hij=>D.disjoint hij)
  have he: (∑i,(g (D.b i)-g (D.a i)))=2*(∑i,(D.b i-D.a i))-
      ∑i,(f (D.b i)-f (D.a i)):=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; dsimp [g]; ring
  rw [he] at h
  dsimp [g] at h
  linarith [D.total]

theorem branch_slope_sum {f:ℝ→ℝ}{s ε:ℝ}(hε:0≤ε)(hf:LipschitzWith 2 f)
    (D:BranchDecomposition f s ε):
    f 1-f 0-3*ε≤∑i,D.u i*(D.b i-D.a i):=by
  have hEach:∀i,f (D.b i)-f (D.a i)≤D.u i*(D.b i-D.a i)+ε*(D.b i-D.a i):=by
    intro i
    cases h:D.good i with
    |true=>
      have hh:=abs_le.mp (D.affine i h (D.b i) ⟨(D.bounds i).2.1.le,le_rfl⟩)
      linarith
    |false=>
      obtain ⟨he,hh⟩:=D.normal i h
      rw [he]
      have hh':=abs_le.mp hh.2
      linarith
  have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hEach i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at h
  have h1:=mul_le_mul_of_nonneg_left D.length_sum_le_one hε
  have h2:=branch_covered_increment hf D
  linarith

/-- Positive length of actual high-slope affine intervals. Normal
intervals contribute only s; no gain counted on them. -/
theorem branch_good_length {f:ℝ→ℝ}{s t ε:ℝ}(hs:0≤s)(hst:s<t)(ht2:t≤2)
    (hε:0≤ε)(hεs:ε≤(t-s)/24)(hLip:LipschitzWith 2 f)
    (hF:t≤f 1-f 0)(D:BranchDecomposition f s ε):
    (t-s)/8≤∑i∈Finset.univ.filter (fun i=>D.good i=true∧(s+t)/2≤D.u i),(D.b i-D.a i):=by
  let S:=Finset.univ.filter (fun i=>D.good i=true∧(s+t)/2≤D.u i)
  let T:=Finset.univ.filter (fun i=>¬(D.good i=true∧(s+t)/2≤D.u i))
  have hS:∀i∈S,D.u i≤2:=fun i _=>(D.slopes i).2
  have hT:∀i∈T,D.u i≤(s+t)/2:=by
    intro i hi
    have h:¬(D.good i=true∧(s+t)/2≤D.u i):=(Finset.mem_filter.mp hi).2
    cases hG:D.good i with
    |true=>by_contra! hh; exact h ⟨hG,hh.le⟩
    |false=>rw [(D.normal i hG).1]; linarith
  have hSum:∑i,D.u i*(D.b i-D.a i)≤
      2*(∑i∈S,(D.b i-D.a i))+((s+t)/2)*(∑i∈T,(D.b i-D.a i)):=by
    rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun i=>D.good i=true∧(s+t)/2≤D.u i)]
    change (∑i∈S,_)+(∑i∈T,_)≤_
    rw [Finset.mul_sum,Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hS i hi) (sub_nonneg.mpr (D.bounds i).2.1.le))
      (Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_right (hT i hi) (sub_nonneg.mpr (D.bounds i).2.1.le))
  have hTsum:∑i∈T,(D.b i-D.a i)≤1:= (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi hj=>sub_nonneg.mpr (D.bounds i).2.1.le)).trans D.length_sum_le_one
  have hTcoef:=mul_le_mul_of_nonneg_left hTsum (show 0≤(s+t)/2 by linarith)
  have hh:=branch_slope_sum hε hLip D
  linarith

end
end R532.OS29
