module
public import R604.ActualFiniteCutConstancy

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

def cutSignAtom (c x:ℝ):SAExpr 1:=
  if x<c then .gtZero (MvPolynomial.C c-MvPolynomial.X 0)
  else if c<x then .gtZero (MvPolynomial.X 0-MvPolynomial.C c)
  else .eqZero (MvPolynomial.X 0-MvPolynomial.C c)

theorem cutSignAtom_exact (c x y:ℝ):
    (cutSignAtom c x).holds (scalarPoint y)↔(y<c↔x<c)∧(c<y↔c<x):=by
  rcases lt_trichotomy x c with h|rfl|h
  · simp [cutSignAtom,h,h.not_gt,SAExpr.holds,scalarPoint,sub_pos]
    exact fun hy=>hy.le
  · simp [cutSignAtom,SAExpr.holds,scalarPoint,sub_eq_zero]
    constructor
    · rintro rfl;exact ⟨le_rfl,le_rfl⟩
    · intro H;exact le_antisymm H.2 H.1
  · simp [cutSignAtom,h,h.not_gt,SAExpr.holds,scalarPoint,sub_pos]
    exact fun hy=>hy.le

theorem cutSignAtom_size (c x:ℝ):(cutSignAtom c x).size=1:=by
  unfold cutSignAtom
  split_ifs <;> rfl

theorem cutSignAtom_degree (c x:ℝ):(cutSignAtom c x).degree≤1:=by
  unfold cutSignAtom
  split_ifs <;> simp only [SAExpr.degree]
  all_goals exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem SAExpr.andList_bound {n:ℕ}(F:List (SAExpr n)){D:ℕ}
    (h:∀a∈F,a.size≤D∧a.degree≤D):
    (SAExpr.andList F).size≤1+F.length*(D+1)∧(SAExpr.andList F).degree≤D:=by
  induction F with
  | nil=>simp [SAExpr.andList,SAExpr.size,SAExpr.degree]
  | cons a F ih=>
    have ha:=h a (by simp)
    have H:=ih (fun b hb=>h b (by simp [hb]))
    simp only [SAExpr.andList,SAExpr.size,SAExpr.degree,List.length_cons,max_le_iff]
    refine ⟨?_,ha.2,H.2⟩
    rw [Nat.succ_mul]
    omega

theorem SAExpr.orList_bound {n:ℕ}(F:List (SAExpr n)){S D:ℕ}
    (h:∀a∈F,a.size≤S∧a.degree≤D):
    (SAExpr.orList F).size≤1+F.length*(S+1)∧(SAExpr.orList F).degree≤D:=by
  induction F with
  | nil=>simp [SAExpr.orList,SAExpr.size,SAExpr.degree]
  | cons a F ih=>
    have ha:=h a (by simp)
    have H:=ih (fun b hb=>h b (by simp [hb]))
    simp only [SAExpr.orList,SAExpr.size,SAExpr.degree,List.length_cons,max_le_iff]
    refine ⟨?_,ha.2,H.2⟩
    rw [Nat.succ_mul]
    omega

def cutSignPattern (T:Finset ℝ)(x:ℝ):SAExpr 1:=
  SAExpr.andList (T.toList.map (fun c=>cutSignAtom c x))

theorem cutSignPattern_exact (T:Finset ℝ)(x y:ℝ):
    (cutSignPattern T x).holds (scalarPoint y)↔cutLabel T x=cutLabel T y:=by
  classical
  simp only [cutSignPattern,SAExpr.andList_exact,List.mem_map,Finset.mem_toList]
  constructor
  · intro h
    have H:∀c∈T,(y<c↔x<c)∧(c<y↔c<x):=fun c hc=>
      (cutSignAtom_exact c x y).mp (h _ ⟨c,hc,rfl⟩)
    have hFilter:T.filter (·<x)=T.filter (·<y):=by
      ext c
      simp only [Finset.mem_filter]
      exact ⟨fun hc=>⟨hc.1,(H c hc.1).2.mpr hc.2⟩,fun hc=>⟨hc.1,(H c hc.1).2.mp hc.2⟩⟩
    have hMem:x∈T↔y∈T:=by
      constructor
      · intro hx
        have Eq:x=y:=by
          have h1:=H x hx
          simp at h1
          exact le_antisymm h1.1 h1.2
        exact Eq ▸ hx
      · intro hy
        have Eq:x=y:=by
          have h1:=H y hy
          simp at h1
          exact le_antisymm h1.2 h1.1
        exact Eq.symm ▸ hy
    unfold cutLabel cutRank
    simp [hFilter,hMem]
  · intro h b hb
    obtain ⟨c,hc,rfl⟩:=hb
    apply (cutSignAtom_exact c x y).mpr
    rcases lt_trichotomy x y with hlt|rfl|hgt
    · have hn:=cutLabel_equal_no_root hlt h
      have hor:c<x∨y<c:=by
        by_contra! hn'
        exact hn c ⟨hn'.1,hn'.2⟩ hc
      rcases hor with h|h
      · simp [h,h.trans hlt, h.not_gt,(h.trans hlt).not_gt]
      · simp [h,hlt.trans h,h.not_gt,(hlt.trans h).not_gt]
    · simp
    · have hn:=cutLabel_equal_no_root hgt h.symm
      have hor:c<y∨x<c:=by
        by_contra! hn'
        exact hn c ⟨hn'.1,hn'.2⟩ hc
      rcases hor with h|h
      · simp [h,h.trans hgt,h.not_gt,(h.trans hgt).not_gt]
      · simp [h,hgt.trans h,h.not_gt,(hgt.trans h).not_gt]

theorem cutSignPattern_bound (T:Finset ℝ)(x:ℝ):
    (cutSignPattern T x).size≤1+2*T.card∧(cutSignPattern T x).degree≤1:=by
  have H:=SAExpr.andList_bound (T.toList.map (fun c=>cutSignAtom c x)) (D:=1) (by
    intro b hb
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hb
    exact ⟨(cutSignAtom_size c x).le,cutSignAtom_degree c x⟩)
  simpa [cutSignPattern,Nat.mul_comm] using H

end
end R604
