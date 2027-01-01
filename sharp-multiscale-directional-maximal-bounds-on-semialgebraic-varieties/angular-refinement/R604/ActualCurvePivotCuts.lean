module
public import R604.ActualCurveScalarAlgebra
public import R604.ActualCurveScalarSign
public import R604.ActualCurveFiniteCutCover
public import R604.ActualUnivariateSample

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def curvePivotCutBudget (n D:ℕ):ℕ:=
  (cadQEBudget 1 D)^2+
  n*scalarLogderCutBudget D+
  n*(cadQEBudget 1 (D+2))^2+
  n*n*(cadExistBlockBudget 1 2 (2*D+4))^2

theorem curveExpr_same_Ioo (A:SAExpr 1){a c u v:ℝ}
    (hu:u∈Ioo a c)(hv:v∈Ioo a c)
    (hNo:∀t∈Ioo a c,t∉A.realCut):
    A.holds (scalarPoint u)↔A.holds (scalarPoint v):=by
  apply A.same_on_cut_free_unordered
  intro t ht
  change min u v≤t∧t≤max u v at ht
  exact hNo t ⟨(lt_min hu.1 hv.1).trans_le ht.1,ht.2.trans_lt (max_lt hu.2 hv.2)⟩

/-- One uniform finite cut for the exact coordinate graphs, signs, and
all ordered greatest-component predicates. No regularity of the
input graph is assumed. Each cut-free interval meeting the domain
lies entirely in the domain and has a single fixed pivot unless
the whole vector vanishes. -/
theorem actual_curve_pivot_cuts {n D:ℕ}(hn:0<n){S:Set ℝ}(f:Fin n→ℝ→ℝ)
    (A:Fin n→SAExpr 2)(hAS:∀i,(A i).size≤D)(hAD:∀i,(A i).degree≤D)
    (hA:∀i,CurveScalarFormula S (f i) (A i)):
    ∃T:Finset ℝ,T.card≤curvePivotCutBudget n D∧
      ∀a c:ℝ,a<c→(∃t∈Ioo a c,t∈S)→(∀t∈Ioo a c,t∉T)→
        Ioo a c⊆S∧
        (∀i,ScalarLogderPrepared (f i) (Ioo a c) (markerDistance a c) D)∧
        ((∀t∈Ioo a c,∀i,f i t=0)∨
          ∃i:Fin n,∃σ:ℝ,|σ|=1∧
            ∀t∈Ioo a c,0<σ*f i t∧∀j,|f j t|≤|f i t|):=by
  let i₀:Fin n:=⟨0,hn⟩
  let B:=curveScalarDomainFormula (A i₀) (hAS i₀) (hAD i₀)
  have hB:=cadExistsFormula_bound (A i₀) (hAS i₀) (hAD i₀)
  have hBC:B.realCut.card≤(cadQEBudget 1 D)^2:=by
    exact B.realCut_card.trans (by simpa [B,curveScalarDomainFormula,pow_two] using Nat.mul_le_mul hB.1 hB.2)
  choose T hTS hT0 hTa hTprep using
    fun i=>actual_scalar_analytic_logder (curveScalarFormula_complexity (A i) (hAS i) (hAD i) (hA i))
  choose P hPS hPD hP using
    fun i=>actual_curve_scalar_positive_formula (A i) (hAS i) (hAD i) (hA i)
  choose Q hQS hQD hQ using
    fun ij:Fin n×Fin n=>actual_curve_scalar_abs_le_formula (A ij.1) (A ij.2)
      (hAS ij.1) (hAD ij.1) (hAS ij.2) (hAD ij.2) (hA ij.1) (hA ij.2)
  let U:Finset ℝ:=B.realCut∪
    ((Finset.univ:Finset (Fin n)).biUnion T∪
    ((Finset.univ:Finset (Fin n)).biUnion (fun i=>(P i).realCut)∪
    (Finset.univ:Finset (Fin n×Fin n)).biUnion (fun ij=>(Q ij).realCut)))
  have hUT:∀i,T i⊆U:=by intro i t ht;simp [U]; exact Or.inr (Or.inl ⟨i,ht⟩)
  have hUP:∀i,(P i).realCut⊆U:=by intro i t ht;simp [U]; exact Or.inr (Or.inr (Or.inl ⟨i,ht⟩))
  have hUQ:∀ij,(Q ij).realCut⊆U:=by intro ij t ht;simp [U]; exact Or.inr (Or.inr (Or.inr ⟨ij.1,ij.2,ht⟩))
  have hUB:B.realCut⊆U:=Finset.subset_union_left
  have hCardT:((Finset.univ:Finset (Fin n)).biUnion T).card≤n*scalarLogderCutBudget D:=by
    apply Finset.card_biUnion_le.trans
    calc _≤∑i:Fin n,scalarLogderCutBudget D:=Finset.sum_le_sum fun i _=>hTS i
         _=_:=by simp
  have hCardP:((Finset.univ:Finset (Fin n)).biUnion (fun i=>(P i).realCut)).card≤n*(cadQEBudget 1 (D+2))^2:=by
    apply Finset.card_biUnion_le.trans
    calc _≤∑i:Fin n,(cadQEBudget 1 (D+2))^2:=Finset.sum_le_sum fun i _=>
          (P i).realCut_card.trans (by simpa [pow_two] using Nat.mul_le_mul (hPS i) (hPD i))
         _=_:=by simp
  have hCardQ:((Finset.univ:Finset (Fin n×Fin n)).biUnion (fun i=>(Q i).realCut)).card≤n*n*(cadExistBlockBudget 1 2 (2*D+4))^2:=by
    apply Finset.card_biUnion_le.trans
    calc _≤∑i:Fin n×Fin n,(cadExistBlockBudget 1 2 (2*D+4))^2:=Finset.sum_le_sum fun i _=>
          (Q i).realCut_card.trans (by simpa [pow_two] using Nat.mul_le_mul (hQS i) (hQD i))
         _=_:=by simp
  refine ⟨U,?_,?_⟩
  · unfold U curvePivotCutBudget
    apply (Finset.card_union_le _ _).trans
    have H := Nat.add_le_add hBC ((Finset.card_union_le _ _).trans (Nat.add_le_add hCardT
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hCardP hCardQ))))
    simpa only [Nat.add_assoc] using H
  · intro a c hac ⟨t₀,ht₀,htS⟩ hNo
    have hI:Ioo a c⊆S:=by
      intro t ht
      have H:=curveExpr_same_Ioo B ht₀ ht (fun z hz H=>hNo z hz (hUB H))
      exact (curveScalarDomainFormula_exact (A i₀) (hAS i₀) (hAD i₀) (hA i₀) t).mp
        (H.mp ((curveScalarDomainFormula_exact (A i₀) (hAS i₀) (hAD i₀) (hA i₀) t₀).mpr htS))
    have hPrep:∀i,ScalarLogderPrepared (f i) (Ioo a c) (markerDistance a c) D:=
      fun i=>hTprep i a c hac hI (fun t ht H=>hNo t ht (hUT i H))
    refine ⟨hI,hPrep,?_⟩
    by_cases hZero:∀i,f i t₀=0
    · left
      intro t ht i
      rcases (hPrep i).2 with H|⟨H,_⟩
      · exact H t ht
      · exact (H t₀ ht₀ (hZero i)).elim
    · right
      obtain ⟨i,hi,hiMax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n))
        (fun i=>|f i t₀|) ⟨i₀,Finset.mem_univ _⟩
      have hiNZ:f i t₀≠0:=by
        intro H
        apply hZero
        intro j
        have hj:=hiMax j (Finset.mem_univ _)
        rw [H,abs_zero] at hj
        exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
      have hNZ:∀t∈Ioo a c,f i t≠0:=by
        rcases (hPrep i).2 with H|⟨H,_⟩
        · exact (hiNZ (H t₀ ht₀)).elim
        · exact H
      have hMax:∀t∈Ioo a c,∀j,|f j t|≤|f i t|:=by
        intro t ht j
        have H:=curveExpr_same_Ioo (Q (j,i)) ht₀ ht (fun z hz H=>hNo z hz (hUQ (j,i) H))
        exact ((hQ (j,i) t).mp (H.mp ((hQ (j,i) t₀).mpr ⟨htS,hiMax j (Finset.mem_univ _)⟩))).2
      by_cases hPos:0<f i t₀
      · refine ⟨i,1,by norm_num,fun t ht=>⟨?_,hMax t ht⟩⟩
        rw [one_mul]
        exact ((hP i t).mp ((curveExpr_same_Ioo (P i) ht₀ ht
          (fun z hz H=>hNo z hz (hUP i H))).mp ((hP i t₀).mpr ⟨htS,hPos⟩))).2
      · refine ⟨i,-1,by norm_num,fun t ht=>⟨?_,hMax t ht⟩⟩
        rw [neg_one_mul,neg_pos]
        apply lt_of_le_of_ne _ (hNZ t ht)
        apply le_of_not_gt
        intro H
        exact hPos ((hP i t₀).mp ((curveExpr_same_Ioo (P i) ht₀ ht
          (fun z hz H=>hNo z hz (hUP i H))).mpr ((hP i t).mpr ⟨hI ht,H⟩))).2

end
end R604
