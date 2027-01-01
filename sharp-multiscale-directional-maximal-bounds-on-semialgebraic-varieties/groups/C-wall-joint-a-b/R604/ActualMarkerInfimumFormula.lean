module
public import R604.ActualSamplingRootGraphCover
public import R604.ActualPhysicalRootMarkers
public import R604.ActualBooleanColumnChange

@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def cutTupleGT {n k:ℕ}(i j:Fin k):SAExpr (n+k):=.gtZero (cadTupleVar j-cadTupleVar i)

theorem cutTupleGT_exact {n k:ℕ}(y:Ambient n)(v:Fin k→ℝ)(i j:Fin k):
    (cutTupleGT (n:=n) i j).holds (cadTuplePoint y v)↔v i<v j:=by
  change 0<saEval (cadTupleVar j-cadTupleVar i) (cadTuplePoint y v)↔_
  have hEq:saEval (cadTupleVar j-cadTupleVar i) (cadTuplePoint y v)=saEval (cadTupleVar j) (cadTuplePoint y v)-saEval (cadTupleVar i) (cadTuplePoint y v):=by simp [saEval]
  rw [hEq,cadTupleVar_eval,cadTupleVar_eval,sub_pos]

theorem cutTupleGT_bound {n k:ℕ}(i j:Fin k):
    (cutTupleGT (n:=n) i j).size≤1∧(cutTupleGT (n:=n) i j).degree≤1:=by
  unfold cutTupleGT
  exact ⟨le_rfl,(MvPolynomial.totalDegree_sub _ _).trans (max_le (cadTupleVar_degree _) (cadTupleVar_degree _))⟩

def cadMarkerBetweenRaw {n:ℕ}(R:SAExpr (n+1)):SAExpr (n+3):=
  .conj (R.subst (cadTupleSelect (k:=3) ![2])) (.conj (cutTupleGT 0 2) (cutTupleGT 2 1))

theorem cadMarkerBetweenRaw_exact {n:ℕ}(R:SAExpr (n+1))(y:Ambient n)(z q u:ℝ):
    (cadMarkerBetweenRaw R).holds (cadTuplePoint y ![z,q,u])↔
      R.holds (concatAmbient y (scalarPoint u))∧z<u∧u<q:=by
  unfold cadMarkerBetweenRaw
  simp only [SAExpr.holds,cadTupleSelectExpr_exact,cutTupleGT_exact]
  have h:(![z,q,u]:Fin 3→ℝ)∘(![2]:Fin 1→Fin 3)=![u]:=by funext i;fin_cases i;rfl
  rw [h]
  have he:cadTuplePoint y ![u]=concatAmbient y (scalarPoint u):=by
    unfold cadTuplePoint;congr 1;ext i;fin_cases i;rfl
  rw [he]
  rfl

theorem cadMarkerBetweenRaw_bound {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D):
    (cadMarkerBetweenRaw R).size≤D+4∧(cadMarkerBetweenRaw R).degree≤D+4:=by
  have hP: (R.subst (cadTupleSelect (k:=3) ![2])).degree≤D:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=3) ![2]) R).trans (by simpa using hD)
  unfold cadMarkerBetweenRaw
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  have h1:=cutTupleGT_bound (n:=n) (k:=3) 0 2
  have h2:=cutTupleGT_bound (n:=n) (k:=3) 2 1
  exact ⟨by omega,max_le (hP.trans (by omega)) (max_le (h1.2.trans (by omega)) (h2.2.trans (by omega)))⟩

def cadMarkerBetween {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D):SAExpr (n+2):=
  cadExistsFormula (cadMarkerBetweenRaw R) (cadMarkerBetweenRaw_bound R hS hD).1 (cadMarkerBetweenRaw_bound R hS hD).2

theorem cadMarkerBetween_exact {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D)
    (y:Ambient n)(z q:ℝ):
    (cadMarkerBetween R hS hD).holds (cadTuplePoint y ![z,q])↔
      ∃u:ℝ,R.holds (concatAmbient y (scalarPoint u))∧z<u∧u<q:=by
  unfold cadMarkerBetween
  rw [cadExistsFormula_exact]
  apply exists_congr
  intro u
  rw [cadTuplePoint_append]
  have h:Fin.lastCases u (![z,q]:Fin 2→ℝ)=![z,q,u]:=by funext i;fin_cases i <;> rfl
  rw [h,cadMarkerBetweenRaw_exact]

def cadMarkerInfRaw {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D):SAExpr (n+4):=
  let P:=cutTupleGT (n:=n) (k:=4) 2 3
  let Q:=SAExpr.disj (cutTupleGT (n:=n) (k:=4) 0 3)
      ((cadMarkerBetween R hS hD).subst (cadTupleSelect (k:=4) ![1,3]))
  .conj (.disj (.neg P) Q) (.disj (.neg Q) P)

theorem cadMarkerInfRaw_exact {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D)
    (y:Ambient n)(c z h q:ℝ):
    (cadMarkerInfRaw R hS hD).holds (cadTuplePoint y ![c,z,h,q])↔
      (h<q↔c<q∨∃u:ℝ,R.holds (concatAmbient y (scalarPoint u))∧z<u∧u<q):=by
  simp only [cadMarkerInfRaw,SAExpr.holds,cutTupleGT_exact,cadTupleSelectExpr_exact]
  have hT:(![c,z,h,q]:Fin 4→ℝ)∘(![1,3]:Fin 2→Fin 4)=![z,q]:=by funext i;fin_cases i <;> rfl
  rw [hT,cadMarkerBetween_exact]
  change (¬h<q∨c<q∨_)∧(¬(c<q∨_)∨h<q)↔_
  constructor
  · rintro ⟨hp,hq⟩
    exact ⟨fun hh=>hp.resolve_left (not_not.mpr hh),fun hh=>hq.resolve_left (not_not.mpr hh)⟩
  · intro H
    exact ⟨(em (h<q)).elim (fun h=>Or.inr (H.mp h)) Or.inl,(em (c<q∨∃u:ℝ,R.holds (concatAmbient y (scalarPoint u))∧z<u∧u<q)).elim (fun h=>Or.inr (H.mpr h)) Or.inl⟩

def cadMarkerInfRawBudget (n D:ℕ):ℕ:=2*cadQEBudget (n+2) (D+4)+12

theorem cadMarkerInfRaw_bound {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D):
    (cadMarkerInfRaw R hS hD).size≤cadMarkerInfRawBudget n D∧(cadMarkerInfRaw R hS hD).degree≤cadMarkerInfRawBudget n D:=by
  have HB:=cadExistsFormula_bound (cadMarkerBetweenRaw R) (cadMarkerBetweenRaw_bound R hS hD).1 (cadMarkerBetweenRaw_bound R hS hD).2
  let M:=cadQEBudget (n+2) (D+4)
  have HS:(cadMarkerBetween R hS hD).size≤M:=HB.1
  have HD:(cadMarkerBetween R hS hD).degree≤M:=HB.2
  have hsub:((cadMarkerBetween R hS hD).subst (cadTupleSelect (k:=4) ![1,3])).degree≤M:=
    (SAExpr.subst_degree _ (cadTupleSelect_degree (k:=4) ![1,3]) _).trans (by simpa using HD)
  unfold cadMarkerInfRaw cadMarkerInfRawBudget
  simp only [SAExpr.size,SAExpr.degree,SAExpr.subst_size]
  have h1:=cutTupleGT_bound (n:=n) (k:=4) 2 3
  have h2:=cutTupleGT_bound (n:=n) (k:=4) 0 3
  dsimp [cutTupleGT] at h1 h2
  constructor
  · unfold cutTupleGT
    simp only [SAExpr.size]
    omega
  · unfold cutTupleGT
    simp only [SAExpr.degree]
    apply max_le (max_le (h1.2.trans (by omega)) (max_le (h2.2.trans (by omega)) (hsub.trans (by omega)))) (max_le (max_le (h2.2.trans (by omega)) (hsub.trans (by omega))) (h1.2.trans (by omega)))

def cadMarkerInfFormula {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D):SAExpr (n+3):=
  cadForallFormula (cadMarkerInfRaw R hS hD) (cadMarkerInfRaw_bound R hS hD).1 (cadMarkerInfRaw_bound R hS hD).2

/-- This formula is valid even on null degenerate fibers having infinitely
many roots. In particular, all deterministic sample predicates used for
the conflict count have uniformly bounded Boolean complexity. -/
theorem cadMarkerInfFormula_exact {n D:ℕ}(R:SAExpr (n+1))(hS:R.size≤D)(hD:R.degree≤D)
    (y:Ambient n)(c z h:ℝ):
    (cadMarkerInfFormula R hS hD).holds (cadTuplePoint y ![c,z,h])↔
      h=sInf (insert c {u:ℝ|R.holds (concatAmbient y (scalarPoint u))∧z<u}):=by
  unfold cadMarkerInfFormula
  rw [cadForallFormula_exact]
  let S:=insert c {u:ℝ|R.holds (concatAmbient y (scalarPoint u))∧z<u}
  have hB:BddBelow S:=⟨min c z,fun u hu=>by
    rcases hu with h|h
    · subst u;exact min_le_left _ _
    · exact (min_le_right _ _).trans h.2.le⟩
  have hNE:S.Nonempty:=⟨c,mem_insert_self _ _⟩
  have hLt:∀q:ℝ,sInf S<q↔c<q∨∃u:ℝ,R.holds (concatAmbient y (scalarPoint u))∧z<u∧u<q:=by
    intro q
    rw [csInf_lt_iff hB hNE]
    constructor
    · rintro ⟨u,hu,hq⟩
      rcases hu with hu|hu
      · exact Or.inl (hu ▸ hq)
      · exact Or.inr ⟨u,hu.1,hu.2,hq⟩
    · rintro (hq|⟨u,hu,hzu,huq⟩)
      · exact ⟨c,mem_insert_self _ _,hq⟩
      · exact ⟨u,mem_insert_of_mem _ ⟨hu,hzu⟩,huq⟩
  have hE:∀q:ℝ,(cadMarkerInfRaw R hS hD).holds (concatAmbient (cadTuplePoint y ![c,z,h]) (scalarPoint q))↔(h<q↔sInf S<q):=by
    intro q
    rw [cadTuplePoint_append]
    have H:Fin.lastCases q (![c,z,h]:Fin 3→ℝ)=![c,z,h,q]:=by funext i;fin_cases i <;> rfl
    rw [H,cadMarkerInfRaw_exact,←hLt]
  simp_rw [hE]
  constructor
  · intro H
    exact le_antisymm (le_of_not_gt (fun hh=>lt_irrefl _ ((H h).mpr hh))) (le_of_not_gt (fun hh=>lt_irrefl _ ((H (sInf S)).mp hh)))
  · rintro rfl
    exact fun _=>Iff.rfl

end
end R604
