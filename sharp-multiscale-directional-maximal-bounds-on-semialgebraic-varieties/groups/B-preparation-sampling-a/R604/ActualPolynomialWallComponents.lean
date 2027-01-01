module
public import R604.ActualWallCriticalBox

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem finite_uniform_positive {ι:Type*}(I:Finset ι)(f:ι→ℝ)(h:∀i∈I,0<f i):
    ∃ε:ℝ,0<ε∧∀i∈I,ε≤f i:=by
  classical
  induction I using Finset.induction_on with
  | empty=>exact ⟨1,zero_lt_one,by simp⟩
  | insert j I hj ih=>
    obtain ⟨ε,hε,H⟩:=ih (fun i hi=>h i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε (f j),lt_min hε (h j (Finset.mem_insert_self _ _)),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (H i hi)

/-- Select a common positive coercive penalty and large box for any
finite roster of points on the true nonzero polynomial set. -/
theorem actual_wall_finite_witness_parameters {ι:Type*}[Fintype ι]{n L:ℕ}
    (P:MvPolynomial (Fin n) ℝ)(r:ι→Ambient n)(hr:∀i,saEval P (r i)≠0):
    ∃ε R:ℝ,0<ε∧1≤R∧(polynomialAbsCoeffSum P)^2<ε*R^2∧
      ∀i,r i∈criticalClosedBox n R∧0<saEval (penalizedWallPolynomial P L ε) (r i):=by
  let a:ι→ℝ:=fun i=>(saEval P (r i))^2/
    (2*((∑j:Fin n,(r i j)^(2*L+2))+1))
  have ha:∀i,0<a i:=by
    intro i
    apply div_pos (sq_pos_of_ne_zero (hr i))
    have H:=pureEvenPenalty_nonneg L (r i)
    positivity
  obtain ⟨ε,hε,H⟩:=finite_uniform_positive Finset.univ a (fun i _=>ha i)
  let V:=∑i:ι,∑j:Fin n,|r i j|
  let C:ℝ:=(polynomialAbsCoeffSum P)^2
  let R:ℝ:=1+V+C/ε
  have hV:0≤V:=Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
  have hC:0≤C:=sq_nonneg _
  have hDiv:0≤C/ε:=div_nonneg hC hε.le
  have hR:1≤R:=by unfold R;linarith
  have hR':C/ε<R:=by unfold R;linarith
  have hRε:C<ε*R:=by
    have h: C < R*ε:=(div_lt_iff₀ hε).mp hR'
    linarith
  have hRdom:C<ε*R^2:=by
    have H1:R≤R^2:=by nlinarith
    exact hRε.trans_le (mul_le_mul_of_nonneg_left H1 hε.le)
  refine ⟨ε,R,hε,hR,hRdom,?_⟩
  intro i
  refine ⟨?_,?_⟩
  · intro j
    have H1:|r i j|≤∑k:Fin n,|r i k|:=
      Finset.single_le_sum (f:=fun k:Fin n=>|r i k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    have H2:(∑k:Fin n,|r i k|)≤V:=
      Finset.single_le_sum (f:=fun l:ι=>∑k:Fin n,|r l k|)
        (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)) (Finset.mem_univ i)
    exact (H1.trans H2).trans (by unfold R;linarith)
  · rw [penalizedWallPolynomial_eval]
    let W:=∑j:Fin n,(r i j)^(2*L+2)
    have hW:0≤W:=pureEvenPenalty_nonneg L (r i)
    have hE:=H i (Finset.mem_univ i)
    change ε≤(saEval P (r i))^2/(2*(W+1)) at hE
    have hP':ε*(2*(W+1))≤(saEval P (r i))^2:=
      (le_div_iff₀ (by positivity)).mp hE
    nlinarith

theorem actual_wall_component_finite_subset_count {n L:ℕ}
    (P:MvPolynomial (Fin n) ℝ)(hP:P.totalDegree≤L)
    (T:Set (actualTopologicalComponents {x:Ambient n|saEval P x≠0}))[Fintype T]:
    Fintype.card T≤(2*L+1)^n:=by
  let U: Set (Ambient n):={x|saEval P x≠0}
  have hRep:∀K:T,∃x∈U,K.val.val=connectedComponentIn U x:=fun K=>K.val.property
  choose r hr hR using hRep
  obtain ⟨ε,R,hε,hR1,hDom,hW⟩:=
    actual_wall_finite_witness_parameters (L:=L) P r hr
  let C: Set (Ambient n):={x|IsLocalMax (saEval (penalizedWallPolynomial P L ε)) x}
  have hHit:∀K:T,∃y∈K.val.val,y∈C:=by
    intro K
    obtain ⟨y,hy,hM⟩:=actual_wall_component_critical P hP ε R hε hR1 hDom
      (r K) (hr K) (hW K).1 (hW K).2
    exact ⟨y,hR K ▸ hy,hM⟩
  choose y hy hcrit using hHit
  let f:T→C:=fun K=>⟨y K,hcrit K⟩
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    apply Subtype.ext
    have he:y K=y K':=congrArg (fun z:C=>z.val) h
    have h1:y K∈connectedComponentIn U (r K):=hR K ▸ hy K
    have h2:y K∈connectedComponentIn U (r K'):=he.symm ▸ (hR K' ▸ hy K')
    rw [hR K,hR K',connectedComponentIn_eq h1,connectedComponentIn_eq h2]
  have H:=actual_penalizedWall_critical_count P L ε hP hε
  haveI:Finite C:=H.1
  rw [←Nat.card_eq_fintype_card]
  exact (Nat.card_le_card_of_injective f hf).trans H.2

/-- Actual sharp-order full-dimensional polynomial complement component
upper bound, for arbitrary real coefficients. Uses real compact maxima
and elementary pure-power point counting, not Bézout or a component axiom. -/
theorem actual_polynomial_wall_components {n L:ℕ}(P:MvPolynomial (Fin n) ℝ)
    (hP:P.totalDegree≤L):
    let U:={x:Ambient n|saEval P x≠0}
    Finite (actualTopologicalComponents U)∧
      Nat.card (actualTopologicalComponents U)≤(2*L+1)^n:=by
  classical
  let U: Set (Ambient n):={x|saEval P x≠0}
  let C:=actualTopologicalComponents U
  have hFin:(Set.univ:Set C).Finite:=by
    by_contra h
    have hInf:(Set.univ:Set C).Infinite:=h
    obtain ⟨T,_,hTf,hCard⟩:=hInf.exists_subset_ncard_eq ((2*L+1)^n+1)
    letI:Fintype T:=hTf.fintype
    have H:=actual_wall_component_finite_subset_count P hP T
    rw [←Nat.card_eq_fintype_card] at H
    change T.ncard≤(2*L+1)^n at H
    omega
  haveI:Finite (Set.univ:Set C):=hFin.to_subtype
  haveI:Finite C:=Finite.of_injective (fun x:C=>(⟨x,Set.mem_univ x⟩:(Set.univ:Set C))) (fun _ _ h=>congrArg Subtype.val h)
  letI:Fintype C:=Fintype.ofFinite C
  letI:Fintype (Set.univ:Set C):=hFin.fintype
  have H:=actual_wall_component_finite_subset_count P hP (Set.univ:Set C)
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.Set.univ C)).symm.le.trans H

end
end R604
