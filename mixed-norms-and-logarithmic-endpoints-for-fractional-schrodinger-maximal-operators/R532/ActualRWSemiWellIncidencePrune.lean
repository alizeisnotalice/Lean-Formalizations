module
public import R532.ActualRWSemiWellOriginal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwIncident_four {δ:ℝ}(hδ:0<δ){p t:ℤ×ℤ}(h:rwIncident δ p t):
    rwFourIncidence δ p t:=by
  obtain ⟨z,⟨q,hq,rfl⟩,ht⟩:=h
  intro z hz
  obtain ⟨v,hv,rfl⟩:=hz
  apply Metric.thickening_subset_cthickening
  apply Metric.mem_thickening_iff.mpr
  exact ⟨rwComplexPoint q,ht,(rwCell_diameter hδ hv hq).trans (by linarith)⟩

def rwAssignedParents (V:ℕ)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(t:ℤ×ℤ):Finset (ℤ×ℤ):=
  (R.filter (fun x=>x.2=t)).image (fun x=>rwParent V x.1)

theorem rwAssignedParents_rich {δ:ℝ}(hδ:0<δ)(V:ℕ)(P:Finset (ℤ×ℤ))(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hR:∀x∈R,x.1∈P∧ rwIncident δ x.1 x.2)(t:ℤ×ℤ):
    rwAssignedParents V R t⊆rwFourRichParents P (fun _=>1) δ V 1 t:=by
  intro q hq
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨haR,hat⟩:=Finset.mem_filter.mp ha
  obtain ⟨hp,hi⟩:=hR a haR
  rw [hat] at hi
  have hFour:=rwIncident_four hδ hi
  have hP:a.1∈P.filter (fun p=>rwParent V p=rwParent V a.1∧ rwFourIncidence δ p t):=
    Finset.mem_filter.mpr ⟨hp,rfl,hFour⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,?_⟩
  unfold rwFourCoarseMass
  exact Finset.single_le_sum (fun _ _=>zero_le_one) hP

theorem rwAssignedParents_degree_bound (V:ℕ)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(t:ℤ×ℤ)(B:ℕ)
    (hB:∀q,(R.filter (fun x=>x.2=t∧ rwParent V x.1=q)).card≤ B):
    (R.filter (fun x=>x.2=t)).card≤ B*(rwAssignedParents V R t).card:=by
  let F:=R.filter (fun x=>x.2=t)
  let f:((ℤ×ℤ)×(ℤ×ℤ))→ℤ×ℤ:=fun x=>rwParent V x.1
  have hEq(q:ℤ×ℤ):F.filter (fun x=>f x=q)=R.filter (fun x=>x.2=t∧ rwParent V x.1=q):=by
    ext x;simp only [F,f,Finset.mem_filter,and_assoc]
  change F.card≤ B*(F.image f).card
  rw [Finset.card_eq_sum_card_image f F]
  calc
    _ ≤ ∑ q ∈ F.image f, B := Finset.sum_le_sum (fun q hq=>by rw [hEq]; exact hB q)
    _ = _ := by simp [mul_comm]

theorem rwAssignedParents_nonempty (V:ℕ)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ))){t:ℤ×ℤ}
    (ht:t∈R.image Prod.snd):(rwAssignedParents V R t).Nonempty:=by
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ht
  exact ⟨rwParent V x.1,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩

/-- Richness pigeonhole using actual assigned physical incidences.
The multiplicity b=1 suffices for the final Prop4.6 application;
no assertion on unassigned points is needed. -/
theorem rwAssignedParents_rich_class (V:ℕ)(R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR:R.Nonempty)
    (B:ℕ)(hB:∀t∈R.image Prod.snd,∀q,(R.filter (fun x=>x.2=t∧ rwParent V x.1=q)).card≤ B):
    ∃T⊆R.image Prod.snd,∃a:ℕ,0<a∧
      (∀t∈T,a≤(rwAssignedParents V R t).card)∧
      (∀t∈T,(rwAssignedParents V R t).card<2*a)∧
      (R.card:ℝ)≤2*(Nat.log 2 R.card+1)*(B:ℝ)*(a:ℝ)*T.card:=by
  let Ts:=R.image Prod.snd
  let f(t:ℤ×ℤ):ℕ:=Nat.log 2 (rwAssignedParents V R t).card
  let w(t:ℤ×ℤ):ℕ:=(R.filter (fun x=>x.2=t)).card
  let I:=Finset.range (Nat.log 2 R.card+1)
  have hf:∀t∈Ts,f t∈I:=by
    intro t ht
    have H:(rwAssignedParents V R t).card≤ R.card:=(Finset.card_image_le).trans (Finset.card_filter_le _ _)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right H))
  have hSum:∑t∈Ts,w t=R.card:=(Finset.card_eq_sum_card_image Prod.snd R).symm
  let W(i:ℕ):ℕ:=∑t∈Ts.filter (fun t=>f t=i),w t
  have hWS:∑i∈I,W i=R.card:=by rw [show (∑i∈I,W i)=∑t∈Ts,w t from Finset.sum_fiberwise_of_maps_to hf w,hSum]
  have hI:I.Nonempty:=Finset.nonempty_range_iff.mpr (by dsimp[I];omega)
  obtain ⟨i,hi,hMax⟩:=Finset.exists_max_image I W hI
  let T:=Ts.filter (fun t=>f t=i)
  let a:ℕ:=2^i
  have ha:0<a:=by dsimp[a];positivity
  have hA:∀t∈T,a≤(rwAssignedParents V R t).card∧(rwAssignedParents V R t).card<2*a:=by
    intro t ht
    obtain ⟨htT,hti⟩:=Finset.mem_filter.mp ht
    have hPos:=Finset.card_pos.mpr (rwAssignedParents_nonempty (V:=V) (R:=R) htT)
    have h₁:=Nat.pow_log_le_self 2 hPos.ne'
    have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (rwAssignedParents V R t).card
    change 2^(f t)≤_ at h₁
    change _<2^(f t+1) at h₂
    rw [hti] at h₁ h₂
    exact ⟨h₁,h₂.trans_le (by dsimp[a];rw [pow_succ,mul_comm])⟩
  refine ⟨T,Finset.filter_subset _ _,a,ha,fun t ht=>(hA t ht).1,fun t ht=>(hA t ht).2,?_⟩
  have hBound:R.card≤ I.card*W i:=by rw [←hWS];exact (Finset.sum_le_sum hMax).trans_eq (by simp)
  have hWi:W i≤2*B*a*T.card:=by
    change (∑t∈T,w t)≤_
    calc
      _≤∑t∈T,2*B*a:=Finset.sum_le_sum (fun t ht=>by
        have hD:=rwAssignedParents_degree_bound V R t B (hB t (Finset.mem_filter.mp ht).1)
        exact hD.trans ((Nat.mul_le_mul_left B (hA t ht).2.le).trans_eq (by ring)))
      _=_:=by simp [mul_comm]
  have H:=hBound.trans (Nat.mul_le_mul_left _ hWi)
  have H':R.card≤2*(Nat.log 2 R.card+1)*B*a*T.card:=by
    dsimp[I] at H
    rw [Finset.card_range] at H
    nlinarith only [H]
  exact_mod_cast H'

end
end R532
