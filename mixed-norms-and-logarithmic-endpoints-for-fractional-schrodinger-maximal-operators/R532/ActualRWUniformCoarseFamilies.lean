module
public import R532.ActualRWCoarseLargeRefinement

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwUniform_coarse_incidence (R:Finset ((ℤ×ℤ)×(ℤ×ℤ)))(hR:R.Nonempty)
    (V S n:ℕ)(hV:0< V)(hS:0< S):
    ∃P⊆R.image Prod.fst,∃R'⊆R,R'.Nonempty∧ R'= R.filter (fun x=> x.1∈P)∧ R'.image Prod.fst= P∧
      R.card≤(2*(Nat.log 2 R.card+1))^(n+2)*R'.card∧
      ∀k≤ n,rwUniformAt P (V*S^k):= by
  let W(j:ℕ):ℕ:= if j=0 then 1 else V*S^(j-1)
  have hW:∀j,0< W j:= by intro j;by_cases h:j=0 <;> simp [W,h,hV,hS]
  have h0:W 0=1:= by simp [W]
  have hDiv:∀i j,i≤ j→ W i∣W j:= by
    intro i j hij
    by_cases hi:i=0
    · subst i;simp [W]
    · have hj:j≠0:= by omega
      have hh:i-1≤ j-1:= by omega
      simp only [W,if_neg hi,if_neg hj]
      exact Nat.mul_dvd_mul_left V (pow_dvd_pow S hh)
  obtain ⟨P,hP,R',hR',hRne,hRe,hImg,hLoss,hU⟩:= rwUniform_nested_incidence R hR W hW h0 hDiv (n+1)
  refine ⟨P,hP,R',hR',hRne,hRe,hImg,hLoss,?_⟩
  intro k hk
  have H:= hU (k+1) (by omega)
  simpa [W] using H

def rwNice_restrict_points_zero {δ s C:ℝ}(D:RWNiceData δ s 0 C)(P:Finset (ℤ×ℤ))
    (hP:P⊆D.P)(hPne:P.Nonempty)(hC:1≤ C): RWNiceData δ s 0 C where
  P:= P
  R:= D.R.filter (fun x=> x.1∈P)
  M:= D.M
  P_nonempty:= hPne
  M_pos:= D.M_pos
  points_unit:= fun p hp=> D.points_unit p (hP hp)
  incidence:= fun x hx=>⟨(Finset.mem_filter.mp hx).2,(D.incidence x (Finset.mem_filter.mp hx).1).2⟩
  slope:= fun t ht=> D.slope t (Finset.image_subset_image (Finset.filter_subset _ _) ht)
  degree:= by
    intro p hp
    have he:((D.R.filter (fun x=> x.1∈P)).filter (fun x=> x.1= p))= D.R.filter (fun x=> x.1= p):= by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hp⟩,h.2⟩⟩
    rw [he,D.degree p (hP hp)]
  pointGrowth:= by
    intro S hS hW q
    rw [Real.rpow_zero,mul_one]
    exact (by exact_mod_cast Finset.card_filter_le (s:= P) (fun p=> rwParent S p= q) : (_:ℝ)≤ (P.card:ℝ)).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg P.card))
  tubeGrowth:= by
    intro p hp S hS hW q
    have hSub:((D.R.filter (fun x=> x.1∈P)).filter (fun x=> x.1= p∧ rwParent S x.2= q))⊆
        D.R.filter (fun x=> x.1= p∧ rwParent S x.2= q):=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ)≤ _).trans (D.tubeGrowth p (hP hp) S hS hW q)

/-- Compare actual counts on a retained coarse lift against a final
retained point subset. Equal original physical fiber cardinalities
are sufficient even when the two subsets are not uniform together. -/
theorem rwUniform_transfer_from_lift (P Q F:Finset (ℤ×ℤ))(W:ℕ)
    (hQ:Q⊆P)(hF:F⊆Q)(hFne:F.Nonempty)(hU:rwUniformAt P W)
    {K A δ:ℝ}(hK:0≤ K)(hA:0≤ A)(hδ:0≤δ)(hLoss:(P.card:ℝ)≤ K*F.card)(t:ℤ×ℤ)
    (hRich:(rwTubePointCount (Q.image (rwParent W)) δ t:ℝ)≤ A*δ*(Q.image (rwParent W)).card):
    (rwTubePointCount (F.image (rwParent W)) δ t:ℝ)≤ K*A*δ*(F.image (rwParent W)).card:= by
  have HF:= rwUniformAt_parent_card_ratio P F W (hF.trans hQ) hU
  have HF':(F.card:ℝ)*(P.image (rwParent W)).card≤(P.card:ℝ)*(F.image (rwParent W)).card:= by exact_mod_cast HF
  have hFpos:0<(F.card:ℝ):= by exact_mod_cast Finset.card_pos.mpr hFne
  have hBound:((P.image (rwParent W)).card:ℝ)≤ K*(F.image (rwParent W)).card:= by
    apply le_of_mul_le_mul_left _ hFpos
    exact HF'.trans ((mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _)).trans_eq (by ring))
  have hSub:((Q.image (rwParent W)).card:ℝ)≤(P.image (rwParent W)).card:= by
    exact_mod_cast Finset.card_le_card (Finset.image_subset_image hQ)
  have hTube:(rwTubePointCount (F.image (rwParent W)) δ t:ℝ)≤ rwTubePointCount (Q.image (rwParent W)) δ t:= by
    unfold rwTubePointCount
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.image_subset_image hF))
  exact hTube.trans (hRich.trans ((mul_le_mul_of_nonneg_left (hSub.trans hBound) (mul_nonneg hA hδ)).trans_eq (by ring)))

end
end R532
