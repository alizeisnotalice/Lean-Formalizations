module
public import R532.ActualRWMultiCorrectedRows

@[expose] public section
namespace R532.OS29
open Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 4500000

theorem rwMultiSwap_parent (S:ℕ) (p:GridPoint):
    R532.rwParent S (rwMultiSwap p)=rwMultiSwap (R532.rwParent S p):=rfl

theorem rwMultiSwap_invol (p:GridPoint):rwMultiSwap (rwMultiSwap p)=p:=by
  cases p;rfl

theorem rwMultiSwap_parent_card (S:ℕ) (P:Finset GridPoint) (q:GridPoint):
    (((P.image rwMultiSwap).filter (fun p=>R532.rwParent S p=q)).card)=
      (P.filter (fun p=>R532.rwParent S p=rwMultiSwap q)).card:=by
  have he:(P.image rwMultiSwap).filter (fun p=>R532.rwParent S p=q)=
      (P.filter (fun p=>R532.rwParent S p=rwMultiSwap q)).image rwMultiSwap:=by
    ext p
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨r,hr,rfl⟩,hq⟩
      exact ⟨r,⟨hr,by rw [rwMultiSwap_parent] at hq;rw [←hq,rwMultiSwap_invol]⟩,rfl⟩
    · rintro ⟨r,⟨hr,hq⟩,rfl⟩
      exact ⟨⟨r,hr,rfl⟩,by rw [rwMultiSwap_parent,hq,rwMultiSwap_invol]⟩
  rw [he,Finset.card_image_of_injective _ rwMultiSwap_inj]

/-- Relative semiwells spacing remains true on the actual retained
point family with exactly the cardinal retention factor. -/
theorem rwMulti_semi_subset {n:ℕ}{s A B:ℝ}(hA:0 ≤ A) (hB:1 ≤ B)
    {P Q:Finset GridPoint}(hQ:Q⊆P) (hMass:(P.card:ℝ) ≤ B*Q.card)
    (h:∀j ≤ n,∀q:GridPoint,((P.filter (fun p=>R532.rwParent (2^(n-j)) p=q)).card:ℝ) ≤ 
      A*max ((R532.rwScale 2 j)^(2-s)*P.card) ((R532.rwScale 2 j/R532.rwScale 2 n)^s)):
    ∀j ≤ n,∀q:GridPoint,((Q.filter (fun p=>R532.rwParent (2^(n-j)) p=q)).card:ℝ) ≤ 
      A*B*max ((R532.rwScale 2 j)^(2-s)*Q.card) ((R532.rwScale 2 j/R532.rwScale 2 n)^s):=by
  intro j hj q
  have hr:0 ≤ (R532.rwScale 2 j)^(2-s):=Real.rpow_nonneg (R532.rwScale_pos (by norm_num) _).le _
  have hr':0 ≤ (R532.rwScale 2 j/R532.rwScale 2 n)^s:=Real.rpow_nonneg (by positivity [R532.rwScale_pos (by norm_num : 0 < 2) j,R532.rwScale_pos (by norm_num : 0 < 2) n]) _
  have hMax:max ((R532.rwScale 2 j)^(2-s)*P.card) ((R532.rwScale 2 j/R532.rwScale 2 n)^s) ≤ 
      B*max ((R532.rwScale 2 j)^(2-s)*Q.card) ((R532.rwScale 2 j/R532.rwScale 2 n)^s):=by
    apply max_le
    · exact (mul_le_mul_of_nonneg_left hMass hr).trans ((by ring : R532.rwScale 2 j ^ (2-s)*(B*Q.card)=B*(R532.rwScale 2 j ^ (2-s)*Q.card)).le.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hB)))
    · exact (le_mul_of_one_le_left hr' hB).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hB))
  exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hQ) : (_:ℝ) ≤ _).trans
    ((h j hj q).trans ((mul_le_mul_of_nonneg_left hMax hA).trans_eq (by ring)))

/-- Genuine physical exact incidence data from a corrected array whose
rows all have size m. In particular the same actual R is used, rather
than another point or tube choice. -/
def rwMultiPhysicalExact {δ s K:ℝ}(hδ:0 < δ) (hs:0 ≤ s) (hs1:s ≤ 1) (hK:1 ≤ K)
    (P:Finset GridPoint) (hP:P.Nonempty) (R:Finset (GridPoint×TubeLabel)) (m:ℕ) (hm:0 < m)
    (hBox:∀p∈P,R532.rwCell δ p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)
    (hInc:∀x∈R,x.1∈P ∧ R532.rwIncident δ x.1 x.2)
    (hSlope:∀u∈R.image Prod.snd,-1 ≤ δ*u.1 ∧ δ*((u.1:ℝ)+1) ≤ 1)
    (hDeg:∀p∈P,(R532.rwTubeRow R p).card=m)
    (hBall:∀p∈P,R532.rwBallDensity (R532.rwTubeRow R p) δ s K):
    R532.RWNiceData δ s 0 (4*K) where
  P:=P
  R:=R
  M:=m
  P_nonempty:=hP
  M_pos:=hm
  points_unit:=hBox
  incidence:=hInc
  slope:=hSlope
  degree:=fun p hp=>(R532.rwTubeRow_card R p).symm.trans (hDeg p hp)
  pointGrowth:=by
    intro S hS hWidth q
    rw [Real.rpow_zero,mul_one]
    exact (by exact_mod_cast Finset.card_filter_le P (fun p=>R532.rwParent S p=q) : (_:ℝ) ≤ P.card).trans
      (by
        have h:1 ≤ 4*K:=by linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) P.card))
  tubeGrowth:=by
    intro p hp S hS hWidth q
    have H:((R.filter (fun x=>x.1=p ∧ R532.rwParent S x.2=q)).card:ℝ) ≤ 
        ((R532.rwTubeRow R p).filter (fun z=>R532.rwParent S z=q)).card:=by
      exact_mod_cast R532.rwTubeRow_parent_count_le R R Finset.Subset.rfl p q S
    have h:=R532.rwBallDensity_to_parent hδ hs (hs1.trans (by norm_num)) hK (R532.rwTubeRow R p) (hBall p hp) hS hWidth q
    rw [hDeg p hp] at h
    exact H.trans h

end
end R532.OS29
