module
public import R532.ActualWWPositiveGridArea

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory Metric
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4500000

/-- True positive-s WW3.7 in the actual disk-grid chart, with only
the exact separate AD-local input. The row size loss and gamma
normalization come from actual physical shade geometry. -/
theorem ww_actual_positive_grid_of_AD {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀  ≤  1)(hε:0 < ε)
    (hAD:∀s:ℝ,s₀  ≤  s  →  s < 1  →  ∀u > 0,RWADInput s u):
    ∃η c:ℝ,0 < η  ∧  0 < c  ∧  ∃N₀:ℕ,∀n  ≥  N₀,∀s t K C Γ:ℝ,s₀  ≤  s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
      1 ≤ K → K ≤ (delta n)^(-η) → 1 ≤ C → C ≤ (delta n)^(-η) → 1 ≤ Γ → 
      ∀P:Finset GridPoint,P.Nonempty → P⊆wwGridBlock (2^n) 0 → 
      (∀j ≤ n,∀q:GridPoint,((P∩wwGridBlock (2^(n-j)) q).card:ℝ) ≤ K*((((2:ℕ)^(n-j):ℕ):ℝ)^t)) → 
      ∀(L:GridPoint → Finset TubeLabel)(z:GridPoint → ℝ×ℝ)(w:GridPoint → TubeLabel → ℂ),∀M:ℕ,0 < M → 
      (∀p∈P,z p∈rwCell (delta n) p) → 
      (∀p∈P,∀v∈L p,wwPlaneCell (delta n) v (w p v)) → 
      (∀p∈P,∀v∈L p,(z p).2=(w p v).re*(z p).1+(w p v).im) → 
      (∀p∈P,∀v∈L p,-1 ≤ delta n*v.1 ∧ delta n*((v.1:ℝ)+1) ≤ 1) → 
      (∀p∈P,(L p).card=M) → 
      (∀p∈P,rwBallDensity (L p) (delta n) s C) → 
      (M:ℝ) ≤ (delta n)^(-s-η) → 
      (M:ℝ)*(delta n)^(min t (2-t)) ≤ Γ → 
      ∀E:Set ℂ,(volume:Measure ℂ) E≠⊤ → 
      (∀p∈P,∀v∈L p,ball (w p v) (delta n)⊆E) → 
      c*(delta n)^ε*((M:ℝ)*delta n)^(1/2:ℝ)*(delta n)^((t-1)/2)*Γ^(-1/2:ℝ)*
        (∑p∈P,(volume:Measure ℂ).real (wwGridRowShade (delta n) (L p) (w p))) ≤ (volume:Measure ℂ).real E:=by
  obtain ⟨a,c,ha,hc,N,H⟩:=ww_actual_positive_KT_of_RW hs₀ hs₁ (show 0 < ε/2 by positivity)
    (rw_actual_uniform_of_open_AD hs₀ hs₁ (show 0 < ε/2/4 by positivity) hAD)
  let η:=min a ε
  have hη:0 < η:=lt_min ha hε
  have hηa:η ≤ a:=min_le_left _ _
  have hηε:η ≤ ε:=min_le_right _ _
  refine ⟨η,c/9,hη,by positivity,N,?_⟩
  intro n hn s t K C Γ hs hs1 ht ht2 hK hKη hC hCη hΓ P hP hBox hKT L z w M hM hz hCell hLine hSlope hDeg hNC hRow hGamma E hE hDisk
  let δ:=delta n
  have hδ:0 < δ:=delta_pos n
  have hδ1:δ ≤ 1:=delta_le_one n
  let R:=P.biUnion (fun p=>(L p).image (Prod.mk p))
  have hR:∀p v:GridPoint,(p,v)∈R↔p∈P ∧ v∈L p:=by
    intro p v
    simp only [R,Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,u,hu,he⟩
      have h1:q=p:=congrArg Prod.fst he
      have h2:u=v:=congrArg Prod.snd he
      subst q;subst u;exact ⟨hq,hu⟩
    · rintro ⟨hp,hv⟩
      exact ⟨p,hp,v,hv,rfl⟩
  have hRRow:∀p∈P,rwTubeRow R p=L p:=by
    intro p hp
    ext v;rw [rwTubeRow_mem_iff,hR];exact and_iff_right hp
  have hRUnion:R.image Prod.snd=P.biUnion L:=by
    ext v
    constructor
    · intro hv
      obtain ⟨⟨p,u⟩,hpu,rfl⟩:=Finset.mem_image.mp hv
      exact Finset.mem_biUnion.mpr ⟨p,(hR p u).1 hpu⟩
    · intro hv
      obtain ⟨p,hp,hvP⟩:=Finset.mem_biUnion.mp hv
      exact Finset.mem_image.mpr ⟨(p,v),(hR p v).2 ⟨hp,hvP⟩,rfl⟩
  have hh:δ^(-η) ≤ δ^(-a):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hInc:=wwGridRows_incidence δ P L z w hz hCell hLine
  have hLB:=H n hn s t K C hs hs1 ht ht2 hK (hKη.trans hh) hC (hCη.trans hh) P hP hBox hKT R M hM
    (fun x hx=>⟨((hR x.1 x.2).1 hx).1,hInc x.1 ((hR x.1 x.2).1 hx).1 x.2 ((hR x.1 x.2).1 hx).2⟩)
    (fun v hv=>by rw [hRUnion] at hv;obtain ⟨p,hp,hv⟩:=Finset.mem_biUnion.mp hv;exact hSlope p hp v hv)
    (fun p hp=>by rw [hRRow p hp];exact hDeg p hp)
    (fun p hp=>by rw [hRRow p hp];exact hNC p hp)
  rw [hRUnion] at hLB
  have hArea:=ww_actual_grid_gamma_area hδ hδ1 hη.le hc hΓ P L w hM hDeg hRow hGamma hLB E hE hCell hDisk
  have hPower:δ^ε ≤ δ^(ε/2+η/2):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have h1:(c/9)*δ^ε ≤ (c/9)*δ^(ε/2+η/2):=mul_le_mul_of_nonneg_left hPower (by positivity)
  have h2:=mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) hδ.le) (1/2:ℝ))
  have h3:=mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hδ.le ((t-1)/2))
  have h4:=mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (zero_le_one.trans hΓ) (-1/2:ℝ))
  exact (mul_le_mul_of_nonneg_right h4 (Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg))).trans hArea

end
end R532.OS29
