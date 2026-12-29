module
public import R532.ActualRWTheorem41Assembly

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4500000

theorem rwBallDensity_exponent_transfer {δ s s' a b ρ:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hρ:0 ≤ ρ)(hclose:|s-s'| ≤ ρ)(hAb:a+ρ ≤ b)
    {P:Finset GridPoint}(h:R532.rwBallDensity P δ s (δ^(-a))):
    R532.rwBallDensity P δ s' (δ^(-b)):=by
  intro z r hr hr1
  have hr0:0 < r:=hδ.trans_le hr
  have hs:s'-ρ ≤ s:=by linarith [(abs_le.mp hclose).1]
  have hR:r^s ≤ r^(s'-ρ):=Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hs
  have hδR:r^(-ρ) ≤ δ^(-ρ):=Real.rpow_le_rpow_of_nonpos hδ hr (by linarith)
  calc
    _ ≤ δ^(-a)*r^s*P.card:=h z r hr hr1
    _ ≤ δ^(-a)*r^(s'-ρ)*P.card:=by gcongr
    _=(δ^(-a)*r^(-ρ))*r^s'*P.card:=by rw [sub_eq_add_neg,Real.rpow_add hr0];ring
    _ ≤ (δ^(-a)*δ^(-ρ))*r^s'*P.card:=by gcongr
    _ ≤ _:=by
      rw [←Real.rpow_add hδ]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith : -b ≤ -a+-ρ)) (Real.rpow_nonneg hr0.le _)) (Nat.cast_nonneg _)

def rwFurstenbergExponent (s t:ℝ):ℝ:=min t (min ((s+t)/2) 1)

theorem rwFurstenbergExponent_stable {s t s' t' ρ:ℝ}(hρ:0 ≤ ρ)
    (hs:|s-s'| ≤ ρ)(ht:|t-t'| ≤ ρ):
    rwFurstenbergExponent s t ≤ rwFurstenbergExponent s' t'+ρ:=by
  unfold rwFurstenbergExponent
  have hs' := (abs_le.mp hs).2
  have ht' := (abs_le.mp ht).2
  by_cases h1:t' ≤ min ((s'+t')/2) 1
  · rw [min_eq_left h1]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h1))]
    by_cases h2:(s'+t')/2 ≤ 1
    · rw [min_eq_left h2]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (by linarith))
    · rw [min_eq_right (le_of_lt (lt_of_not_ge h2))]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))

/-- Uniform original physical Furstenberg conclusion on a compact
positive slope interval. The genuinely problematic s → 0 range is
not asserted: WW small rows use their separate actual pair estimate. -/
def RWFurstenbergUniform (s₀ ε:ℝ):Prop:=
  ∃a c:ℝ,0 < a∧0 < c∧∃N₀:ℕ,∀n ≥ N₀,∀s t:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 
    ∀P:Finset GridPoint,P.Nonempty → ∀R:Finset (GridPoint×TubeLabel),∀M:ℕ,0 < M → 
    (∀p∈P,R532.rwCell (delta n) p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1) → 
    (∀x∈R,x.1∈P∧R532.rwIncident (delta n) x.1 x.2) → 
    (∀v∈R.image Prod.snd,-1 ≤ delta n*v.1∧delta n*((v.1:ℝ)+1) ≤ 1) → 
    (∀p∈P,(R532.rwTubeRow R p).card=M) → 
    R532.rwBallDensity P (delta n) t ((delta n)^(-a)) → 
    (∀p∈P,R532.rwBallDensity (R532.rwTubeRow R p) (delta n) s ((delta n)^(-a))) → 
    c*(delta n)^(-rwFurstenbergExponent s t+ε)*(M:ℝ) ≤ (R.image Prod.snd).card

/-- True uniformity over s bounded away from zero and all t ≥ 0 via
finite compact subcover and explicit exponent perturbation. -/
theorem rw_actual_uniform_parameters {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)
    (H:∀s∈Set.Icc s₀ 1,∀t:ℝ,0 < t → t ≤ 2 → RWFurstenbergFixed s t (ε/2)):
    RWFurstenbergUniform s₀ ε:=by
  let t₀:=min (ε/2) 1
  have ht₀:0 < t₀:=lt_min (by positivity) zero_lt_one
  have ht₀ε:t₀ ≤ ε:=by have h:=min_le_left (ε/2) 1;linarith
  let T:=Set.Icc s₀ 1 ×ˢ Set.Icc t₀ (2:ℝ)
  have hT:∀p:T,RWFurstenbergFixed p.val.1 p.val.2 (ε/2):=fun p=> H _ p.prop.1 _ (ht₀.trans_le p.prop.2.1) p.prop.2.2
  choose A C hA hC N H₀ using hT
  let r:=fun p:T=> min (A p/4) (min (ε/4) (1/4:ℝ))
  have hr:∀p,0 < r p:=fun p=> lt_min (by positivity [hA p]) (lt_min (by positivity) (by norm_num))
  have hrA:∀p,r p ≤ A p/4:=fun _=> min_le_left _ _
  have hrE:∀p,r p ≤ ε/4:=fun _=> (min_le_right _ _).trans (min_le_left _ _)
  have hr1:∀p,r p ≤ 1:=fun p=> (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  let V:=fun p:T=> Ioo (p.val.1-r p) (p.val.1+r p) ×ˢ Set.Ioo (p.val.2-r p) (p.val.2+r p)
  have hV:∀p:T,IsOpen (V p):=fun _=> isOpen_Ioo.prod isOpen_Ioo
  have hCover:T⊆⋃p:T,V p:=by
    intro p hp
    refine Set.mem_iUnion.mpr ⟨⟨p,hp⟩,?_⟩
    change _∈Set.Ioo _ _ ×ˢ Set.Ioo _ _
    exact ⟨⟨by linarith [hr ⟨p,hp⟩],by linarith [hr ⟨p,hp⟩]⟩,⟨by linarith [hr ⟨p,hp⟩],by linarith [hr ⟨p,hp⟩]⟩⟩
  have hComp:IsCompact T:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨S,hS⟩:=hComp.elim_finite_subcover V hV hCover
  let a:=∏p∈S,r p
  let c:=∏p∈S,min (C p) 1
  have ha:0 < a:=Finset.prod_pos (fun p hp=> hr p)
  have hc:0 < c:=Finset.prod_pos (fun p hp=> lt_min (hC p) zero_lt_one)
  have hc1:c ≤ 1:=Finset.prod_le_one₀ (fun p hp=> (lt_min (hC p) zero_lt_one).le) (fun _ _=> min_le_right _ _)
  have hAr:∀p∈S,a ≤ r p:=by
    intro p hp
    dsimp[a]
    rw [←Finset.prod_erase_mul _ _ hp]
    have H:∏q∈S.erase p,r q ≤ 1:=Finset.prod_le_one₀ (fun q hq=> (hr q).le) (fun q hq=> hr1 q)
    simpa using mul_le_mul_of_nonneg_right H (hr p).le
  have hCc:∀p∈S,c ≤ C p:=by
    intro p hp
    dsimp[c]
    rw [←Finset.prod_erase_mul _ _ hp]
    have H:∏q∈S.erase p,min (C q) 1 ≤ 1:=Finset.prod_le_one₀ (fun q hq=> (lt_min (hC q) zero_lt_one).le) (fun _ _=> min_le_right _ _)
    have H' : (∏q∈S.erase p,min (C q) 1)*min (C p) 1 ≤ min (C p) 1:=by
      simpa using mul_le_mul_of_nonneg_right H ((lt_min (hC p) zero_lt_one).le)
    exact H'.trans (min_le_left _ _)
  refine ⟨a,c,ha,hc,S.sup N,?_⟩
  intro n hn s t hs hs1 ht ht2 P hP R M hM hBox hInc hSlope hDeg hPG hTG
  by_cases hSmall:t ≤ t₀
  · have hExp:0 ≤ -rwFurstenbergExponent s t+ε:=by
      have H:rwFurstenbergExponent s t ≤ t:=min_le_left _ _
      linarith
    have hPow:(delta n)^(-rwFurstenbergExponent s t+ε) ≤ 1:=Real.rpow_le_one (delta_pos _).le (delta_le_one _) hExp
    obtain ⟨p,hp⟩:=hP
    have hRM:M ≤ (R.image Prod.snd).card:=by
      rw [←hDeg p hp]
      apply Finset.card_le_card
      intro u hu
      have H: (p,u)∈R:=(R532.rwTubeRow_mem_iff R p u).1 hu
      exact Finset.mem_image.mpr ⟨(p,u),H,rfl⟩
    have h1:c*(delta n)^(-rwFurstenbergExponent s t+ε) ≤ 1:=by
      simpa only [one_mul] using mul_le_mul hc1 hPow (Real.rpow_nonneg (delta_pos n).le _) (by norm_num : (0:ℝ) ≤ 1)
    have h2:(M:ℝ) ≤ (R.image Prod.snd).card:=by exact_mod_cast hRM
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg M)).trans (by simpa using h2)
  · have hPmem:(s,t)∈T:=⟨⟨hs,hs1⟩,⟨le_of_not_ge hSmall,ht2⟩⟩
    obtain ⟨p,hpS,hp⟩:=Set.mem_iUnion₂.mp (hS hPmem)
    have hNearS:|s-p.val.1| ≤ r p:=abs_le.mpr ⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩
    have hNearT:|t-p.val.2| ≤ r p:=abs_le.mpr ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have hAb:a+r p ≤ A p:=by linarith [hAr p hpS,hrA p,hA p]
    have hPG':R532.rwBallDensity P (delta n) p.val.2 ((delta n)^(-A p)):=
      rwBallDensity_exponent_transfer (delta_pos _) (delta_le_one _) (hr p).le hNearT hAb hPG
    have hTG':∀q∈P,R532.rwBallDensity (R532.rwTubeRow R q) (delta n) p.val.1 ((delta n)^(-A p)):=
      fun q hq=> rwBallDensity_exponent_transfer (delta_pos _) (delta_le_one _) (hr p).le hNearS hAb (hTG q hq)
    have hGain:=H₀ p n ((Finset.le_sup hpS).trans hn) P hP R M hM hBox hInc hSlope hDeg hPG' hTG'
    change C p*(delta n)^(-rwFurstenbergExponent p.val.1 p.val.2+ε/2)*(M:ℝ) ≤ _ at hGain
    have hExp:=rwFurstenbergExponent_stable (hr p).le hNearS hNearT
    have hPow:(delta n)^(-rwFurstenbergExponent s t+ε) ≤ (delta n)^(-rwFurstenbergExponent p.val.1 p.val.2+ε/2):=
      Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith [hrE p])
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hCc p hpS) hPow (Real.rpow_nonneg (delta_pos n).le _) (hC p).le)
      (Nat.cast_nonneg _)).trans hGain

end
end R532.OS29
