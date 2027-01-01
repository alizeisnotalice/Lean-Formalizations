module
public import R604.ActualSamplingNearest

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section

/-- All good tested frequencies have exactly the scalar monotonicity
needed for the near/far marker comparison. No generic-position
assumption is used here; the genuinely exceptional zeros are in
the bad frequency event itself. -/
theorem actual_sampling_good_monotone {n s:ℕ} {a c t ρ:ℝ}
    (D:Fin s→FiberChainData n a c) (hac:a<c) (ht:t∈Ioo a c)
    (hρ:0<ρ) (hBoundary:ρ≤markerDistance a c t)
    (ξ:Ambient n) (hGood:ξ∉actualFiberMarkBad D t ρ):
    ∀i:Fin s,
      MonotoneOn (fun u=>|⟪ξ,chainExtended (D i) 0 u⟫_ℝ|) (Ioo (t-ρ) (t+ρ))∨
      AntitoneOn (fun u=>|⟪ξ,chainExtended (D i) 0 u⟫_ℝ|) (Ioo (t-ρ) (t+ρ)):=by
  intro i
  let F:=fun u:ℝ=>⟪ξ,chainExtended (D i) 0 u⟫_ℝ
  let G:=fun u:ℝ=>⟪ξ,chainExtended (D i) 1 u⟫_ℝ
  let J:=Ioo (t-ρ) (t+ρ)
  have hJ:J⊆Ioo a c:=by
    apply Ioo_subset_Ioo
    · linarith [hBoundary.trans (min_le_left (t-a) (c-t))]
    · linarith [hBoundary.trans (min_le_right (t-a) (c-t))]
  have hZ:∀j≤min (D i).b 1,∀x∈J,⟪ξ,chainExtended (D i) j x⟫_ℝ≠0:=by
    intro j hj x hx hz
    exact hGood ⟨x,⟨hJ hx,i,j,hj,hz⟩,abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  by_cases hb:(D i).b=0
  · have H:=chainExtended_last (D i)
    rw [hb] at H
    obtain ⟨V,hV⟩:=H
    exact Or.inl (fun x _ y _ _=>by simp [hV])
  · have hb':1≤(D i).b:=Nat.pos_of_ne_zero hb
    have hF:Continuous F:=continuous_const.inner (chainExtended_continuous (D i) hac 0)
    have hG:Continuous G:=continuous_const.inner (chainExtended_continuous (D i) hac 1)
    obtain ⟨e,he,hePos⟩:=chainSign_on_closed hF (show t-ρ<t+ρ by linarith) (hZ 0 (by omega))
    obtain ⟨d,hd,hdPos⟩:=chainSign_on_closed hG (show t-ρ<t+ρ by linarith) (hZ 1 (le_min hb' le_rfl))
    have hAbs:∀x∈J,|F x|=e*F x:=by
      intro x hx
      have H:=hePos x (Ioo_subset_Icc_self hx)
      rcases he with h|h
      · rw [h,one_mul] at H ⊢
        exact abs_of_nonneg H
      · rw [h,neg_one_mul] at H ⊢
        exact abs_of_nonpos (by linarith)
    have hDer:∀x∈J,HasDerivAt F ((D i).w 0 x*G x) x:=by
      intro x hx
      have H:=(hasDerivAt_const x ξ).inner (𝕜:=ℝ) (chainExtended_derivative (D i) hac 0 hb' (hJ hx))
      simpa [F,G,real_inner_smul_right] using H
    have hPair:∀x∈J,∀y∈J,x<y→
        ∃z∈J,(D i).w 0 z*G z=(F y-F x)/(y-x):=by
      intro x hx y hy hxy
      have hCC:Icc x y⊆J:=by
        intro z hz
        exact ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩
      obtain ⟨z,hz,H⟩:=exists_hasDerivAt_eq_slope F (fun z=>(D i).w 0 z*G z) hxy hF.continuousOn
        (fun z hz=>hDer z (hCC (Ioo_subset_Icc_self hz)))
      exact ⟨z,hCC (Ioo_subset_Icc_self hz),H⟩
    by_cases h:e=d
    · apply Or.inl
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl|hxy
      · exact le_rfl
      obtain ⟨z,hz,hM⟩:=hPair x hx y hy hxy
      have H:d*G z≥0:=hdPos z (Ioo_subset_Icc_self hz)
      have hW:0<(D i).w 0 z:=(D i).weight_pos 0 hb' z (hJ hz)
      have H':0≤e*((D i).w 0 z*G z):=by rw [h];nlinarith [mul_nonneg hW.le H]
      rw [hM,←mul_div_assoc] at H'
      have HD:0≤e*(F y-F x):=by simpa using (le_div_iff₀ (sub_pos.mpr hxy)).mp H'
      change |F x|≤ |F y|
      rw [hAbs x hx,hAbs y hy]
      linarith
    · apply Or.inr
      intro x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl|hxy
      · exact le_rfl
      obtain ⟨z,hz,hM⟩:=hPair x hx y hy hxy
      have H:d*G z≥0:=hdPos z (Ioo_subset_Icc_self hz)
      have hW:0<(D i).w 0 z:=(D i).weight_pos 0 hb' z (hJ hz)
      have hNeg:e= -d:=by
        rcases he with he|he <;> rcases hd with hd|hd
        · exact (h (he.trans hd.symm)).elim
        · linarith
        · linarith
        · exact (h (he.trans hd.symm)).elim
      have H':e*((D i).w 0 z*G z)≤0:=by rw [hNeg];nlinarith [mul_nonneg hW.le H]
      rw [hM,←mul_div_assoc] at H'
      have HD:e*(F y-F x)≤0:=(div_le_iff₀ (sub_pos.mpr hxy)).mp H' |>.trans_eq (zero_mul _)
      change |F y|≤|F x|
      rw [hAbs x hx,hAbs y hy]
      linarith

end
end R604
