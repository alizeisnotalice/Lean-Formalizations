module
public import R604.ActualMarkerNearCoefficient

@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped Topology
noncomputable section

theorem actual_inverse_derivative_product {G inv:ℝ→ℝ} {t dG di:ℝ}
    (hG:HasDerivAt G dG t) (hi:HasDerivAt inv di (G t))
    (hInv:∀ᶠ x in 𝓝 t,inv (G x)=x):di*dG=1:=by
  have H:HasDerivAt (fun x=>inv (G x)) (di*dG) t:=hi.comp t hG
  exact (H.congr_of_eventuallyEq (show (fun x:ℝ=>x)=ᶠ[𝓝 t] (fun x=>inv (G x)) from hInv.mono (fun _ h=>h.symm))).unique (hasDerivAt_id t)

theorem actual_translation_from_inverse_log {l r t K:ℝ} {G inv:ℝ→ℝ} {dG di:ℝ}
    (ht:t∈Ioo l r) (hK:0≤K)
    (hG:HasDerivAt G dG t) (hi:HasDerivAt inv di (G t))
    (hInv:∀ᶠ x in 𝓝 t,inv (G x)=x)
    {aL aR bL bR:ℝ} (ha:G t∈Ioo aL aR) (hb:G t∈Ioo bL bR)
    (hLeft:|di/(t-l)|≤K/markerDistance aL aR (G t))
    (hRight:|di/(r-t)|≤K/markerDistance bL bR (G t)):
    ∃q∈({aL,aR,bL,bR}:Finset ℝ),|G t-q|≤K*markerDistance l r t*|dG|:=by
  have hP:=actual_inverse_derivative_product hG hi hInv
  have hD:dG≠0:=by intro h;rw [h,mul_zero] at hP;norm_num at hP
  have hI:di≠0:=by intro h;rw [h,zero_mul] at hP;norm_num at hP
  have hPabs:|di| * |dG|=1:=by
    have H:=congrArg abs hP
    simpa using H
  have hApos:=markerDistance_pos ha
  have hBpos:=markerDistance_pos hb
  rw [abs_div,abs_of_pos (sub_pos.mpr ht.1)] at hLeft
  rw [abs_div,abs_of_pos (sub_pos.mpr ht.2)] at hRight
  have hA:markerDistance aL aR (G t)≤K*(t-l)*|dG|:=by
    have H:=mul_le_mul_of_nonneg_right hLeft (mul_nonneg (sub_nonneg.mpr ht.1.le) (abs_nonneg dG))
    have h1:(|di|/(t-l))*((t-l)*|dG|)=1:=by
      calc
        _=|di| * |dG|:=by field_simp [(sub_pos.mpr ht.1).ne'] <;> ring
        _=1:=hPabs
    rw [h1] at H
    have H':1≤K*((t-l)*|dG|)/markerDistance aL aR (G t):=by simpa [div_mul_eq_mul_div] using H
    have H'':1*markerDistance aL aR (G t)≤K*((t-l)*|dG|):=(le_div_iff₀ hApos).mp H'
    simpa [mul_assoc] using H''
  have hB:markerDistance bL bR (G t)≤K*(r-t)*|dG|:=by
    have H:=mul_le_mul_of_nonneg_right hRight (mul_nonneg (sub_nonneg.mpr ht.2.le) (abs_nonneg dG))
    have h1:(|di|/(r-t))*((r-t)*|dG|)=1:=by
      calc
        _=|di| * |dG|:=by field_simp [(sub_pos.mpr ht.2).ne'] <;> ring
        _=1:=hPabs
    rw [h1] at H
    have H':1≤K*((r-t)*|dG|)/markerDistance bL bR (G t):=by simpa [div_mul_eq_mul_div] using H
    have H'':1*markerDistance bL bR (G t)≤K*((r-t)*|dG|):=(le_div_iff₀ hBpos).mp H'
    simpa [mul_assoc] using H''
  by_cases hNear:t-l≤r-t
  · rw [markerDistance,min_eq_left hNear]
    by_cases h:G t-aL≤aR-G t
    · refine ⟨aL,by simp,?_⟩
      rw [abs_of_pos (sub_pos.mpr ha.1)]
      exact (by simpa [markerDistance,min_eq_left h] using hA)
    · refine ⟨aR,by simp,?_⟩
      rw [abs_of_neg (sub_neg.mpr ha.2),neg_sub]
      exact (by simpa [markerDistance,min_eq_right (le_of_not_ge h)] using hA)
  · rw [markerDistance,min_eq_right (le_of_not_ge hNear)]
    by_cases h:G t-bL≤bR-G t
    · refine ⟨bL,by simp,?_⟩
      rw [abs_of_pos (sub_pos.mpr hb.1)]
      exact (by simpa [markerDistance,min_eq_left h] using hB)
    · refine ⟨bR,by simp,?_⟩
      rw [abs_of_neg (sub_neg.mpr hb.2),neg_sub]
      exact (by simpa [markerDistance,min_eq_right (le_of_not_ge h)] using hB)

end
end R604
