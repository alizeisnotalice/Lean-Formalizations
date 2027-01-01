module
public import R604.PublicPaperVocabulary
public import R604.ActualMarkerScalarBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace R604
open Set MeasureTheory Metric
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: markerDistance

theorem markerDistance_pos {l r t:ℝ} (ht:t∈Ioo l r):0<markerDistance l r t:=
  lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)

theorem marker_near_interval {l r t Δ K:ℝ} (ht:t∈Ioo l r) (hK:1≤K) (hΔ:0<Δ)
    (hSmall:Δ≤markerDistance l r t/(20*K)):
    ∀s∈Icc (t-Δ) (t+Δ),s∈Ioo l r ∧ markerDistance l r t/2≤markerDistance l r s:=by
  intro s hs
  have hd:=markerDistance_pos ht
  have hKp:0<K:=by linarith
  have hΔd:Δ≤markerDistance l r t/2:=by
    apply hSmall.trans
    apply div_le_div_of_nonneg_left hd.le (by norm_num)
    linarith
  have hL:markerDistance l r t≤t-l:=min_le_left _ _
  have hR:markerDistance l r t≤r-t:=min_le_right _ _
  have hL':markerDistance l r t/2≤s-l:=by linarith [hs.1]
  have hR':markerDistance l r t/2≤r-s:=by linarith [hs.2]
  exact ⟨⟨by linarith,by linarith⟩,le_min hL' hR'⟩

/-- Actual relative derivative estimate integrated on the near
marker interval. The 20K denominator is the original scale. -/
theorem marker_weight_comparability {l r t Δ K:ℝ} (ht:t∈Ioo l r) (hK:1≤K) (hΔ:0<Δ)
    (hSmall:Δ≤markerDistance l r t/(20*K)) (w dw:ℝ→ℝ)
    (hPos:∀x∈Ioo l r,0<w x)
    (hDer:∀x∈Ioo l r,HasDerivAt w (dw x) x)
    (hRel:∀x∈Ioo l r,|dw x/w x|≤K/markerDistance l r x):
    ∀s∈Icc (t-Δ) (t+Δ),w t/2≤w s ∧ w s≤2*w t:=by
  intro s hs
  let d:=markerDistance l r t
  have hd:0<d:=markerDistance_pos ht
  have hNear:=marker_near_interval ht hK hΔ hSmall
  have hKp:0<K:=by linarith
  have hBound:∀x∈Icc (t-Δ) (t+Δ),|dw x/w x|≤2*K/d:=by
    intro x hx
    have H:=hNear x hx
    apply (hRel x H.1).trans
    calc
      _≤K/(d/2):=div_le_div_of_nonneg_left hKp.le (by positivity) H.2
      _=_:=by ring
  have hLogD:∀x∈Icc (t-Δ) (t+Δ),HasDerivAt (fun y=>Real.log (w y)) (dw x/w x) x:=by
    intro x hx
    exact (hDer x (hNear x hx).1).log (hPos x (hNear x hx).1).ne'
  have hCont:ContinuousOn (fun x=>Real.log (w x)) (Icc (t-Δ) (t+Δ)):=fun x hx=>(hLogD x hx).continuousAt.continuousWithinAt
  have hOrd:∀u v:ℝ,u<v→u∈Icc (t-Δ) (t+Δ)→v∈Icc (t-Δ) (t+Δ)→
      |Real.log (w v)-Real.log (w u)|≤(2*K/d)*(v-u):=by
    intro u v huv hu hv
    have hI:Icc u v⊆Icc (t-Δ) (t+Δ):=Icc_subset_Icc hu.1 hv.2
    obtain ⟨x,hx,H⟩:=exists_hasDerivAt_eq_slope (fun y=>Real.log (w y)) (fun y=>dw y/w y) huv
      (hCont.mono hI) (fun x hx=>hLogD x (hI (Ioo_subset_Icc_self hx)))
    have h:=hBound x (hI (Ioo_subset_Icc_self hx))
    rw [H,abs_div,abs_of_pos (sub_pos.mpr huv)] at h
    exact (div_le_iff₀ (sub_pos.mpr huv)).mp h
  have ht':t∈Icc (t-Δ) (t+Δ):=⟨by linarith,by linarith⟩
  have H:|Real.log (w s)-Real.log (w t)|≤(2*K/d)*Δ:=by
    rcases lt_trichotomy s t with h|h|h
    · rw [abs_sub_comm]
      exact (hOrd s t h hs ht').trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity))
    · subst s; simp;positivity
    · exact (hOrd t s h ht' hs).trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
  have hConst:(2*K/d)*Δ≤1/10:=by
    calc
      _≤(2*K/d)*(d/(20*K)):=mul_le_mul_of_nonneg_left hSmall (by positivity)
      _=_:=by field_simp <;> ring
  have hLog2:(1/2:ℝ)≤Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:0<(2:ℝ))
    norm_num at h ⊢
    linarith
  have H2:=abs_le.mp (H.trans hConst)
  have hwt:=hPos t ht
  have hws:=hPos s (hNear s hs).1
  constructor
  · apply (Real.log_le_log_iff (by positivity) hws).mp
    rw [Real.log_div hwt.ne' (by norm_num)]
    linarith [H2.1]
  · apply (Real.log_le_log_iff hws (by positivity)).mp
    rw [Real.log_mul (by norm_num) hwt.ne']
    linarith [H2.2]

end
end R604
