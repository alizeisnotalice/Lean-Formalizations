module
public import R533.ActualSpecialRationalAtoms

@[expose] public section
namespace R533.Actual
def specialClosedDualRectangle (n:Fin 4→ℕ)(s a b h C:ℚ):Prop:=
  ∀ t v:ℝ,(a:ℝ)≤t→t≤(a+h:ℚ)→(b:ℝ)≤v→v≤(b+h:ℚ)→
    (s≠1∨(1/4:ℝ)<16*t^2+4*v^2)→dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) t v) (C:ℝ)

theorem specialCertifiedRectangle_leaf (n:Fin 4→ℕ)(hn:Function.Injective n)
    (s a b h C M:ℚ)(hs:s=1∨s=-1)(hh:0<h)(hm:M+(71/100:ℚ)*h^2≤C)
    (h00:dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) (a:ℝ) (b:ℝ)) (M:ℝ))
    (h01:dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) (a:ℝ) (b+h:ℚ)) (M:ℝ))
    (h10:dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) (a+h:ℚ) (b:ℝ)) (M:ℝ))
    (h11:dualBound (fun i=>(n i:ℤ)) (specialDualTarget (s:ℂ) (a+h:ℚ) (b+h:ℚ)) (M:ℝ)):
    specialClosedDualRectangle n s a b h C:=by
  have hs':‖(s:ℂ)‖=1:=by rcases hs with rfl|rfl <;> norm_num
  intro t v ht0 ht1 hv0 hv1 hout
  push_cast at ht1 hv1 h01 h10 h11
  apply dualBound_mono (specialCell_dual_bound _ (fun i j H=>hn (Int.ofNat_inj.mp H)) _ hs'
    (a:ℝ) (b:ℝ) (h:ℝ) t v (M:ℝ) (by exact_mod_cast hh)
    ⟨ht0,ht1⟩ ⟨hv0,hv1⟩ h00 h01 h10 h11)
  have H:((M+(71/100:ℚ)*h^2:ℚ):ℝ)≤(C:ℝ):=by exact_mod_cast hm
  push_cast at H
  exact H

theorem specialCertifiedRectangle_split (n:Fin 4→ℕ)(s a b h C:ℚ)
    (h00:specialClosedDualRectangle n s a b (h/2) C)
    (h01:specialClosedDualRectangle n s a (b+h/2) (h/2) C)
    (h10:specialClosedDualRectangle n s (a+h/2) b (h/2) C)
    (h11:specialClosedDualRectangle n s (a+h/2) (b+h/2) (h/2) C):
    specialClosedDualRectangle n s a b h C:=by
  intro t v ht0 ht1 hv0 hv1 hout
  have ha:(a+h/2+h/2:ℚ)=a+h:=by ring
  have hb:(b+h/2+h/2:ℚ)=b+h:=by ring
  have ht1':t≤(a+h/2+h/2:ℚ):=by simpa only[ha] using ht1
  have hv1':v≤(b+h/2+h/2:ℚ):=by simpa only[hb] using hv1
  by_cases ht:t≤(a+h/2:ℚ)
  · by_cases hv:v≤(b+h/2:ℚ)
    · exact h00 t v ht0 ht hv0 hv hout
    · exact h01 t v ht0 ht (le_of_not_ge hv) hv1' hout
  · by_cases hv:v≤(b+h/2:ℚ)
    · exact h10 t v (le_of_not_ge ht) ht1' hv0 hv hout
    · exact h11 t v (le_of_not_ge ht) ht1' (le_of_not_ge hv) hv1' hout

theorem specialCertifiedRectangle_cover (n:Fin 4→ℕ)(C:ℚ)
    (h00:specialClosedDualRectangle n 1 0 (-1) 1 C)(h01:specialClosedDualRectangle n 1 0 0 1 C)
    (h10:specialClosedDualRectangle n (-1) 0 (-1) 1 C)(h11:specialClosedDualRectangle n (-1) 0 0 1 C):
    ∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
      (s≠1∨(1/4:ℝ)<16*t^2+4*v^2)→dualBound (fun i=>(n i:ℤ)) (specialDualTarget s t v) (C:ℝ):=by
  rintro s (rfl|rfl) t v ht0 ht1 hv0 hv1 hout
  · by_cases hv:v≤0
    · simpa using h00 t v (by simpa using ht0) (by simpa using ht1) (by simpa using hv0) (by simpa using hv) (by simpa using hout)
    · simpa using h01 t v (by simpa using ht0) (by simpa using ht1) (by simpa using le_of_not_ge hv) (by simpa using hv1) (by simpa using hout)
  · by_cases hv:v≤0
    · simpa using h10 t v (by simpa using ht0) (by simpa using ht1) (by simpa using hv0) (by simpa using hv) (by left; norm_num)
    · simpa using h11 t v (by simpa using ht0) (by simpa using ht1) (by simpa using le_of_not_ge hv) (by simpa using hv1) (by left; norm_num)
theorem specialCertifiedRectangle_local (n:Fin 4→ℕ)(a b h C:ℚ)
    (ha:0≤a)(hh:0<h)(hbound:16*(a+h)^2+4*max (b^2) ((b+h)^2)≤(1/4:ℚ)):
    specialClosedDualRectangle n 1 a b h C:=by
  intro t v ht0 ht1 hv0 hv1 hout
  have ha':0≤(a:ℝ):=by exact_mod_cast ha
  have hbound':(16:ℝ)*((a:ℝ)+h)^2+4*max ((b:ℝ)^2) (((b:ℝ)+h)^2)≤1/4:=by
    have H:((16*(a+h)^2+4*max (b^2) ((b+h)^2):ℚ):ℝ)≤((1/4:ℚ):ℝ):=by exact_mod_cast hbound
    push_cast at H
    exact H
  have ht02:0≤t:=ha'.trans ht0
  have ht1':t≤(a:ℝ)+h:=by exact_mod_cast ht1
  have hv1':v≤(b:ℝ)+h:=by exact_mod_cast hv1
  have hts:t^2≤((a:ℝ)+h)^2:=pow_le_pow_left₀ ht02 ht1' 2
  have hvs:v^2≤max ((b:ℝ)^2) (((b:ℝ)+h)^2):=by
    by_cases hv:0≤v
    · exact (pow_le_pow_left₀ hv hv1' 2).trans (le_max_right _ _)
    · have H:(-v)^2≤(-(b:ℝ))^2:=pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hv)) (neg_le_neg hv0) 2
      simpa using H.trans (show (-(b:ℝ))^2≤max ((b:ℝ)^2) (((b:ℝ)+h)^2) by rw[neg_sq];exact le_max_left _ _)
  rcases hout with hout|hout
  · exact False.elim (hout rfl)
  · linarith

end R533.Actual
