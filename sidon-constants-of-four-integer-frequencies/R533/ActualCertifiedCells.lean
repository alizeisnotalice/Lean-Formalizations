module
public import R533.ActualRationalAtoms

@[expose] public section
namespace R533.Actual

theorem dualBound_mono {m:ℕ}{n:Fin m→ℤ}{u:Fin m→ℂ}{C D:ℝ}(h:dualBound n u C)(hCD:C≤D):dualBound n u D:=by
  intro a M ha
  exact (h a M ha).trans (mul_le_mul_of_nonneg_right hCD ((norm_nonneg _).trans (ha 1 norm_one)))

def closedDualRectangle (n:Fin 4→ℕ)(s a b h C:ℚ):Prop:=
  ∀ t v:ℝ,(a:ℝ)≤t→t≤(a+h:ℚ)→(b:ℝ)≤v→v≤(b+h:ℚ)→
    dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) t v) (C:ℝ)

theorem certifiedRectangle_leaf (n:Fin 4→ℕ)(hn:Function.Injective n)
    (s a b h C M:ℚ)(hs:s=1∨s=-1)(hh:0<h)(hm:M+(71/100:ℚ)*h^2≤C)
    (h00:dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) (a:ℝ) (b:ℝ)) (M:ℝ))
    (h01:dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) (a:ℝ) (b+h:ℚ)) (M:ℝ))
    (h10:dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) (a+h:ℚ) (b:ℝ)) (M:ℝ))
    (h11:dualBound (fun i=>(n i:ℤ)) (normalDualTarget (s:ℂ) (a+h:ℚ) (b+h:ℚ)) (M:ℝ)):
    closedDualRectangle n s a b h C:=by
  have hs':‖(s:ℂ)‖=1:=by rcases hs with rfl|rfl <;> norm_num
  intro t v ht0 ht1 hv0 hv1
  push_cast at ht1 hv1 h01 h10 h11
  apply dualBound_mono (cell_dual_bound _ (fun i j H=>hn (Int.ofNat_inj.mp H)) _ hs'
    (a:ℝ) (b:ℝ) (h:ℝ) t v (M:ℝ) (by exact_mod_cast hh)
    ⟨ht0,ht1⟩ ⟨hv0,hv1⟩ h00 h01 h10 h11)
  have H:((M+(71/100:ℚ)*h^2:ℚ):ℝ)≤(C:ℝ):=by exact_mod_cast hm
  push_cast at H
  exact H

theorem certifiedRectangle_split (n:Fin 4→ℕ)(s a b h C:ℚ)
    (h00:closedDualRectangle n s a b (h/2) C)
    (h01:closedDualRectangle n s a (b+h/2) (h/2) C)
    (h10:closedDualRectangle n s (a+h/2) b (h/2) C)
    (h11:closedDualRectangle n s (a+h/2) (b+h/2) (h/2) C):
    closedDualRectangle n s a b h C:=by
  intro t v ht0 ht1 hv0 hv1
  have ha:(a+h/2+h/2:ℚ)=a+h:=by ring
  have hb:(b+h/2+h/2:ℚ)=b+h:=by ring
  have ht1':t≤(a+h/2+h/2:ℚ):=by simpa only[ha] using ht1
  have hv1':v≤(b+h/2+h/2:ℚ):=by simpa only[hb] using hv1
  by_cases ht:t≤(a+h/2:ℚ)
  · by_cases hv:v≤(b+h/2:ℚ)
    · exact h00 t v ht0 ht hv0 hv
    · exact h01 t v ht0 ht (le_of_not_ge hv) hv1'
  · by_cases hv:v≤(b+h/2:ℚ)
    · exact h10 t v (le_of_not_ge ht) ht1' hv0 hv
    · exact h11 t v (le_of_not_ge ht) ht1' (le_of_not_ge hv) hv1'

theorem certifiedRectangle_cover (n:Fin 4→ℕ)(C:ℚ)
    (h00:closedDualRectangle n 1 0 (-1) 1 C)(h01:closedDualRectangle n 1 0 0 1 C)
    (h10:closedDualRectangle n (-1) 0 (-1) 1 C)(h11:closedDualRectangle n (-1) 0 0 1 C):
    ∀s:ℂ,(s=1∨s=-1)→∀t v:ℝ,0≤t→t≤1→-1≤v→v≤1→
      dualBound (fun i=>(n i:ℤ)) (normalDualTarget s t v) (C:ℝ):=by
  rintro s (rfl|rfl) t v ht0 ht1 hv0 hv1
  · by_cases hv:v≤0
    · simpa using h00 t v (by simpa using ht0) (by simpa using ht1) (by simpa using hv0) (by simpa using hv)
    · simpa using h01 t v (by simpa using ht0) (by simpa using ht1) (by simpa using le_of_not_ge hv) (by simpa using hv1)
  · by_cases hv:v≤0
    · simpa using h10 t v (by simpa using ht0) (by simpa using ht1) (by simpa using hv0) (by simpa using hv)
    · simpa using h11 t v (by simpa using ht0) (by simpa using ht1) (by simpa using le_of_not_ge hv) (by simpa using hv1)
end R533.Actual
