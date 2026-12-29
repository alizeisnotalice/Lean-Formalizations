module
public import R532.ActualWWGridPhysicalInputs

@[expose] public section
namespace R532
open Set Finset
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000

/-- Two actual crossings with the same coarse line-parameter cell
and the same reference line, traversed at a genuine angle separation,
cannot be far apart on the reference line. -/
theorem ww_broad_crossing_distance {α v V:ℝ}(hα:0 < α)(hv:0 < v)(hV:0 ≤ V)
    (z a b:ℝ×ℝ)(x y:ℝ)(hY:|y| ≤ V)
    (hA:z.1-z.2*x=a.1-a.2*x)(hB:z.1-z.2*y=b.1-b.2*y)
    (hSep:α ≤ |a.2-z.2|)
    (hCell:rwFloorCell v a=rwFloorCell v b):
    |x-y| ≤ (1+V)*v/α:=by
  have hAc:=rwFloorCell_member hv a
  have hBc:=rwFloorCell_member hv b
  rw [←hCell] at hBc
  have hC:=rwCell_coordinate_close hAc hBc
  have he:(a.2-z.2)*(x-y)=(a.1-b.1)-(a.2-b.2)*y:=by
    linarith only [hA,hB,show (a.2-z.2)*(x-y)-(a.1-b.1)+(a.2-b.2)*y =
      (z.1-z.2*x-(a.1-a.2*x))-(z.1-z.2*y-(b.1-b.2*y)) by ring]
  have h1:|(a.2-b.2)*y| ≤ v*V:=by rw [abs_mul];exact mul_le_mul hC.2.le hY (abs_nonneg _) hv.le
  have h2:|(a.2-z.2)*(x-y)| ≤ (1+V)*v:=by rw [he];have H:=abs_sub_le (a.1-b.1) 0 ((a.2-b.2)*y);simp only [sub_zero,zero_sub,abs_neg] at H;linarith
  rw [abs_mul] at h2
  apply (le_div_iff₀ hα).2
  simpa only [mul_comm α] using (mul_le_mul_of_nonneg_right hSep (abs_nonneg _)).trans h2

 /-- Literal broad-step cover bound from a single reference row with
true relative NC. Each retained point chooses an actual other line
crossing at angle >= alpha; the occupied coarse parameter cells
cover these chosen lines. No target-equivalent lower-cover input. -/
theorem ww_actual_broad_cover_lower {δ α v V s A:ℝ}
    (hδ:0 < δ)(hα:0 < α)(hα1:α ≤ 1)(hv:δ ≤ v)(hV:0 ≤ V)(hs:0 ≤ s)(hA:0 < A)
    (S:Finset (ℤ×ℤ))(hS:S.Nonempty)(x:(ℤ×ℤ) → ℝ)(z:ℝ×ℝ)(g:(ℤ×ℤ) → ℝ×ℝ)
    (hX:∀a∈S,|x a| ≤ V)
    (hLine:∀a∈S,z.1-z.2*x a=(g a).1-(g a).2*x a)
    (hSep:∀a∈S,α ≤ |(g a).2-z.2|)
    (hNC:∀c r:ℝ,δ ≤ r → ((S.filter (fun a=>|x a-c| ≤ r)).card:ℝ) ≤ A*r^s*S.card):
    1  ≤  ((S.image (fun a=>rwFloorCell v (g a))).card:ℝ)*A*((1+V)*v/α)^s:=by
  let f:=fun a=>rwFloorCell v (g a)
  let T:=S.image f
  let R:ℝ:=(1+V)*v/α
  have hv0:0 < v:=hδ.trans_le hv
  have hR:δ ≤ R:=by
    apply (le_div_iff₀ hα).2
    calc
      _ ≤ δ:=by simpa using mul_le_mul_of_nonneg_left hα1 hδ.le
      _ ≤ v:=hv
      _ ≤ _:=by simpa using mul_le_mul_of_nonneg_right (show 1 ≤ 1+V by linarith) hv0.le
  have hF:∀q∈T,((S.filter (fun a=>f a=q)).card:ℝ) ≤ A*R^s*S.card:=by
    intro q hq
    obtain ⟨b,hb,hbq⟩:=Finset.mem_image.mp hq
    have hSub:S.filter (fun a=>f a=q)⊆S.filter (fun a=>|x a-x b| ≤ R):=by
      intro a ha
      obtain ⟨haS,haq⟩:=Finset.mem_filter.mp ha
      have hEq:rwFloorCell v (g a)=rwFloorCell v (g b):=haq.trans hbq.symm
      exact Finset.mem_filter.mpr ⟨haS,ww_broad_crossing_distance hα hv0 hV z (g a) (g b) (x a) (x b) (hX b hb)
        (hLine a haS) (hLine b hb) (hSep a haS) hEq⟩
    exact (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ) ≤ _).trans (hNC (x b) R hR)
  have hSum:(S.card:ℝ) ≤ (T.card:ℝ)*A*R^s*S.card:=by
    calc
      _ = ∑q∈T,((S.filter (fun a=>f a=q)).card:ℝ):=by rw [←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image f S
      _ ≤ ∑q∈T,A*R^s*(S.card:ℝ):=Finset.sum_le_sum hF
      _=_:=by simp [nsmul_eq_mul];ring
  have hS0:0 < (S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hS
  exact (mul_le_mul_iff_of_pos_right hS0).1 (by simpa only [one_mul] using hSum)

end
end R532
