module
public import R532.ActualRWAbsolutePairs

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwClosedCommonTubes (T:Finset (ℤ×ℤ))(δ:ℝ)(p q:ℤ×ℤ):Finset (ℤ×ℤ):=
  T.filter (fun t=>rwClosedSixIncidence δ δ p t∧rwClosedSixIncidence δ δ q t)

/-- The number of distinct physical fine-grid tubes simultaneously
containing two closed-sixwidth point cubes is O(1/w), not O(1/w²).
The slope interval has length O(δ/w) and each exact integer slope
has O(1) admissible integer intercepts. -/
theorem rwAbsolute_common_count {δ:ℝ}(hδ:0<δ)(T:Finset (ℤ×ℤ)){p q:ℤ×ℤ}
    (hp:rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hq:rwCell δ q⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hw:0<rwCornerDistance δ p q):
    ((rwClosedCommonTubes T δ p q).card:ℝ)≤22000/rwCornerDistance δ p q:=by
  let V:=rwClosedCommonTubes T δ p q
  let w:=rwCornerDistance δ p q
  have hw1:w≤1:=rwCornerDistance_le_one hδ hp hq
  by_cases hV:V.Nonempty
  · obtain ⟨t,ht⟩:=hV
    obtain ⟨htT,htp,htq⟩:=Finset.mem_filter.mp ht
    have hSlope:((V.image Prod.fst).card:ℝ)≤291/w:=by
      have H:=rwInt_interval_count (V.image Prod.fst) t.1 (show 0≤144/w by positivity)
        (fun a ha=>by
          obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ha
          obtain ⟨huT,hup,huq⟩:=Finset.mem_filter.mp hu
          exact rwClosed_common_slope_bound hδ hp hq (hT _ huT) (hT _ htT) hup huq htp htq hw)
      apply H.trans
      apply (le_div_iff₀ hw).2
      have he:(2*(144/w)+3)*w=288+3*w:=by field_simp [show w≠0 from hw.ne'] <;> ring
      rw [he];linarith only [hw1]
    have hIntercept:∀a∈V.image Prod.fst,((V.filter (fun t=>t.1=a)).card:ℝ)≤75:=by
      intro a ha
      obtain ⟨v,hv,hva⟩:=Finset.mem_image.mp ha
      obtain ⟨hvT,hvp,hvq⟩:=Finset.mem_filter.mp hv
      let W:=V.filter (fun t=>t.1=a)
      have hC:(W.image Prod.snd).card=W.card:=by
        apply Finset.card_image_of_injOn
        intro x hx y hy he
        exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he
      have H₀:=rwInt_interval_count (W.image Prod.snd) v.2 (show 0≤(36:ℝ) by norm_num)
        (fun b hb=>by
          obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hb
          obtain ⟨huV,hua⟩:=Finset.mem_filter.mp hu
          obtain ⟨huT,hup,huq⟩:=Finset.mem_filter.mp huV
          exact rwClosed_same_slope_intercept hδ hp (hT _ huT) (hT _ hvT) hup hvp (hua.trans hva.symm))
      rw [hC] at H₀
      norm_num at H₀
      exact_mod_cast H₀
    change (V.card:ℝ)≤_
    rw [Finset.card_eq_sum_card_image Prod.fst V,Nat.cast_sum]
    calc
      _≤∑a∈V.image Prod.fst,(75:ℝ):=Finset.sum_le_sum hIntercept
      _=75*(V.image Prod.fst).card:=by simp [nsmul_eq_mul,mul_comm]
      _≤75*(291/w):=mul_le_mul_of_nonneg_left hSlope (by norm_num)
      _≤22000/w:=by
        rw [←mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) hw.le
  · change (V.card:ℝ)≤_
    rw [Finset.not_nonempty_iff_eq_empty.mp hV,Finset.card_empty,Nat.cast_zero]
    positivity

end
end R532
