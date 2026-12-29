module
public import R532.ActualOSWHeavyEvents

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem oswAbsSub (a b:ℝ):|a-b|≤|a|+|b|:= by
  simpa using abs_sub_le a 0 b

theorem oswInteger_diameter_card (I:Finset ℤ){D:ℝ}(hD:0≤ D)
    (h:∀a∈I,∀b∈I,|(a:ℝ)-(b:ℝ)|≤ D): (I.card:ℝ)≤ D+1:= by
  by_cases hI:I.Nonempty
  · let lo:= I.min' hI
    let hi:= I.max' hI
    have hlo:lo∈I:= Finset.min'_mem I hI
    have hhi:hi∈I:= Finset.max'_mem I hI
    have he:lo≤ hi:= Finset.min'_le I hi hhi
    have hSub:I⊆Finset.Icc lo hi:= fun a ha=> Finset.mem_Icc.mpr ⟨Finset.min'_le I a ha,Finset.le_max' I a ha⟩
    have hCard:I.card≤(hi-lo+1).toNat:=(Finset.card_le_card hSub).trans_eq (by rw [Int.card_Icc]; congr 1;omega)
    have hCard':(I.card:ℝ)≤(hi:ℝ)-lo+1:= by
      have he':0≤ hi-lo+1:= by omega
      exact_mod_cast (show (I.card:ℤ)≤ hi-lo+1 by omega)
    have hDiff:(hi:ℝ)-lo≤ D:=(le_abs_self _).trans (h hi hhi lo hlo)
    linarith
  · have he:I.card=0:= Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hI)
    rw [he,Nat.cast_zero]
    linarith

def oswCommonStripLabels (n:ℕ)(v:Bool)(x y:ℂ):Finset (ℤ×ℤ):=
  (oswStripLabels n).filter (fun q=> x∈oswGridStrip n v q∧ y∈oswGridStrip n v q)

theorem oswGridStrip_pair_residual {n:ℕ}{v:Bool}{x y:ℂ}{q:ℤ×ℤ}
    (hx:x∈oswGridStrip n v q)(hy:y∈oswGridStrip n v q):
    |((oswCoord v y).2-(oswCoord v x).2)-(rwScale 2 n*q.1)*((oswCoord v y).1-(oswCoord v x).1)|≤6*rwScale 2 n:= by
  let δ:= rwScale 2 n
  have Hx:|(oswCoord v x).2-(δ*q.1)*(oswCoord v x).1-δ*q.2|≤3*δ:= hx
  have Hy:|(oswCoord v y).2-(δ*q.1)*(oswCoord v y).1-δ*q.2|≤3*δ:= hy
  rw [show ((oswCoord v y).2-(oswCoord v x).2)-(δ*q.1)*((oswCoord v y).1-(oswCoord v x).1)=
    ((oswCoord v y).2-(δ*q.1)*(oswCoord v y).1-δ*q.2)-((oswCoord v x).2-(δ*q.1)*(oswCoord v x).1-δ*q.2) by ring]
  exact (oswAbsSub _ _).trans (by linarith only [Hx,Hy])

/-- True pair multiplicity in the finite standard strip net: slope
difference is controlled by the horizontal separation when large;
otherwise the vertical separation forces a large physical scale.
This is the uniform pair estimate (2.12) of the OSW thin-tube setup. -/
theorem oswCommonStripLabels_card (n:ℕ)(v:Bool)(x y:ℂ){κ:ℝ}(hκ:0<κ)
    (hSep:κ≤ max |(oswCoord v y).1-(oswCoord v x).1| |(oswCoord v y).2-(oswCoord v x).2|):
    ((oswCommonStripLabels n v x y).card:ℝ)≤7*(24/κ+1):= by
  let δ:= rwScale 2 n
  let dx:ℝ:=(oswCoord v y).1-(oswCoord v x).1
  let dy:ℝ:=(oswCoord v y).2-(oswCoord v x).2
  let F:= oswCommonStripLabels n v x y
  let A:= F.image Prod.fst
  have hδ:0<δ:= rwScale_pos (by norm_num) n
  have hRes(q:ℤ×ℤ)(hq:q∈F):|dy-(δ*q.1)*dx|≤6*δ:= oswGridStrip_pair_residual (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  have hSlope(q:ℤ×ℤ)(hq:q∈F):|(δ*q.1)|≤1:= by
    have hq₁: q.1∈Finset.Icc (-((2^n:ℕ):ℤ)) ((2^n:ℕ):ℤ):=(Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    obtain ⟨hlo,hhi⟩:= Finset.mem_Icc.mp hq₁
    have hR:(δ:ℝ)*((2^n:ℕ):ℝ)=1:= rwScale_total_width (by norm_num) n
    have hLo':-((2^n:ℕ):ℝ)≤(q.1:ℝ):= by exact_mod_cast hlo
    have hHi':(q.1:ℝ)≤((2^n:ℕ):ℝ):= by exact_mod_cast hhi
    exact abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left hLo' hδ.le,hR],by nlinarith only [mul_le_mul_of_nonneg_left hHi' hδ.le,hR]⟩
  have hACard:(A.card:ℝ)≤24/κ+1:= by
    by_cases hx:κ/2≤|dx|
    · apply oswInteger_diameter_card A (by positivity)
      intro a ha b hb
      obtain ⟨p,hp,hpa⟩:= Finset.mem_image.mp ha
      obtain ⟨q,hq,hqb⟩:= Finset.mem_image.mp hb
      have hR:|δ*((a:ℝ)-b)*dx|≤12*δ:= by
        rw [←hpa,←hqb,show δ*((p.1:ℝ)-q.1)*dx=(dy-(δ*q.1)*dx)-(dy-(δ*p.1)*dx) by ring]
        exact (oswAbsSub _ _).trans (by linarith only [hRes p hp,hRes q hq])
      rw [abs_mul,abs_mul,abs_of_pos hδ] at hR
      have hh : δ * (|(a:ℝ)-(b:ℝ)| * |dx|) ≤ δ * 12 := by nlinarith only [hR]
      have HH:|(a:ℝ)-(b:ℝ)| * |dx|≤12:= le_of_mul_le_mul_left hh hδ
      have H':|(a:ℝ)-(b:ℝ)| * (κ/2)≤12:=(mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans HH
      exact (le_div_iff₀ hκ).2 (by linarith only [H'])
    · by_cases hF:F.Nonempty
      · obtain ⟨p,hp⟩:= hF
        have hdy:κ≤|dy|:= by
          rcases le_max_iff.mp hSep with h|h
          · exact False.elim (hx (by linarith))
          · exact h
        have hBound:|dy|≤6*δ+|dx|:= by
          have H:= abs_add_le (dy-(δ*p.1)*dx) ((δ*p.1)*dx)
          rw [sub_add_cancel,abs_mul] at H
          exact H.trans (add_le_add (hRes p hp) (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hSlope p hp) (abs_nonneg dx)))
        have hδK:κ≤12*δ:= by linarith only [hdy,hBound,lt_of_not_ge hx]
        apply oswInteger_diameter_card A (by positivity)
        intro a ha b hb
        obtain ⟨p,hp,hpa⟩:= Finset.mem_image.mp ha
        obtain ⟨q,hq,hqb⟩:= Finset.mem_image.mp hb
        have H:δ* |(a:ℝ)-(b:ℝ)|≤2:= by
          rw [←hpa,←hqb,←abs_of_pos hδ,←abs_mul,mul_sub]
          exact (oswAbsSub _ _).trans (by linarith only [hSlope p hp,hSlope q hq])
        apply (le_div_iff₀ hκ).2
        exact (mul_le_mul_of_nonneg_left hδK (abs_nonneg _)).trans (by nlinarith only [H])
      · have hA:A=∅:= by dsimp[A];rw [Finset.not_nonempty_iff_eq_empty.mp hF];simp
        rw [hA,Finset.card_empty,Nat.cast_zero]
        positivity
  have hRow(a:ℤ)(ha:a∈A):((F.filter (fun q=> q.1= a)).card:ℝ)≤7:= by
    let I:Finset ℤ:=(F.filter (fun q=> q.1= a)).image Prod.snd
    have hI:I.card=(F.filter (fun q=> q.1= a)).card:= Finset.card_image_of_injOn (fun p hp q hq h=> Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h)
    rw [←hI]
    refine (oswInteger_diameter_card I (show (0:ℝ)≤6 by norm_num) ?_).trans_eq (by norm_num)
    intro i hi j hj
    obtain ⟨p,hp,hpi⟩:= Finset.mem_image.mp hi
    obtain ⟨q,hq,hqj⟩:= Finset.mem_image.mp hj
    have h1:(p.1:ℝ)=(q.1:ℝ):= by exact_mod_cast ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    have hpx:|(oswCoord v x).2-(δ*p.1)*(oswCoord v x).1-δ*p.2|≤3*δ:=(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have hqx:|(oswCoord v x).2-(δ*q.1)*(oswCoord v x).1-δ*q.2|≤3*δ:=(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    have HH:|δ*((i:ℝ)-j)|≤6*δ:= by
      rw [←hpi,←hqj,show δ*((p.2:ℝ)-q.2)=((oswCoord v x).2-(δ*q.1)*(oswCoord v x).1-δ*q.2)-((oswCoord v x).2-(δ*p.1)*(oswCoord v x).1-δ*p.2) by rw [h1];ring]
      exact (oswAbsSub _ _).trans (by linarith only [hpx,hqx])
    rw [abs_mul,abs_of_pos hδ] at HH
    exact le_of_mul_le_mul_left (by simpa only [mul_comm (6:ℝ) δ] using HH) hδ
  change (F.card:ℝ)≤ _
  rw [Finset.card_eq_sum_card_image Prod.fst F,Nat.cast_sum]
  calc
    _ ≤ ∑ _a ∈ A, (7:ℝ) := Finset.sum_le_sum hRow
    _ = 7*(A.card:ℝ) := by simp [nsmul_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hACard (by norm_num)

end
end R532
