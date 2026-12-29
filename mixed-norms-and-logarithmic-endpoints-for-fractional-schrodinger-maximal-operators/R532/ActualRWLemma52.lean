module
public import R532.ActualRWSeparatedIdentity

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite weighted separated-scale energy bound (Ren–Wang
Lemma 5.2). The nonnegative weights include arbitrary multiplicities.
Coarse Δ-cells are physically separated, and the input relative
one-dimensional density is the actual mass of each dyadic ancestor
cell. The rich-cell count uses actual closed six-width containment.
No abstract pair intersection or energy assumption is used. -/
theorem rw_actual_lemma52 {m n:ℕ}(hm:m≤n)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p){K b:ℝ}(hK:0≤K)(hb:0<b)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m) (2^(n-m)))
    (hMass:∀k ≤ m,∀q,rwWeightedParentMass P v (2^(n-m)*2^k) q≤
      K*((2:ℝ)^k*rwScale 2 m)*rwWeightTotal P v):
    let N(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card
    ((∑t∈T.filter (fun t=>2≤N t),(N t)^2:ℕ):ℝ)≤
      8000000*K*(m+1)*(rwWeightTotal P v/b)^2:=by
  let N(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card
  let U:=T.filter (fun t=>2≤N t)
  have hE:=rwWeightedSeparated_energy hm P U v hv K hK hP
    (fun t ht=>hT t (Finset.mem_filter.mp ht).1) hSep hMass
  have hJ:=rwSeparatedEnergy_rich_lower P U v (rwScale 2 n) (2^(n-m)) b hb.le hv
    (fun t ht=>(Finset.mem_filter.mp ht).2)
  change b^2/2*((∑t∈U,(N t)^2:ℕ):ℝ)≤_ at hJ
  change ((∑t∈U,(N t)^2:ℕ):ℝ)≤_
  apply le_of_mul_le_mul_left _ (show 0<b^2/2 by positivity)
  exact (hJ.trans hE).trans_eq (by field_simp [hb.ne'] <;> ring)

theorem rw_actual_lemma52_card {m n:ℕ}(hm:m≤n)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p){K b:ℝ}(hK:0≤K)(hb:0<b){a:ℕ}(ha:2≤a)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m) (2^(n-m)))
    (hMass:∀k ≤ m,∀q,rwWeightedParentMass P v (2^(n-m)*2^k) q≤
      K*((2:ℝ)^k*rwScale 2 m)*rwWeightTotal P v)
    (hRich:∀t∈T,a≤(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card):
    (T.card:ℝ)≤8000000*K*(m+1)*(rwWeightTotal P v/((a:ℝ)*b))^2:=by
  have H:=rw_actual_lemma52 hm P T v hv hK hb hP hT hSep hMass
  let N(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card
  change ((∑t∈T.filter (fun t=>2≤N t),(N t)^2:ℕ):ℝ)≤_ at H
  have hAll:T.filter (fun t=>2≤N t)=T:=Finset.filter_true_of_mem
    (fun t ht=>ha.trans (hRich t ht))
  rw [hAll,Nat.cast_sum] at H
  simp only [Nat.cast_pow] at H
  have hA:0<(a:ℝ):=by exact_mod_cast (show 0<a by omega)
  have hLower:(T.card:ℝ)*(a:ℝ)^2≤∑t∈T,(N t:ℝ)^2:=by
    calc
      _=∑t∈T,(a:ℝ)^2:=by simp [nsmul_eq_mul]
      _≤_:=Finset.sum_le_sum (fun t ht=>by
        exact pow_le_pow_left₀ (Nat.cast_nonneg a) (by exact_mod_cast hRich t ht : (a:ℝ)≤(N t:ℝ)) 2)
  have hBound:=hLower.trans H
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hA)
  exact hBound.trans_eq (by field_simp [hA.ne',hb.ne'] <;> ring)

end
end R532
