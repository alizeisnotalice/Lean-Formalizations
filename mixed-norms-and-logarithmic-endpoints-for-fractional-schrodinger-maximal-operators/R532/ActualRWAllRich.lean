module
public import R532.ActualRWLemma52

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwAllTubeUniverse (n:ℕ):Finset (ℤ×ℤ):=
  Finset.Icc (-((2^n:ℕ):ℤ)) ((2^n:ℕ):ℤ) ×ˢ
    Finset.Icc ((-((2^n:ℕ):ℤ))-18) (((2*(2^n):ℕ):ℤ)+18)

theorem rwClosed_tube_universe (n:ℕ){p t:ℤ×ℤ}
    (hp:rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (ht:-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)
    (h:rwClosedSixIncidence (rwScale 2 n) (rwScale 2 n) p t):
    t∈rwAllTubeUniverse n:=by
  let δ:=rwScale 2 n
  let N:ℕ:=2^n
  have hδ:0<δ:=rwScale_pos (by norm_num) _
  have hN:δ*N=1:=rwScale_total_width (by norm_num) _
  let a:ℝ:=δ*t.1
  let b:ℝ:=δ*t.2
  let x:ℝ:=δ*p.1
  let y:ℝ:=δ*p.2
  have hp' := hp (rwCell_lower_mem hδ p)
  have hx:|x| ≤1:=abs_le.mpr ⟨by dsimp[x];linarith [hp'.1.1],hp'.1.2.le⟩
  have hy:0≤y∧y≤1:=⟨hp'.2.1,hp'.2.2.le⟩
  have ha:|a| ≤1:=abs_le.mpr ⟨ht.1,by dsimp[a];linarith only [ht.2,hδ]⟩
  have hax:|a*x| ≤1:=by rw [abs_mul];exact (mul_le_mul ha hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hRes:|y-a*x-b| ≤18*δ:=rwClosed_corner_residual hδ hp ht h
  obtain ⟨hL,hU⟩:=abs_le.mp hRes
  obtain ⟨hAxL,hAxU⟩:=abs_le.mp hax
  have hB0:-(N:ℝ)-18≤(t.2:ℝ):=by
    apply le_of_mul_le_mul_left _ hδ
    change δ*((-(N:ℝ))-18)≤b
    nlinarith only [hN,hU,hAxU,hy.1]
  have hB1:(t.2:ℝ)≤2*N+18:=by
    apply le_of_mul_le_mul_left _ hδ
    change b≤δ*(2*(N:ℝ)+18)
    nlinarith only [hN,hL,hAxL,hy.2]
  have hA0:-(N:ℝ)≤(t.1:ℝ):=le_of_mul_le_mul_left (by nlinarith only [hN,ht.1]) hδ
  have hA1:(t.1:ℝ)≤(N:ℝ):=le_of_mul_le_mul_left (by nlinarith only [hN,ht.2,hδ]) hδ
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by exact_mod_cast hA0,by exact_mod_cast hA1⟩,
    Finset.mem_Icc.mpr ⟨by exact_mod_cast hB0,by exact_mod_cast hB1⟩⟩

def rwAllRichTubes (n m:ℕ)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(b:ℝ):Finset (ℤ×ℤ):=
  (rwAllTubeUniverse n).filter (fun t=>
    (-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)∧
    2≤(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card)

theorem rwAllRichTubes_exact (n m:ℕ)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ){b:ℝ}(hb:0<b)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)(t:ℤ×ℤ):
    t∈rwAllRichTubes n m P v b↔
      (-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1)∧
      2≤(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card:=by
  constructor
  · intro h;exact (Finset.mem_filter.mp h).2
  · intro h
    have hRich:(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).Nonempty:=
      Finset.card_pos.mp (by omega)
    obtain ⟨q,hq⟩:=hRich
    have hMass:b≤rwTubeCoarseMass P v (rwScale 2 n) (2^(n-m)) t q:=(Finset.mem_filter.mp hq).2
    have hExists:∃p∈P,rwClosedSixIncidence (rwScale 2 n) (rwScale 2 n) p t:=by
      by_contra hh
      push_neg at hh
      have hz:rwTubeCoarseMass P v (rwScale 2 n) (2^(n-m)) t q=0:=by
        unfold rwTubeCoarseMass rwWeightedParentMass
        exact Finset.sum_eq_zero (fun p hp=>by simp [rwTubePointWeight,hh p (Finset.mem_filter.mp hp).1])
      rw [hz] at hMass
      exact (not_le_of_gt hb) hMass
    obtain ⟨p,hp,hI⟩:=hExists
    exact Finset.mem_filter.mpr ⟨rwClosed_tube_universe n (hP p hp) h.1 hI,h⟩

theorem rw_actual_lemma52_all {m n:ℕ}(hm:m≤n)(P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hv:∀p∈P,0≤v p){K b:ℝ}(hK:0≤K)(hb:0<b)
    (hP:∀p∈P,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hSep:rwCoarseSeparated P (rwScale 2 m) (2^(n-m)))
    (hMass:∀k ≤ m,∀q,rwWeightedParentMass P v (2^(n-m)*2^k) q≤
      K*((2:ℝ)^k*rwScale 2 m)*rwWeightTotal P v):
    ((∑t∈rwAllRichTubes n m P v b,(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card^2:ℕ):ℝ)≤
      8000000*K*(m+1)*(rwWeightTotal P v/b)^2:=by
  let T:=rwAllRichTubes n m P v b
  have hT:∀t∈T,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1:=fun t ht=>
    ((rwAllRichTubes_exact n m P v hb hP t).1 ht).1
  have H:=rw_actual_lemma52 hm P T v hv hK hb hP hT hSep hMass
  have he:T.filter (fun t=>2≤(rwRichCoarseCells P v (rwScale 2 n) (2^(n-m)) b t).card)=T:=
    Finset.filter_true_of_mem (fun t ht=>((rwAllRichTubes_exact n m P v hb hP t).1 ht).2)
  simpa only [he] using H

end
end R532
