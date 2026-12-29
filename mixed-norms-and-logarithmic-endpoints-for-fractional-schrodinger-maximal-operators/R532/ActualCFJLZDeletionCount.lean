module
public import R532.ActualCFJLZDeletion
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

def heavyCount {ρ:Type*}(P:ρ → Prop):List ρ → ℕ
  | []=>0
  | r::l=>if P r then 1+heavyCount P l else heavyCount P l

theorem heavyCount_pos_iff {ρ:Type*}(P:ρ → Prop)(l:List ρ):
    0<heavyCount P l ↔ ∃r∈l,P r:=by
  induction l with
  |nil=>simp [heavyCount]
  |cons a l ih=>
    by_cases h:P a
    · simp [heavyCount,h]
    · simp [heavyCount,h,ih,List.mem_cons]

theorem heavyDelete_record_threshold {ι ρ:Type*}[LinearOrder ρ](R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(G:Finset ι):
    ∀r∈(heavyDelete R carrier p hp G).1,p r<1 :=by
  induction G using Finset.strongInduction with
  |H G ih=>
    rw [heavyDelete]
    by_cases h:(heavyCandidates R carrier p G).Nonempty
    · simp only [dif_pos h]
      let a:=(heavyCandidates R carrier p G).min' h
      have ha:a∈heavyCandidates R carrier p G:=Finset.min'_mem _ _
      have hlt:=heavyCandidates_delete_lt R carrier p hp G ha
      have hss:G\carrier a⊂G:=Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset,fun he=>by rw [he] at hlt;omega⟩
      intro r hr
      rcases List.mem_cons.mp hr with he|he
      · rw [he];exact (heavyDelete_card_drop R carrier p hp G ha).2
      · exact ih _ hss r he
    · simp [dif_neg h]

/-- Exact multiplicative deletion count at a designated scale:
before its final recorded deletion at least one original member
survives. Deletions at other scales can only reduce the cardinality. -/
theorem heavyDelete_count_decay {ι ρ:Type*}[LinearOrder ρ](R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(P:ρ → Prop){q:ℝ}(hq:0<q)(hq1:q<1)
    (hpq:∀r∈R,P r → q ≤ p r)(G:Finset ι):
    let n:=heavyCount P (heavyDelete R carrier p hp G).1
    0<n → 1 ≤ (G.card:ℝ)*(1-q)^(n-1) :=by
  induction G using Finset.strongInduction with
  |H G ih=>
    rw [heavyDelete]
    by_cases h:(heavyCandidates R carrier p G).Nonempty
    · simp only [dif_pos h,heavyCount]
      let a:=(heavyCandidates R carrier p G).min' h
      let H:=G\carrier a
      let m:=heavyCount P (heavyDelete R carrier p hp H).1
      have ha:a∈heavyCandidates R carrier p G:=Finset.min'_mem _ _
      have hlt:H.card<G.card:=heavyCandidates_delete_lt R carrier p hp G ha
      have hss:H⊂G:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun he=>by rw [he] at hlt;omega⟩
      have hscale:0 ≤ 1-q:=by linarith
      have hGC:(H.card:ℝ) ≤ G.card:=by exact_mod_cast hlt.le
      have hGpos:1 ≤ (G.card:ℝ):=by exact_mod_cast (show 1 ≤ G.card by omega)
      change 0<(if P a then 1+m else m) → 1 ≤ (G.card:ℝ)*(1-q)^((if P a then 1+m else m)-1)
      by_cases hP:P a
      · rw [if_pos hP]
        intro hm
        by_cases hzero:m=0
        · rw [hzero];norm_num
          exact Finset.card_pos.mp (by omega :0<G.card)
        · have hM:0<m:=Nat.pos_of_ne_zero hzero
          have hPrev:1 ≤ (H.card:ℝ)*(1-q)^(m-1):=ih H hss hM
          have hDrop:(H.card:ℝ) ≤ (G.card:ℝ)*(1-q):=
            (heavyDelete_card_drop R carrier p hp G ha).1.trans
              (mul_le_mul_of_nonneg_left (by linarith only [hpq a (Finset.mem_filter.mp ha).1 hP]) (Nat.cast_nonneg _))
          calc
            _ ≤ (H.card:ℝ)*(1-q)^(m-1):=hPrev
            _ ≤ ((G.card:ℝ)*(1-q))*(1-q)^(m-1):=mul_le_mul_of_nonneg_right hDrop (pow_nonneg hscale _)
            _=(G.card:ℝ)*(1-q)^((1+m)-1):=by
              rw [mul_assoc,←pow_succ',show m-1+1=1+m-1 by omega]
      · rw [if_neg hP]
        intro hM
        exact (ih H hss hM).trans (mul_le_mul_of_nonneg_right hGC (pow_nonneg hscale _))
    · simp [dif_neg h,heavyCount]

/-- Convert the exact decay to the logarithmic number-of-records
estimate, with the +1 and the original group cardinality retained. -/
theorem heavyDelete_count_log {ι ρ:Type*}[LinearOrder ρ](R:Finset ρ)(carrier:ρ → Finset ι)
    (p:ρ → ℝ)(hp:∀r∈R,0 ≤ p r)(P:ρ → Prop){q:ℝ}(hq:0<q)(hq1:q<1)
    (hpq:∀r∈R,P r → q ≤ p r)(G:Finset ι):
    let n:=heavyCount P (heavyDelete R carrier p hp G).1
    0<n → (n:ℝ) ≤ 1+Real.log (G.card:ℝ)/q :=by
  intro n hn
  have hD:1 ≤ (G.card:ℝ)*(1-q)^(n-1):=heavyDelete_count_decay R carrier p hp P hq hq1 hpq G hn
  have hGC:0<(G.card:ℝ):=by
    by_contra! h
    have h0:(G.card:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    rw [h0,zero_mul] at hD
    linarith
  have hExp:1-q ≤ Real.exp (-q):=by linarith [Real.add_one_le_exp (-q)]
  have hD':1 ≤ (G.card:ℝ)*Real.exp (-(n-1:ℕ)*q):=by
    have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0 ≤ 1-q by linarith) hExp (n-1)) hGC.le
    rw [←Real.exp_nat_mul] at H
    convert hD.trans H using 1 <;> ring
  have hl:=Real.log_le_log (show (0:ℝ)<1 by norm_num) hD'
  rw [Real.log_one,Real.log_mul hGC.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  have hn':((n-1:ℕ):ℝ)=(n:ℝ)-1:=by simpa using (Nat.cast_sub (show 1 ≤ n by omega) : ((n-1:ℕ):ℝ)=(n:ℝ)-(1:ℕ))
  rw [hn'] at hl
  have hq' : (n:ℝ)-1  ≤  Real.log (G.card:ℝ)/q :=(le_div_iff₀ hq).mpr (by linarith only [hl])
  linarith

end R532.CFJLZSelection
