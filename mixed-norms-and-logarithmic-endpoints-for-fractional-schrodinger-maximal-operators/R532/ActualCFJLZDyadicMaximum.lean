module
public import R532.ActualCFJLZStieltjesComplex
public import Mathlib.Data.Nat.Pairing

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def dyadicPairs (N:ℕ):Finset (ℕ×ℕ):=
  ((Finset.range N) ×ˢ (Finset.range (2^N))).filter (fun j=>j.2<2^j.1)

theorem dyadicPairs_mem {N n k:ℕ}(hn:n<N)(hk:k<2^n):
    (n,k)∈dyadicPairs N:=by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hn,Finset.mem_range.mpr
    (hk.trans_le (Nat.pow_le_pow_right (by norm_num) hn.le))⟩,hk⟩

theorem dyadic_score_max (P:ℕ  →  ℕ  →  ℝ){B q:ℝ}(hB:0  ≤  B)(hq:0  ≤  q)(hq1:q<1)
    (hP:∀n k,k<2^n  →  0  ≤  P n k ∧ P n k  ≤  B*q^n):
    ∃n k,k<2^n ∧ ∀m l,l<2^m  →  P m l  ≤  P n k :=by
  by_cases hh:∃n k,k<2^n ∧ 0<P n k
  · obtain ⟨n₀,k₀,hk₀,hpos⟩:=hh
    have hLim:Tendsto (fun n:ℕ=>B*q^n) atTop (𝓝 0):=by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul B
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hLim.eventually (Iio_mem_nhds hpos))
    let N':=max N (n₀+1)
    let S:=dyadicPairs N'
    have hS:S.Nonempty:=⟨(n₀,k₀),dyadicPairs_mem (by unfold N';omega) hk₀⟩
    obtain ⟨⟨n,k⟩,hnk,hMax⟩:=Finset.exists_max_image S (fun j=>P j.1 j.2) hS
    refine ⟨n,k,(Finset.mem_filter.mp hnk).2,?_⟩
    intro m l hl
    by_cases hm:m<N'
    · exact hMax (m,l) (dyadicPairs_mem hm hl)
    · have H:=hN m (by unfold N' at hm;omega)
      have H₀:=hMax (n₀,k₀) (dyadicPairs_mem (by unfold N';omega) hk₀)
      exact (hP m l hl).2.trans (H.le.trans H₀)
  · push_neg at hh
    refine ⟨0,0,by simp,?_⟩
    intro m l hl
    exact (hh m l hl).trans (hP 0 0 (by simp)).1

theorem dyadicMax_exists (P:ℕ → ℕ → ℝ)(B q:ℝ)(hB:0 ≤ B)(hq:0 ≤ q)(hq1:q<1)
    (hP:∀n k,k<2^n → 0 ≤ P n k ∧ P n k ≤ B*q^n):
    ∃d:ℕ,(Nat.unpair d).2<2^(Nat.unpair d).1 ∧
      ∀m l,l<2^m → P m l ≤ P (Nat.unpair d).1 (Nat.unpair d).2 :=by
    obtain ⟨n,k,hk,h⟩:=dyadic_score_max P hB hq hq1 hP
    exact ⟨Nat.pair n k,by simpa using And.intro hk h⟩

def dyadicMaxCode (P:ℕ → ℕ → ℝ)(B q:ℝ)(hB:0 ≤ B)(hq:0 ≤ q)(hq1:q<1)
    (hP:∀n k,k<2^n → 0 ≤ P n k ∧ P n k ≤ B*q^n):ℕ :=
  Nat.find (dyadicMax_exists P B q hB hq hq1 hP)

theorem dyadicMaxCode_spec (P:ℕ → ℕ → ℝ)(B q:ℝ)(hB:0 ≤ B)(hq:0 ≤ q)(hq1:q<1)
    (hP:∀n k,k<2^n → 0 ≤ P n k ∧ P n k ≤ B*q^n):
    let d:=dyadicMaxCode P B q hB hq hq1 hP
    (Nat.unpair d).2<2^(Nat.unpair d).1 ∧
       ∀m l,l<2^m → P m l ≤ P (Nat.unpair d).1 (Nat.unpair d).2 :=by
  exact Nat.find_spec (dyadicMax_exists P B q hB hq hq1 hP)

def dyadicMaxProperty {X:Type*}(P:X  →  ℕ  →  ℕ  →  ℝ)(d:ℕ)(z:X):Prop :=
  (Nat.unpair d).2<2^(Nat.unpair d).1 ∧
    ∀m l,l<2^m  →  P z m l  ≤  P z (Nat.unpair d).1 (Nat.unpair d).2

theorem dyadicMaxProperty_measurable {X:Type*}[MeasurableSpace X](P:X  →  ℕ  →  ℕ  →  ℝ)
    (hm:∀m l,Measurable (fun z=>P z m l))(d:ℕ):
    MeasurableSet {z|dyadicMaxProperty P d z}:=by
  by_cases hd:(Nat.unpair d).2<2^(Nat.unpair d).1
  · have hEq:{z|dyadicMaxProperty P d z}=
      ⋂m:ℕ,⋂l:ℕ, if l<2^m then {z|P z m l  ≤  P z (Nat.unpair d).1 (Nat.unpair d).2} else Set.univ :=by
        ext z
        simp only [dyadicMaxProperty,Set.mem_ofPred_eq,hd,true_and,Set.mem_iInter]
        constructor
        · intro h m l
          by_cases hh:l<2^m
          · simpa [hh] using h m l hh
          · simp [hh]
        · intro h m l hl
          simpa [hl] using h m l
    rw [hEq]
    exact MeasurableSet.iInter (fun m=>MeasurableSet.iInter (fun l=>by
      by_cases hh:l<2^m
      · simpa [hh] using measurableSet_le (hm m l) (hm (Nat.unpair d).1 (Nat.unpair d).2)
      · simp [hh]))
  · simp only [dyadicMaxProperty,hd,false_and,Set.setOf_false,MeasurableSet.empty]

theorem dyadicMax_selection_measurable {X:Type*}[MeasurableSpace X](P:X  →  ℕ  →  ℕ  →  ℝ)
    (hm:∀m l,Measurable (fun z=>P z m l))(B q:ℝ)(hB:0  ≤  B)(hq:0  ≤  q)(hq1:q<1)
    (hP:∀z n k,k<2^n  →  0  ≤  P z n k ∧ P z n k  ≤  B*q^n):
    Measurable (fun z=>dyadicMaxCode (P z) B q hB hq hq1 (hP z)) :=by
  have hFib:∀d:ℕ,MeasurableSet {z|dyadicMaxCode (P z) B q hB hq hq1 (hP z)=d}:=by
    intro d
    have hEq:{z|dyadicMaxCode (P z) B q hB hq hq1 (hP z)=d}=
        {z|dyadicMaxProperty P d z} ∩ ⋂r∈Finset.range d,{z|¬dyadicMaxProperty P r z}:=by
      ext z
      simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Set.mem_iInter,Finset.mem_range]
      constructor
      · intro hz
        have h:=dyadicMaxCode_spec (P z) B q hB hq hq1 (hP z)
        change dyadicMaxProperty P (dyadicMaxCode (P z) B q hB hq hq1 (hP z)) z at h
        rw [hz] at h
        refine ⟨h,?_⟩
        intro r hr hR
        have H:=Nat.find_min (dyadicMax_exists (P z) B q hB hq hq1 (hP z)) (show r<dyadicMaxCode (P z) B q hB hq hq1 (hP z) by rw [hz];exact hr)
        exact H hR
      · rintro ⟨h,hh⟩
        have H:=dyadicMax_exists (P z) B q hB hq hq1 (hP z)
        apply le_antisymm (Nat.find_min' H h)
        by_contra! hlt
        exact hh _ hlt (dyadicMaxCode_spec (P z) B q hB hq hq1 (hP z))
    rw [hEq]
    exact (dyadicMaxProperty_measurable P hm d).inter
      ((Finset.range d).finite_toSet.measurableSet_biInter (fun r _=>(dyadicMaxProperty_measurable P hm r).compl))
  intro S hS
  have hEq:(fun z=>dyadicMaxCode (P z) B q hB hq hq1 (hP z)) ⁻¹' S=
      ⋃d:S,{z|dyadicMaxCode (P z) B q hB hq hq1 (hP z)=(d:ℕ)}:=by
    ext z
    simp
  rw [hEq]
  exact MeasurableSet.iUnion (fun d:S=>hFib d)

end R532.CFJLZSelection
