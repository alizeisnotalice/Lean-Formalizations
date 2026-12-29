module
public import R532.ActualABCFiniteMap
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 1600000

def abcSign (y:ℤ):ℤ:=if y < 0 then -1 else 1
theorem abcSign_abs (y:ℤ):abcSign y*y=(y.natAbs:ℤ):=by
  by_cases h:y < 0
  · rw[abcSign,if_pos h];simp only [neg_mul,one_mul];exact (Int.ofNat_natAbs_of_nonpos h.le).symm
  · rw[abcSign,if_neg h,one_mul];exact (Int.natAbs_of_nonneg (le_of_not_gt h)).symm

/-- Magnitude pigeonhole on the actual signed fine grid. All retained
directions have a common sign and normalize by the same integer m. -/
theorem abc_signed_band (n:ℕ)(Y:Finset ℤ)(hY:Y.Nonempty){γ H a:ℝ}
    (ha:0 < a)(ha1:a ≤ 1)(hγ:0 < γ)
    (hYb:∀y∈Y,|delta n*(y:ℝ)| ≤ 1)
    (hNC:abcSlopeNC (delta n) γ H Y (fun y=>delta n*(y:ℝ)))
    (hSmall:H*(delta n)^(a*γ) ≤ 1/2):
    ∃Y'⊆Y,∃s m:ℤ,(s=1∨s= -1)∧0 < m∧(m:ℝ) ≤ 2*(delta n)^(-a)∧
      (Y.card:ℝ)/(4*(n+1:ℝ)) ≤ Y'.card∧
      (∀y∈Y',1 ≤ delta n*(m*s*y:ℤ)∧delta n*(m*s*y:ℤ) ≤ 2):=by
  let δ:=delta n
  have hd:0 < δ:=delta_pos n
  have hd1:δ ≤ 1:=delta_le_one n
  let Y₀:Finset ℤ:=Y.filter (fun y:ℤ=>δ^a < |δ*(y:ℝ)|)
  let Ybad:Finset ℤ:=Y.filter (fun y:ℤ=>|δ*(y:ℝ)| ≤ δ^a)
  have hδa:δ ≤ δ^a:=by
    have H:=Real.rpow_le_rpow_of_exponent_ge hd hd1 ha1
    simpa using H
  have hB:((Ybad.card:ℝ)) ≤ (Y.card:ℝ)/2:=by
    have H:=hNC 0 (δ^a) hδa
    simp only[sub_zero] at H
    rw[←Real.rpow_mul hd.le] at H
    exact H.trans (by nlinarith only[mul_le_mul_of_nonneg_right hSmall (show 0 ≤ (Y.card:ℝ) by positivity)])
  have hYsum:Y₀.card+Ybad.card=Y.card:=by
    have hDis:Disjoint Y₀ Ybad:=by
      apply Finset.disjoint_left.mpr
      intro y hy hb
      exact not_lt_of_ge (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hy).2
    have hU:Y₀∪Ybad=Y:=by
      ext y
      simp only[Y₀,Ybad,Finset.mem_union,Finset.mem_filter]
      constructor
      · intro h;exact h.elim And.left And.left
      · intro h
        rcases le_or_gt |δ*(y:ℝ)| (δ^a) with h'|h'
        · exact Or.inr ⟨h,h'⟩
        · exact Or.inl ⟨h,h'⟩
    rw[←Finset.card_union_of_disjoint hDis,hU]
  have hY₀:(Y.card:ℝ)/2 ≤ Y₀.card:=by
    have H:(Y₀.card:ℝ)+Ybad.card=Y.card:=by exact_mod_cast hYsum
    linarith only[H,hB]
  have hypos:0 < (Y.card:ℝ):=by exact_mod_cast hY.card_pos
  let k(y:ℤ):ℕ:=Nat.log 2 y.natAbs
  let f(y:ℤ):Bool×ℕ:=(decide (y < 0),k y)
  let J:Finset (Bool×ℕ):=Finset.univ×ˢFinset.range (n+1)
  have hk:∀y∈Y₀,k y ≤ n:=by
    intro y hy
    have h:=hYb y (Finset.mem_filter.mp hy).1
    rw[abs_mul,abs_of_pos hd,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at h
    have H:(y.natAbs:ℝ) ≤ (2:ℝ)^n:=le_of_mul_le_mul_left (h.trans_eq (delta_mul_pow n).symm) hd
    have H':y.natAbs ≤ 2^n:=by exact_mod_cast H
    have hL:=Nat.log_mono_right (b:=2) H'
    rw[Nat.log_pow (by norm_num:1 < (2:ℕ))] at hL
    exact hL
  have hJ:J.Nonempty:=by exact (Finset.univ_nonempty).product (show (Finset.range (n+1)).Nonempty from ⟨0,Finset.mem_range.mpr (by omega)⟩)
  have hF:∀y∈Y₀,f y∈J:=fun y hy=>Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le (hk y hy))⟩
  obtain ⟨j,hj,hjc⟩:=abc_finset_pigeonhole Y₀ J f hJ hF
  let Y':=@Finset.filter ℤ (fun y=>f y=j) (Classical.decPred _) Y₀
  have hY'mem:∀y:ℤ,y∈Y'↔y∈Y₀∧f y=j:=by intro y; simp only [Y',Finset.mem_filter]
  have hjn:j.2 ≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hj).2)
  have hJc:(J.card:ℝ)=2*(n+1:ℝ):=by simp[J,Finset.card_product,Nat.cast_mul]
  have hYc:(Y.card:ℝ)/(4*(n+1:ℝ)) ≤ Y'.card:=by
    rw[hJc] at hjc
    have HH := div_le_div_of_nonneg_right hY₀ (show 0≤2*(n+1:ℝ) by positivity)
    have he:((Y.card:ℝ)/2)/(2*(n+1:ℝ))=(Y.card:ℝ)/(4*(n+1:ℝ)):=by field_simp;ring
    rw[he] at HH
    exact HH.trans (by simpa [Y'] using hjc)
  have hY'ne:Y'.Nonempty:=Finset.card_pos.mp (by exact_mod_cast ((show 0 < (Y.card:ℝ)/(4*(n+1:ℝ)) by positivity).trans_le hYc))
  let s:ℤ:=if j.1 then -1 else 1
  let m:ℤ:=2^(n-j.2)
  have hm:0 < m:=by dsimp[m];positivity
  have hmR:0 < (m:ℝ):=by exact_mod_cast hm
  have hSign:∀y∈Y',s=abcSign y:=by
    intro y hy
    have he:decide (y < 0)=j.1:=congrArg Prod.fst ((hY'mem y).mp hy).2
    dsimp[s,abcSign]
    rw[←he]
    split <;> simp_all
  have hAbs:∀y∈Y',0 < y.natAbs:=by
    intro y hy
    have h:δ^a < |δ*(y:ℝ)|:=(Finset.mem_filter.mp ((hY'mem y).mp hy).1).2
    by_contra hh
    have h0:y=0:=by omega
    simp[h0] at h
    exact not_lt_of_ge (Real.rpow_nonneg hd.le a) h
  have hL:∀y∈Y',2^j.2 ≤ y.natAbs ∧ y.natAbs < 2^(j.2+1):=by
    intro y hy
    have he:k y=j.2:=congrArg Prod.snd ((hY'mem y).mp hy).2
    change Nat.log 2 y.natAbs=j.2 at he
    exact ⟨by rw[←he];exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (hAbs y hy)),
      by rw[←he];exact Nat.lt_pow_succ_log_self (by norm_num) _⟩
  have hmp:δ*(m:ℝ)*(2:ℝ)^j.2=1:=by
    dsimp[m]
    push_cast
    rw[mul_assoc,←pow_add,show n-j.2+j.2=n by omega,delta_mul_pow]
  have hBound:∀y∈Y',1 ≤ δ*(m*s*y:ℤ) ∧ δ*(m*s*y:ℤ) ≤ 2:=by
    intro y hy
    have he:(s*y:ℤ)=(y.natAbs:ℤ):=by rw[hSign y hy,abcSign_abs]
    rw[mul_assoc,he,Int.cast_mul,Int.cast_natCast,←mul_assoc]
    have h₁:(2:ℝ)^j.2 ≤ (y.natAbs:ℝ):=by exact_mod_cast (hL y hy).1
    have h₂:(y.natAbs:ℝ) < (2:ℝ)^(j.2+1):=by exact_mod_cast (hL y hy).2
    refine ⟨hmp ▸ mul_le_mul_of_nonneg_left h₁ (by positivity),?_⟩
    rw[pow_succ] at h₂
    have HH:=mul_le_mul_of_nonneg_left h₂.le (show 0 ≤ δ*(m:ℝ) by positivity)
    nlinarith only[HH,hmp]
  obtain ⟨y,hy⟩:=hY'ne
  have hsmall:δ^a < |δ*(y:ℝ)|:=(Finset.mem_filter.mp ((hY'mem y).mp hy).1).2
  have hsmall':δ^a < δ*(y.natAbs:ℝ):=by rwa[abs_mul,abs_of_pos hd,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at hsmall
  have hU:δ*(m:ℝ)*(y.natAbs:ℝ) ≤ 2:=by
    have H:=(hBound y hy).2
    rw[mul_assoc,hSign y hy,abcSign_abs,Int.cast_mul,Int.cast_natCast,←mul_assoc] at H
    exact H
  have hmBound:(m:ℝ) ≤ 2*δ^(-a):=by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hd a)
    have H:=mul_le_mul_of_nonneg_right hsmall'.le hmR.le
    rw[show 2*δ^(-a)*δ^a=2 by rw[mul_assoc,←Real.rpow_add hd,neg_add_cancel,Real.rpow_zero,mul_one]]
    nlinarith only[H,hU]
  exact ⟨Y', (fun y hy=>(Finset.mem_filter.mp ((hY'mem y).mp hy).1).1),s,m,by dsimp[s];split <;> simp,hm,hmBound,hYc,hBound⟩
end
end R532.OS29
