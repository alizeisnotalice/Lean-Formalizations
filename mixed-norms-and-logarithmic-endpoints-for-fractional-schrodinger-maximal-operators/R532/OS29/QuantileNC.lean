module
public import R532.OS29.Quantile

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def lineNC (d s A:ℝ)(X:Finset ℝ):Prop:=
    ∀u r:ℝ,d≤r→((X.filter fun x=>|x-u|≤r).card:ℝ)≤A*r^s*X.card

def weightedLineNC (d s A:ℝ)(X:Finset ℝ)(w:ℝ→ℝ):Prop:=
    ∀u r:ℝ,d≤r→∑x∈X.filter (fun x=>|x-u|≤r),w x≤A*r^s*(∑x∈X,w x)

/-- Actual finite Frostman thinning into a set of comparable critical
cardinality, with no uniformity assumptions on its initial multiplicities. -/
theorem weighted_line_thin {d s A:ℝ}(hd:0<d)(hd1:d≤1)(hs:0≤s)(hA:1≤A)
    (S:Finset ℝ)(w:ℝ→ℝ)(hw:∀x∈S,0≤w x)(hW:0<∑x∈S,w x)
    (hNC:weightedLineNC d s A S w):
    ∃X⊆S,(d^(-s))/(2*A)≤X.card ∧ (X.card:ℝ)≤d^(-s) ∧ lineNC d s (4*A) X:=by
  let W:=∑x∈S,w x
  have hS:S.Nonempty:=by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hW
  have hdPow:0<d^s:=Real.rpow_pos_of_pos hd _
  have hdpOne:d^s≤1:=Real.rpow_le_one hd.le hd1 hs
  have hAp:0<A:=by linarith
  have hAd:0<A*d^s:=by positivity
  have hpow: d^(-s)=1/d^s:=by rw [Real.rpow_neg hd.le,one_div]
  by_cases hcase:1≤A*d^s
  · obtain ⟨x,hx⟩:=hS
    refine ⟨{x},Finset.singleton_subset_iff.mpr hx,?_,?_,?_⟩
    · rw [Finset.card_singleton,Nat.cast_one,hpow,div_div]
      apply (div_le_iff₀ (by positivity : 0<d^s*(2*A))).2
      nlinarith
    · rw [Finset.card_singleton,Nat.cast_one,hpow]
      exact (le_div_iff₀ hdPow).2 (by simpa using hdpOne)
    · intro u r hr
      have hcard:((({x}:Finset ℝ).filter fun x=>|x-u|≤r).card:ℝ)≤1:=by
        exact_mod_cast (Finset.card_filter_le ({x}:Finset ℝ) _).trans_eq (Finset.card_singleton x)
      have hR:1≤A*r^s:=hcase.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hr hs) hAp.le)
      simp only [Finset.card_singleton,Nat.cast_one,mul_one]
      linarith
  · let h:=A*d^s*W
    have hh:0<h:=by dsimp [h,W]; positivity
    let u:=1/(A*d^s)
    let N:=⌊u⌋₊
    have hu:1≤u:=(le_div_iff₀ hAd).2 (by linarith)
    have hu0:0≤u:=by linarith
    have hNle:(N:ℝ)≤u:=Nat.floor_le hu0
    have hNgt:u<(N:ℝ)+1:=Nat.lt_floor_add_one _
    have hNp:1≤(N:ℝ):=by
      have hh':1≤N:=Nat.le_floor (by simpa using hu)
      exact_mod_cast hh'
    have hNhalf:u/2≤N:=by linarith
    have hmass:(N:ℝ)*h≤W:=by
      calc
        _ ≤ u*h:=mul_le_mul_of_nonneg_right hNle hh.le
        _ = W:=by dsimp [u,h]; field_simp
    have hatom:∀x∈S,w x≤h:=by
      intro x hx
      have hsub:x∈S.filter (fun y=>|y-x|≤d):=Finset.mem_filter.mpr ⟨hx,by simp [hd.le]⟩
      exact (Finset.single_le_sum (f:=w) (fun y hy=>hw y (Finset.mem_filter.mp hy).1) hsub).trans (hNC x d le_rfl)
    obtain ⟨X,hXS,hXcard,hX⟩:=actual_line_quantiles S hS w hw hh hatom N hmass
    refine ⟨X,hXS,?_,?_,?_⟩
    · rw [hXcard,hpow,div_div]
      have he:1/(d^s*(2*A))=u/2:=by dsimp [u]; field_simp
      rw [he]; exact hNhalf
    · rw [hXcard,hpow]
      apply hNle.trans
      dsimp [u]
      apply div_le_div_of_nonneg_left (by norm_num) hdPow
      exact le_mul_of_one_le_left hdPow.le hA
    · intro c r hr
      have hrp:0<r:=hd.trans_le hr
      have hR:∀x:ℝ,(|x-c|≤r)↔(c-r≤x∧x≤c+r):=by
        intro x; rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      have hfilter:(X.filter fun x=>|x-c|≤r)=X.filter (fun x=>c-r≤x∧x≤c+r):=by ext; simp only [Finset.mem_filter,hR]
      have hfilter':(S.filter fun x=>|x-c|≤r)=S.filter (fun x=>c-r≤x∧x≤c+r):=by ext; simp only [Finset.mem_filter,hR]
      have he:=hX (c-r) (c+r) (by linarith)
      rw [←hfilter,←hfilter'] at he
      have hdiv:((∑x∈S.filter (fun x=>|x-c|≤r),w x)/h)≤r^s/d^s:=by
        apply (div_le_iff₀ hh).2
        have hrw:=hNC c r hr
        have hEq:r^s/d^s*h=A*r^s*W:=by dsimp [h]; field_simp
        exact hrw.trans_eq hEq.symm
      have hRpow:1≤r^s/d^s:=(le_div_iff₀ hdPow).2 (by simpa using Real.rpow_le_rpow hd.le hr hs)
      have hmult:(r^s/d^s)≤2*A*r^s*N:=by
        have hp:1/(A*d^s)≤2*(N:ℝ):=by dsimp [u] at hNhalf; linarith
        have he:r^s/d^s=(1/(A*d^s))*(A*r^s):=by field_simp
        rw [he]
        calc
          _ ≤ (2*(N:ℝ))*(A*r^s):=mul_le_mul_of_nonneg_right hp (by positivity)
          _ = _:=by ring
      rw [hXcard]
      linarith [he.trans (add_le_add_left hdiv _)]

end
end R532.OS29
