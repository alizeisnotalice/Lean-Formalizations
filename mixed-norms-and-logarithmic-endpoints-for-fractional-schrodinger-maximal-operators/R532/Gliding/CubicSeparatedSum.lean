module
public import R532.Gliding.CubicPacketDecay
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

theorem cubicReciprocalSquare_sum {A:ℝ}(hA:1≤A)(K:ℕ):
    ∑k∈Finset.range (K+1),((A+(k:ℝ))^2)⁻¹≤2/A:=by
  have hA₀:0<A:=zero_lt_one.trans_le hA
  have H:∀n:ℕ,∑k∈Finset.range n,((A+(k:ℝ)+1)^2)⁻¹≤A⁻¹-(A+(n:ℝ))⁻¹:=by
    intro n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      have hP:0<A+(n:ℝ):=by positivity
      have hQ:0<A+(n:ℝ)+1:=by positivity
      have h₁:((A+(n:ℝ)+1)^2)⁻¹≤(A+(n:ℝ))⁻¹-(A+(n:ℝ)+1)⁻¹:=by
        field_simp [hP.ne',hQ.ne']
        nlinarith
      rw [← add_assoc A (n:ℝ) 1]
      linarith only [ih,h₁]
  have hShift:∑k∈Finset.range (K+1),((A+(k:ℝ))^2)⁻¹=((A^2)⁻¹)+(∑k∈Finset.range K,((A+(k:ℝ)+1)^2)⁻¹):=by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ,Nat.cast_zero,add_zero,add_assoc,add_comm]
  rw [hShift]
  have hI:(A^2)⁻¹≤A⁻¹:=inv_anti₀ hA₀ (by nlinarith)
  have hP:0≤(A+(K:ℝ))⁻¹:=by positivity
  linarith only [H K,hI,hP,show 2/A=2*A⁻¹ by ring]

def cubicBandIndex {ι:Type*}(Y:ι→ℝ)(r x D:ℝ)(i:ι):ℕ×Bool:=
  (⌊(|x-Y i|-D)/r⌋₊,decide (x ≤ Y i))

theorem cubicBandIndex_injOn {ι:Type*}(I:Finset ι)(Y:ι→ℝ){r x D:ℝ}(hr:0<r)
    (hSep:∀i ∈ I, ∀j ∈ I, i ≠ j → r ≤ |Y i-Y j|)
    (hDist:∀i ∈ I, D ≤ |x-Y i|):
    Set.InjOn (cubicBandIndex Y r x D) (↑I:Set ι):=by
  intro i hi j hj hEq
  by_contra hne
  let k:=⌊(|x-Y i|-D)/r⌋₊
  have hk:⌊(|x-Y j|-D)/r⌋₊=k:=(congrArg Prod.fst hEq).symm
  have hF₁:0≤(|x-Y i|-D)/r:=div_nonneg (sub_nonneg.mpr (hDist i hi)) hr.le
  have hF₂:0≤(|x-Y j|-D)/r:=div_nonneg (sub_nonneg.mpr (hDist j hj)) hr.le
  have hiL: (k:ℝ)≤(|x-Y i|-D)/r:=Nat.floor_le hF₁
  have hiU:(|x-Y i|-D)/r<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have hjL: (k:ℝ)≤(|x-Y j|-D)/r:=by rw [← hk];exact Nat.floor_le hF₂
  have hjU:(|x-Y j|-D)/r<(k:ℝ)+1:=by rw [← hk];exact Nat.lt_floor_add_one _
  have hD₁:|x-Y i|-|x-Y j|<r:=by
    have hA:= (div_lt_iff₀ hr).mp hiU
    have hB: (k:ℝ)*r≤ |x-Y j|-D:=(le_div_iff₀ hr).mp hjL
    nlinarith only [hA,hB]
  have hD₂:|x-Y j|-|x-Y i|<r:=by
    have hA:= (div_lt_iff₀ hr).mp hjU
    have hB: (k:ℝ)*r≤ |x-Y i|-D:=(le_div_iff₀ hr).mp hiL
    nlinarith only [hA,hB]
  have hS:decide (x≤Y i)=decide (x≤Y j):=congrArg Prod.snd hEq
  have hJ:|Y i-Y j|<r:=by
    by_cases h:x≤Y i
    · have h':x≤Y j:=of_decide_eq_true (hS.symm.trans (decide_eq_true h))
      rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr h')] at hD₁ hD₂
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
    · have h':¬x≤Y j:=of_decide_eq_false (hS.symm.trans (decide_eq_false h))
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))),abs_of_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h')))] at hD₁ hD₂
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  exact (not_lt_of_ge (hSep i hi j hj hne)) hJ

theorem cubicSeparated_power_sum_le_range {ι:Type*}(I:Finset ι)(Y:ι→ℝ){r x D:ℝ}(hr:0<r)(hD:0≤D)
    (hSep:∀i ∈ I, ∀j ∈ I, i ≠ j → r ≤ |Y i-Y j|)
    (hDist:∀i ∈ I, D ≤ |x-Y i|)(K p:ℕ)
    (hK:∀i∈I,⌊(|x-Y i|-D)/r⌋₊≤K):
    ∑i∈I,((1+|x-Y i| /r)^p)⁻¹≤2*(∑k∈Finset.range (K+1),((1+D/r+(k:ℝ))^p)⁻¹):=by
  classical
  let f:=cubicBandIndex Y r x D
  let g:ℕ×Bool→ℝ:=fun q=>((1+D/r+(q.1:ℝ))^p)⁻¹
  have hf:=cubicBandIndex_injOn I Y hr hSep hDist
  have hSub:I.image f⊆(Finset.range (K+1)) ×ˢ (Finset.univ:Finset Bool):=by
    intro q hq
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hq
    simp only [f,cubicBandIndex,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true]
    exact Nat.lt_succ_of_le (hK i hi)
  have h₁:∑i∈I,((1+|x-Y i| /r)^p)⁻¹≤∑i∈I,g (f i):=by
    apply Finset.sum_le_sum
    intro i hi
    have hP:0≤(|x-Y i|-D)/r:=div_nonneg (sub_nonneg.mpr (hDist i hi)) hr.le
    have hL:=Nat.floor_le hP
    unfold g f cubicBandIndex
    change ((1+|x-Y i| /r)^p)⁻¹≤((1+D/r+(⌊(|x-Y i|-D)/r⌋₊:ℝ))^p)⁻¹
    have H:1+D/r+(⌊(|x-Y i|-D)/r⌋₊:ℝ)≤1+|x-Y i| /r:=by linarith only [hL,show (|x-Y i|-D)/r=|x-Y i|/r-D/r by ring]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) H _)
  calc
    _≤∑i∈I,g (f i):=h₁
    _=∑q∈I.image f,g q:=by rw [Finset.sum_image (fun i hi j hj h=>hf hi hj h)]
    _≤∑q∈(Finset.range (K+1)) ×ˢ (Finset.univ:Finset Bool),g q:=Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>by unfold g;positivity)
    _=_:=by
      rw [Finset.sum_product];unfold g
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,Finset.mul_sum]

theorem cubicSeparated_square_tail {ι:Type*}(I:Finset ι)(Y:ι→ℝ){r x D:ℝ}(hr:0<r)(hD:0≤D)
    (hSep:∀i ∈ I, ∀j ∈ I, i ≠ j → r ≤ |Y i-Y j|)
    (hDist:∀i ∈ I, D ≤ |x-Y i|):
    ∑i∈I,((1+|x-Y i| /r)^2)⁻¹≤4/(1+D/r):=by
  classical
  let K:=I.sup (fun i=>⌊(|x-Y i|-D)/r⌋₊)
  have H:=cubicSeparated_power_sum_le_range I Y hr hD hSep hDist K 2 (fun i hi=>Finset.le_sup (f:=fun i=>⌊(|x-Y i|-D)/r⌋₊) hi)
  exact H.trans (by
    have HH:=cubicReciprocalSquare_sum (A:=1+D/r) (by linarith [div_nonneg hD hr.le]) K
    linarith only [mul_le_mul_of_nonneg_left HH (show (0:ℝ)≤2 by norm_num),show 4/(1+D/r)=2*(2/(1+D/r)) by ring])

end
end R532
