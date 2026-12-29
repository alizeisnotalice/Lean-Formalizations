module
public import R532.ActualParabolaMoments

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def gridWidth (H:ℝ)(n:ℕ):ℝ:=H/(2:ℝ)^n

def gridCenter (a H:ℝ)(n i:ℕ):ℝ:=a+((i:ℝ)+1/2)*gridWidth H n

def gridBlock (n k j:ℕ):Finset ℕ :=
  Finset.Ico (j*2^(n-k)) ((j+1)*2^(n-k))

def gridSum (f:ℕ→Packet)(n k j:ℕ):Packet:=∑i ∈ gridBlock n k j,f i

def gridMass (f:ℕ→Packet)(n k j:ℕ):ℝ:=∑i ∈ gridBlock n k j,mass6 (f i)

def gridSupport (C a H:ℝ)(n:ℕ)(f:ℕ→Packet):Prop:=
  ∀i < 2^n,HasFreq (f i) (tangentCap C (gridCenter a H n i) (gridWidth H n))

theorem gridWidth_pos {H:ℝ}(hH:0 < H)(n:ℕ):0 < gridWidth H n:=by
  unfold gridWidth; positivity

theorem gridWidth_le {H:ℝ}(hH:0 ≤ H){k n:ℕ}(hk:k ≤ n):
    gridWidth H n ≤ gridWidth H k:=by
  unfold gridWidth
  apply div_le_div_of_nonneg_left hH (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hk

theorem gridWidth_sub (H:ℝ){k n:ℕ}(hk:k ≤ n):
    gridWidth (gridWidth H k) (n-k)=gridWidth H n:=by
  rw [gridWidth,gridWidth,gridWidth,div_div,← pow_add,show k+(n-k)=n by omega]

theorem gridWidth_mul_factor (H:ℝ){k n:ℕ}(hk:k ≤ n):
    gridWidth H n*((2:ℝ)^(n-k))=gridWidth H k:=by
  rw [← gridWidth_sub H hk,gridWidth]
  field_simp

theorem gridWidth_double (H:ℝ)(b:ℕ):
    gridWidth H (2*b)*H=gridWidth H b^2:=by
  unfold gridWidth
  rw [two_mul,pow_add]
  field_simp

theorem gridWidth_level_zero (H:ℝ):gridWidth H 0=H:=by simp [gridWidth]

theorem gridCenter_inside {a H:ℝ}(hH:0 < H){n i:ℕ}(hi:i < 2^n):
    a ≤ gridCenter a H n i ∧ gridCenter a H n i ≤ a+H:=by
  unfold gridCenter
  have hw:=gridWidth_pos hH n
  have hi':(i:ℝ)+1 ≤ (2:ℝ)^n:=by exact_mod_cast hi
  constructor
  · nlinarith [show 0 ≤ (i:ℝ) by positivity]
  · have hh:((i:ℝ)+1/2)*gridWidth H n ≤ (2:ℝ)^n*gridWidth H n:=by
      apply mul_le_mul_of_nonneg_right _ hw.le
      linarith
    have he:(2:ℝ)^n*gridWidth H n=H:=by unfold gridWidth; field_simp
    linarith

theorem gridBlock_card (n k j:ℕ):
    (gridBlock n k j).card=2^(n-k):=by
  rw [gridBlock,Nat.card_Ico]
  rw [Nat.add_mul,one_mul,Nat.add_sub_cancel_left]

theorem gridBlock_subset {n k j:ℕ}(hk:k ≤ n)(hj:j < 2^k):
    gridBlock n k j ⊆ Finset.range (2^n):=by
  intro i hi
  have hi':= (Finset.mem_Ico.mp hi).2
  apply Finset.mem_range.mpr
  have hle:(j+1)*2^(n-k) ≤ 2^k*2^(n-k):=Nat.mul_le_mul_right _ (by omega)
  have he:2^k*2^(n-k)=2^n:=by rw [←pow_add,show k+(n-k)=n by omega]
  exact hi'.trans_le (hle.trans_eq he)

theorem gridBlock_shift {α:Type*}[AddCommMonoid α](f:ℕ→α)(n k j:ℕ):
    (∑i ∈ gridBlock n k j,f i)=
      ∑i ∈ Finset.range (2^(n-k)), f (j*2^(n-k)+i):=by
  rw [gridBlock,Nat.add_mul,one_mul,Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

theorem gridCenter_shift (a H:ℝ){n k j i:ℕ}(hk:k ≤ n):
    gridCenter a H n (j*2^(n-k)+i)=
      gridCenter (a+(j:ℝ)*gridWidth H k) (gridWidth H k) (n-k) i:=by
  simp only [gridCenter,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    gridWidth_sub H hk]
  have h:=gridWidth_mul_factor H hk
  nlinarith

/-- Dividing a genuine dyadic interval into finer intervals is a partition
of the actual fine indices. -/
theorem gridBlock_partition {n k l j:ℕ}(hkl:k ≤ l)(hln:l ≤ n):
    (gridBlock l k j).biUnion (gridBlock n l)=gridBlock n k j:=by
  classical
  have hpow:2^(n-k)=2^(l-k)*2^(n-l):=by
    rw [← pow_add,show (l-k)+(n-l)=n-k by omega]
  have hp:0 < (2:ℕ)^(n-l):=by positivity
  ext i
  simp only [Finset.mem_biUnion,gridBlock,Finset.mem_Ico,hpow]
  constructor
  · rintro ⟨b,⟨hb₁,hb₂⟩,hi₁,hi₂⟩
    constructor
    · calc
        j*(2^(l-k)*2^(n-l))=(j*2^(l-k))*2^(n-l):=by ac_rfl
        _ ≤ b*2^(n-l):=Nat.mul_le_mul_right _ hb₁
        _ ≤ i:=hi₁
    · calc
        i < (b+1)*2^(n-l):=hi₂
        _ ≤ ((j+1)*2^(l-k))*2^(n-l):=Nat.mul_le_mul_right _ (by omega)
        _ = _:=by ac_rfl
  · rintro ⟨hi₁,hi₂⟩
    refine ⟨i/2^(n-l),⟨?_,?_⟩,?_,?_⟩
    · apply (Nat.le_div_iff_mul_le hp).mpr
      convert hi₁ using 1 <;> ac_rfl
    · apply (Nat.div_lt_iff_lt_mul hp).mpr
      convert hi₂ using 1 <;> ac_rfl
    · exact Nat.div_mul_le_self _ _
    · exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)

theorem gridBlock_disjoint (n l:ℕ){i j:ℕ}(h:i≠j):
    Disjoint (gridBlock n l i) (gridBlock n l j):=by
  apply Finset.disjoint_left.mpr
  intro b hi hj
  rcases Finset.mem_Ico.mp hi with ⟨hi₁,hi₂⟩
  rcases Finset.mem_Ico.mp hj with ⟨hj₁,hj₂⟩
  rcases lt_or_gt_of_ne h with hlt|hlt
  · have hh:=Nat.mul_le_mul_right (2^(n-l)) (show i+1 ≤ j by omega)
    omega
  · have hh:=Nat.mul_le_mul_right (2^(n-l)) (show j+1 ≤ i by omega)
    omega

theorem gridBlock_sum_partition {α:Type*}[AddCommMonoid α](f:ℕ→α)
    {n k l j:ℕ}(hkl:k ≤ l)(hln:l ≤ n):
    (∑b ∈ gridBlock l k j,∑i ∈ gridBlock n l b,f i)=∑i ∈ gridBlock n k j,f i:=by
  classical
  rw [← gridBlock_partition hkl hln,Finset.sum_biUnion]
  exact fun i hi j hj hij=>gridBlock_disjoint n l hij

theorem gridSum_partition (f:ℕ→Packet){n k l j:ℕ}(hkl:k ≤ l)(hln:l ≤ n):
    (∑b ∈ gridBlock l k j, gridSum f n l b)=gridSum f n k j:=
  gridBlock_sum_partition _ hkl hln

theorem gridMass_partition (f:ℕ→Packet){n k l j:ℕ}(hkl:k ≤ l)(hln:l ≤ n):
    (∑b ∈ gridBlock l k j, gridMass f n l b)=gridMass f n k j:=
  gridBlock_sum_partition _ hkl hln

theorem gridMass_nonneg (f:ℕ→Packet)(n k j:ℕ):0 ≤ gridMass f n k j:=
  Finset.sum_nonneg fun i hi=>mass6_nonneg _

theorem gridCenter_mem_block {a H:ℝ}(hH:0 < H){n k j i:ℕ}
    (hk:k ≤ n)(hi:i ∈ gridBlock n k j):
    |gridCenter a H n i-gridCenter a H k j|≤gridWidth H k:=by
  have him:=Finset.mem_Ico.mp hi
  have hw:=gridWidth_pos hH n
  have hp:=gridWidth_mul_factor H hk
  have hn₁:((j:ℝ)*(2:ℝ)^(n-k)) ≤ (i:ℝ):=by exact_mod_cast him.1
  have hn₂:(i:ℝ)+1 ≤ ((j:ℝ)+1)*(2:ℝ)^(n-k):=by exact_mod_cast him.2
  have h₁:=mul_le_mul_of_nonneg_right hn₁ hw.le
  have h₂:=mul_le_mul_of_nonneg_right hn₂ hw.le
  have e₁:(j:ℝ)*(2:ℝ)^(n-k)*gridWidth H n=(j:ℝ)*gridWidth H k:=by
    rw [mul_assoc,mul_comm ((2:ℝ)^(n-k)),hp]
  have e₂:((j:ℝ)+1)*(2:ℝ)^(n-k)*gridWidth H n=((j:ℝ)+1)*gridWidth H k:=by
    rw [mul_assoc,mul_comm ((2:ℝ)^(n-k)),hp]
  rw [e₁] at h₁
  rw [e₂] at h₂
  unfold gridCenter
  rw [abs_le]
  have hwk:=gridWidth_pos hH k
  constructor <;> nlinarith

/-- Every actual sum of fine packets over a dyadic block has the true
coarse tangent frequency support, with fixed enlargement 3C+1. -/
theorem gridSum_freq {C a H:ℝ}(hC:0 ≤ C)(hH:0 < H){n k j:ℕ}
    (hk:k ≤ n)(hj:j < 2^k){f:ℕ→Packet}(hf:gridSupport C a H n f):
    HasFreq (gridSum f n k j) (tangentCap (3*C+1) (gridCenter a H k j) (gridWidth H k)):=by
  apply hasFreq_sum
  intro i hi
  have hib:=Finset.mem_range.mp (gridBlock_subset hk hj hi)
  exact hasFreq_mono (hf i hib)
    (tangentCap_coarsen hC (gridWidth_pos hH n).le
      (gridWidth_le hH.le hk) (gridCenter_mem_block hH hk hi))

theorem gridSupport_restrict {C a H:ℝ}{n k j:ℕ}(hk:k ≤ n)(hj:j < 2^k)
    {f:ℕ→Packet}(hf:gridSupport C a H n f):
    gridSupport C (a+(j:ℝ)*gridWidth H k) (gridWidth H k) (n-k)
      (fun i=>f (j*2^(n-k)+i)):=by
  intro i hi
  rw [← gridCenter_shift a H hk,gridWidth_sub H hk]
  apply hf
  apply Finset.mem_range.mp (gridBlock_subset hk hj _)
  apply Finset.mem_Ico.mpr
  constructor
  · omega
  · rw [Nat.add_mul,one_mul]
    omega

end
end R532.Decoupling
