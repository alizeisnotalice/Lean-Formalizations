module
public import Mathlib

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact consecutive half-open interval construction used in the
measure-to-separated-point step of CFJLZ Lemma 2.3 (arXiv:2612.37186v1).
The index order is later the actual quadtree order. -/
def cfjlzPrefix (w:ℕ→ℝ)(k:ℕ):ℝ:=∑ i∈Finset.range k,w i

def cfjlzRoundedBit (w:ℕ→ℝ)(k:ℕ):ℤ:=
  ⌈cfjlzPrefix w (k+1)⌉-⌈cfjlzPrefix w k⌉

def cfjlzSelected (w:ℕ→ℝ)(a b:ℕ):Finset ℕ:=
  (Finset.Ico a b).filter (fun k=>cfjlzRoundedBit w k=1)

theorem cfjlzPrefix_succ (w:ℕ→ℝ)(k:ℕ):
    cfjlzPrefix w (k+1)=cfjlzPrefix w k+w k:=Finset.sum_range_succ _ _

theorem cfjlzRoundedBit_nonneg (w:ℕ→ℝ)(h₀:∀i,0≤w i)(k:ℕ):0≤cfjlzRoundedBit w k:=by
  unfold cfjlzRoundedBit
  rw [cfjlzPrefix_succ]
  exact sub_nonneg.mpr (Int.ceil_mono (le_add_of_nonneg_right (h₀ k)))

theorem cfjlzRoundedBit_le_one (w:ℕ→ℝ)(h₁:∀i,w i<1)(k:ℕ):cfjlzRoundedBit w k≤1:=by
  unfold cfjlzRoundedBit
  rw [cfjlzPrefix_succ,sub_le_iff_le_add,add_comm (1:ℤ),←Int.ceil_add_one]
  exact Int.ceil_mono (add_le_add le_rfl (h₁ k).le)

theorem cfjlzRoundedBit_boole (w:ℕ→ℝ)(h₀:∀i,0≤w i)(h₁:∀i,w i<1)(k:ℕ):
    cfjlzRoundedBit w k=(if cfjlzRoundedBit w k=1 then (1:ℤ) else 0):=by
  have hL:=cfjlzRoundedBit_nonneg w h₀ k
  have hU:=cfjlzRoundedBit_le_one w h₁ k
  split_ifs with h
  · exact h
  · omega

theorem cfjlzRoundedBit_positive_mass (w:ℕ→ℝ)(h₀:∀i,0≤w i)(k:ℕ)
    (hk:cfjlzRoundedBit w k=1):0<w k:=by
  by_contra! hh
  have hz:w k=0:=le_antisymm hh (h₀ k)
  unfold cfjlzRoundedBit at hk
  rw [cfjlzPrefix_succ,hz,add_zero,sub_self] at hk
  omega

/-- A selected index really corresponds to an integer lying in its
assigned half-open interval. -/
theorem cfjlzRoundedBit_integer (w:ℕ→ℝ)(h₀:∀i,0≤w i)(h₁:∀i,w i<1)(k:ℕ):
    cfjlzRoundedBit w k=1 ↔ ∃j:ℤ, (j:ℝ)∈Ico (cfjlzPrefix w k) (cfjlzPrefix w (k+1)):=by
  constructor
  · intro h
    refine ⟨⌈cfjlzPrefix w k⌉,Int.le_ceil _,?_⟩
    apply Int.lt_ceil.mp
    unfold cfjlzRoundedBit at h
    omega
  · rintro ⟨j,hj⟩
    have ha:⌈cfjlzPrefix w k⌉≤j:=Int.ceil_le.mpr hj.1
    have hb:j<⌈cfjlzPrefix w (k+1)⌉:=Int.lt_ceil.mpr hj.2
    have hc:=cfjlzRoundedBit_le_one w h₁ k
    unfold cfjlzRoundedBit at hc ⊢
    omega

theorem cfjlzSelected_card_exact (w:ℕ→ℝ)(h₀:∀i,0≤w i)(h₁:∀i,w i<1){a b:ℕ}(hab:a≤b):
    ((cfjlzSelected w a b).card:ℤ)=⌈cfjlzPrefix w b⌉-⌈cfjlzPrefix w a⌉:=by
  have H (n:ℕ):(∑ k∈Finset.range n, cfjlzRoundedBit w k)=⌈cfjlzPrefix w n⌉-⌈cfjlzPrefix w 0⌉:=
    Finset.sum_range_sub (fun k=>⌈cfjlzPrefix w k⌉) n
  unfold cfjlzSelected
  rw [Finset.natCast_card_filter]
  simp_rw [←cfjlzRoundedBit_boole w h₀ h₁]
  rw [Finset.sum_Ico_eq_sub _ hab,H b,H a]
  ring

theorem cfjlzSelected_card_interval (w:ℕ→ℝ)(h₀:∀i,0≤w i)(h₁:∀i,w i<1){a b:ℕ}(hab:a≤b):
    (∑ i∈Finset.Ico a b,w i)-1 < ((cfjlzSelected w a b).card:ℝ) ∧
      ((cfjlzSelected w a b).card:ℝ) < 1+∑ i∈Finset.Ico a b,w i:=by
  have hEq:=congrArg (fun j:ℤ=>(j:ℝ)) (cfjlzSelected_card_exact w h₀ h₁ hab)
  push_cast at hEq
  have hSum:(∑ i∈Finset.Ico a b,w i)=cfjlzPrefix w b-cfjlzPrefix w a:=Finset.sum_Ico_eq_sub _ hab
  rw [hSum]
  constructor <;> linarith [Int.le_ceil (cfjlzPrefix w a),Int.ceil_lt_add_one (cfjlzPrefix w a),
    Int.le_ceil (cfjlzPrefix w b),Int.ceil_lt_add_one (cfjlzPrefix w b)]

theorem cfjlzSelected_card_whole (w:ℕ→ℝ)(h₀:∀i,0≤w i)(h₁:∀i,w i<1)(N:ℕ):
    cfjlzPrefix w N≤((cfjlzSelected w 0 N).card:ℝ):=by
  have hEq:=congrArg (fun j:ℤ=>(j:ℝ)) (cfjlzSelected_card_exact w h₀ h₁ (Nat.zero_le N))
  push_cast at hEq
  have hZ:cfjlzPrefix w 0=0:=by simp [cfjlzPrefix]
  rw [hZ,Int.ceil_zero,Int.cast_zero,sub_zero] at hEq
  exact (Int.le_ceil _).trans_eq hEq.symm

theorem cfjlzSelected_mem (w:ℕ→ℝ)(a b k:ℕ):
    k∈cfjlzSelected w a b ↔ a≤k ∧ k<b ∧ cfjlzRoundedBit w k=1:=by
  simp only [cfjlzSelected,Finset.mem_filter,Finset.mem_Ico,and_assoc]

end
end R532
