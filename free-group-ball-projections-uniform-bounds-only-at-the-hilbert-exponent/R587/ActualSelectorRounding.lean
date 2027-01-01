module
public import R587.ActualGapLengthBound
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Real

/-- The exact floor from the paper; one L for the entire word law. -/
def chosenL (center:ℝ)(k c N:ℕ):ℕ:=⌊((N:ℝ)-center)/(k+1+c)⌋₊

theorem chosenL_ge {center:ℝ}{k c N L₀:ℕ}
    (h:(L₀:ℝ)*(k+1+c)+center≤N):
    L₀≤chosenL center k c N:=by
  have hp:0<(k:ℝ)+1+c:=by positivity
  have he:(L₀:ℝ)≤((N:ℝ)-center)/(k+1+c):=(le_div_iff₀ hp).mpr (by linarith)
  unfold chosenL
  exact Nat.le_floor he

theorem chosenL_remainder {center:ℝ}{k c N:ℕ}(h:center≤N):
    0≤(N:ℝ)-center-(chosenL center k c N:ℝ)*(k+1+c) ∧
      (N:ℝ)-center-(chosenL center k c N:ℝ)*(k+1+c)<(k:ℝ)+1+c:=by
  have hp:0<(k:ℝ)+1+c:=by positivity
  have hz:0≤((N:ℝ)-center)/(k+1+c):=div_nonneg (sub_nonneg.mpr h) hp.le
  have h₁:=Nat.floor_le hz
  have h₂:=Nat.lt_floor_add_one (((N:ℝ)-center)/(k+1+c))
  rw [le_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  unfold chosenL
  constructor <;> nlinarith

theorem ceil_abs_le (x:ℝ):|((Int.ceil x:ℤ):ℝ)|≤|x|+1:=by
  have h₁:=Int.le_ceil x
  have h₂:=Int.ceil_lt_add_one x
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x,le_abs_self x]

theorem chosenL_alpha_bound {center:ℝ}{k c N H:ℕ}{E:ℝ}
    (hc:center≤N)(hL:0<chosenL center k c N)(hE:|((H:ℝ)-center)|≤E):
    |((integerAlpha H (chosenL center k c N) k c N:ℤ):ℝ)|≤
      1+(E+(k:ℝ)+1+c)/(chosenL center k c N:ℝ):=by
  let L:=chosenL center k c N
  have hp:(0:ℝ)<L:=by exact_mod_cast hL
  obtain ⟨h₁,h₂⟩:=chosenL_remainder hc
  change 0≤(N:ℝ)-center-(L:ℝ)*(k+1+c) at h₁
  change (N:ℝ)-center-(L:ℝ)*(k+1+c)<(k:ℝ)+1+c at h₂
  have h₃:|(H:ℝ)+(L:ℝ)*(k+1+c)-N|≤E+(k:ℝ)+1+c:=by
    rw [abs_le] at hE ⊢
    constructor <;> linarith
  unfold integerAlpha
  change |((Int.ceil (((H:ℝ)+(L:ℝ)*(k+1+c)-N)/L):ℤ):ℝ)|≤_
  calc
    _≤|((H:ℝ)+(L:ℝ)*(k+1+c)-N)/L|+1:=ceil_abs_le _
    _≤_:=by rw [abs_div,abs_of_pos hp];linarith [div_le_div_of_nonneg_right h₃ hp.le]

/-- With a common center and a deterministic error budget on any good
word, the original normalized integer shift bound follows, without
changing the exact selector for bad words. -/
theorem chosenL_good_shift {center η E:ℝ}{k c N H M L₀:ℕ}
    (hM:0<M)(hL₀:0<L₀)(hN:(L₀:ℝ)*(k+1+c)+center≤N)
    (hE:|(H:ℝ)-center|≤E)
    (hbudget:1+(E+(k:ℝ)+1+c)/L₀≤η*M):
    |((integerAlpha H (chosenL center k c N) k c N:ℤ):ℝ)|/(M:ℝ)≤η:=by
  have hL:=chosenL_ge hN
  have hLp:0<chosenL center k c N:=hL₀.trans_le hL
  have hc:center≤N:=by nlinarith [show 0≤(L₀:ℝ)*(k+1+c) by positivity]
  have hEp:0≤E:= (abs_nonneg _).trans hE
  have hL₀p:(0:ℝ)<L₀:=by exact_mod_cast hL₀
  have hLp':(0:ℝ)<chosenL center k c N:=by exact_mod_cast hLp
  have hL':(L₀:ℝ)≤chosenL center k c N:=by exact_mod_cast hL
  have hb:=chosenL_alpha_bound hc hLp hE
  have hcomp:(E+(k:ℝ)+1+c)/(chosenL center k c N:ℝ)≤(E+(k:ℝ)+1+c)/L₀:=
    div_le_div_of_nonneg_left (by positivity) hL₀p hL'
  apply (div_le_iff₀ (by exact_mod_cast hM)).mpr
  linarith

end PaperGenerator
end R587
