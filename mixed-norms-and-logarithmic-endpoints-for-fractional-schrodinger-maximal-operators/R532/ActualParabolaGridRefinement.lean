module
public import R532.ActualParabolaDyadicGrid

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def gridLeft (a H:ℝ)(k j:ℕ):ℝ:=a+(j:ℝ)*gridWidth H k

def gridRight (a H:ℝ)(k j:ℕ):ℝ:=a+((j:ℝ)+1)*gridWidth H k

def gridSeparated (a H τ:ℝ)(k i l j:ℕ):Prop:=
  gridRight a H k i+τ*H ≤ gridLeft a H l j ∨
  gridRight a H l j+τ*H ≤ gridLeft a H k i

theorem gridSeparated_symm {a H τ:ℝ}{k i l j:ℕ}:
    gridSeparated a H τ k i l j → gridSeparated a H τ l j k i:=Or.symm

theorem gridCenter_left_right {a H:ℝ}(hH:0 < H)(k j:ℕ):
    gridLeft a H k j ≤ gridCenter a H k j ∧
      gridCenter a H k j ≤ gridRight a H k j:=by
  unfold gridLeft gridCenter gridRight
  have h:=gridWidth_pos hH k
  constructor <;> linarith

theorem gridBlock_nested_bounds {a H:ℝ}(hH:0 < H){k l i j:ℕ}
    (hk:k ≤ l)(hj:j ∈ gridBlock l k i):
    gridLeft a H k i ≤ gridLeft a H l j ∧
    gridRight a H l j ≤ gridRight a H k i:=by
  have hw:=gridWidth_pos hH l
  have he:=gridWidth_mul_factor H hk
  rcases Finset.mem_Ico.mp hj with ⟨hj₁,hj₂⟩
  have h₁:((i:ℝ)*(2:ℝ)^(l-k)) ≤ (j:ℝ):=by exact_mod_cast hj₁
  have h₂:(j:ℝ)+1 ≤ ((i:ℝ)+1)*(2:ℝ)^(l-k):=by exact_mod_cast hj₂
  have hh₁:=mul_le_mul_of_nonneg_right h₁ hw.le
  have hh₂:=mul_le_mul_of_nonneg_right h₂ hw.le
  have eq₁:(i:ℝ)*(2:ℝ)^(l-k)*gridWidth H l=(i:ℝ)*gridWidth H k:=by
    rw [mul_assoc,mul_comm ((2:ℝ)^(l-k)),he]
  have eq₂:((i:ℝ)+1)*(2:ℝ)^(l-k)*gridWidth H l=((i:ℝ)+1)*gridWidth H k:=by
    rw [mul_assoc,mul_comm ((2:ℝ)^(l-k)),he]
  rw [eq₁] at hh₁
  rw [eq₂] at hh₂
  exact ⟨by unfold gridLeft; linarith,by unfold gridRight; linarith⟩

theorem gridSeparated_refine_left {a H τ:ℝ}(hH:0 < H){k l b i j u:ℕ}
    (hkl:k ≤ l)(hu:u ∈ gridBlock l k i)
    (h:gridSeparated a H τ k i b j):
    gridSeparated a H τ l u b j:=by
  have hh:=gridBlock_nested_bounds (a:=a) hH hkl hu
  rcases h with h|h
  · left; linarith [hh.2]
  · right; linarith [hh.1]

theorem gridSeparated_refine_right {a H τ:ℝ}(hH:0 < H){k l b i j u:ℕ}
    (hkl:k ≤ l)(hu:u ∈ gridBlock l k i)
    (h:gridSeparated a H τ b j k i):
    gridSeparated a H τ b j l u:=
  gridSeparated_symm (gridSeparated_refine_left hH hkl hu (gridSeparated_symm h))

theorem gridSeparated_centers {a H τ:ℝ}(hH:0 < H){k i l j:ℕ}
    (h:gridSeparated a H τ k i l j):
    (gridCenter a H k i+τ*H ≤ gridCenter a H l j)∨
    (gridCenter a H l j+τ*H ≤ gridCenter a H k i):=by
  have hi:=gridCenter_left_right (a:=a) hH k i
  have hj:=gridCenter_left_right (a:=a) hH l j
  rcases h with h|h
  · left; linarith [hi.2,hj.1]
  · right; linarith [hi.1,hj.2]

theorem gridSeparated_coarse {a H:ℝ}(hH:0 < H){k i j:ℕ}
    (h:i+1 < j ∨ j+1 < i):
    gridSeparated a H ((2:ℝ)^k)⁻¹ k i k j:=by
  have hp:=gridWidth_pos hH k
  have hh:((2:ℝ)^k)⁻¹*H=gridWidth H k:=by unfold gridWidth; ring
  unfold gridSeparated gridLeft gridRight
  rw [hh]
  rcases h with h|h
  · left
    have h₁:(i:ℝ)+2 ≤ (j:ℝ):=by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]
  · right
    have h₁:(j:ℝ)+2 ≤ (i:ℝ):=by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right h₁ hp.le]

/-- The mixed refinement inequality on actual dyadic sums, simultaneously
at all usable levels k≤2b≤n, with uniform loss independent of scale. -/
theorem grid_mixed_refine {C a H τ:ℝ}(hC:0 ≤ C)(hH:0 < H)(hτ:0 < τ)
    {n k b i j:ℕ}(hk:k ≤ 2*b)(hb:2*b ≤ n)
    (hi:i < 2^k)(hj:j < 2^b)
    {f:ℕ→Packet}(hf:gridSupport C a H n f)
    (hsep:gridSeparated a H τ k i b j)
    {B:ℕ}(hB:10*(3*C+1) ≤ 2*τ*(B:ℝ)):
    mixed24 (gridSum f n k i) (gridSum f n b j) ≤
      ((B+1:ℕ):ℝ)*∑u ∈ gridBlock (2*b) k i,
        mixed24 (gridSum f n (2*b) u) (gridSum f n b j):=by
  rw [← gridSum_partition f hk hb]
  let S:=gridBlock (2*b) k i
  let r:=gridWidth H (2*b)
  let s:=gridWidth H b
  let g:=gridSum f n b j
  let F:=fun u=>gridSum f n (2*b) u
  let d:=gridCenter a H b j
  have hr:0 < r:=gridWidth_pos hH _
  have hs:0 < s:=gridWidth_pos hH _
  have hbn:b ≤ n:=by omega
  have hC':0 ≤ 3*C+1:=by linarith
  have hw:s ≤ H:=by
    have hh:=gridWidth_le hH.le (show 0 ≤ b by omega)
    rwa [gridWidth_level_zero] at hh
  have hci(u:ℕ):a+r/2+r*(u:ℝ)=gridCenter a H (2*b) u:=by
    unfold gridCenter r; ring
  have hhf:∀u ∈ S,HasFreq (F u) (tangentCap (3*C+1) (a+r/2+r*(u:ℝ)) r):=by
    intro u hu
    rw [hci]
    exact gridSum_freq hC hH hb (Finset.mem_range.mp (gridBlock_subset hk hi hu)) hf
  have hhg:HasFreq g (tangentCap (3*C+1) d s):=gridSum_freq hC hH hbn hj hf
  have hd:∀u ∈ S,|a+r/2+r*(u:ℝ)-d| ≤ H:=by
    intro u hu
    rw [hci]
    have h₁:=gridCenter_inside (a:=a) hH (Finset.mem_range.mp (gridBlock_subset hk hi hu))
    have h₂:=gridCenter_inside (a:=a) hH hj
    unfold d
    rw [abs_le]
    exact ⟨by linarith [h₁.1,h₂.2],by linarith [h₁.2,h₂.1]⟩
  have hside:(∀u ∈ S,d+τ*H ≤ a+r/2+r*(u:ℝ))∨
      (∀u ∈ S,a+r/2+r*(u:ℝ) ≤ d-τ*H):=by
    have hgc:=gridCenter_left_right (a:=a) hH b j
    rcases hsep with h|h
    · right
      intro u hu
      rw [hci]
      have hsub:=gridBlock_nested_bounds (a:=a) hH hk hu
      have hcc:=gridCenter_left_right (a:=a) hH (2*b) u
      unfold d
      linarith [hgc.1,hsub.2,hcc.2]
    · left
      intro u hu
      rw [hci]
      have hsub:=gridBlock_nested_bounds (a:=a) hH hk hu
      have hcc:=gridCenter_left_right (a:=a) hH (2*b) u
      unfold d
      linarith [hgc.2,hsub.1,hcc.1]
  exact parabola_relative_refinement S F g hC' hH hs hw hr
    (gridWidth_double H b) hτ hB hhf hhg hd hside

end
end R532.Decoupling
