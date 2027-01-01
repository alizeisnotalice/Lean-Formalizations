module
public import R587.ActualMarkedLength
public import R587.ActualGroupBall
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator

/-- The integer shift is chosen before the row and column. It is defined
for every word, not merely on the later probabilistic good event. -/
def integerAlpha (H L k c N:ℕ):ℤ:=
  Int.ceil (((H:ℝ)+(L:ℝ)*(k+1+c)-N)/L)

theorem integer_selector_iff {L k:ℕ}(hL:0<L)(H c N d:ℕ)(i j:Fin k):
    L*(k+1-i.val+j.val+d)+H≤N ↔
      (d:ℤ)-(c:ℤ)+integerAlpha H L k c N≤(i.val:ℤ)-(j.val:ℤ):=by
  have hi:i.val≤k+1:=by omega
  have hp:(0:ℝ)<L:=by exact_mod_cast hL
  have h₀ : ((L*(k+1-i.val+j.val+d)+H:ℕ):ℝ)=(L:ℝ)*((k:ℝ)+1-i.val+j.val+d)+H:=by
    push_cast [Nat.cast_sub hi];ring
  have h₁ : ((d:ℤ)-(c:ℤ)+integerAlpha H L k c N≤(i.val:ℤ)-(j.val:ℤ)) ↔
      integerAlpha H L k c N≤(i.val:ℤ)-(j.val:ℤ)-(d:ℤ)+(c:ℤ):=by omega
  rw [h₁,integerAlpha,Int.ceil_le,div_le_iff₀ hp]
  rw [←Nat.cast_le (α:=ℝ),h₀]
  push_cast
  constructor <;> intro h <;> nlinarith

/-- Literal ball membership for every actual reduced labelled word,
including exceptional gap choices. -/
theorem marked_ball_selector {n k L:ℕ}(hL:0<L)(hk:0<k)
    (w:SignedWord (PaperGenerator n k))(hw:cleanWord w)(hm:isMiddleWord w)
    (c N:ℕ)(i j:Fin k):
    prefixLift (prefixFamily n k) (paperExponents L) (FreeGroup.mk (markedWord i j w))
      ∈ freeWordBall 2 N ↔
      (uCount w:ℤ)-(c:ℤ)+integerAlpha (markedH hk w) L k c N≤(i.val:ℤ)-(j.val:ℤ):=by
  rw [mem_freeWordBall,marked_length_literal L hL hk w hw hm i j]
  exact integer_selector_iff hL _ _ _ _ _ _

end PaperGenerator
end R587
