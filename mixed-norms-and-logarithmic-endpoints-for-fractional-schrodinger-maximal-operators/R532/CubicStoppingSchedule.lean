module
public import R532.CubicStoppingRefineStep

@[expose] public section
namespace R532
open MeasureTheory Set Finset FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section

abbrev CubicSchwartz:=𝓢(ℝ,ℂ)
abbrev CubicWeight:=CubicSchwartz →ₗ[ℂ] CubicSchwartz
abbrev CubicObservation:=CubicSchwartz →ₗ[ℂ] (ℝ→ℝ→ℂ)

/-- Index j refers to constructing the (j+1)-st packet layer. -/
structure CubicStopSchedule where
  a : ℝ
  B : ℝ
  wcell : ℕ→ℝ
  r : ℕ→ℝ
  v : ℕ→ℝ
  ε : ℕ→ℝ
  c : ℕ→ℝ
  amp : ℕ→ℝ
  dz : ℕ→ℝ
  du : ℕ→ℝ
  lo : ℕ→ℝ
  hi : ℕ→ℝ
  lz : ℕ→ℝ
  lu : ℕ→ℝ
  T : ℕ→ℝ
  tail : ℕ→ℝ
  a_pos : 0  <  a
  B_pos : 0  <  B
  width_pos : ∀j,0  <  wcell j
  width_initial : wcell 0 ≤ 2*B
  r_pos : ∀j,0  <  r j
  v_pos : ∀j,0  <  v j
  r_sep : ∀j,r j ≤ 19*a*v j
  width_le : ∀j,wcell (j+1) ≤ r j
  delay_nonneg : ∀j,0 ≤ ε j
  coeff_pos : ∀j,0 < c j
  amp_nonneg : ∀j,0 ≤ amp j
  dz_nonneg : ∀j,0 ≤ dz j
  du_nonneg : ∀j,0 ≤ du j
  lz_pos : ∀j,0 < lz j
  lu_nonneg : ∀j,0 ≤ lu j
  time_initial : 0 < T 0
  time_bound : ∀j,T j < a/2
  time_next : ∀j,T j+ε j+wcell (j+1) ≤ T (j+1)
  zlip_next : ∀j,lz j+dz j ≤ lz (j+1)
  ulip_next : ∀j,lu j+du j ≤ lu (j+1)
  prev_length : ∀j,wcell j ≤ 1/(2*lz j)
  prev_error : ∀j,lu j*(ε j+wcell (j+1)) ≤ c j/8
  cell_error : ∀j,du j*(2*wcell (j+1)) ≤ c j/8
  band_pos : ∀j,0 < lo j
  band_nonempty : ∀j,lo j ≤ hi j
  band_sep : ∀j,2*hi j ≤ lo (j+1)
  tail_nonneg : ∀j,0 ≤ tail j
  tail_bound : ∀j,amp j/(1+(1/(2*lz j))/r j) ≤ tail j

def CubicStopSchedule.trim (S:CubicStopSchedule)(j:ℕ):ℝ:=10*S.a*S.v j
def CubicStopSchedule.loss (S:CubicStopSchedule)(j:ℕ):ℝ:=4*S.B/S.wcell j*(20*S.a*S.v j+S.r j)
def CubicStopSchedule.mass (S:CubicStopSchedule)(j:ℕ):ℝ:=∑k∈Finset.range j,S.c k
def CubicStopSchedule.tailSum (S:CubicStopSchedule)(j:ℕ):ℝ:=∑k∈Finset.range j,S.tail k

/-- Actual centered packet data supplied to the local analytic producer. -/
def CubicPacketGeometry (S:CubicStopSchedule)(j:ℕ)(Q:Finset CubicPacketCell):Prop:=
    (∀i ∈ Q,i.shiftedCenter (S.r j) (S.trim j) (S.v j) ∈ Icc (-S.B) S.B ∧
      S.a  <  i.focusTime ∧ i.focusTime  <  2*S.a) ∧
    (∀i ∈ Q,∀i' ∈ Q,i≠i' →
      S.r j  ≤  |i.shiftedCenter (S.r j) (S.trim j) (S.v j)-i'.shiftedCenter (S.r j) (S.trim j) (S.v j)| ∧
      ((i.focusTime=i'.focusTime ∧ S.r j  ≤  |i.center (S.r j) (S.trim j)-i'.center (S.r j) (S.trim j)|) ∨
      19*S.a*S.v j  ≤  |i.shiftedCenter (S.r j) (S.trim j) (S.v j)-i'.shiftedCenter (S.r j) (S.trim j) (S.v j)|)) ∧
    (Q.card:ℝ)*S.r j ≤ 2*S.B

/-- g is the already multiplied stage c_j G_j.  All weighted fields
use the same actual multiplier W g, not a second independent function. -/
def CubicStageSpec (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation)(j:ℕ)
    (Q:Finset CubicPacketCell)(g:CubicSchwartz):Prop:=
  (∀x,(g x).im=0) ∧
  (∀ξ,|ξ| < S.lo j ∨ S.hi j < |ξ| → (𝓕 (W g)) ξ=0) ∧
  (∀x,‖W g x‖ ≤ S.amp j/(1+max 0 (|x|-S.B))) ∧
  (∀x y,‖W g x-W g y‖ ≤ S.dz j*|x-y|) ∧
  (∀t t' x y,‖U g t x-U g t' y‖ ≤ S.du j*(|t-t'|+|x-y|)) ∧
  (∀D:ℝ,0 ≤ D→∀x, (∀i∈Q,D ≤ |x-i.shiftedCenter (S.r j) (S.trim j) (S.v j)|) →
      ‖W g x‖ ≤ S.amp j/(1+D/S.r j)) ∧
  (∀i∈Q,∀x∈i.interval (S.r j) (S.trim j),∃t,|t-i.focusTime| ≤ S.ε j ∧ 3*S.c j/4 ≤ (U g t x).re)

def CubicStageProducer (S:CubicStopSchedule)(W:CubicWeight)(U:CubicObservation):Prop:=
  ∀j Q,CubicPacketGeometry S j Q → ∃g,CubicStageSpec S W U j Q g

end
end R532
