module
public import Gap.Core.Rough.Budget
public import Gap.Core.Rough.Linear

/-! # The summed Sobolev jet with integrable scalar pairings -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Rough
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Components
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Endpoint YauGap.Recovery
variable {B T r t D : ℝ} {V : MovingHeatLevel n}
  {hn : 0 < n} {F G : Path n} {N : ℝ → ℝ} {J K : JetLp n}

def Ufield (hn : 0 < n) (r : ℝ) (F : Path n) (a : ℝ) :=
  primitive hn (r*Real.exp a) (slice F a)

def test (hn : 0 < n) (r : ℝ) (F : Path n) (W : JetLp n) (a : ℝ) :=
  ∫ x,⟪valueJet (Ufield hn r F a) x,W x⟫_ℝ ∂round n

structure Output (hn : 0 < n) (r T : ℝ) (F : Path n) (J : JetLp n) : Prop where
  closed : J ∈ graph n
  int : ∀ W : JetLp n, Integrable (test hn r F W) (ticks T)
  eq : ∀ W : JetLp n, ⟪J,W⟫_ℝ = ∫ a, test hn r F W a ∂ticks T

theorem Output.unique (hJ : Output hn r T F J) (hK : Output hn r T F K) : J = K :=
  ext_inner_right ℝ fun W => (hJ.eq W).trans (hK.eq W).symm

theorem Regular.u_smooth (hF : Regular V B T F) (hr : 0 < r) (a : ℝ) :
    ContDiff ℝ ∞ (Ufield hn r F a) :=
  primitive_smooth hn (mul_pos hr (Real.exp_pos a)).le (hF.smooth a)

theorem Regular.space_int (hF : Regular V B T F) (hr : 0 < r) (W : JetLp n) (a : ℝ) :
    Integrable (fun x => ⟪valueJet (Ufield hn r F a) x,W x⟫_ℝ) (round n) := by
  let Z := valueJet (Ufield hn r F a)
  have hZ : MemLp Z 2 (round n) :=
    memLp_roundSupport (round_support n) (valueJet_cont (hF.u_smooth hr _))
  exact (L2.integrable_inner (𝕜 := ℝ) (hZ.toLp Z) W).congr
    (hZ.coeFn_toLp.mono fun x hx => congrArg (fun z => ⟪z,W x⟫_ℝ) hx)

theorem test_sub (hr : 0 < r) (hF : Regular V B T F) (hG : Regular V B T G) (W : JetLp n) :
    test hn r (F-G) W = test hn r F W - test hn r G W := by
  funext a
  have hu : Ufield hn r (F-G) a = Ufield hn r F a - Ufield hn r G a :=
    primitive_sub hn (hF.smooth a).continuous (hG.smooth a).continuous _
  rw [Pi.sub_apply]
  unfold test
  rw [hu,valueJet_sub (hF.u_smooth hr _) (hG.u_smooth hr _)]
  simp_rw [Pi.sub_apply,inner_sub_left]
  exact integral_sub (hF.space_int hr W a) (hG.space_int hr W a)

theorem Output.sub (hr : 0 < r) (hF : Regular V B T F) (hG : Regular V B T G)
    (hJ : Output hn r T F J) (hK : Output hn r T G K) :
    Output hn r T (F-G) (J-K) := by
  refine ⟨(graph n).sub_mem hJ.closed hK.closed,?_,?_⟩
  · intro W
    rw [test_sub hr hF hG]
    exact (hJ.int W).sub (hK.int W)
  · intro W
    rw [inner_sub_left,hJ.eq,hK.eq,test_sub hr hF hG]
    exact (integral_sub (hJ.int W) (hK.int W)).symm

end YauGap.Rough
