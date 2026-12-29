module
public import R532.ActualRWUniformParameters

@[expose] public section
namespace R532.OS29
open Set
theorem rw_actual_uniform_of_AD {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε)
    (hAD:∀s∈Set.Icc s₀ 1,∀u > 0,RWADInput s u):RWFurstenbergUniform s₀ ε :=
  rw_actual_uniform_parameters hs₀ hs₁ hε (fun s hs t ht ht2 =>
    rw_actual_theorem41_of_AD (hs₀.trans_le hs.1) hs.2 ht ht2 (by linarith) (hAD s hs))
end R532.OS29
