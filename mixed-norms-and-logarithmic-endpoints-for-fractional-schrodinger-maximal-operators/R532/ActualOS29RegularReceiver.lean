module
public import R532.ActualOS29A1Receiver
public import R532.OS29.RegularUniform

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

/-- Literal §6.2 from the actual A1-A7 proof, not an external
normalized incidence premise. -/
theorem actual_OS29_regular_ratio {s t C:ℝ}
    (hs:0 < s) (hs1:s < 1) (hst:s < t) (ht2:t ≤ 2) (hC:1 ≤ C):
    RegularRatioConclusion s t C:=
  actual_regular_ratio_of_A1 hs hs1 hst ht2 hC (actual_OS29_A1_failure hs hs1 hst ht2 hC)

theorem actual_OS29_regular_uniform {s t C:ℝ}
    (hs:0 < s) (hs1:s < 1) (hst:s < t) (ht2:t ≤ 2) (hC:1 ≤ C):
    ∃a:ℝ,0 < a ∧ a ≤ 1 ∧ ∃N:ℕ,∀n≥N,∀u∈Icc t 2,∀M:ℕ,0 < M →
      ∀D:NiceConfig (n+n) s ((delta n)^(-a)) C M,
      pointNC (delta (n+n)) u ((delta n)^(-a)) D.P →
      ((D.P.image (coarseLabel n)).card:ℝ)≤(delta n)^(-a)*(delta n)^(-u) →
      (delta n)^(-a)*(delta (n+n))^(-s) < (D.U.card:ℝ)/M :=
  actual_regular_uniform_of_A1 hs hs1 hst ht2 hC
    (fun _ hu => actual_OS29_A1_failure hs hs1 (hst.trans_le hu.1) hu.2 hC)

end
end R532.OS29
