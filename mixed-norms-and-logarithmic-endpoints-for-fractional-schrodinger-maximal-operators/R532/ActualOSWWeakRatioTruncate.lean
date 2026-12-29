module
public import R532.ActualOSWWeakNiceReceiver

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section

theorem oswWeakRatio_truncate {s t:ℝ}
    (h:∃a:ℝ,0 < a ∧ ∃N:ℕ,∀n ≥ N,∀M:ℕ,0 < M → 
      ∀D:NiceConfig n s ((delta n)^(-a)) 8 M,
      pointNC (delta n) t ((delta n)^(-a)) D.P → 
      (delta n)^(-s-a) < (D.U.card:ℝ)/M):
    OS29WeakRatioConclusion s t:=by
  obtain ⟨a,ha,N,H⟩:=h
  let b:=min a 1
  have hb:0 < b:=lt_min ha zero_lt_one
  have hb1:b ≤ 1:=min_le_right _ _
  have hba:b ≤ a:=min_le_left _ _
  refine ⟨b,hb,hb1,N,?_⟩
  intro n hn M hM D hP
  have hd:=delta_pos n
  have hd1:=delta_le_one n
  have hA:(delta n)^(-b) ≤ (delta n)^(-a):=Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith)
  let E:=D.enlarge hA
  have hP':pointNC (delta n) t ((delta n)^(-a)) E.P:=pointNC_enlarge hd hA hP
  have h:=H n hn M hM E hP'
  change (delta n)^(-s-a) < (D.U.card:ℝ)/M at h
  exact (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith : -s-a ≤ -s-b)).trans_lt h

end
end R532.OS29
