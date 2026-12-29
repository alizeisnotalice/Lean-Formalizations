module
public import R532.OS29.A1Eventual
public import R532.ActualOSProductFinal

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem delta_eq_spPowDelta (n:ℕ):delta n=R532.spPowDelta n:=by
  unfold delta R532.spPowDelta
  rw [zpow_neg,zpow_natCast]

theorem product_exponent_cast (n:ℕ)(a ε:ℝ):
    (delta n)^(-a)/(delta n)^(-ε)=(delta n)^(-a+ε):=by
  rw [←Real.rpow_sub (delta_pos n)]; congr 1; ring

theorem product_upper_exponent_cast (n:ℕ)(s ε:ℝ):
    (delta n)^(-ε)*(delta n)^(-s)=(delta n)^(-s-ε):=by
  rw [←Real.rpow_add (delta_pos n)]; congr 1; ring

def natProduct_to_OS {n:ℕ}{s τ ε:ℝ}(P:NatProductConfig n s τ ((delta n)^(-ε))):
    R532.OSProductConfig s τ ε n:=
  { Y:=P.Y,X:=P.X,R:=P.R,Y_box:=P.Y_box,
    Y_pos:=by rw [←delta_eq_spPowDelta]; simpa only [product_exponent_cast] using P.Y_pos,
    Y_nc:=by simpa [natGridNC,R532.spDiscreteNC,delta_eq_spPowDelta] using P.Y_nc,
    X_box:=P.X_box,
    X_pos:=fun y hy=>by rw [←delta_eq_spPowDelta]; simpa only [product_exponent_cast] using P.X_pos y hy,
    X_upper:=fun y hy=>by rw [←delta_eq_spPowDelta]; simpa only [product_upper_exponent_cast] using P.X_upper y hy,
    X_nc:=fun y hy=>by simpa [natGridNC,R532.spDiscreteNC,delta_eq_spPowDelta] using P.X_nc y hy,
    R_pos:=fun y hy x hx=>by rw [←delta_eq_spPowDelta]; simpa only [product_exponent_cast] using P.R_pos y hy x hx,
    R_upper:=fun y hy x hx=>by rw [←delta_eq_spPowDelta]; simpa only [product_upper_exponent_cast] using P.R_upper y hy x hx,
    R_nc:=fun y hy x hx=>by
      simpa [tubeGridNC,R532.osProductTubeNC,R532.osProductDist,gridDist,gridX,gridY,delta_eq_spPowDelta] using P.R_nc y hy x hx,
    R_box:=fun y hy x hx T hT=>by simpa [gridBase] using P.R_box y hy x hx T hT,
    R_residual:=fun y hy x hx T hT=>by simpa [gridX,gridY,delta_eq_spPowDelta] using P.R_residual y hy x hx T hT }

theorem natProduct_to_OS_tubes {n:ℕ}{s τ ε:ℝ}(P:NatProductConfig n s τ ((delta n)^(-ε))):
    (natProduct_to_OS P).tubes=P.tubes:=rfl

/-- Unconditional exclusion of the actual A.1 fine/coarse failure, using
the independently verified A.7 proof, not an assumed projection theorem.
η is the midpoint-scale loss; the original fine-scale ε can be η/2. -/
theorem actual_OS29_A1_failure {s t C:ℝ}(hs:0<s)(hs1:s<1)(hst:s<t)(ht2:t≤2)(hC:1≤C):
    ∃η:ℝ,0 < η ∧ η ≤ 1 ∧ ∃N:ℕ,∀n≥N,IsEmpty (A1Input n s t ((delta n)^(-η)) C):=by
  obtain ⟨ε,hε,N₁,hA7⟩:=R532.osProduct_original_A7 hs hs1 (show 0<t-s by linarith)
  let η:=min (ε/220) (1/2)
  have hη:0<η:=lt_min (by positivity) (by norm_num)
  have hη1:η≤1:=(min_le_right _ _).trans (by norm_num)
  have hεη:110*η≤ε:=by have h:=min_le_left (ε/220) (1/2); linarith
  obtain ⟨N₂,hN₂⟩:=actual_A1_nat_reduction hs hs1 hst ht2 hC hη hη1 hεη
  refine ⟨η,hη,hη1,max N₁ N₂,?_⟩
  intro n hn
  refine ⟨fun D=>?_⟩
  obtain ⟨P,hP⟩:=hN₂ n ((le_max_right _ _).trans hn) D
  have hh:=hA7 n ((le_max_left _ _).trans hn) (natProduct_to_OS P)
  rw [natProduct_to_OS_tubes,←delta_eq_spPowDelta] at hh
  exact (not_lt_of_ge hP) hh

end
end R532.OS29
