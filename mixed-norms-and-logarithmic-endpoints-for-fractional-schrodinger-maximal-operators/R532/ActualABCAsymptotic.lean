module
public import R532.ActualABCNearFullApply
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem abc_delta_exp (n:ℕ)(a:ℝ):
    (delta n)^a=Real.exp (-(a*Real.log 2)*(n:ℝ)):=by
  unfold delta
  rw [zpow_neg,zpow_natCast,←Real.rpow_natCast,←Real.rpow_neg (by norm_num : 0≤(2:ℝ)),
    ←Real.rpow_mul (by norm_num : 0≤(2:ℝ)),Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]
  congr 1
  ring

theorem abc_delta_power_zero {a:ℝ}(ha:0<a):
    Tendsto (fun n:ℕ=>(delta n)^a) atTop (𝓝 0):=by
  have h:0<a*Real.log 2:=mul_pos ha (Real.log_pos (by norm_num))
  have H := Real.tendsto_exp_atBot.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop_of_neg (neg_neg_of_pos h))
  exact H.congr (fun n=>(abc_delta_exp n a).symm)

theorem abc_poly_delta_zero {a:ℝ}(ha:0<a):
    Tendsto (fun n:ℕ=>(n+1:ℝ)^2*(delta n)^a) atTop (𝓝 0):=by
  let b:=a*Real.log 2
  have hb:0<b:=mul_pos ha (Real.log_pos (by norm_num))
  have hN:Tendsto (fun n:ℕ=>(n+1:ℝ)) atTop atTop:=tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop
  have H:=((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 b hb).comp hN).const_mul (Real.exp b)
  have H0:Tendsto (fun n:ℕ=>Real.exp b*((n+1:ℝ)^2*Real.exp (-b*(n+1:ℝ)))) atTop (𝓝 0):=by
    simpa only [Real.rpow_two,Function.comp_apply,mul_zero] using H
  apply H0.congr
  intro n
  rw [abc_delta_exp]
  have he:Real.exp b*((n+1:ℝ)^2*Real.exp (-b*(n+1:ℝ)))=(n+1:ℝ)^2*Real.exp (b+(-b*(n+1:ℝ))):=by rw [Real.exp_add];ring
  rw [he]
  congr 1
  congr 1
  dsimp [b]
  ring

/-- Divide out the genuine dyadic scale powers without replacing any
strict inequalities by heuristic asymptotic notation. -/
theorem abc_delta_const_small {a C e:ℝ}(ha:0<a)(he:0<e):
    ∀ᶠ n:ℕ in atTop,C*(delta n)^a<e:=by
  have H: Tendsto (fun n:ℕ=>C*(delta n)^a) atTop (𝓝 0):=by
    simpa only [mul_zero] using (abc_delta_power_zero ha).const_mul C
  exact H.eventually (gt_mem_nhds he)

theorem abc_poly_delta_const_small {a C e:ℝ}(ha:0<a)(he:0<e):
    ∀ᶠ n:ℕ in atTop,C*((n+1:ℝ)^2*(delta n)^a)<e:=by
  have H: Tendsto (fun n:ℕ=>C*((n+1:ℝ)^2*(delta n)^a)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (abc_poly_delta_zero ha).const_mul C
  exact H.eventually (gt_mem_nhds he)

end
end R532.OS29
