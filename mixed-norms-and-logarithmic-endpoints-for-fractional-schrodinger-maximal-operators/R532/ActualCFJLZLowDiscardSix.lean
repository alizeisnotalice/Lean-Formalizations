module
public import R532.ActualCFJLZBadSelectionBudgets

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
set_option maxHeartbeats 1000000

theorem prop26_low_discard_six (v:ℝ)(hv:v<13):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),T.H≤K→∀D⊆T.nodes,∀lam:ℝ,
      K^(-6:ℝ)≤lam→ (D.card:ℝ)*K^(-20:ℝ)≤lam*K^(-v)/2:=by
  have H:=eventual_log_power_lt_rpow (4*prop26DepthConst) 1 (13-v) (sub_pos.mpr hv)
  filter_upwards [H,eventually_ge_atTop (Real.exp 1)] with K hSmall hK T hHK D hD lam hLam
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hK1:1≤K:=(Real.one_le_exp (by norm_num)).trans hK
  have hLog:0<Real.log K:=by have H:=Real.log_le_log (Real.exp_pos _) hK;rw [Real.log_exp] at H;linarith
  have hN:T.nodes.card≤(T.depth+1)*(T.Hnat+1):=
    Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have hN':(D.card:ℝ)≤((T.depth:ℝ)+1)*(T.H+1):=by
    have HH: (D.card:ℝ)≤(((T.depth+1)*(T.Hnat+1):ℕ):ℝ):=by exact_mod_cast (Finset.card_le_card hD).trans hN
    simpa [T.Hnat_cast] using HH
  have hDepth:=T.depth_log_bound hK hHK
  have hCard:(D.card:ℝ)≤2*prop26DepthConst*Real.log K*K:=by
    calc
      _≤((T.depth:ℝ)+1)*(T.H+1):=hN'
      _≤(prop26DepthConst*Real.log K)*(2*K):=mul_le_mul hDepth (by linarith) (by linarith [T.H_pos]) (by have H:=prop26Constants_pos.1;positivity)
      _=_:=by ring
  rw [Real.rpow_one] at hSmall
  have hPow:K^(13-v)*K^(-19:ℝ)=K^(-6-v):=by rw [←Real.rpow_add hK0];congr 1;ring
  have hCard':(D.card:ℝ)*K^(-20:ℝ)≤(2*prop26DepthConst*Real.log K)*K^(-19:ℝ):=by
    have H:=mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg hK0.le (-20:ℝ))
    rw [show (2*prop26DepthConst*Real.log K*K)*K^(-20:ℝ)=
      (2*prop26DepthConst*Real.log K)*(K^(1:ℝ)*K^(-20:ℝ)) by rw [Real.rpow_one];ring,
      ←Real.rpow_add hK0,show (1:ℝ)+(-20)=-19 by norm_num] at H
    exact H
  have H:=mul_le_mul_of_nonneg_right hSmall.le (Real.rpow_nonneg hK0.le (-19:ℝ))
  rw [hPow] at H
  have HH:=mul_le_mul_of_nonneg_right hLam (Real.rpow_nonneg hK0.le (-v))
  rw [←Real.rpow_add hK0,show (-6:ℝ)+(-v)=-6-v by ring] at HH
  linarith only [hCard',H,HH,show 4*prop26DepthConst*Real.log K*K^(-19:ℝ)=2*(2*prop26DepthConst*Real.log K*K^(-19:ℝ)) by ring]


end R532.CFJLZSelection
