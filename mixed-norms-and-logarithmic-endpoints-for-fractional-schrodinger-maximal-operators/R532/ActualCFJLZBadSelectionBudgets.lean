module
public import R532.ActualCFJLZBadSelectionMeas

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def prop26DepthConst:ℝ:=1+1/Real.log 2
def prop26AmpBinsConst:ℝ:=1+(Real.log 26+20)/Real.log 2
def prop26SizeBinsConst:ℝ:=1+(Real.log 4+1)/Real.log 2
def prop26GroupsConst:ℝ:=25*prop26DepthConst*prop26AmpBinsConst
def prop26DyadicConst:ℝ:=1+(Real.log 12+100)/Real.log 2
def prop26RadiusConst:ℝ:=3+(Real.log 2+2)/Real.log 2
def prop26AmplitudeConst:ℝ:=8*prop26GroupsConst
def prop26LossConst:ℝ:=4*prop26GroupsConst*prop26SizeBinsConst*prop26DyadicConst

theorem prop26Constants_pos:
    0<prop26DepthConst∧0<prop26AmpBinsConst∧0<prop26SizeBinsConst∧0<prop26GroupsConst∧
    0<prop26DyadicConst∧0<prop26RadiusConst∧0<prop26AmplitudeConst∧0<prop26LossConst:=by
  have h:0<Real.log 2:=Real.log_pos (by norm_num)
  have h26:0<Real.log 26:=Real.log_pos (by norm_num)
  have h4:0<Real.log 4:=Real.log_pos (by norm_num)
  have h12:0<Real.log 12:=Real.log_pos (by norm_num)
  have hd:0<prop26DepthConst:=by unfold prop26DepthConst;positivity
  have ha:0<prop26AmpBinsConst:=by unfold prop26AmpBinsConst;positivity
  have hs:0<prop26SizeBinsConst:=by unfold prop26SizeBinsConst;positivity
  have hg:0<prop26GroupsConst:=by unfold prop26GroupsConst;positivity
  have hy:0<prop26DyadicConst:=by unfold prop26DyadicConst;positivity
  have hr:0<prop26RadiusConst:=by unfold prop26RadiusConst;positivity
  have hA:0<prop26AmplitudeConst:=by unfold prop26AmplitudeConst;positivity
  have hl:0<prop26LossConst:=by unfold prop26LossConst;positivity
  exact ⟨hd,ha,hs,hg,hy,hr,hA,hl⟩

theorem prop26_bin_roster (K:ℝ)(hK:Real.exp 1≤K):
    ∃J N:ℕ,0<J∧0<N∧12<K^(-20:ℝ)*2^J∧K<(2:ℝ)^N∧
      (J:ℝ)≤prop26AmpBinsConst*Real.log K∧(N:ℝ)≤prop26SizeBinsConst*Real.log K:=by
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hK1:1≤K:=(Real.one_le_exp (by norm_num)).trans hK
  have hLog:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  let X:=26*K^(20:ℕ)
  have hX:2≤X:=by unfold X;nlinarith [show 1≤K^(20:ℕ) from one_le_pow₀ hK1]
  obtain ⟨J,hJ,hJx,hJlog⟩:=exists_dyadic_depth_log X hX
  obtain ⟨N,hN,hNx,hNlog⟩:=exists_dyadic_depth_log (4*K) (by linarith)
  refine ⟨J,N,hJ,hN,?_,by linarith,?_,?_⟩
  · rw [Real.rpow_neg hK0.le,show K^(20:ℝ)=K^(20:ℕ) by norm_num,inv_mul_eq_div,lt_div_iff₀ (pow_pos hK0 _)]
    unfold X at hJx
    linarith [show 0≤K^(20:ℕ) by positivity]
  · unfold X at hJlog
    rw [Real.log_mul (by norm_num) (pow_pos hK0 20).ne',Real.log_pow] at hJlog
    apply hJlog.trans
    rw [add_div]
    have hF:0≤1+Real.log 26/Real.log 2:=by positivity [Real.log_pos (by norm_num:1<(26:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hLog hF
    unfold prop26AmpBinsConst
    calc
      _=(1+Real.log 26/Real.log 2)+20/Real.log 2*Real.log K:=by ring
      _≤_:=by linarith only [H,show (1+(Real.log 26+20)/Real.log 2)*Real.log K=(1+Real.log 26/Real.log 2)*Real.log K+20/Real.log 2*Real.log K by ring]
  · rw [Real.log_mul (by norm_num) hK0.ne'] at hNlog
    apply hNlog.trans
    rw [add_div]
    have hF:0≤1+Real.log 4/Real.log 2:=by positivity [Real.log_pos (by norm_num:1<(4:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hLog hF
    unfold prop26SizeBinsConst
    calc
      _=(1+Real.log 4/Real.log 2)+1/Real.log 2*Real.log K:=by ring
      _≤_:=by linarith only [H,show (1+(Real.log 4+1)/Real.log 2)*Real.log K=(1+Real.log 4/Real.log 2)*Real.log K+1/Real.log 2*Real.log K by ring]

theorem prop26_groups_count (T:BetaFrequencyTree){K:ℝ}(hK:Real.exp 1≤K)(hHK:T.H≤K)
    (J:ℕ)(hJ:(J:ℝ)≤prop26AmpBinsConst*Real.log K):
    ((T.groupRoster J).card:ℝ)≤prop26GroupsConst*(Real.log K)^2:=by
  have H:=T.depth_log_bound hK hHK
  have hJ0:0≤(J:ℝ):=by positivity
  have hD0:0≤(T.depth:ℝ)+1:=by positivity
  have hh:=mul_le_mul H hJ hJ0 (by exact hD0.trans H)
  have hCard:((T.groupRoster J).card:ℝ)=25*((T.depth:ℝ)+1)*J:=by simp [BetaFrequencyTree.groupRoster,Finset.card_product];ring
  rw [hCard]
  unfold prop26GroupsConst prop26DepthConst
  nlinarith only [hh]

theorem prop26_low_discard (v:ℝ)(hv:v<14):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),T.H≤K→∀D⊆T.nodes,∀lam:ℝ,
      K^(-5:ℝ)≤lam→ (D.card:ℝ)*K^(-20:ℝ)≤lam*K^(-v)/2:=by
  have H:=eventual_log_power_lt_rpow (4*prop26DepthConst) 1 (14-v) (sub_pos.mpr hv)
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
  have hPow:K^(14-v)*K^(-19:ℝ)=K^(-5-v):=by rw [←Real.rpow_add hK0];congr 1;ring
  have hCard':(D.card:ℝ)*K^(-20:ℝ)≤(2*prop26DepthConst*Real.log K)*K^(-19:ℝ):=by
    have H:=mul_le_mul_of_nonneg_right hCard (Real.rpow_nonneg hK0.le (-20:ℝ))
    rw [show (2*prop26DepthConst*Real.log K*K)*K^(-20:ℝ)=
      (2*prop26DepthConst*Real.log K)*(K^(1:ℝ)*K^(-20:ℝ)) by rw [Real.rpow_one];ring,
      ←Real.rpow_add hK0,show (1:ℝ)+(-20)=-19 by norm_num] at H
    exact H
  have H:=mul_le_mul_of_nonneg_right hSmall.le (Real.rpow_nonneg hK0.le (-19:ℝ))
  rw [hPow] at H
  have HH:=mul_le_mul_of_nonneg_right hLam (Real.rpow_nonneg hK0.le (-v))
  rw [←Real.rpow_add hK0,show (-5:ℝ)+(-v)=-5-v by ring] at HH
  linarith only [hCard',H,HH,show 4*prop26DepthConst*Real.log K*K^(-19:ℝ)=2*(2*prop26DepthConst*Real.log K*K^(-19:ℝ)) by ring]

theorem prop26_nonempty_scale_large (β τ b₀ L C₁:ℝ)
    (hβ:0≤β)(hβ2:β≤1/2)(hτ:0<τ)(hb₀:0<b₀)(hL:0<L)(hC₁:0<C₁):
    ∀ᶠK:ℝ in atTop,∀H A:ℝ,0<H→K^b₀/L≤H→1≤A→
      1≤C₁*H^(-τ/2)*A^β→K^(b₀*τ/4)≤A∧96≤A:=by
  let α:=b₀*τ/4
  have hα:0<α:=by unfold α;positivity
  have hLarge:∀ᶠK:ℝ in atTop, C₁^2*L^τ≤K^(3*α):=
    (tendsto_rpow_atTop (by positivity:0<3*α)).eventually (eventually_ge_atTop _)
  have hLarge':∀ᶠK:ℝ in atTop,96≤K^α:=(tendsto_rpow_atTop hα).eventually (eventually_ge_atTop _)
  filter_upwards [hLarge,hLarge',eventually_ge_atTop (1:ℝ)] with K hLarge hLarge' hK H A hH hHlb hA hOcc
  have hK0:0<K:=by linarith
  have hA0:0<A:=by linarith
  have hAβ:A^β≤A^(1/2:ℝ):=Real.rpow_le_rpow_of_exponent_le hA hβ2
  have hOcc':1≤C₁*H^(-τ/2)*A^(1/2:ℝ):=hOcc.trans (mul_le_mul_of_nonneg_left hAβ (by positivity))
  have hs:=mul_le_mul_of_nonneg_right hOcc' (Real.rpow_nonneg hH.le (τ/2))
  have hHcancel:H^(-τ/2)*H^(τ/2)=1:=by rw [←Real.rpow_add hH,show -τ/2+τ/2=0 by ring,Real.rpow_zero]
  have hHpow:H^(τ/2)≤C₁*A^(1/2:ℝ):=by
    rw [one_mul,show C₁*H^(-τ/2)*A^(1/2:ℝ)*H^(τ/2)=C₁*A^(1/2:ℝ)*(H^(-τ/2)*H^(τ/2)) by ring,hHcancel,mul_one] at hs
    exact hs
  have hSq:=pow_le_pow_left₀ (Real.rpow_nonneg hH.le _) hHpow 2
  rw [mul_pow,←Real.rpow_mul_natCast hH.le,←Real.rpow_mul_natCast hA0.le] at hSq
  push_cast at hSq
  rw [show τ/2*2=τ by ring,show (1/2:ℝ)*2=1 by norm_num,Real.rpow_one] at hSq
  have hHlb':K^(b₀*τ)/L^τ≤H^τ:=by
    rw [Real.rpow_mul hK0.le,←Real.div_rpow (Real.rpow_nonneg hK0.le _) hL.le]
    exact Real.rpow_le_rpow (by positivity) hHlb hτ.le
  have hBig:K^α≤A:=by
    have hMul:K^(b₀*τ)≤C₁^2*A*L^τ:=(div_le_iff₀ (Real.rpow_pos_of_pos hL _)).mp (hHlb'.trans hSq)
    have hHK:K^(b₀*τ)≤K^(3*α)*A:=hMul.trans (by nlinarith only [mul_le_mul_of_nonneg_right hLarge hA0.le])
    rw [show b₀*τ=α+3*α by unfold α;ring,Real.rpow_add hK0] at hHK
    rw [mul_comm (K^(3*α)) A] at hHK
    exact le_of_mul_le_mul_right hHK (Real.rpow_pos_of_pos hK0 _)
  exact ⟨hBig,hLarge'.trans hBig⟩

theorem prop26_radius_roster (K S:ℝ)(hK:Real.exp 1≤K)(hS:1≤S)(hSK:S≤K):
    ∃N:ℕ,2*(K/S)^2≤(2:ℝ)^N∧(N:ℝ)+2≤prop26RadiusConst*Real.log K:=by
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hLog:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  have hK1:1≤K:=(Real.one_le_exp (by norm_num)).trans hK
  obtain ⟨N,hN,hNtop,hNlog⟩:=exists_dyadic_depth_log (2*K^2) (by nlinarith)
  have hk:0≤K/S:=by positivity
  refine ⟨N,?_,?_⟩
  · have H:=pow_le_pow_left₀ hk (div_le_self hK0.le hS) 2
    exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans hNtop.le
  · rw [Real.log_mul (by norm_num) (pow_pos hK0 2).ne',Real.log_pow] at hNlog
    unfold prop26RadiusConst
    rw [add_div] at hNlog
    have hC:0≤3+Real.log 2/Real.log 2:=by positivity [Real.log_pos (by norm_num:1<(2:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hLog hC
    linarith only [hNlog,H,show (3+(Real.log 2+2)/Real.log 2)*Real.log K=(3+Real.log 2/Real.log 2)*Real.log K+2/Real.log 2*Real.log K by ring,
      show 2*Real.log K/Real.log 2=2/Real.log 2*Real.log K by ring]

end R532.CFJLZSelection
