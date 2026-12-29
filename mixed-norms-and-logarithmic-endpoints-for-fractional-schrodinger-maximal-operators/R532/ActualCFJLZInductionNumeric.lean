module
public import R532.ActualCFJLZAllRecordProducers

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem eventual_tree_large (b L A:ℝ)(hb:0<b)(hL:0<L):
    ∀ᶠK:ℝ in atTop,∀H:ℝ,K^b/L≤H→A≤H:=by
  have H:∀ᶠK:ℝ in atTop,A*L≤K^b:=(tendsto_rpow_atTop hb).eventually (eventually_ge_atTop _)
  filter_upwards [H] with K hK H hH
  exact ((le_div_iff₀ hL).mpr hK).trans hH

theorem selection_large_preserved {K M Mg P lam D c₀:ℝ}
    (hK:1≤K)(hM:0<M)(hMg:0≤Mg)(hP:0<P)(hc₀:0<c₀)(hlam:0≤lam)
    (hMass:M/P≤Mg)(hPC:P≤K^c₀)
    (h:K^(D-c₀)<lam^2*M^(2/3:ℝ)):
    K^(D-2*c₀)<lam^2*Mg^(2/3:ℝ):=by
  have hK0:0<K:=by linarith
  have hPpow:P^(2/3:ℝ)≤K^c₀:=by
    calc
      _≤(K^c₀)^(2/3:ℝ):=Real.rpow_le_rpow hP.le hPC (by norm_num)
      _=K^(c₀*(2/3)):=by rw [←Real.rpow_mul hK0.le]
      _≤_:=Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hMpow:M^(2/3:ℝ)≤Mg^(2/3:ℝ)*P^(2/3:ℝ):=by
    have H:=Real.rpow_le_rpow hM.le ((div_le_iff₀ hP).mp hMass) (by norm_num:(0:ℝ)≤2/3)
    rwa [Real.mul_rpow hMg hP.le] at H
  have H:=h.trans_le (mul_le_mul_of_nonneg_left (hMpow.trans (mul_le_mul_of_nonneg_left hPpow (Real.rpow_nonneg hMg _))) (sq_nonneg lam))
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hK0.le c₀)
  rw [←Real.rpow_add hK0,show D-2*c₀+c₀=D-c₀ by ring]
  nlinarith only [H]

theorem eventual_loss_log_budget (m:ℕ)(ε:ℝ)(hε:0<ε):
    ∀ᶠK:ℝ in atTop,selectionLoss m K≤K^ε∧4*selectionLoss m K≤(Real.log (2*K))^2:=by
  have H:=eventual_selection_loss_power m ε 1 1 hε (by norm_num) (by norm_num)
  have H':∀ᶠK:ℝ in atTop,4*((m:ℝ)+1)/Real.log 2≤Real.log K:=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [H,H',eventually_ge_atTop (2:ℝ)] with K hK hK' hK2
  have hK0:0<K:=by linarith
  have hPow:0<K^ε:=Real.rpow_pos_of_pos hK0 _
  refine ⟨hK (K^ε) hPow (by simp) |>.trans_eq (Real.rpow_one _),?_⟩
  have hLog0:0<Real.log (2*K):=Real.log_pos (by linarith)
  have hh:Real.log K≤Real.log (2*K):=Real.log_le_log hK0 (by linarith)
  unfold selectionLoss
  have H:=mul_le_mul_of_nonneg_right (hK'.trans hh) hLog0.le
  convert H using 1 <;> ring

theorem eventual_depth_loss {D₀:ℝ}(P:BroadFixedParameters D₀)(L:ℝ)(hL:0<L):
    ∀ᶠK:ℝ in atTop,∀T:BetaFrequencyTree,K^P.b₀/L≤T.H→T.H≤K→(T.depth:ℝ)+1≤T.H^P.ζ:=by
  filter_upwards [eventual_selection_loss_power 1 P.b₀ L P.ζ P.b₀_pos hL P.ζ_pos,
    eventually_ge_atTop (Real.exp 1)] with K hLoss hK T hHlb hHK
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hDep:=T.depth_log_bound hK hHK
  have hL2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hL2':Real.log 2≤1:=by have H:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);norm_num at H;exact H
  have hLogK:0≤Real.log K:=Real.log_nonneg ((Real.one_le_exp (by norm_num :0≤(1:ℝ))).trans hK)
  have hH:(1+1/Real.log 2)*Real.log K≤selectionLoss 1 K:=by
    unfold selectionLoss
    rw [Real.log_mul (show (2:ℝ)≠0 by norm_num) hK0.ne']
    apply (le_div_iff₀ hL2).mpr
    norm_num
    field_simp [hL2.ne']
    nlinarith only [mul_le_mul_of_nonneg_right hL2' hLogK,hL2]
  exact hDep.trans (hH.trans (hLoss T.H T.H_pos hHlb))

theorem lowdim_final_contradiction {D₀:ℝ}(hD₀:0<D₀)(P:BroadFixedParameters D₀)
    (L C u:ℝ)(hL:0<L)(hC:0≤C)(hu:0≤u)(hus:u≤P.c₀):
    ∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree),K^P.b₀/L≤T.H→T.H≤K→
      ∀D≥D₀,∀d M Mg lam,0≤M→0≤Mg→0≤lam→
      M/(2*selectionLoss P.m K)≤Mg→selectionLoss P.m K≤T.H^P.ζ→
      (K^(-u/2)*lam)^2*(Mg*T.H^(-(d+3/(2*(P.m:ℝ)))))^(2/3:ℝ)≤
        C*(K/Real.sqrt T.H)^D*T.H^(-2*(d/3)+P.δ+P.ζ)→
      lam^2*M^(2/3:ℝ)<K^(D-P.c₀):=by
  have hζδ:P.ζ<P.δ:=by linarith [P.hGain,P.ω_pos,P.hη25,P.hτ]
  have hNum:=lowdim_numeric_eventual P.b₀ L D₀ (P.c₀/2) (C*2^(2/3:ℝ)) 0 u P.b₀_pos hL hD₀
    (by positivity) (by linarith [P.lowdim_gap,P.c₀_pos])
  filter_upwards [hNum,eventually_ge_atTop (2:ℝ)] with K hNum hK T hHlb hHK D hD d M Mg lam hM hMg hlam hMass hLoss h
  have hK0:0<K:=by linarith
  have hH:1≤T.H:=by rw [←T.scale_zero];exact T.scale_one_le _
  have hP:0<2*selectionLoss P.m K:=mul_pos (by norm_num) (selectionLoss_pos hK)
  have hNum':=lowdim_numeric_finish (D:=D) (u:=u) (d:=d) (step:=3/(2*(P.m:ℝ))) (δ:=P.δ+P.ζ) hK0 T.H_pos hlam hM hMg hP hC hMass (by simpa only [←add_assoc] using h)
  have hPow:(2*selectionLoss P.m K)^(2/3:ℝ)≤2^(2/3:ℝ)*T.H^(P.ζ*(2/3)):=by
    rw [Real.mul_rpow (by norm_num) (selectionLoss_pos hK).le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have H:=Real.rpow_le_rpow (selectionLoss_pos hK).le hLoss (by norm_num:(0:ℝ)≤2/3)
    rwa [←Real.rpow_mul T.H_pos.le] at H
  have hExp:P.ζ*(2/3)+(-D/2+2*(3/(2*(P.m:ℝ)))/3+(P.δ+P.ζ))≤ -D₀/3:=by
    have hδ:=P.hδ
    linarith [P.step_small]
  have H:lam^2*M^(2/3:ℝ)≤C*2^(2/3:ℝ)*K^(D+u)*T.H^(-D₀/3):=by
    apply hNum'.trans
    calc
      _≤C*(2^(2/3:ℝ)*T.H^(P.ζ*(2/3)))*K^(D+u)*T.H^(-D/2+2*(3/(2*(P.m:ℝ)))/3+(P.δ+P.ζ)):=by
        gcongr
      _=C*2^(2/3:ℝ)*K^(D+u)*(T.H^(P.ζ*(2/3))*T.H^(-D/2+2*(3/(2*(P.m:ℝ)))/3+(P.δ+P.ζ))):=by ring
      _≤_:=by rw [←Real.rpow_add T.H_pos];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hExp) (by positivity)
  have H':=hNum T.H D T.H_pos hHlb
  rw [Real.rpow_zero,mul_one,show D-2*(P.c₀/2)=D-P.c₀ by ring] at H'
  exact H.trans_lt H'

theorem topdim_final_contradiction {D₀:ℝ}(hD₀:0<D₀)(P:BroadFixedParameters D₀)(C u:ℝ)
    (hC:0≤C)(hu:0≤u)(hus:u<P.v/10):
    ∀ᶠK:ℝ in atTop,∀D≥D₀,∀M Mg lam,0≤M→0≤Mg→
      M/(2*selectionLoss P.m K)≤Mg→
      lam^2*Mg^(2/3:ℝ)≤C*K^(u+P.δ)→lam^2*M^(2/3:ℝ)<K^(D-P.c₀):=by
  have hGap:D₀-P.c₀-u-P.δ>0:=by linarith [P.end_margin]
  have hEvt:=eventual_log_power_lt_rpow (C*(4*((P.m:ℝ)+1)/Real.log 2)^(2/3:ℝ)) 1 (D₀-P.c₀-u-P.δ) hGap
  filter_upwards [hEvt,eventually_ge_atTop (Real.exp 1),eventually_ge_atTop (2:ℝ)] with K hEvt hK hK2 D hD M Mg lam hM hMg hMass hBound
  have hK0:0<K:=(Real.exp_pos _).trans_le hK
  have hP:0<2*selectionLoss P.m K:=mul_pos (by norm_num) (selectionLoss_pos hK2)
  have hMpow:=Real.rpow_le_rpow hM ((div_le_iff₀ hP).mp hMass) (by norm_num:(0:ℝ)≤2/3)
  rw [Real.mul_rpow hMg hP.le] at hMpow
  have H:=mul_le_mul_of_nonneg_left hMpow (sq_nonneg lam)
  have hLogK:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
  have hLog2:Real.log 2≤1:=by have H:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num);norm_num at H;exact H
  have hLoss:2*selectionLoss P.m K≤(4*((P.m:ℝ)+1)/Real.log 2)*Real.log K:=by
    unfold selectionLoss
    rw [Real.log_mul (show (2:ℝ)≠0 by norm_num) hK0.ne']
    have H:Real.log 2+Real.log K≤2*Real.log K:=by linarith
    have HH:=mul_le_mul_of_nonneg_left H (show 0≤2*((P.m:ℝ)+1)/Real.log 2 by positivity)
    convert HH using 1 <;> ring
  have hLpow:(2*selectionLoss P.m K)^(2/3:ℝ)≤(4*((P.m:ℝ)+1)/Real.log 2)^(2/3:ℝ)*Real.log K:=by
    have H:=Real.rpow_le_rpow hP.le hLoss (by norm_num:(0:ℝ)≤2/3)
    rw [Real.mul_rpow (show 0≤4*((P.m:ℝ)+1)/Real.log 2 by positivity) (show 0≤Real.log K by linarith)] at H
    exact H.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hLogK (by norm_num:(2/3:ℝ)≤1)).trans_eq (Real.rpow_one _)) (by positivity))
  calc
    _≤(lam^2*Mg^(2/3:ℝ))*(2*selectionLoss P.m K)^(2/3:ℝ):=by simpa only [mul_assoc] using H
    _≤(C*K^(u+P.δ))*((4*((P.m:ℝ)+1)/Real.log 2)^(2/3:ℝ)*Real.log K):=
      mul_le_mul hBound hLpow (Real.rpow_nonneg hP.le _) (by positivity)
    _=(C*(4*((P.m:ℝ)+1)/Real.log 2)^(2/3:ℝ)*Real.log K)*K^(u+P.δ):=by ring
    _<K^(D₀-P.c₀-u-P.δ)*K^(u+P.δ):=mul_lt_mul_of_pos_right (by simpa only [Real.rpow_one] using hEvt) (Real.rpow_pos_of_pos hK0 _)
    _=K^(D₀-P.c₀):=by rw [←Real.rpow_add hK0];congr 1;ring
    _≤_:=Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

end R532.CFJLZSelection
