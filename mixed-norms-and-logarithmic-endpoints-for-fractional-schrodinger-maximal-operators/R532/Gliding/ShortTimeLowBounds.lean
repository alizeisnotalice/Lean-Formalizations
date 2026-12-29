module
public import R532.Gliding.ShortTimeLowWave

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem shortLowDiffWave_bounds {α s ε:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hε:0<ε)(γ:ℝ):
    ∃M>0,∀N≥1,∀t:ℝ,|t| ≤1→∀x:ℝ,0<x→x≤4→
      ‖shortLowDiffWave α s γ N t x‖≤M*x^(α-s-ε) ∧
      ‖shortLowDiffWaveD α s γ N t x‖≤M*x^(α-s-ε-1) ∧
      ‖shortLowDiffWaveDD α s γ N t x‖≤M*x^(α-s-ε-2):=by
  obtain ⟨A,hA,hAB⟩:=shortScaledCutoffAmplitude_deriv_bounds s γ
  obtain ⟨B,hB,hBB⟩:=actualBesselWeight_envelope hs hε γ 0 0
  let C:=A*B*(4:ℝ)^(2*ε)
  have hC:0<C:=by unfold C;positivity
  refine ⟨8*C,by positivity,fun N hN t ht x hx hx4=>?_⟩
  let w:=shortScaledCutoffAmplitude false s γ N
  let P:=actualPhaseExp (fun y=>t*y^α) x
  let u:=t*α*x^(α-1)
  let du:=t*α*(α-1)*x^(α-2)
  let W:=actualBesselWeight s γ 0 0 N x
  have hW:W≤B*(4:ℝ)^(2*ε)*x^(-s-ε):=by
    have H:=hBB N hN x hx
    by_cases h:x≤1
    · exact (H.1 h).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hB.le (Real.one_le_rpow (by norm_num) (by positivity))) (Real.rpow_nonneg hx.le _))
    · have H' := H.2 (le_of_not_ge h)
      rw [show -s+ε=(-s-ε)+2*ε by ring,Real.rpow_add hx] at H'
      exact H'.trans (by
        calc
          B*(x^(-s-ε)*x^(2*ε))≤B*(x^(-s-ε)*(4:ℝ)^(2*ε)):=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hx4 (by positivity)) (Real.rpow_nonneg hx.le _)) hB.le
          _=_:=by ring)
  have H:=hAB false N hN x hx
  have hw:|w x| ≤C*x^(-s-ε):=H.1.trans ((mul_le_mul_of_nonneg_left hW hA.le).trans_eq (by unfold C;ring))
  have hd:|deriv w x| ≤C*x^(-s-ε-1):=by
    refine H.2.1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hA.le) hx.le).trans_eq ?_)
    unfold C
    rw [Real.rpow_sub hx (-s-ε) 1,Real.rpow_one]
    ring
  have hdd:|deriv (deriv w) x| ≤C*x^(-s-ε-2):=by
    refine H.2.2.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW hA.le) (sq_nonneg _)).trans_eq ?_)
    unfold C
    rw [Real.rpow_sub hx (-s-ε) 2,Real.rpow_two]
    ring
  have hP:‖P‖=1:=actualPhaseExp_norm _ _
  have hPm:‖P-1‖≤x^α:=by
    unfold P actualPhaseExp
    rw [mul_comm ((t*x^α:ℝ):ℂ) Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) ht)
  have hU:|u| ≤x^(α-1):=by
    unfold u
    rw [abs_mul,abs_mul,abs_of_pos hα,abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) (by nlinarith only [mul_le_mul_of_nonneg_right ht hα.le,hα1.le])
  have hDU:|du| ≤x^(α-2):=by
    unfold du
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hα,abs_of_neg (sub_neg.mpr hα1),abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    apply mul_le_of_le_one_left (Real.rpow_nonneg hx.le _)
    have hTα:|t| * α≤1:=(mul_le_mul_of_nonneg_right ht hα.le).trans (by linarith)
    rw [neg_sub]
    exact (mul_le_mul_of_nonneg_right hTα (sub_nonneg.mpr hα1.le)).trans (by linarith)
  have hU2:|u| ^2≤4*x^(α-2):=by
    refine (pow_le_pow_left₀ (abs_nonneg _) hU 2).trans ?_
    have H:x^α≤4:=(Real.rpow_le_rpow hx.le hx4 hα.le).trans
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hα1.le)
    rw [←Real.rpow_natCast,←Real.rpow_mul hx.le]
    norm_num
    rw [show (α-1)*2=(α-2)+α by ring,Real.rpow_add hx]
    simpa only [mul_comm (4:ℝ)] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hx.le (α-2))
  have h0:actualPhaseExp (fun y:ℝ=>0*y^α) x=1:=by simp [actualPhaseExp]
  have E0:shortLowDiffWave α s γ N t x=(w x:ℂ)*(P-1):=by
    unfold shortLowDiffWave shortLowWave
    simp only [Pi.sub_apply,h0]
    change (w x:ℂ)*P-(w x:ℂ)*1=_
    ring
  have E1:shortLowDiffWaveD α s γ N t x=
      ((deriv w x:ℝ):ℂ)*(P-1)+((u*w x:ℝ):ℂ)*Complex.I*P:=by
    unfold shortLowDiffWaveD shortLowWaveD
    simp only [Pi.sub_apply,h0,zero_mul,Complex.ofReal_zero,zero_add,zero_mul,mul_one,add_zero]
    change _=_
    dsimp only [w,u,P]
    rw [show actualPhaseExp (fun y:ℝ=>0) x=1 by simp [actualPhaseExp]]
    push_cast
    ring
  have E2:shortLowDiffWaveDD α s γ N t x=
      ((deriv (deriv w) x:ℝ):ℂ)*(P-1)+((2*u*deriv w x+du*w x:ℝ):ℂ)*Complex.I*P-
        ((u^2*w x:ℝ):ℂ)*P:=by
    unfold shortLowDiffWaveDD shortLowWaveDD
    simp only [Pi.sub_apply,h0,zero_mul,mul_zero,Complex.ofReal_zero,zero_pow (by norm_num:2≠0),zero_add,add_zero,sub_zero,mul_one]
    dsimp only [w,u,du,P]
    rw [show actualPhaseExp (fun y:ℝ=>0) x=1 by simp [actualPhaseExp]]
    push_cast
    ring
  have B0:|w x| *‖P-1‖≤C*x^(α-s-ε):=
    (mul_le_mul hw hPm (norm_nonneg _) (by positivity)).trans_eq (by
      rw [mul_assoc,←Real.rpow_add hx];congr 1;ring)
  have B1:|deriv w x| *‖P-1‖≤C*x^(α-s-ε-1):=
    (mul_le_mul hd hPm (norm_nonneg _) (by positivity)).trans_eq (by
      rw [mul_assoc,←Real.rpow_add hx];congr 1;ring)
  have B2:|deriv (deriv w) x| *‖P-1‖≤C*x^(α-s-ε-2):=
    (mul_le_mul hdd hPm (norm_nonneg _) (by positivity)).trans_eq (by
      rw [mul_assoc,←Real.rpow_add hx];congr 1;ring)
  have Buw:|u| *|w x| ≤C*x^(α-s-ε-1):=
    (mul_le_mul hU hw (abs_nonneg _) (Real.rpow_nonneg hx.le _)).trans_eq (by
      rw [mul_left_comm,←Real.rpow_add hx];congr 1;ring)
  have Bud:|u| *|deriv w x| ≤C*x^(α-s-ε-2):=
    (mul_le_mul hU hd (abs_nonneg _) (Real.rpow_nonneg hx.le _)).trans_eq (by
      rw [mul_left_comm,←Real.rpow_add hx];congr 1;ring)
  have Bdu:|du| *|w x| ≤C*x^(α-s-ε-2):=
    (mul_le_mul hDU hw (abs_nonneg _) (Real.rpow_nonneg hx.le _)).trans_eq (by
      rw [mul_left_comm,←Real.rpow_add hx];congr 1;ring)
  have Buu:|u| ^2*|w x| ≤4*C*x^(α-s-ε-2):=
    (mul_le_mul hU2 hw (abs_nonneg _) (by positivity)).trans_eq (by
      rw [mul_mul_mul_comm,←Real.rpow_add hx];congr 1;ring)
  refine ⟨?_,?_,?_⟩
  · rw [E0,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact B0.trans (by nlinarith only [mul_nonneg hC.le (Real.rpow_nonneg hx.le (α-s-ε))])
  · rw [E1]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,hP,abs_mul]
    exact (add_le_add B1 Buw).trans (by nlinarith only [mul_nonneg hC.le (Real.rpow_nonneg hx.le (α-s-ε-1))])
  · rw [E2]
    refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,hP,abs_mul,abs_pow]
    have H':|2*u*deriv w x+du*w x| ≤2*(C*x^(α-s-ε-2))+C*x^(α-s-ε-2):=by
      refine (abs_add_le _ _).trans ?_
      simp only [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num),mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left Bud (by norm_num)) Bdu
    exact (add_le_add (add_le_add B2 H') Buu).trans (by ring_nf;norm_num)

theorem shortLowDiffWave_integral {α s ε:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hε:0<ε)
    (hβ: -1<α-s-ε)(hβ1:α-s-ε<1)(γ:ℝ):
    ∃M>0,∀N≥1,∀t:ℝ,|t| ≤1→∀r:ℝ,1≤ |r|→
      ‖∫y in (0:ℝ)..4,shortLowDiffWave α s γ N t y*actualPhaseExp (fun y=>r*y) y‖≤M*|r| ^(-1-(α-s-ε)):=by
  obtain ⟨A,hA,hB⟩:=shortLowDiffWave_bounds hα hα1 hs hε γ
  have h1:0<α-s-ε+1:=by linarith
  have h2:0<1-(α-s-ε):=by linarith
  refine ⟨A*(1/(α-s-ε+1)+2+1/(1-(α-s-ε))),by positivity,fun N hN t ht r hr=>?_⟩
  exact shortCompactWave_decay hβ hβ1 hA hr _ _ _
    (shortLowDiffWave_continuous hα s γ N t)
    (fun y hy=>shortLowDiffWave_hasDeriv α s γ N t hy)
    (fun y hy=>shortLowDiffWaveD_hasDeriv α s γ N t hy)
    (fun a ha=>shortLowDiffWaveDD_continuousOn α s γ N t ha)
    (hB N hN t ht) (shortLowDiffWave_zero_jet α s γ N t).1 (shortLowDiffWave_zero_jet α s γ N t).2

end
end R532
