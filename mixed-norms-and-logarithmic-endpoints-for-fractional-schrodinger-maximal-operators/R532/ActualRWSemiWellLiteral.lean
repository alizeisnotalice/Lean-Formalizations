module
public import R532.ActualRWSemiWellControls

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

theorem rwSemiWell_rich_actual {η A:ℝ}(hη:0<η)(hη':η<1/2)(hA:1≤ A):
    ∃C:ℝ,0<C∧∀M H N:ℕ,η*M≤(H:ℝ)→(H:ℝ)≤η*M+1→ M≤ N→
      ∀E:RWSemiWellSchedule M H,∀D:RWSemiWellPoints M H N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,D.goodTube t)→∀a b:ℝ,2≤ a→0<b→
      (rwScale 2 N)^(1-2*η)*rwWeightTotal D.P D.v<a*b→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      (T.card:ℝ)≤ C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 N)^(-5*η):=by
  obtain ⟨L,B,hL,hB,H⟩:=rwSemiWell_fixed_induction
  obtain ⟨M₀,hM₀⟩:=rwSemiWell_large_controls hη hη' hA hB.le
  obtain ⟨C₁,hC₁,HC₁⟩:=rwSemiWell_uniform_coefficients hη hA hL
  let C₂:ℝ:=8000000*A*(2:ℝ)^(2*(M₀+1))*(M₀+1)*(2:ℝ)^(2*M₀)
  have hC₂:0≤ C₂:=by dsimp[C₂];positivity
  let C:=C₁+C₂
  have hC:1≤ C:=by dsimp[C];linarith only [hC₁,hC₂]
  have hCC: C₁≤ C:=by dsimp[C];linarith only [hC₂]
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro M H' N hH hH' hN E D T hT a b ha hb hMass hRich
  by_cases hM:M₀≤ M
  · obtain ⟨s,hs,hsH,hsM,hBase,hThresh,hDensity,hLow⟩:=hM₀ M hM H' hH hH'
    have hWeak:∀n≥ M,8000000*A*(2:ℝ)^(2*H')*(M+1)*126*(2:ℝ)^(2*H')≤ C*(rwScale 2 n)^(-5*η):=
      fun n hn=>(HC₁ M H' n s hn hsH hH').1.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (rwScale_pos (by norm_num) n).le _))
    have hHigh:∀n≥ M,64*L^2*536000000*126*63^2*A^3*(2:ℝ)^(3*H')*(2:ℝ)^s*(M+1)≤ C*(rwScale 2 n)^(-5*η):=
      fun n hn=>(HC₁ M H' n s hn hsH hH').2.trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (rwScale_pos (by norm_num) n).le _))
    exact H η hη hη' M H' s E A hA C hC hs hBase hThresh hDensity hLow hWeak hHigh N hN D T hT a b ha hb hMass hRich
  · have hM':M≤ M₀:=by omega
    have hMreal:(M:ℝ)≤ M₀:=by exact_mod_cast hM'
    have hH₀:H'≤ M₀+1:=by
      have h':(H':ℝ)≤(M₀:ℝ)+1:=by
        nlinarith only [hH',hMreal,mul_le_mul_of_nonneg_right (show η≤1 by linarith) (Nat.cast_nonneg M)]
      exact_mod_cast h'
    have hW:=D.total_pos
    have ha':0<a:=by linarith
    by_cases hT':T.Nonempty
    · obtain ⟨t,ht⟩:=hT'
      have hAcard:a≤(2:ℝ)^(2*M₀):=by
        have hSub:rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t⊆rwSemiParents N M D.P:=Finset.filter_subset _ _
        have hC:( (rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card:ℝ)≤(rwSemiParents N M D.P).card:=by exact_mod_cast Finset.card_le_card hSub
        exact (hRich t ht).trans (hC.trans ((rwSemiParents_unit_bound hN D.P D.box).trans
          (pow_le_pow_right₀ (by norm_num) (by omega))))
      have H:=D.weak_rich_bound hA T hT ha hb hRich
      have hPow:(2:ℝ)^(2*H')≤(2:ℝ)^(2*(M₀+1)):=pow_le_pow_right₀ (by norm_num) (by omega)
      have hC':8000000*A*(2:ℝ)^(2*H')*(M+1)*a≤ C₂:=by
        dsimp[C₂]
        gcongr
      have hLoss:1≤(rwScale 2 N)^(-5*η):=by rw [rwScale_real_loss];exact Real.one_le_rpow (by norm_num) (by positivity)
      have hC'':C₂≤ C*(rwScale 2 N)^(-5*η):=by
        have h₁:C₂≤ C:=by dsimp[C];linarith only [hC₁]
        exact h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLoss (zero_le_one.trans hC))
      calc
        _≤8000000*A*(2:ℝ)^(2*H')*(M+1)*(rwWeightTotal D.P D.v/(a*b))^2:=H
        _=(8000000*A*(2:ℝ)^(2*H')*(M+1)*a)*((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=by
          field_simp [ha'.ne',hb.ne'] <;> ring
        _≤(C*(rwScale 2 N)^(-5*η))*((rwWeightTotal D.P D.v)^2/(a^3*b^2)):=
          mul_le_mul_of_nonneg_right (hC'.trans hC'') (by positivity)
        _=_:=by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT',Finset.card_empty,Nat.cast_zero]
      have hPow:0≤(rwScale 2 N)^(-5*η):=Real.rpow_nonneg (rwScale_pos (by norm_num) N).le _
      positivity

/-- Dyadic schedule at rounded powers Delta^(j/e), with no divisibility
requirement on M. If e divides M, this is the exact power schedule. -/
def rwSemiWellRoundedSchedule (M e:ℕ)(he:0<e):RWSemiWellSchedule M ((M+e-1)/e) where
  L:=e
  L_pos:=he
  d:=fun j=>(M*j+e-1)/e
  d_zero:=by simp only [mul_zero,zero_add];exact Nat.div_eq_of_lt (by omega)
  d_last:=by
    rw [show M*e+e-1=(e-1)+M*e by omega,Nat.add_mul_div_right _ _ he,Nat.div_eq_of_lt (by omega : e-1<e),zero_add]
  monotone:=by
    intro j k h
    apply Nat.div_le_div_right
    have H:=Nat.mul_le_mul_left M h
    omega
  step:=by
    intro j hj
    let H:ℕ:=(M+e-1)/e
    have hM:M≤ H*e:=by
      have hR:=Nat.mod_add_div (M+e-1) e
      have hB:=Nat.mod_lt (M+e-1) he
      change (M+e-1)%e+e*H=M+e-1 at hR
      rw [mul_comm H]
      omega
    have hI:M*(j+1)+e-1≤(M*j+e-1)+H*e:=by rw [Nat.mul_succ];omega
    apply (Nat.div_le_div_right hI).trans
    rw [Nat.add_mul_div_right _ _ he]

theorem rwSemiWellRounded_H (M e:ℕ)(he:0<e):
    (1/(e:ℝ))*M≤(((M+e-1)/e:ℕ):ℝ)∧(((M+e-1)/e:ℕ):ℝ)≤(1/(e:ℝ))*M+1:=by
  let H:ℕ:=(M+e-1)/e
  have hR:=Nat.mod_add_div (M+e-1) e
  have hB:=Nat.mod_lt (M+e-1) he
  change (M+e-1)%e+e*H=M+e-1 at hR
  have hM:M≤ e*H:=by omega
  have hM':e*H≤ M+e:=by omega
  have he':0<(e:ℝ):=by exact_mod_cast he
  have h₁:(M:ℝ)≤(e:ℝ)*H:=by exact_mod_cast hM
  have h₂:(e:ℝ)*H≤(M:ℝ)+e:=by exact_mod_cast hM'
  constructor
  · rw [one_div,mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ he').2 (by rwa [mul_comm])
  · rw [one_div,mul_comm,←div_eq_mul_inv,←div_self he'.ne',←add_div]
    exact (le_div_iff₀ he').2 (by rwa [mul_comm])

theorem rwSemiWellRounded_scale_exact {M e:ℕ}(he:0<e)(hDiv:e∣M)(j:ℕ):
    (rwSemiWellRoundedSchedule M e he).d j=M/e*j:=by
  obtain ⟨l,rfl⟩:=hDiv
  change (e*l*j+e-1)/e=(e*l/e)*j
  rw [show e*l*j+e-1=(e-1)+(l*j)*e by
    rw [show e*l*j=l*j*e by ring];omega,Nat.add_mul_div_right _ _ he,Nat.div_eq_of_lt (by omega : e-1<e),
    zero_add,Nat.mul_div_cancel_left _ he]

/-- Actual Ren-Wang strong semi-well-spaced estimate, with the original
inverse-cubic richness exponent, all true finite weights and original
4-neighborhood incidence. The dyadic-stage convention is the ceiling
of the dyadic exponent. In the exact dyadic-power case it coincides
with the original scale list. -/
theorem rw_actual_lemma51_rounded (e:ℕ)(he:2<e){A:ℝ}(hA:1≤ A):
    ∃C:ℝ,0<C∧∀M N:ℕ,M≤ N→
      let E:=rwSemiWellRoundedSchedule M e (show 0<e by omega)
      ∀D:RWSemiWellPoints M ((M+e-1)/e) N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,D.goodTube t)→∀a b:ℝ,2≤ a→0<b→
      (rwScale 2 N)^(1-2*(1/(e:ℝ)))*rwWeightTotal D.P D.v<a*b→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      (T.card:ℝ)≤ C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 N)^(-5*(1/(e:ℝ))):=by
  have hE:0<(e:ℝ):=by exact_mod_cast (show 0<e by omega)
  have hE':2<(e:ℝ):=by exact_mod_cast he
  obtain ⟨C,hC,H⟩:=rwSemiWell_rich_actual (η:=1/(e:ℝ)) (by positivity)
    ((div_lt_iff₀ hE).2 (by linarith)) hA
  refine ⟨C,hC,?_⟩
  intro M N hMN
  obtain ⟨hL,hU⟩:=rwSemiWellRounded_H M e (show 0<e by omega)
  exact H M _ N hL hU hMN (rwSemiWellRoundedSchedule M e (show 0<e by omega))

end
end R532
