module
public import R545.ActualFejerFourier

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 8000000

def fejerDiagonalCount (M l:ℕ):ℕ:=
  (Finset.univ.filter (fun p:Fin M×Fin M=>chirpDifference p.1 p.2 l=0)).card

theorem fejerDiagonalCount_sum (M l:ℕ):
    (fejerDiagonalCount M l:ℂ)=∑i:Fin M,∑j:Fin M,if chirpDifference i j l=0 then (1:ℂ) else 0:=by
  unfold fejerDiagonalCount
  rw[Finset.card_eq_sum_ones,Nat.cast_sum]
  simp_rw[Nat.cast_one,Finset.sum_filter]
  rw[←Finset.univ_product_univ,Finset.sum_product]

theorem chirpDifference_real {M:ℕ}(i j:Fin M)(l:ℕ):
    (chirpDifference i j l:ℝ)=(i:ℝ)-(j:ℝ)-(l:ℝ):=by
  unfold chirpDifference
  push_cast
  ring

theorem fejer_lift_transform_error_identity {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)
    (M:ℕ)(N:ℝ)(l:ℕ)(ξ:EVec d):
    fourierMeasure ((fejerMeasure a M N).map (paraboloidMap (d:=d))) (graphAppend ξ (N*l))-
      (fejerDiagonalCount M l:ℂ)/(M:ℂ)*actualChirpFourier a 0 ξ=
      (∑i:Fin M,∑j:Fin M,if chirpDifference i j l=0 then 0
        else actualChirpFourier a (N*(chirpDifference i j l:ℝ)) ξ)/(M:ℂ):=by
  rw[actual_fejer_lift_transform a ha M N (N*l) ξ,div_mul_eq_mul_div,←sub_div,fejerDiagonalCount_sum,
    Finset.sum_mul,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw[Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have harg:N*((i:ℝ)-(j:ℝ))-N*(l:ℝ)=N*(chirpDifference i j l:ℝ):=by rw[chirpDifference_real];ring
  rw[harg]
  split_ifs with h
  · rw[h,Int.cast_zero,mul_zero,one_mul,sub_self]
  · simp

theorem actual_fejer_offdiag_error {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(ha:∀x,0≤a x)
    {α γ δ:ℝ}(hα:0≤α)(hγ:0<γ)(hγ1:γ<1)(hδ:0<δ)(hgap:γ≤(d:ℝ)/2-α):
    ∃K>0,∀M:ℕ,0<M→∀N≥1,∀l≤M,∀ξ:EVec d,
      (1+‖ξ‖)^α*‖fourierMeasure ((fejerMeasure a M N).map (paraboloidMap (d:=d))) (graphAppend ξ (N*l))-
      (fejerDiagonalCount M l:ℂ)/(M:ℂ)*actualChirpFourier a 0 ξ‖≤
      K*N^(-γ)*((2:ℝ)*M)^(1+δ-γ):=by
  obtain ⟨C,hC,H⟩:=actualChirpFourier_weighted a hα (by linarith)
  obtain ⟨D,hD,Hrow⟩:=actual_fejer_row_power_budget hγ hγ1 hδ
  let K:=C*(D+1)
  refine ⟨K,by positivity,fun M hM N hN l hl ξ=>?_⟩
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hNr:0<N:=lt_of_lt_of_le zero_lt_one hN
  let V:= (1+‖ξ‖)^α
  have hV:0≤V:=by dsimp[V];positivity
  let F(i j:Fin M):ℂ:=if chirpDifference i j l=0 then 0 else
    actualChirpFourier a (N*(chirpDifference i j l:ℝ)) ξ
  have hPoint(i j:Fin M)(hne:chirpDifference i j l≠0):
      V*‖F i j‖≤C*N^(-γ)*((chirpDifference i j l).natAbs:ℝ)^(-γ):=by
    let t:=N*(chirpDifference i j l:ℝ)
    let u:ℝ:=(chirpDifference i j l).natAbs
    have hu:1≤u:=by dsimp[u];exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne)
    have htu:|t|=N*u:=by
      dsimp[t,u];rw[abs_mul,abs_of_nonneg hNr.le,Nat.cast_natAbs,Int.cast_abs]
    have ht:1≤|t|:=htu ▸ (by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hu)])
    have hh:=H t ξ
    rw[max_eq_right ht,htu] at hh
    unfold F
    rw[if_neg hne]
    refine hh.trans ?_
    change C*(N*u)^(α-(d:ℝ)/2)≤C*N^(-γ)*u^(-γ)
    rw[mul_assoc C,←Real.mul_rpow hNr.le (zero_le_one.trans hu)]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hN) (sub_nonneg.mpr hu)]) (by linarith)
  rw[fejer_lift_transform_error_identity a ha M N l ξ,norm_div,Complex.norm_natCast]
  change V*(‖∑i:Fin M,∑j:Fin M,F i j‖/(M:ℝ))≤_
  have hSum:V*‖∑i:Fin M,∑j:Fin M,F i j‖≤
      (M:ℝ)*(C*N^(-γ)*D*((2:ℝ)*M)^(1+δ-γ)):=by
    calc
      _≤V*(∑i:Fin M,∑j:Fin M,‖F i j‖):=mul_le_mul_of_nonneg_left
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>norm_sum_le _ _)) hV
      _=∑i:Fin M,∑j:Fin M,V*‖F i j‖:=by simp_rw[Finset.mul_sum]
      _≤∑i:Fin M,C*N^(-γ)*D*((2:ℝ)*M)^(1+δ-γ):=by
        apply Finset.sum_le_sum
        intro i _
        have hstep:∑j:Fin M,V*‖F i j‖≤
          ∑j∈Finset.univ.filter (fun j:Fin M=>chirpDifference i j l≠0),
            C*N^(-γ)*((chirpDifference i j l).natAbs:ℝ)^(-γ):=by
          rw[Finset.sum_filter]
          apply Finset.sum_le_sum
          intro j _
          by_cases he:chirpDifference i j l=0
          · simp[F,he]
          · rw[if_pos he];exact hPoint i j he
        refine hstep.trans ?_
        rw[←Finset.mul_sum]
        calc
          _≤(C*N^(-γ))*(D*((2:ℝ)*M)^(1+δ-γ)):=
            mul_le_mul_of_nonneg_left (Hrow M hM i l hl) (by positivity)
          _=_:=by ring
      _=_:=by simp[nsmul_eq_mul]
  rw[←mul_div_assoc]
  refine (div_le_div_of_nonneg_right hSum hMr.le).trans ?_
  rw[mul_comm (M:ℝ),mul_div_cancel_right₀ _ hMr.ne']
  dsimp[K]
  have hD':D≤D+1:=by linarith
  calc
    _=C*D*N^(-γ)*((2:ℝ)*M)^(1+δ-γ):=by ring
    _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' hC.le) (by positivity)) (by positivity)

end
end R545.Actual
