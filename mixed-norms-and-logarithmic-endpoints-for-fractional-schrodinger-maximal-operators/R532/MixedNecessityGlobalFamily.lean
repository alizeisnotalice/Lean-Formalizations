module
public import R532.MixedNecessityLocalFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal BigOperators Topology SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_schwartz_cauchy (g:GlideSchwartz):
    ∃M>0,∀x,‖g x‖≤M*mixedNecessityCauchy 1 0 x:=by
  let A:=SchwartzMap.seminorm ℝ 0 0 g
  let B:=SchwartzMap.seminorm ℝ 2 0 g
  let M:=A+B+1
  have hA:0≤A:=apply_nonneg _ _
  have hB:0≤B:=apply_nonneg _ _
  refine ⟨M,by unfold M;linarith,?_⟩
  intro x
  have H0:‖g x‖≤A:=SchwartzMap.norm_le_seminorm ℝ g x
  have H2:x^2*‖g x‖≤B:=by
    have H:=SchwartzMap.norm_pow_mul_le_seminorm ℝ g 2 x
    simpa [Real.norm_eq_abs,sq_abs] using H
  unfold mixedNecessityCauchy
  rw [sub_zero,div_one,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+x^2)).2
  unfold M
  nlinarith

/-- Arbitrarily many translates already give the required large
physical output at one common time, namely t=0. -/
theorem mixedNecessity_global_family {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)
    {p:ℝ≥0∞}(hp:1≤p):
    ∃L B:ℝ,0<L ∧ 0<B ∧ ∀m:ℕ,0<m→
      ∃f:GlideSchwartz,∃G:Set ℝ,MeasurableSet G ∧ 0<volume G ∧ volume G<⊤ ∧
        (m:ℝ)/4≤volume.real G ∧ (eLpNorm f p volume).toReal≤B*(m:ℝ)^((1/p).toReal) ∧
        ∀x∈G,L≤‖actualEndpointMultiplier α s γ κ τ 0 x f‖:=by
  obtain ⟨d,hd,hHit⟩:=mixedNecessity_packet_hit hα s γ κ τ
  let N:ℝ:=2
  let h:ℝ:=2
  have hN:2≤N:=le_rfl
  have hh:0<h:=by norm_num [h]
  have hW:2≤h*N:=by norm_num [h,N]
  let g:=actualMixedPacket N hh
  let L:=d*N^(-s)/actualLogWeight γ κ τ N
  have hL:0<L:=by unfold L; positivity [actualLogWeight_pos γ κ τ N]
  obtain ⟨M,hM,hEnv⟩:=mixedNecessity_schwartz_cauchy g
  let J:=∫x:ℝ,(1+x^2)⁻¹
  have hJ:0≤J:=by unfold J;apply integral_nonneg;intro x;positivity
  let B:=8*M*J^((1/p).toReal)+1
  have hB:0<B:=by unfold B;positivity
  refine ⟨L,B,hL,hB,?_⟩
  intro m hm
  let Y:=mixedNecessityCenters m 0 1
  let E:=@mixedNecessityCells m 0 1 (1/4)
  obtain ⟨hE,hEvol⟩:=mixedNecessityCells_measure (m:=m) 0 (r:=1) (a:=1/4) (by norm_num) (by norm_num) (by norm_num)
  have hEfin:volume E<⊤:=by unfold E;rw [hEvol];exact ENNReal.ofReal_lt_top
  let v:=fun (i:Fin m) x=>actualEndpointMultiplier α s γ κ τ 0 (x-Y i) g
  have hv:∀i,Continuous (v i):=fun i=>(mixedNecessity_physical_continuous α s γ κ τ 0 g).comp (continuous_id.sub continuous_const)
  have hEHit:∀x∈E,∃i,L≤‖v i x‖:=by
    intro x hx
    exact mixedNecessityCells_hit (m:=m) (c:=0) (r:=1) (a:=1/4)
      (h:=fun z=>L≤‖actualEndpointMultiplier α s γ κ τ 0 z g‖)
      (fun z hz=>hHit N hN hh hW (by norm_num [N,h]) z (by change |z|≤1/(2*(2:ℝ));norm_num at hz ⊢;exact hz)) x hx
  obtain ⟨b,G,hG,hSub,hμ,hResp⟩:=mixedNecessitySign_choose hE hEfin v hv L hEHit
  let f:=mixedNecessitySignedInput g Y b
  have hNorm:=mixedNecessityEnvelope_norm Y (r:=1) (M:=M) (by norm_num) hM
    (mixedNecessityCenters_sep m 0 (r:=1) (by norm_num)) hp f
      (mixedNecessity_signed_envelope g Y b hM.le hEnv)
  have hEv:volume.real E=(m:ℝ)/2:=by
    unfold E Measure.real
    rw [hEvol,ENNReal.toReal_ofReal (by positivity)]
    ring
  have hGL:(m:ℝ)/4≤volume.real G:=by linarith
  have hGpos:0<volume G:=by
    have H:0<volume.real G:=(by positivity : 0<(m:ℝ)/4).trans_le hGL
    exact (ENNReal.toReal_pos_iff.mp H).1
  have hGfin:volume G<⊤:=(measure_mono hSub).trans_lt hEfin
  refine ⟨f,G,hG,hGpos,hGfin,hGL,?_,?_⟩
  · refine hNorm.trans ?_
    rw [Fintype.card_fin,mul_one]
    change 8*M*((m:ℝ)*J)^((1/p).toReal)≤B*(m:ℝ)^((1/p).toReal)
    rw [Real.mul_rpow (by positivity) hJ]
    unfold B
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) m) ((1/p).toReal)]
  · intro x hx
    rw [mixedNecessity_signed_evolution]
    exact hResp x hx

end
end R532
