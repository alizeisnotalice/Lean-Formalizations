module
public import R532.MixedNecessityPacketHit

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual separated focusing family inside an arbitrary nonempty open
interval (indeed an arbitrary nonempty open U). The signs are chosen by
the verified finite averaging theorem; all copies focus at time one. -/
theorem mixedNecessity_local_family {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ)
    {p:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ∃d b e:ℝ,0<d ∧ 0<b ∧ 0<e ∧ ∀ᶠ N:ℝ in atTop,
      ∃f:GlideSchwartz,∃G:Set ℝ,MeasurableSet G ∧ G⊆U ∧ 0<volume G ∧ volume G<⊤ ∧
        e*N^(-α)≤volume.real G ∧ (eLpNorm f p volume).toReal≤b*N^(-α/2) ∧
        ∀x∈G,ENNReal.ofReal (d*N^(-s)/actualLogWeight γ κ τ N)≤actualEndpointMaximal α s γ κ τ f x:=by
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hδU⟩:=Metric.isOpen_iff.mp hU c hc
  let w:=δ/4
  have hw:0<w:=by unfold w;positivity
  obtain ⟨B,hB,hEnv⟩:=actualMixedFocusPacket_envelope hα hα1
  obtain ⟨d,hd,hHit⟩:=mixedNecessity_focus_hit hα s γ κ τ
  let J:=∫x:ℝ,(1+x^2)⁻¹
  have hJ:0≤J:=by unfold J; apply integral_nonneg;intro x;positivity
  let b:=8*B*(w*J)^((1/p).toReal)+1
  let e:=w/16
  have hb:0<b:=by unfold b;positivity
  have he:0<e:=by unfold e;positivity
  refine ⟨d,b,e,hd,hb,he,?_⟩
  have hR:Tendsto (fun N:ℝ=>4*N^(-(1-α))) atTop (𝓝 0):=by
    simpa using (tendsto_rpow_neg_atTop (show 0<1-α by linarith)).const_mul (4:ℝ)
  have hevent:∀ᶠ N:ℝ in atTop,4*N^(-(1-α))≤w/2:=
    (hR.eventually (Iio_mem_nhds (by positivity : 0<w/2))).mono (fun _ h=>h.le)
  filter_upwards [eventually_ge_atTop (2:ℝ),hevent] with N hN hRsmall
  have hN0:0<N:=by linarith
  have hN1:1≤N:=by linarith
  let r:=4*N^(-(1-α))
  let a:=1/(2*N)
  let m:=⌊w/r⌋₊
  have hr:0<r:=by unfold r;positivity
  have ha:0<a:=by unfold a;positivity
  have hrN:r*N=4*N^α:=by
    unfold r
    calc
      _=4*(N^(-(1-α))*N^(1:ℝ)):=by rw [Real.rpow_one];ring
      _=_:=by rw [←Real.rpow_add hN0];congr 2;ring
  have hrN4:4≤r*N:=by rw [hrN];nlinarith [Real.one_le_rpow hN1 hα.le]
  have hSep:2*a<r:=by
    apply (lt_of_mul_lt_mul_right _ hN0.le)
    unfold a
    have H:2*(1/(2*N))*N=1:=by field_simp
    rw [H]
    linarith
  have haW:a≤w/4:=by change r≤w/2 at hRsmall;linarith
  have hm:=mixedNecessity_floor_count (w:=w) hr (by change r≤w/2 at hRsmall;linarith)
  change 0<m ∧ w/2≤(m:ℝ)*r ∧ (m:ℝ)*r≤w at hm
  let Y:=mixedNecessityCenters m c r
  let E:=@mixedNecessityCells m c r a
  obtain ⟨hE,hEvol⟩:=mixedNecessityCells_measure (m:=m) c hr ha.le hSep
  have hEfin:volume E<⊤:=by unfold E;rw [hEvol];exact ENNReal.ofReal_lt_top
  have hEU:E⊆U:=by
    intro x hx
    apply hδU
    change dist x c<δ
    rw [Real.dist_eq]
    have H:=mixedNecessityCells_near hr.le ha.le hm.2.2 x hx
    unfold w at haW H
    linarith
  let h:=4/N
  have hh:0<h:=by unfold h;positivity
  have hW:2≤h*N:=by unfold h;field_simp <;> norm_num
  let g:=actualMixedFocusPacket α hh hN hW
  let M:=B*N^(-α/2)
  have hM:0<M:=by unfold M;positivity
  have hInv:r⁻¹=N^(1-α)/4:=by
    unfold r
    rw [Real.rpow_neg hN0.le]
    field_simp [(Real.rpow_pos_of_pos hN0 (1-α)).ne']
  have hGE:∀x,‖g x‖≤M*mixedNecessityCauchy r 0 x:=by
    intro x
    have H:=hEnv N hN x hh hW rfl
    unfold g M mixedNecessityCauchy
    rw [sub_zero,div_eq_mul_inv x r,hInv]
    simpa [div_eq_mul_inv,mul_assoc] using H
  let L:=d*N^(-s)/actualLogWeight γ κ τ N
  have hEHit:∀x∈E,∃i:Fin m,L≤‖actualEndpointMultiplier α s γ κ τ (1:ℚ) (x-Y i) g‖:=by
    intro x hx
    simp only [Rat.cast_one]
    exact mixedNecessityCells_hit (m:=m) (c:=c) (r:=r) (a:=a)
      (h:=fun z=>L≤‖actualEndpointMultiplier α s γ κ τ 1 z g‖)
      (fun z hz=>hHit N hN hh hW rfl z hz) x hx
  obtain ⟨f,G,hG,hSub,hμ,hNorm,hGood⟩:=mixedNecessity_signed_witness g Y hr hM
    (mixedNecessityCenters_sep m c hr) hGE hp α s γ κ τ 1 (by norm_num) hE hEfin L hEHit
  have hEv:volume.real E=(m:ℝ)/N:=by
    unfold E Measure.real
    rw [hEvol,ENNReal.toReal_ofReal (by positivity)]
    unfold a
    field_simp <;> ring
  have hEg:w/8*N^(-α)≤volume.real E:=by
    rw [hEv]
    have H:(w/2)/r≤(m:ℝ):=(div_le_iff₀ hr).2 hm.2.1
    have H':((w/2)/r)/N≤(m:ℝ)/N:=div_le_div_of_nonneg_right H hN0.le
    have H'':((w/2)/r)/N=w/8*N^(-α):=by
      rw [div_div,hrN,Real.rpow_neg hN0.le]
      field_simp [(Real.rpow_pos_of_pos hN0 α).ne']
      <;> ring
    rwa [H''] at H'
  have hGL:e*N^(-α)≤volume.real G:=by unfold e;linarith
  have hGpos:0<volume G:=by
    have H:0<volume.real G:=(mul_pos he (Real.rpow_pos_of_pos hN0 _)).trans_le hGL
    exact ENNReal.toReal_pos_iff.mp H |>.1
  have hGfin:volume G<⊤:=(measure_mono hSub).trans_lt hEfin
  refine ⟨f,G,hG,hSub.trans hEU,hGpos,hGfin,hGL,?_,hGood⟩
  exact hNorm.trans (by
    rw [Fintype.card_fin]
    change 8*(B*N^(-α/2))*((m:ℝ)*r*J)^((1/p).toReal)≤b*N^(-α/2)
    have hV:((m:ℝ)*r*J)^((1/p).toReal)≤(w*J)^((1/p).toReal):=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right hm.2.2 hJ) ENNReal.toReal_nonneg
    unfold b
    nlinarith [mul_le_mul_of_nonneg_left hV (show 0≤8*(B*N^(-α/2)) by positivity),Real.rpow_pos_of_pos hN0 (-α/2)])

end
end R532
