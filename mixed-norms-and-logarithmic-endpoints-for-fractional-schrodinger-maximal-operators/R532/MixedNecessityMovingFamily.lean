module
public import R532.MixedNecessityMovingHit

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- A genuine moving-packet tiling: the observation intervals have
fixed total measure while the total input width shrinks as N^-α/2. -/
theorem mixedNecessity_moving_family {α:ℝ}(hα:0<α)(hα1:α<1)(s γ κ τ:ℝ)
    {p:ℝ≥0∞}(hp:1≤p){U:Set ℝ}(hU:IsOpen U)(hUn:U.Nonempty):
    ∃d b e:ℝ,0<d ∧ 0<b ∧ 0<e ∧ ∀ᶠ N:ℝ in atTop,
      ∃f:GlideSchwartz,∃G:Set ℝ,MeasurableSet G ∧ G⊆U ∧ 0<volume G ∧ volume G<⊤ ∧
        e≤volume.real G ∧ (eLpNorm f p volume).toReal≤b*N^(-α/2*(1/p).toReal) ∧
        ∀x∈G,ENNReal.ofReal (d*N^(-s)/actualLogWeight γ κ τ N)≤actualEndpointMaximal α s γ κ τ f x:=by
  obtain ⟨c,hc⟩:=hUn
  obtain ⟨δ,hδ,hδU⟩:=Metric.isOpen_iff.mp hU c hc
  let w:=δ/4
  have hw:0<w:=by unfold w;positivity
  obtain ⟨M,hM,hEnv⟩:=mixedNecessity_moving_envelope
  obtain ⟨d,hd,hHit⟩:=mixedNecessity_moving_hit hα hα1 s γ κ τ
  let J:=∫x:ℝ,(1+x^2)⁻¹
  have hJ:0≤J:=by unfold J;apply integral_nonneg;intro x;positivity
  let k:=8*Real.pi/α
  have hk:0<k:=by unfold k;positivity
  let b:=8*M*(w*k*J)^((1/p).toReal)+1
  let e:=w/16
  have hb:0<b:=by unfold b;positivity
  have he:0<e:=by unfold e;positivity
  refine ⟨d/2,b,e,by positivity,hb,he,?_⟩
  have hV:Tendsto (actualMixedMovingSpeed α) atTop (𝓝 0):=by
    unfold actualMixedMovingSpeed
    have H:=tendsto_rpow_neg_atTop (show 0<1-α by linarith)
    rw [show -(1-α)=α-1 by ring] at H
    simpa only [mul_zero] using H.const_mul α
  have hRatio:Tendsto (fun N:ℝ=>k*N^(-α/2)) atTop (𝓝 0):=by
    have H:=tendsto_rpow_neg_atTop (show 0<α/2 by positivity)
    simpa only [neg_div,mul_zero] using H.const_mul k
  have hvSmall:∀ᶠ N:ℝ in atTop,actualMixedMovingSpeed α N≤w/2:=
    (hV.eventually (Iio_mem_nhds (by positivity : 0<w/2))).mono (fun _ h=>h.le)
  have hSmall:∀ᶠ N:ℝ in atTop,k*N^(-α/2)≤1:=
    (hRatio.eventually (Iio_mem_nhds zero_lt_one)).mono (fun _ h=>h.le)
  filter_upwards [eventually_ge_atTop (2:ℝ),hvSmall,hSmall] with N hN hvs hrs
  have hN0:0<N:=by linarith
  let h:=actualMixedMovingWidth α N
  let v:=actualMixedMovingSpeed α N
  let r:=2*Real.pi*h
  let a:=v/8
  let m:=⌊w/v⌋₊
  have hv:0<v:=by unfold v actualMixedMovingSpeed;positivity
  obtain ⟨hh,hW⟩:=actualMixed_moving_width hα hN
  change 0<h at hh
  change 2≤h*N at hW
  have hr:0<r:=by unfold r;positivity
  have ha:0<a:=by unfold a;positivity
  have hrEq:r/v=k*N^(-α/2):=by
    unfold r h v k actualMixedMovingWidth actualMixedMovingSpeed
    have H:N^(α/2-1)/N^(α-1)=N^(-α/2):=by
      rw [←Real.rpow_sub hN0]
      congr 1
      ring
    calc
      _=(8*Real.pi/α)*(N^(α/2-1)/N^(α-1)):=by ring
      _=_:=by rw [H]
  have hrle:r≤v:=(div_le_one hv).1 (hrEq.trans_le hrs)
  have hm:=mixedNecessity_floor_count (w:=w) hv (by change v≤w/2 at hvs;linarith)
  change 0<m ∧ w/2≤(m:ℝ)*v ∧ (m:ℝ)*v≤w at hm
  let Y:=mixedNecessityCenters m (c+3*v/8) v
  let E:=@mixedNecessityCells m c v a
  have hSep:2*a<v:=by unfold a;linarith
  obtain ⟨hE,hEvol⟩:=mixedNecessityCells_measure (m:=m) c hv ha.le hSep
  have hEfin:volume E<⊤:=by unfold E;rw [hEvol];exact ENNReal.ofReal_lt_top
  have hEU:E⊆U:=by
    intro x hx
    apply hδU
    change dist x c<δ
    rw [Real.dist_eq]
    have H:=mixedNecessityCells_near hv.le ha.le hm.2.2 x hx
    change v≤w/2 at hvs
    unfold a w at H
    unfold w at hvs
    linarith
  let g:=actualMixedPacket N hh
  let L:=d/2*N^(-s)/actualLogWeight γ κ τ N
  have hL:0<L:=by unfold L; positivity [actualLogWeight_pos γ κ τ N]
  have hEHit:∀x∈E,∃i:Fin m,ENNReal.ofReal (2*L)≤actualEndpointMaximal α s γ κ τ g (x-Y i):=by
    intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp hx
    refine ⟨i,?_⟩
    have hX:(x-Y i)∈Icc (-v/2) (-v/4):=by
      unfold Y mixedNecessityCenters
      unfold mixedNecessityCenters at hi
      change c+(i.val:ℝ)*v-a≤x ∧ x≤c+(i.val:ℝ)*v+a at hi
      unfold a at hi
      constructor <;> linarith [hi.1,hi.2]
    have H:=hHit N hN hh hW rfl (x-Y i) hX
    have HL:2*L=d*N^(-s)/actualLogWeight γ κ τ N:=by unfold L;ring
    rwa [HL]
  obtain ⟨f,G,hG,hSub,hμ,hNorm,hGood⟩:=mixedNecessity_signed_maximal_witness g Y hr hM
    (fun i j hij=>hrle.trans (mixedNecessityCenters_sep m (c+3*v/8) hv i j hij)) (hEnv N hh) hp α s γ κ τ hE hEfin L hL hEHit
  have hEv:volume.real E=(m:ℝ)*v/4:=by
    unfold E Measure.real
    rw [hEvol,ENNReal.toReal_ofReal (by positivity)]
    unfold a
    ring
  have hEg:w/8≤volume.real E:=by rw [hEv];linarith [hm.2.1]
  have hGL:e≤volume.real G:=by unfold e;linarith
  have hGpos:0<volume G:=by
    have H:0<volume.real G:=he.trans_le hGL
    exact (ENNReal.toReal_pos_iff.mp H).1
  have hGfin:volume G<⊤:=(measure_mono hSub).trans_lt hEfin
  refine ⟨f,G,hG,hSub.trans hEU,hGpos,hGfin,hGL,?_,hGood⟩
  refine hNorm.trans ?_
  rw [Fintype.card_fin]
  change 8*M*((m:ℝ)*r*J)^((1/p).toReal)≤b*N^(-α/2*(1/p).toReal)
  have hRr:r=v*(k*N^(-α/2)):=(div_eq_iff hv.ne').mp hrEq |>.trans (mul_comm _ _)
  have hProd:(m:ℝ)*r*J≤(w*k*J)*N^(-α/2):=by
    rw [hRr]
    have H:=mul_le_mul_of_nonneg_right hm.2.2 (show 0≤k*J*N^(-α/2) by positivity)
    nlinarith
  have H:=Real.rpow_le_rpow (show 0≤(m:ℝ)*r*J by positivity) hProd (show 0≤(1/p).toReal by exact ENNReal.toReal_nonneg)
  have heq:(w*k*J*N^(-α/2))^((1/p).toReal)=(w*k*J)^((1/p).toReal)*N^(-α/2*(1/p).toReal):=by
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_mul hN0.le]
  rw [heq] at H
  unfold b
  nlinarith [mul_le_mul_of_nonneg_left H (show 0≤8*M by positivity),Real.rpow_nonneg hN0.le (-α/2*(1/p).toReal)]

end
end R532
