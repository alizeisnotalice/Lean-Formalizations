module
public import R604.ActualGroupL2Control
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem ambientPacket_dense_seq (n:ℕ) (f:AmbientL2 n):
    ∃p:ℕ→AmbientPacket n,Tendsto (fun j=>(p j).toLp 2) atTop (𝓝 f):=by
  have hd:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure (Ambient n))):=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  obtain ⟨g,hg,hlim⟩:=mem_closure_iff_seq_limit.mp (hd f)
  choose p hp using hg
  refine ⟨p,?_⟩
  have H:(fun j=>(p j).toLp 2)=g:=funext (fun j=>hp j)
  rwa [H]

theorem groupMaximalL2_tendsto_zero {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    {f:ℕ→AmbientL2 (n+1)} (h:Tendsto f atTop (𝓝 0)):
    Tendsto (fun j=>groupMaximalL2 E v (f j)) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:=Tendsto.const_mul (Real.sqrt ((E.card:ℝ)*24^s)) (tendsto_zero_iff_norm_tendsto_zero.mp h)
  rw [mul_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · exact Filter.Eventually.of_forall (fun _=>norm_nonneg _)
  · exact Filter.Eventually.of_forall (fun j=>groupMaximalL2_norm E v (f j))

/-- The genuine countable-radius comparison extends from Schwartz
packets to arbitrary L² inputs. This is an a.e. estimate for each
bounded linear operator, hence also for any countable family. -/
theorem actual_group_comparison_density {n s:ℕ} {ι:Type*} (E:Finset ι) (v:ι→Fin s→Ambient (n+1))
    (A:AmbientL2 (n+1)→L[ℂ] AmbientL2 (n+1)) (C:ℝ≥0∞) (hC:C≠⊤)
    (hPacket:∀p:AmbientPacket (n+1),∀ᵐx:Ambient (n+1)∂volume,
      ENNReal.ofReal ‖A (p.toLp 2) x‖≤C*groupMaximal E v p x)
    (f:AmbientL2 (n+1)):∀ᵐx:Ambient (n+1)∂volume,ENNReal.ofReal ‖A f x‖≤C*groupMaximal E v f x:=by
  obtain ⟨p,hp⟩:=ambientPacket_dense_seq (n+1) f
  let g:ℕ→AmbientL2 (n+1):=fun j=>(p j).toLp 2
  have hg:Tendsto g atTop (𝓝 f):=hp
  have hA:Tendsto (fun j=>A (g j)) atTop (𝓝 (A f)):=A.continuous.continuousAt.tendsto.comp hg
  obtain ⟨a,ha,hAae⟩:=(tendstoInMeasure_of_tendsto_Lp hA).exists_seq_tendsto_ae
  have hE:Tendsto (fun j=>g (a j)-f) atTop (𝓝 0):=by
    simpa using (hg.comp ha.tendsto_atTop).sub (tendsto_const_nhds (x:=f) (f:=atTop))
  have hG:=groupMaximalL2_tendsto_zero E v hE
  obtain ⟨b,hb,hGae⟩:=(tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hAll:∀ᵐx:Ambient (n+1)∂volume,∀j,
    ENNReal.ofReal ‖A (g j) x‖≤C*(groupMaximal E v f x+ENNReal.ofReal ‖groupMaximalL2 E v (g j-f) x‖):=by
    apply ae_all_iff.mpr
    intro j
    have he:∀ᵐx:Ambient (n+1)∂volume, groupMaximal E v (p j) x=groupMaximal E v (g j) x:=
      groupMaximal_ae_eq E v ((p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)).symm
    have hAdd:=groupMaximal_Lp_add_ae E v f (g j-f)
    have heq:f+(g j-f)=g j:=by abel
    rw [heq] at hAdd
    filter_upwards [hPacket (p j),he,hAdd,groupMaximalL2_norm_ae E v (g j-f)] with x hP he hAdd hN
    rw [he] at hP
    rw [hN]
    exact hP.trans (mul_le_mul' le_rfl hAdd)
  have hz:∀ᵐx:Ambient (n+1)∂volume,(0:AmbientL2 (n+1)) x=0:=Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hAae,hGae,hAll,hz] with x hAae hGae hAll hz
  have hL:Tendsto (fun j=>ENNReal.ofReal ‖A (g (a (b j))) x‖) atTop
    (𝓝 (ENNReal.ofReal ‖A f x‖)):=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hAae.comp hb.tendsto_atTop).norm
  have hR0:Tendsto (fun j=>ENNReal.ofReal ‖groupMaximalL2 E v (g (a (b j))-f) x‖) atTop (𝓝 0):=by
    rw [hz] at hGae
    simpa only [norm_zero,ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hGae.norm
  have hR:Tendsto (fun j=>C*(groupMaximal E v f x+ENNReal.ofReal ‖groupMaximalL2 E v (g (a (b j))-f) x‖))
    atTop (𝓝 (C*groupMaximal E v f x)):=by
    have H0:Tendsto (fun j=>groupMaximal E v f x+ENNReal.ofReal ‖groupMaximalL2 E v (g (a (b j))-f) x‖) atTop (𝓝 (groupMaximal E v f x+0)):=tendsto_const_nhds.add hR0
    have H:=(ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp H0
    simpa [Function.comp_def] using H
  exact le_of_tendsto_of_tendsto' hL hR (fun j=>hAll (a (b j)))

end
end R604
