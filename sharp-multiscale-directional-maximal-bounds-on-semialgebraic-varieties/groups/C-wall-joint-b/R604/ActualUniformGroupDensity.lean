module
public import R604.ActualJointCutRootRoster
public import R604.ActualSmoothMaximal

@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology
noncomputable section

theorem groupMaximal_neg_fun {n s:ℕ}{ι:Type*}(E:Finset ι)(v:ι→Fin s→Ambient n)
    (f:Ambient n→ℂ)(x:Ambient n):
    groupMaximal E v (-f) x=groupMaximal E v f x:=by
  unfold groupMaximal
  simp [groupAverage,Pi.neg_apply]

theorem groupMaximal_Lp_neg_ae {n s:ℕ}{ι:Type*}(E:Finset ι)(v:ι→Fin s→Ambient n)
    (f:AmbientL2 n):
    groupMaximal E v (-f:AmbientL2 n)=ᵐ[volume] groupMaximal E v f:=by
  filter_upwards [groupMaximal_ae_eq E v (Lp.coeFn_neg f)] with x h
  rw [h,groupMaximal_neg_fun]

theorem groupMaximal_Lp_sub_ae {n s:ℕ}{ι:Type*}(E:Finset ι)(v:ι→Fin s→Ambient n)
    (f g:AmbientL2 n):
    ∀ᵐx:Ambient n∂volume,groupMaximal E v (f-g:AmbientL2 n) x≤
      groupMaximal E v f x+groupMaximal E v g x:=by
  filter_upwards [groupMaximal_Lp_add_ae E v f (-g),groupMaximal_Lp_neg_ae E v g] with x h hn
  rwa [sub_eq_add_neg,←hn]

theorem ambientPacket_toLp_sub {n:ℕ}(p q:AmbientPacket n):
    (p-q).toLp 2 (μ:=volume)=p.toLp 2 (μ:=volume)-q.toLp 2 (μ:=volume):=by
  exact map_sub (SchwartzMap.toLpCLM ℝ ℂ 2 (volume:Measure (Ambient n))) _ _

/-- A single full-measure approximation subsequence for the actual
positive group maximal operator. The two-variable estimates are
simultaneous over every pair of packet approximation indices. -/
theorem actual_group_uniform_packet_approx {n s:ℕ}{ι:Type*}(E:Finset ι)(v:ι→Fin s→Ambient (n+1))
    (f:AmbientL2 (n+1)):
    ∃p:ℕ→AmbientPacket (n+1),
      Tendsto (fun j=>(p j).toLp 2) atTop (𝓝 f) ∧
      ∀ᵐx:Ambient (n+1)∂volume,∃e:ℕ→ℝ≥0∞,Tendsto e atTop (𝓝 0)∧
        (∀j,groupMaximal E v (p j) x≤groupMaximal E v f x+e j)∧
        ∀j k,groupMaximal E v (p j-p k:AmbientPacket (n+1)) x≤e j+e k:=by
  obtain ⟨p,hp⟩:=ambientPacket_dense_seq (n+1) f
  let g:ℕ→AmbientL2 (n+1):=fun j=>(p j).toLp 2
  have hE:Tendsto (fun j=>g j-f) atTop (𝓝 0):=by simpa [g] using hp.sub (tendsto_const_nhds (x:=f) (f:=atTop))
  have hM:=groupMaximalL2_tendsto_zero E v hE
  obtain ⟨a,ha,hA⟩:=(tendstoInMeasure_of_tendsto_Lp hM).exists_seq_tendsto_ae
  refine ⟨p∘a,hp.comp ha.tendsto_atTop,?_⟩
  have hOne:∀ᵐx:Ambient (n+1)∂volume,∀j,
      groupMaximal E v (p j) x≤groupMaximal E v f x+ENNReal.ofReal ‖groupMaximalL2 E v (g j-f) x‖:=by
    apply ae_all_iff.mpr
    intro j
    have he:=groupMaximal_ae_eq E v ((p j).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)).symm
    have hAdd:=groupMaximal_Lp_add_ae E v f (g j-f)
    have hEq:f+(g j-f)=g j:=by abel
    rw [hEq] at hAdd
    filter_upwards [he,hAdd,groupMaximalL2_norm_ae E v (g j-f)] with x he hAdd hn
    rw [he,hn]
    exact hAdd
  have hTwo:∀ᵐx:Ambient (n+1)∂volume,∀j k,
      groupMaximal E v (p j-p k:AmbientPacket (n+1)) x≤
        ENNReal.ofReal ‖groupMaximalL2 E v (g j-f) x‖+
        ENNReal.ofReal ‖groupMaximalL2 E v (g k-f) x‖:=by
    apply ae_all_iff.mpr;intro j
    apply ae_all_iff.mpr;intro k
    have hS:=groupMaximal_Lp_sub_ae E v (g j-f) (g k-f)
    have he:(g j-f)-(g k-f)=(p j-p k).toLp 2:=by rw [ambientPacket_toLp_sub];dsimp [g];abel
    rw [he] at hS
    have hPacket:=groupMaximal_ae_eq E v ((p j-p k).coeFn_toLp (p:=2) (μ:=volume) (by norm_num)).symm
    filter_upwards [hS,hPacket,groupMaximalL2_norm_ae E v (g j-f),groupMaximalL2_norm_ae E v (g k-f)] with x hS hP hj hk
    rw [hP,hj,hk]
    exact hS
  have hz:∀ᵐx:Ambient (n+1)∂volume,(0:AmbientL2 (n+1)) x=0:=Lp.coeFn_zero ℂ 2 volume
  filter_upwards [hA,hOne,hTwo,hz] with x hA hOne hTwo hz
  let e:=fun j=>ENNReal.ofReal ‖groupMaximalL2 E v (g (a j)-f) x‖
  refine ⟨e,?_,fun j=>hOne (a j),fun j k=>hTwo (a j) (a k)⟩
  rw [hz] at hA
  simpa [e,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA.norm

end
end R604
