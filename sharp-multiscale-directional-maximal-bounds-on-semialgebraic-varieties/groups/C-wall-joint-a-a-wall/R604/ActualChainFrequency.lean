module
public import R604.ActualRolleChain
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped ENNReal InnerProductSpace Topology
noncomputable section

theorem actual_hyperplane_null {n:ℕ} (v:Ambient n) (hv:v≠0):
    volume {ξ:Ambient n|⟪ξ,v⟫_ℝ=0}=0:=by
  let K:=((innerSL ℝ v).toLinearMap).ker
  have hK:K≠⊤:=by
    intro H
    have Hv:v∈K:=by rw [H];exact Submodule.mem_top
    change ⟪v,v⟫_ℝ=0 at Hv
    rw [real_inner_self_eq_norm_sq] at Hv
    exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp Hv))
  have hEq:{ξ:Ambient n|⟪ξ,v⟫_ℝ=0}=(K:Set (Ambient n)):=by
    ext ξ
    change ⟪ξ,v⟫_ℝ=0↔⟪v,ξ⟫_ℝ=0
    rw [real_inner_comm]
  rw [hEq]
  exact Measure.addHaar_submodule volume K hK

def fiberFrequencyBad {n:ℕ} (b:ℕ) (X:ℕ→ℝ→Ambient n) (u v:ℝ):Set (Ambient n):=
  {ξ|∃j≤b,∃t∈Ioo u v,⟪ξ,X j t⟫_ℝ=0}

/-- Projection of actual compact witness sets is closed. Open
fiber intervals are countable unions of compact intervals, so
the actual zero-frequency event is Borel without a QE hypothesis. -/
theorem fiberFrequency_closedInterval {n:ℕ} {X:ℝ→Ambient n} (hX:Continuous X) (u v:ℝ):
    IsClosed {ξ:Ambient n|∃t∈Icc u v,⟪ξ,X t⟫_ℝ=0}:=by
  let T:=Icc u v
  haveI:CompactSpace T:=isCompact_iff_compactSpace.mp isCompact_Icc
  let G:Set (Ambient n×T):={p|⟪p.1,X p.2.val⟫_ℝ=0}
  have hG:IsClosed G:=isClosed_eq (continuous_fst.inner (hX.comp (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hEq:{ξ:Ambient n|∃t∈Icc u v,⟪ξ,X t⟫_ℝ=0}=Prod.fst '' G:=by
    ext ξ
    constructor
    · rintro ⟨t,ht,h⟩
      exact ⟨(ξ,⟨t,ht⟩),h,rfl⟩
    · rintro ⟨⟨x,t⟩,h,rfl⟩
      exact ⟨t,t.property,h⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hG

theorem fiberFrequency_openInterval {n:ℕ} {X:ℝ→Ambient n} (hX:Continuous X) (u v:ℝ):
    MeasurableSet {ξ:Ambient n|∃t∈Ioo u v,⟪ξ,X t⟫_ℝ=0}:=by
  let F:ℕ→Set (Ambient n):=fun k=>{ξ|∃t∈Icc (u+1/((k:ℝ)+1)) (v-1/((k:ℝ)+1)),⟪ξ,X t⟫_ℝ=0}
  have hF:∀k,MeasurableSet (F k):=fun k=>(fiberFrequency_closedInterval hX _ _).measurableSet
  have hEq:{ξ:Ambient n|∃t∈Ioo u v,⟪ξ,X t⟫_ℝ=0}=⋃k:ℕ,F k:=by
    ext ξ
    constructor
    · rintro ⟨t,ht,h⟩
      let d:=min (t-u) (v-t)
      have hd:0<d:=lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
      obtain ⟨k,hk⟩:=exists_nat_gt (1/d)
      have hk1:0<(k:ℝ)+1:=by positivity
      have H:1/((k:ℝ)+1)<d:=by
        apply (div_lt_iff₀ hk1).mpr
        have H':1<d*(k:ℝ):=by have :=(div_lt_iff₀ hd).mp hk;linarith
        nlinarith
      exact mem_iUnion.mpr ⟨k,t,⟨by linarith [min_le_left (t-u) (v-t)],by linarith [min_le_right (t-u) (v-t)]⟩,h⟩
    · intro h
      obtain ⟨k,t,ht,h⟩:=mem_iUnion.mp h
      have hk:0<1/((k:ℝ)+1):=by positivity
      exact ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩,h⟩
  rw [hEq]
  exact MeasurableSet.iUnion hF

theorem fiberFrequencyBad_measurable {n:ℕ} (b:ℕ) (X:ℕ→ℝ→Ambient n)
    (hX:∀j≤b,Continuous (X j)) (u v:ℝ):
    MeasurableSet (fiberFrequencyBad b X u v):=by
  have hEq:fiberFrequencyBad b X u v=⋃j:Fin (b+1),{ξ:Ambient n|∃t∈Ioo u v,⟪ξ,X j.val t⟫_ℝ=0}:=by
    ext ξ
    constructor
    · rintro ⟨j,hj,t,ht,h⟩
      exact mem_iUnion.mpr ⟨⟨j,by omega⟩,t,ht,h⟩
    · intro H
      obtain ⟨j,t,ht,h⟩:=mem_iUnion.mp H
      exact ⟨j.val,by omega,t,ht,h⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun j=>fiberFrequency_openInterval (hX j.val (by omega)) u v)

theorem fiber_vector_zero_count {n:ℕ} (b:ℕ) {a c:ℝ} (X:ℕ→ℝ→Ambient n) (w:ℕ→ℝ→ℝ)
    {v:Ambient n} (hv:v≠0) (hLast:∀t∈Ioo a c,X b t=v)
    (hw:∀j<b,∀t∈Ioo a c,0<w j t)
    (hder:∀j<b,∀t∈Ioo a c,HasDerivAt (X j) (w j t • X (j+1) t) t):
    ∀ᵐξ:Ambient n∂volume,∀j≤b,(chainZeroSet a c (fun t=>⟪ξ,X j t⟫_ℝ)).encard≤(b-j:ℕ):=by
  have hAE:∀ᵐξ:Ambient n∂volume,⟪ξ,v⟫_ℝ≠0:=by
    apply ae_iff.mpr
    simpa using actual_hyperplane_null v hv
  filter_upwards [hAE] with ξ hξ
  apply actual_chain_zero_count b (fun j t=>⟪ξ,X j t⟫_ℝ) w
  · intro t ht
    rw [hLast t ht];exact hξ
  · exact hw
  · intro j hj t ht
    have H:=(hasDerivAt_const t ξ).inner (𝕜:=ℝ) (hder j hj t ht)
    simpa [real_inner_smul_right] using H

end
end R604
