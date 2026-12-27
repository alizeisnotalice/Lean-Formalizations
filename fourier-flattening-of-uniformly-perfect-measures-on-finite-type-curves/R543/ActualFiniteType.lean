module

public import R543.ActualSeparatedSublevel
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Literal derivative on the closed interval, so endpoint derivatives
are the genuine one-sided derivatives. -/
def curveJet {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(j:ℕ):ℝ→EVec d :=
  iteratedDerivWithin j γ (Icc a b)

def finiteTypeCurve {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(k:ℕ):Prop :=
  a< b ∧ ContDiffOn ℝ k γ (Icc a b) ∧ ∀t∈Icc a b,
    Submodule.span ℝ (Set.range (fun i:Fin k=>curveJet γ a b (i.val+1) t))=⊤

theorem curveJet_continuousOn {d:ℕ}(γ:ℝ→EVec d){a b:ℝ}{k j:ℕ}
    (hab:a< b)(hγ:ContDiffOn ℝ k γ (Icc a b))(hj:j≤k):
    ContinuousOn (curveJet γ a b j) (Icc a b) :=
  hγ.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)

theorem curveJet_hasDerivWithinAt {d:ℕ}(γ:ℝ→EVec d){a b:ℝ}{k j:ℕ}
    (hab:a< b)(hγ:ContDiffOn ℝ k γ (Icc a b))(hj:j< k){x:ℝ}(hx:x∈Icc a b):
    HasDerivWithinAt (curveJet γ a b j) (curveJet γ a b (j+1) x) (Icc a b) x := by
  unfold curveJet
  rw [iteratedDerivWithin_succ]
  exact (hγ.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab) x hx).hasDerivWithinAt

theorem curveJet_hasDerivAt {d:ℕ}(γ:ℝ→EVec d){a b:ℝ}{k j:ℕ}
    (hab:a< b)(hγ:ContDiffOn ℝ k γ (Icc a b))(hj:j< k){x:ℝ}(hx:x∈Ioo a b):
    HasDerivAt (curveJet γ a b j) (curveJet γ a b (j+1) x) x := by
  apply (curveJet_hasDerivWithinAt γ hab hγ hj (Ioo_subset_Icc_self hx)).hasDerivAt
  exact Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self

theorem curveJet_zero {d:ℕ}(γ:ℝ→EVec d)(a b:ℝ):curveJet γ a b 0=γ:=by simp [curveJet,iteratedDerivWithin_zero]

theorem unit_normal_nonzero_jet {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k)(t:ℝ)(ht:t∈Icc a b)(θ:EVec d)(hθ:‖θ‖=1):
    ∃i:Fin k,0 < |⟪θ,curveJet γ a b (i.val+1) t⟫| := by
  by_contra! h
  have hzero (i:Fin k):⟪θ,curveJet γ a b (i.val+1) t⟫=0:=abs_eq_zero.mp (le_antisymm (h i) (abs_nonneg _))
  have hOr:θ∈(Submodule.span ℝ (Set.range (fun i:Fin k=>curveJet γ a b (i.val+1) t)))ᗮ :=by
    rw [Submodule.mem_orthogonal']
    intro z hz
    exact Submodule.span_induction (p:=fun z _=>⟪θ,z⟫=0)
      (fun z hz=>by obtain ⟨i,rfl⟩:=hz;exact hzero i)
      (by simp) (fun x y _ _ hx hy=>by simp [inner_add_right,hx,hy])
      (fun c z _ hz=>by simp [real_inner_smul_right,hz]) hz
  rw [hγ.2.2 t ht,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hOr
  simp [hOr] at hθ

def normalJetSum {d k:ℕ}(γ:ℝ→EVec d)(a b:ℝ)(p:ℝ×EVec d):ℝ :=
  ∑i:Fin k,|⟪p.2,curveJet γ a b (i.val+1) p.1⟫|

theorem normalJetSum_continuousOn {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k):
    ContinuousOn (normalJetSum (k:=k) γ a b) (Icc a b×ˢ sphere 0 1) :=by
  unfold normalJetSum
  apply continuousOn_finsetSum
  intro i hi
  have hD:ContinuousOn (fun p:ℝ×EVec d=>curveJet γ a b (i.val+1) p.1) (Icc a b×ˢ sphere 0 1):=
    (curveJet_continuousOn γ hγ.1 hγ.2.1 (by omega :i.val+1 ≤ k)).comp continuous_fst.continuousOn (fun p hp=>hp.1)
  exact (continuous_snd.continuousOn.inner hD).abs

theorem normalJetSum_pos {d k:ℕ}(γ:ℝ→EVec d){a b:ℝ}(hγ:finiteTypeCurve γ a b k)
    (p:ℝ×EVec d)(hp:p∈Icc a b×ˢ sphere 0 1):
    0 < normalJetSum (k:=k) γ a b p := by
  have hθ:‖p.2‖=1:=by simpa [mem_sphere,dist_zero_right] using hp.2
  obtain ⟨i,hi⟩:=unit_normal_nonzero_jet γ hγ p.1 hp.1 p.2 hθ
  unfold normalJetSum
  exact hi.trans_le (Finset.single_le_sum (f:=fun j:Fin k=>|⟪p.2,curveJet γ a b (j.val+1) p.1⟫|) (fun j _=>abs_nonneg _) (Finset.mem_univ i))

/-- Uniform compact derivative spanning: the constant is selected before
the direction and parameter, and may depend only on the actual curve. -/
theorem uniform_normal_jet {d k:ℕ}(hd:0 < d)(hk:0 < k)(γ:ℝ→EVec d){a b:ℝ}
    (hγ:finiteTypeCurve γ a b k):
    ∃c>0,∀t∈Icc a b,∀θ:EVec d,‖θ‖=1 →
      ∃i:Fin k,c ≤ |⟪θ,curveJet γ a b (i.val+1) t⟫| := by
  let S:=Icc a b×ˢ sphere (0:EVec d) 1
  have hS:IsCompact S:=isCompact_Icc.prod (isCompact_sphere _ _)
  have hθ:(sphere (0:EVec d) 1).Nonempty :=by
    let i:Fin d:=⟨0,hd⟩
    refine ⟨EuclideanSpace.basisFun (Fin d) ℝ i,?_⟩
    rw [mem_sphere,dist_zero_right]
    exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
  have hSn:S.Nonempty:=(nonempty_Icc.mpr hγ.1.le).prod hθ
  obtain ⟨p,hp,hmin⟩:=hS.exists_isMinOn hSn (normalJetSum_continuousOn γ hγ)
  let m:=normalJetSum (k:=k) γ a b p
  let c:=m/(2*(k:ℝ))
  have hm:0 < m:=normalJetSum_pos γ hγ p hp
  have hkp:0<(k:ℝ):=by exact_mod_cast hk
  have hc:0 < c:=by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro t ht θ hθ
  have hmem:(t,θ)∈S:=⟨ht,by simpa [mem_sphere,dist_zero_right] using hθ⟩
  have hlow:m≤normalJetSum (k:=k) γ a b (t,θ):=hmin hmem
  by_contra! hh
  have hhigh:normalJetSum (k:=k) γ a b (t,θ)≤(k:ℝ)*c:=by
    unfold normalJetSum
    calc
      _ ≤ ∑i:Fin k,c:=Finset.sum_le_sum fun i _=>(hh i).le
      _ = _ :=by simp [Finset.sum_const,nsmul_eq_mul]
  have he:(k:ℝ)*c=m/2:=by unfold c;field_simp [hkp.ne'] <;> ring
  linarith

end
end R543.Actual
