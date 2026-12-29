module
public import R532.ActualRWBranchLocalLinear

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory BoundedContinuousFunction
open scoped Classical Topology ENNReal NNReal BigOperators BoundedContinuousFunction
noncomputable section

abbrev RWBranchUnit:=Icc (0:ℝ) 1

instance : CompactSpace RWBranchUnit:=isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact RWBranchUnit)

abbrev RWBranchMap:=RWBranchUnit→ᵇℝ

def rwBranchClamped (g:RWBranchMap):ℝ→ℝ:=fun x=>g (projIcc 0 1 (by norm_num) x)

theorem rwBranchClamped_inside (g:RWBranchMap) {x:ℝ}(hx:x∈RWBranchUnit):
    rwBranchClamped g x=g ⟨x,hx⟩:=by
  unfold rwBranchClamped
  rw [projIcc_of_mem _ hx]

theorem rwBranchClamped_lip (g:RWBranchMap) (hg:LipschitzWith 2 g):
    LipschitzWith 2 (rwBranchClamped g):=by
  change LipschitzWith 2 ((g:RWBranchUnit→ℝ) ∘ projIcc 0 1 (by norm_num))
  simpa only [mul_one] using hg.comp (LipschitzWith.projIcc (by norm_num:(0:ℝ) ≤ 1))

def rwBranchMapOf (f:ℝ→ℝ) (hf:Continuous f):RWBranchMap:=
  BoundedContinuousFunction.mkOfCompact ⟨fun x=>f x.val,hf.comp continuous_subtype_val⟩

theorem rwBranchMapOf_clamped (f:ℝ→ℝ) (hf:Continuous f) {x:ℝ}(hx:x∈RWBranchUnit):
    rwBranchClamped (rwBranchMapOf f hf) x=f x:=by
  rw [rwBranchClamped_inside _ hx];rfl

theorem rwBranchClamped_dist (g h:RWBranchMap) (x:ℝ):
    |rwBranchClamped g x-rwBranchClamped h x| ≤ dist g h:=by
  unfold rwBranchClamped
  rw [←Real.dist_eq]
  exact dist_coe_le_dist _

def rwBranchClass (t E:ℝ):Set RWBranchMap:=
  {g | LipschitzWith 2 g ∧ rwBranchClamped g 0=0 ∧
    (∀ x∈RWBranchUnit,t*x-E ≤ rwBranchClamped g x)∧rwBranchClamped g 1 ≤ t+E}

theorem rwBranchClamped_cont_eval (x:ℝ):Continuous (fun g:RWBranchMap=>rwBranchClamped g x):=
  (BoundedContinuousFunction.lipschitz_eval_const (projIcc (0:ℝ) 1 (by norm_num) x)).continuous

theorem rwBranchClass_closed (t E:ℝ):IsClosed (rwBranchClass t E):=by
  have hL:IsClosed {g:RWBranchMap | LipschitzWith 2 g}:=
    show IsClosed ((fun g:RWBranchMap=>(g:RWBranchUnit→ℝ)) ⁻¹' {h:RWBranchUnit→ℝ|LipschitzWith 2 h}) from
      (isClosed_setOfPred_lipschitzWith 2).preimage BoundedContinuousFunction.continuous_coe
  have h0:IsClosed {g:RWBranchMap | rwBranchClamped g 0=0}:=
    isClosed_eq (rwBranchClamped_cont_eval 0) continuous_const
  have hLo:IsClosed {g:RWBranchMap | ∀x∈RWBranchUnit,t*x-E ≤ rwBranchClamped g x}:=by
    simp only [Set.setOf_forall]
    exact isClosed_iInter (fun x=>isClosed_iInter (fun _=>isClosed_le continuous_const (rwBranchClamped_cont_eval x)))
  have hHi:IsClosed {g:RWBranchMap | rwBranchClamped g 1 ≤ t+E}:=
    isClosed_le (rwBranchClamped_cont_eval 1) continuous_const
  change IsClosed ({g:RWBranchMap | LipschitzWith 2 g}∩
    ({g:RWBranchMap | rwBranchClamped g 0=0}∩
    ({g:RWBranchMap | ∀x∈RWBranchUnit,t*x-E ≤ rwBranchClamped g x}∩
    {g:RWBranchMap | rwBranchClamped g 1 ≤ t+E})))
  exact hL.inter (h0.inter (hLo.inter hHi))

theorem rwBranchClass_compact (t E:ℝ):IsCompact (rwBranchClass t E):=by
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc (-2:ℝ) 2) isCompact_Icc _ (rwBranchClass_closed t E)
  · intro g x hg
    have hgL:LipschitzWith 2 g:=hg.1
    have hg0:rwBranchClamped g 0=0:=hg.2.1
    have hL:=hgL.dist_le_mul x (projIcc 0 1 (by norm_num) 0)
    have hX:dist x (projIcc 0 1 (by norm_num) 0) ≤ 1:=by
      rw [Subtype.dist_eq,Real.dist_eq,coe_projIcc]
      simp
      rw [abs_of_nonneg x.property.1]
      exact x.property.2
    change dist (g x) (rwBranchClamped g 0) ≤ _ at hL
    rw [hg0,Real.dist_eq,sub_zero] at hL
    have hBound : |g x| ≤ 2 := hL.trans (by
      change 2*dist x (projIcc 0 1 (by norm_num) 0) ≤ 2
      exact (mul_le_mul_of_nonneg_left hX (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
    exact abs_le.mp hBound
  · exact (LipschitzWith.uniformEquicontinuous
      (fun g:rwBranchClass t E=>g.val) 2 (fun g=>g.property.1)).equicontinuous

theorem rwBranchClass_mem_of (f:ℝ→ℝ) (hf:LipschitzWith 2 f)
    {t E:ℝ}(h0:f 0=0) (hlo:∀x∈RWBranchUnit,t*x-E ≤ f x) (hhi:f 1 ≤ t+E):
    rwBranchMapOf f hf.continuous∈rwBranchClass t E:=by
  refine ⟨?_,?_,?_,?_⟩
  · change LipschitzWith 2 (f ∘ (Subtype.val:RWBranchUnit→ℝ))
    simpa only [mul_one] using hf.comp (LipschitzWith.subtypeVal RWBranchUnit)
  · rwa [rwBranchMapOf_clamped _ _ (by norm_num : (0:ℝ)∈RWBranchUnit)]
  · intro x hx
    rw [rwBranchMapOf_clamped _ _ hx]
    exact hlo x hx
  · rwa [rwBranchMapOf_clamped _ _ (by norm_num : (1:ℝ)∈RWBranchUnit)]

end
end R532
