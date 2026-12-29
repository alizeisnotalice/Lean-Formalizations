module
public import R532.ActualRWBranchUniform

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchScaleProfile (f:ℝ→ℝ) (m:ℝ) (hm:0 < m) (x:ℝ):ℝ :=
  f (projIcc 0 m hm.le (m*x)).val/m

theorem rwBranchScaleProfile_inside {f:ℝ→ℝ}{m:ℝ}(hm:0 < m){x:ℝ}
    (hx:x∈Icc (0:ℝ) 1):
    rwBranchScaleProfile f m hm x=f (m*x)/m:=by
  unfold rwBranchScaleProfile
  rw [projIcc_of_mem _ ⟨mul_nonneg hm.le hx.1, by nlinarith only [mul_le_mul_of_nonneg_left hx.2 hm.le]⟩]

theorem rwBranchScaleProfile_lip {f:ℝ→ℝ}{m:ℝ}(hm:0 < m)
    (hf:LipschitzOnWith 2 f (Icc (0:ℝ) m)):
    LipschitzWith 2 (rwBranchScaleProfile f m hm):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  let a:=projIcc (0:ℝ) m hm.le (m*x)
  let b:=projIcc (0:ℝ) m hm.le (m*y)
  have hA:=hf.dist_le_mul a.val a.property b.val b.property
  have hP:dist a b ≤ dist (m*x) (m*y):=by
    simpa only [NNReal.coe_one,one_mul] using (LipschitzWith.projIcc hm.le).dist_le_mul (m*x) (m*y)
  rw [Subtype.dist_eq] at hP
  have hD:|f a.val-f b.val| ≤ 2*(m*|x-y|):=by
    rw [Real.dist_eq,Real.dist_eq] at hA
    rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hm] at hP
    exact hA.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
  change dist (f a.val/m) (f b.val/m) ≤ 2*dist x y
  rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos hm]
  apply (div_le_iff₀ hm).2
  exact hD.trans_eq (by ring)

def rwBranchGoodOn (f:ℝ→ℝ) (s u e m:ℝ) (p:ℝ×ℝ):Prop :=
  p.1 < p.2 ∧ p.1∈Icc 0 m ∧ p.2∈Icc 0 m ∧
    s ≤ rwBranchSlope f p.1 p.2 ∧ rwBranchSlope f p.1 p.2 ≤ u ∧
    (rwBranchLinear f e p.1 p.2 ∨ rwBranchTent f s u e p.1 p.2)

theorem rwBranchGood_scale {f:ℝ→ℝ}{s u e m:ℝ}(hm:0 < m){p:ℝ×ℝ}
    (hp:rwBranchGood (rwBranchScaleProfile f m hm) s u e p):
    rwBranchGoodOn f s u e m (m*p.1,m*p.2):=by
  let g:=rwBranchScaleProfile f m hm
  have hP1:p.1∈Icc (0:ℝ) 1:=hp.2.1
  have hP2:p.2∈Icc (0:ℝ) 1:=hp.2.2.1
  have hEq:rwBranchSlope g p.1 p.2=rwBranchSlope f (m*p.1) (m*p.2):=by
    unfold g rwBranchSlope
    rw [rwBranchScaleProfile_inside hm hP1,rwBranchScaleProfile_inside hm hP2]
    field_simp [hm.ne',sub_ne_zero.mpr hp.1.ne',
      sub_ne_zero.mpr (mul_lt_mul_of_pos_left hp.1 hm).ne']
    <;> ring
  have hLen:m*(p.2-p.1)=m*p.2-m*p.1:=by ring
  have h0:∀ x∈Icc (m*p.1) (m*p.2),x/m∈Icc p.1 p.2:=by
    intro x hx
    exact ⟨(le_div_iff₀ hm).2 (by linarith [hx.1]),(div_le_iff₀ hm).2 (by linarith [hx.2])⟩
  have hVals:∀x∈Icc (m*p.1) (m*p.2),g (x/m)=f x/m:=by
    intro x hx
    have h':x/m∈Icc (0:ℝ) 1:=⟨hP1.1.trans (h0 x hx).1,(h0 x hx).2.trans hP2.2⟩
    unfold g
    rw [rwBranchScaleProfile_inside hm h',show m*(x/m)=x by field_simp]
  refine ⟨mul_lt_mul_of_pos_left hp.1 hm,⟨mul_nonneg hm.le hP1.1,by nlinarith only [mul_le_mul_of_nonneg_left hP1.2 hm.le]⟩,
    ⟨mul_nonneg hm.le hP2.1,by nlinarith only [mul_le_mul_of_nonneg_left hP2.2 hm.le]⟩,
    hEq ▸ hp.2.2.2.1,hEq ▸ hp.2.2.2.2.1,?_⟩
  have hF1:g p.1=f (m*p.1)/m:=rwBranchScaleProfile_inside hm hP1
  have hF2:g p.2=f (m*p.2)/m:=rwBranchScaleProfile_inside hm hP2
  rcases hp.2.2.2.2.2 with hL|hT
  · left
    intro x hx
    have H:=hL (x/m) (h0 x hx)
    change |g (x/m)-g p.1-rwBranchSlope g p.1 p.2*(x/m-p.1)| ≤ _ at H
    rw [hVals x hx,hF1,hEq] at H
    have HH:=mul_le_mul_of_nonneg_left H hm.le
    have HH' : |m*(f x/m - f (m*p.1)/m - rwBranchSlope f (m*p.1) (m*p.2)*(x/m-p.1))| ≤ m*(e*(p.2-p.1)) := by rw [abs_mul,abs_of_pos hm];exact HH
    change |f x-f (m*p.1)-rwBranchSlope f (m*p.1) (m*p.2)*(x-m*p.1)| ≤ e*(m*p.2-m*p.1)
    convert HH' using 1
    · congr 1;field_simp [hm.ne'] <;> ring
    · ring
  · right
    constructor
    · intro x hx
      have H:=hT.1 (x/m) (h0 x hx)
      change g p.1+rwBranchSlope g p.1 p.2*(x/m-p.1)-e*(p.2-p.1) ≤ g (x/m) at H
      rw [hF1,hEq,hVals x hx] at H
      have HH:=mul_le_mul_of_nonneg_left H hm.le
      convert HH using 1 <;> field_simp [hm.ne'] <;> ring
    · intro x hx
      have H:=hT.2 (x/m) (h0 x hx)
      change min (g p.1+u*(x/m-p.1)) (g p.2-s*(p.2-x/m))-e*(p.2-p.1) ≤ g (x/m) at H
      rw [hF1,hF2,hVals x hx] at H
      have HH:=mul_le_mul_of_nonneg_left H hm.le
      rw [mul_sub,mul_min_of_nonneg _ _ hm.le] at HH
      convert HH using 1
      · congr 1
        · congr 1 <;> field_simp [hm.ne'] <;> ring
        · ring
      · field_simp [hm.ne']

/-- Actual original real-scale formulation of Ren–Wang Prop. 6.4,
for normalized branching profiles f(0)=0 (the exact application). -/
theorem rw_actual_prop64 {s t u ε:ℝ}
    (hs:0 < s) (hst:s < t) (htu:t < u) (hu:u ≤ 2) (hε:0 < ε):
    ∃τ:ℝ,0 < τ ∧ ∀ m:ℝ, 0 < m → ∀ f:ℝ→ℝ,LipschitzOnWith 2 f (Icc 0 m)→f 0=0→
      (∀x∈Icc 0 m,t*x-ε^2*m ≤ f x)→f m ≤ (t+ε^2)*m→
      ∃F:Finset (ℝ×ℝ),
        (∀p∈F,rwBranchGoodOn f s u ε m p∧τ*m ≤ p.2-p.1)∧
        (↑F:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
        volume (Icc (0:ℝ) m\⋃p∈F,Icc p.1 p.2) ≤
          ENNReal.ofReal ((2/(t-s)+4/(u-t)+2)*ε^2*m):=by
  obtain ⟨τ,hτ,hU⟩:=rwBranch_partition_uniform hs hst htu hu hε
  refine ⟨τ,hτ,?_⟩
  intro m hm f hf h0 hlo hhi
  let g:=rwBranchScaleProfile f m hm
  have hg0:g 0=0:=by unfold g;rw [rwBranchScaleProfile_inside hm (by norm_num),mul_zero,h0,zero_div]
  have hglo:∀x∈Icc (0:ℝ) 1,t*x-ε^2 ≤ g x:=by
    intro x hx
    unfold g
    rw [rwBranchScaleProfile_inside hm hx]
    apply (le_div_iff₀ hm).2
    have H:=hlo (m*x) ⟨mul_nonneg hm.le hx.1,by nlinarith only [mul_le_mul_of_nonneg_left hx.2 hm.le]⟩
    nlinarith only [H]
  have hghi:g 1 ≤ t+ε^2:=by
    unfold g
    rw [rwBranchScaleProfile_inside hm (by norm_num),mul_one]
    exact (div_le_iff₀ hm).2 hhi
  obtain ⟨F,hF,hDisj,hCov⟩:=hU g (rwBranchScaleProfile_lip hm hf) hg0 hglo hghi
  let Q:ℝ×ℝ→ℝ×ℝ:=fun p=>(m*p.1,m*p.2)
  let F':Finset (ℝ×ℝ):=F.image Q
  refine ⟨F',?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have H:=rwBranchGood_scale hm (hF q hq).1
    refine ⟨H,?_⟩
    change τ*m ≤ m*q.2-m*q.1
    nlinarith only [mul_le_mul_of_nonneg_left (hF q hq).2 hm.le]
  · intro p hp q hq hn
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
    have H:=hDisj ha hb (fun h=>hn (congrArg Q h))
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x∈Ioo (m*a.1) (m*a.2) at hx
    change x∈Ioo (m*b.1) (m*b.2) at hy
    change Disjoint (Ioo a.1 a.2) (Ioo b.1 b.2) at H
    have Hx:x/m∈Ioo a.1 a.2:=⟨(lt_div_iff₀ hm).2 (by linarith [hx.1]),(div_lt_iff₀ hm).2 (by linarith [hx.2])⟩
    have Hy:x/m∈Ioo b.1 b.2:=⟨(lt_div_iff₀ hm).2 (by linarith [hy.1]),(div_lt_iff₀ hm).2 (by linarith [hy.2])⟩
    exact Set.disjoint_left.mp H Hx Hy
  have hEq:Icc (0:ℝ) m\⋃p∈F',Icc p.1 p.2=
      (fun x:ℝ=>m⁻¹*x) ⁻¹' (Icc (0:ℝ) 1\⋃p∈F,Icc p.1 p.2):=by
    ext x
    have H0:x∈Icc (0:ℝ) m↔m⁻¹*x∈Icc (0:ℝ) 1:=by
      rw [←div_eq_inv_mul]
      constructor
      · intro hx
        exact ⟨div_nonneg hx.1 hm.le,(div_le_iff₀ hm).2 (by simpa using hx.2)⟩
      · intro hx
        exact ⟨(le_div_iff₀ hm).1 hx.1 |>.trans' (by simp),(div_le_iff₀ hm).1 hx.2 |>.trans (by simp)⟩
    have H1:x∈⋃p∈F',Icc p.1 p.2↔m⁻¹*x∈⋃p∈F,Icc p.1 p.2:=by
      rw [←div_eq_inv_mul]
      constructor
      · intro hx
        obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
        exact Set.mem_iUnion₂.mpr ⟨q,hq,(le_div_iff₀ hm).2 (by simpa [Q,mul_comm] using hxp.1),
          (div_le_iff₀ hm).2 (by simpa [Q,mul_comm] using hxp.2)⟩
      · intro hx
        obtain ⟨q,hq,hxp⟩:=Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion₂.mpr ⟨Q q,Finset.mem_image.mpr ⟨q,hq,rfl⟩,
          by simpa [Q,mul_comm] using (le_div_iff₀ hm).1 hxp.1,
          by simpa [Q,mul_comm] using (div_le_iff₀ hm).1 hxp.2⟩
    exact and_congr H0 (not_congr H1)
  rw [hEq,Real.volume_preimage_mul_left (inv_ne_zero hm.ne'),inv_inv,abs_of_pos hm]
  refine le_trans (show ENNReal.ofReal m*volume (Icc (0:ℝ) 1\⋃p∈F,Icc p.1 p.2) ≤ ENNReal.ofReal m*ENNReal.ofReal ((2/(t-s)+4/(u-t)+2)*ε^2) by gcongr) ?_
  rw [←ENNReal.ofReal_mul hm.le]
  <;> apply ENNReal.ofReal_le_ofReal <;> ring_nf <;> exact le_rfl

end
end R532
