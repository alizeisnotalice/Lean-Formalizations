module
public import R529.GridApproximation

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {n:ℕ}

def defaultStep (n:ℕ):StepDensity n where
  count:=1
  side:=1
  radius:=(n:ℝ)+1
  corner:=fun _ _=>0
  weight:=fun _=>1
  side_pos:=by norm_num
  radius_pos:=by positivity
  radius_ge:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  weight_nonneg:=fun _=>zero_le_one
  weight_sum:=by simp
  cell_disj:=fun i j h=>False.elim (h (Subsingleton.elim _ _))
  contained:=by
    intro i x hx
    have H:=PiLp.norm_sq_eq_of_L2 (fun _:Fin n=>ℝ) (WithLp.toLp 2 x:Space n)
    have h:(∑j:Fin n,‖x j‖^2)≤n:=by
      calc
        _≤∑j:Fin n,(1:ℝ):=by
          apply sum_le_sum
          intro j hj
          have H:=hx j (Set.mem_univ _)
          have H':0<x j∧x j≤1:=by simpa using H
          rw [Real.norm_eq_abs,abs_of_nonneg H'.1.le]
          nlinarith [H'.1,H'.2]
        _=_:=by simp
    change ‖(WithLp.toLp 2 x:Space n)‖^2=∑j:Fin n,‖x j‖^2 at H
    nlinarith [H,h,norm_nonneg (WithLp.toLp 2 x:Space n),Nat.cast_nonneg (α:=ℝ) n]
  corner_bounds:=fun _ _=>⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩

lemma expandingCube_norm (k:ℕ){x:Coord n}(hx:x∈expandingCube n k):
    ‖(WithLp.toLp 2 x:Space n)‖≤((n:ℝ)+1)*expandingSide k:=by
  have H:=PiLp.norm_sq_eq_of_L2 (fun _:Fin n=>ℝ) (WithLp.toLp 2 x:Space n)
  change ‖(WithLp.toLp 2 x:Space n)‖^2=∑j:Fin n,‖x j‖^2 at H
  have h:(∑j:Fin n,‖x j‖^2)≤(n:ℝ)*(k+1)^2:=by
    calc
      _≤∑j:Fin n,((k+1:ℝ)^2):=by
        apply sum_le_sum
        intro j hj
        have hj':= (expandingCube_mem x k).mp hx j
        have hb:|x j|≤(k+1:ℝ):=abs_le.mpr ⟨hj'.1.le,hj'.2⟩
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      _=_:=by simp [nsmul_eq_mul]
  have h₂:(n:ℝ)*(k+1)^2≤(((n:ℝ)+1)*expandingSide k)^2:=by
    unfold expandingSide
    nlinarith [mul_nonneg (sq_nonneg (k+1:ℝ)) (show 0≤(n:ℝ)^2+n from by positivity)]
  have hh:‖(WithLp.toLp 2 x:Space n)‖^2≤(((n:ℝ)+1)*expandingSide k)^2:=H.trans_le (h.trans h₂)
  exact (sq_le_sq₀ (norm_nonneg _) (by unfold expandingSide;positivity)).mp hh

def actualNormalizedGrid (r:Coord n→ℝ)(hr:Integrable r volume)(hn:∀x,0≤r x)(k N:ℕ)
    (hm:0<∫x in expandingCube n k,r x):StepDensity n where
  count:=Fintype.card (TensorBits n N)
  side:=expandingSide k*dyadicLength N
  radius:=((n:ℝ)+1)*expandingSide k
  corner:=fun i=>gridCorner (expandingCorner n k) (expandingSide k) ((Fintype.equivFin (TensorBits n N)).symm i)
  weight:=fun i=>(∫x in gridCell (expandingCorner n k) (expandingSide k) ((Fintype.equivFin (TensorBits n N)).symm i),r x)/(∫x in expandingCube n k,r x)
  side_pos:=mul_pos (by unfold expandingSide;positivity) (dyadicLength_pos N)
  radius_pos:=by unfold expandingSide;positivity
  radius_ge:=by
    have h:dyadicLength N≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _≤expandingSide k*1:=mul_le_mul_of_nonneg_left h (by unfold expandingSide;positivity)
      _≤_:=by rw [mul_one,mul_comm ((n:ℝ)+1)];exact le_mul_of_one_le_right (by unfold expandingSide;positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  weight_nonneg:=fun i=>div_nonneg (integral_nonneg hn) hm.le
  weight_sum:=by
    rw [←sum_div,← Equiv.sum_comp (Fintype.equivFin (TensorBits n N)) (fun i:Fin (Fintype.card (TensorBits n N))=>
      ∫x in gridCell (expandingCorner n k) (expandingSide k) ((Fintype.equivFin (TensorBits n N)).symm i),r x)]
    simp only [Equiv.symm_apply_apply]
    rw [←gridCell_integral_sum (expandingCorner n k) (show 0<expandingSide k by unfold expandingSide;positivity) hr.integrableOn]
    exact div_self hm.ne'
  cell_disj:=by
    intro i j hij
    exact gridCell_pairwise _ (show 0<expandingSide k by unfold expandingSide;positivity) (fun h=>hij ((Fintype.equivFin _).symm.injective h))
  contained:=by
    intro i x hx
    apply expandingCube_norm k
    exact gridCell_subset _ (show 0<expandingSide k by unfold expandingSide;positivity) _ hx
  corner_bounds:=by
    intro i j
    let b:TensorBits n N:=(Fintype.equivFin (TensorBits n N)).symm i
    have H:=gridCell_corner_mem (expandingCorner n k) (show 0<expandingSide k by unfold expandingSide;positivity) b
    have H':=dyadicLeft_bounds (b j)
    change -(((n:ℝ)+1)*expandingSide k)≤gridCorner (expandingCorner n k) (expandingSide k) b j ∧
      gridCorner (expandingCorner n k) (expandingSide k) b j+expandingSide k*dyadicLength N≤((n:ℝ)+1)*expandingSide k
    constructor
    · have HH:=H.1 j
      dsimp [expandingCorner,expandingSide] at HH ⊢
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]
    · unfold gridCorner expandingCorner expandingSide
      have h:=mul_le_mul_of_nonneg_left H'.2 (show 0≤2*(k+1:ℝ) by positivity)
      nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) k]

lemma actualNormalizedGrid_value (r:Coord n→ℝ)(hr:Integrable r volume)(hn:∀x,0≤r x)(k N:ℕ)
    (hm:0<∫x in expandingCube n k,r x)(x:Coord n):
    (∫y in expandingCube n k,r y)*(actualNormalizedGrid r hr hn k N hm).value x=
      gridStep (expandingCorner n k) (expandingSide k) r N x:=by
  let P:=actualNormalizedGrid r hr hn k N hm
  let a:=expandingCorner n k
  let s:=expandingSide k
  have hs:0<s:=by unfold s expandingSide;positivity
  by_cases hx:x∈expandingCube n k
  · have hx':x∈⋃b:TensorBits n N,gridCell a s b:=gridCell_cover a hs |>.symm ▸ hx
    obtain ⟨b,hb⟩:=mem_iUnion.mp hx'
    let i:Fin P.count:=(Fintype.equivFin (TensorBits n N)) b
    have hi:x∈cubeRect (P.corner i) P.side:=by simpa [P,actualNormalizedGrid,i,a,s,gridCell] using hb
    rw [P.value_eq_cell i hi,gridStep_eq_gridMean a hs r b hb]
    simp only [P,actualNormalizedGrid,i,Equiv.symm_apply_apply]
    unfold gridMean a s
    field_simp [hm.ne',hs.ne',(dyadicLength_pos N).ne']
  · have H:∀i:Fin P.count,x∉cubeRect (P.corner i) P.side:=by
      intro i hi
      apply hx
      exact gridCell_subset a hs _ hi
    rw [P.value_eq_zero_off H,mul_zero,gridStep_zero_off a hs r N hx]

theorem actual_residual_step (hn:0<n)(r:Coord n→ℝ)(hr:Integrable r volume)(hrn:∀x,0≤r x):
    ∃(P:StepDensity n)(a:ℝ),0≤a∧a≤∫x,r x∧
      (∫x,max (r x-a*P.value x) 0)≤((2:ℝ)^n)⁻¹*(∫x,r x):=by
  let m:=∫x,r x
  have hm:0≤m:=integral_nonneg hrn
  by_cases hzero:m=0
  · refine ⟨defaultStep n,0,le_rfl,hm,?_⟩
    simp_rw [zero_mul,sub_zero,max_eq_left (hrn _)]
    change m≤((2:ℝ)^n)⁻¹*m
    rw [hzero,mul_zero]
  · have hmp:0<m:=lt_of_le_of_ne hm (Ne.symm hzero)
    let ε:=((2:ℝ)^n)⁻¹*m
    have hε:0<ε:=by dsimp [ε];positivity
    obtain ⟨k,N,herr⟩:=actual_grid_L1_approximation hr hε
    let a:=∫x in expandingCube n k,r x
    let P:=gridStep (expandingCorner n k) (expandingSide k) r N
    have hs:0<expandingSide k:=by unfold expandingSide;positivity
    have hI:Integrable P volume:=gridStep_integrable _ hs _ _
    have he:(∫x,P x)=a:=gridStep_integral _ hs hr.integrableOn _
    have hA:|m-a|≤ε:=by
      rw [←he,←integral_sub hr hI]
      exact abs_integral_le_integral_abs.trans herr
    have hε':ε≤m/2:=by
      have H:2≤(2:ℝ)^n:=by simpa using pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hn
      dsimp [ε]
      rw [←div_eq_inv_mul]
      exact div_le_div_of_nonneg_left hm (by norm_num) H
    have ha:0<a:=by linarith [(abs_le.mp hA).2,hε']
    have hma:a≤m:=setIntegral_le_integral hr (Eventually.of_forall hrn)
    let D:=actualNormalizedGrid r hr hrn k N ha
    refine ⟨D,a,ha.le,hma,?_⟩
    have he':∀x,a*D.value x=P x:=actualNormalizedGrid_value r hr hrn k N ha
    simp_rw [he']
    have hmax:Integrable (fun x=>max (r x-P x) 0) volume:=by
      apply Integrable.mono' (hr.sub hI).abs (((hr.sub hI).aemeasurable.max aemeasurable_const).aestronglyMeasurable)
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact (integral_mono hmax ((hr.sub hI).abs) (fun x=>max_le (le_abs_self _) (abs_nonneg _))).trans herr

end
end R529
