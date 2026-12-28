module
public import R543.ActualTransverseMeasure
public import R545.ActualRectangularRows

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution InnerProductSpace
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

/-- Every choice is finite. Enlarging the failure union over all possible
previous index choices avoids choosing any normal as a measurable function. -/
def blockFailure {d n:ℕ}(D:EVec d → Fin d → EVec n)
    (i:Fin n) (j:Fin n → Fin d) (s:ℝ):Set (Fin n → EVec d):=
  {x | ∀ l:Fin d,‖gramSchmidt ℝ (fun k=>D (x k) (Function.update j i l k)) i‖ < s}

theorem blockFailure_measurable {d n:ℕ}(D:EVec d → Fin d → EVec n)
    (hD:∀l,Measurable (fun x=>D x l)) (i:Fin n) (j:Fin n → Fin d) (s:ℝ):
    MeasurableSet (blockFailure D i j s):=by
  rw[show blockFailure D i j s=⋂l:Fin d,{x:Fin n → EVec d |
    ‖gramSchmidt ℝ (fun k=>D (x k) (Function.update j i l k)) i‖ < s} from by
      ext x;simp[blockFailure]]
  apply MeasurableSet.iInter
  intro l
  have hh:=gramSchmidt_measurable (fun (x:Fin n → EVec d) k=>D (x k) (Function.update j i l k))
    (fun k=>(hD _).comp (measurable_pi_apply k)) i
  exact measurableSet_lt hh.norm measurable_const

/-- Exact slice failure is in the actual small directional derivative
event. The direction is chosen for fixed other samples only. -/
theorem blockFailure_slice {d n:ℕ}(D:EVec d → Fin d → EVec (n+1))
    (i:Fin (n+1)) (j:Fin (n+1) → Fin d) (s:ℝ) (z:Fin n → EVec d):
    ∃θ:EVec (n+1),‖θ‖=1∧
      ((fun x=>i.insertNth (α:=fun _:Fin (n+1)=>EVec d) x z)⁻¹'blockFailure D i j s)⊆
        {x| ∀l:Fin d, |⟪θ,D x l⟫| < s}:=by
  obtain ⟨θ,hθ,hOr⟩:=unit_normal_to_other (fun k=>D (z k) (j (i.succAbove k)))
  refine ⟨θ,hθ,?_⟩
  intro x hx l
  let f:Fin (n+1) → EVec (n+1):=fun k=>D (i.insertNth (α:=fun _:Fin (n+1)=>EVec d) x z k)
    (Function.update j i l k)
  have hN:∀k,k < i → ⟪θ,f k⟫=0:=by
    intro k hk
    obtain ⟨m,hm⟩:=Fin.exists_succAbove_eq hk.ne
    rw[←hm]
    unfold f
    rw[Fin.insertNth_apply_succAbove,Function.update_of_ne (Fin.succAbove_ne _ _)]
    exact hOr m
  have hh:=gram_residual_normal f i θ hθ hN
  have hf:f i=D x l:=by simp[f]
  rw[hf] at hh
  exact hh.trans_lt (hx l)

theorem blockFailure_mass {d n:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (D:EVec d → Fin d → EVec (n+1)) (hD:∀l,Measurable (fun x=>D x l))
    (i:Fin (n+1)) (j:Fin (n+1) → Fin d) (s:ℝ) (Q:ℝ≥0∞)
    (hsmall:∀θ:EVec (n+1),‖θ‖=1 → μ {x|∀l:Fin d,|⟪θ,D x l⟫| < s} ≤ Q):
    (Measure.pi (fun _:Fin (n+1)=>μ)) (blockFailure D i j s) ≤ Q:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>EVec d) i
  let ν:=Measure.pi (fun _:Fin n=>μ)
  let S:=blockFailure D i j s
  have hS:MeasurableSet S:=blockFailure_measurable D hD i j s
  have hMap:Measure.map e.symm (μ.prod ν)=Measure.pi (fun _:Fin (n+1)=>μ):=
    ((measurePreserving_piFinSuccAbove (fun _:Fin (n+1)=>μ) i).symm e).map_eq
  rw[←hMap,Measure.map_apply e.symm.measurable hS,Measure.prod_apply_symm (e.symm.measurable hS)]
  calc
    _ ≤ ∫⁻_,Q ∂ν:=by
      apply lintegral_mono
      intro z
      obtain ⟨θ,hθ,hsub⟩:=blockFailure_slice D i j s z
      have he:((fun x:EVec d=>(x,z))⁻¹' (e.symm⁻¹'S))=
        (fun x=>i.insertNth (α:=fun _:Fin (n+1)=>EVec d) x z)⁻¹' S:=by
        ext x;simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply]
      change μ ((fun x:EVec d=>(x,z))⁻¹' (e.symm⁻¹'S)) ≤ Q
      rw[he]
      exact (measure_mono hsub).trans (hsmall θ hθ)
    _ = Q:=by simp[ν]

/-- Actual Gram residual at index i depends solely on the columns with
indices ≤ i, as follows from its recursive formula. -/
theorem actual_gram_prefix {n:ℕ}(f g:Fin n → EVec n) (i:Fin n)
    (h:∀k,k ≤ i → f k=g k):gramSchmidt ℝ f i=gramSchmidt ℝ g i:=by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hf:=gramSchmidt_def'' ℝ f i
    have hg:=gramSchmidt_def'' ℝ g i
    have hf':gramSchmidt ℝ f i=f i-∑k∈Finset.Iio i,
      (⟪gramSchmidt ℝ f k,f i⟫/(‖gramSchmidt ℝ f k‖)^2)•gramSchmidt ℝ f k:=
      sub_eq_of_eq_add hf |>.symm
    have hg':gramSchmidt ℝ g i=g i-∑k∈Finset.Iio i,
      (⟪gramSchmidt ℝ g k,g i⟫/(‖gramSchmidt ℝ g k‖)^2)•gramSchmidt ℝ g k:=
      sub_eq_of_eq_add hg |>.symm
    rw[hf',hg',h i le_rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk':k < i:=Finset.mem_Iio.mp hk
    rw[ih k hk' (fun l hl=>h l (hl.trans hk'.le))]

theorem block_no_failure_choose {d n:ℕ}(hd:0 < d) (D:EVec d → Fin d → EVec n)
    (x:Fin n → EVec d) (s:ℝ)
    (h:∀i j,∃l,s ≤ ‖gramSchmidt ℝ (fun k=>D (x k) (Function.update j i l k)) i‖):
    ∃j:Fin n → Fin d,∀i,s ≤ ‖gramSchmidt ℝ (fun k=>D (x k) (j k)) i‖:=by
  have hAux:∀m ≤ n,∃j:Fin n → Fin d,∀i:Fin n,i.val < m → s ≤ ‖gramSchmidt ℝ (fun k=>D (x k) (j k)) i‖:=by
    intro m hm
    induction m with
    | zero => exact ⟨fun _=>⟨0,hd⟩,fun i hi=>False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      obtain ⟨j,hj⟩:=ih (by omega)
      let i:Fin n:=⟨m,by omega⟩
      obtain ⟨l,hl⟩:=h i j
      let j':Fin n → Fin d:=Function.update j i l
      refine ⟨j',fun k hk=>?_⟩
      by_cases hki:k=i
      · subst k;exact hl
      · have hk':k.val < m:=by
          have hne:k.val≠m:=fun hh=>hki (Fin.ext hh)
          omega
        have hEq:gramSchmidt ℝ (fun k=>D (x k) (j' k)) k=
            gramSchmidt ℝ (fun k=>D (x k) (j k)) k:=by
          apply actual_gram_prefix
          intro t ht
          have ht':t≠i:=by
            intro he
            have hh:=Fin.le_iff_val_le_val.mp ht
            rw[he] at hh
            change m≤k.val at hh
            omega
          simp[j',Function.update_of_ne ht']
        rw[hEq]
        exact hj k hk'
  obtain ⟨j,hj⟩:=hAux n le_rfl
  exact ⟨j,fun i=>hj i i.isLt⟩

def derivativeBlockMatrix {d n:ℕ}(D:EVec d → Fin d → EVec n)
    (x:Fin n → EVec d):Matrix (Fin n) (Fin n×Fin d) ℝ:=
  fun i k=>D (x k.1) k.2 i

theorem derivative_selected_det {d n:ℕ}(D:EVec d → Fin d → EVec n)
    (x:Fin n → EVec d) (j:Fin n → Fin d):
    (actualMinor (derivativeBlockMatrix D x) (fun k=>(k,j k))).det=
      LinearMap.det (columnMap (fun k=>D (x k) (j k))).toLinearMap:=by
  rw[←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr
  ext i k
  rw[LinearMap.toMatrix_apply]
  change D (x k) (j k) i =
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr
      (columnMap (fun k=>D (x k) (j k)) (EuclideanSpace.basisFun (Fin n) ℝ k))) i
  rw[columnMap_basis]
  simp

/-- True finite product bad mass for all rectangular samples, with an
explicit dimension-only index-count overhead and no measurable normal choice. -/
theorem actual_rectangular_bad_mass {d n:ℕ}(hd:0 < d) (μ:Measure (EVec d))[IsProbabilityMeasure μ]
    (D:EVec d → Fin d → EVec (n+1)) (hD:∀l,Measurable (fun x=>D x l))
    {s:ℝ}(hs:0 < s) (Q:ℝ≥0∞)
    (hsmall:∀θ:EVec (n+1),‖θ‖=1 → μ {x|∀l:Fin d,|⟪θ,D x l⟫| < s} ≤ Q):
    (Measure.pi (fun _:Fin (n+1)=>μ))
      {x | ∀j:Fin (n+1) → Fin d,
        |(actualMinor (derivativeBlockMatrix D x) (fun k=>(k,j k))).det| < s^(n+1)} ≤ ((n+1)*d^(n+1):ℕ)*Q:=by
  let ν:=Measure.pi (fun _:Fin (n+1)=>μ)
  have hsub:{x | ∀j:Fin (n+1) → Fin d,
        |(actualMinor (derivativeBlockMatrix D x) (fun k=>(k,j k))).det| < s^(n+1)}⊆
      ⋃i:Fin (n+1),⋃j:Fin (n+1) → Fin d,blockFailure D i j s:=by
    intro x hx
    by_contra hh
    have h:∀i j,∃l,s ≤ ‖gramSchmidt ℝ (fun k=>D (x k) (Function.update j i l k)) i‖:=by
      intro i j
      by_contra! hj
      exact hh (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hj⟩⟩)
    obtain ⟨j,hj⟩:=block_no_failure_choose hd D x s h
    have hdet:=columnMap_det_lower (fun k=>D (x k) (j k)) hs hj
    rw[←derivative_selected_det] at hdet
    exact not_lt_of_ge hdet (hx j)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw[tsum_fintype]
  calc
    _ ≤ ∑i:Fin (n+1),∑j:Fin (n+1) → Fin d,Q:=by
      apply Finset.sum_le_sum
      intro i _
      refine (measure_iUnion_le _).trans ?_
      rw[tsum_fintype]
      exact Finset.sum_le_sum fun j _=>blockFailure_mass μ D hD i j s Q hsmall
    _ = _:=by simp[Finset.sum_const,nsmul_eq_mul,Fintype.card_fun,mul_assoc]

end
end R545.Actual
