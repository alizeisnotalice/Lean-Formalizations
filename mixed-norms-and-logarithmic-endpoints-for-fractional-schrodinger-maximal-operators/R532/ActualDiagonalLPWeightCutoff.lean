module
public import R532.ActualDiagonalLPWeight
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators Topology
noncomputable section

def diagonalWeightedCutoff (χ:ℝ→ℂ)(a b r:ℝ):ℝ→ℂ:=fun x=>χ x*diagonalWeight a b r x

theorem diagonalWeightedCutoff_support (χ:ℝ→ℂ)(hSupp:FractionalAnnularSupport χ)(a b r:ℝ):
    FractionalAnnularSupport (diagonalWeightedCutoff χ a b r):=by
  intro x hx
  simp[diagonalWeightedCutoff,hSupp x hx]

theorem diagonalWeightedCutoff_smooth (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ){a:ℝ}(ha:0<a)(b r:ℝ):
    ContDiff ℝ ∞ (diagonalWeightedCutoff χ a b r):=hs.mul (diagonalWeight_smooth ha b r)

theorem diagonalWeightedCutoff_jet_bound (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ)
    {b:ℝ}(hb:0<b)(r:ℝ):
    ∃D≥0,∀a∈Ioc (0:ℝ) 1,∀x,∀k≤2,‖iteratedDeriv k (diagonalWeightedCutoff χ a b r) x‖≤D:=by
  obtain ⟨C,hC,hCj⟩:=diagonalWeight_uniform_jet hb r
  have H (j:Fin 3):∃A:ℝ,0≤A∧∀x∈Icc (-2:ℝ) 2,‖iteratedDeriv j.val χ x‖≤A:=by
    obtain ⟨A,hA⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-2:ℝ) 2)
      ((hs.continuous_iteratedDeriv j.val (by simp)).continuousOn)
    exact ⟨max 0 A,le_max_left _ _,fun x hx=>(hA x hx).trans (le_max_right _ _)⟩
  choose A hA hAc using H
  let B:ℝ:=∑j:Fin 3,A j
  have hB:0≤B:=Finset.sum_nonneg fun j _=>hA j
  let D:=6*B*C
  refine ⟨D,by dsimp[D];positivity,?_⟩
  intro a ha x k hk
  by_cases hx:1/2≤|x|∧|x|≤2
  · have hxI:x∈Icc (-2:ℝ) 2:=abs_le.mp hx.2
    have hχ (j:ℕ)(hj:j≤2):‖iteratedDeriv j χ x‖≤B:=
      (hAc ⟨j,by omega⟩ x hxI).trans (Finset.single_le_sum (fun i _=>hA i) (Finset.mem_univ (⟨j,by omega⟩:Fin 3)))
    change ‖iteratedDeriv k (χ*diagonalWeight a b r) x‖≤D
    rw[iteratedDeriv_mul (hs.of_le (by simp)).contDiffAt ((diagonalWeight_smooth ha.1 b r).of_le (by simp)).contDiffAt]
    apply (norm_sum_le _ _).trans
    calc
      _≤∑i∈Finset.range (k+1),2*B*C:=by
        apply Finset.sum_le_sum
        intro i hi
        have hik:i≤k:=by have H:=Finset.mem_range.mp hi;omega
        have hi2:i≤2:=hik.trans hk
        have hChoose:k.choose i≤2:=by interval_cases k <;> interval_cases i <;> decide
        have hChoose':‖(k.choose i:ℂ)‖≤2:=by rw[Complex.norm_natCast];exact_mod_cast hChoose
        simp only[norm_mul]
        exact mul_le_mul (mul_le_mul hChoose' (hχ i hi2) (norm_nonneg _) (by norm_num))
          (hCj a ha x hx.1 hx.2 (k-i) (by omega)) (norm_nonneg _) (by positivity)
      _≤D:=by
        simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have hK:(k:ℝ)+1≤3:=by exact_mod_cast (show k+1≤3 by omega)
        dsimp[D]
        push_cast
        nlinarith only[mul_le_mul_of_nonneg_right hK (show 0≤2*B*C by positivity)]
  · have hClosed:IsClosed {y:ℝ|1/2≤|y|∧|y|≤2}:=
      (isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const)
    have he:diagonalWeightedCutoff χ a b r=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [hClosed.isOpen_compl.mem_nhds (show x∉{y:ℝ|1/2≤|y|∧|y|≤2} from hx)] with y hy
      exact diagonalWeightedCutoff_support χ hSupp a b r y hy
    rw[he.iteratedDeriv_eq k]
    simp
    dsimp[D]
    positivity

theorem diagonalWeightedCutoff_kernel_bound (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ)
    {b:ℝ}(hb:0<b)(r:ℝ):
    ∃D≥0,∃L≥0,∀a∈Ioc (0:ℝ) 1,
      (∀x,‖diagonalWeightedCutoff χ a b r x‖≤D)∧(∫x,‖𝓕⁻ (diagonalWeightedCutoff χ a b r) x‖)≤L:=by
  obtain ⟨D,hD,hJ⟩:=diagonalWeightedCutoff_jet_bound χ hs hSupp hb r
  refine ⟨D,hD,(4*D+4*D/(2*Real.pi)^2)*Real.pi,by positivity,?_⟩
  intro a ha
  have h0:∀x,‖diagonalWeightedCutoff χ a b r x‖≤D:=fun x=>by simpa only[iteratedDeriv_zero] using hJ a ha x 0 (by omega)
  exact ⟨h0,diagonal_cutoff_uniform_L1 _ (diagonalWeightedCutoff_smooth χ hs ha.1 b r) D hD
    (fun x hx=>diagonalWeightedCutoff_support χ hSupp a b r x (fun H=>hx (abs_le.mp H.2)))
    h0 (fun x=>hJ a ha x 2 le_rfl)⟩
end
end R532
