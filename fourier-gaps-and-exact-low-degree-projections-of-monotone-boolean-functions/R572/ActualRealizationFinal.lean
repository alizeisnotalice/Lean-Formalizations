module
public import R572.ActualIntegerCorrection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem realizeRadius_rpow {n d:ℕ} (hn:0<n) {J:ℝ} (hJ:0<J) :
    realizeRadius n d J=(realizeScale n J)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)) := by
  let s:=realizeScale n J
  have hs:0<s:=by unfold s realizeScale;positivity
  unfold realizeRadius
  change s*Real.sqrt s/(3:ℝ)^d=s^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ))
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3),Real.rpow_natCast,Real.sqrt_eq_rpow]
  have hPow:s*s^(1/2:ℝ)=s^(3/2:ℝ) := by
    calc
      _=s^(1:ℝ)*s^(1/2:ℝ):=by rw [Real.rpow_one]
      _=s^(1+1/2:ℝ):=(Real.rpow_add hs _ _).symm
      _=_:=by norm_num
  rw [hPow]
  ring

theorem actual_theorem_realize :
    (∃ c C:ℝ,0<c ∧ 0<C ∧ ∃ N:ℕ,∀ n≥N,∀ d:ℕ,2≤d →
      ∀ b∈Icc (1/3:ℝ) (2/3),∀ J:ℝ,0<J → feasible C n d J →
      ∀ Q:Cube n→ℝ,degreeLE d Q →
      cubeL2 (fun x=>Q x-affine b (J/n) x)≤c*(J/n)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)) →
      integerMoments d Q →
      Real.exp (c*(J/n)*(2:ℝ)^n)≤(realizationCount d Q:ℝ)) ∧
    (∀ n d:ℕ,∀ f:BoolFunction n,integerMoments d (project d (boolReal f))) := by
  constructor
  · have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
    obtain ⟨δ,hδ,N0,hRes⟩:=actual_lemma_integer (Real.log 2/4) (by positivity)
    obtain ⟨N1,hN1,hSmall⟩:=uniform_degree_log_sublinear δ hδ
    obtain ⟨C,hC,N2,hN2,hFrac⟩:=actual_fractional_many
    let c:=min fractionalError fractionalCountConstant
    have hc:0<c:=lt_min fractionalError_pos fractionalCountConstant_pos
    refine ⟨c,C,hc,by linarith, max N0 (max N1 N2),?_⟩
    intro n hn d hd b hb J hJ hF Q hQ hQerr hInt
    have hN0n:N0≤n:=(le_max_left _ _).trans hn
    have hN1n:N1≤n:=((le_max_left N1 N2).trans (le_max_right N0 _)).trans hn
    have hN2n:N2≤n:=((le_max_right N1 N2).trans (le_max_right N0 _)).trans hn
    have hn1:256≤n:=hN2.trans hN2n
    have hD3:=feasible_cube_bound (by linarith : 1≤C) (by omega : 1≤n) (by omega :1≤d) hJ hF
    have hLogD:0≤Real.log ((n:ℝ)+1):=Real.log_nonneg (by
      have h:(0:ℝ)≤n:=by positivity
      linarith)
    have hSub:=hSmall n hN1n d hD3
    have hDd:(d:ℝ)^2*Real.log ((n:ℝ)+1)≤δ*n :=
      (mul_le_mul_of_nonneg_right (by nlinarith [show 0≤(d:ℝ) by positivity] : (d:ℝ)^2≤((d:ℝ)+1)^2) hLogD).trans hSub
    obtain ⟨P,p,hP,_,hUpper⟩:=hRes n hN0n d (by omega) hDd
    have hUpper':regionFraction (comparableRegion P)≤Real.exp (-(Real.log 2/4)*n) := by
      convert hUpper using 2 <;> ring
    have hError:cubeL2 (fun x=>Q x-affine b (realizeScale n J) x)≤fractionalError*realizeRadius n d J := by
      have he:c*realizeRadius n d J=c*(J/n)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)):=by
        rw [realizeRadius_rpow (by omega : 0<n) hJ]
        unfold realizeScale
        ring
      rw [←he] at hQerr
      exact hQerr.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (realizeRadius_pos (by omega : 0<n) hJ).le)
    obtain ⟨A1,A2,hA,hIncomp,hDisj,hDisjP,G,hCount,hOutside,hComp⟩:=
      hFrac n hN2n d (by omega) J hJ hF b hb P hP.1 hUpper' p Q hQ hError
    have hG:=fractional_many_integer_realization hQ hInt hP hA hIncomp hDisj hDisjP hOutside hComp
    have hs:= (feasible_scale_bounds hC hn1 (by omega : 1≤d) hJ hF).1
    calc
      _ ≤ Real.exp (fractionalCountConstant*realizeScale n J*(2:ℝ)^n) := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le) (by positivity)
      _ ≤ _ := hCount
      _ ≤ _ := by exact_mod_cast hG
  · intro n d f
    exact boolean_project_integer_moments f

end R572
