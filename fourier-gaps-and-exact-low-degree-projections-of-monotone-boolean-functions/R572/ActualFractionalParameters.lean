module
public import R572.ActualConvexProjection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def fractionalBall : ℝ := fillingMargin*(1/512:ℝ)*Real.sqrt (1/512:ℝ)
def fractionalError : ℝ := min (fractionalBall/4) (1/512:ℝ)
def fractionalCountConstant : ℝ := fillingMargin/1024
theorem fractionalBall_pos : 0<fractionalBall := by unfold fractionalBall;positivity [fillingMargin_pos]
theorem fractionalError_pos : 0<fractionalError := lt_min (by positivity [fractionalBall_pos]) (by norm_num)
theorem fractionalError_small : fractionalError≤1/512 := min_le_right _ _
theorem fractionalError_ball : 4*fractionalError≤fractionalBall := by
  have h:fractionalError≤fractionalBall/4:=min_le_left _ _
  linarith
theorem fractionalCountConstant_pos : 0<fractionalCountConstant := by unfold fractionalCountConstant;positivity [fillingMargin_pos]

theorem fractionalBall_identity {n d:ℕ} {J:ℝ} (hn:0<n) (hJ:0<J) :
    fractionalBall*realizeRadius n d J=
      fillingMargin*((realizeScale n J/512)*Real.sqrt (realizeScale n J/512)/(3:ℝ)^d) := by
  have hs:0≤realizeScale n J:=by unfold realizeScale;positivity
  unfold fractionalBall realizeRadius
  rw [show realizeScale n J/512=realizeScale n J*(1/512:ℝ) by ring,Real.sqrt_mul hs]
  ring

theorem lowIndex_mono {n k l:ℕ} (h:k≤l) : lowIndex n k⊆lowIndex n l := by
  intro S hS
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hS).2).trans h⟩

theorem uniform_fractional_parameters :
    ∃ N:ℕ,256≤N∧∀ n≥N,∀ d:ℕ,1≤d→(d:ℝ)^3≤n→∀ J:ℝ,0<J→
      1/(n:ℝ)≤realizeScale n J → realizeScale n J≤1 →
    (∀ P:Finset (Cube n),regionFraction (comparableRegion P)≤Real.exp (-(Real.log 2/4)*n) →
      Real.sqrt (regionFraction (comparableRegion P))≤fractionalError*realizeRadius n d J) ∧
    ((lowIndex n (2*d)).card:ℝ)/(2:ℝ)^n≤(fractionalError*realizeRadius n d J)^2/2 ∧
    2*Real.log 2≤fillingMargin*(realizeScale n J/512*(2:ℝ)^n) := by
  have hLog:0<Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N1,hN1,h1⟩:=uniform_exponential_radius (lam:=Real.log 2/4) (by positivity)
      (η:=fractionalError/2) (by positivity [fractionalError_pos])
  obtain ⟨N2,hN2,h2⟩:=uniform_lowIndex_exp
  obtain ⟨N3,hN3⟩:=exists_nat_gt (2*Real.log 2*1024/(fillingMargin*(Real.log 2)^2))
  let N:=max N1 (max N2 N3)
  refine ⟨N,hN1.trans (le_max_left _ _),?_⟩
  intro n hn d hd hD J hJ hs hs1
  have hNn1:N1≤n:=(le_max_left _ _).trans hn
  have hNn2:N2≤n:=((le_max_left N2 N3).trans (le_max_right N1 _)).trans hn
  have hNn3:N3≤n:=((le_max_right N2 N3).trans (le_max_right N1 _)).trans hn
  have hn0:0<n:=by omega
  have hNp:0<(n:ℝ):=by positivity
  have hs0 : 0 ≤ realizeScale n J := by unfold realizeScale;positivity
  have he2 : (2:ℝ)^n=Real.exp (Real.log 2*(n:ℝ)) := by rw [mul_comm,Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hR:=realizeRadius_pos (d:=d) hn0 hJ
  have hε:=fractionalError_pos
  have hE:=h1 n hNn1 d hd hD (realizeScale n J) hs
  change Real.exp (-(Real.log 2/4)*n)≤(fractionalError/2*realizeRadius n d J)^2 at hE
  refine ⟨?_,?_,?_⟩
  · intro P hP
    have h:=Real.sqrt_le_sqrt (hP.trans hE)
    rw [Real.sqrt_sq (by positivity : 0≤fractionalError/2*realizeRadius n d J)] at h
    exact h.trans (by nlinarith [mul_nonneg hε.le hR.le])
  · have hCard:=h2 n hNn2 d hd hD
    have hCard':((lowIndex n (2*d)).card:ℝ)≤Real.exp ((Real.log 2/2)*n) := by
      have h:(1:ℝ)≤9^d:=one_le_pow₀ (by norm_num)
      have hStep:((lowIndex n (2*d)).card:ℝ)≤((lowIndex n (2*d)).card:ℝ)*9^d := by simpa using mul_le_mul_of_nonneg_left h (show 0≤((lowIndex n (2*d)).card:ℝ) by positivity)
      exact hStep.trans hCard
    have hRatio:((lowIndex n (2*d)).card:ℝ)/(2:ℝ)^n≤Real.exp (-(Real.log 2/2)*n) := by
      rw [he2]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      rw [←Real.exp_add]
      convert hCard' using 1 <;> ring
    calc
      _ ≤ _ := hRatio
      _ ≤ Real.exp (-(Real.log 2/4)*n) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hLog.le hNp.le])
      _ ≤ _ := hE
      _ ≤ _ := by nlinarith [sq_nonneg (fractionalError*realizeRadius n d J)]
  · have hN3n:(N3:ℝ)≤n:=by exact_mod_cast hNn3
    have hA:2*Real.log 2*1024/(fillingMargin*(Real.log 2)^2)≤(n:ℝ):=hN3.le.trans hN3n
    have hA':2*Real.log 2*1024≤(n:ℝ)*(fillingMargin*(Real.log 2)^2):=(div_le_iff₀ (by positivity [fillingMargin_pos])).mp hA
    have hExp:=Real.pow_div_factorial_le_exp ((Real.log 2)*(n:ℝ)) (by positivity) 2
    norm_num at hExp
    have hExp':((Real.log 2)*(n:ℝ))^2/2≤(2:ℝ)^n := by
      rw [he2]
      convert hExp using 1 <;> ring
    calc
      _ ≤ fillingMargin*((1/(n:ℝ))/512*(((Real.log 2)*(n:ℝ))^2/2)) := by
        have he:fillingMargin*((1/(n:ℝ))/512*(((Real.log 2)*(n:ℝ))^2/2))=
            (n:ℝ)*(fillingMargin*(Real.log 2)^2)/1024 := by field_simp <;> ring
        rw [he];linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num)) hExp' (by positivity) (div_nonneg hs0 (by norm_num))) fillingMargin_pos.le

end R572
