module
public import R572.ActualNoiseFourier
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem covariance_swap {Ω:Type*} [Fintype Ω] (w f g:Ω→ℝ) : covariance w f g=covariance w g f := by
  unfold covariance;simp_rw [mul_comm (f _) (g _)];ring
theorem covariance_add_left {Ω:Type*} [Fintype Ω] (w f g h:Ω→ℝ) :
    covariance w (fun x=>f x+g x) h=covariance w f h+covariance w g h := by
  unfold covariance
  simp_rw [add_mul,finiteExpectation_add];ring
theorem covariance_sub_left {Ω:Type*} [Fintype Ω] (w f g h:Ω→ℝ) :
    covariance w (fun x=>f x-g x) h=covariance w f h-covariance w g h := by
  unfold covariance
  simp_rw [sub_mul,finiteExpectation_sub];ring
theorem covariance_smul_left {Ω:Type*} [Fintype Ω] (w f h:Ω→ℝ) (c:ℝ) :
    covariance w (fun x=>c*f x) h=c*covariance w f h := by
  unfold covariance;simp_rw [mul_assoc,finiteExpectation_smul];ring
theorem covariance_const_left {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w) (c:ℝ) (h:Ω→ℝ):
    covariance w (fun _=>c) h=0 := by
  unfold covariance;rw [finiteExpectation_const hw,finiteExpectation_smul];ring
theorem covariance_add_right {Ω:Type*} [Fintype Ω] (w f g h:Ω→ℝ) :
    covariance w h (fun x=>f x+g x)=covariance w h f+covariance w h g := by
  rw [covariance_swap w h,covariance_add_left,covariance_swap w f h,covariance_swap w g h]
theorem covariance_sub_right {Ω:Type*} [Fintype Ω] (w f g h:Ω→ℝ) :
    covariance w h (fun x=>f x-g x)=covariance w h f-covariance w h g := by
  rw [covariance_swap w h,covariance_sub_left,covariance_swap w f h,covariance_swap w g h]
theorem covariance_smul_right {Ω:Type*} [Fintype Ω] (w f h:Ω→ℝ) (c:ℝ) :
    covariance w h (fun x=>c*f x)=c*covariance w h f := by
  rw [covariance_swap w h,covariance_smul_left,covariance_swap w f]
theorem covariance_const_right {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w) (c:ℝ) (h:Ω→ℝ):
    covariance w h (fun _=>c)=0 := by rw [covariance_swap,covariance_const_left hw]

theorem covariance_bounded {Ω:Type*} [Fintype Ω] {w f g:Ω→ℝ} (hw:probabilityWeight w)
    (hf:∀ x,f x∈Icc (0:ℝ) 1) (hg:∀ x,g x∈Icc (0:ℝ) 1) :
    |covariance w f g| ≤ 1 := by
  have hF0:=finiteExpectation_nonnegative hw (fun x=>(hf x).1)
  have hG0:=finiteExpectation_nonnegative hw (fun x=>(hg x).1)
  have hF1 := finiteExpectation_mono hw (fun x=>(hf x).2)
  have hG1 := finiteExpectation_mono hw (fun x=>(hg x).2)
  rw [finiteExpectation_const hw] at hF1 hG1
  have hP0 := finiteExpectation_nonnegative (f:=fun x=>f x*g x) hw (fun x=>mul_nonneg (hf x).1 (hg x).1)
  have hP1 := finiteExpectation_mono (f:=fun x=>f x*g x) (g:=fun _=>1) hw
    (fun x=>by have hh:=mul_le_mul (hf x).2 (hg x).2 (hg x).1 zero_le_one;simpa using hh)
  rw [finiteExpectation_const hw] at hP1
  have hM0:=mul_nonneg hF0 hG0
  have hM1 : finiteExpectation w f*finiteExpectation w g ≤ 1 := by
    have H:=mul_le_mul hF1 hG1 hG0 zero_le_one;simpa using H
  unfold covariance
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end R572
