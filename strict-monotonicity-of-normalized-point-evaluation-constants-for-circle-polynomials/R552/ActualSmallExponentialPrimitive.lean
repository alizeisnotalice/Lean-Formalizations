module
public import R552.ActualSmallFiniteEnergyReceiver
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology

def smallExpF (a b k x:ℝ) : ℝ :=
  -Real.exp (-k*x)*(a*(x+1/k)-b*(x^3+3*x^2/k+6*x/k^2+6/k^3))

theorem smallExpF_deriv (a b:ℝ) {k:ℝ} (hk:0<k) (x:ℝ) :
    HasDerivAt (smallExpF a b k) (k*Real.exp (-k*x)*(a*x-b*x^3)) x := by
  have hE := ((hasDerivAt_id x).const_mul (-k)).exp.neg
  have hP := (((hasDerivAt_id x).add_const (1/k)).const_mul a).sub
    (((((((hasDerivAt_id x).pow 3).add (((hasDerivAt_id x).pow 2).const_mul 3 |>.div_const k)).add
      ((hasDerivAt_id x).const_mul 6 |>.div_const (k^2))).add_const (6/k^3))).const_mul b)
  have H := hE.mul hP
  convert H using 1
  · funext y; simp [smallExpF,Pi.add_apply,Pi.sub_apply,id_eq] <;> ring
  · simp [id_eq]
    field_simp [hk.ne'] <;> ring

theorem smallExpF_zero (a b:ℝ) {k:ℝ} (hk:0<k) :
    smallExpF a b k 0= -(a/k-6*b/k^3) := by
  unfold smallExpF
  norm_num
  ring

theorem smallExpF_tendsto (a b:ℝ) {k:ℝ} (hk:0<k) :
    Tendsto (smallExpF a b k) atTop (𝓝 0) := by
  have hE (m:ℕ) : Tendsto (fun x:ℝ=>x^m*Real.exp (-k*x)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (tendsto_id.const_mul_atTop hk)
    have H' := H.div_const (k^m)
    simp only [zero_div] at H'
    apply H'.congr'
    filter_upwards with x
    change ((k*x)^m*Real.exp (-(k*x)))/(k^m)=_
    rw [mul_pow,neg_mul]
    field_simp [hk.ne']
  have H0 : Tendsto (fun x:ℝ=>Real.exp (-k*x)) atTop (𝓝 0) := by simpa using hE 0
  have H1:=hE 1
  simp only [pow_one] at H1
  have H := ((H1.const_mul (-a+6*b/k^2)).add ((hE 2).const_mul (3*b/k))).add
    (((hE 3).const_mul b).add (H0.const_mul (-a/k+6*b/k^3)))
  convert H using 1
  · funext x
    unfold smallExpF
    ring
  · ring

def smallFiniteExpWeight (j:ℕ) : ℝ := 2/(4*((j+1:ℕ):ℝ)^2-1)
def smallFiniteExpRate (j:ℕ) : ℝ := 2*Real.pi*(j+1:ℝ)
def smallFiniteExpDeficit (N:ℕ) (x:ℝ) : ℝ := ∑ j∈Finset.range N,smallFiniteExpWeight j*Real.exp (-smallFiniteExpRate j*x)
def smallFiniteExpL (N:ℕ) (a b:ℝ) (g:ℝ→ℝ) (x:ℝ) : ℝ :=
  ∑ j∈Finset.range N,smallFiniteExpWeight j*(Real.exp (-smallFiniteExpRate j*x)*g x+
    smallExpF a b (smallFiniteExpRate j) x)
def smallFiniteExpLower (N:ℕ) (a b:ℝ) : ℝ :=
  ∑ j∈Finset.range N,smallFiniteExpWeight j*(a/smallFiniteExpRate j-6*b/(smallFiniteExpRate j)^3)

theorem smallFiniteExpWeight_pos (j:ℕ) : 0<smallFiniteExpWeight j := by
  unfold smallFiniteExpWeight
  push_cast
  apply div_pos (by norm_num)
  nlinarith [show 0≤(j:ℝ) by positivity]

theorem smallFiniteExpRate_pos (j:ℕ) : 0<smallFiniteExpRate j := by unfold smallFiniteExpRate; positivity

theorem smallFiniteExpL_deriv {g:ℝ→ℝ} {x:ℝ} (hg:DifferentiableAt ℝ g x) (N:ℕ) (a b:ℝ) :
    HasDerivAt (smallFiniteExpL N a b g)
      (∑ j∈Finset.range N,smallFiniteExpWeight j*
        ((Real.exp (-smallFiniteExpRate j*x))*deriv g x+
          smallFiniteExpRate j*Real.exp (-smallFiniteExpRate j*x)*(a*x-b*x^3-g x))) x := by
  have hD (j:ℕ) : HasDerivAt (fun x=>smallFiniteExpWeight j*(Real.exp (-smallFiniteExpRate j*x)*g x+
      smallExpF a b (smallFiniteExpRate j) x))
      (smallFiniteExpWeight j*(Real.exp (-smallFiniteExpRate j*x)*deriv g x+
        smallFiniteExpRate j*Real.exp (-smallFiniteExpRate j*x)*(a*x-b*x^3-g x))) x := by
    have H := (((((hasDerivAt_id x).const_mul (-smallFiniteExpRate j)).exp).mul hg.hasDerivAt).add
      (smallExpF_deriv a b (smallFiniteExpRate_pos j) x)).const_mul (smallFiniteExpWeight j)
    convert H using 1 <;> simp [id_eq] <;> (try ring) <;> tauto
  have H := HasDerivAt.sum (u:=Finset.range N) (fun i _=>hD i)
  convert H using 1
  funext y
  simp [smallFiniteExpL,Finset.sum_apply]

theorem smallFiniteExpL_deriv_le {g:ℝ→ℝ} {x:ℝ} (hg:DifferentiableAt ℝ g x) (N:ℕ) (a b:ℝ)
    (hP:a*x-b*x^3≤g x) :
    deriv (smallFiniteExpL N a b g) x≤smallFiniteExpDeficit N x*deriv g x := by
  rw [(smallFiniteExpL_deriv hg N a b).deriv]
  unfold smallFiniteExpDeficit
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have H:=mul_nonpos_of_nonneg_of_nonpos (show 0≤smallFiniteExpRate j*Real.exp (-smallFiniteExpRate j*x) by positivity [smallFiniteExpRate_pos j])
    (sub_nonpos.mpr hP)
  have h := mul_le_mul_of_nonneg_left (show Real.exp (-smallFiniteExpRate j*x)*deriv g x+
    smallFiniteExpRate j*Real.exp (-smallFiniteExpRate j*x)*(a*x-b*x^3-g x)≤Real.exp (-smallFiniteExpRate j*x)*deriv g x by linarith)
    (smallFiniteExpWeight_pos j).le
  nlinarith

theorem smallFiniteExpL_atZero {g:ℝ→ℝ} (hg:ContinuousAt g 0) (hz:g 0=0) (N:ℕ) (a b:ℝ) :
    Tendsto (smallFiniteExpL N a b g) (𝓝[>] 0) (𝓝 (-smallFiniteExpLower N a b)) := by
  have hD (j:ℕ) : ContinuousAt (fun x:ℝ=>smallFiniteExpWeight j*(Real.exp (-smallFiniteExpRate j*x)*g x+
      smallExpF a b (smallFiniteExpRate j) x)) 0 := continuousAt_const.mul
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul hg).add
          (smallExpF_deriv a b (smallFiniteExpRate_pos j) 0).continuousAt)
  have HS := tendsto_finsetSum (Finset.range N) (fun j _=>(hD j).tendsto)
  have hS : ContinuousAt (smallFiniteExpL N a b g) 0 := by
    change Tendsto _ _ _
    exact HS
  have H : Tendsto (smallFiniteExpL N a b g) (𝓝[>] 0) (𝓝 (smallFiniteExpL N a b g 0)) := hS.tendsto.mono_left nhdsWithin_le_nhds
  have h0:smallFiniteExpL N a b g 0= -smallFiniteExpLower N a b := by
    unfold smallFiniteExpL smallFiniteExpLower
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hz,smallExpF_zero a b (smallFiniteExpRate_pos j)]
    ring
  rwa [h0] at H

theorem smallFiniteExpL_atTop {g:ℝ→ℝ} {G:ℝ} (hg:Tendsto g atTop (𝓝 G)) (N:ℕ) (a b:ℝ) :
    Tendsto (smallFiniteExpL N a b g) atTop (𝓝 0) := by
  have hD (j:ℕ) : Tendsto (fun x:ℝ=>smallFiniteExpWeight j*(Real.exp (-smallFiniteExpRate j*x)*g x+
      smallExpF a b (smallFiniteExpRate j) x)) atTop (𝓝 0) := by
    have hE:=Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (smallFiniteExpRate_pos j)))
    have H:=((hE.mul hg).add (smallExpF_tendsto a b (smallFiniteExpRate_pos j))).const_mul (smallFiniteExpWeight j)
    convert H using 1 <;> simp [Function.comp_def] <;> ring
  have H:=tendsto_finsetSum (Finset.range N) (fun j _=>hD j)
  convert H using 1
  · funext x; simp [smallFiniteExpL]
  · simp
end R552
