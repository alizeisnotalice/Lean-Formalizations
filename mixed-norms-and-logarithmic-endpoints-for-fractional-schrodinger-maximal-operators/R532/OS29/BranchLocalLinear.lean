module
public import R532.OS29.BranchExcursions
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace R532.OS29
open Set Filter Metric Asymptotics
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

def branchExcess (f:ℝ→ℝ)(s:ℝ):ℝ→ℝ:=fun x=>f x-s*x

def branchAffine (f:ℝ→ℝ)(a b u ε:ℝ):Prop:=
    ∀x∈Icc a b,|f x-f a-u*(x-a)|≤ε*(b-a)

def branchNormal (f:ℝ→ℝ)(a b s ε:ℝ):Prop:=
    (∀x∈Icc a b,f a+s*(x-a)-ε*(b-a)≤f x)∧
    |f b-f a-s*(b-a)|≤ε*(b-a)

theorem contact_derivative_lower {f:ℝ→ℝ}{s x u:ℝ}(hx:x∈Ioo (0:ℝ) 1)
    (hc:x∈futureContact (branchExcess f s))(hf:HasDerivAt f u x):s≤u:=by
  have ht:= (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  apply ge_of_tendsto ht
  have he:∀ᶠ y in 𝓝[>] x,y<1:=(gt_mem_nhds hx.2).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,he] with y hy hy1
  have h:=hc.2 y ⟨hy.le,hy1.le⟩
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr hy)).2
  dsimp [branchExcess] at h
  linarith

theorem lip_derivative_upper {f:ℝ→ℝ}{x u:ℝ}(hLip:LipschitzWith 2 f)(hf:HasDerivAt f u x):u≤2:=by
  have ht:=(hasDerivAt_iff_tendsto_slope_left_right.mp hf).2
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  apply (div_le_iff₀ (sub_pos.mpr hy)).2
  have h:=hLip.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hy)] at h
  exact (le_abs_self _).trans h

theorem deriv_affine_near {f:ℝ→ℝ}{x u ε:ℝ}(hf:HasDerivAt f u x)(hε:0<ε):
    ∃R>0,∀r>0,r<R→branchAffine f (x-r) (x+r) u ε:=by
  have he:=hf.isLittleO.bound hε
  obtain ⟨R,hR,hRb⟩:=Metric.eventually_nhds_iff.mp he
  refine ⟨R,hR,?_⟩
  intro r hr hrR
  have H:∀y∈Icc (x-r) (x+r), |f y-f x-u*(y-x)|≤ε*|y-x|:=by
    intro y hy
    have hyR:dist y x<R:=by rw [Real.dist_eq]; apply abs_lt.mpr; constructor <;> linarith [hy.1,hy.2]
    have hh:=hRb hyR
    simpa [Real.norm_eq_abs,smul_eq_mul,mul_comm] using hh
  intro y hy
  have h1:=H y hy
  have h2:=H (x-r) ⟨le_rfl,by linarith⟩
  have hsum:|y-x|+|(x-r)-x|≤(x+r)-(x-r):=by
    have hh:|y-x|≤r:=abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
    rw [abs_of_nonpos (by linarith : x-r-x≤0)]
    linarith
  calc
    _ = |(f y-f x-u*(y-x))-(f (x-r)-f x-u*((x-r)-x))|:=by congr 1; ring
    _ ≤ |f y-f x-u*(y-x)|+|f (x-r)-f x-u*((x-r)-x)|:=abs_sub _ _
    _ ≤ ε*|y-x|+ε*|(x-r)-x|:=add_le_add h1 h2
    _ ≤ _:=by rw [←mul_add]; exact mul_le_mul_of_nonneg_left hsum hε.le

end
end R532.OS29
