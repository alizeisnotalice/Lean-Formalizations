module
public import R551.ActualProjectionRank
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.Module.ZLattice.Basic
@[expose] public section
noncomputable section
namespace R551
open Set Filter Topology
open scoped BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem additive_discrete_of_separated_zero (H : AddSubgroup E)
    (h : ∃ ε>0,∀ x∈H,x≠0→ε≤‖x‖) : DiscreteTopology H := by
  obtain ⟨ε,hε,hsep⟩ := h
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have he : ({0} : Set H) = {x : H | ‖(x:E)‖<ε} := by
    ext x
    constructor
    · intro hx
      have : x=0 := hx
      subst x
      simpa using hε
    · intro hx
      by_contra hn
      have hx0 : (x:E)≠0 := fun he=>hn (by ext; exact he)
      exact (not_lt_of_ge (hsep x x.property hx0)) hx
  rw [he]
  exact isOpen_lt continuous_subtype_val.norm continuous_const

theorem nondiscrete_subgroup_has_small_seq (H : AddSubgroup E) (h : ¬DiscreteTopology H) :
    ∃ z : ℕ→E, (∀ n,z n∈H) ∧ (∀ n,z n≠0) ∧ Tendsto z atTop (𝓝 0) := by
  classical
  have hn : ∀ n : ℕ, ∃ x∈H,x≠0 ∧ ‖x‖<1/((n:ℝ)+1) := by
    intro n
    by_contra! hh
    apply h (additive_discrete_of_separated_zero H ⟨1/((n:ℝ)+1),by positivity,hh⟩)
  choose z hz hzero hn using hn
  refine ⟨z,hz,hzero,?_⟩
  apply squeeze_zero_norm (fun n=>(hn n).le)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem closed_nondiscrete_subgroup_line (H : AddSubgroup E) (hH : IsClosed (H:Set E))
    (h : ¬DiscreteTopology H) :
    ∃ u : E, ‖u‖=1 ∧ ∀ a : ℝ,a • u∈H := by
  obtain ⟨z,hz,hzero,ht⟩ := nondiscrete_subgroup_has_small_seq H h
  let v (n : ℕ) := ‖z n‖⁻¹ • z n
  have hv (n : ℕ) : ‖v n‖=1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero n))]
  have hs (n : ℕ) : v n∈Metric.sphere 0 1 := by rw [Metric.mem_sphere,dist_zero_right,hv]
  obtain ⟨u,hu,φ,hφ,hlim⟩ := (isCompact_sphere (0:E) 1).isSeqCompact hs
  refine ⟨u,by simpa [Metric.mem_sphere,dist_zero_right] using hu,?_⟩
  intro a
  let Z (n : ℕ) : ℝ := ‖z (φ n)‖
  have hZ (n : ℕ) : 0<Z n := norm_pos_iff.mpr (hzero _)
  have hZlim : Tendsto Z atTop (𝓝 0) := by simpa [Z,Function.comp_def] using (ht.comp hφ.tendsto_atTop).norm
  let q (n : ℕ) : ℤ := ⌊a/Z n⌋
  let b (n : ℕ) := (q n:ℝ)*Z n
  have hb (n : ℕ) : a-Z n≤b n ∧ b n≤a := by
    have h1 := Int.floor_le (a/Z n)
    have h2 := Int.lt_floor_add_one (a/Z n)
    have h3 := (le_div_iff₀ (hZ n)).mp h1
    have h4 := (div_lt_iff₀ (hZ n)).mp h2
    dsimp [b,q]
    constructor <;> linarith
  have hblim : Tendsto b atTop (𝓝 a) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n=>a-Z n) (h:=fun _=>a)
    · simpa using tendsto_const_nhds.sub hZlim
    · exact tendsto_const_nhds
    · exact fun n=>(hb n).1
    · exact fun n=>(hb n).2
  have hprod : Tendsto (fun n=>b n • v (φ n)) atTop (𝓝 (a • u)) := hblim.smul hlim
  have he (n : ℕ) : b n • v (φ n)=q n • z (φ n) := by
    dsimp [b,v,Z]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero _)),mul_one]
    norm_cast
  exact hH.mem_of_tendsto hprod (Eventually.of_forall (fun n=>he n ▸ H.zsmul_mem (hz _) _))

end R551
