module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Order.Floor.Ring
@[expose] public section
noncomputable section
namespace R552
open Set
open scoped Real
/-- A continuous explicit phase with integer half-turn gain forces at least as
many distinct unit-circle zeros of the real part. Intermediate values are
selected on the half-open period, so the seam is counted exactly once. This
also applies when the signed real amplitude vanishes at boundary roots. -/
theorem actual_disk_phase_count (B:ℂ→ℂ)(ψ:ℝ→ℝ)(m:ℕ)
    (hψ:ContinuousOn ψ (Icc 0 (2*Real.pi)))
    (hgain:ψ (2*Real.pi)=ψ 0+(m:ℝ)*Real.pi)
    (hzero:∀t∈Ico (0:ℝ) (2*Real.pi),Real.cos (ψ t)=0→(B (Circle.exp t:ℂ)).re=0):
    (m:ℕ∞)≤({z:ℂ|‖z‖=1∧(B z).re=0}:Set ℂ).encard:=by
  classical
  let q := (ψ 0-Real.pi/2)/Real.pi
  let k : ℤ := ⌈q⌉
  have hklo : q≤(k:ℝ):=Int.le_ceil _
  have hkhi : (k:ℝ)<q+1:=Int.ceil_lt_add_one _
  let a (i:Fin m):ℝ:=Real.pi/2+((k:ℝ)+(i.val:ℝ))*Real.pi
  have hal (i:Fin m):ψ 0≤a i:=by
    have h := (div_le_iff₀ Real.pi_pos).mp hklo
    dsimp [a]
    nlinarith [mul_nonneg (Nat.cast_nonneg i.val) Real.pi_pos.le]
  have hau (i:Fin m):a i<ψ (2*Real.pi):=by
    have h := mul_lt_mul_of_pos_right hkhi Real.pi_pos
    have hq : q*Real.pi=ψ 0-Real.pi/2:=by dsimp [q];field_simp
    have hi : (i.val:ℝ)+1≤m:=by exact_mod_cast i.isLt
    have hdiff:=mul_le_mul_of_nonneg_right hi Real.pi_pos.le
    rw [hgain]
    dsimp [a]
    nlinarith
  have hcos(i:Fin m):Real.cos (a i)=0:=by
    have he:a i=Real.pi/2+((k+(i.val:ℤ):ℤ):ℝ)*Real.pi:=by simp [a]
    rw [he,Real.cos_add_int_mul_pi,Real.cos_pi_div_two,mul_zero]
  have hchoose (i:Fin m):∃ t∈ Ico (0:ℝ) (2*Real.pi),ψ t=a i:=by
    obtain ⟨t,ht,hψt⟩:=intermediate_value_Icc (show (0:ℝ)≤2*Real.pi by positivity) hψ
      (show a i∈Icc (ψ 0) (ψ (2*Real.pi)) from ⟨hal i,(hau i).le⟩)
    have hlt:t<2*Real.pi:=lt_of_le_of_ne ht.2 (fun h=>by have H:=hau i; rw [←h,hψt] at H; exact (lt_irrefl _ H))
    exact ⟨t,⟨ht.1,hlt⟩,hψt⟩
  choose time htime hval using hchoose
  let f (i:Fin m):ℂ:=Circle.exp (time i)
  have hf:Function.Injective f:=by
    intro i j he
    have hC:Circle.exp (time i)=Circle.exp (time j):=Circle.ext he
    have ht:=Circle.exp_injOn_Ico (a:=0) (b:=2*Real.pi) (by ring_nf;exact le_rfl) (htime i) (htime j) hC
    have hv:a i=a j:=by rw [←hval i,←hval j,ht]
    apply Fin.ext
    have H:(i.val:ℝ)=(j.val:ℝ):=by dsimp [a] at hv; nlinarith [Real.pi_pos]
    exact_mod_cast H
  have hR:Set.range f⊆{z:ℂ|‖z‖=1∧(B z).re=0}:=by
    rintro z ⟨i,rfl⟩
    refine ⟨Circle.norm_coe _,hzero (time i) (htime i) ?_⟩
    rw [hval i,hcos]
  have H: (Set.range f).encard≤({z:ℂ|‖z‖=1∧(B z).re=0}:Set ℂ).encard:=Set.encard_le_encard hR
  rwa [hf.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at H
end R552
