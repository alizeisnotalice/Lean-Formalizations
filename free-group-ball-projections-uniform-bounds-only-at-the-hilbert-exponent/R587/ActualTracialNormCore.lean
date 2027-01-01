module
public import R587.ActualCircleBallNorms
public import R587.ActualTracialIdeal
public import Mathlib.Analysis.Normed.Module.Completion
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
set_option maxHeartbeats 1000000

theorem freeTracialNorm_smul_complex (τ:ComplexTracialState A)(X:A)(z:ℂ){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace (z•X) p=‖z‖*freeTracialNorm τ.realTrace X p:=by
  by_cases hz:z=0
  · rw [hz,zero_smul,freeTracialNorm_zero τ hp,norm_zero,zero_mul]
  · have hN:0<‖z‖:=norm_pos_iff.mpr hz
    let w:=z/(‖z‖:ℂ)
    have hW:‖w‖=1:=by
      unfold w
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN.le,div_self hN.ne']
    have he:z•X=w•(‖z‖•X):=by
      change z•X=w•((‖z‖:ℂ)•X)
      rw [smul_smul]
      congr 1
      unfold w
      exact (div_mul_cancel₀ _ (by exact_mod_cast hN.ne')).symm
    rw [he,freeTracialNorm_phase τ _ hW,freeTracialNorm_smul_real τ.realTrace _ hp hN.le]

theorem freeTracialNorm_eq_zero_iff (τ:ComplexTracialState A)(X:A){p:ℝ}(hp:0<p):
    freeTracialNorm τ.realTrace X p=0↔X=0:=by
  constructor
  · intro h
    have H:=freeTracialNorm_pos_power τ X hp
    rw [h,Real.zero_rpow hp.ne'] at H
    let D:=star X*X
    have hD:0≤D:=star_mul_self_nonneg _
    let E:=cfc (fun r:ℝ=>r^(p/2)) D
    have hE:0≤E:=(cfc_nonneg_iff _ _ (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn hD.isSelfAdjoint).mpr
      (fun r hr=>Real.rpow_nonneg (spectrum_nonneg_of_nonneg hD hr) _)
    have H':τ.realTrace E=0:=H.symm
    have he:E=0:=τ.realTrace.faithful E hE H'
    have heq:cfc (fun r:ℝ=>r^(2/p)) E=D:=by
      unfold E
      rw [←cfc_comp' (fun r:ℝ=>r^(2/p)) (fun r:ℝ=>r^(p/2)) D
        (Real.continuous_rpow_const (by positivity:0≤2/p)).continuousOn
        (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn hD.isSelfAdjoint]
      calc
        _=cfc (fun r:ℝ=>r) D:=by
          apply cfc_congr
          intro r hr
          change (r^(p/2))^(2/p)=r
          rw [←Real.rpow_mul (spectrum_nonneg_of_nonneg hD hr),show p/2*(2/p)=1 by field_simp,Real.rpow_one]
        _=D:=cfc_id' ℝ D hD.isSelfAdjoint
    rw [he,cfc_apply_zero,Real.zero_rpow (by positivity: (2/p:ℝ)≠0)] at heq
    simp only [map_zero] at heq
    have HN:‖star X*X‖=‖X‖*‖X‖:=CStarRing.norm_star_mul_self
    dsimp [D] at heq
    rw [←heq,norm_zero] at HN
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg X]
  · rintro rfl;exact freeTracialNorm_zero τ hp

/-- The same bounded algebra with its actual noncommutative tracial p-norm,
not the operator norm. The type synonym prevents conflicting instances. -/
def TracialNormedCore (τ:ComplexTracialState A)(p:ℝ):Type _:=A

instance (τ:ComplexTracialState A)(p:ℝ):AddCommGroup (TracialNormedCore τ p):=
  inferInstanceAs (AddCommGroup A)
instance (τ:ComplexTracialState A)(p:ℝ):Module ℂ (TracialNormedCore τ p):=
  inferInstanceAs (Module ℂ A)
instance (τ:ComplexTracialState A)(p:ℝ):Norm (TracialNormedCore τ p):=
  ⟨fun X=>freeTracialNorm τ.realTrace (show A from X) p⟩

def actualTracialNormCore (τ:ComplexTracialState A)(p:ℝ)(hp:1<p):
    NormedSpace.Core ℂ (TracialNormedCore τ p) where
  norm_nonneg X:=freeTracialNorm_nonneg τ (show A from X) (by linarith)
  norm_smul z X:=freeTracialNorm_smul_complex τ (show A from X) z (by linarith)
  norm_triangle X Y:=freeTracialNorm_add_le τ (show A from X) (show A from Y) hp
  norm_eq_zero_iff X:=freeTracialNorm_eq_zero_iff τ (show A from X) (by linarith)

instance (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)]:NormedAddCommGroup (TracialNormedCore τ p):=
  NormedAddCommGroup.ofCore (actualTracialNormCore τ p (Fact.out))
instance (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)]:NormedSpace ℂ (TracialNormedCore τ p):=
  NormedSpace.ofCore (actualTracialNormCore τ p (Fact.out))

def ActualTracialLpCompletion (τ:ComplexTracialState A)(p:ℝ)[Fact (1<p)] :=
  UniformSpace.Completion (TracialNormedCore τ p)

end R587
