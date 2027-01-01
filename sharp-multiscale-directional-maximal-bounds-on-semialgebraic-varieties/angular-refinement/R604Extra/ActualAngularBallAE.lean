module
public import R604Extra.ActualPlaneChartNormAE
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section
namespace R604
open MeasureTheory Metric Set Filter
open scoped ENNReal Classical Pointwise
noncomputable section

/-- Actual spherical measure and ball volume share ray-invariant null
sets, with the origin removed using its zero Lebesgue mass. -/
theorem actual_angular_ball_ae {d:ℕ}(hd:0<d)(P:Ambient d→Prop)
    (hS:∀x:Ambient d,∀r:ℝ,0<r→P x→P (r • x))
    (hP:∀ᵐ ω: sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,P (ω:Ambient d)):
    ∀ᵐ z:Ambient d ∂volume.restrict (ball (0:Ambient d) 1),P z:=by
  let μ : Measure (sphere (0:Ambient d) 1):=(volume:Measure (Ambient d)).toSphere
  let A:Set (sphere (0:Ambient d) 1):={ω|¬P (ω:Ambient d)}
  let B:=toMeasurable μ A
  have hA:μ A=0:=by
    change ∀ᵐ ω:sphere (0:Ambient d) 1 ∂μ,P (ω:Ambient d) at hP
    exact ae_iff.mp hP
  have hB:μ B=0:=by dsimp [B];rw [measure_toMeasurable,hA]
  let C:Set (Ambient d):=Ioo (0:ℝ) 1 • ((↑) '' B)
  have hC:(volume:Measure (Ambient d)) C=0:=by
    have H:μ B=Module.finrank ℝ (Ambient d)*(volume:Measure (Ambient d)) C:=by
      dsimp [μ,C]
      exact Measure.toSphere_apply' _ (measurableSet_toMeasurable _ _)
    rw [hB,ambient_finrank] at H
    exact (mul_eq_zero.mp H.symm).resolve_left (by exact_mod_cast (Nat.ne_of_gt hd))
  haveI hNZ:Nontrivial (Ambient d):=by
    apply Module.nontrivial_of_finrank_pos (M:=Ambient d) (R:=ℝ)
    rw [ambient_finrank];exact hd
  have hNull:(volume:Measure (Ambient d)) (C∪{0})=0:=
    measure_union_null hC (measure_singleton 0)
  rw [ae_restrict_iff' measurableSet_ball,ae_iff]
  apply measure_mono_null _ hNull
  intro z hz
  change ¬(z∈ball (0:Ambient d) 1→P z) at hz
  have hzB: z∈ball (0:Ambient d) 1:=(not_imp.mp hz).1
  have hzP:¬P z:=(not_imp.mp hz).2
  by_cases h0:z=0
  · exact Or.inr (by simp [h0])
  · left
    let r:=‖z‖
    have hr:0<r:=norm_pos_iff.mpr h0
    have hr1:r<1:=by simpa [r,Metric.mem_ball,dist_zero_right] using hzB
    let x:Ambient d:=r⁻¹ • z
    have hx:‖x‖=1:=by
      dsimp [x]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      change r⁻¹*r=1
      exact inv_mul_cancel₀ hr.ne'
    let ω:sphere (0:Ambient d) 1:=⟨x,by simpa [Metric.mem_sphere,dist_zero_right] using hx⟩
    have hzEq:r • x=z:=by dsimp [x];rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    have hω:ω∈A:=by
      change ¬P x
      intro H
      exact hzP (hzEq ▸ hS x r hr H)
    exact ⟨r,⟨hr,hr1⟩,x,⟨ω,subset_toMeasurable μ A hω,rfl⟩,hzEq⟩

/-- Scaling all vectors by a positive factor exactly reparametrizes
their independent positive radii, on arbitrary measurable inputs. -/
theorem actual_group_positive_scale {n s:ℕ}{α:Type*}(E:Finset α)(V:α→Fin s→Ambient n)
    (a:ℝ)(ha:0<a):
    groupMaximal E (fun z i=>a • V z i)=groupMaximal E V:=by
  have hAvg:∀(z:α)(r:Fin s→ℝ)(f:Ambient n→ℂ)(x:Ambient n),
      groupAverage (fun i=>a • V z i) r f x=groupAverage (V z) (fun i=>a*r i) f x:=by
    intro z r f x
    unfold groupAverage
    simp only [smul_smul]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    congr 2
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring_nf
  funext f x
  unfold groupMaximal
  apply le_antisymm
  · refine iSup₂_le fun z hz=>iSup₂_le fun r hr=>?_
    rw [hAvg]
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le (fun i=>a*r i)
      (le_iSup_of_le (fun i=>mul_pos ha (hr i)) le_rfl)))
  · refine iSup₂_le fun z hz=>iSup₂_le fun r hr=>?_
    have hA:groupAverage (fun i=>a • V z i) (fun i=>r i/a) f x=groupAverage (V z) r f x:=by
      rw [hAvg]
      congr 1
      funext i
      field_simp
    rw [←hA]
    exact le_iSup_of_le z (le_iSup_of_le hz (le_iSup_of_le (fun i=>r i/a)
      (le_iSup_of_le (fun i=>div_pos (hr i) ha) le_rfl)))

end
end R604
