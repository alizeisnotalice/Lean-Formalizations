module
public import R532.ActualAnnularMixedCubic

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology Classical
noncomputable section

/-- Restricted L¹ estimates on every finite measurable subset give the
literal weak distribution inequality, with no bounded-support output
assumption. -/
theorem annular_weak_of_mass {E:Set ℝ}(hE:MeasurableSet E)(F:ℝ→ℂ)(hF:Measurable F)
    (hFI:∀S⊆E,MeasurableSet S→volume S≠⊤→IntegrableOn (fun u=>‖F u‖) S)
    (q K:ℝ)(hq:1<q)(hK:0≤K)
    (hMass:∀S⊆E,MeasurableSet S→volume S≠⊤→(∫u in S,‖F u‖)≤K*(volume.real S)^(1-1/q))
    (t:ℝ)(ht:0<t):
    volume (E∩{u|t<‖F u‖})≤ENNReal.ofReal ((K/t)^q):=by
  let B:=E∩{u|t<‖F u‖}
  have hB:MeasurableSet B:=hE.inter (measurableSet_lt measurable_const hF.norm)
  have hsub:B⊆E:=inter_subset_left
  let S:=fun n:ℕ=>B∩Icc (-(n:ℝ)) (n:ℝ)
  have hSm:∀n,MeasurableSet (S n):=fun n=>hB.inter measurableSet_Icc
  have hSsub:∀n,S n⊆E:=fun n=>inter_subset_left.trans hsub
  have hFin:∀n,volume (S n)≠⊤:=fun n=>ne_top_of_le_ne_top (by rw[Real.volume_Icc];exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hUpper:∀n,volume (S n)≤ENNReal.ofReal ((K/t)^q):=by
    intro n
    let m:=volume.real (S n)
    have hm:0≤m:=measureReal_nonneg
    haveI:IsFiniteMeasure (volume.restrict (S n)):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr (hFin n)⟩
    have H:=setIntegral_mono_on (integrable_const t) (hFI _ (hSsub n) (hSm n) (hFin n)) (hSm n)
      (fun u hu=>(show t<‖F u‖ from hu.1.2).le)
    rw[setIntegral_const,smul_eq_mul] at H
    have H':m*t≤K*m^(1-1/q):=H.trans (hMass _ (hSsub n) (hSm n) (hFin n))
    have Hm:m≤(K/t)^q:=by
      by_cases hz:m=0
      · rw[hz];positivity
      have hmp:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
      have hq0:0<q:=by linarith
      have hPow:m=m^(1-1/q)*m^(1/q):=by rw[←Real.rpow_add hmp,show (1-1/q)+(1/q)=1 by ring,Real.rpow_one]
      have H1:m^(1/q)*t≤K:=by
        apply (mul_le_mul_iff_of_pos_left (Real.rpow_pos_of_pos hmp _)).mp
        calc
          m^(1-1/q)*(m^(1/q)*t)=m*t:=by rw[←mul_assoc,←hPow]
          _≤K*m^(1-1/q):=H'
          _=_:=by ring
      have H2:m^(1/q)≤K/t:=(le_div_iff₀ ht).mpr H1
      have H3:=Real.rpow_le_rpow (Real.rpow_nonneg hm _) H2 hq0.le
      rw[←Real.rpow_mul hm,show (1/q)*q=1 by field_simp,Real.rpow_one] at H3
      exact H3
    rw[←ENNReal.ofReal_toReal (hFin n)]
    exact ENNReal.ofReal_le_ofReal Hm
  have hMono:Monotone S:=by
    intro n k hnk x hx
    have H:(n:ℝ)≤k:=by exact_mod_cast hnk
    exact ⟨hx.1,⟨by linarith[hx.2.1],by linarith[hx.2.2]⟩⟩
  have hCover:⋃n,S n=B:=by
    ext u
    constructor
    · intro hu
      obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      exact hn.1
    · intro hu
      obtain ⟨n,hn⟩:=exists_nat_gt |u|
      exact mem_iUnion.mpr ⟨n,hu,⟨by linarith[neg_abs_le u],by linarith[le_abs_self u]⟩⟩
  change volume B≤_
  rw[←hCover,hMono.measure_iUnion]
  exact iSup_le hUpper

end
end R532
