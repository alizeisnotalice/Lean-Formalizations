module
public import R532.ActualRWGridEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Interval FourierTransform SchwartzMap ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def rwFineBump:ContDiffBump (0:ℝ):=⟨17,18,by norm_num,by norm_num⟩
def rwLowBump:ContDiffBump (0:ℝ):=⟨1/2,1,by norm_num,by norm_num⟩

def rwBumpComplex (B:ContDiffBump (0:ℝ)):SchwartzMap ℝ ℂ:=
  (B.hasCompactSupport.comp_left (show ((0:ℝ):ℂ)=0 by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp B.contDiff)

theorem rwBumpComplex_apply (B:ContDiffBump (0:ℝ))(x:ℝ):
    rwBumpComplex B x=(B x:ℂ):=rfl

theorem rwBumpMass_pos (B:ContDiffBump (0:ℝ)):0<∫x,B x:=by
  apply B.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ:=volume) (x:=0) B.hasCompactSupport (fun _=>B.nonneg)
  rw [B.one_of_mem_closedBall (by simp [B.rIn_pos.le])]
  norm_num

def rwBumpMassRatio:ℝ:=(∫x,rwFineBump x)/(∫x,rwLowBump x)

def rwFineProfile:SchwartzMap ℝ ℂ:=rwBumpComplex rwFineBump
def rwCoarseProfile:SchwartzMap ℝ ℂ:=(rwBumpMassRatio:ℂ) • rwBumpComplex rwLowBump

theorem rwBumpMassRatio_pos:0<rwBumpMassRatio:=
  div_pos (rwBumpMass_pos _) (rwBumpMass_pos _)

theorem rwProfile_mass_equal:(∫x,rwFineProfile x)=∫x,rwCoarseProfile x:=by
  change (∫x,(rwFineBump x:ℂ))=∫x,(rwBumpMassRatio:ℂ)*(rwLowBump x:ℂ)
  rw [integral_const_mul,integral_complex_ofReal,integral_complex_ofReal]
  push_cast [rwBumpMassRatio]
  field_simp [ne_of_gt (rwBumpMass_pos rwLowBump)]

theorem rwFineProfile_plateau {x:ℝ}(hx:|x| ≤17):rwFineBump x=1:=by
  apply rwFineBump.one_of_mem_closedBall
  simpa [rwFineBump,Real.dist_eq] using hx

theorem rwLowBump_support {x:ℝ}(hx:1≤ |x|):rwLowBump x=0:=by
  apply rwLowBump.zero_of_le_dist
  simpa [rwLowBump,Real.dist_eq] using hx

theorem rwRealHighProfile (δ S:ℝ)(hδ:0<δ)(hS:0<S)(y:ℝ):
    rwHighProfile rwFineProfile rwCoarseProfile δ S hδ hS y=
      ((rwFineBump (y/δ)-rwBumpMassRatio/S*rwLowBump (y/(S*δ)):ℝ):ℂ):=by
  rw [rwHighProfile_apply]
  change (rwFineBump (y/δ):ℂ)-((1/S:ℝ):ℂ)*((rwBumpMassRatio:ℂ)*(rwLowBump (y/(S*δ)):ℂ))=_
  push_cast
  ring

def rwFineTubeSum (T:Finset (ℤ×ℤ))(δ x y:ℝ):ℝ:=
  ∑t∈T,rwFineBump ((y-δ*((t.1:ℝ)*x+(t.2:ℝ)))/δ)

def rwLowTubeSum (T:Finset (ℤ×ℤ))(δ S x y:ℝ):ℝ:=
  ∑t∈T,rwBumpMassRatio/S*rwLowBump ((y-δ*((t.1:ℝ)*x+(t.2:ℝ)))/(S*δ))

theorem rwFineTubeSum_nonneg (T:Finset (ℤ×ℤ))(δ x y:ℝ):0≤rwFineTubeSum T δ x y:=
  Finset.sum_nonneg (fun _ _=>rwFineBump.nonneg)

theorem rwLowTubeSum_nonneg (T:Finset (ℤ×ℤ))(δ S x y:ℝ)(hS:0<S):0≤rwLowTubeSum T δ S x y:=
  Finset.sum_nonneg (fun _ _=>mul_nonneg (div_nonneg rwBumpMassRatio_pos.le hS.le) rwLowBump.nonneg)

theorem rwTubeSum_split (T:Finset (ℤ×ℤ))(δ S x y:ℝ)(hδ:0<δ)(hS:0<S):
    rwGridProfile (rwHighProfile rwFineProfile rwCoarseProfile δ S hδ hS) T δ x y=
      ((rwFineTubeSum T δ x y-rwLowTubeSum T δ S x y:ℝ):ℂ):=by
  rw [rwGridProfile_apply]
  simp_rw [rwRealHighProfile]
  rw [←Complex.ofReal_sum,Finset.sum_sub_distrib]
  rfl

theorem rwTubeSum_high_energy:
    ∃K:ℝ,0<K∧∀T:Finset (ℤ×ℤ),∀δ>0,∀S≥1,
      (∫x in Ioc (0:ℝ) 1,∫y,(rwFineTubeSum T δ x y-rwLowTubeSum T δ S x y)^2)≤K*S*δ*T.card:=by
  obtain ⟨K,hK,H⟩:=rwGridHigh_energy rwFineProfile rwCoarseProfile rwProfile_mass_equal
  refine ⟨K,hK,?_⟩
  intro T δ hδ S hS
  have hEq(x y:ℝ):‖rwGridProfile
      (rwHighProfile rwFineProfile rwCoarseProfile δ S hδ (zero_lt_one.trans_le hS)) T δ x y‖^2=
        (rwFineTubeSum T δ x y-rwLowTubeSum T δ S x y)^2:=by
    rw [rwTubeSum_split,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simpa only [hEq] using H T δ hδ S hS

end
end R532
