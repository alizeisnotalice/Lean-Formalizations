module
public import R532.ActualAnnularGlobalFarIntegral

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

def cubicOutputPiece (E:Set ℝ)(X:ℝ→ℝ)(R:ℝ)(l:ℤ):Set ℝ:=E∩X⁻¹'(cubicGridCell R l)

theorem cubicOutputPiece_cover (E:Set ℝ)(X:ℝ→ℝ)(R:ℝ)(hR:0<R)(B:ℝ)(hB:∀u∈E,|X u|≤B):
    ∃T:Finset ℤ,E=⋃l∈T,cubicOutputPiece E X R l:=by
  obtain ⟨N,hN⟩:=exists_nat_gt (B/R+2)
  let T:Finset ℤ:=Finset.Icc (-(N:ℤ)) (N:ℤ)
  refine ⟨T,?_⟩
  ext u
  constructor
  · intro hu
    let l:ℤ:=⌊X u/R⌋
    have hlo:-(B/R)≤X u/R:=by rw[←neg_div];exact div_le_div_of_nonneg_right (abs_le.mp (hB u hu)).1 hR.le
    have hhi:X u/R≤B/R:=div_le_div_of_nonneg_right (abs_le.mp (hB u hu)).2 hR.le
    have hL:(l:ℝ)≤X u/R:=Int.floor_le _
    have hU:X u/R<(l:ℝ)+1:=Int.lt_floor_add_one _
    have hl:(-(N:ℤ))≤l:=by exact_mod_cast (show -(N:ℝ)≤(l:ℝ) by linarith)
    have hu':l≤(N:ℤ):=by exact_mod_cast (show (l:ℝ)≤N by linarith)
    exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu'⟩,⟨hu,cubicGridCell_floor R hR _⟩⟩⟩
  · intro hu
    obtain ⟨l,hl⟩:=mem_iUnion.mp hu
    exact (mem_iUnion.mp hl).choose_spec.1

theorem cubicOutputPiece_measurable (E:Set ℝ)(hE:MeasurableSet E)(X:ℝ→ℝ)(hX:Measurable X)(R:ℝ)(l:ℤ):
    MeasurableSet (cubicOutputPiece E X R l):=hE.inter (hX measurableSet_Ico)

theorem cubicOutputPiece_disjoint (E:Set ℝ)(X:ℝ→ℝ)(R:ℝ)(hR:0<R):
    Pairwise (Disjoint on cubicOutputPiece E X R):=by
  intro j k hjk
  apply Set.disjoint_left.mpr
  intro u hu hv
  exact (Set.disjoint_left.mp (cubicGridCell_disjoint R hR hjk)) hu.2 hv.2

theorem cubicOutputPiece_mass (E:Set ℝ)(hE:MeasurableSet E)(hVol:volume E≠⊤)(X:ℝ→ℝ)(hX:Measurable X)(R:ℝ)(hR:0<R)
    (T:Finset ℤ)(hT:E=⋃l∈T,cubicOutputPiece E X R l):
    ∑l∈T,volume.real (cubicOutputPiece E X R l)=volume.real E:=by
  conv_rhs=>rw[hT]
  exact (measureReal_biUnion_finset ((cubicOutputPiece_disjoint E X R hR).set_pairwise _)
    (fun l _=>cubicOutputPiece_measurable E hE X hX R l)
    (fun l _=>ne_top_of_le_ne_top hVol (measure_mono inter_subset_left))).symm

theorem cubic_global_mass_power (m M a:ℝ)(hm:0≤m)(hM:1≤M)(hmM:m≤M)(ha:0<a)(ha1:a≤1):
    m≤M*m^a:=by
  by_cases hz:m=0
  · simp[hz,Real.zero_rpow ha.ne']
  have hp:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
  have Hm:m^(1-a)≤M:=(Real.rpow_le_rpow hm hmM (by linarith)).trans (by
    simpa only[Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hM (show 1-a≤1 by linarith)))
  calc
    _=m^(1-a)*m^a:=by rw[←Real.rpow_add hp,sub_add_cancel,Real.rpow_one]
    _≤_:=mul_le_mul_of_nonneg_right Hm (Real.rpow_nonneg hm _)

end
end R532
