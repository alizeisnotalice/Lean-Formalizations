module
public import R532.ActualAnnularForwardHomogeneity

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical
noncomputable section
variable {E:Set ℝ}

theorem cubic_dyadic_argmax (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(g:AnnularL2 baseν)(j:ℕ):
    ∃arg:ℝ→ℕ,Measurable arg∧(∀u,arg u<2^j)∧
      ∀u,‖P.dyadicForward G χ g j (arg u) u‖=P.dyadicMax G χ g j u:=by
  let v:=fun k u=>‖P.dyadicForward G χ g j k u‖
  have hv(k:ℕ):Measurable (v k):=(P.intervalLpForward_measurable G χ hχ hφ _ _ measurable_const measurable_const g).norm
  obtain ⟨arg,ha,hm,hmax,_⟩:=annular_measurable_argmax v hv (List.range (2^j)) 0
  have hR:∀u,arg u<2^j:=by
    intro u
    rcases List.mem_cons.mp (hm u) with h|h
    · rw[h];positivity
    · exact List.mem_range.mp h
  refine ⟨arg,ha,hR,?_⟩
  intro u
  apply le_antisymm (P.dyadicMax_ge G χ g j (arg u) u (hR u))
  unfold dyadicMax
  apply Finset.sup'_le
  intro k hk
  exact hmax u k (List.mem_cons.mpr (Or.inr (List.mem_range.mpr (Finset.mem_range.mp hk))))

structure CubicWidthPartition (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)(j:ℕ)(L:ℝ) where
  arg:ℝ→ℕ
  argMeas:Measurable arg
  argRange:∀u,arg u<2^j
  argMax:∀u,‖P.dyadicForward G χ (annularPhysicalInput f) j (arg u) u‖=
    P.dyadicMax G χ (annularPhysicalInput f) j u
  roster:Finset (ℕ×ℤ)
  hRoster:∀i∈roster,i.1<2^j
  covered:E=⋃i∈roster,cubicPartitionPiece E arg (fun k u=>G.X u+G.T u*P.dphi (annularFreqCenter j k)) L i

namespace CubicWidthPartition
variable {P:AnnularPhase (-2) 2}{G:AnnularGraph E}{χ:ℝ→ℂ}{f:LineL2}{j:ℕ}{L:ℝ}

def piece (Q:CubicWidthPartition P G χ f j L)(i:ℕ×ℤ):Set ℝ:=
  cubicPartitionPiece E Q.arg (fun k u=>G.X u+G.T u*P.dphi (annularFreqCenter j k)) L i

theorem piece_sub (Q:CubicWidthPartition P G χ f j L)(i:ℕ×ℤ):Q.piece i⊆E:=fun _ h=>h.1.1

theorem piece_measurable (Q:CubicWidthPartition P G χ f j L)(hE:MeasurableSet E)(i:ℕ×ℤ):
    MeasurableSet (Q.piece i):=
  cubicPartitionPiece_measurable E hE Q.arg Q.argMeas _ (fun k=>G.hX.add (G.hT.mul_const _)) L i

theorem piece_pairwise (Q:CubicWidthPartition P G χ f j L)(hL:0<L):
    Pairwise (Disjoint on Q.piece):=cubicPartitionPiece_pairwise E Q.arg _ L hL

theorem mass_sum (Q:CubicWidthPartition P G χ f j L)(hE:MeasurableSet E)(hVol:volume E≠⊤)(hL:0<L):
    ∑i∈Q.roster,volume.real (Q.piece i)=volume.real E:=
  cubic_piece_mass_sum E hE hVol Q.arg Q.argMeas _ (fun k=>G.hX.add (G.hT.mul_const _)) L hL Q.roster Q.covered

theorem center_bound (Q:CubicWidthPartition P G χ f j L)(hL:0<L)(i:ℕ×ℤ){u:ℝ}(hu:u∈Q.piece i):
    |G.X u+G.T u*P.dphi (annularFreqCenter j i.1)-cubicGridCenter L i.2|≤L/2:=
  cubicGridCell_center L hL _ hu.2

theorem partition_integral (Q:CubicWidthPartition P G χ f j L)(hL:0<L)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(D:ℝ)(hD:0≤D)(hχD:∀ξ,‖χ ξ‖≤D)
    (hc:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    (∫u in E,P.dyadicMax G χ (annularPhysicalInput f) j u/(2*Real.pi))=
      ∑i∈Q.roster,∫u in Q.piece i,physicalIntervalAmplitude P.phi (physicalFrequencyCutoff f χ) (G.planeMap u)
        (annularFreqLeft j i.1) (annularFreqLeft j (i.1+1)):=by
  let A:=fun u=>P.dyadicMax G χ (annularPhysicalInput f) j u/(2*Real.pi)
  have hAmeas:Measurable A:=(P.dyadicMax_measurable G χ hχ hφ _ j).div_const _
  haveI:IsFiniteMeasure (volume.restrict E):=⟨by rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hVol⟩
  have hAI:IntegrableOn A E:=by
    apply (integrable_const (μ:=volume.restrict E) (D*(∫ξ in Ioc (-2:ℝ) 2,‖annularPhysicalInput f ξ‖)/(2*Real.pi))).mono'
      hAmeas.aestronglyMeasurable
    exact ae_of_all _ fun u=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (div_nonneg (P.dyadicMax_nonneg G χ _ j u) Real.two_pi_pos.le)]
      exact div_le_div_of_nonneg_right (P.dyadicMax_bound G χ hχ hφ D hD hχD _ j u) Real.two_pi_pos.le
  change (∫u in E,A u)=_
  conv_lhs=>rw[Q.covered]
  change (∫u in ⋃i∈Q.roster,Q.piece i,A u)=_
  rw[integral_biUnion_finset Q.roster (fun i _=>Q.piece_measurable hE i) ((Q.piece_pairwise hL).set_pairwise _)
    (fun i _=>hAI.mono_set (Q.piece_sub i))]
  apply Finset.sum_congr rfl
  intro i hi
  apply setIntegral_congr_fun (Q.piece_measurable hE i)
  intro u hu
  have he:Q.arg u=i.1:=hu.1.2
  dsimp only [A]
  rw[physicalForward_dyadic P G χ f hc j i.1 u,←Q.argMax u,he]

end CubicWidthPartition

theorem cubic_width_partition (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(χ:ℝ→ℂ)(f:LineL2)
    (hχ:Measurable χ)(hφ:Measurable P.phi)(j:ℕ)(L:ℝ)(hL:0<L)(X C:ℝ)(hC:1≤C)
    (hX:∀u∈E,|G.X u-X|≤C*G.R):
    Nonempty (CubicWidthPartition P G χ f j L):=by
  obtain ⟨arg,harg,hRange,hMax⟩:=cubic_dyadic_argmax P G χ hχ hφ (annularPhysicalInput f) j
  let Y:=fun k u=>G.X u+G.T u*P.dphi (annularFreqCenter j k)
  have hBound:∀u∈E,|Y (arg u) u|≤|X|+(C+P.M)*G.R:=by
    intro u hu
    have H:=abs_add_le (G.X u-X) X
    have H':|G.X u|≤C*G.R+|X|:=by
      rw[show G.X u-X+X=G.X u by ring] at H
      exact H.trans (add_le_add_left (hX u hu) _)
    have hν:=annularFreqCenter_bounds j (arg u) (hRange u)
    have hD:=P.hFirst _ (abs_le.mp hν)
    have hT:=G.hTime u hu
    have h:=abs_add_le (G.X u) (G.T u*P.dphi (annularFreqCenter j (arg u)))
    rw[abs_mul] at h
    exact h.trans ((add_le_add H' (mul_le_mul hT hD (abs_nonneg _) (by linarith[G.hR]))).trans_eq (by ring))
  obtain ⟨Q,hQ,hQr⟩:=cubicPartition_finite E arg Y L hL (2^j) (fun u _=>hRange u) (|X|+(C+P.M)*G.R)
    (by have H:=P.hM;have H':=G.hR;positivity) hBound
  exact ⟨⟨arg,harg,hRange,hMax,Q,hQr,hQ⟩⟩

end
end R532
