module
public import R532.ActualDiagonalPartitionMass
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform SchwartzMap ContDiff BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def diagonalWeightedPhase (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x ξ:ℝ):ℂ:=
    diagonalWeight 1 1 (-s/2) ξ*physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ

def diagonalHighOutput (α s:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):ℂ:=
    ∫ξ,(1-diagonalLow (2*ξ))*diagonalWeightedPhase α s T g x ξ

theorem diagonalWeight_norm_le {s:ℝ}(hs:0≤s)(ξ:ℝ):‖diagonalWeight 1 1 (-s/2) ξ‖≤1:=by
  unfold diagonalWeight
  rw[Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (diagonalWeightBase_pos (by norm_num) _ _).le _)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by unfold diagonalWeightBase;nlinarith [sq_nonneg ξ]) (by linarith)

theorem diagonalAngular_integrable (g:LinePacket):Integrable (angularFourier g):=by
  have he:angularFourier g=((𝓕 (diagonalNormalize g):LinePacket):ℝ→ℂ):=funext (fun ξ=>(diagonalNormalize_fourier g ξ).symm)
  rw[he]
  exact (𝓕 (diagonalNormalize g)).integrable

theorem diagonalWeightedPhase_measurable (α s:ℝ)(hα:0≤α)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    Measurable (diagonalWeightedPhase α s T g x):=by
  have hF:Measurable (angularFourier g):=by
    rw[show angularFourier g=((𝓕 (diagonalNormalize g):LinePacket):ℝ→ℂ) from funext (fun ξ=>(diagonalNormalize_fourier g ξ).symm)]
    exact (𝓕 (diagonalNormalize g)).continuous.measurable
  unfold diagonalWeightedPhase
  exact (diagonalWeight_smooth (by norm_num) _ _).continuous.measurable.mul
    ((physicalPhaseDensity_measurable (fractionalPhase α) (angularFourier g)
      (by unfold fractionalPhase;exact (Real.continuous_rpow_const hα).measurable.comp continuous_abs.measurable) hF).comp
      (measurable_const.prodMk measurable_id))

theorem diagonalWeightedPhase_norm (α s:ℝ)(hs:0≤s)(T:ℝ→ℝ)(g:LinePacket)(x ξ:ℝ):
    ‖diagonalWeightedPhase α s T g x ξ‖≤‖physicalPhaseDensity (fractionalPhase α) (angularFourier g) (x,T x) ξ‖:=by
  rw[diagonalWeightedPhase,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (diagonalWeight_norm_le hs ξ)

theorem diagonalWeightedPhase_integrable (α s:ℝ)(hα:0≤α)(hs:0≤s)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ):
    Integrable (diagonalWeightedPhase α s T g x):=by
  refine ((diagonalAngular_integrable g).norm.div_const (2*Real.pi)).mono
    (diagonalWeightedPhase_measurable α s hα T g x).aestronglyMeasurable (ae_of_all _ fun ξ=>?_ )
  rw[Real.norm_of_nonneg (div_nonneg (norm_nonneg _) Real.two_pi_pos.le)]
  exact (diagonalWeightedPhase_norm α s hs T g x ξ).trans_eq (physicalPhaseDensity_norm _ _ _ _)

theorem diagonalPartition_cutoff_integrable (α s:ℝ)(hα:0≤α)(hs:0≤s)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ)(j:ℕ):
    Integrable (fun ξ=>diagonalPartition (ξ/(2:ℝ)^j)*diagonalWeightedPhase α s T g x ξ):=by
  refine ((diagonalWeightedPhase_integrable α s hα hs T g x).norm.const_mul 2).mono
    ((diagonalPartition_smooth.continuous.measurable.comp (measurable_id.div_const _)).mul
      (diagonalWeightedPhase_measurable α s hα T g x)).aestronglyMeasurable (ae_of_all _ fun ξ=>?_ )
  rw[norm_mul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (diagonalPartition_norm _) (norm_nonneg _)

theorem diagonalPartition_single (α p:ℝ)(T:ℝ→ℝ)(g:LinePacket)(x:ℝ)(j:ℕ):
    ((2^j:ℝ)^(-α/(2*p)):ℝ)•fractionalAnnularPhysical α (2^j) T diagonalWider
      (diagonalProjectedPacket (α/(2*p)) j g) x=
      ∫ξ,diagonalPartition (ξ/(2:ℝ)^j)*diagonalWeightedPhase α (α/(2*p)) T g x ξ:=by
  let N:ℝ:=2^j
  let s:ℝ:=α/(2*p)
  have hN:0<N:=by dsimp[N];positivity
  unfold fractionalAnnularPhysical angularEvolution actualPhaseEvolution
  rw[←integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    simp only [smul_eq_mul, physicalPhaseDensity, diagonalWeightedPhase]
    rw[diagonalProjectedPacket_fourier,diagonalDyadicInverseWeight_exact,diagonalDyadicSymbol]
    simp only[Complex.real_smul]
    have he:N^(-α/(2*p))*N^(α/(2*p))=1:=by
      rw[show -α/(2*p)= -s by unfold s;ring,show α/(2*p)=s from rfl,←Real.rpow_add hN,neg_add_cancel,Real.rpow_zero]
    have heC:((N^(-α/(2*p)):ℝ):ℂ)*((N^s:ℝ):ℂ)=1:=by
      rw[←Complex.ofReal_mul]; change ((N^(-α/(2*p))*N^(α/(2*p)):ℝ):ℂ)=1
      rw[he,Complex.ofReal_one]
    change ((N^(-α/(2*p)):ℝ):ℂ)*(diagonalWider (ξ/N)*
      (Complex.exp (Complex.I*↑(x*ξ+T x*fractionalPhase α ξ))*
      ((((N^s:ℝ):ℂ)*(diagonalPartition (ξ/N)*diagonalWeight 1 1 (-s/2) ξ))*angularFourier g ξ)/(2*(Real.pi:ℂ))))=
      diagonalPartition (ξ/N)*(diagonalWeight 1 1 (-s/2) ξ*
        (Complex.exp (Complex.I*↑(x*ξ+T x*fractionalPhase α ξ))*angularFourier g ξ/(2*(Real.pi:ℂ))))
    calc
      _=(((N^(-α/(2*p)):ℝ):ℂ)*((N^s:ℝ):ℂ))*(diagonalWider (ξ/N)*diagonalPartition (ξ/N))*
        (diagonalWeight 1 1 (-s/2) ξ*(Complex.exp (Complex.I*↑(x*ξ+T x*fractionalPhase α ξ))*angularFourier g ξ/(2*(Real.pi:ℂ)))):=by ring
      _=_:=by rw[heC,one_mul,diagonalWider_partition]
end
end R532
