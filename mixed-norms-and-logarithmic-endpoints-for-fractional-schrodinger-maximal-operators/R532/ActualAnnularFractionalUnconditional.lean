module
public import R532.ActualAnnularFractionalFinal
public import R532.ActualAnnularMixedUnconditional
public import R532.ActualEndpointFourier

@[expose] public section
namespace R532
open Set MeasureTheory CFJLZSelection
open scoped ContDiff ENNReal NNReal FourierTransform SchwartzMap
noncomputable section

theorem actual_full_annular_broad_law : FullAnnularBroadLaw:=by
  intro C c hc hC hC₀ hC₁
  exact annular_actual_broad_law C c hc hC hC₀ hC₁

theorem angularFourier_endpoint_eq (g:LinePacket)(ξ:ℝ):angularFourier g ξ=actualEndpointFourier g ξ:=by
  unfold actualEndpointFourier
  rw[angularFourier_eq,SchwartzMap.fourier_coe]

/-- Literal original annular linearization, common arbitrary measurable
time selection. The scalar convention is exactly the paper's angular
Fourier transform. -/
def actualPhysicalAnnularOperator (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:LinePacket)(x:ℝ):ℂ:=
  (∫ξ,χ (ξ/N)*Complex.exp (Complex.I*((x*ξ+T x*|ξ|^α:ℝ):ℂ))*actualEndpointFourier g ξ)/(2*(Real.pi:ℂ))

theorem actualPhysicalAnnularOperator_eq (α N:ℝ)(T:ℝ→ℝ)(χ:ℝ→ℂ)(g:LinePacket)(x:ℝ):
    actualPhysicalAnnularOperator α N T χ g x=fractionalAnnularPhysical α N T χ g x:=by
  unfold actualPhysicalAnnularOperator fractionalAnnularPhysical angularEvolution actualPhaseEvolution physicalPhaseDensity fractionalPhase
  simp_rw[angularFourier_endpoint_eq]
  rw[←integral_div]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by dsimp only;ring

theorem actual_physical_annular_mass (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀T:ℝ→ℝ,Measurable T→∀N≥1,
      (∀x∈E,|T x|≤1)→∀g:LinePacket,
      (∫x in E,‖actualPhysicalAnnularOperator α N T χ g x‖)≤
        J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(volume.real E)^(1-1/q)*(∫y,‖g y‖^p)^(1/p):=by
  simp_rw[actualPhysicalAnnularOperator_eq]
  exact fractional_annular_physical_mass α p q hα hα1 hExp actual_full_annular_broad_law χ hχ hSupp

theorem actual_physical_annular_weak (α p q:ℝ)(hα:0<α)(hα1:α<1)(hExp:AnnularExponent p q)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hSupp:FractionalAnnularSupport χ):
    ∃J≥0,∀T:ℝ→ℝ,Measurable T→∀N≥1,(∀x,|T x|≤1)→∀g:LinePacket,∀t>0,
      volume {x|t<‖actualPhysicalAnnularOperator α N T χ g x‖}≤
      ENNReal.ofReal ((J*N^(1/p-1/q)*(N^α)^(1/2-1/p)*(∫y,‖g y‖^p)^(1/p)/t)^q):=by
  simp_rw[actualPhysicalAnnularOperator_eq]
  exact fractional_annular_physical_weak α p q hα hα1 hExp actual_full_annular_broad_law χ hχ hSupp
end
end R532
