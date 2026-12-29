module
public import R532.ActualDiagonalGraphBounded
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff Topology
noncomputable section

def DiagonalGraphBound (C:ℕ→ℝ)(c W p q:ℝ)(χ:ℝ→ℂ)(A:ℝ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀G:AnnularGraph E,G.W≤W→∀φ:ℝ→ℝ,
    ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→∀f:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫u in E,‖physicalForward φ G χ f u‖^p)≤A*G.R^(p/2-p/q)*physicalPMass p f

theorem diagonal_graph_of_mass (C:ℕ→ℝ)(c W Q D B H p q J:ℝ)
    (hC:∀j,0≤C j)(hc:0<c)(hW:1≤W)(hQ:1≤Q)(hQL:cubicRetainFactor C≤Q)(hD:0≤D)
    (hp:2≤p)(hpq:p<q)(hJ:0≤J)(χ:CubicCutoff D B H)(hMass:ChartMassBound C c W p q χ.χ J):
    ∃A≥0,DiagonalGraphBound C c W p q χ.χ A:=by
  obtain ⟨A,hA,hBound⟩:=diagonal_graph_bounded_output C c W Q D B H p q J hC hc hW hQ hQL hD hp hpq hJ χ hMass
  refine ⟨A,hA,?_⟩
  intro E hE hVol G hGW φ hφ hφM hComp f hf
  let P:=annularPhaseOfClass C c φ hc hφ
  let S:=fun n:ℕ=>E∩{u:ℝ | |G.X u|≤(n:ℝ)}
  have hSub:∀n,S n⊆E:=fun _=>inter_subset_left
  have hAbs:Measurable (fun u=>|G.X u|):=by simpa [Real.norm_eq_abs] using G.hX.norm
  have hSm:∀n,MeasurableSet (S n):=fun n=>hE.inter (hAbs measurableSet_Iic)
  have hMono:Monotone S:=by
    intro n k h u hu
    have H:|G.X u|≤(n:ℝ):=hu.2
    exact ⟨hu.1,H.trans (by exact_mod_cast h)⟩
  have hCover:(⋃n,S n)=E:=by
    ext u
    constructor
    · intro hu
      obtain ⟨n,hn⟩:=mem_iUnion.mp hu
      exact hn.1
    · intro hu
      obtain ⟨n,hn⟩:=exists_nat_gt |G.X u|
      exact mem_iUnion.mpr ⟨n,hu,hn.le⟩
  have hI:=diagonalForward_power_integrable hVol P G D B H hD χ hφM f p (by linarith)
  have hIL:IntegrableOn (fun u=>‖physicalForward φ G χ.χ f u‖^p) (⋃n,S n):=by rw[hCover];exact hI
  have HT:=tendsto_setIntegral_of_monotone hSm hMono hIL
  rw[hCover] at HT
  apply le_of_tendsto HT
  filter_upwards [] with n
  let G':=G.restrictGraph (hSub n)
  exact hBound (S n) (hSm n) (ne_top_of_le_ne_top hVol (measure_mono (hSub n))) G' hGW φ hφ hφM hComp f hf n (fun u hu=>hu.2)

theorem diagonal_graph_of_broad (C:ℕ→ℝ)(c W p q:ℝ)(hc:0<c)(hW:1≤W)(hExp:AnnularExponent p q)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hBroad:AnnularBroadLaw C c)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hBand:∀ξ∉Icc (-9/8:ℝ) (9/8),χ ξ=0):
    ∃A≥0,DiagonalGraphBound C c W p q χ A:=by
  obtain ⟨J,hJ,hM⟩:=chart_mass_of_broad C c W p q hc hW hExp hC hC₀ hC₁ hBroad χ hχ hBand
  obtain ⟨D,B,H,hD,hB,hH,_,hQ⟩:=cubic_cutoff_bounds χ hχ hBand
  obtain ⟨χ₁,hχ₁⟩:=hQ D le_rfl B le_rfl H le_rfl
  have hp:2≤p:=(annularExponent_bounds hExp).1
  have hpq:p<q:=by
    rcases hExp with ⟨hp,hp3,rfl⟩|⟨rfl,hq⟩
    · apply (lt_div_iff₀ (by linarith:0<p-1)).mpr
      nlinarith[mul_pos (show 0<p by linarith) (show 0<3-p by linarith)]
    · exact hq
  let Q:=max 1 (cubicRetainFactor C)
  rw[←hχ₁] at hM ⊢
  exact diagonal_graph_of_mass C c W Q D B H p q J hC hc hW (le_max_left _ _) (le_max_right _ _) hD.le hp hpq hJ χ₁ hM
end
end R532
