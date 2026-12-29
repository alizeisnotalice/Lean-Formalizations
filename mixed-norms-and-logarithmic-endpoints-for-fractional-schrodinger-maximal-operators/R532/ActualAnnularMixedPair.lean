module
public import R532.ActualAnnularMixedCutoff

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection R532.AnnularPhase
open scoped ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def AnnularBroadLaw (C:ℕ→ℝ)(c:ℝ):Prop:=
  ∀d ζ:ℝ,0<d→0<ζ→∃b>0,∃Cb>0,∃K₀:ℝ,∀K≥K₀,AnnularGraph.SharpBroadAt C d b Cb c ζ K

def MixedPairBound (C:ℕ→ℝ)(c W p η J:ℝ)(χ ψ:ℝ→ℂ):Prop:=
  ∀(E:Set ℝ),MeasurableSet E→volume E≠⊤→∀(G:AnnularGraph E),G.W≤W→
    ∀φ:ℝ→ℝ,ActualCFJLZPhaseClass C c φ→Measurable φ→G.phaseCompatible φ→
    ∀f g:LineL2,MemLp (f:ℝ→ℂ) (ENNReal.ofReal p)→MemLp (g:ℝ→ℂ) (ENNReal.ofReal p)→
      (∫u in E,min ‖physicalForward φ G χ f u‖ ‖physicalForward φ G ψ g u‖)≤
        J*G.R^(1/2-1/p)*min (volume.real E) ((volume.real E)^((1+1/p)/2-η))*(physicalPNorm p f+physicalPNorm p g)

theorem mixed_pair_of_broad (C:ℕ→ℝ)(c W p a b:ℝ)(hc:0<c)(hW:1≤W)(hp:2≤p)(hp3:p<3)
    (hC:∀j,0≤C j)(hC₀:9*C 2/2≤C 0)(hC₁:3*C 2≤C 1)(hBroad:AnnularBroadLaw C c)
    (ha:|a|≤3/4)(hb:|b|≤3/4)(hab:1≤b-a):
    ∃η>0,η<(1+1/p)/2-(1-1/p)∧∃J≥0,MixedPairBound C c W p η J (mixedCutoff a) (mixedCutoff b):=by
  obtain ⟨D₁,B₁,H₁,hD₁,hB₁,hH₁,_,hQa⟩:=cubic_cutoff_bounds (mixedCutoff a) (mixedCutoff_smooth a) (mixedCutoff_band a ha)
  obtain ⟨D₂,B₂,H₂,hD₂,hB₂,hH₂,_,hQb⟩:=cubic_cutoff_bounds (mixedCutoff b) (mixedCutoff_smooth b) (mixedCutoff_band b hb)
  let D:=max D₁ D₂
  let B:=max B₁ B₂
  let H:=max H₁ H₂
  have hD:0<D:=hD₁.trans_le (le_max_left _ _)
  have hB:0≤B:=hB₁.trans (le_max_left _ _)
  obtain ⟨χ,hχ⟩:=hQa D (le_max_left _ _) B (le_max_left _ _) H (le_max_left _ _)
  obtain ⟨ψ,hψ⟩:=hQb D (le_max_right _ _) B (le_max_right _ _) H (le_max_right _ _)
  obtain ⟨b₂,hb₂,Cb₂,hCb₂,K₂,hAt₂⟩:=hBroad (1/48) (1/1600) (by norm_num) (by norm_num)
  have ha':-(3/4)≤a∧a≤3/4:=abs_le.mp ha
  have hb':-(3/4)≤b∧b≤3/4:=abs_le.mp hb
  obtain ⟨η₀,hη₀,J₂,hJ₂,hGain⟩:=separated_mass_gain_physical C c W D B H (1/48) b₂ Cb₂ (1/1600) K₂ (c/4)
    hc hW hD hB (by norm_num) (by norm_num) hb₂ hCb₂ (by norm_num) (by norm_num) (by positivity) hAt₂ χ ψ
    (a-3/8) (a+3/8) (b-3/8) (b+3/8) (by linarith[ha'.1]) (by linarith[ha'.2]) (by linarith)
    (by linarith[hb'.1]) (by linarith[hb'.2]) (by linarith) (by rw[hχ];exact mixedCutoff_ioc a)
    (by rw[hψ];exact mixedCutoff_ioc b)
  obtain ⟨η,hη,hηA,hExp⟩:=mixed_crossing_exponents p η₀ hp hp3 hη₀.1
  let ε:=min (η/2) (1/40)
  have hε:0<ε:=lt_min (by positivity) (by norm_num)
  have hε1:ε<1/20:=(min_le_right _ _).trans_lt (by norm_num)
  have hεη:ε<η:=(min_le_left _ _).trans_lt (by linarith)
  obtain ⟨b₃,hb₃,Cb₃,hCb₃,K₃,hAt₃⟩:=hBroad (ε/8) (ε/20000) (by positivity) (by positivity)
  obtain ⟨J₃,hJ₃,hM₃⟩:=cubic_global_mass_of_broad C c W (ε/8) b₃ Cb₃ (ε/20000) ε K₃
    hC hC₀ hC₁ hc hW (by positivity) (by linarith) hb₃ hCb₃ (by positivity) (by linarith) hε hε1 hAt₃ χ.χ χ.smooth χ.band
  obtain ⟨L₃,hL₃,hM₃'⟩:=cubic_global_mass_of_broad C c W (ε/8) b₃ Cb₃ (ε/20000) ε K₃
    hC hC₀ hC₁ hc hW (by positivity) (by linarith) hb₃ hCb₃ (by positivity) (by linarith) hε hε1 hAt₃ ψ.χ ψ.smooth ψ.band
  obtain ⟨U,hU,hSup⟩:=cubic_global_sup C c hC χ.χ χ.smooth χ.band
  obtain ⟨V,hV,hSup'⟩:=cubic_global_sup C c hC ψ.χ ψ.smooth ψ.band
  let K:=D^(6/p-2)*((U+1)^(3-6/p)+(V+1)^(3-6/p))
  let J:=J₂^(6/p-2)*(3*J₃*L₃)^(3-6/p)+K^2
  refine ⟨η,hη,hηA,K+Real.sqrt J,by unfold K J;positivity,?_⟩
  rw[←hχ,←hψ]
  intro E hE hVol G hGW φ hφ hφM hComp f g hf hg
  have hSep:∀x∈Icc (a-3/8) (a+3/8),∀y∈Icc (b-3/8) (b+3/8),c/4≤|deriv φ x-deriv φ y|:=by
    intro x hx y hy
    have H:=mixedDerivative_separation C c hc φ hφ x y ⟨by linarith[hx.1,ha'.1],by linarith[hx.2,ha'.2]⟩
      ⟨by linarith[hy.1,hb'.1],by linarith[hy.2,hb'.2]⟩ (by linarith[hx.2,hy.1])
    have H1: c*(1/4)≤|deriv φ x-deriv φ y|:=(mul_le_mul_of_nonneg_left (show (1/4:ℝ)≤y-x by linarith[hx.2,hy.1]) hc.le).trans H
    convert H1 using 1 <;> ring
  have hR:0≤G.R:=by linarith[G.hR]
  have hS:∀f:LineL2,MemLp (f:ℝ→ℂ) 3→∀u∈E,‖physicalForward φ G χ.χ f u‖≤(U+1)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    intro f hf u hu
    exact (hSup E G φ hφ hφM hc f hf u hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _))
  have hS':∀f:LineL2,MemLp (f:ℝ→ℂ) 3→∀u∈E,‖physicalForward φ G ψ.χ f u‖≤(V+1)*G.R^(1/6:ℝ)*(cubicInputMass f)^(1/3:ℝ):=by
    intro f hf u hu
    exact (hSup' E G φ hφ hφM hc f hf u hu).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (Real.rpow_nonneg (cubicInputMass_nonneg f) _))
  exact physical_mixed_min_at hE hVol C c W ε hc hε hε1 G hGW φ hφ hφM hComp D B H hD χ ψ p η η₀ J₂ J₃ L₃ (U+1) (V+1)
    hp hp3 hη hη₀.1 hJ₂ hJ₃.le hL₃.le (by linarith) (by linarith) (hExp ε hε hεη)
    (hGain E hE hVol G hGW φ hφ hφM hSep) hM₃ hM₃' hS hS' f g hf hg

end
end R532
