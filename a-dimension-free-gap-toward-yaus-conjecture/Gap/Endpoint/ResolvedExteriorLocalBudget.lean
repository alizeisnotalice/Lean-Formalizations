module

public import Gap.Endpoint.ActualExteriorSideCosts
public import Gap.Endpoint.ExteriorCostDomination
public import Gap.Endpoint.ResolvedMarkerExteriorControl

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ w : Amb n → ℝ} {A : Amb n → End n} {dw : Amb n → Amb n}

set_option maxHeartbeats 1300000 in
/-- The exact P22 time-slice inequality after inserting the genuine
second marker. Its time-independent terms are multiplied by the positive
values of the two actual marker representatives, ready for Tonelli. -/
theorem resolved_exterior_local_budget (hn : 0 < n) (p : RoundDensityBounds ρ)
    (pair : SmoothPair ρ A) {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (W : Lp ℝ 2 (weighted ρ)) (hW : W =ᵐ[weighted ρ] w)
    (hw : VolumeHOne w dw) (hwB : ∀ᵐ x ∂round n, w x ∈ Icc 0 1)
    (J : RoundDomain n) {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hJ : ∀ᵐ x ∂round n, |roundH2Value J x| ≤ B)
    {XJ : Amb n → ℝ} {dXJ : Amb n → Amb n} (hX : VolumeHOne XJ dXJ)
    (hXB : ∀ᵐ x ∂round n, |XJ x| ≤ M)
    (hCharge : ∀ᵐ x ∂round n, s*roundH2D n J x=ρ x*XJ x) :
    let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
    let f := roundH2Value F
    let dF := roundH2Gradient F
    let dJ := roundH2Gradient J
    let v := exteriorVolumeDensity pair s J
    let e x := 4*weakStressEnergyDensity A dXJ x+(2+4*δ⁻¹^2)*weakStressEnergyDensity A dJ x
    let C := B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*M^2
    s*(∫ x,‖wedgeComponents (dF x) (dJ x)‖^2 ∂round n) ≤
      C*(s*(∫ x,‖dw x‖^2 ∂round n)+(∫ x,weakStressEnergyDensity A dw x ∂weighted ρ))+
      (∫ x,(f x+w x)*v x ∂round n)+∫ x,(f x+w x)*e x ∂weighted ρ := by
  let μ := round n
  let τ := weighted ρ
  let F := (weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm W
  let f := roundH2Value F
  let g := roundH2Value J
  let dF := roundH2Gradient F
  let dJ := roundH2Gradient J
  let XF x := (-δ⁻¹)*(f x-w x)
  let dXF x := (-δ⁻¹) • (dF x-dw x)
  let Z := roundGraphCorrectedTensor A pair.2.1.continuous s
  let N := roundGraphNormalDefect A pair.2.1.continuous s
  let v := exteriorVolumeDensity pair s J
  let e x := 4*weakStressEnergyDensity A dXJ x+(2+4*δ⁻¹^2)*weakStressEnergyDensity A dJ x
  let Ev := ∫ x,‖dw x‖^2 ∂μ
  let Et := ∫ x,weakStressEnergyDensity A dw x ∂τ
  let C := B^2*(2*δ⁻¹+4+16*δ⁻¹^2)+4*M^2
  let k x := f x+w x
  obtain ⟨hXF,hfB,hFq,hXF₂,hFVol,hFInt,hXFInt,hFDef⟩ :=
    resolved_marker_exterior_control hn p pair hs hδ W hW hw hwB
  have hf : AEStronglyMeasurable f μ := Lp.aestronglyMeasurable _
  have hg : AEStronglyMeasurable g μ := Lp.aestronglyMeasurable _
  have hAC := Measure.absolutelyContinuous_of_le_smul p.weighted_le
  have hLm {d : Amb n → Amb n} (hd : MemLp d 2 μ) : MemLp d 2 τ :=
    hd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
  have hF₀ : ∀ᵐ x ∂μ, |f x| ≤ 1 := hfB.mono fun x hx => by
    change |f x| ≤ 1
    rw [abs_of_nonneg hx.1.1]
    exact hx.1.2
  have hFXB : ∀ᵐ x ∂μ, |XF x| ≤ δ⁻¹ := hfB.mono fun _ hx => hx.2
  have hExt := actual_exterior_side_costs hn p pair F J hs zero_le_one hB
    (inv_nonneg.mpr hδ.le) hM hF₀ hJ hXF hX hFXB hXB hFq hCharge
  have hk : AEStronglyMeasurable k μ := hf.add hw.1.aestronglyMeasurable
  have hkB : ∀ᵐ x ∂μ, ‖k x‖ ≤ 2 := by
    filter_upwards [hfB,hwB] with x hx hy
    change ‖f x+w x‖ ≤ 2
    rw [Real.norm_of_nonneg (add_nonneg hx.1.1 hy.1)]
    linarith only [hx.1.2,hy.2]
  have hf₂ : ∀ᵐ x ∂μ, (f x)^2 ≤ 1*k x := by
    filter_upwards [hfB,hwB] with x hx hy
    change (f x)^2 ≤ 1*(f x+w x)
    nlinarith only [mul_nonneg hx.1.1 (sub_nonneg.mpr hx.1.2),hy.1]
  have hFix {d : Amb n → ℝ} (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) :
      (∫ x,(f x)^2*d x ∂μ) ≤ ∫ x,k x*d x ∂μ := by
    have h := integral_squared_multiplier_of_bound hf hk hF₀ hkB hd hd₀ hf₂
    rwa [one_mul] at h
  have hMov {d : Amb n → ℝ} (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) :
      (∫ x,(g x)^2*d x ∂μ) ≤ B^2*(∫ x,d x ∂μ) :=
    (integral_squared_multiplier_le hg hJ hd hd₀).2
  have hFixτ {d : Amb n → ℝ} (hd : Integrable d τ) (hd₀ : ∀ᵐ x ∂τ, 0 ≤ d x) :
      (∫ x,(f x)^2*d x ∂τ) ≤ ∫ x,k x*d x ∂τ := by
    have h := integral_squared_multiplier_of_bound (hf.mono_ac hAC) (hk.mono_ac hAC)
      (hAC.ae_le hF₀) (hAC.ae_le hkB) hd hd₀ (hAC.ae_le hf₂)
    rwa [one_mul] at h
  have hE₀ (d : Amb n → Amb n) : ∀ᵐ x ∂τ, 0 ≤ weakStressEnergyDensity A d x :=
    pair.2.2.1.2.2.2.1.mono fun _ hx => hx.2.2.1 _
  have hD {d : Amb n → Amb n} (hd : MemLp d 2 μ) : Integrable (weakStressEnergyDensity A d) τ :=
    weak_stress_energy_integrable pair (hLm hd)
  have hXJu := hD hX.2.1
  have hXFu := hD hXF.2.1
  have hFiu := hD (Lp.memLp dF)
  have hJiu := hD (Lp.memLp dJ)
  have hA₀ := (integral_squared_multiplier_le (hX.1.aestronglyMeasurable.mono_ac hAC)
    (hAC.ae_le hXB) hFiu (hE₀ dF)).2
  have hA₁ := hFixτ hXJu (hE₀ dXJ)
  have hA₂ := integral_squared_multiplier_of_bound (hXF.1.aestronglyMeasurable.mono_ac hAC)
    (hk.mono_ac hAC) (hAC.ae_le hFXB) (hAC.ae_le hkB) hJiu (hE₀ dJ) (hAC.ae_le hXF₂)
  have hA₃ := (integral_squared_multiplier_le (hg.mono_ac hAC) (hAC.ae_le hJ) hXFu (hE₀ dXF)).2
  have hA₄ := hFixτ hJiu (hE₀ dJ)
  have hA₅ := (integral_squared_multiplier_le (hg.mono_ac hAC) (hAC.ae_le hJ) hFiu (hE₀ dF)).2
  have hT0 : 0 ≤ Et := integral_nonneg_of_ae (hE₀ dw)
  have hV0 : 0 ≤ Ev := integral_nonneg (fun _ => sq_nonneg _)
  have hj₁ : (∫ x,k x*e x ∂τ) =
      4*(∫ x,k x*weakStressEnergyDensity A dXJ x ∂τ)+
        (2+4*δ⁻¹^2)*(∫ x,k x*weakStressEnergyDensity A dJ x ∂τ) := by
    have hi₁ := hXJu.bdd_mul (hk.mono_ac hAC) (hAC.ae_le hkB)
    have hi₂ := hJiu.bdd_mul (hk.mono_ac hAC) (hAC.ae_le hkB)
    have he : (fun x => k x*e x) = fun x => 4*(k x*weakStressEnergyDensity A dXJ x)+
        (2+4*δ⁻¹^2)*(k x*weakStressEnergyDensity A dJ x) := by
      funext x
      unfold e
      ring
    rw [he,integral_add (hi₁.const_mul 4) (hi₂.const_mul _),integral_const_mul,integral_const_mul]
  -- The following comparison groups exactly the fixed and moving
  -- densities occurring on the right of the covariant skew identity.
  let ZF x := ‖Z F x‖^2
  let NF x := ‖N F x‖^2
  let ZJ x := ‖Z J x‖^2
  let NJ x := ‖N J x‖^2
  let DF x := ‖dF x‖^2
  let DJ x := ‖dJ x‖^2
  have hZF : Integrable ZF μ := (Lp.memLp (Z F)).integrable_norm_pow (by norm_num)
  have hNF : Integrable NF μ := (Lp.memLp (N F)).integrable_norm_pow (by norm_num)
  have hZJ : Integrable ZJ μ := (Lp.memLp (Z J)).integrable_norm_pow (by norm_num)
  have hNJ : Integrable NJ μ := (Lp.memLp (N J)).integrable_norm_pow (by norm_num)
  have hDF : Integrable DF μ := (Lp.memLp dF).integrable_norm_pow (by norm_num)
  have hDJ : Integrable DJ μ := (Lp.memLp dJ).integrable_norm_pow (by norm_num)
  have hZv := hFix hZJ (Eventually.of_forall fun _ => sq_nonneg _)
  have hNv := hFix hNJ (Eventually.of_forall fun _ => sq_nonneg _)
  have hGv := hFix hDJ (Eventually.of_forall fun _ => sq_nonneg _)
  have hZu := hMov hZF (Eventually.of_forall fun _ => sq_nonneg _)
  have hNu := hMov hNF (Eventually.of_forall fun _ => sq_nonneg _)
  have hGu := hMov hDF (Eventually.of_forall fun _ => sq_nonneg _)
  have hj₂ : (∫ x,k x*v x ∂μ) =
      (2/s)*((∫ x,k x*ZJ x ∂μ)+(∫ x,k x*NJ x ∂μ))+2*s*(∫ x,k x*DJ x ∂μ) := by
    have hZ := hZJ.bdd_mul hk hkB
    have hN := hNJ.bdd_mul hk hkB
    have hG := hDJ.bdd_mul hk hkB
    have he : (fun x => k x*v x) = fun x => (2/s)*(k x*ZJ x+k x*NJ x)+2*s*(k x*DJ x) := by
      funext x
      unfold v exteriorVolumeDensity ZJ NJ DJ Z N dJ
      ring
    have hVsum : Integrable (fun x => (2/s)*(k x*ZJ x+k x*NJ x)) μ :=
      (hZ.add hN).const_mul _
    rw [he,integral_add hVsum (hG.const_mul _),integral_const_mul,
      integral_const_mul,integral_add hZ hN]
  have hfrozen {d : Amb n → ℝ} (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) :
      Integrable (fun x => (f x)^2*d x) μ :=
    (integral_squared_multiplier_le hf hF₀ hd hd₀).1
  have hmoving {d : Amb n → ℝ} (hd : Integrable d μ) (hd₀ : ∀ᵐ x ∂μ, 0 ≤ d x) :
      Integrable (fun x => (g x)^2*d x) μ :=
    (integral_squared_multiplier_le hg hJ hd hd₀).1
  have hτint {F : Amb n → ℝ} {D : Amb n → Amb n} {L : ℝ}
      (hF : AEStronglyMeasurable F μ) (hFL : ∀ᵐ x ∂μ, |F x| ≤ L) (hD₀ : MemLp D 2 μ) :
      Integrable (fun x => (F x)^2*weakStressEnergyDensity A D x) τ :=
    (integral_squared_multiplier_le (hF.mono_ac hAC) (hAC.ae_le hFL) (hD hD₀) (hE₀ D)).1
  change s*(∫ x,‖wedgeComponents (dF x) (dJ x)‖^2 ∂μ) ≤
      (2/s)*((∫ x,(f x)^2*ZJ x+(g x)^2*ZF x ∂μ)+∫ x,(f x)^2*NJ x+(g x)^2*NF x ∂μ)+
      2*s*(∫ x,(f x)^2*DJ x+(g x)^2*DF x ∂μ)+
      4*(∫ x,(XJ x)^2*weakStressEnergyDensity A dF x+(f x)^2*weakStressEnergyDensity A dXJ x+
        ((XF x)^2*weakStressEnergyDensity A dJ x+(g x)^2*weakStressEnergyDensity A dXF x) ∂τ)+
      2*(∫ x,(f x)^2*weakStressEnergyDensity A dJ x+(g x)^2*weakStressEnergyDensity A dF x ∂τ) at hExt
  have hτ₁ : Integrable (fun x => (XJ x)^2*weakStressEnergyDensity A dF x+
      (f x)^2*weakStressEnergyDensity A dXJ x) τ :=
    (hτint hX.1.aestronglyMeasurable hXB (Lp.memLp dF)).add (hτint hf hF₀ hX.2.1)
  have hτ₂ : Integrable (fun x => (XF x)^2*weakStressEnergyDensity A dJ x+
      (g x)^2*weakStressEnergyDensity A dXF x) τ :=
    (hτint hXF.1.aestronglyMeasurable hFXB (Lp.memLp dJ)).add (hτint hg hJ hXF.2.1)
  have sq (d : Amb n → ℝ) (hd : ∀ x, 0 ≤ d x) : ∀ᵐ x ∂μ, 0 ≤ d x := Eventually.of_forall hd
  rw [integral_add (hfrozen hZJ (sq _ (fun _ => sq_nonneg _)))
      (hmoving hZF (sq _ (fun _ => sq_nonneg _))),
    integral_add (hfrozen hNJ (sq _ (fun _ => sq_nonneg _)))
      (hmoving hNF (sq _ (fun _ => sq_nonneg _))),
    integral_add (hfrozen hDJ (sq _ (fun _ => sq_nonneg _)))
      (hmoving hDF (sq _ (fun _ => sq_nonneg _))),
    integral_add hτ₁ hτ₂,
    integral_add (hτint hX.1.aestronglyMeasurable hXB (Lp.memLp dF)) (hτint hf hF₀ hX.2.1),
    integral_add (hτint hXF.1.aestronglyMeasurable hFXB (Lp.memLp dJ)) (hτint hg hJ hXF.2.1),
    integral_add (hτint hf hF₀ (Lp.memLp dJ)) (hτint hg hJ (Lp.memLp dF))] at hExt
  have hS0 : 0 ≤ s/4*Ev+Et := by positivity
  have hZF' : (2/s)*(B^2*(∫ x,ZF x ∂μ)+B^2*(∫ x,NF x ∂μ)) ≤
      2*B^2*δ⁻¹*(s*Ev+Et) := by
    have hz : ‖Z F‖^2 = ∫ x,ZF x ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
    have hn' : ‖N F‖^2 = ∫ x,NF x ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
    rw [← hz,← hn']
    calc
      _ = 2*B^2*(s⁻¹*(‖Z F‖^2+‖N F‖^2)) := by ring
      _ ≤ 2*B^2*(δ⁻¹*(s/4*Ev+Et)) := mul_le_mul_of_nonneg_left hFDef (by positivity)
      _ = (2*B^2*δ⁻¹)*(s/4*Ev+Et) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hs.le hV0]) (by positivity)
  have hFVol' : (∫ x,DF x ∂μ) ≤ Ev := by
    have he : ‖dF‖^2 = ∫ x,DF x ∂μ := lp_norm_sq_eq_of_ae _ _ EventuallyEq.rfl
    rw [← he]
    exact hFVol
  have hM0 : 0 ≤ (2/s) := by positivity
  have htZ := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hZv hZu) (add_le_add hNv hNu)) hM0
  have htv := mul_le_mul_of_nonneg_left (add_le_add hGv (hGu.trans
    (mul_le_mul_of_nonneg_left hFVol' (sq_nonneg B)))) (by positivity : 0 ≤ 2*s)
  have htE := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (hA₀.trans (mul_le_mul_of_nonneg_left hFInt (sq_nonneg M))) hA₁)
    (add_le_add hA₂ (hA₃.trans (mul_le_mul_of_nonneg_left hXFInt (sq_nonneg B))))) (by norm_num : (0:ℝ) ≤ 4)
  have htF := mul_le_mul_of_nonneg_left (add_le_add hA₄
    (hA₅.trans (mul_le_mul_of_nonneg_left hFInt (sq_nonneg B)))) (by norm_num : (0:ℝ) ≤ 2)
  have hTotal := hExt.trans (add_le_add (add_le_add (add_le_add htZ htv) htE) htF)
  let KZ := ∫ x,k x*ZJ x ∂μ
  let KN := ∫ x,k x*NJ x ∂μ
  let KD := ∫ x,k x*DJ x ∂μ
  let KE := ∫ x,k x*weakStressEnergyDensity A dXJ x ∂τ
  let KG := ∫ x,k x*weakStressEnergyDensity A dJ x ∂τ
  let VFZ := ∫ x,ZF x ∂μ
  let VFN := ∫ x,NF x ∂μ
  let E := s*Ev+Et
  change s*(∫ x,‖wedgeComponents (dF x) (dJ x)‖^2 ∂μ) ≤
    (2/s)*((KZ+B^2*VFZ)+(KN+B^2*VFN))+
      2*s*(KD+B^2*Ev)+4*((M^2*Et+KE)+(δ⁻¹^2*KG+B^2*(4*δ⁻¹^2*Et)))+
      2*(KG+B^2*Et) at hTotal
  have hK : 0 ≤ 4*M^2+16*B^2*δ⁻¹^2 := by positivity
  have hEtE : Et ≤ E := le_add_of_nonneg_left (mul_nonneg hs.le hV0)
  have hMove : 2*s*B^2*Ev+(4*M^2+16*B^2*δ⁻¹^2+2*B^2)*Et ≤
      (4*B^2+16*B^2*δ⁻¹^2+4*M^2)*E := by
    have hSmall := mul_le_mul_of_nonneg_left hEtE hK
    have hExtra : 0 ≤ 2*B^2*E := by unfold E; positivity
    unfold E at hSmall hExtra ⊢
    nlinarith only [hSmall,hExtra]
  change s*(∫ x,‖wedgeComponents (dF x) (dJ x)‖^2 ∂μ) ≤
    C*E+(∫ x,k x*v x ∂μ)+(∫ x,k x*e x ∂τ)
  rw [hj₁,hj₂]
  change _ ≤ C*E+((2/s)*(KZ+KN)+2*s*KD)+(4*KE+(2+4*δ⁻¹^2)*KG)
  change (2/s)*(B^2*VFZ+B^2*VFN) ≤ 2*B^2*δ⁻¹*E at hZF'
  unfold C
  nlinarith only [hTotal,hMove,hZF']

end YauGap.Endpoint
