module
public import R532.ActualCFJLZParabolaDecoupling

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

/-- The exact finite weighted Hölder step used in CFJLZ (2.26).
Two Cauchy-Schwarz inequalities give the cube without taking
fractional powers of any zero summand. -/
theorem weighted_cube {ι:Type*}(s:Finset ι)(a w:ι → ℝ)
    (ha:∀i ∈ s,0 ≤ a i)(hw:∀i ∈ s,0 <w i):
    (∑i ∈ s,a i)^3 ≤ (∑i ∈ s,w i)^2*∑i ∈ s,a i^3/(w i)^2:=by
  let U:=∑i ∈ s,a i
  let V:=∑i ∈ s,w i
  let Z:=∑i ∈ s,a i^3/(w i)^2
  have hU:0 ≤ U:=Finset.sum_nonneg ha
  have hV:0 ≤ V:=Finset.sum_nonneg fun i hi=>(hw i hi).le
  have hZ:0 ≤ Z:=Finset.sum_nonneg fun i hi=>div_nonneg (pow_nonneg (ha i hi) _) (sq_nonneg _)
  have h₁:U^2 ≤ V*(∑i ∈ s,a i^2/w i):=by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · exact fun i hi=>(hw i hi).le
    · exact fun i hi=>div_nonneg (sq_nonneg _) (hw i hi).le
    · intro i hi
      field_simp [(hw i hi).ne'] <;> rfl
  have h₂:(∑i ∈ s,a i^2/w i)^2 ≤ U*Z:=by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul s
    · exact ha
    · exact fun i hi=>div_nonneg (pow_nonneg (ha i hi) _) (sq_nonneg _)
    · intro i hi
      field_simp [(hw i hi).ne'] <;> ring_nf <;> exact le_rfl
  have hh:U^4 ≤ U*(V^2*Z):=by
    calc
      _=(U^2)^2:=by ring
      _ ≤ (V*∑i ∈ s,a i^2/w i)^2:=pow_le_pow_left₀ (sq_nonneg _) h₁ _
      _=V^2*(∑i ∈ s,a i^2/w i)^2:=by ring
      _ ≤ V^2*(U*Z):=mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _=_:=by ring
  by_cases he:U=0
  · change U^3 ≤ V^2*Z
    rw [he,zero_pow (by norm_num)]
    exact mul_nonneg (sq_nonneg _) hZ
  · have hp:0 <U:=lt_of_le_of_ne hU (Ne.symm he)
    change U^3 ≤ V^2*Z
    apply le_of_mul_le_mul_left _ hp
    convert hh using 1 <;> ring

/-- Nonnegative actual sixth-power density and inverse-square weight.
The ENNReal formulation makes Tonelli valid without a prior integrability
assumption on the reciprocal-weight energy. -/
def sixthDensity (f:Plane → ℂ)(x:Plane):ℝ≥0∞:=ENNReal.ofReal (‖f x‖^6)

def weightInv (P:Plane → ℝ)(x:Plane):ℝ≥0∞:=ENNReal.ofReal (1/(P x)^2)

def weightedSix (f:Plane → ℂ)(P:Plane → ℝ):ℝ≥0∞:=
  ∫⁻x,sixthDensity f x*weightInv P x

def localSix (ψ f:Plane → ℂ)(u:Plane):ℝ≥0∞:=
  ∫⁻x,sixthDensity ψ (x-u)*sixthDensity f x

def kernelWeight (ψ:Plane → ℂ)(P:Plane → ℝ)(x:Plane):ℝ≥0∞:=
  ∫⁻u,sixthDensity ψ (x-u)*weightInv P u

theorem sixthDensity_measurable {f:Plane → ℂ}(h:Measurable f):Measurable (sixthDensity f):=by
  unfold sixthDensity; fun_prop

theorem weightInv_measurable {P:Plane → ℝ}(h:Measurable P):Measurable (weightInv P):=by
  unfold weightInv; fun_prop

theorem localSix_measurable {ψ f:Plane → ℂ}(hψ:Measurable ψ)(hf:Measurable f):
    Measurable (localSix ψ f):=by
  unfold localSix
  have hm:Measurable (fun p:Plane×Plane=>sixthDensity ψ (p.2-p.1)*sixthDensity f p.2):=
    (sixthDensity_measurable hψ |>.comp (measurable_snd.sub measurable_fst)).mul
      ((sixthDensity_measurable hf).comp measurable_snd)
  exact Measurable.lintegral_prod_right' hm

theorem kernelWeight_measurable {ψ:Plane → ℂ}{P:Plane → ℝ}(hψ:Measurable ψ)(hP:Measurable P):
    Measurable (kernelWeight ψ P):=by
  unfold kernelWeight
  have hm:Measurable (fun p:Plane×Plane=>sixthDensity ψ (p.1-p.2)*weightInv P p.2):=
    (sixthDensity_measurable hψ |>.comp (measurable_fst.sub measurable_snd)).mul
      ((weightInv_measurable hP).comp measurable_snd)
  exact Measurable.lintegral_prod_right' hm

theorem localSix_packet (ψ f:Packet)(u:Plane):
    localSix ψ f u=ENNReal.ofReal (energy6 (packetMul (ψ.compSubConstCLM ℂ u) f)):=by
  unfold localSix energy6
  rw [ofReal_integral_eq_lintegral_ofReal (packet_pow_integrable _ (by norm_num))
    (ae_of_all _ fun x=>pow_nonneg (norm_nonneg _) _)]
  apply lintegral_congr
  intro x
  simp [sixthDensity,ENNReal.ofReal_mul,pow_nonneg (norm_nonneg _) _,mul_pow]

/-- Actual Tonelli identity for the localized L6 energy and weight. -/
theorem weighted_localSix_tonelli {ψ f:Plane → ℂ}{P:Plane → ℝ}
    (hψ:Measurable ψ)(hf:Measurable f)(hP:Measurable P):
    (∫⁻u,localSix ψ f u*weightInv P u)=∫⁻x,sixthDensity f x*kernelWeight ψ P x:=by
  have hψ':=sixthDensity_measurable hψ
  have hf':=sixthDensity_measurable hf
  have hP':=weightInv_measurable hP
  let g:=fun u x:Plane=>sixthDensity ψ (x-u)*sixthDensity f x*weightInv P u
  have hg:Measurable (Function.uncurry g):=
    ((hψ'.comp (measurable_snd.sub measurable_fst)).mul (hf'.comp measurable_snd)).mul (hP'.comp measurable_fst)
  calc
    _ = ∫⁻u,∫⁻x,g u x:=by
      apply lintegral_congr
      intro u
      unfold localSix g
      have hm:Measurable (fun x:Plane=>sixthDensity ψ (x-u)*sixthDensity f x):=
        (hψ'.comp (measurable_id.sub measurable_const)).mul hf'
      exact (lintegral_mul_const (weightInv P u) hm).symm
    _ = ∫⁻x,∫⁻u,g u x:=lintegral_lintegral_swap hg.aemeasurable
    _ = _:=by
      apply lintegral_congr
      intro x
      unfold g kernelWeight
      have hm:Measurable (fun u:Plane=>sixthDensity ψ (x-u)*weightInv P u):=
        (hψ'.comp (measurable_const.sub measurable_id)).mul hP'
      rw [←lintegral_const_mul (sixthDensity f x) hm]
      apply lintegral_congr
      intro u
      ac_rfl

/-- Actual lower and upper kernel comparisons transfer to localized
energy integrals by Tonelli. -/
theorem weighted_localSix_lower {ψ f:Plane → ℂ}{P:Plane → ℝ}
    (hψ:Measurable ψ)(hf:Measurable f)(hP:Measurable P)(l:ℝ≥0∞)
    (hl:∀x,l*weightInv P x ≤ kernelWeight ψ P x):
    l*weightedSix f P  ≤  ∫⁻u,localSix ψ f u*weightInv P u:=by
  have hm:Measurable (fun x:Plane=>sixthDensity f x*weightInv P x):=
    (sixthDensity_measurable hf).mul (weightInv_measurable hP)
  rw [weighted_localSix_tonelli hψ hf hP,weightedSix,←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  calc
    _ = sixthDensity f x*(l*weightInv P x):=by ac_rfl
    _  ≤  _:=mul_le_mul_right (hl x) _

theorem weighted_localSix_upper {ψ f:Plane → ℂ}{P:Plane → ℝ}
    (hψ:Measurable ψ)(hf:Measurable f)(hP:Measurable P)(U:ℝ≥0∞)
    (hu:∀x,kernelWeight ψ P x ≤ U*weightInv P x):
    (∫⁻u,localSix ψ f u*weightInv P u) ≤ U*weightedSix f P:=by
  have hm:Measurable (fun x:Plane=>sixthDensity f x*weightInv P x):=
    (sixthDensity_measurable hf).mul (weightInv_measurable hP)
  rw [weighted_localSix_tonelli hψ hf hP,weightedSix,←lintegral_const_mul _ hm]
  apply lintegral_mono
  intro x
  calc
    _  ≤  sixthDensity f x*(U*weightInv P x):=mul_le_mul_right (hu x) _
    _ = _:=by ac_rfl

/-- Complete genuine weighted Tonelli receiver, before the phase/Taylor
and concrete kernel comparability hypotheses are discharged. -/
theorem weighted_local_recursion {ι:Type*}(s:Finset ι)(Y:ι → Plane → ℂ)
    (Z ψ:Plane → ℂ)(N:Plane → ℝ)(W:ι → Plane → ℝ)
    (hY:∀i ∈ s,Measurable (Y i))(hZ:Measurable Z)(hψ:Measurable ψ)
    (hN:Measurable N)(hW:∀i ∈ s,Measurable (W i))
    {l U K:ℝ≥0∞}
    (hl:∀x,l*weightInv N x ≤ kernelWeight ψ N x)
    (hu:∀i ∈ s,∀x,kernelWeight ψ (W i) x ≤ U*weightInv (W i) x)
    (hlocal:∀u,localSix ψ Z u*weightInv N u ≤ 
      K*∑i ∈ s,localSix ψ (Y i) u*weightInv (W i) u):
    l*weightedSix Z N ≤ K*U*∑i ∈ s,weightedSix (Y i) (W i):=by
  have hm:∀i ∈ s,Measurable (fun u=>localSix ψ (Y i) u*weightInv (W i) u):=
    fun i hi=>(localSix_measurable hψ (hY i hi)).mul (weightInv_measurable (hW i hi))
  calc
    _  ≤  ∫⁻u,localSix ψ Z u*weightInv N u:=weighted_localSix_lower hψ hZ hN l hl
    _  ≤  ∫⁻u,K*∑i ∈ s,localSix ψ (Y i) u*weightInv (W i) u:=lintegral_mono hlocal
    _ = K*∑i ∈ s,(∫⁻u,localSix ψ (Y i) u*weightInv (W i) u):=by
      rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ hm),lintegral_finsetSum _ hm]
    _  ≤  K*∑i ∈ s,U*weightedSix (Y i) (W i):=
      by gcongr with i hi; exact weighted_localSix_upper hψ (hY i hi) (hW i hi) U (hu i hi)
    _ = _:=by rw [←Finset.mul_sum,mul_assoc]

end
end R532.Decoupling
