module
public import R551.ActualImplantRecursion
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem modulated_eL2 {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (μ : Measure (Space d)) (hμ : μ≤volume) (ξ : Space d) :
    eL2 (modulatedSignal f ξ) μ=eL2 f μ := by
  apply eLpNorm_congr_norm_ae
    ((modulatedSignal_memLp hf ξ).mono_measure hμ).aestronglyMeasurable
    (hf.mono_measure hμ).aestronglyMeasurable
  exact ae_of_all _ (fun t=>by rw [modulatedSignal,norm_mul,angularModulation_norm,mul_one])

theorem norm_integral_modulated_bound {d : ℕ} {f g : Space d→ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (μ : Measure (Space d)) (hμ : μ≤volume) (ξ : Space d) :
    ‖∫ t, f t*g t*angularModulation ξ t ∂μ‖ ≤ (eL2 f μ).toReal*(eL2 g μ).toReal := by
  simp_rw [mul_assoc]
  exact (eL2_norm_integral_mul (hf.mono_measure hμ)
    ((modulatedSignal_memLp hg ξ).mono_measure hμ)).trans_eq (by rw [modulated_eL2 hg μ hμ ξ])

theorem integral_modulated_integrable {d : ℕ} {f g : Space d→ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (ξ : Space d) :
    Integrable (fun t=>f t*g t*angularModulation ξ t) := by
  have h := hf.integrable_mul (modulatedSignal_memLp hg ξ)
  convert h using 1
  funext t
  simp [modulatedSignal,mul_assoc]

theorem eL2_toReal_mono_measure {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    {μ : Measure (Space d)} (hμ : μ≤volume) :
    (eL2 f μ).toReal ≤ (eL2 f volume).toReal :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμ)

theorem implant_alpha_le {d : ℕ} (P : ImplantConfig d) (j : ℕ) : P.α j≤P.η := by
  have h := stageAllowance_geometric P.N P.C P.η 0 j
  simp only [zero_add] at h
  calc
    _ ≤ P.B j := by
      unfold ImplantConfig.α ImplantConfig.B stageAmplitude
      apply div_le_self (P.Bpos j).le
      have hN : 0≤(P.N j:ℝ) := Nat.cast_nonneg _
      nlinarith [P.Cnonneg,mul_nonneg hN P.Cnonneg]
    _ ≤ P.η*(1/2:ℝ)^j := h
    _ ≤ _ := mul_le_of_le_one_right P.ηpos.le
      (pow_le_one₀ (by norm_num) (by norm_num))

theorem implant_normalized_error {d : ℕ} (P : ImplantConfig d) (w₀ : ImplantConfig.RawL2 d)
    {f : Space d→ℂ} (hf : MemLp f 2 volume) {K s : ℝ} (hK : 0<K) (hs : 0<s)
    (hTail : ∀ R : ℕ, (eL2 f (volume.restrict (outside R))).toReal≤K*P.ε R^s)
    (j : ℕ) (i : Fin (P.N j)) (z : Space d×Space d)
    (hx : ‖z.1-P.X w₀ j i‖<1/(j+1:ℝ)) (hj : 1/(j+1:ℝ)≤s) :
    ‖actualSTFT (P.window w₀) f z/(P.α j:ℂ)-
      ∫ t, f t*P.U j (t-z.1+P.X w₀ j i)*angularModulation z.2 t‖ ≤
        (2*(eL2 f volume).toReal+K*((eL2 (P.window w₀) volume).toReal+2*P.η*P.C))/(j+1:ℝ) := by
  let α := P.α j
  have hα : 0<α := P.αpos j
  let w (t : Space d) := P.window w₀ (t-z.1)
  let u (t : Space d) := P.U j (t-(z.1-P.X w₀ j i))
  have huEq (t : Space d) : u t=P.U j (t-z.1+P.X w₀ j i) := by dsimp [u]; congr 1; abel
  let E := w-(α:ℂ) • u
  have hw : MemLp w 2 volume := memLp_translated (P.window_memLp w₀) _
  have hu : MemLp u 2 volume := memLp_translated (P.UmemLp j) _
  have hE : MemLp E 2 volume := hw.sub (hu.const_smul _)
  let μ := volume.restrict (inside (d:=d) (P.R j))
  let ν := volume.restrict (outside (d:=d) (P.R j))
  have hInside : (eL2 E μ).toReal ≤ 2*α/(j+1:ℝ) := by
    have he : E=fun t=>P.window w₀ (t-z.1)-(P.α j:ℂ)*P.U j (t-z.1+P.X w₀ j i) := by
      funext t
      simp [E,w,huEq,α]
    rw [he]
    have h := P.window_isolated w₀ j i z.1 hx
    have ht := ENNReal.toReal_mono (by simp : ENNReal.ofReal (2*P.α j/(j+1:ℝ))≠⊤) h
    rw [ENNReal.toReal_ofReal (by positivity [P.αpos j])] at ht
    exact ht
  have hOutside : (eL2 E ν).toReal ≤ (eL2 (P.window w₀) volume).toReal+2*P.η*P.C := by
    have h1 : eL2 E volume ≤ eL2 w volume+ eL2 ((α:ℂ) • u) volume := eLpNorm_sub_le (by norm_num)
    have hw' : eL2 w volume=eL2 (P.window w₀) volume := eL2_shift (P.window_memLp w₀).aestronglyMeasurable _
    have hu' : eL2 u volume=eL2 (P.U j) volume := eL2_shift (P.UmemLp j).aestronglyMeasurable _
    have h2 : eL2 ((α:ℂ) • u) volume ≤ ENNReal.ofReal (2*P.η*P.C) := by
      unfold eL2
      rw [eLpNorm_const_smul,←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα]
      change ENNReal.ofReal α * eL2 u volume ≤ _
      rw [hu',show (2*P.η*P.C)=P.η*(2*P.C) by ring,ENNReal.ofReal_mul P.ηpos.le]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (implant_alpha_le P j)) (stageTest_budget P.a j)
    have h3 := (eLpNorm_mono_measure E (show ν≤volume from Measure.restrict_le_self)).trans
      (h1.trans (add_le_add (le_of_eq hw') h2))
    have hfinite : eL2 (P.window w₀) volume+ENNReal.ofReal (2*P.η*P.C)≠⊤ :=
      ENNReal.add_ne_top.mpr ⟨(P.window_memLp w₀).eLpNorm_ne_top,by simp⟩
    have h4 := ENNReal.toReal_mono hfinite h3
    have hW : eL2 (P.window w₀) volume≠⊤ := (P.window_memLp w₀).eLpNorm_ne_top
    rwa [ENNReal.toReal_add hW (by simp),
      ENNReal.toReal_ofReal (by positivity [P.ηpos,P.Cnonneg])] at h4
  have htail' : (eL2 f ν).toReal ≤ K*α/(j+1:ℝ) := by
    have h := P.Rspec j
    have hpow := Real.rpow_le_rpow_of_exponent_ge (P.εpos _) h.2.1.le hj
    exact (hTail _).trans (by
      calc
        _ ≤ K*(P.ε (P.R j)^(1/(j+1:ℝ))) := by gcongr
        _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h.2.2.le hK.le)
  have hsplit : (∫ t, f t*E t*angularModulation z.2 t) =
      (∫ t, f t*E t*angularModulation z.2 t ∂μ)+(∫ t,f t*E t*angularModulation z.2 t ∂ν) := by
    have h := integral_add_compl (inside_measurable (P.R j)) (integral_modulated_integrable hf hE z.2)
    rw [outside_compl] at h
    exact h.symm
  have hI : ‖∫ t,f t*E t*angularModulation z.2 t ∂μ‖ ≤
      (eL2 f volume).toReal*(2*α/(j+1:ℝ)) :=
    (norm_integral_modulated_bound hf hE μ Measure.restrict_le_self z.2).trans
      (mul_le_mul (eL2_toReal_mono_measure hf Measure.restrict_le_self) hInside ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hO : ‖∫ t,f t*E t*angularModulation z.2 t ∂ν‖ ≤
      K*α/(j+1:ℝ)*((eL2 (P.window w₀) volume).toReal+2*P.η*P.C) :=
    (norm_integral_modulated_bound hf hE ν Measure.restrict_le_self z.2).trans
      (mul_le_mul htail' hOutside ENNReal.toReal_nonneg (by positivity))
  have heq : (∫ t, f t*E t*angularModulation z.2 t) =
      actualSTFT (P.window w₀) f z-(α:ℂ)*(∫ t, f t*u t*angularModulation z.2 t) := by
    have hi := integral_modulated_integrable hf hw z.2
    have hj := (integral_modulated_integrable hf hu z.2).const_mul (α:ℂ)
    change _ = (∫ t, f t*w t*angularModulation z.2 t)-(α:ℂ)*(∫ t, f t*u t*angularModulation z.2 t)
    rw [←integral_const_mul,←integral_sub hi hj]
    apply integral_congr_ae
    filter_upwards with t
    simp [E,actualSTFT,w]
    ring
  have hadd : ‖∫ t, f t*E t*angularModulation z.2 t‖ ≤
      (eL2 f volume).toReal*(2*α/(j+1:ℝ))+
      K*α/(j+1:ℝ)*((eL2 (P.window w₀) volume).toReal+2*P.η*P.C) := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hI hO)
  have hα' : (α:ℂ)≠0 := by exact_mod_cast hα.ne'
  have he' : actualSTFT (P.window w₀) f z/(α:ℂ)-
      (∫ t,f t*u t*angularModulation z.2 t) =
      (∫ t,f t*E t*angularModulation z.2 t)/(α:ℂ) := by
    rw [heq]
    field_simp
  simp_rw [←huEq]
  change ‖actualSTFT (P.window w₀) f z/(α:ℂ)-_‖≤_
  rw [he',norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hα]
  apply (div_le_iff₀ hα).mpr
  exact hadd.trans_eq (by ring)

end R551
