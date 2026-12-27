module
public import R551.ActualGaussianPolarization
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ENNReal ComplexConjugate

theorem inner_fiber_null {d : ℕ} {v : Space d} (hv : v≠0) (c : ℝ) :
    volume {u : Space d | ⟪v,u⟫=c}=0 := by
  let L := innerₗ (Space d) v
  let u₀ := (c/‖v‖^2) • v
  have hu₀ : L u₀=c := by
    change ⟪v,u₀⟫=c
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hv]
  have hk : L.ker≠⊤ := by
    intro h
    have hmem : v∈L.ker := by rw [h]; exact Submodule.mem_top
    change L v=0 at hmem
    change ⟪v,v⟫=0 at hmem
    rw [real_inner_self_eq_norm_sq] at hmem
    exact hv (norm_eq_zero.mp (by nlinarith))
  have hset : {u : Space d | ⟪v,u⟫=c} = (fun u => u+(-u₀)) ⁻¹' ↑L.ker := by
    ext u
    change (L u = c) ↔ L (u+(-u₀))=0
    rw [map_add,map_neg,hu₀,←sub_eq_add_neg,sub_eq_zero]
  rw [hset,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume _ hk

theorem angular_frequency_nondegenerate {d : ℕ} {v : Space d} (hv : v≠0) (t : Space d) :
    ∀ᵐ u ∂volume, Real.sin ⟪v,t-u⟫≠0 := by
  have hnull (k : ℤ) : volume {u : Space d | ⟪v,u⟫=⟪v,t⟫-(k:ℝ)*Real.pi}=0 :=
    inner_fiber_null hv _
  rw [ae_iff]
  apply measure_mono_null _ (measure_iUnion_null_iff.mpr hnull)
  intro u hu
  have hz : Real.sin ⟪v,t-u⟫=0 := not_ne_iff.mp hu
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hz
  refine mem_iUnion.mpr ⟨k,?_⟩
  rw [inner_sub_right] at hk
  change ⟪v,u⟫=⟪v,t⟫-(k:ℝ)*Real.pi
  linarith

def modulatedSignal {d : ℕ} (f : Space d→ℂ) (η : Space d) : Space d→ℂ :=
  fun t => f t*angularModulation η t

theorem modulatedSignal_memLp {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (η : Space d) : MemLp (modulatedSignal f η) 2 volume := by
  apply hf.norm.mono (hf.aestronglyMeasurable.mul (angularModulation_continuous η).aestronglyMeasurable)
  exact ae_of_all _ (fun t => by change ‖f t*angularModulation η t‖≤‖‖f t‖‖; rw [norm_mul,angularModulation_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])

theorem modulated_rank_eq {d : ℕ} (f g : Space d→ℂ) (η t u : Space d) :
    realRankKernel (modulatedSignal f η) (modulatedSignal g η) t u =
      ((f t*conj (f u)-g t*conj (g u)) * angularModulation η (t-u)).re := by
  have hmod : angularModulation η t*conj (angularModulation η u)=angularModulation η (t-u) := by
    unfold angularModulation
    rw [←Complex.exp_conj,←Complex.exp_add,inner_sub_right]
    congr 1
    simp
    ring
  unfold realRankKernel modulatedSignal
  rw [map_mul,map_mul]
  congr 1
  rw [←hmod]
  ring

theorem two_real_rows {a b : ℝ} {z : ℂ} (hs : Real.sin (a-b)≠0)
    (ha : (z*Complex.exp (-(a:ℂ)*Complex.I)).re=0)
    (hb : (z*Complex.exp (-(b:ℂ)*Complex.I)).re=0) : z=0 := by
  have he (x : ℝ) : Complex.exp (-(x:ℂ)*Complex.I)=
      (Real.cos x:ℂ)-(Real.sin x:ℂ)*Complex.I := by
    rw [show -(x:ℂ)*Complex.I=((-x:ℝ):ℂ)*Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp
    ring
  rw [he] at ha hb
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,add_zero,sub_zero,zero_sub] at ha hb
  have h1 : z.re * Real.sin (a-b)=0 := by
    rw [Real.sin_sub]
    linear_combination -Real.sin b*ha+Real.sin a*hb
  have h2 : z.im * Real.sin (a-b)=0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos b*ha-Real.cos a*hb
  exact Complex.ext ((mul_eq_zero.mp h1).resolve_right hs) ((mul_eq_zero.mp h2).resolve_right hs)

theorem phase_of_rank_rows {d : ℕ} {f g : Space d→ℂ}
    (h : ∀ᵐ t ∂volume, ∀ᵐ u ∂volume, f t*conj (f u)=g t*conj (g u)) :
    actualPhaseEquivalent f g := by
  by_cases hg : g=ᵐ[volume] 0
  · refine ⟨1,norm_one,?_⟩
    by_cases hf : f=ᵐ[volume] 0
    · filter_upwards [hf,hg] with t ht hs
      simp [ht,hs]
    · obtain ⟨t,ht,ht0⟩ : ∃ t, (∀ᵐ u ∂volume, f t*conj (f u)=g t*conj (g u)) ∧ f t≠0 := by
        by_contra! he
        apply hf
        filter_upwards [h] with t ht
        exact he t ht
      have hz : f=ᵐ[volume] 0 := by
        filter_upwards [ht,hg] with u hu hu0
        change g u=0 at hu0
        rw [hu0,map_zero,mul_zero,mul_eq_zero] at hu
        simpa using hu.resolve_left ht0
      exact (hf hz).elim
  · obtain ⟨t,ht,ht0⟩ : ∃ t, (∀ᵐ u ∂volume, f t*conj (f u)=g t*conj (g u)) ∧ g t≠0 := by
      by_contra! he
      apply hg
      filter_upwards [h] with t ht
      exact he t ht
    have hf0 : f t≠0 := by
      intro hz
      apply hg
      filter_upwards [ht] with u hu
      rw [hz,zero_mul,eq_comm,mul_eq_zero] at hu
      simpa using hu.resolve_left ht0
    let c := conj (g t/f t)
    have he : f=ᵐ[volume] fun u => c*g u := by
      filter_upwards [ht] with u hu
      have h' : conj (f u)= (g t/f t)*conj (g u) := by
        apply (mul_left_cancel₀ hf0)
        rw [←mul_assoc,mul_div_cancel₀ _ hf0] -- corrected by algebra below
        exact hu
      simpa [map_mul,c] using congrArg conj h'
    have hc : ‖c‖=1 := by
      have hh : ∀ᵐ u ∂volume, (c*conj c)* (g u*conj (g u))=g u*conj (g u) := by
        -- first choose a nonzero row from both good sets
        obtain ⟨v,hv,hv0,hve⟩ : ∃ v, (∀ᵐ u ∂volume, f v*conj (f u)=g v*conj (g u)) ∧ g v≠0 ∧ f v=c*g v := by
          by_contra! hbad
          apply hg
          filter_upwards [h,he] with v hv hve
          by_contra hv0
          exact hbad v hv hv0 hve
        filter_upwards [hv,he] with u hu hue
        rw [hve,hue,map_mul] at hu
        have hc' : (c*conj c)*(g v*conj (g u))=g v*conj (g u) := by
          linear_combination hu
        apply (mul_left_cancel₀ hv0)
        calc _ = g u*((c*conj c)*(g v*conj (g u))) := by ring
          _ = _ := by rw [hc']; ring
      obtain ⟨u,hu,hu0⟩ : ∃ u, (c*conj c)*(g u*conj (g u))=g u*conj (g u) ∧ g u≠0 := by
        by_contra! hbad
        apply hg
        filter_upwards [hh] with u hu
        exact hbad u hu
      have hn : g u*conj (g u)≠0 := mul_ne_zero hu0 (by simpa using hu0)
      have hunit : c*conj c=1 := by
        apply mul_right_cancel₀ hn
        simpa using hu
      have hn' := congrArg norm hunit
      rw [norm_mul] at hn'
      change ‖c‖ * ‖conj c‖ = ‖(1:ℂ)‖ at hn'
      simp only [Complex.norm_conj,norm_one] at hn'
      nlinarith [norm_nonneg c]
    exact ⟨c,hc,he⟩

theorem gaussian_tests_two_frequency {d : ℕ} {f g : Space d→ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (a : ℕ→Space d) (ha : DenseRange a) {η₁ η₂ : Space d} (hη : η₁≠η₂)
    (he : ∀ η∈({η₁,η₂}:Set (Space d)), ∀ i j,
      ‖∫ t, modulatedSignal f η t*(gaussianTest (a i) (a j) t:ℂ)‖ =
      ‖∫ t, modulatedSignal g η t*(gaussianTest (a i) (a j) t:ℂ)‖) :
    actualPhaseEquivalent f g := by
  have h1 := gaussian_tests_rank_real (modulatedSignal_memLp hf η₁)
    (modulatedSignal_memLp hg η₁) a ha (he η₁ (by simp))
  have h2 := gaussian_tests_rank_real (modulatedSignal_memLp hf η₂)
    (modulatedSignal_memLp hg η₂) a ha (he η₂ (by simp))
  apply phase_of_rank_rows
  filter_upwards [h1,h2] with t ht1 ht2
  filter_upwards [ht1,ht2,angular_frequency_nondegenerate (sub_ne_zero.mpr hη) t] with u hu1 hu2 hu3
  rw [modulated_rank_eq] at hu1 hu2
  simp only [angularModulation] at hu1 hu2
  have hs : Real.sin (⟪η₁,t-u⟫-⟪η₂,t-u⟫)≠0 := by simpa [inner_sub_left] using hu3
  exact sub_eq_zero.mp (two_real_rows hs hu1 hu2)

end R551
