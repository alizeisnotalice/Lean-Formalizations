module
public import R532.ActualCFJLZTubeDefinitions

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def cfjlzTubeGroupEquiv (H W:ℝ)(hH:0<H)(hW:0<W):
    (Σ l:ℤ,↥(cfjlzTubeGroup H W l)) ≃ ℤ:=
  Equiv.ofBijective (fun p=>p.2.val) (by
    constructor
    · intro a b he
      obtain ⟨l,hl,hu⟩:=cfjlzTubeGroup_unique hH hW a.2.val
      have h₁:=hu a.1 a.2.property
      have h₂:=hu b.1 (by simpa [he] using b.2.property)
      cases a with
      |mk x a =>
        cases b with
        |mk y b =>
          have H:x=y:=h₁.trans h₂.symm
          subst y
          have hab:a=b:=Subtype.ext he
          subst b
          rfl
    · intro j
      obtain ⟨l,hl,_⟩:=cfjlzTubeGroup_unique hH hW j
      exact ⟨⟨l,⟨j,hl⟩⟩,rfl⟩)

theorem cfjlzTubeGroup_hasSum {E:Type*}[NormedAddCommGroup E]
    {H W:ℝ}(hH:0<H)(hW:0<W)(f:ℤ→E)(a:E)(hs:HasSum f a):
    HasSum (fun l:ℤ=>∑j∈cfjlzTubeGroup H W l,f j) a:=by
  have he:HasSum (fun p:Σ l:ℤ,↥(cfjlzTubeGroup H W l)=>f p.2.val) a:=
    (cfjlzTubeGroupEquiv H W hH hW).hasSum_iff.mpr hs
  apply he.sigma
  intro l
  let G:=cfjlzTubeGroup H W l
  have HH:=hasSum_fintype (fun j:↥G=>f j.val)
  change HasSum (fun j:↥G=>f j.val) (∑j∈G,f j)
  rw [←Finset.sum_attach G f]
  simpa [Finset.sum_coe_sort] using HH

theorem cfjlzTubeProfile_memLp (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(i:ℕ):MemLp (cfjlzTubeProfile T h i) 2 volume:=by
  have hm:Measurable (cfjlzTubeProfile T h i):=by
    unfold cfjlzTubeProfile
    exact (Complex.continuous_ofReal.measurable.comp cfjlzPartition_smooth.continuous.measurable).mul
      (hh.comp (measurable_const.add (measurable_id.div_const _)))
  have hI:=hLp.integrable_norm_pow (by decide:2≠0)
  have hIa:Integrable (fun s=>‖h (T.freq i+s)‖^2):=by
    have H:=(measurePreserving_add_right (volume:Measure ℝ) (T.freq i)).integrable_comp_of_integrable hI
    simpa [Function.comp_def,add_comm] using H
  have hIb:Integrable (fun s=>‖h (T.freq i+s/T.H)‖^2):=
    (integrable_comp_div_iff (fun s=>‖h (T.freq i+s)‖^2) T.H_pos.ne').mpr hIa
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  apply hIb.mono' (hm.aestronglyMeasurable.norm.pow 2)
  apply ae_of_all
  intro s
  change ‖‖cfjlzTubeProfile T h i s‖^2‖≤_
  rw [Real.norm_of_nonneg (sq_nonneg _),cfjlzTubeProfile,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (cfjlzPartition_nonneg s)]
  have hMul:cfjlzPartition s*‖h (T.freq i+s/T.H)‖≤‖h (T.freq i+s/T.H)‖:=by
    simpa using mul_le_mul_of_nonneg_right (cfjlzPartition_le_one s) (norm_nonneg (h (T.freq i+s/T.H)))
  exact pow_le_pow_left₀ (mul_nonneg (cfjlzPartition_nonneg s) (norm_nonneg _)) hMul 2

theorem cfjlzTubeProfile_zero {T:BetaFrequencyTree}{h:ℝ→ℂ}{i:ℕ}{s:ℝ}(hs:s∉Icc (-1:ℝ) 1):
    cfjlzTubeProfile T h i s=0:=by
  have H:cfjlzPartition s=0:=by by_contra! hh;exact hs (cfjlzPartition_support hh)
  simp [cfjlzTubeProfile,H]

theorem cfjlzTubeMass_hasSum (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)
    (hLp:MemLp h 2 volume)(W:ℝ)(hW:0<W)(i:ℕ):
    HasSum (cfjlzTubeMass T h W i) ((1/4)*(∫ξ,‖(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ‖^2)):=by
  have H:=cfjlzFourierCoeff_parseval (cfjlzTubeProfile T h i)
    ((cfjlzTubeProfile_memLp T h hh hLp i).mono_measure Measure.restrict_le_self)
  have HH:HasSum (fun j:ℤ=>‖cfjlzTubeCoeff T h i j‖^2) ((1/4)*(∫s in (-2:ℝ)..2,‖cfjlzTubeProfile T h i s‖^2)):=H
  have HG:= (cfjlzTubeGroup_hasSum T.H_pos hW _ _ HH).mul_left T.H⁻¹
  have HI:(∫s in (-2:ℝ)..2,‖cfjlzTubeProfile T h i s‖^2)=∫s,‖cfjlzTubeProfile T h i s‖^2:=by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro s hs
    have hss:s∈Icc (-1:ℝ) 1:=by by_contra! H;exact hs (by simp [cfjlzTubeProfile_zero H])
    exact ⟨by linarith [hss.1],by linarith [hss.2]⟩
  rw [HI] at HG
  let f:=fun ξ:ℝ=>‖(cfjlzPartition (T.H*(ξ-T.freq i)):ℂ)*h ξ‖^2
  have he:(fun s=>‖cfjlzTubeProfile T h i s‖^2)=fun s=>f (T.freq i+s/T.H):=by
    funext s
    unfold f cfjlzTubeProfile
    rw [show T.H*(T.freq i+s/T.H-T.freq i)=s by field_simp [T.H_pos.ne'];ring]
  rw [he,real_affine_frequency_integral _ _ T.H_pos,smul_eq_mul] at HG
  change HasSum (cfjlzTubeMass T h W i) (T.H⁻¹*((1/4)*(T.H * ∫ξ,f ξ))) at HG
  rw [show T.H⁻¹*((1/4)*(T.H * ∫ξ,f ξ))=(1/4)*(∫ξ,f ξ) by field_simp [T.H_pos.ne']] at HG
  exact HG

end R532.CFJLZSelection
