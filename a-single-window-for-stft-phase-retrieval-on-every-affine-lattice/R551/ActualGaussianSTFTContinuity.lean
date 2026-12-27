module
public import R551.ActualImplantSTFTError
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

theorem gaussianSTFT_continuous {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (a : Space d) :
    Continuous (actualSTFT (fun t=>(gaussianTranslate a t:ℂ)) f) := by
  rw [continuous_iff_continuousAt]
  intro z
  unfold actualSTFT
  apply continuousAt_of_dominated (bound:=fun t =>
    Real.exp ((‖z.1+a‖+1)^2)*(‖f t‖*Real.exp (-(1/2)*‖t‖^2)))
  · exact Eventually.of_forall (fun p => (hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp ((gaussianTranslate a).continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable).mul
      (angularModulation_continuous p.2).aestronglyMeasurable)
  · have hc : Continuous fun p : Space d×Space d => ‖p.1+a‖ :=
      (continuous_fst.add continuous_const).norm
    filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds (show ‖z.1+a‖<‖z.1+a‖+1 by linarith))] with p hp
    exact ae_of_all _ (fun t => by
      rw [norm_mul,angularModulation_norm,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        gaussianTranslate_apply,abs_of_nonneg (Real.exp_nonneg _)]
      have hEq : t-p.1-a=t-(p.1+a) := by abel
      rw [hEq]
      have htri : ‖t‖≤‖t-(p.1+a)‖+‖p.1+a‖ := by
        simpa using norm_add_le (t-(p.1+a)) (p.1+a)
      have hs : -(‖t-(p.1+a)‖^2) ≤ (‖z.1+a‖+1)^2-(1/2)*‖t‖^2 := by
        have ht : ‖t‖^2≤(‖t-(p.1+a)‖+‖p.1+a‖)^2 := by gcongr
        have hb' : ‖p.1+a‖^2≤(‖z.1+a‖+1)^2 := by gcongr
        nlinarith [sq_nonneg (‖t-(p.1+a)‖-‖p.1+a‖)]
      calc
        _ ≤ ‖f t‖*Real.exp ((‖z.1+a‖+1)^2-(1/2)*‖t‖^2) := by gcongr
        _ = _ := by rw [sub_eq_add_neg,Real.exp_add]; ring_nf)
  · exact (gaussian_weighted_integrable hf (1/2) (by norm_num)).const_mul _
  · exact ae_of_all _ (fun t => by
      simp_rw [gaussianTranslate_apply]
      have hm : Continuous fun z : Space d×Space d => angularModulation z.2 t := by
        unfold angularModulation
        fun_prop
      fun_prop)

theorem gaussianTest_STFT_continuous {d : ℕ} {f : Space d→ℂ} (hf : MemLp f 2 volume)
    (a b : Space d) :
    Continuous (actualSTFT (fun t=>(gaussianTest a b t:ℂ)) f) := by
  have he : actualSTFT (fun t=>(gaussianTest a b t:ℂ)) f =
      actualSTFT (fun t=>(gaussianTranslate a t:ℂ)) f +
        actualSTFT (fun t=>(gaussianTranslate b t:ℂ)) f := by
    funext z
    unfold actualSTFT gaussianTest
    simp only [Pi.add_apply,SchwartzMap.add_apply,Complex.ofReal_add,mul_add,add_mul]
    rw [integral_add]
    · exact integral_modulated_integrable hf
        (memLp_translated ((gaussianTranslate a).memLp 2 (by norm_num)).ofReal z.1) z.2
    · exact integral_modulated_integrable hf
        (memLp_translated ((gaussianTranslate b).memLp 2 (by norm_num)).ofReal z.1) z.2
  rw [he]
  exact (gaussianSTFT_continuous hf a).add (gaussianSTFT_continuous hf b)

theorem affine_distinct_frequencies {d : ℕ} (hd : 0<d)
    (A : (Fin (2*d)→ℝ) ≃L[ℝ] (Space d×Space d)) (b : Space d×Space d) :
    ∃ z₁ z₂, FullRankAffinePoint A b z₁ ∧ FullRankAffinePoint A b z₂ ∧ z₁.2≠z₂.2 := by
  let Λ := coveredIntegerLattice A
  obtain ⟨e,he⟩ := exists_unit_space hd
  let ξ := (Λ.radius+1) • e
  obtain ⟨z,hz,_,hξ⟩ := Λ.cover 0 ξ
  have hz' : z.2≠0 := by
    intro hh
    rw [hh,zero_sub,norm_neg] at hξ
    have hnorm : ‖ξ‖=Λ.radius+1 := by
      dsimp only [ξ]
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [Λ.radius_nonneg]),he,mul_one]
    linarith
  refine ⟨b,b+z,⟨0,by simp; rfl⟩,?_ ,?_⟩
  · obtain ⟨k,hk⟩ := hz
    change A (fun i => (k i:ℝ))=z at hk
    exact ⟨k,by rw [hk]⟩
  · intro heq
    exact hz' (by simpa using heq.symm)

end R551
