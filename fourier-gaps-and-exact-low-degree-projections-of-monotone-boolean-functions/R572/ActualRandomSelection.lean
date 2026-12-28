module
public import R572.ActualRandomErrorBudget
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem cubeL2_nonneg {n:ℕ} (f:Cube n→ℝ) : 0 ≤ cubeL2 f := Real.sqrt_nonneg _
theorem cubeL2_sq {n:ℕ} (f:Cube n→ℝ) : cubeL2 f^2=cubeMean (fun x=>f x^2) :=
  Real.sq_sqrt (mean_sq_nonnegative f)

theorem project_nested {n d k:ℕ} (h:k≤d) (f:Cube n→ℝ) :
    project k (project d f)=project k f := by
  apply coeff_unique
  intro S
  rw [coeff_project,coeff_project,coeff_project]
  split_ifs with h1 h2 <;> try rfl
  exact False.elim (h2 (h1.trans h))

theorem project_sub {n d:ℕ} (f g:Cube n→ℝ) :
    project d (fun x=>f x-g x)=fun x=>project d f x-project d g x := by
  apply coeff_unique
  intro S
  have hsub (a b:Cube n→ℝ):coeff (fun x=>a x-b x) S=coeff a S-coeff b S := by
    unfold coeff
    simp_rw [sub_mul]
    rw [mean_sub]
  rw [coeff_project,hsub,hsub,coeff_project,coeff_project]
  split_ifs <;> ring

theorem project_L2_mono {n d k:ℕ} (h:k≤d) (f:Cube n→ℝ) :
    cubeL2 (project k f) ≤ cubeL2 (project d f) := by
  have H:=project_contraction_sq k (project d f)
  rw [project_nested h] at H
  exact Real.sqrt_le_sqrt H

theorem select_two_random_projection {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ}
    (hg:LegalBand d b s g) (hs:0<s) (hs1:s≤1) (hW:centralWidth s≤(n:ℝ)/100)
    (D:ThresholdData s K g) {ε:ℝ} (hε:0≤ε)
    (hRate:(2:ℝ)^(2*d)*(28*(25/28:ℝ)^K+Real.exp (-(5/2048:ℝ)*n))≤ε^2/2) :
    ∃ ω:LabelSample n,
      cubeL2 (project (2*d) (fun x=>randomTable D ω x-g x))≤ε ∧
      cubeL2 (project (2*d) (fun x=>freeIndicator (randomFreeSet D ω) x-
        meanTable (labelWeight D.threshold) (fun ω=>freeIndicator (randomFreeSet D ω)) x))≤ε := by
  let w:=labelWeight (n:=n) D.threshold
  have hw:=labelWeight_probability (n:=n) D.threshold D.monotone_threshold D.nonnegative_threshold
  let F (mode:Bool) (ω:LabelSample n):ℝ:=cubeMean (fun x=>project (2*d) (centerTable w (randomOutput D mode) ω) x^2)
  have hF (mode:Bool):finiteExpectation w (F mode)≤ε^2/2 := by
    calc
      _ ≤ _ := noise_covariance_projection_bound (k:=2*d) hw (randomOutput D mode)
      _ ≤ _ := mul_le_mul_of_nonneg_left (random_cov_noise_bound hg hs hs1 hW D mode) (by positivity)
      _ ≤ _ := hRate
  obtain ⟨ω,hω⟩:=finiteExpectation_exists_le hw (fun ω=>F false ω+F true ω)
  rw [finiteExpectation_add] at hω
  have h0:0≤F false ω:=mean_sq_nonnegative _
  have h1:0≤F true ω:=mean_sq_nonnegative _
  have h0':F false ω≤ε^2 := by linarith [hF false,hF true]
  have h1':F true ω≤ε^2 := by linarith [hF false,hF true]
  have hOut0:randomOutput D false=randomTable D := by funext ω x;rfl
  have hOut1:randomOutput D true=(fun ω=>freeIndicator (randomFreeSet D ω)) := by funext ω x;rfl
  change cubeMean (fun x=>project (2*d) (centerTable w (randomOutput D false) ω) x^2)≤ε^2 at h0'
  change cubeMean (fun x=>project (2*d) (centerTable w (randomOutput D true) ω) x^2)≤ε^2 at h1'
  rw [hOut0] at h0'
  rw [hOut1] at h1'
  have he:meanTable w (randomTable D)=g := randomTable_mean hg hs hs1 D
  unfold centerTable at h0' h1'
  rw [he] at h0'
  refine ⟨ω,?_,?_⟩
  · unfold cubeL2
    exact (Real.sqrt_le_iff).mpr ⟨hε,h0'⟩
  · unfold cubeL2
    exact (Real.sqrt_le_iff).mpr ⟨hε,h1'⟩

theorem selected_free_energy {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ}
    (hg:LegalBand d b s g) (hs:0<s) (hs1:s≤1)
    (hSmall:Real.sqrt (bandProbability (centralBand n s)ᶜ)*(3:ℝ)^d≤1/2)
    (D:ThresholdData s K g) (ω:LabelSample n)
    (hClose:cubeL2 (project (2*d) (fun x=>freeIndicator (randomFreeSet D ω) x-
        meanTable (labelWeight D.threshold) (fun ω=>freeIndicator (randomFreeSet D ω)) x))
        ≤ (1/64:ℝ)*s/(3:ℝ)^d) :
    ∀ f:Cube n→ℝ,degreeLE d f →
      (s/64)*cubeMean (fun x=>f x^2)≤cubeMean (mask (↑(randomFreeSet D ω)) (fun x=>f x^2)) := by
  intro f hf
  let V:=meanTable (labelWeight D.threshold) (fun ω=>freeIndicator (randomFreeSet D ω))
  let U:=fun x=>freeIndicator (randomFreeSet D ω) x-V x
  have hDeg:degreeLE (2*d) (fun x=>f x^2) := by simpa only [two_mul] using degree_square hf
  have hM: s/16*cubeMean (mask (centralBand n s) (fun x=>f x^2))≤cubeMean (fun x=>V x*f x^2) := by
    rw [←mean_smul]
    apply mean_mono
    intro x
    unfold V
    rw [randomFree_mean]
    by_cases hx:x∈centralBand n s
    · rw [if_pos hx];simp only [mask,if_pos hx]
      exact mul_le_mul_of_nonneg_right (actual_filling_probability hg hs hs1 D ((weight_in_thresholdBand D x).mpr hx)).1 (sq_nonneg _)
    · simp [hx,mask]
  have hML:(s/32)*cubeMean (fun x=>f x^2)≤cubeMean (fun x=>V x*f x^2) := by
    have H:=mul_le_mul_of_nonneg_left (band_square_lower _ hSmall hf) (show 0 ≤ s/16 by positivity)
    linarith
  have hErr:=cube_mean_cauchy_schwarz (project (2*d) U) (fun x=>f x^2)
  have hNegative:=cube_mean_cauchy_schwarz (fun x=> -project (2*d) U x) (fun x=>f x^2)
  simp_rw [neg_mul,neg_sq,←pow_mul] at hNegative
  rw [show (fun x=> -(project (2*d) U x*f x^2))=fun x=> (-1:ℝ)*(project (2*d) U x*f x^2) by funext x;ring,mean_smul] at hNegative
  simp only [neg_one_mul] at hNegative
  rw [project_pairing _ _ hDeg] at hErr hNegative
  simp_rw [←pow_mul] at hErr
  have hErrAbs : |cubeMean (fun x=>U x*f x^2)| ≤ cubeL2 (project (2*d) U)*cubeL4Square f := by
    apply abs_le.mpr
    constructor
    · exact neg_le.mp hNegative
    · exact hErr
  have hErr2:|cubeMean (fun x=>U x*f x^2)|≤(s/64)*cubeMean (fun x=>f x^2) := by
    calc
      _ ≤ _ := hErrAbs
      _ ≤ ((1/64:ℝ)*s/(3:ℝ)^d)*((3:ℝ)^d*cubeMean (fun x=>f x^2)) :=
        mul_le_mul hClose (actual_bonami_beckner_fourth hf) (cubeL4Square_nonnegative f) (by positivity)
      _=_ := by field_simp <;> ring
  have he:mask (↑(randomFreeSet D ω)) (fun x=>f x^2)=
      fun x=>V x*f x^2+U x*f x^2 := by
    funext x
    unfold U mask freeIndicator
    by_cases hx:x∈randomFreeSet D ω <;> simp [hx] <;> ring
  rw [he,mean_add]
  linarith [(abs_le.mp hErr2).1]

structure PartialRealizationData (n d:ℕ) (b s ε:ℝ) where
  H : Cube n→ℝ
  A : Finset (Cube n)
  range : ∀x,H x∈Icc (0:ℝ) 1
  antichain : isAntichain A
  fillable : freelyFillable H A
  boolean_outside : ∀x∉A,H x=0∨H x=1
  margin : ∀x∈A,fillingMargin≤H x ∧ H x≤1-fillingMargin
  approximation : cubeL2 (fun x=>project d H x-affine b s x)≤ε
  free_energy : ∀f:Cube n→ℝ,degreeLE d f→
    (s/64)*cubeMean (fun x=>f x^2)≤cubeMean (mask (↑A) (fun x=>f x^2))

theorem actual_partial_realization (η:ℝ) (hη:0<η) :
    ∃ C:ℝ,32≤C ∧ ∃ N:ℕ,256≤N ∧ ∀ n≥N,∀ d:ℕ,1≤d→∀ J:ℝ,0<J→feasible C n d J →
    ∀ b∈Icc (1/3:ℝ) (2/3),Nonempty (PartialRealizationData n d b (realizeScale n J) (η*realizeRadius n d J)) := by
  let ζ:=min (η/2) (1/128:ℝ)
  have hζ:0<ζ := lt_min (by positivity) (by norm_num)
  obtain ⟨C0,hC0,N,hN,hRate⟩:=actual_random_numeric_budget ζ hζ
  obtain ⟨C1,hC1,hBand⟩:=actual_legal_central_band
  let C:=max C0 (max C1 4096)
  have hC:32≤C := hC0.trans (le_max_left _ _)
  refine ⟨C,hC,N,hN,?_⟩
  intro n hn d hd J hJ hF b hb
  let s:=realizeScale n J
  let K:=realizeOrder J
  obtain ⟨hs,hs1,_,hWlo,hW,hT,hTn,hK,_⟩:=feasible_scale_bounds hC (hn.trans' hN) hd hJ hF
  have hCD: C1*(d:ℝ)≤centralT n s :=
    (mul_le_mul_of_nonneg_right ((le_max_left C1 4096).trans (le_max_right C0 _)) (by positivity)).trans hT
  have hSmall:=centralBand_small (by omega : 0<n) hd hs
    ((mul_le_mul_of_nonneg_right ((le_max_right C1 (4096:ℝ)).trans (le_max_right C0 _)) (by positivity)).trans hT)
  obtain ⟨g,hg⟩:=hBand n d (by omega) hd s b hs hb hCD hTn
  obtain ⟨D⟩:=exists_thresholdData (K:=K) (by omega : 4≤n) hg hs hs1 hK hWlo (hW.trans (by linarith [show 0≤(n:ℝ) by positivity]))
  let ε:=2*ζ*realizeRadius n d J
  have hRpos:=realizeRadius_pos (d:=d) (by omega : 0<n) hJ
  have hR:=hRate n hn d hd J hJ (feasible_mono (by omega) (le_max_left _ _) hF)
  have hRate':(2:ℝ)^(2*d)*(28*(25/28:ℝ)^K+Real.exp (-(5/2048:ℝ)*n))≤ε^2/2 := by
    exact hR.trans (by unfold ε;nlinarith [sq_nonneg (ζ*realizeRadius n d J)])
  obtain ⟨ω,hH,hA⟩:=select_two_random_projection hg hs hs1 hW D (show 0≤ε by positivity) hRate'
  let H:=randomTable D ω
  let A:=randomFreeSet D ω
  have hεη:ε≤η*realizeRadius n d J := by
    apply mul_le_mul_of_nonneg_right _ hRpos.le
    have h:ζ≤η/2 := min_le_left _ _
    linarith
  have hεs:ε≤(1/64:ℝ)*s/(3:ℝ)^d := by
    unfold ε realizeRadius
    change 2*ζ*(s*Real.sqrt s/(3:ℝ)^d)≤_
    have hζ':2*ζ≤(1/64:ℝ) := by have h:ζ≤1/128:=min_le_right _ _;linarith
    have hh:Real.sqrt s≤1 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hs1⟩
    have hS : s*Real.sqrt s ≤ s := by simpa using mul_le_mul_of_nonneg_left hh hs.le
    calc _=(2*ζ*(s*Real.sqrt s))/(3:ℝ)^d := by ring
      _≤_ := div_le_div_of_nonneg_right (mul_le_mul hζ' hS (by positivity) (by norm_num)) (by positivity)
  refine ⟨⟨H,A,fun x=>(randomTable_range_free hg hs hs1 D ω x).1,randomFree_antichain hg hs hs1 D ω,
    randomTable_freelyFillable hg hs hs1 D ω,fun x=>(randomTable_range_free hg hs hs1 D ω x).2,
    fun x hx=>(randomTable_free_value hg hs hs1 D ω hx).2,?_,selected_free_energy hg hs hs1 hSmall D ω (hA.trans hεs)⟩⟩
  have he:project d (fun x=>H x-g x)=fun x=>project d H x-affine b s x := by rw [project_sub,hg.projection]
  rw [←he]
  exact (project_L2_mono (by omega : d≤2*d) _).trans (hH.trans hεη)

end R572
