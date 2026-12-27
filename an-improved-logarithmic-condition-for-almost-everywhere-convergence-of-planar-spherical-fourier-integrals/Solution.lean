module

public import Mathlib
public import PlanarFourier

@[expose] public section

namespace PalomarQ24
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace BigOperators ContDiff
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev PlaneL2 := Lp (α := Plane) ℂ 2 volume

def wave (x ξ : Plane) : ℂ := Complex.exp ((↑(2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)
def band (a b : ℝ) : Set Plane := {ξ | a < ‖ξ‖ ∧ ‖ξ‖ ≤ b}
def supportedAE (g : PlaneL2) (B : Set Plane) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ B → g ξ = 0

def partialAnnular (g : PlaneL2) (u : ℝ) (x : Plane) : ℂ :=
  ∫ ξ in band 1 (1 + u), g ξ * wave x ξ

def fourier (f : PlaneL2) : PlaneL2 := Lp.fourierTransformₗᵢ Plane ℂ f

def spherical (f : PlaneL2) (R : ℝ) (x : Plane) : ℂ :=
  ∫ ξ in Metric.closedBall (0 : Plane) R, fourier f ξ * wave x ξ

def meshStep (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))
def squareSide (j : ℕ) : ℝ := (meshStep j) ^ (-(1 / 2 : ℝ))
def mesh (j : ℕ) (k : ℕ) : ℝ := k * meshStep j
def meshIndices (j : ℕ) : Finset ℕ := Finset.range (2^j + 1)
def square (j : ℕ) (k : Fin 2 → ℤ) : Set Plane :=
  {x | ∀ i, squareSide j * (k i : ℝ) ≤ x i ∧
    x i < squareSide j * ((k i : ℝ) + 1)}
def squareCenter (j : ℕ) (k : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 (fun i => squareSide j * ((k i : ℝ) + 1/2))
def squareWeight (j : ℕ) (k : Fin 2 → ℤ) (x : Plane) : ℝ :=
  (1 + ‖x - squareCenter j k‖ / squareSide j)^4

def maxMeshSquare (j : ℕ) (g : PlaneL2) (x : Plane) : ℝ≥0∞ :=
  (meshIndices j).sup (fun k => ENNReal.ofReal (‖partialAnnular g (mesh j k) x‖^2))

def maxLocalSquare (j : ℕ) (g : PlaneL2)
    (lists : (Fin 2 → ℤ) → Finset ℕ) (x : Plane) : ℝ≥0∞ :=
  ⨆ k : Fin 2 → ℤ, (square j k).indicator
    (fun y => (lists k).sup (fun n => ENNReal.ofReal (‖partialAnnular g (mesh j n) y‖^2))) x

def angle (ξ : Plane) : ℝ :=
  let t := Complex.arg ⟨ξ 0, ξ 1⟩
  if t < 0 then t + 2 * Real.pi else t

def arcCount (j : ℕ) : ℕ := ⌈100 * squareSide j⌉₊
def angularSector (j : ℕ) (k : Fin (arcCount j)) : Set Plane :=
  {ξ | 2*Real.pi*(k : ℝ)/(arcCount j : ℝ) ≤ angle ξ ∧
    angle ξ < 2*Real.pi*((k : ℝ)+1)/(arcCount j : ℝ)}
def arcAngle (j : ℕ) (k : Fin (arcCount j)) : ℝ :=
  2 * Real.pi * ((k : ℝ) + 1/2) / (arcCount j : ℝ)

/-- Variation of a finite strictly increasing sequence of mesh radii, with the
first value measured from zero. All finite lengths, including one point, are tested. -/
def differences {X : Type*} (r : ℝ) (F : X→ℂ) : List X→ℝ≥0∞
  | [] => 0
  | [_] => 0
  | u::v::l => ENNReal.ofReal (‖F v-F u‖^r)+differences r F (v::l)

def firstAndDifferences {X : Type*} (r : ℝ) (F : X→ℂ) : List X→ℝ≥0∞
  | []=>0
  | u::l=>ENNReal.ofReal (‖F u‖^r)+differences r F (u::l)

def admissibleRadii (j : ℕ) : Finset ℝ := (meshIndices j).image (mesh j)

def variationSquare (j : ℕ) (r : ℝ) (F : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ a : {l : List {u : ℝ // u∈admissibleRadii j} // l.Pairwise (fun u v=>u.val<v.val)},
    (firstAndDifferences r (fun u=>F u.val) a.val)^(2/r)

def smoothRadialCut (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ tsupport ρ ⊆ Ioo (1/2) 3 ∧ ∀ t ∈ Icc 1 2, ρ t = 1

def smoothAngleCut (γ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ tsupport γ ⊆ Ioo (-1) 1 ∧
    ∀ t ∈ Icc (-Real.pi/100) (Real.pi/100), γ t = 1

def angularMultiplier (ρ γ : ℝ → ℝ) (j : ℕ) (k : Fin (arcCount j)) (ξ : Plane) : ℝ :=
  let a := arcAngle j k
  let z : ℂ := ⟨ξ 0 * Real.cos a + ξ 1 * Real.sin a,
    -ξ 0 * Real.sin a + ξ 1 * Real.cos a⟩
  ρ ‖ξ‖ * γ (squareSide j * Complex.arg z)

def angularProjection (ρ γ : ℝ → ℝ) (j : ℕ) (k : Fin (arcCount j))
    (h : PlaneL2) (x : Plane) : ℂ :=
  ∫ ξ, (angularMultiplier ρ γ j k ξ : ℂ) * fourier h ξ * wave x ξ

def squaredEnergy (g : PlaneL2) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖g x‖^2)
def weightedFourierEnergy (α : ℝ) (f : PlaneL2) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal (‖fourier f ξ‖^2 * (1+max 0 (Real.log ‖ξ‖))^(1+α))
def localLog (α : ℝ) (f : PlaneL2) : Prop :=
  ∀ φ : Plane → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ h : MemLp (fun x => φ x * f x) 2 volume,
      weightedFourierEnergy α (h.toLp _) < (∞ : ℝ≥0∞)

def unitRadiusSquare (f : PlaneL2) (n : ℕ) (x : Plane) : ℝ≥0∞ :=
  ⨆ R : Set.Icc ((n:ℝ)+1) ((n:ℝ)+2),
    ENNReal.ofReal (‖spherical f R x - spherical f ((n:ℝ)+1) x‖^2)


open scoped FourierTransform Classical

private theorem fourier_eq_source (f : PlaneL2) : fourier f = PlanarFourier.FT f := rfl

private theorem wave_eq (x ξ : Plane) : wave x ξ =
    Complex.exp ((↑(2 * Real.pi * inner ℝ ξ x):ℂ) * Complex.I) := by
  rw [wave, real_inner_comm]

private theorem band_measurable (a b : ℝ) : MeasurableSet (band a b) :=
  (isOpen_lt continuous_const continuous_norm).measurableSet.inter
    (isClosed_le continuous_norm continuous_const).measurableSet

private theorem partial_eq (g : PlaneL2) (u : ℝ) (x : Plane) :
    partialAnnular g u x = PlanarFourier.P g u x := by
  rw [PlanarFourier.P, PlanarFourier.bandInv_eq_inverse, Real.fourierInv_eq',
    partialAnnular, ← integral_indicator (band_measurable 1 (1+u))]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [PlanarFourier.bandSymbol_at]
  by_cases h : ξ∈band 1 (1+u)
  · rw [indicator_of_mem h,wave_eq]
    simp [band] at h
    simp [h,smul_eq_mul,mul_comm]
  · rw [indicator_of_notMem h]
    have hn : ¬(1<‖ξ‖ ∧ ‖ξ‖≤1+u) := h
    rw [if_neg hn]
    simp

private theorem spherical_eq (f : PlaneL2) (r : ℝ) (x : Plane) :
    spherical f r x = PlanarFourier.S f r x := by
  rw [PlanarFourier.S_eq_inverse, Real.fourierInv_eq', spherical,
    ← integral_indicator Metric.isClosed_closedBall.measurableSet]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [fourier_eq_source, PlanarFourier.diskSymbol_at]
  by_cases h : ‖ξ‖ ≤ r
  · rw [indicator_of_mem (by simpa [Metric.mem_closedBall, dist_zero_right] using h),wave_eq]
    simp [h,smul_eq_mul,mul_comm]
  · rw [indicator_of_notMem (by simpa [Metric.mem_closedBall,dist_zero_right] using h)]
    simp [h]

private theorem step_eq (j : ℕ) : meshStep j = PlanarFourier.meshStep j := by
  unfold meshStep PlanarFourier.meshStep
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2), Real.rpow_natCast]

private theorem side_eq (j : ℕ) : squareSide j = PlanarFourier.gridSide j := by
  rw [squareSide, step_eq, PlanarFourier.meshStep, PlanarFourier.gridSide, Real.sqrt_eq_rpow]
  rw [Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity)]
  norm_num

private theorem mesh_eq (j k : ℕ) : mesh j k = PlanarFourier.mesh j k := by
  rw [mesh,step_eq,PlanarFourier.mesh]

private def pairIndex : (Fin 2 → ℤ) ≃ ℤ×ℤ where
  toFun q := (q 0,q 1)
  invFun q := fun i => if i=0 then q.1 else q.2
  left_inv := by intro q; funext i; fin_cases i <;> simp
  right_inv := by rintro ⟨a,b⟩; simp

private theorem square_eq (j : ℕ) (q : Fin 2 → ℤ) :
    square j q = PlanarFourier.gridSquare j (pairIndex q) := by
  ext x
  rw [square,PlanarFourier.gridSquare,Set.mem_setOf_eq,Set.mem_preimage,
    PlanarFourier.planeChart_apply,Set.mem_prod,PlanarFourier.squareInterval,PlanarFourier.squareInterval]
  simp only [side_eq,Set.mem_Ico,pairIndex,Equiv.coe_fn_mk]
  constructor
  · intro h; exact ⟨by simpa [mul_comm] using h 0, by simpa [mul_comm] using h 1⟩
  · rintro ⟨ha,hb⟩ i; fin_cases i
    · simpa [mul_comm] using ha
    · simpa [mul_comm] using hb

private theorem meshMax_eq (j : ℕ) (g : PlaneL2) (x : Plane) :
    maxMeshSquare j g x=PlanarFourier.globalMeshEnergy g j x := by
  unfold maxMeshSquare PlanarFourier.globalMeshEnergy meshIndices PlanarFourier.meshIndex
  simp only [partial_eq,mesh_eq]

private theorem localMax_eq (j : ℕ) (g : PlaneL2) (lists : (Fin 2→ℤ)→Finset ℕ) (x : Plane) :
    maxLocalSquare j g lists x = PlanarFourier.localListEnergy g j (fun q=>lists (pairIndex.symm q)) x := by
  let q := PlanarFourier.gridLabel j x
  unfold maxLocalSquare PlanarFourier.localListEnergy
  simp only [partial_eq,mesh_eq]
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases h : x ∈ square j k
    · rw [indicator_of_mem h]
      have hk : q=pairIndex k := (PlanarFourier.gridSquare_label j (pairIndex k) x).mp (square_eq j k ▸ h)
      change PlanarFourier.gridLabel j x=pairIndex k at hk
      rw [hk,pairIndex.symm_apply_apply]
    · rw [indicator_of_notMem h]; exact bot_le
  · have hk : x ∈ square j (pairIndex.symm q) := by
      rw [square_eq,pairIndex.apply_symm_apply]
      exact (PlanarFourier.gridSquare_label j q x).mpr rfl
    have h := le_iSup (fun k : Fin 2→ℤ => (square j k).indicator
      (fun y=> (lists k).sup (fun i=>ENNReal.ofReal (‖PlanarFourier.P g (PlanarFourier.mesh j i) y‖^2))) x)
      (pairIndex.symm q)
    rw [indicator_of_mem hk] at h
    exact h

private theorem energy_eq (f : PlaneL2) : squaredEnergy f = PlanarFourier.energy volume f := rfl

-- Main operator theorem, three independent mathematical equivalences.
theorem theorem_1_1 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ J : ℕ, 1 ≤ J → ∀ g : PlaneL2, supportedAE g (band 1 2) →
        (∫⁻ x, maxMeshSquare J g x) ≤
          ENNReal.ofReal (C^2 * ((J : ℝ)+1)^(1+2*ε)) * squaredEnergy g := by
  intro ε hε
  obtain ⟨C,hC,H⟩:=PlanarFourier.manuscriptThm11 ε hε
  refine ⟨C,hC,?_⟩
  intro J hJ g hg
  simp_rw [meshMax_eq,energy_eq,add_comm (J:ℝ) 1]
  exact H J hJ g hg

-- True independent spatial cell labels via equivalence, not one common list.
theorem proposition_2_1 :
    ∀ σ : ℝ, 0 < σ → ∃ C : ℝ, 0 < C ∧
      ∀ j K : ℕ, 1 ≤ j → 1 ≤ K → ∀ g : PlaneL2, supportedAE g (band 1 2) →
      ∀ lists : (Fin 2 → ℤ) → Finset ℕ,
        (∀ k, lists k ⊆ meshIndices j ∧ (lists k).card ≤ K) →
        (∫⁻ x, maxLocalSquare j g lists x) ≤
          ENNReal.ofReal (C^2 * (K:ℝ)^(2*σ)) * squaredEnergy g := by
  intro σ hσ
  obtain ⟨C,hC,H⟩:=PlanarFourier.manuscriptProp21_actual σ hσ
  refine ⟨C,hC,?_⟩
  intro j K hj hK g hg lists hL
  simp_rw [localMax_eq,energy_eq]
  exact H j K hj hK g hg (fun q=>lists (pairIndex.symm q)) (fun q=>hL (pairIndex.symm q))

theorem proposition_3_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ B : Set Plane, MeasurableSet B →
        (∀ k, volume (B ∩ square j k) ≤ ENNReal.ofReal (δ * squareSide j ^ 2)) →
        ∀ U : PlaneL2, ∀ R : ℝ, 1 ≤ R → R + meshStep j ≤ 2 →
          supportedAE (fourier U) (band R (R + meshStep j)) →
          (∫⁻ x in B, ENNReal.ofReal (‖U x‖^2)) ≤
            ENNReal.ofReal (C*(1+(j:ℝ))*Real.sqrt δ) * squaredEnergy U := by
  obtain ⟨C,hC,H⟩:=PlanarFourier.manuscriptProp31
  refine ⟨C,hC,?_⟩
  intro j hj δ hd hd1 B hB hDensity U R hR hRw hSupp
  have hDen (q : ℤ×ℤ) := hDensity (pairIndex.symm q)
  simp_rw [square_eq,pairIndex.apply_symm_apply,side_eq] at hDen
  rw [step_eq] at hRw
  rw [step_eq,fourier_eq_source] at hSupp
  rw [energy_eq]
  exact H j hj δ hd hd1 B hB hDen U R hR hRw hSupp

theorem lemma_5_1 (f : PlaneL2) : ∀ᵐ x ∂volume,
    Tendsto (fun j : ℕ => spherical f ((2:ℝ)^j) x) atTop (𝓝 (f x)) := by
  simp_rw [spherical_eq]
  exact PlanarFourier.lemma51_dyadic_ae f

theorem lemma_5_2 (f : PlaneL2) {T : ℝ} (hT : 0 < T) :
    (∑' n, ∫⁻ x in Metric.closedBall (0:Plane) T, unitRadiusSquare f n x) ≤
      ENNReal.ofReal (8*Real.sqrt 2*T) * squaredEnergy f := by
  have H (n : ℕ) (x : Plane) : unitRadiusSquare f n x = PlanarFourier.actualUnitEnergy f n x := by
    rw [PlanarFourier.actualUnitEnergy_literal,unitRadiusSquare]
    simp only [spherical_eq]
    apply le_antisymm
    · apply iSup_le
      intro R
      exact le_iSup (fun r:{r:ℝ // (n:ℝ)+1≤r∧r≤(n:ℝ)+2} => ENNReal.ofReal (‖PlanarFourier.S f r.1 x-PlanarFourier.S f ((n:ℝ)+1) x‖^2)) ⟨R.1,Set.mem_Icc.mp R.2⟩
    · apply iSup_le
      intro r
      exact le_iSup (fun R:Set.Icc ((n:ℝ)+1) ((n:ℝ)+2)=> ENNReal.ofReal (‖PlanarFourier.S f R.1 x-PlanarFourier.S f ((n:ℝ)+1) x‖^2)) ⟨r.1,Set.mem_Icc.mpr r.2⟩
  simp_rw [H]
  have he : squaredEnergy f=ENNReal.ofReal (‖f‖^2) := by
    rw [energy_eq]; exact PlanarFourier.energy_l2 f
  rw [he]
  exact PlanarFourier.lemma52_unit_intervals f hT

private theorem logEnergy_eq (α : ℝ) (f : PlaneL2) :
    weightedFourierEnergy α f = PlanarFourier.globalLogWeightedEnergy α f := by
  unfold weightedFourierEnergy PlanarFourier.globalLogWeightedEnergy PlanarFourier.logEnergyWeight
  apply lintegral_congr
  intro ξ
  rw [fourier_eq_source, ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

private theorem localLog_source (α : ℝ) (f : PlaneL2) (h : localLog α f) :
    PlanarFourier.LocalSmoothLogCondition α f := by
  intro φ hφ hc
  obtain ⟨hp,hE⟩:=h φ hφ hc
  let χ:=R493.actualSchwartzOfCompact φ hφ hc
  have he : PlanarFourier.physicalSchwartzMul χ f=hp.toLp _ := by
    apply Lp.ext
    filter_upwards [PlanarFourier.physicalSchwartzMul_ae χ f,hp.coeFn_toLp] with x h1 h2
    exact h1.trans h2.symm
  unfold PlanarFourier.GlobalLogCondition
  change PlanarFourier.globalLogWeightedEnergy α (PlanarFourier.physicalSchwartzMul χ f)≠(∞:ℝ≥0∞)
  rw [he,←logEnergy_eq]
  exact ne_of_lt hE

theorem corollary_1_2 (f : PlaneL2)
    (h : ∃ α : ℝ, 0 < α ∧ (weightedFourierEnergy α f < (∞ : ℝ≥0∞) ∨ localLog α f)) :
    ∀ᵐ x ∂volume, Tendsto (fun R : ℝ => spherical f R x) atTop (𝓝 (f x)) := by
  obtain ⟨α,hα,hg|hl⟩:=h
  · simp_rw [spherical_eq]
    exact PlanarFourier.manuscriptCor12_smooth f ⟨α,hα,Or.inl (by
      unfold PlanarFourier.GlobalLogCondition;rw [←logEnergy_eq];exact ne_of_lt hg)⟩
  · simp_rw [spherical_eq]
    exact PlanarFourier.manuscriptCor12_smooth f ⟨α,hα,Or.inr (localLog_source α f hl)⟩

private theorem differences_eq_source {X : Type*} (r : ℝ) (F : X→ℂ) (l : List X) :
    differences r F l=PlanarFourier.jumpMass r F l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | u::v::l =>
    simp only [differences,PlanarFourier.jumpMass,differences_eq_source r F (v::l)]

private theorem initial_eq_source {X : Type*} (r : ℝ) (F : X→ℂ) (l : List X) :
    firstAndDifferences r F l=PlanarFourier.initialJumpMass r F l := by
  cases l with
  | nil => rfl
  | cons u l => simp [firstAndDifferences,PlanarFourier.initialJumpMass,differences_eq_source]

private theorem radii_eq (j : ℕ) : admissibleRadii j=PlanarFourier.meshValues j := by
  unfold admissibleRadii PlanarFourier.meshValues
  rw [show mesh j=PlanarFourier.mesh j from funext (mesh_eq j)]
  rfl

private theorem variation_eq (j : ℕ) (r : ℝ) (F : ℝ→ℂ) :
    variationSquare j r F = PlanarFourier.finiteVariation0Sq (PlanarFourier.meshValues j) r F := by
  unfold variationSquare PlanarFourier.finiteVariation0Sq PlanarFourier.OrderedSubsequence
  rw [radii_eq]
  simp_rw [initial_eq_source]

private theorem angle_eq_source (ξ : Plane) : angle ξ=PlanarFourier.pointAngle ξ := by
  unfold angle PlanarFourier.pointAngle
  dsimp only
  by_cases h : Complex.arg ⟨ξ 0,ξ 1⟩ < 0
  · rw [if_pos h,if_neg (not_le_of_gt h)]
  · rw [if_neg h,if_pos (le_of_not_gt h)]

private theorem count_eq (j : ℕ) : arcCount j=PlanarFourier.sectorCount j := by
  rw [arcCount,side_eq,PlanarFourier.sectorCount]

private theorem sector_eq (j : ℕ) (k : Fin (arcCount j)) :
    angularSector j k=PlanarFourier.sector j (Fin.cast (count_eq j) k) := by
  ext ξ
  simp [angularSector,PlanarFourier.sector,angle_eq_source,count_eq]

theorem lemma_2_2 :
    ∀ r : ℝ, 2 < r → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 1 ≤ j →
      ∀ k : Fin (arcCount j), ∀ g : PlaneL2,
        supportedAE g (band 1 2 ∩ angularSector j k) →
        (∫⁻ x, variationSquare j r (fun u => partialAnnular g u x)) ≤
          ENNReal.ofReal (C^2) * squaredEnergy g := by
  intro r hr
  obtain ⟨C,hC,H⟩:=PlanarFourier.manuscriptLemma22_actual r hr
  refine ⟨C,hC,?_⟩
  intro j hj k g hg
  rw [sector_eq] at hg
  simp_rw [variation_eq,partial_eq,energy_eq]
  exact H j hj (Fin.cast (count_eq j) k) g hg

private theorem center_eq (j : ℕ) (k : Fin 2→ℤ) :
    squareCenter j k=PlanarFourier.gridCenter j (pairIndex k) := by
  ext i
  fin_cases i <;> simp [squareCenter,side_eq,pairIndex,PlanarFourier.gridCenter_zero,
    PlanarFourier.gridCenter_one,mul_comm]

private theorem weight_eq (j : ℕ) (k : Fin 2→ℤ) (x : Plane) :
    squareWeight j k x=PlanarFourier.gridWeight j (pairIndex k) x := by
  rw [squareWeight,side_eq,center_eq,PlanarFourier.gridWeight]

private theorem arcAngle_eq (j : ℕ) (k : Fin (arcCount j)) :
    arcAngle j k=PlanarFourier.centerAngle j (Fin.cast (count_eq j) k) := by
  simp [arcAngle,PlanarFourier.centerAngle,count_eq]

private theorem angularSymbol_eq (j : ℕ) (k : Fin (arcCount j)) (ξ : Plane) :
    angularMultiplier PlanarFourier.radialCut PlanarFourier.angleCut j k ξ =
      PlanarFourier.angularProjectionSymbol (PlanarFourier.gridSide j)
        (PlanarFourier.centerAngle j (Fin.cast (count_eq j) k)) ξ := by
  have hL : 1≤PlanarFourier.gridSide j := Real.le_sqrt_of_sq_le (by
    rw [one_pow];exact one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  rw [PlanarFourier.angularProjectionSymbol_literal _ _ hL, angularMultiplier,side_eq,arcAngle_eq,
    PlanarFourier.frameFn_one,PlanarFourier.frameFn_zero]
  congr 3 <;> ring

private theorem projection_ae (j : ℕ) (k : Fin (arcCount j)) (h : PlaneL2) :
    angularProjection PlanarFourier.radialCut PlanarFourier.angleCut j k h =ᵐ[volume]
      PlanarFourier.angularProject j (Fin.cast (count_eq j) k) h := by
  let m:=PlanarFourier.angularSymbol j (Fin.cast (count_eq j) k)
  have ha:=R210.Actual.pointwiseT_ae m (PlanarFourier.angularSymbol_compact j _) h
  filter_upwards [ha] with x hx
  change angularProjection PlanarFourier.radialCut PlanarFourier.angleCut j k h x = R210.Actual.T m h x
  rw [←hx]
  unfold angularProjection R210.Actual.pointwiseT
  rw [Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with ξ
  rw [angularSymbol_eq,fourier_eq_source,wave_eq]
  change (↑(PlanarFourier.angularProjectionSymbol _ _ ξ):ℂ)*PlanarFourier.FT h ξ* _ = _
  simp [m,PlanarFourier.angularSymbol,smul_eq_mul,mul_assoc,mul_left_comm,mul_comm]

theorem lemma_2_3 :
    ∃ ρ γ : ℝ → ℝ, smoothRadialCut ρ ∧ smoothAngleCut γ ∧
      ∃ C : ℝ, 0 < C ∧
        (∀ j : ℕ, 1 ≤ j → ∀ k : Fin 2 → ℤ, ∀ h : PlaneL2, supportedAE h (square j k) →
          (∑ θ : Fin (arcCount j), ∫⁻ x,
            ENNReal.ofReal (squareWeight j k x * ‖angularProjection ρ γ j θ h x‖^2)) ≤
              ENNReal.ofReal C * squaredEnergy h) ∧
        (∀ j : ℕ, 1 ≤ j → ∀ x : Plane,
          (∑' k : Fin 2 → ℤ, ENNReal.ofReal ((squareWeight j k x)⁻¹)) ≤ ENNReal.ofReal C) := by
  refine ⟨PlanarFourier.radialCut,PlanarFourier.angleCut,?_,?_,?_⟩
  · exact ⟨PlanarFourier.radialCut_original_support.1,PlanarFourier.radialCut_original_support.2.2,
      fun _ h=>PlanarFourier.radialCut_one h.1 h.2⟩
  · exact ⟨PlanarFourier.angleCut_original_support.1,PlanarFourier.angleCut_original_support.2.2,
      fun _ h=>PlanarFourier.angleCut_original_one (abs_le.mpr (by simpa only [Set.mem_Icc,neg_div] using h))⟩
  · obtain ⟨C,hC,H,K⟩:=PlanarFourier.manuscript_lemma23
    refine ⟨C,hC,?_,?_⟩
    · intro j hj k h hh
      rw [square_eq] at hh
      have he (θ : Fin (arcCount j)) :
          (∫⁻ x,ENNReal.ofReal (squareWeight j k x*‖angularProjection PlanarFourier.radialCut PlanarFourier.angleCut j θ h x‖^2)) =
          ∫⁻ x,ENNReal.ofReal (PlanarFourier.gridWeight j (pairIndex k) x *
            ‖PlanarFourier.angularProject j (Fin.cast (count_eq j) θ) h x‖^2) := by
        apply lintegral_congr_ae
        filter_upwards [projection_ae j θ h] with x hx
        rw [hx,weight_eq]
      simp_rw [he,energy_eq]
      let F (θ:Fin (PlanarFourier.sectorCount j)) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (PlanarFourier.gridWeight j (pairIndex k) x*‖PlanarFourier.angularProject j θ h x‖^2)
      change (∑ θ:Fin (arcCount j), F ((finCongr (count_eq j)) θ)) ≤ _
      exact (Fintype.sum_equiv (finCongr (count_eq j)) (fun θ=>F ((finCongr (count_eq j)) θ)) F (fun _=>rfl)).trans_le (H j (pairIndex k) h hh)
    · intro j hj x
      simp_rw [weight_eq]
      let F (q:ℤ×ℤ) : ℝ≥0∞ := ENNReal.ofReal ((PlanarFourier.gridWeight j q x)⁻¹)
      change (∑' k:Fin 2→ℤ,F (pairIndex k)) ≤ _
      exact (pairIndex.tsum_eq F).trans_le (K j x)

end
end PalomarQ24
