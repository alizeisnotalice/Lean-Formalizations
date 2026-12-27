module

public import Solution.Discrete

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Classical ENNReal Topology Matrix.Norms.Elementwise ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
namespace PalomarR407
attribute [local instance] slMeasurable
variable {d : ℕ}

namespace BudgetBridge
open R407
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 280000

/-- The infimum in either multiplier norm is a valid bound on each test
when the infimum is finite. The zero-input case does not divide by zero. -/
lemma test_at_bound {P : ℝ≥0∞ → Prop} {B a b : ℝ≥0∞}
    (h : (⨅ C, ⨅ _ : P C, C) ≤ B) (hb : b < ⊤)
    (hB : B < ⊤) (ht : ∀ C, P C → a ≤ C * b) : a ≤ B * b := by
  by_cases hz : b = 0
  · obtain ⟨C, hc⟩ := iInf_lt_iff.mp (h.trans_lt hB)
    obtain ⟨hC, _⟩ := iInf_lt_iff.mp hc
    simpa [hz] using ht C hC
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h (zero_le (a:=b)))
    rw [ENNReal.iInf_mul_of_ne hz hb.ne]
    refine le_iInf fun C => ?_
    rw [ENNReal.iInf_mul_of_ne hz hb.ne]
    exact le_iInf fun hc => ht C hc

lemma fourier_cap {H : Type} [MeasurableSpace H] [TopologicalSpace H]
    (R : Regular H) (p : ℝ) (M : H → ℂ) (k : ℕ) {B : ℝ≥0∞} (hB : B < ⊤) :
    fourier R p M k ≤ B ↔
      ∀ f : Kernels H k, (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) →
        kernelNorm R p f < ⊤ →
        kernelNorm R p (fun i j x => M x * f i j x) ≤ B * kernelNorm R p f := by
  unfold fourier
  constructor
  · intro h f hf ht
    exact test_at_bound h ht hB (fun _ hc => hc f hf ht)
  · intro h
    exact iInf_le_of_le B (iInf_le_of_le h le_rfl)

variable {Γ : Subgroup (SL d)}

def action (m : Γ → ℂ) (F : Finset Γ) {k : ℕ}
    (A : Matrix (F × Fin k) (F × Fin k) ℂ) : Matrix (F × Fin k) (F × Fin k) ℂ :=
  Matrix.of fun i j => m (i.1.val * j.1.val⁻¹) * A i j

lemma schur_cap (p : ℝ) (m : Γ → ℂ) (k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    schur p m k ≤ ENNReal.ofReal B ↔
      ∀ (F : Finset Γ) (A : Matrix (F × Fin k) (F × Fin k) ℂ),
        finiteSchatten p (action m F A) ≤ B * finiteSchatten p A := by
  unfold schur
  constructor
  · intro h F A
    have he : ENNReal.ofReal (schatten p (action m F A)) ≤
        ENNReal.ofReal B * ENNReal.ofReal (schatten p A) :=
      test_at_bound h ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (fun _ hc => hc F A)
    rw [schatten_eq_finiteSchatten, schatten_eq_finiteSchatten, ← ENNReal.ofReal_mul hB] at he
    have hnn := mul_nonneg hB (finiteSchatten_nonneg p A)
    simp only [finiteSchatten_decEq_canonical] at he hnn ⊢
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp he
  · intro h
    refine iInf_le_of_le (ENNReal.ofReal B) (iInf_le_of_le ?_ le_rfl)
    intro F A
    rw [schatten_eq_finiteSchatten, schatten_eq_finiteSchatten, ← ENNReal.ofReal_mul hB]
    simpa only [finiteSchatten_decEq_canonical] using! ENNReal.ofReal_le_ofReal (h F A)

lemma scalar_budget (m : Γ → ℂ) {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B) :
    schur p m 1 ≤ ENNReal.ofReal B ↔ finiteLabelSchurBound m p B := by
  rw [schur_cap p m 1 hB]
  constructor
  · intro h F A
    let j : F ↪ F × Fin 1 := ⟨fun i => (i,0), fun _ _ e => congrArg Prod.fst e⟩
    have he : action m F (matrixZeroExtend j A) = matrixZeroExtend j (finiteLabelSchur m F A) := by
      apply schur_zero_extend
      intro i l
      rfl
    have hb := h F (matrixZeroExtend j A)
    rw [he] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend j _ hp, finiteSchatten_zero_extend j _ hp] at hb
    exact hb
  · intro h F A
    let j : F × Fin 1 ↪ F := ⟨Prod.fst, fun _ _ e => Prod.ext e (Subsingleton.elim _ _)⟩
    have he : finiteLabelSchur m F (matrixZeroExtend j A) = matrixZeroExtend j (action m F A) := by
      apply schur_zero_extend
      intro i l
      rfl
    have hb := h F (matrixZeroExtend j A)
    rw [he] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend j _ hp, finiteSchatten_zero_extend j _ hp] at hb
    exact hb

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable [DiscreteTopology Γ]
local instance subgroupCount (Γ : Subgroup (SL d)) [DiscreteTopology Γ] : Countable Γ :=
  subgroupCountable_of_discrete Γ

/-- Exact conversion between subtype corners and arbitrary finite labels.
No blowup in either the multiplier bound or the matrix size occurs. -/
lemma cb_budget (m : Γ → ℂ) {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B) :
    schurCB p m ≤ ENNReal.ofReal B ↔ actualSchurCbBudget p m B := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [actualSchurCbBudget_iff_rectangular p m B]
  unfold schurCB
  rw [iSup_le_iff]
  constructor
  · intro h
    refine ⟨hB, ?_⟩
    intro n k ι A
    cases k with
    | zero =>
      have ha : A = 0 := Subsingleton.elim _ _
      have hb : schurAmplify m ι A = 0 := Subsingleton.elim _ _
      rw [hb, ha, finiteSchatten_zero hp0, mul_zero]
    | succ k =>
      let F : Finset Γ := Finset.univ.map ι
      let e : Fin n ↪ F :=
        ⟨fun i => ⟨ι i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
          fun _ _ hij => ι.injective (congrArg Subtype.val hij)⟩
      let j := e.prodMap (Function.Embedding.refl (Fin (k+1)))
      have he : action m F (matrixZeroExtend j A) = matrixZeroExtend j (schurAmplify m ι A) := by
        apply schur_zero_extend
        intro i l
        rfl
      have hb := (schur_cap p m (k+1) hB).mp (h k) F (matrixZeroExtend j A)
      rw [he] at hb
      simp only [finiteSchatten_decEq_canonical] at hb ⊢
      rw [finiteSchatten_zero_extend j _ hp0, finiteSchatten_zero_extend j _ hp0] at hb
      exact hb
  · rintro ⟨_, h⟩ k
    apply (schur_cap p m (k+1) hB).mpr
    intro F A
    let e := Fintype.equivFin F
    let ι : Fin (Fintype.card F) ↪ Γ :=
      e.symm.toEmbedding.trans (Function.Embedding.subtype (fun g => g ∈ F))
    let j := e.toEmbedding.prodMap (Function.Embedding.refl (Fin (k+1)))
    have he : schurAmplify m ι (matrixZeroExtend j A) = matrixZeroExtend j (action m F A) := by
      apply schur_zero_extend
      intro i l
      change m (i.1.val * l.1.val⁻¹) =
        m ((e.symm (e i.1)).val * (e.symm (e l.1)).val⁻¹)
      rw [e.symm_apply_apply, e.symm_apply_apply]
    have hb := h _ _ ι (matrixZeroExtend j A)
    rw [he] at hb
    simp only [finiteSchatten_decEq_canonical] at hb ⊢
    rw [finiteSchatten_zero_extend j _ hp0, finiteSchatten_zero_extend j _ hp0] at hb
    exact hb

lemma cb_finite (m : Γ → ℂ) {p : ℝ} (hp : 1 < p) :
    schurCB p m < ⊤ ↔ SchurCoreCbBounded p m := by
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [← actualSchurCbBounded_iff_paper]
  constructor
  · intro h
    exact ⟨(schurCB p m).toReal, (cb_budget m hp ENNReal.toReal_nonneg).mp
      (by rw [ENNReal.ofReal_toReal h.ne])⟩
  · rintro ⟨B, hB⟩
    exact ((cb_budget m hp hB.1).mpr hB).trans_lt ENNReal.ofReal_lt_top

/-- The older orbit-model quotient and the finite-corner norm in the
challenge agree at every real budget, before taking the infimum. -/
lemma orbit_quotient (hd : 2 ≤ d) (Γ : Subgroup (SL d)) [DiscreteTopology Γ]
    (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    ∃ Q : PaperRealizationDomain Γ.subtype, ∀ m : Γ → ℂ, ∀ B : ℝ,
      B ∈ actualQuotientBudgets Q.D Q.hD Γ.subtype Q.hdis Q.e Q.he p m ↔
      0 ≤ B ∧ schurCB p m ≤ ENNReal.ofReal B := by
  have hi : Topology.IsInducing (matRep Γ.subtype) := by
    have he : Topology.IsInducing (fun g : SL d => (g : V d)) :=
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.isInducing
    exact he.comp (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ Γ)).isInducing
  letI : DiscreteTopology (Set.range (matRep Γ.subtype)) :=
    isDiscrete_iff_discreteTopology.mp hi.isDiscrete_range
  let Q := paperRealizationDomain Γ.subtype Subtype.val_injective (by omega : 0 < d)
  refine ⟨Q, ?_⟩
  intro m B
  rw [actual_quotient_budget_eq_all Q.D Q.hD Γ.subtype Q.hDX Q.hU Q.hdis Q.e Q.he
    p Q.hpos Q.hHom m]
  change actualSchurCbBudget p m B ↔ _
  exact ⟨fun h => ⟨h.1, (cb_budget m hp h.1).mpr h⟩,
    fun h => (cb_budget m hp h.1).mp h.2⟩

/-- The same fixed phase acts boundedly on every amplification of every
positive-volume orbit realization of the subgroup. -/
lemma orbit_phase (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) [DiscreteTopology FreeSub]
    (Q : PaperRealizationDomain FreeSub.subtype) :
    ∃ (B : ℝ) (h : ∀ g : FreeSub, ‖restrictSymbol phase g‖ ≤ B),
      actualFourierCbBudget Q.D Q.hD FreeSub.subtype Q.hdis Q.e Q.he p
        (fun z => restrictSymbol phase z.2)
        ((measurable_of_countable (restrictSymbol phase)).comp measurable_snd)
        (fun z => h z.2) B := by
  let m := restrictSymbol phase
  have hf : schurCB p m < ⊤ := phase_schurCB p hp
  have hb := (cb_budget m hp (ENNReal.toReal_nonneg (a := schurCB p m))).mp
    (by rw [ENNReal.ofReal_toReal hf.ne])
  have hm := finiteLabelSchurBound_symbol m (zero_lt_one.trans hp) hb.2.1
  exact ⟨_, hm, actualSchurCbBudget_ambient Q.D Q.hD FreeSub.subtype Q.hdis Q.e Q.he p
    Q.hpos m hm hb⟩

end BudgetBridge

/- Insert after TraceCompletion, Discrete and Budgets. -/
namespace AmbientBridge

open R407

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

local instance slBorel (n : ℕ) : BorelSpace (SL n) := ⟨rfl⟩
variable {Γ : Subgroup (SL d)} {k : ℕ} [DiscreteTopology Γ] [Countable Γ]

local instance haarSigma : SigmaFinite (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact (inferInstance : SigmaFinite ((volume : Measure (R407.RealMat d)).prod (Measure.count : Measure Γ)))

lemma assoc (x y z : G Γ) : mulG (mulG x y) z = mulG x (mulG y z) := by
  let e := actualGCoords Γ.subtype
  exact congrArg e (mul_assoc (e.symm x) (e.symm y) (e.symm z))

lemma mul_measurable : Measurable (fun z : G Γ × G Γ => mulG z.1 z.2) := by
  let e := actualGHomeo Γ.subtype
  have hc : Continuous (fun z : G Γ × G Γ => mulG z.1 z.2) :=
    e.continuous.comp ((e.symm.continuous.comp continuous_fst).mul
      (e.symm.continuous.comp continuous_snd))
  exact hc.measurable

lemma inv_measurable : Measurable (invG (Γ := Γ)) := by
  let e := actualGHomeo Γ.subtype
  have he : invG (Γ := Γ) = fun z => e ((e.symm z)⁻¹) := by
    funext z
    exact congrArg e (actualG_inv Γ.subtype z.1 z.2).symm
  rw [he]
  exact (e.continuous.comp e.symm.continuous.inv).measurable

lemma haar_left (g : G Γ) :
    MeasurePreserving (mulG g) (haar Γ) (haar Γ) := by
  unfold haar
  rw [dx_eq]
  exact leftCoords_preserving Γ.subtype g.1 g.2

/-- For each input column the exceptional set may depend on the integration
variable. Swap the two Haar variables before using integral congruence. -/
lemma right_inside (g : G Γ) (u v : Hilbert (haar Γ) k)
    (hv : ∀ᵐ z ∂ampMeasure (haar Γ) k, v z = u (mulG z.1 g,z.2)) :
    ∀ᵐ x ∂haar Γ, ∀ j : Fin k, ∀ᵐ y ∂haar Γ,
      v (mulG (invG y) x,j) = u (mulG (invG y) (mulG x g),j) := by
  have hcol : ∀ᵐ x ∂haar Γ, ∀ j : Fin k, v (x,j) = u (mulG x g,j) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hv] with x hx
    exact Measure.ae_count_iff.mp hx
  apply ae_all_iff.mpr
  intro j
  let P : G Γ → G Γ → Prop := fun y x =>
    v (mulG (invG y) x,j) = u (mulG (invG y) (mulG x g),j)
  have hset : MeasurableSet {z : G Γ × G Γ | P z.1 z.2} := by
    have hy : Measurable (fun z : G Γ × G Γ => invG z.1) := (inv_measurable (Γ := Γ)).comp measurable_fst
    have hx : Measurable (fun z : G Γ × G Γ => mulG z.2 g) :=
      mul_measurable.comp (measurable_snd.prodMk measurable_const)
    exact measurableSet_eq_fun
      ((Lp.stronglyMeasurable v).measurable.comp
        ((mul_measurable.comp (hy.prodMk measurable_snd)).prodMk measurable_const))
      ((Lp.stronglyMeasurable u).measurable.comp
        ((mul_measurable.comp (hy.prodMk hx)).prodMk measurable_const))
  apply (Measure.ae_ae_comm (p := P) hset).mp
  apply Eventually.of_forall
  intro y
  filter_upwards [(haar_left (invG y)).quasiMeasurePreserving.ae hcol] with x hx
  simpa only [P, assoc] using hx j

/-- Every ambient convolution operator commutes with all right translations.
There is no extra integrability assumption on its kernel. -/
lemma convolution_vn {f : Kernels (G Γ) k} {A : Op (haar Γ) k}
    (hc : Convolution (ambient Γ) f A) : InVN (ambient Γ) A := by
  intro g u v hv
  have ha := (TraceBridge.amp_right (k := k) g).quasiMeasurePreserving.ae (hc u)
  have he := (Measure.quasiMeasurePreserving_fst
    (ν := (Measure.count : Measure (Fin k)))).ae (right_inside g u v hv)
  filter_upwards [hc v,ha,he] with z hz hz' he'
  refine hz.trans (Eq.trans ?_ hz'.symm)
  apply Finset.sum_congr rfl
  intro j _
  exact integral_congr_ae ((he' j).mono fun y hy => congrArg (f z.2 j y * ·) hy)

/-- A finite infimum over convolution operators forces a unique operator in
the required von Neumann algebra. -/
lemma finite_kernel {p : ℝ} {f : Kernels (G Γ) k}
    (hf : kernelNorm (ambient Γ) p f < ⊤) :
    ∃! A : Op (haar Γ) k, Convolution (ambient Γ) f A ∧
      InVN (ambient Γ) A ∧ kernelNorm (ambient Γ) p f = lp (ambient Γ) p A := by
  unfold kernelNorm at hf
  obtain ⟨A,hA⟩ := iInf_lt_iff.mp hf
  obtain ⟨hc,_⟩ := iInf_lt_iff.mp hA
  exact ⟨A, ⟨hc, convolution_vn hc, kernelNorm_eq hc p⟩,
    fun _ hb => convolution_unique hb.1 hc⟩

open scoped InnerProductSpace

/-- Inversion preserves the specific product Haar measure. In group-first
coordinates its second component is a volume-preserving linear map. -/
lemma haar_inv : MeasurePreserving (invG (Γ := Γ)) (haar Γ) (haar Γ) := by
  letI : (volume : Measure (RealMat d)).IsAddHaarMeasure := by
    change (volume : Measure (Fin d → Fin d → ℝ)).IsAddHaarMeasure
    rw [volume_pi]
    letI : (volume : Measure (Fin d → ℝ)).IsAddHaarMeasure := by
      rw [volume_pi]
      infer_instance
    infer_instance
  letI : MeasurableInv Γ := ⟨measurable_of_countable _⟩
  let φ := fun (g : Γ) (v : RealMat d) => -matrixAction Γ.subtype g⁻¹ v
  have hm : Measurable (Function.uncurry φ) :=
    ((action_continuous_joint Γ.subtype).measurable.comp
      (measurable_snd.prodMk (measurable_inv.comp measurable_fst))).neg
  have hs := (Measure.measurePreserving_inv (Measure.count : Measure Γ)).skew_product
    (g := φ) (μc := (volume : Measure (RealMat d))) (μd := volume) hm
    (Eventually.of_forall fun g => ((Measure.measurePreserving_neg volume).comp
      (matrixAction_measurePreserving Γ.subtype g⁻¹)).map_eq)
  unfold haar
  rw [dx_eq]
  exact (Measure.measurePreserving_swap (μ := (Measure.count : Measure Γ))
    (ν := (volume : Measure (RealMat d)))).comp (hs.comp Measure.measurePreserving_swap)

abbrev L (Γ : Subgroup (SL d)) := Lp ℂ 2 (haar Γ)

/-- Pulling back by y ↦ y⁻¹x is an onto L² isometry. -/
def flipAt (x : G Γ) : G Γ ≃ᵐ G Γ where
  toFun y := mulG (invG y) x
  invFun z := mulG x (invG z)
  left_inv y := by
    let e := actualGCoords Γ.subtype
    have hi (z : G Γ) : invG z = e ((e.symm z)⁻¹) :=
      congrArg e (actualG_inv Γ.subtype z.1 z.2).symm
    change mulG x (invG (mulG (invG y) x)) = y
    rw [hi,hi]
    change e (e.symm x * ((e.symm y)⁻¹ * e.symm x)⁻¹) = y
    simp
  right_inv z := by
    let e := actualGCoords Γ.subtype
    have hi (y : G Γ) : invG y = e ((e.symm y)⁻¹) :=
      congrArg e (actualG_inv Γ.subtype y.1 y.2).symm
    change mulG (invG (mulG x (invG z))) x = z
    rw [hi,hi]
    change e ((e.symm x * (e.symm z)⁻¹)⁻¹ * e.symm x) = z
    simp
  measurable_toFun := mul_measurable.comp (inv_measurable.prodMk measurable_const)
  measurable_invFun := mul_measurable.comp (measurable_const.prodMk inv_measurable)

lemma flip_preserving (x : G Γ) : MeasurePreserving (flipAt x) (haar Γ) (haar Γ) := by
  have hr : MeasurePreserving (fun y => mulG y x) (haar Γ) (haar Γ) := by
    unfold haar
    rw [dx_eq]
    exact rightCoords_preserving Γ.subtype x.1 x.2
  exact hr.comp haar_inv

def flipUnitary (x : G Γ) : L Γ ≃ₗᵢ[ℂ] L Γ :=
  lpPullbackEquiv (flipAt x) (flip_preserving x)

def column (j : Fin k) (u : L Γ) : Hilbert (haar Γ) k :=
  assembleCountL2 (haar Γ) (_root_.lp.single 2 j u)

lemma column_ae (j l : Fin k) (u : L Γ) :
    ∀ᵐ x ∂haar Γ, column j u (x,l) = if l = j then u x else 0 := by
  have he := assembleCountL2_ae (haar Γ) (_root_.lp.single 2 j u)
  filter_upwards [Measure.ae_ae_of_ae_prod he, Lp.coeFn_zero ℂ 2 (haar Γ)] with x hx hz
  have hl := Measure.ae_count_iff.mp hx l
  change column j u (x,l) = (_root_.lp.single 2 j u : FiberFamily (I := Fin k) (haar Γ)) l x at hl
  rw [hl]
  by_cases h : l = j
  · subst l
    simp
  · rw [_root_.lp.single_apply_ne _ _ _ h, if_neg h]
    exact hz

/-- Extract the scalar coefficient of a matrix convolution operator by testing
one input column. The equality holds for every L² vector as an a.e. formula. -/
lemma extract {f : Kernels (G Γ) k} {A : Op (haar Γ) k}
    (hc : Convolution (ambient Γ) f A) (i j : Fin k) (hf : MemLp (f i j) 2 (haar Γ))
    (u : L Γ) :
    ∀ᵐ x ∂haar Γ, A (column j u) (x,i) =
      ⟪star (hf.toLp (f i j)), flipUnitary x u⟫_ℂ := by
  filter_upwards [Measure.ae_ae_of_ae_prod (hc (column j u))] with x hx
  have hi := Measure.ae_count_iff.mp hx i
  change A (column j u) (x,i) =
    ∑ l : Fin k, ∫ y, f i l y * column j u (mulG (invG y) x,l) ∂haar Γ at hi
  rw [hi, Finset.sum_eq_single j]
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(flip_preserving x).quasiMeasurePreserving.ae (column_ae j j u),
      Lp.coeFn_star (hf.toLp (f i j)), hf.coeFn_toLp,
      lpPullbackEquiv_ae (flipAt x) (flip_preserving x) u] with y hv hs hy hu
    change column j u (mulG (invG y) x,j) = if j = j then u (flipAt x y) else 0 at hv
    change flipUnitary x u y = u (flipAt x y) at hu
    rw [hv, if_pos rfl, RCLike.inner_apply', hs, Pi.star_apply, hy, hu]
    simp
  · intro l _ hl
    apply integral_eq_zero_of_ae
    filter_upwards [(flip_preserving x).quasiMeasurePreserving.ae (column_ae j l u)] with y hy
    change column j u (mulG (invG y) x,l) = if l = j then u (flipAt x y) else 0 at hy
    rw [hy, if_neg hl, mul_zero]
    rfl
  · simp

/-- Two L² convolution kernels for the same operator coincide. A countable
dense sequence permits a common choice of x in the column identities. -/
lemma kernel_unique {f g : Kernels (G Γ) k} {A : Op (haar Γ) k}
    (hc : Convolution (ambient Γ) f A) (hc' : Convolution (ambient Γ) g A)
    (i j : Fin k) (hf : MemLp (f i j) 2 (haar Γ)) (hg : MemLp (g i j) 2 (haar Γ)) :
    f i j =ᵐ[haar Γ] g i j := by
  by_cases hz : haar Γ = 0
  · simp [hz,Filter.EventuallyEq]
  letI : NeZero (haar Γ) := ⟨hz⟩
  letI : SecondCountableTopology Γ := DiscreteTopology.secondCountableTopology_of_countable
  letI : MeasurableSpace.CountablyGenerated (V d) :=
    (inferInstance : MeasurableSpace.CountablyGenerated (R407.RealMat d))
  letI : MeasurableSpace.CountablyGenerated (G Γ) := inferInstance
  letI : IsSeparable (haar Γ) := inferInstance
  letI : Fact ((2:ℝ≥0∞) ≠ (⊤:ℝ≥0∞)) := ⟨by norm_num⟩
  letI : SecondCountableTopology (Lp ℂ 2 (haar Γ)) := Lp.SecondCountableTopology
  letI : TopologicalSpace.SeparableSpace (L Γ) := (inferInstance : TopologicalSpace.SeparableSpace (Lp ℂ 2 (haar Γ)))
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq (L Γ)
  let F := star (hf.toLp (f i j))
  let G' := star (hg.toLp (g i j))
  have he : ∀ᵐ x ∂haar Γ, ∀ n : ℕ,
      ⟪F, flipUnitary x (u n)⟫_ℂ = ⟪G', flipUnitary x (u n)⟫_ℂ := by
    refine ae_all_iff.mpr fun n => ?_
    filter_upwards [extract hc i j hf (u n), extract hc' i j hg (u n)] with x h h'
    exact h.symm.trans h'
  obtain ⟨x,hx⟩ := he.exists
  have hFG : F = G' := by
    apply ext_inner_right ℂ
    intro v
    obtain ⟨w,rfl⟩ := (flipUnitary x).surjective v
    exact hu.induction_on (p := fun y : L Γ =>
      ⟪F, flipUnitary x y⟫_ℂ = ⟪G', flipUnitary x y⟫_ℂ) w
      (isClosed_eq (continuous_const.inner (flipUnitary x).continuous)
        (continuous_const.inner (flipUnitary x).continuous)) hx
  exact (hf.toLp_eq_toLp_iff hg).mp (star_injective hFG)

/-- Evaluate the infimum defining the specified Plancherel weight whenever
the square root has an L² kernel. This is independent of the representative. -/
lemma plancherel_eq {A : Op (haar Γ) k} {f : Kernels (G Γ) k}
    (hf : ∀ i j, MemLp (f i j) 2 (haar Γ))
    (hc : Convolution (ambient Γ) f (positiveRoot A)) :
    plancherel (ambient Γ) A = ∑ i, ∑ j, (eLpNorm (f i j) 2 (haar Γ)) ^ 2 := by
  unfold plancherel
  apply le_antisymm
  · refine iInf_le_of_le f ?_
    exact iInf_le_of_le (show (∀ i j,MemLp (f i j) 2 (ambient Γ).μ) ∧
      Convolution (ambient Γ) f (positiveRoot A) from ⟨hf,hc⟩) le_rfl
  · refine le_iInf fun g => le_iInf fun hg => le_of_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eLpNorm_congr_ae (kernel_unique hc hg.2 i j (hf i j) (hg.1 i j))]
    rfl

/-- An operator and an L² square-root kernel at a fixed exponent. -/
def Witness (p : ℝ) (f : Kernels (G Γ) k) (A : Op (haar Γ) k) (b : Kernels (G Γ) k) : Prop :=
  Convolution (ambient Γ) f A ∧ (∀ i j, MemLp (b i j) 2 (haar Γ)) ∧
    Convolution (ambient Γ) b (positiveRoot (modulusPower A p))

def value (p : ℝ) (b : Kernels (G Γ) k) : ℝ≥0∞ :=
  (∑ i, ∑ j, (eLpNorm (b i j) 2 (haar Γ)) ^ 2) ^ (1 / p)

lemma witness_value {p : ℝ} {f b : Kernels (G Γ) k} {A : Op (haar Γ) k}
    (hw : Witness p f A b) : kernelNorm (ambient Γ) p f = value p b := by
  unfold value
  rw [kernelNorm_eq hw.1, lp, plancherel_eq hw.2.1 hw.2.2]

lemma finite_iff {p : ℝ} (hp : 0 < p) (f : Kernels (G Γ) k) :
    kernelNorm (ambient Γ) p f < ⊤ ↔
      ∃ (A : Op (haar Γ) k) (b : Kernels (G Γ) k), Witness p f A b := by
  constructor
  · intro h
    obtain ⟨A,⟨hc,_,he⟩,_⟩ := finite_kernel h
    rw [he, lp] at h
    have hw : plancherel (ambient Γ) (modulusPower A p) < ⊤ := by
      by_contra! hn
      rw [top_le_iff.mp hn, ENNReal.top_rpow_of_pos (by positivity)] at h
      exact lt_irrefl _ h
    unfold plancherel at hw
    obtain ⟨b,hb⟩ := iInf_lt_iff.mp hw
    obtain ⟨hbc,_⟩ := iInf_lt_iff.mp hb
    exact ⟨A,b,hc,hbc⟩
  · rintro ⟨A,b,hw⟩
    rw [witness_value hw]
    unfold value
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    apply ne_of_lt
    exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ =>
      lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hw.2.1 i j).eLpNorm_lt_top.ne)

/-- Eliminate all three infima in the ambient multiplier test. In particular
the output kernel must also have an L² square root at the same exponent. -/
lemma fourier_iff (p : ℝ) (hp : 0 < p) (M : G Γ → ℂ) (k : ℕ)
    (B : ℝ≥0∞) (hB : B < ⊤) :
    fourier (ambient Γ) p M k ≤ B ↔
      ∀ (f : Kernels (G Γ) k), (∀ i j, Continuous (f i j) ∧ HasCompactSupport (f i j)) →
      ∀ (A : Op (haar Γ) k) (b : Kernels (G Γ) k), Witness p f A b →
      ∃ (T : Op (haar Γ) k) (c : Kernels (G Γ) k),
        Witness p (fun i j x => M x * f i j x) T c ∧ value p c ≤ B * value p b := by
  rw [BudgetBridge.fourier_cap _ _ _ _ hB]
  constructor
  · intro h f hf A b hw
    have ht := (finite_iff hp f).mpr ⟨A,b,hw⟩
    have he := h f hf ht
    obtain ⟨T,c,hc⟩ := (finite_iff hp _).mp (he.trans_lt (ENNReal.mul_lt_top hB ht))
    rw [witness_value hc,witness_value hw] at he
    exact ⟨T,c,hc,he⟩
  · intro h f hf ht
    obtain ⟨A,b,hw⟩ := (finite_iff hp f).mp ht
    obtain ⟨T,c,hc,he⟩ := h f hf A b hw
    rw [witness_value hc,witness_value hw]
    exact he

end AmbientBridge

/- Insert inside PalomarR407, after the existing CoordinateBridge and TraceBridge.
   This section uses R407.ActualDiagonalGeneration and R407.ActualPartialFourier. -/

end PalomarR407
