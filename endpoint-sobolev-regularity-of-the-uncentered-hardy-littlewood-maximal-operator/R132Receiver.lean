module

public import Mathlib
public import R132Markov
public import R17.ActualSmoothVariation

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Finset R17
open scoped Topology ENNReal NNReal Classical BigOperators
namespace PTZ.R132.MeasureGrid
variable {d M N : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3400000

/-- Positive dyadic widths, indexed by the frozen levels starting at one. -/
lemma scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

/-- The frozen and the normalized tensor-hat conventions coincide pointwise. -/
lemma hat_eq (k : ℕ) (p : Grid d) : PTZ.R132.hat k p = tensorHat (scale k) p := by
  funext x
  unfold PTZ.R132.hat tensorHat
  apply prod_congr rfl
  intro i _
  change max (1 - |x i - scale k * (p i:ℝ)| / scale k) 0 =
    max 0 (1 - |x i / scale k - (p i:ℝ)|)
  rw [max_comm,show x i / scale k - (p i:ℝ) =
    (x i - scale k * (p i:ℝ)) / scale k by field_simp [(scale_pos k).ne'] <;> ring,
    abs_div,abs_of_pos (scale_pos k)]

/-- The forward grid at time k is the physical grid at level k+1. -/
lemma level_scale (N k : ℕ) : forwardScale (scale (N+1)) N k = scale (k+1) := by
  unfold forwardScale scale
  simp only [pow_succ]
  field_simp
  <;> ring

/-- A shift by one is a bijection from the source time range to the frozen levels. -/
lemma level_sum {E : Type*} [AddCommMonoid E] (N : ℕ) (f : ℕ → E) :
    (∑ k ∈ Finset.Icc 1 (N+1), f k) = ∑ k ∈ Finset.range (N+1), f (k+1) := by
  have h : Finset.Icc 1 (N+1) = (Finset.range (N+1)).image Nat.succ := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨l,hl,rfl⟩; omega
  rw [h,sum_image (fun _ _ _ _ he => Nat.succ.inj he)]

/-- Exact identification of each nodal mass on the padded box. -/
lemma level_mass (v : Derivative d) (k : ℕ) (hk : k ≤ N) (q : LatticeIndex d M) :
    mass v (k+1) q.val = levelWeight (scale (N+1)) N v k q := by
  unfold mass moment levelWeight weight vec
  rw [hat_eq,← level_scale N k,forwardScale_physical _ hk]

/-- A nonzero moment determines its unit direction uniquely. -/
lemma level_unit (v : Derivative d) (e : Space d) (k : ℕ) (hk : k ≤ N) (q : LatticeIndex d M)
    (w : Space d) (hw : moment v (k+1) q.val = mass v (k+1) q.val • w)
    (h : 0 < mass v (k+1) q.val) : levelDirection e (scale (N+1)) N v k q = w := by
  unfold levelDirection unitDir
  have he := level_mass v k hk q
  unfold levelWeight at he
  rw [← he,if_neg h.ne']
  unfold moment at hw
  rw [hat_eq,← level_scale N k,forwardScale_physical _ hk] at hw
  change (mass v (k+1) q.val)⁻¹ • (∫ᵛ x, tensorHat (physicalScale (scale (N+1)) (N-k))
    q.val x ∂•v) = _
  rw [hw,smul_smul,inv_mul_cancel₀ h.ne',one_smul]

/-- The common finite box contains all positive moments and all their receiver
cubes lie in the relevant interior regions at earlier levels. -/
lemma receiver_padding {v : Derivative d} {B : ℕ}
    (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ scale (N+1)*(B:ℝ))
    (hM : (B:ℝ) + 30*(2:ℝ)^N < M)
    (k : ℕ) (hk : k ≤ N) (q : Grid d) (hq : 0 < mass v (k+1) q) :
    q ∈ gridBox d M ∧ ∀ x ∈ neighborhood (k+1) q, ∀ j ≤ k,
      ∀ i, |x i| < forwardScale (scale (N+1)) N j * (M:ℝ) := by
  let s := forwardScale (scale (N+1)) N
  have hp := forwardScale_pos (scale_pos (N+1)) N
  have h0 : s N = scale (N+1) := level_scale N N
  have hmono {l j:ℕ} (hl:l≤ j) : s j≤ s l := halvingScale_mono s hp (forwardScale_half _ N) hl
  have hs : scale (N+1) ≤ scale (k+1) := by
    rw [← h0,← level_scale N k]
    exact hmono hk
  have h1 : scale (k+1) ≤ scale (N+1)*(2:ℝ)^N := by
    rw [← level_scale N k]
    simpa [s,forwardScale] using hmono (Nat.zero_le k)
  have hbm : (B:ℝ) ≤ M := by linarith [show 0 ≤ (2:ℝ)^N by positivity]
  have hw : 0 < weight (scale (k+1)) q v := by
    unfold mass moment at hq
    rw [hat_eq] at hq
    exact hq
  constructor
  · by_contra h
    have hz : tensorHat (scale (k+1)) q =ᵐ[v.variation] 0 := by
      filter_upwards [hbox] with y hy
      exact omitted_grid_hat_zero (scale_pos _) (fun i => (hy i).trans
        (mul_le_mul hs hbm (Nat.cast_nonneg _) (scale_pos _).le)) h
    have he : vec (scale (k+1)) q v = 0 := VectorMeasure.integral_eq_zero_of_ae hz
    simp [weight,he] at hw
  · intro x hx j hj i
    have hc := center_bound (scale_pos _) hbox hw i
    have hx' : |x i - gridCenter (scale (k+1)) q i| ≤ 24 * scale (k+1) := hx i
    have ht := abs_add_le (x i - gridCenter (scale (k+1)) q i) (gridCenter (scale (k+1)) q i)
    rw [sub_add_cancel] at ht
    have hmargin := mul_lt_mul_of_pos_left hM (scale_pos (N+1))
    have hbot : scale (N+1) ≤ s j := by rw [← h0]; exact hmono (hj.trans hk)
    exact (show |x i| < scale (N+1) * (M:ℝ) by
      nlinarith only [ht,hx',hc,h1,hmargin,scale_pos (k+1)]).trans_le
        (mul_le_mul_of_nonneg_right hbot (Nat.cast_nonneg _))

/-- Convert a finite nonnegative receiver budget to the extended sum over
the entire lattice. Vanishing masses remove every term outside the box. -/
lemma receiver_sum {v : Derivative d} (hv : v.variation Set.univ < ⊤) {B : ℕ}
    (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ scale (N+1)*(B:ℝ))
    (hM : (B:ℝ) + 30*(2:ℝ)^N < M)
    (f : ℕ → Grid d → ℝ≥0∞) (g : ℕ → LatticeIndex d M → ℝ)
    (hg : ∀ k q, 0 ≤ g k q)
    (h : ∀ k, k ≤ N → ∀ q : LatticeIndex d M, 0 < mass v (k+1) q.val →
        f (k+1) q.val ≤ ENNReal.ofReal (g k q)) {C : ℝ}
    (hbound : (∑ k ∈ Finset.range (N+1), ∑ q,
      levelWeight (scale (N+1)) N v k q * g k q) ≤ C * v.variation.real Set.univ) :
    (∑ k ∈ Finset.Icc 1 (N+1), ∑' q : Grid d, ENNReal.ofReal (mass v k q) * f k q)
      ≤ ENNReal.ofReal C * v.variation Set.univ := by
  have hpos (k) (q : LatticeIndex d M) :
      0 ≤ levelWeight (scale (N+1)) N v k q * g k q :=
    mul_nonneg (norm_nonneg _) (hg _ _)
  have hreal : ENNReal.ofReal (C * v.variation.real Set.univ) =
      ENNReal.ofReal C * v.variation Set.univ := by
    rw [mul_comm C,measureReal_def,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hv.ne,mul_comm]
  rw [level_sum,← hreal]
  apply le_trans _ (ENNReal.ofReal_le_ofReal hbound)
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sum_nonneg fun q _ => hpos k q)]
  apply sum_le_sum
  intro k hk
  have hk' : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hzsum : (∑' q : Grid d, ENNReal.ofReal (mass v (k+1) q) * f (k+1) q) =
      ∑ q ∈ gridBox d M, ENNReal.ofReal (mass v (k+1) q) * f (k+1) q := by
    apply tsum_eq_sum
    intro q hq
    have hz : mass v (k+1) q ≤ 0 := le_of_not_gt (fun hh =>
      hq (receiver_padding hbox hM k hk' q hh).1)
    rw [ENNReal.ofReal_of_nonpos hz,zero_mul]
  rw [hzsum]
  rw [← Finset.sum_attach (gridBox d M),ENNReal.ofReal_sum_of_nonneg (fun q _ => hpos k q)]
  apply sum_le_sum
  intro q _
  rw [ENNReal.ofReal_mul (show 0 ≤ levelWeight (scale (N+1)) N v k q from norm_nonneg _),
    ← level_mass v k hk' q]
  by_cases hq : 0 < mass v (k+1) q.val
  · exact mul_le_mul_right (h k hk' q hq) _
  · simp [ENNReal.ofReal_of_nonpos (not_lt.mp hq)]

variable {A : Finset (Space d)}

/-- The geometric weighting is exactly the history kernel in the forward grid. -/
lemma ratio_eq (k j : ℕ) (hj : j ≤ k) :
    scale (k+1) / scale (j+1) = (1/2:ℝ)^(k-j) := by
  unfold scale
  rw [one_div,inv_pow,pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hj]
  simp only [pow_succ]
  field_simp
  <;> ring

/-- The closed receiver cube includes its boundary in both conventions. -/
lemma receiver_eq (N k : ℕ) (q : LatticeIndex d M) :
    neighborhood (k+1) q.val = receiverCube (forwardScale (scale (N+1)) N k) q := by
  rw [level_scale]
  rfl

/-- The full sum over bad labels is bounded by its real counterpart. The
direction at a zero node plays no role in this comparison. -/
lemma bad_budget {v : Derivative d} (hv : v.variation Set.univ < ⊤) {B : ℕ}
    (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ scale (N+1)*(B:ℝ))
    (hM : (B:ℝ) + 30*(2:ℝ)^N < M)
    (e : Space d) (w : ℕ → Grid d → Space d)
    (hw : ∀ k ∈ Finset.Icc 1 (N+1), ∀ q, moment v k q = mass v k q • w k q)
    {τ : ℝ} (hτ : 0 < τ) (z₀ : LatticeIndex d M)
    (θ : ℕ → LatticeIndex d M → X d) (ν : ℕ → LatticeIndex d M → ↥A)
    (u : ↥A → ℝ) (hu : ∀ i, 0 ≤ u i) (hum : ∑ i, u i = 1) {C : ℝ} :
    let s := forwardScale (scale (N+1)) N
    let R := fun l => gridMixedRow (s l) τ z₀ Subtype.val (θ l) (ν l) l
    let b := levelDirection (M := M) e (scale (N+1)) N v
    let G := fun k q => ∑ i ∈ (univ : Finset ↥A).filter (fun i => 1/4 < ‖i.val - b k q‖),
      gridBadLabelSup s τ z₀ Subtype.val θ ν u k q i
    (∑ k ∈ Finset.range (N+1), ∑ q, levelWeight (scale (N+1)) N v k q * G k q)
      ≤ C * v.variation.real Set.univ →
    badSum (N+1) A v w (law R u) ≤ ENNReal.ofReal C * v.variation Set.univ := by
  intro s R b G H
  have hg (k q i) : 0 ≤ gridBadLabelSup s τ z₀ Subtype.val θ ν u k q i := by
    obtain ⟨x,hx⟩ := receiverCube_nonempty (forwardScale_pos (scale_pos (N+1)) N k).le q
    exact (gridLabelMarginal_bounds s hτ z₀ Subtype.val θ ν u hu hum k i x).1.trans
      (gridBadLabelSup_ge s hτ z₀ Subtype.val θ ν u hu hum k q i hx)
  unfold badSum
  refine receiver_sum hv hbox hM _ G (fun k q => sum_nonneg fun i _ => hg k q i) ?_ H
  intro k hk q hq
  have hdir : b k q = w (k+1) q.val :=
    level_unit v e k hk q _ (hw _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) q.val) hq
  unfold G
  rw [sum_labels,← hdir,← sum_filter,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => hg k q i)]
  apply sum_le_sum
  intro i _
  refine iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal ?_
  rw [law_eq]
  rw [receiver_eq N] at hx
  exact gridBadLabelSup_ge s hτ z₀ Subtype.val θ ν u hu hum k q i hx

/-- A.e. domination of the actual derivative cost on the closed receiver
cube passes to the essential supremum with its restricted volume. -/
lemma cost_budget {v : Derivative d} (hv : v.variation Set.univ < ⊤) {B : ℕ}
    (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ scale (N+1)*(B:ℝ))
    (hM : (B:ℝ) + 30*(2:ℝ)^N < M)
    {τ : ℝ} (hτ : 0 < τ) (z₀ : LatticeIndex d M)
    (θ : ℕ → LatticeIndex d M → X d) (ν : ℕ → LatticeIndex d M → ↥A)
    (u : ↥A → ℝ) (hu : ∀ i, 0 ≤ u i) (hum : ∑ i, u i = 1) {C : ℝ} :
    let s := forwardScale (scale (N+1)) N
    let R := fun l => gridMixedRow (s l) τ z₀ Subtype.val (θ l) (ν l) l
    let G := spatialReceiverCharge s τ z₀ Subtype.val θ ν u N
    (∑ k ∈ Finset.range (N+1), ∑ q, levelWeight (scale (N+1)) N v k q * G k q)
      ≤ C * v.variation.real Set.univ →
    costSum (N+1) A v (transition R) (law R u) ≤ ENNReal.ofReal C * v.variation Set.univ := by
  intro s R G H
  have hs : ∀ k, 0 < s k := forwardScale_pos (scale_pos _) N
  unfold costSum
  refine receiver_sum hv hbox hM _ G (spatialReceiverCharge_nonneg s τ z₀ Subtype.val θ ν u N) ?_ H
  intro k hk q hq
  let c := gridReceiverSup s τ z₀ Subtype.val θ ν u N k q
  have hc : ∀ j, 0 ≤ c j := gridReceiverSup_nonneg s τ z₀ Subtype.val θ ν u N k q
  change _ ≤ ENNReal.ofReal (pastDecay c (k+1))
  rw [level_sum,pastDecay_sum_formula,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity) (hc j))]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [ratio_eq k j hj',ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^(k-j))]
  apply mul_le_mul_right
  refine essSup_le_of_ae_le _ ?_ (by exact ⟨0,fun _ _ => zero_le⟩)
  have hm : MeasurableSet (neighborhood (k+1) q.val) := by
    unfold neighborhood
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro i
    exact (isClosed_le ((EuclideanSpace.proj i).continuous.sub continuous_const).abs
      continuous_const).measurableSet
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae (gridGoodPoint_ae s hs z₀ N)] with x hx hd
  apply ENNReal.ofReal_le_ofReal
  refine (cost_le s (level_scale N) hτ z₀ θ ν u hu hum j x).trans ?_
  have hin := (receiver_padding hbox hM k hk q.val hq).2 x hx j hj'
  rw [receiver_eq N] at hx
  exact gridReceiverSup_ge s τ z₀ Subtype.val θ ν u N k q j hx hd
    (gridExpectedCost_cap s hs hτ z₀ Subtype.val θ ν u hu hum j x hin (hd j (hj'.trans hk)))

end PTZ.R132.MeasureGrid
