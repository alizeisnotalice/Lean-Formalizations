module

public import Solution.NetworkTransfer
public import Gilbert.JointLowerReceiver
public import Gilbert.MainResult
public import Gilbert.SubsetVariance

@[expose] public section
noncomputable section
open Filter
open scoped Classical Topology RealInnerProductSpace

namespace PalomarGilbertSteiner

/-- Transfer of all attainable nonterminal degrees. -/
lemma branches (d : ℕ) (p : ℝ) : branchingDegrees d p = GS.branchDegrees d p := by
  ext k
  constructor
  · rintro ⟨hk,G,x,hg,hb,hk'⟩
    obtain ⟨A,h⟩ := realizes_network G hg.1
    rw [h.boundary_eq] at hb
    rw [h.degree_eq] at hk'
    exact ⟨A,x,(h.optimal_iff p).mp hg,⟨hb,hk'.symm ▸ hk⟩,hk'⟩
  · rintro ⟨A,x,ha,⟨hb,hd⟩,hk⟩
    obtain ⟨G,h⟩ := realizes_flow A
    exact ⟨hd.trans_eq hk,G,x,(h.optimal_iff p).mpr ha,(h.boundary_eq x).trans hb,
      (h.degree_eq x).trans hk⟩

/-- Transfer of all possible star sink counts with both outgoing restrictions. -/
lemma sinks (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) :
    sinkCounts d p H R = GS.starSinkCounts d p H R := by
  ext k
  constructor
  · rintro ⟨G,x,hg,hx,hr,hk⟩
    obtain ⟨A,h⟩ := realizes_network G hg.1
    obtain ⟨s,hs⟩ := (h.center_iff x).mp hx
    exact ⟨A,s,x,(h.optimal_iff p).mp hg,hs,(h.restricted_iff x H R).mp hr,
      (h.degree_eq x).symm.trans hk⟩
  · rintro ⟨A,s,x,ha,hs,hr,hk⟩
    obtain ⟨G,h⟩ := realizes_flow A
    exact ⟨G,x,(h.optimal_iff p).mpr ha,(h.center_iff x).mpr ⟨s,hs⟩,
      (h.restricted_iff x H R).mpr hr,(h.degree_eq x).trans hk⟩

/-- Transfer of all possible degrees at the unique source. -/
lemma sources (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) :
    sourceDegrees d p H R = GS.sourceDegrees d p H R := by
  ext k
  constructor
  · rintro ⟨G,x,hg,hn,hu,hr,hk⟩
    obtain ⟨A,h⟩ := realizes_network G hg.1
    exact ⟨A,x,(h.optimal_iff p).mp hg,(h.source_iff x).mp ⟨hn,hu⟩,
      (h.restricted_iff x H R).mp hr,(h.degree_eq x).symm.trans hk⟩
  · rintro ⟨A,x,ha,hs,hr,hk⟩
    obtain ⟨G,h⟩ := realizes_flow A
    obtain ⟨hn,hu⟩ := (h.source_iff x).mpr hs
    exact ⟨G,x,(h.optimal_iff p).mpr ha,hn,hu,(h.restricted_iff x H R).mpr hr,
      (h.degree_eq x).trans hk⟩

/-- Theorem 1.1. At fixed exponent the three maxima have order D log d.
The refined estimates hold simultaneously for all finite and infinite restrictions. -/
theorem fixed_exponent (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      OrderBounds c C (D d p * Real.log d) (branchingDegrees d p) ∧
      OrderBounds c C (D d p * Real.log d) ((fun n : ℕ => n + 1) '' sinkCounts d p none none) ∧
      OrderBounds c C (D d p * Real.log d) (sourceDegrees d p none none) ∧
      ∀ H R, Allowed H R →
        OrderBounds c C (D d p * scaleCount d H R) (sinkCounts d p H R) ∧
        OrderBounds c C (D d p * scaleCount d H R) (sourceDegrees d p H R) := by
  obtain ⟨c,C,hc,hC,T⟩ := GS.theorem_1_1 p hp hp'
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [T] with d hd
  simp only [branches,sinks,sources]
  exact ⟨hd.1,hd.2.1,hd.2.2.1,fun H R h => hd.2.2.2 H R h.1 h.2⟩

/-- Sink counts for stars with equal sink masses. -/
def equalCounts (d : ℕ) (p : ℝ) : Set ℕ := sinkCounts d p (some 1) (some 1)

/-- The maximum equal-mass sink count. Attainment is included in Theorem 1.2. -/
def N (d : ℕ) (p : ℝ) : ℕ := sSup (equalCounts d p)

/-- Feasible equal-mass counts as p varies over the entire open interval. -/
def allCounts (d : ℕ) : Set ℕ :=
  {k | ∃ p : ℝ, 1 / (Nat.cast (2:ℕ) : ℝ) < p ∧ p < 1 ∧ k ∈ equalCounts d p}

/-- Theorem 1.2. The equal-mass limit holds along every joint sequence,
with the stated finite-c crossover and the exponential rate for the supremum over p. -/
theorem joint_limit :
    (∀ (d : ℕ → ℕ) (a : ℕ → ℝ), Tendsto d atTop atTop →
      Tendsto a atTop (𝓝[>] 0) →
      Tendsto (fun i => ((N (d i) (1 - a i) : ℝ) ^ (2 * a i) - 1) /
        (a i * d i)) atTop (𝓝 1) ∧
      ∀ c : ℝ, 0 ≤ c → Tendsto (fun i => a i * (d i : ℝ)) atTop (𝓝 c) →
        Tendsto (fun i => Real.log (N (d i) (1 - a i)) / d i) atTop
          (𝓝 (if c = 0 then 1 / 2 else Real.log (1 + c) / (2 * c)))) ∧
    (∀ d : ℕ, 2 ≤ d → IsGreatest (allCounts d) (sSup (allCounts d)) ∧
      ∀ p : ℝ, 1 / 2 < p → p < 1 → IsGreatest (equalCounts d p) (N d p)) ∧
    Tendsto (fun d : ℕ => Real.log (Nat.cast (sSup (allCounts d)) : ℝ) / d) atTop (𝓝 (1 / 2)) := by
  obtain ⟨N₀,hN,lim,top,hTop,rate⟩ := GS.theorem_1_2
  have eq (d : ℕ) : ∀ p : ℝ, equalCounts d p = GS.equalMassCounts d p :=
    fun p => sinks d p _ _
  have hmax (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : p ∈ Set.Ioo (1/2 : ℝ) 1) :
      IsGreatest (equalCounts d p) (N₀ d p) := by
    rw [eq]
    exact hN d hd p hp
  have overall (d : ℕ) (hd : 2 ≤ d) : IsGreatest (allCounts d) (top d) := by
    have ht := hTop d hd
    obtain ⟨p,hp,e⟩ := ht.1
    refine ⟨⟨p,hp.1,hp.2,e ▸ (hmax d hd p hp).1⟩,?_⟩
    rintro n ⟨r,hr,hr',hn⟩
    exact ((hmax d hd r ⟨hr,hr'⟩).2 hn).trans (ht.2 ⟨r,⟨hr,hr'⟩,rfl⟩)
  refine ⟨?_,?_,?_⟩
  · intro d a hd ha
    have hz : Tendsto a atTop (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
    have hp : Tendsto (fun j => 1 - a j) atTop (𝓝[<] (1:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hz
      · filter_upwards [ha.eventually self_mem_nhdsWithin] with j hj
        exact sub_lt_self _ (show 0 < a j from hj)
    have he : ∀ᶠ j in atTop, N (d j) (1-a j) = N₀ (d j) (1-a j) := by
      filter_upwards [hd.eventually (eventually_ge_atTop 2), ha.eventually self_mem_nhdsWithin,
        hz.eventually (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj hj' hj''
      have hjp : 0 < a j := hj'
      exact (hmax (d j) hj (1-a j) ⟨by linarith,by linarith⟩).csSup_eq
    obtain ⟨hl,hc⟩ := lim d _ hd hp
    refine ⟨hl.congr' ?_,?_⟩
    · filter_upwards [he] with j hj
      simp only [hj,sub_sub_cancel]
    · intro c h0 ht
      have ht' : Tendsto (fun i => (1 - (1 - a i)) * (d i : ℝ)) atTop (𝓝 c) := by
        simpa only [sub_sub_cancel] using ht
      apply (hc c h0 ht').congr'
      filter_upwards [he] with j hj
      simp only [hj]
  · intro d hd
    rw [(overall d hd).csSup_eq]
    refine ⟨overall d hd,?_⟩
    intro p hp hp'
    have h := hmax d hd p ⟨hp,hp'⟩
    unfold N
    rwa [h.csSup_eq]
  · apply rate.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
    rw [(overall d hd).csSup_eq]

variable {d : ℕ}

/-- The explicit number of dyadic mass classes in the degree bound. -/
def L (d : ℕ) (p : ℝ) : ℝ :=
  1 + ((⌈(1 - p)⁻¹ * Real.logb (Nat.cast (2:ℕ) : ℝ) ((Nat.cast (2:ℕ) : ℝ) * p * d)⌉ : ℤ) : ℝ)

/-- The explicit constant multiplying dimension in the degree bound. -/
def C (p : ℝ) : ℝ := (Nat.cast (2:ℕ) : ℝ) ^ ((Nat.cast (2:ℕ) : ℝ) * p + 1) * ((Nat.cast (2:ℕ) : ℝ) * p + 1) / ((Nat.cast (2:ℕ) : ℝ) * p - 1)

/-- The refined number of classes for the outgoing degree estimate. -/
def classes (d : ℕ) (p : ℝ) (H : Option ℕ) (R : Option ℝ) : ℝ :=
  let z := L d p
  min z (min (H.elim z fun h => (h : ℝ))
    (R.elim z fun r => 1 + ((⌈Real.logb (Nat.cast (2:ℕ) : ℝ) r⌉ : ℤ) : ℝ)))

/-- Proposition 2.2. Every vertex has the explicit degree bound. The restricted
outgoing degree uses the smaller of the three class counts. -/
theorem degree_bound (hd : 1 ≤ d) (p : ℝ) (hp : 1 / 2 < p) (hp' : p < 1)
    (G : Flow d) (hg : Optimal p G) (x : Space d) :
    let A := (C p * d) ^ (1 / (2 * (1 - p)))
    (degree G x : ℝ) ≤ L d p * A ∧
      ∀ H R, Allowed H R → Restricted H R G x →
        ((outgoing G x).card : ℝ) ≤ classes d p H R * A := by
  obtain ⟨A,h⟩ := realizes_network G hg.1
  have opt := (h.optimal_iff p).mp hg
  have hL : L d p = (GS.spacing d p : ℝ) := by
    have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
    have h0 : 0 ≤ Real.logb 2 (2*p*d)/(1-p) :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by nlinarith)) (by linarith)
    unfold L GS.spacing
    simp only [Nat.cast_ofNat]
    rw [Nat.cast_add,Nat.cast_one,natCast_ceil_eq_intCast_ceil h0,
      inv_mul_eq_div]
  have hC : C p = 2 * GS.blockK p := by
    unfold C GS.blockK
    simp only [Nat.cast_ofNat]
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one,
      show 2*p=p*(2:ℝ) by ring,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_two]
    have hn : 2*p-1 ≠ 0 := by linarith
    field_simp
    ring
  dsimp only
  rw [hC,hL,h.degree_eq,h.outgoing_eq]
  refine ⟨A.degree_upper x hp hp' hd opt,?_⟩
  intro H R hpar hr
  have restr := (h.restricted_iff x H R).mp hr
  let s := Finset.univ.filter (fun j => A.tail j = x)
  let f := fun j => GS.classIndex d p (A.mass j)
  have inc (j) (hj : j ∈ s) : A.tail j=x ∨ A.head j=x :=
    Or.inl (Finset.mem_filter.mp hj).2
  have hcap : 0 ≤ GS.oneClassCap d p := by
    have hh := GS.blockK_pos hp
    exact Real.rpow_nonneg (by positivity) _
  apply (A.count_by_occupied x hp hp' hd opt s inc).trans
  apply mul_le_mul_of_nonneg_right _ hcap
  have count : ((s.image f).card : ℝ) ≤ L d p := by
    rw [hL]
    have hl : (0:ℤ) < GS.spacing d p := by exact_mod_cast GS.spacing_pos d p
    have hin : s.image f ⊆ Finset.Icc (0:ℤ) ((GS.spacing d p:ℤ)-1) := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      refine Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ hl.ne',?_⟩
      change GS.shellLabel (A.mass i) % (GS.spacing d p:ℤ) ≤ _
      have ht := Int.emod_lt_of_pos (GS.shellLabel (A.mass i)) hl
      omega
    have hq := Finset.card_le_card hin
    rw [Int.card_Icc] at hq
    exact_mod_cast (show (s.image f).card ≤ GS.spacing d p by omega)
  refine le_min count (le_min ?_ ?_)
  · cases H with
    | none => exact count
    | some k =>
      have ht := restr.1 k (by simp)
      have he : (s.image f).card ≤ (s.image A.mass).card := by
        change (s.image (GS.classIndex d p ∘ A.mass)).card ≤ _
        rw [← Finset.image_image]
        exact Finset.card_image_le
      exact Nat.cast_le.mpr (he.trans ht)
  · cases R with
    | none => exact count
    | some r =>
      have hr' := hpar.2 r rfl
      have ht := GS.shell_count_ratio s A.mass (fun i _ => A.positive i) hr'
        (fun i hi j hj => restr.2 r (by simp) _ (Finset.mem_image_of_mem A.mass hi)
          _ (Finset.mem_image_of_mem A.mass hj))
      have he : (s.image f).card ≤ (s.image fun i => GS.shellLabel (A.mass i)).card := by
        change (s.image ((fun a : ℤ => a % (GS.spacing d p : ℤ)) ∘
          (fun i => GS.shellLabel (A.mass i)))).card ≤ _
        rw [← Finset.image_image]
        exact Finset.card_image_le
      have hq : ((s.image f).card : ℝ) ≤ ((1+⌈Real.logb (Nat.cast (2:ℕ) : ℝ) r⌉₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (he.trans ht)
      rw [Nat.cast_add,Nat.cast_one,natCast_ceil_eq_intCast_ceil
        (Real.logb_nonneg (by norm_num) hr')] at hq
      exact hq

end PalomarGilbertSteiner
