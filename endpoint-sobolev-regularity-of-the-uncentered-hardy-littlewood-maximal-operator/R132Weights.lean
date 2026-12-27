module

public import Mathlib
public import R132Grid

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Finset R17
open scoped Topology ENNReal NNReal Classical BigOperators
namespace PTZ.R132.MeasureGrid
variable {d M : ℕ} [Nonempty (Fin d)] {I : Type} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 3500000

/- The internal replacement threshold is twice the covering radius times
sixteen. The original estimates for bad labels only use 2τ+τ/16 < 1/4.
We choose τ=1/20, so we can select only a dimension-bounded number of
actual labels from the prescribed 1/640-net. -/

/-- A fixed finite cover of the sphere selects a bounded number of actual
states. Their approximation error is at most twice the input mesh size. -/
lemma bounded_states (d : ℕ) :
    ∃ D : ℕ, ∀ A : Finset (Space d), Net A → ∃ S : Finset ↥A, S.card ≤ D ∧
      ∀ v : Space d, ‖v‖ = 1 → ∃ i ∈ S, ‖i.val - v‖ ≤ (1/20:ℝ)/16 := by
  obtain ⟨T,hT,hf,hc⟩ := finite_cover_balls_of_compact (isCompact_sphere (0:Space d) 1)
    (show (0:ℝ) < 1/40/16 by norm_num)
  letI : Fintype ↥T := hf.fintype
  refine ⟨Fintype.card ↥T,?_⟩
  intro A hA
  have hs (t : ↥T) : ∃ i : ↥A, ‖t.val - i.val‖ ≤ (1/40:ℝ)/16 := by
    obtain ⟨i,hi,he⟩ := hA.2 t.val (by simpa using hT t.property)
    exact ⟨⟨i,hi⟩,he⟩
  choose σ hσ using hs
  refine ⟨univ.image σ,card_image_le.trans_eq card_univ,?_⟩
  intro v hv
  obtain ⟨t,ht,hvt⟩ := mem_iUnion₂.mp (hc (show v ∈ sphere (0:Space d) 1 by simpa using hv))
  let p : ↥T := ⟨t,ht⟩
  refine ⟨σ p,mem_image_of_mem _ (Finset.mem_univ _),?_⟩
  have h1 : ‖v - p.val‖ < (1/40:ℝ)/16 := by rw [← dist_eq_norm]; exact hvt
  rw [norm_sub_rev]
  have h := norm_add_le (v - p.val) (p.val - (σ p).val)
  rw [sub_add_sub_cancel] at h
  linarith [hσ p]

section Far
variable {Z : Type} [Fintype Z]

/-- At the forced first step, a label far from a good spatial centre
has exactly zero mass. This is an identity for the actual finite row. -/
theorem forced_far {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/20)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    forcedRow ν φ n j=0 := by
  unfold forcedRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    simp [pointMass,hne]

/-- The source clipped replacement really makes all too-distant labels
impossible after a good step: retaining a label farther than 2τ from
any active preferred direction has probability exactly zero. -/
theorem replacement_far {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/20)
    (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ) (θq:X d)
    (hnear:∀z,φ z≠0→ ‖θ z-θq‖≤τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16) (n j:I)
    (hfar:1/4<‖lab j-θq‖):
    replacementRow τ lab θ ν φ n j=0:=by
  unfold replacementRow
  apply sum_eq_zero
  intro z _
  by_cases hz:φ z=0
  · simp [hz]
  · have hne:j≠ν z:=by
      intro hj
      have H:=norm_add_le (lab (ν z)-θ z) (θ z-θq)
      rw [sub_add_sub_cancel,←hj] at H
      linarith [hnear z hz,show ‖lab j-θ z‖≤τ/16 by rw [hj];exact hν z]
    rw [show pointMass (ν z) j=0 by simp [pointMass,hne],mul_zero,add_zero]
    by_cases hn:j=n
    · have H:=norm_add_le (lab j-θ z) (θ z-θq)
      rw [sub_add_sub_cancel] at H
      have H':2*τ≤‖lab n-θ z‖:=by rw [←hn];linarith [hnear z hz]
      rw [replaceProbability_full hτ H',sub_self,zero_mul,mul_zero]
    · simp [pointMass,hn]

end Far

/-- Every marginal after the first update is supported on the labels
actually chosen by the mesh rule, regardless of the initial label. -/
lemma supported_labels (s : ℕ → ℝ) (τ : ℝ) (z₀ : LatticeIndex d M) (lab : I → X d)
    (Θ : ℕ → LatticeIndex d M → X d) (ν : ℕ → LatticeIndex d M → I)
    (u : I → ℝ) {S : Finset I} (hν : ∀ k z, ν k z ∈ S)
    (n : I) (hn : n ∉ S) (x : X d) (k : ℕ) :
    gridLabelMarginal s τ z₀ lab Θ ν u k n x = 0 := by
  let P := fun j => gridMixedRow (s j) τ z₀ lab (Θ j) (ν j) j x
  have hzero (j z) : pointMass (ν j z) n = 0 :=
    if_neg (show n ≠ ν j z from fun he => hn (he.symm ▸ hν j z))
  change marginals P u (k+1) n = 0
  induction k with
  | zero =>
    apply marginal_far_zero_after_row
    intro i
    simp [P,gridMixedRow,forcedRow,hzero]
  | succ k ih =>
    change rowPush (marginals P u (k+1)) (P (k+1)) n = 0
    unfold rowPush
    apply sum_eq_zero
    intro i _
    by_cases he : i = n
    · rw [he,ih,zero_mul]
    · have h0 : pointMass i n = 0 := if_neg (Ne.symm he)
      simp [P,gridMixedRow,gridReplacementRow,replacementRow,hzero,h0]

/-- The suprema of bad marginals cost only the number of selected labels. -/
theorem selected_sup_charge {Y:Type*} [Nonempty Y] (lab:I→X d) (θq:X d)
    (ζ:Y→I→ℝ) (hζ:∀x n,0≤ζ x n ∧ ζ x n≤1)
    (S : Finset I) (hs : ∀ n ∉ S, ∀ x, ζ x n = 0) {E τ:ℝ} (hE:0≤ E) (hτ:0<τ)
    (hzero:E≤(τ/16)^2→∀x n,1/4<‖lab n-θq‖→ ζ x n=0):
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤
      (S.card:ℝ)*E/(τ/16)^2 := by
  have hb:∀n,sSup (Set.range fun x=>ζ x n)≤1:=fun n=>csSup_le (Set.range_nonempty _) (by
    rintro z ⟨x,rfl⟩
    exact (hζ x n).2)
  by_cases h:E≤(τ/16)^2
  · have H:∀n:I, n∈univ.filter (fun n=>1/4<‖lab n-θq‖)→sSup (Set.range fun x=>ζ x n)=0:=by
      intro n hn
      have he:(fun x=>ζ x n)=(fun _ :Y=>(0:ℝ)):=funext fun x=>hzero h x n (mem_filter.mp hn).2
      rw [he,Set.range_const,csSup_singleton]
    rw [sum_eq_zero (fun n hn=>H n hn)]
    positivity
  · have H: (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤(S.card:ℝ):=by
      let R := univ.filter (fun n => 1/4 < ‖lab n - θq‖)
      have he : (∑ n ∈ R, sSup (Set.range fun x => ζ x n)) =
          ∑ n ∈ R ∩ S, sSup (Set.range fun x => ζ x n) := by
        symm
        apply sum_subset Finset.inter_subset_left
        intro n hn hnot
        have hns : n ∉ S := fun h => hnot (Finset.mem_inter.mpr ⟨hn,h⟩)
        have hz : (fun x => ζ x n) = (fun _ : Y => (0:ℝ)) := funext (hs n hns)
        rw [hz,Set.range_const,csSup_singleton]
      rw [he]
      refine (sum_le_sum (fun n _=>hb n)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast Finset.card_le_card (Finset.inter_subset_right : R ∩ S ⊆ S)
    refine H.trans ?_
    apply (le_div_iff₀ (by positivity:(0:ℝ)<(τ/16)^2)).mpr
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg _)

/-- The good-defect implication holds throughout the closed receiver cube. -/
theorem selected_bad (s:ℕ→ℝ) (hs:∀k,0<s k) {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/20)
    (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (S : Finset I) (hS : ∀ k z, ν k z ∈ S)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M)
    (hpad:∀x∈receiverCube (s k) q,∀i,|x i|<s k*(M:ℝ)):
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
      (S.card:ℝ)*spatialDefect (a k) (θ k) q/(τ/16)^2:=by
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let Y:=receiverCube (s k) q
  letI:Nonempty Y:=(receiverCube_nonempty (hs k).le q).to_subtype
  let ζ:=fun (x:Y) n=>gridLabelMarginal s τ z₀ lab Θ ν u k n x
  have hζ:∀x n,0≤ζ x n∧ζ x n≤1:=fun x n=>gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n x
  have hzero:spatialDefect (a k) (θ k) q≤(τ/16)^2→∀x:Y,∀n,1/4<‖lab n-θ k q‖→ζ x n=0:=by
    intro hE x n hn
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l (x:X d)
    let φ:=fun z=>paddedHat (s k) z₀ z (x:X d)
    have hnear:∀z,φ z≠0→‖Θ k z-θ k q‖≤τ/16:=by
      intro z hz
      have hz':tensorHat (s k) z.1 x≠0:=by
        change paddedHat (s k) z₀ z (x:X d)≠0 at hz
        rwa [paddedHat_eq_interior (hs k) z₀ z (hpad x x.property)] at hz
      have H:=spatialDefect_dominates (a k) (θ k) (grid_active_own_near (hs k) q z x.property hz')
      nlinarith [H.trans hE,norm_nonneg (Θ k z-θ k q)]
    have Hrow:∀j,P k j n=0:=by
      intro j
      unfold P gridMixedRow
      split_ifs
      · exact forced_far hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
      · exact replacement_far hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
    change rowPush (marginals P u k) (P k) n=0
    exact marginal_far_zero_after_row n Hrow
  have H:=selected_sup_charge lab (θ k q) ζ hζ S (fun n hn x => supported_labels s τ z₀ lab Θ ν u hS n hn x k) (spatialDefect_nonneg _ _ _) hτ hzero
  refine (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro n _
  unfold gridBadLabelSup
  congr 1
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

/-- The two receiver budgets for a finite vector measure follow from the
prefix argument and the telescoping angular estimate, with the same rows.
The finite sums here follow the indexing of R17.ActualForwardWeights. -/
theorem measure_weights {v:Derivative d} (hv:v.variation Set.univ < ⊤) (e:X d) (he:‖e‖=1)
    {s₀:ℝ} (hs:0<s₀) (N B:ℕ) (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/20) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (S : Finset I) (hS : ∀ k z, ν k z ∈ S)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (levelWeight s₀ N v k) (levelDirection e s₀ N v k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=levelWeight (M:=M) s₀ N v
    let θ:=levelDirection (M:=M) e s₀ N v
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
        historyGridConstant d τ*(v.variation.real Set.univ) ∧
    (∑k∈range (N+1),∑q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n))≤
        ((S.card:ℝ)/(τ/16)^2*angularGridConstant d)*(v.variation.real Set.univ):=by
  let s:=forwardScale s₀ N
  let a:=levelWeight (M:=M) s₀ N v
  let θ:=levelDirection (M:=M) e s₀ N v
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let w:=forwardWeight (d:=d) (M:=M) s₀ N
  let V:=v.variation.real Set.univ
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hM0:0<M:=by
    have H:(0:ℝ)<(M:ℝ):=lt_of_le_of_lt (by positivity : 0≤(B:ℝ)+30*(2:ℝ)^N) hM
    exact_mod_cast H
  have hbox':∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(M:ℝ):=hbox.mono fun _ hy i=>
    (hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hA:∀k,∑q,a k q≤ V:=fun k=>weight_sum hv (physicalScale_pos hs (N-k)) M
  have hA0:∀k q,0≤ a k q:=fun k q=>weight_nonneg _ _ _
  have hθ:∀k q,‖θ k q‖=1:=fun k q=>unitDir_unit e he _ _ _
  have hAng:(∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)≤ angularGridConstant d*V:=by
    have H:=angular_total hv e he hs hM0 hbox' (N+1)
    have Hrev:=sum_reverse_levels (fun k=>∑q:LatticeIndex d M,weight (physicalScale s₀ k) q.1 v*
      defect e s₀ M k v q) N
    change _≤ angularGridConstant d*V at H
    change (∑k∈range (N+1),∑q:LatticeIndex d M,weight (physicalScale s₀ (N-k)) q.1 v*
      defect e s₀ M (N-k) v q)≤ _
    rw [Hrev]
    exact H
  constructor
  · have H:=gridReceiver_global s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab w a θ
      (forwardWeight_nonneg s₀ N) hA0 (forwardWeight_column hs hM0 N)
      (fun k hk p q=>by unfold w forwardWeight;rw [if_pos hk]) hθ
      (fun k p=>forward_vector hv e hs N k hbox' p) ν hν u hu hum
      (fun p hp hm=>path_padding hs N B hbox hM p hp hm)
    change _≤ historyGridConstant d τ*V
    refine H.trans ?_
    have H1:=mul_le_mul_of_nonneg_left (hA N) (mul_nonneg (by norm_num : 0≤(52:ℝ)) hK)
    have H2:=mul_le_mul_of_nonneg_left hAng (mul_nonneg (by positivity : 0≤4*(1+2/(τ/16)^2)) hK)
    have H3:=mul_le_mul_of_nonneg_left (add_le_add (hA 0) (mul_le_mul_of_nonneg_left (hA N)
      (by positivity : 0≤2/(τ/8)^2))) (mul_nonneg (by norm_num:0≤(8:ℝ)) hK)
    refine (add_le_add (add_le_add H1 H2) H3).trans_eq ?_
    unfold historyGridConstant K C
    ring
  · have hterm:∀k∈range (N+1),∀q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
          (S.card:ℝ)/(τ/16)^2*(a k q*spatialDefect (a k) (θ k) q):=by
      intro k hk q
      have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
      by_cases h:a k q=0
      · simp [h]
      · have hpos:0<a k q:=lt_of_le_of_ne (hA0 k q) (Ne.symm h)
        have hpad:∀x∈receiverCube (s k) q,∀i,|x i|<s k*(M:ℝ):=by
          intro x hx i
          have hs':0<s k:=forwardScale_pos hs N k
          have hsc:s₀≤ s k:=by
            dsimp [s]
            rw [forwardScale_physical s₀ hkN]
            exact by
              simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=N-k) (Nat.zero_le _))
          have hsc2:s k≤ s₀*(2:ℝ)^N:=by
            have H:=halvingScale_mono s (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
            simpa [s,forwardScale] using H
          have hcenter:|gridCenter (s k) q.1 i|≤ s k+s₀*(B:ℝ):=by
            have H:0<weight (s k) q.1 v:=by dsimp [s];rw [forwardScale_physical s₀ hkN];exact hpos
            exact center_bound hs' hbox H i
          have Htri:=abs_add_le (x i-gridCenter (s k) q.1 i) (gridCenter (s k) q.1 i)
          rw [sub_add_cancel] at Htri
          have Hx:|x i-gridCenter (s k) q.1 i|≤24*s k:=hx i
          have Hmargin:=mul_lt_mul_of_pos_left hM hs
          exact (show |x i|<s₀*(M:ℝ) by nlinarith only [Htri,Hx,hcenter,hsc,hsc2,Hmargin,hs']).trans_le
            (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg _))
        have H:=selected_bad s (forwardScale_pos hs N) hτ hτmax z₀ lab a θ ν hν S hS u hu hum k q hpad
        refine (mul_le_mul_of_nonneg_left H hpos.le).trans_eq ?_
        ring
    refine (sum_le_sum (fun k hk=>sum_le_sum (fun q _=>hterm k hk q))).trans ?_
    simp_rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hAng (by positivity :0≤(S.card:ℝ)/(τ/16)^2)).trans_eq (by ring)

end PTZ.R132.MeasureGrid
