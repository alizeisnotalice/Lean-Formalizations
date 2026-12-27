module

public import R17.PrefixMarkBudget
public import R17.PotentialKernel
public import R17.HatLipschitz
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import R17.BallBandGradient
public import R136.StepSubball
public import R136.ActualWeakType
public import R136.DensityEndpoint

/-! ## R17.PrefixBirth -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def actualPrefixMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I):ℝ:=
  prefixMass w a (prefixLevel p) p.2

lemma actualPrefixMass_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) {N:ℕ} (p:PrefixNode N I):
    0≤ actualPrefixMass w a p:=by
  unfold actualPrefixMass prefixMass
  exact mul_nonneg (prefixCoeff_nonneg w hw _ _) (ha _ _)

lemma actualPrefixMass_child (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N:ℕ} (p:PrefixNode N I)
    (hp:prefixLevel p< N) (q:I):
    actualPrefixMass w a (prefixChild p hp q)=
      prefixMass w a (prefixLevel p+1) (Fin.snoc p.2 q):=rfl

lemma actualPrefixMass_growth (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N:ℕ} (p:PrefixNode N I) (hp:prefixLevel p< N):
    actualPrefixMass w a p≤ childTotal prefixParent (actualPrefixMass w a) p:=by
  rw [prefixNode_mass_children p hp]
  simp_rw [actualPrefixMass_child]
  exact prefixMass_scalar_refine w a hw ha (prefixLevel p) p.2

def prefixAt {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):PrefixNode N I:=
  ⟨⟨k,by omega⟩,p⟩

lemma prefixAt_level {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):prefixLevel (prefixAt hk p)=k:=rfl

lemma prefixAt_mass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) {N k:ℕ} (hk:k≤ N) (p:Fin (k+1)→I):
    actualPrefixMass w a (prefixAt hk p)=prefixMass w a k p:=rfl

/-- Sum over the actual nodes of one level is exactly sum over all
finite prefixes of that length. -/
lemma sum_prefixAt {B:Type*} [AddCommMonoid B] {N k:ℕ} (hk:k≤ N) (f:PrefixNode N I→B):
    (∑p:Fin (k+1)→I,f (prefixAt hk p))=
      ∑q∈(univ:Finset (PrefixNode N I)).filter (fun q=>prefixLevel q=k),f q:=by
  refine Finset.sum_bij (fun p _=>prefixAt hk p) ?_ ?_ ?_ ?_
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro p hp q hq he
    have H:=heq_of_eq he
    have HV:HEq (prefixAt hk p).2 (prefixAt hk q).2 := by
      cases he
      exact HEq.rfl
    exact eq_of_heq HV
  · intro q hq
    have h:= (mem_filter.mp hq).2
    let p:Fin (k+1)→I:=fun i=>q.2 ⟨i.val,by have hi:=i.isLt;unfold prefixLevel at h;omega⟩
    refine ⟨p,mem_univ _,?_⟩
    refine prefixNode_ext (by simpa [prefixAt,prefixLevel] using h.symm) ?_
    intro i
    rfl
  · intro p _
    rfl

/-- The exact weighted marginal of an actual unrolled tree with any
scalar observable depending on the terminal label of each prefix. -/
lemma prefixMass_label_sum (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hc:∀k q,∑p,w k p q=1) (k:ℕ) (f:I→ℝ):
    (∑p:Fin (k+1)→I,prefixMass w a k p*f (p (Fin.last k)))=∑q,a k q*f q:=by
  have H:=prefixMass_level_total w (fun k q=>a k q*f q) hc k
  simpa only [prefixMass,mul_assoc] using H

/-- The terminal born-by-k population exactly recovers the per-level
observable of the original all-grid refinement. This is the actual
source path occupation, not an assumption on a terminal-path law. -/
theorem actualPrefix_terminal_occupation (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    {N k:ℕ} (hk:k≤ N) (f:I→ℝ):
    (∑q:PrefixNode N I,(∑m∈range (k+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)*ancestralPullback prefixParent (fun p=>f (prefixLabel p)) (N-k) q)=
        ∑q,a k q*f q:=by
  have H:=terminalBirth_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N k hk
    (fun p q h=>prefixParent_level h) (fun p=>by change p.1.val≤ N;exact Nat.le_of_lt_succ p.1.isLt)
    (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (fun p=>f (prefixLabel p))
  rw [H,←sum_prefixAt hk]
  exact prefixMass_label_sum w a hc k f

/-- Nonnegative terminal masses; total terminal population is the
true mass at the finest level, with no extraneous normalization. -/
theorem actualPrefix_terminal_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),terminalBirthMass prefixParent (actualPrefixMass w a)
          prefixLevel N m q)=∑q,a N q:=by
  have H:=actualPrefix_terminal_occupation w a hw ha hc hg (N:=N) (k:=N) le_rfl (fun _=>1)
  simp only [Nat.sub_self,ancestralPullback,mul_one] at H
  exact H

end
end R17

end

/-! ## R17.PrefixGeometry -/

@[expose] public section

namespace R17
open Finset Real Metric
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I:Type*} [Fintype I] [DecidableEq I]
variable {d:ℕ}

lemma prefixCoeff_nonzero_init (w:ℕ→I→I→ℝ) (k:ℕ) (p:Fin (k+2)→I)
    (h:prefixCoeff w (k+1) p≠0):
    prefixCoeff w k (Fin.init p)≠0:=by
  rw [prefixCoeff] at h
  exact left_ne_zero_of_mul h

lemma prefixCoeff_edge_nonzero (w:ℕ→I→I→ℝ):
    ∀k (p:Fin (k+1)→I),prefixCoeff w k p≠0→∀l (hl:l< k),
      w l (p ⟨l,by omega⟩) (p ⟨l+1,by omega⟩)≠0:=by
  intro k
  induction k with
  | zero=>intro p h l hl;omega
  | succ k ih=>
    intro p hp l hl
    by_cases h:l=k
    · subst l
      rw [prefixCoeff] at hp
      have H:=right_ne_zero_of_mul hp
      exact H
    · have H:=ih (Fin.init p) (prefixCoeff_nonzero_init w k p hp) l (by omega)
      exact H

lemma interpolation_center_close {s:ℝ} (hs:0< s) {p q:Fin d→ℤ}
    (h:interpolationCoeff s p q≠0) (i:Fin d):
    |gridCenter s p i-gridCenter (s/2) q i|≤ s/2:=by
  obtain ⟨j,rfl⟩:=nonzero_interpolation_child hs h
  have H:gridCenter s p i-gridCenter (s/2) (fineChild p j) i=
      -(s/2)*(childShift (j i):ℝ):=by
    simp only [gridCenter,fineChild,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    ring
  rw [H,abs_mul,abs_neg,abs_of_pos (by positivity:0< s/2)]
  have H':|(childShift (j i):ℝ)|≤1:=by
    generalize hj:j i=z
    fin_cases z <;> norm_num [childShift]
  simpa using mul_le_mul_of_nonneg_left H' (by positivity:0≤ s/2)

/-- The exact source geometric bound: across a real nonzero refinement
path, adjacent centre shifts are at most half a coarse scale; the
total distance to a terminal prefix is bounded by the scale drop. -/
theorem refinementPath_center_drop {M:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2):
    ∀k (p:Fin (k+1)→LatticeIndex d M),
      prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) k p≠0→
      ∀l (hl:l≤ k) (i:Fin d),
      |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p (Fin.last k)).1 i|≤ s l-s k:=by
  intro k
  induction k with
  | zero=>
    intro p hp l hl i
    have h:l=0:=by omega
    subst l
    simp
  | succ k ih=>
    intro p hp l hl i
    by_cases h:l=k+1
    · subst l
      simp [Fin.last]
    · have hk:l≤ k:=by omega
      have H:=ih (Fin.init p) (prefixCoeff_nonzero_init _ k p hp) l hk i
      change |gridCenter (s l) (p ⟨l,by omega⟩).1 i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤ s l-s k at H
      have hn:=prefixCoeff_edge_nonzero (fun l (p q:LatticeIndex d M)=>interpolationCoeff (s l) p.1 q.1)
        (k+1) p hp k (by omega)
      have Ha:=interpolation_center_close (hs k) hn i
      rw [←hhalf k] at Ha
      have Htri:=abs_sub_le (gridCenter (s l) (p ⟨l,by omega⟩).1 i)
        (gridCenter (s k) (p ⟨k,by omega⟩).1 i)
        (gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i)
      change |gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s (k+1)) (p (Fin.last (k+1))).1 i|≤ s (k+1) at Ha
      rw [hhalf k] at Ha ⊢ Htri
      linarith

/-- Every active hat at the terminal endpoint or in a level-k receiver
cube is within the honest comparison neighborhood of its ancestor.
The exact bound 51 is smaller than the source's radius 80. -/
theorem refinementPath_active_near {M N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤ k) (hk:k≤ N) (x:X d) (z:LatticeIndex d M)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hz:tensorHat (s l) z.1 x≠0):
    ∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
  have hmono:∀a b,a≤ b→s b≤ s a:=by
    intro a b h
    induction b,h using Nat.le_induction with
    | base=>rfl
    | succ b hb ih=>
      rw [hhalf b]
      linarith [hs b]
  intro i
  let y:=gridCenter (s N) (p (Fin.last N)).1 i
  let a:=gridCenter (s l) (p ⟨l,by omega⟩).1 i
  let b:=gridCenter (s k) (p ⟨k,by omega⟩).1 i
  have H1:|a-y|≤ s l-s N:=refinementPath_center_drop s hs hhalf N p hp l (hl.trans hk) i
  have H2:|b-y|≤ s k-s N:=refinementPath_center_drop s hs hhalf N p hp k hk i
  have H3:|x i-b|≤24*s k:=hx i
  have H4:=tensorHat_support_coordinate (hs l) hz i
  have H5:|gridCenter (s l) z.1 i-x i|< s l:=by
    rw [abs_sub_comm]
    exact H4
  have H6:=abs_sub_le (gridCenter (s l) z.1 i) (x i) a
  have H7:=abs_sub_le (x i) b a
  have H8:=abs_sub_le b y a
  rw [abs_sub_comm y a] at H8
  have H9:|gridCenter (s l) z.1 i-a|≤51*s l:=by
    calc
      _ ≤ |gridCenter (s l) z.1 i-x i|+(|x i-b|+(|b-y|+|a-y|)):=H6.trans (add_le_add_right (H7.trans (add_le_add_right H8 _)) _)
      _ ≤ s l+(24*s k+(s k-s N+(s l-s N))):=add_le_add H5.le (add_le_add H3 (add_le_add H2 H1))
      _ ≤ 51*s l:=by linarith only [hmono l k hl,hs N,hs l]
  dsimp [a,gridCenter] at H9
  rw [←mul_sub,abs_mul,abs_of_pos (hs l)] at H9
  apply (mul_le_mul_iff_of_pos_left (hs l)).mp
  simpa [mul_comm] using H9

end
end R17

end

/-! ## R17.DirectionSpatialRows -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

lemma replacementRow_linear (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→ℝ) (hs:∑z,φ z=1) (n j:I):
    replacementRow τ lab θ ν φ n j=pointMass n j+
      ∑z,φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j) := by
  unfold replacementRow
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j)=φ z*pointMass n j+
        φ z*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j):=by
    intro z
    ring
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

lemma pointMass_distance_le_two (i j:I):rowL1 (pointMass i) (pointMass j)≤2:=by
  unfold rowL1
  calc
    _≤∑k,(pointMass i k+pointMass j k):=sum_le_sum fun k _=>by
      simpa only [abs_of_nonneg (pointMass_nonneg _ _)] using abs_sub (pointMass i k) (pointMass j k)
    _=2:=by rw [sum_add_distrib,pointMass_sum,pointMass_sum];norm_num

/-- Exact weighted active-hat row comparison. Neither a positive lower
bound on hat weights nor number of all grid points occurs. -/
theorem replacementRow_difference (τ:ℝ) (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z):=by
  unfold rowL1
  simp_rw [replacementRow_linear τ lab θ ν φ hφ,replacementRow_linear τ lab θ ν ψ hψ,add_sub_add_left_eq_sub,
    ←sum_sub_distrib,←sub_mul]
  have H:∀j:I,|(∑z,(φ z-ψ z)*replaceProbability τ (lab n) (θ z)*(pointMass (ν z) j-pointMass n j))|≤
      ∑z,|φ z-ψ z| *replaceProbability τ (lab n) (θ z)*|pointMass (ν z) j-pointMass n j| := by
    intro j
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    apply sum_congr rfl
    intro z _
    rw [abs_mul,abs_mul,abs_of_nonneg (replaceProbability_nonneg _ _ _)]
  refine (sum_le_sum fun j _=>H j).trans ?_
  rw [sum_comm]
  simp_rw [←mul_sum]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (abs_nonneg _) (replaceProbability_nonneg _ _ _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Source's active replacement probability dominance by the
endpoint-averaged row rate plus spatial angular defect. -/
theorem active_replace_compare {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ψ:Z→ℝ) (hψ:∀z,0≤ψ z) (hs:∑z,ψ z=1)
    (n:I) (z:Z) (θq:X d) {e:ℝ} (he:0≤ e)
    (hz:‖θ z-θq‖^2≤ e)
    (hactive:∀w,ψ w≠0→‖θ w-θq‖^2≤ e):
    replaceProbability τ (lab n) (θ z)≤
      2*replacementRate τ lab θ ψ n+8*e/τ^2 := by
  have hpair:∀w,ψ w≠0→ replaceProbability τ (lab n) (θ z)≤
      2*replaceProbability τ (lab n) (θ w)+8*e/τ^2 := by
    intro w hw
    have H:=norm_sub_le (θ z-θq) (θ w-θq)
    rw [sub_sub_sub_cancel_right] at H
    have hsq:‖θ z-θ w‖^2≤4*e:=by
      have h1:‖θ z-θ w‖^2≤(‖θ z-θq‖+‖θ w-θq‖)^2:=by
        exact pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith [sq_nonneg (‖θ z-θq‖-‖θ w-θq‖),hactive w hw,h1]
    refine (replaceProbability_compare hτ (lab n) (θ z) (θ w)).trans ?_
    rw [div_pow]
    have HH:‖θ z-θ w‖^2/τ^2≤4*e/τ^2:=div_le_div_of_nonneg_right hsq (sq_nonneg _)
    rw [show 8*e/τ^2=2*(4*e/τ^2) by ring]
    linarith
  have hmul:∀w,ψ w*replaceProbability τ (lab n) (θ z)≤
      ψ w*(2*replaceProbability τ (lab n) (θ w)+8*e/τ^2):=by
    intro w
    by_cases hw:ψ w=0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hpair w hw) (hψ w)
  have H := sum_le_sum (s:=univ) (fun w _=>hmul w)
  rw [←sum_mul,hs,one_mul] at H
  unfold replacementRate
  simp_rw [mul_add,show ∀w,ψ w*(2*replaceProbability τ (lab n) (θ w))=
    2*(ψ w*replaceProbability τ (lab n) (θ w)) by intro w;ring] at H
  rw [sum_add_distrib,←mul_sum,←sum_mul,hs,one_mul] at H
  exact H

/-- The actual finite grid-independent comparison follows by restricting
to the active support union. A bound M for every active replacement
probability is the genuine endpoint row rate plus angular cost above. -/
theorem replacementRow_active_L1 {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ ψ:Z→ℝ) (hφ:∑z,φ z=1) (hψ:∑z,ψ z=1) (n:I)
    {M δ:ℝ} (hM:0≤ M) (hδ:0≤δ)
    (hprob:∀z,φ z≠0∨ψ z≠0→ replaceProbability τ (lab n) (θ z)≤ M)
    (hhat:∀z,|φ z-ψ z|≤δ):
    rowL1 (replacementRow τ lab θ ν φ n) (replacementRow τ lab θ ν ψ n)≤
      2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M := by
  refine (replacementRow_difference τ lab θ ν φ ψ hφ hψ n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M=
      2*(((univ.filter (fun z=>φ z≠0∨ψ z≠0)).card:ℝ)*δ*M) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z≠0∨ψ z≠0)
    (f:=fun z=>|φ z-ψ z| *replaceProbability τ (lab n) (θ z))]
  have hzero : (∑z∈univ.filter (fun z=>¬(φ z≠0∨ψ z≠0)),|φ z-ψ z| *
      replaceProbability τ (lab n) (θ z))=0:=by
    apply sum_eq_zero
    intro z hz
    have H:φ z=0∧ψ z=0:=by simpa using (mem_filter.mp hz).2
    simp [H.1,H.2]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hhat z) (hprob z (mem_filter.mp hz).2)
    (replaceProbability_nonneg _ _ _) hδ)).trans_eq ?_
  simp [mul_assoc]

end
end R17

end

/-! ## R17.DirectionRowDerivative -/

@[expose] public section

namespace R17
open Real Metric Set Finset Filter
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Zero-value nonnegative hats have zero actual Frechet derivative
at every point, even under the usual fderiv convention outside the
differentiability set. This removes inactive hats from the row cost. -/
lemma nonnegative_zero_fderiv {f:X d→ℝ} (hf:∀x,0≤ f x) {x:X d} (hx:f x=0):
    fderiv ℝ f x=0 := by
  apply IsLocalMin.fderiv_eq_zero
  exact Eventually.of_forall (fun y=>by rw [hx];exact hf y)

/-- Real differentiable replacement row with the actual local partition
of unity. The derivative of the unit-mass component cancels, and only
the probability-weighted active hat variations are charged. -/
theorem replacementRow_gradient {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*∑z,replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖ := by
  let p:=fun z=>replaceProbability τ (lab n) (θ z)
  let D:=fun z=>fderiv ℝ (φ z) x
  have hder (j:I):
      fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x=
        ∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z := by
    have he : (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j)=ᶠ[𝓝 x]
        fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y := by
      filter_upwards [hpartition] with y hy
      rw [replacementRow_linear τ lab θ ν _ hy]
      congr 1
      apply sum_congr rfl
      intro z _
      unfold p
      ring
    have H : HasFDerivAt (fun y=>pointMass n j+∑z,(p z*(pointMass (ν z) j-pointMass n j))*φ z y)
       (∑z,(p z*(pointMass (ν z) j-pointMass n j)) • D z) x :=
      (HasFDerivAt.fun_sum (fun z _=>(hd z).hasFDerivAt.const_mul _)).const_add _
    exact (H.congr_of_eventuallyEq he).fderiv
  simp_rw [hder]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans ?_
  have hp:∀z,0≤ p z:=fun z=>replaceProbability_nonneg _ _ _
  simp_rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp _)]
  rw [sum_comm]
  have H:∀z:Z,(∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)=
      p z*‖D z‖*rowL1 (pointMass (ν z)) (pointMass n):=by
    intro z
    unfold rowL1
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  change (∑z,∑j,p z*|pointMass (ν z) j-pointMass n j| *‖D z‖)≤_
  simp_rw [H]
  refine (sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (pointMass_distance_le_two (ν z) n)
    (mul_nonneg (replaceProbability_nonneg _ _ _) (norm_nonneg _))).trans_eq ?_
  rw [←sum_mul,mul_comm]

/-- Inactive derivative removal and active probability dominance give
the actual local l¹ derivative cost, with cardinality of active hats
rather than the total (arbitrarily large) spatial grid. -/
theorem replacementRow_gradient_active {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I)
    (φ:Z→X d→ℝ) {x:X d}
    (hpartition:∀ᶠ y in 𝓝 x,(∑z,φ z y)=1)
    (hd:∀z,DifferentiableAt ℝ (φ z) x)
    (hn:∀z y,0≤φ z y) (n:I) {M K:ℝ} (hM:0≤ M) (hK:0≤ K)
    (hprob:∀z,φ z x≠0→ replaceProbability τ (lab n) (θ z)≤ M)
    (hder:∀z,‖fderiv ℝ (φ z) x‖≤ K):
    (∑j,‖fderiv ℝ (fun y=>replacementRow τ lab θ ν (fun z=>φ z y) n j) x‖)≤
      2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K := by
  refine (replacementRow_gradient lab θ ν φ hpartition hd n).trans ?_
  rw [show 2*((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K=2*(((univ.filter (fun z=>φ z x≠0)).card:ℝ)*M*K) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
  rw [←sum_filter_add_sum_filter_not (s:=univ) (p:=fun z=>φ z x≠0)
    (f:=fun z=>replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)]
  have hzero:(∑z∈univ.filter (fun z=>¬φ z x≠0),replaceProbability τ (lab n) (θ z)*‖fderiv ℝ (φ z) x‖)=0:=by
    apply sum_eq_zero
    intro z hz
    have hφ:φ z x=0:=by simpa using (mem_filter.mp hz).2
    rw [nonnegative_zero_fderiv (hn z) hφ,norm_zero,mul_zero]
  rw [hzero,add_zero]
  refine (sum_le_sum (fun z hz=>mul_le_mul (hprob z (mem_filter.mp hz).2) (hder z)
    (norm_nonneg _) hM)).trans_eq ?_
  simp [mul_assoc]

end
end R17

end

/-! ## R17.PaddedHats -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d M:ℕ}

def paddedHat (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):ℝ:=
    tensorHat s p.1 x+(if p=z₀ then 1-∑q:LatticeIndex d M,tensorHat s q.1 x else 0)

lemma subtype_hats_subpartition (s:ℝ) (x:X d):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)≤1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact finite_tensorHats_subpartition s _ x

lemma paddedHat_nonneg (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):
    0≤ paddedHat s z₀ p x:=by
  unfold paddedHat
  apply add_nonneg (tensorHat_nonneg _ _ _)
  split_ifs
  · exact sub_nonneg.mpr (subtype_hats_subpartition s x)
  · exact le_rfl

lemma paddedHat_sum (s:ℝ) (z₀:LatticeIndex d M) (x:X d):
    (∑p:LatticeIndex d M,paddedHat s z₀ p x)=1:=by
  unfold paddedHat
  rw [sum_add_distrib,sum_ite_eq']
  simp

lemma subtype_hat_partition {s:ℝ} (hs:0< s) {x:X d} (hx:∀i,|x i|< s*(M:ℝ)):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)=1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)=1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact gridBox_partition_interior hs hx

lemma paddedHat_eq_interior {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    paddedHat s z₀ p x=tensorHat s p.1 x:=by
  unfold paddedHat
  rw [subtype_hat_partition hs hx,sub_self]
  split_ifs <;> ring

lemma paddedHat_eventually_eq {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    (paddedHat s z₀ p)=ᶠ[𝓝 x] tensorHat s p.1:=by
  have H:∀i:Fin d,∀ᶠy in 𝓝 x,|y i|< s*(M:ℝ):=by
    intro i
    exact ((EuclideanSpace.proj i).continuous.abs.continuousAt.eventually_lt continuousAt_const (hx i))
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  exact paddedHat_eq_interior hs z₀ p hy

lemma finiteLipschitz_sum {Z:Type*} [Fintype Z] [DecidableEq Z] (f:Z→X d→ℝ)
    (hf:∀z,∃K:ℝ≥0,LipschitzWith K (f z)):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>∑z,f z x):=by
  have H:∀s:Finset Z,∃K:ℝ≥0,LipschitzWith K (fun x=>∑z∈s,f z x):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      refine ⟨0,?_⟩
      simp only [sum_empty]
      exact LipschitzWith.const (0:ℝ)
    | insert z s hz ih=>
      obtain ⟨K,hK⟩:=hf z
      obtain ⟨L,hL⟩:=ih
      exact ⟨K+L,by simpa [sum_insert hz] using hK.add hL⟩
  exact H univ

/-- A global extension of the finite hat partition. The artificial
default mass is identically absent on every genuine padded interior,
so local derivatives and weights are the original lattice hats. -/
theorem paddedHat_lipschitz {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M):
    ∃K:ℝ≥0,LipschitzWith K (paddedHat s z₀ p):=by
  let L:ℝ≥0:=d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)
  have hL:LipschitzWith L (tensorHat s p.1):=tensorHat_lipschitz hs _
  by_cases h:p=z₀
  · obtain ⟨K,hK⟩:=finiteLipschitz_sum (fun q:LatticeIndex d M=>tensorHat s q.1)
      (fun q=>⟨L,tensorHat_lipschitz hs _⟩)
    have H:LipschitzWith K (fun x=>1-∑q:LatticeIndex d M,tensorHat s q.1 x):=by
      have hC:LipschitzWith 0 (fun _:X d=>(1:ℝ)):=LipschitzWith.const _
      simpa only [zero_add] using hC.sub hK
    refine ⟨L+K,?_⟩
    have he:paddedHat s z₀ p=(fun x=>tensorHat s p.1 x+(1-∑q:LatticeIndex d M,tensorHat s q.1 x)):=by
      funext x;unfold paddedHat;rw [if_pos h]
    rw [he]
    exact hL.add H
  · refine ⟨L,?_⟩
    have he:paddedHat s z₀ p=tensorHat s p.1:=by funext x;unfold paddedHat;rw [if_neg h,add_zero]
    rw [he]
    exact hL

lemma paddedHat_differentiable_ae {s:ℝ} (hs:0< s) (z₀:LatticeIndex d M):
    ∀ᵐx ∂(volume:Measure (X d)),∀p,DifferentiableAt ℝ (paddedHat s z₀ p) x:=by
  apply ae_all_iff.mpr
  intro p
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ p
  exact hK.ae_differentiableAt

set_option backward.isDefEq.respectTransparency false in
lemma tensorHat_LipConst_real (d : ℕ) {s : ℝ} (hs : 0<s) :
    ((d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩ : ℝ≥0) : ℝ≥0) : ℝ) = (d:ℝ)/s := by
  change (d • s⁻¹ : ℝ) = (d:ℝ)/s
  rw [nsmul_eq_mul,div_eq_mul_inv]

set_option backward.isDefEq.respectTransparency false in
lemma paddedHat_derivative_interior {s:ℝ} (hs:0< s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    ‖fderiv ℝ (paddedHat s z₀ p) x‖≤(d:ℝ)/s:=by
  rw [(paddedHat_eventually_eq hs z₀ p hx).fderiv_eq]
  have H:=norm_fderiv_le_of_lipschitz ℝ (tensorHat_lipschitz hs p.1) (x₀:=x)
  change ‖fderiv ℝ (tensorHat s p.1) x‖ ≤ (d • s⁻¹ : ℝ) at H
  simpa only [nsmul_eq_mul,←div_eq_mul_inv] using H

/-- The actual active finite hats retain the uniform 2^d count after
passing to the finite lattice-index subtype. -/
theorem subtype_active_hats_card (s:ℝ) (x:X d):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>tensorHat s p.1 x≠0)).card≤2^d:=by
  let F:Finset (LatticeIndex d M):=univ.filter (fun p=>tensorHat s p.1 x≠0)
  have H:F.card=(F.map ⟨Subtype.val,Subtype.val_injective⟩).card:=(card_map _).symm
  rw [H]
  refine (Finset.card_le_card (show F.map ⟨Subtype.val,Subtype.val_injective⟩⊆(gridBox d M).filter (fun p=>tensorHat s p x≠0) from ?_)).trans
    (finite_active_hats_card s _ x)
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_map.mp hp
  exact mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩

lemma paddedHat_active_card_interior {s:ℝ} (hs:0< s) (z₀:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>paddedHat s z₀ p x≠0)).card≤2^d:=by
  simp_rw [paddedHat_eq_interior hs z₀ _ hx]
  exact subtype_active_hats_card s x

end
end R17

end

/-! ## R17.DirectionBadLabels -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

def forcedRow (ν:Z→I) (φ:Z→ℝ) (_n j:I):ℝ :=
  ∑z,φ z*pointMass (ν z) j

lemma forcedRow_stochastic (ν:Z→I) (φ:Z→ℝ) (hφ:∀z,0≤φ z) (hs:∑z,φ z=1):
    RowStochastic (forcedRow ν φ):=by
  constructor
  · intro n j
    exact sum_nonneg fun z _=>mul_nonneg (hφ z) (pointMass_nonneg _ _)
  · intro n
    unfold forcedRow
    rw [sum_comm]
    simp_rw [←mul_sum,pointMass_sum,mul_one,hs]

/-- At the forced first step, a label far from a good spatial centre
has exactly zero mass. This is an identity for the actual finite row. -/
theorem forcedRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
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
theorem replacementRow_far_zero {τ:ℝ} (hτ:0<τ) (hsmall:τ≤1/40)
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

theorem marginal_far_zero_after_row {u:I→ℝ} {P:I→I→ℝ} (j:I) (h:∀n,P n j=0):
    rowPush u P j=0:=by unfold rowPush;simp [h]

/-- Supremum bound for true finite marginals on a good spatial region,
with the source angular charge. This is a quantified pointwise-to-sup
bridge, not an assumed essential-sup estimate. -/
theorem badLabel_sup_charge {Y:Type*} [Nonempty Y] (lab:I→X d) (θq:X d)
    (ζ:Y→I→ℝ) (hζ:∀x n,0≤ζ x n ∧ ζ x n≤1)
    {E τ:ℝ} (hE:0≤ E) (hτ:0<τ)
    (hzero:E≤(τ/16)^2→∀x n,1/4<‖lab n-θq‖→ ζ x n=0):
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤
      (Fintype.card I:ℝ)*E/(τ/16)^2 := by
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
  · have H: (∑n∈univ.filter (fun n=>1/4<‖lab n-θq‖),sSup (Set.range fun x=>ζ x n))≤(Fintype.card I:ℝ):=by
      refine (sum_le_sum (fun n _=>hb n)).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast card_le_univ _
    refine H.trans ?_
    apply (le_div_iff₀ (by positivity:(0:ℝ)<(τ/16)^2)).mpr
    exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (Nat.cast_nonneg _)

end
end R17

end

/-! ## R17.ActualGridRows -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridReplacementRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):I→I→ℝ:=
  replacementRow τ lab θ ν (fun z=> paddedHat s z₀ z x)

def gridReplacementRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):ℝ:=
  replacementRate τ lab θ (fun z=> paddedHat s z₀ z x) n

lemma gridReplacementRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (x:X d):
    RowStochastic (gridReplacementRow s τ z₀ lab θ ν x):=
  replacementRow_stochastic hτ lab θ ν _ (fun z=> paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)

lemma gridReplacementRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (x:X d) (n:I):
    0≤ gridReplacementRate s τ z₀ lab θ x n:=
  replacementRate_nonneg lab θ _ (fun z=> paddedHat_nonneg s z₀ z x) n

lemma gridReplacementRow_lipschitz {s:ℝ} (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=> gridReplacementRow s τ z₀ lab θ ν x n j):=by
  unfold gridReplacementRow replacementRow
  apply finiteLipschitz_sum
  intro z
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
  let C:ℝ:=(1-replaceProbability τ (lab n) (θ z))*pointMass n j+
      replaceProbability τ (lab n) (θ z)*pointMass (ν z) j
  refine ⟨K*‖C‖₊,?_⟩
  change LipschitzWith _ (fun x=> paddedHat s z₀ z x*C)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
  have H:=hK.dist_le_mul x y
  rw [Real.dist_eq] at H
  nlinarith only [mul_le_mul_of_nonneg_right H (abs_nonneg C)]

set_option backward.isDefEq.respectTransparency false in
/-- True local row estimates at two physical points of the padded
interior. The angular defect is computed from the actual preferred
grid direction and both actual active hat sets. -/
theorem actualGridRow_estimate {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*spatialDefect a θ q/τ^2
    gridReplacementRate s τ z₀ lab Θ x n≤ L ∧
    rowL1 (gridReplacementRow s τ z₀ lab Θ ν x n)
      (gridReplacementRow s τ z₀ lab Θ ν y n)≤4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*L ∧
    s*(∑j,‖fderiv ℝ (fun z=> gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤
      2*(2^d:ℝ)*(d:ℝ)*L := by
  classical
  let Θ:=preferredDirection a θ
  let P:=fun z:LatticeIndex d M=> paddedHat s z₀ z
  let e:=spatialDefect a θ q
  let L:=2*gridReplacementRate s τ z₀ lab Θ y n+8*e/τ^2
  have hL:0≤ L:=by
    unfold L
    exact add_nonneg (mul_nonneg (by norm_num) (gridReplacementRate_nonneg s τ z₀ lab Θ y n))
      (div_nonneg (mul_nonneg (by norm_num) (spatialDefect_nonneg a θ q)) (sq_nonneg _))
  have hprob:∀z,P z x≠0∨P z y≠0→ replaceProbability τ (lab n) (Θ z)≤ L:=by
    intro z hz
    apply active_replace_compare hτ lab Θ (fun z=> P z y) (fun z=> paddedHat_nonneg s z₀ z y)
      (paddedHat_sum s z₀ y) n z (θ q) (spatialDefect_nonneg a θ q)
    · apply spatialDefect_dominates
      apply hactive
      simpa only [P,paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy] using hz
    · intro z' hz'
      apply spatialDefect_dominates
      apply hactive
      right
      simpa only [P,paddedHat_eq_interior hs z₀ _ hy] using hz'
  have hP:∀z,0≤ P z x:=fun z=> paddedHat_nonneg s z₀ z x
  change gridReplacementRate s τ z₀ lab Θ x n≤ L ∧ _∧_
  refine ⟨?_,?_,?_⟩
  · change (∑z,P z x*replaceProbability τ (lab n) (Θ z))≤ L
    calc
      _≤∑z,P z x*L:=sum_le_sum fun z _=> by
        by_cases hz:P z x=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hprob z (Or.inl hz)) (hP z)
      _=L:=by rw [←sum_mul,paddedHat_sum,one_mul]
  · have hcard:((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card≤2*2^d:=by
      rw [Finset.filter_or]
      refine (Finset.card_union_le _ _).trans ?_
      have Hx:=paddedHat_active_card_interior hs z₀ hx
      have Hy:=paddedHat_active_card_interior hs z₀ hy
      change _ ≤ 2*2^d
      exact (add_le_add Hx Hy).trans_eq (by ring)
    have hhat:∀z,|P z x-P z y|≤((d:ℝ)/s)*‖x-y‖:=by
      intro z
      dsimp only [P]
      rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
      have H:=(tensorHat_lipschitz hs z.1).dist_le_mul x y
      change dist (tensorHat s z.1 x) (tensorHat s z.1 y) ≤ (d • s⁻¹ : ℝ) * dist x y at H
      simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,nsmul_eq_mul,←div_eq_mul_inv] using H
    have H:=replacementRow_active_L1 lab Θ ν (fun z=> P z x) (fun z=> P z y)
      (paddedHat_sum s z₀ x) (paddedHat_sum s z₀ y) n hL
      (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg _)) hprob hhat
    refine H.trans ?_
    have Hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0∨P z y≠0)).card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hcard
    have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hc (by norm_num:0≤(2:ℝ)))
      (mul_nonneg (mul_nonneg (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y))) hL)
    convert HH using 1 <;> ring
  · have H:=replacementRow_gradient_active lab Θ ν P (x:=x)
      (Eventually.of_forall (fun x=> paddedHat_sum s z₀ x)) hd
      (fun z x=> paddedHat_nonneg s z₀ z x) n hL
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le) (fun z hz=> hprob z (Or.inl hz))
      (fun z=> paddedHat_derivative_interior hs z₀ z hx)
    have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=> P z x≠0)).card:ℝ)≤(2^d:ℝ):=by
      exact_mod_cast paddedHat_active_card_interior hs z₀ hx
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    have HH:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num:0≤(2:ℝ))) hL)
      (div_nonneg (show 0≤(d:ℝ) from Nat.cast_nonneg d) hs.le)) hs.le
    change _ ≤ 2*(2^d:ℝ)*(d:ℝ)*L
    convert HH using 1
    field_simp [hs.ne'] <;> ring

end
end R17

end

/-! ## R17.GeometricHistoryBudget -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Causal geometric decay convolution, excluding the current slot
in its argument. Actual finite dyadic history weights are recovered
by evaluating at k+1. -/
def pastDecay (c:ℕ→ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>c k+pastDecay c k/2

lemma pastDecay_nonneg (c:ℕ→ℝ) (hc:∀k,0≤ c k):
    ∀k,0≤ pastDecay c k:=by
  intro k
  induction k with
  | zero=>norm_num [pastDecay]
  | succ k ih=>exact add_nonneg (hc k) (div_nonneg ih (by norm_num))

lemma pastDecay_le (c:ℕ→ℝ) {B:ℝ} (hB:0≤ B) (hc:∀k,c k≤ B):
    ∀k,pastDecay c k≤2*B:=by
  intro k
  induction k with
  | zero=>simp [pastDecay];linarith
  | succ k ih=>rw [pastDecay];linarith [hc k]

lemma pastDecay_sum_formula (c:ℕ→ℝ) (k:ℕ):
    pastDecay c (k+1)=∑l∈range (k+1),(1/2:ℝ)^(k-l)*c l:=by
  induction k with
  | zero=>simp [pastDecay]
  | succ k ih=>
    rw [pastDecay,ih,sum_range_succ (fun l=>(1/2:ℝ)^(k+1-l)*c l) (k+1),Nat.sub_self,pow_zero,one_mul,add_comm]
    congr 1
    rw [sum_div]
    apply sum_congr rfl
    intro l hl
    have h:l≤ k:=by have H:=mem_range.mp hl;omega
    rw [show k+1-l=k-l+1 by omega,pow_succ]
    ring

/-- The geometric antecedent budget on an arbitrary suffix. The
whole pre-birth history is charged only once, via the initial state. -/
theorem pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤ c k) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))+pastDecay c (m+n)≤
       2*(∑k∈range n,c (m+k))+pastDecay c m:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,sum_range_succ,show m+(n+1)=m+n+1 by omega,pastDecay]
    linarith

theorem pastDecay_suffix_bound (c:ℕ→ℝ) (hc:∀k,0≤ c k) {B:ℝ} (hB:0≤ B)
    (hBc:∀k,c k≤ B) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))≤2*(∑k∈range n,c (m+k))+2*B:=by
  linarith [pastDecay_suffix c hc m n,pastDecay_nonneg c hc (m+n),pastDecay_le c hB hBc m]

/-- Source double weighted history sum, uniformly over the number of
scales and the birth time. Before birth costs only 8B, not mB. -/
theorem double_pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤ c k) {B:ℝ} (hB:0≤ B)
    (hBc:∀k,c k≤ B) (m n:ℕ):
    (∑k∈range n,pastDecay (fun l=>pastDecay c (l+1)) (m+k+1))≤
      4*(∑k∈range n,c (m+k))+8*B:=by
  let e:=fun l=>pastDecay c (l+1)
  have he:∀l,0≤ e l:=fun l=>pastDecay_nonneg c hc _
  have hE:∀l,e l≤2*B:=fun l=>pastDecay_le c hB hBc _
  have H:=pastDecay_suffix_bound e he (show 0≤2*B by positivity) hE m n
  have H':=(pastDecay_suffix_bound c hc hB hBc m n)
  change (∑k∈range n,e (m+k))≤2*(∑k∈range n,c (m+k))+2*B at H'
  change _ ≤ _
  linarith only [H,H']

end
end R17

end

/-! ## R17.DirectionAbsorption -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma pointMass_sum_in (S:Finset I) (i:I):
    (∑j∈S,pointMass i j)=if i∈S then 1 else 0:=by simp [pointMass]

/-- A label set containing every active replacement target and requiring
zero replacement probability for all its members absorbs all subsequent
replacement mass. This is the exact finite stochastic counterpart of
the source's "one replacement per good string" argument. -/
theorem replacement_absorbs {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (n:I):
    (∑j∈S,replacementRow τ lab θ ν φ n j)=
      (if n∈S then 1 else 0)+replacementRate τ lab θ φ n := by
  unfold replacementRow replacementRate
  rw [sum_comm]
  simp_rw [←mul_sum,sum_add_distrib,←mul_sum,pointMass_sum_in]
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*(if n∈S then 1 else 0)+
      replaceProbability τ (lab n) (θ z)*(if ν z∈S then 1 else 0))=
      φ z*(if n∈S then 1 else 0)+φ z*replaceProbability τ (lab n) (θ z):=by
    intro z
    by_cases hz:φ z=0
    · simp [hz]
    · rw [if_pos (hν z hz)]
      by_cases hn:n∈S
      · simp [hn,hzero n hn z hz]
      · simp [hn]
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

def subsetMass (S:Finset I) (u:I→ℝ):ℝ:=∑j∈S,u j

def expectedReplacement (τ:ℝ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (u:I→ℝ):ℝ :=
  ∑ n,u n*replacementRate τ lab θ φ n

lemma expectedReplacement_nonneg {τ:ℝ} (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (u:I→ℝ) (hu:∀i,0≤ u i):
    0≤ expectedReplacement τ lab θ φ u:=
  sum_nonneg fun i _=>mul_nonneg (hu i) (replacementRate_nonneg lab θ φ hφ i)

lemma subsetMass_nonneg (S:Finset I) (u:I→ℝ) (hu:∀i,0≤ u i):
    0≤ subsetMass S u:=sum_nonneg fun i _=>hu i
lemma subsetMass_le_total (S:Finset I) (u:I→ℝ) (hu:∀i,0≤ u i):
    subsetMass S u≤∑i,u i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hu i)

theorem good_step_absorption {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (u:I→ℝ):
    subsetMass S (rowPush u (replacementRow τ lab θ ν φ))=
      subsetMass S u+expectedReplacement τ lab θ φ u := by
  unfold subsetMass rowPush expectedReplacement
  rw [sum_comm]
  simp_rw [←mul_sum,replacement_absorbs lab θ ν φ hs S hν hzero,mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [sum_ite]
  simp

/-- The geometric net tolerance in source §4 forces all good-string
targets into a common absorbing label set. Every original direction
θ at such a step lies in a ball of radius 3τ/16 about the fixed mark. -/
theorem good_geometry_absorption {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ν:Z→I) (φ:Z→ℝ) (mark:X d)
    (hnear:∀z,φ z≠0→‖θ z-mark‖≤3*τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16):
    let S:=univ.filter (fun n=>‖lab n-mark‖≤τ/4)
    (∀z,φ z≠0→ ν z∈S)∧
    (∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0) := by
  dsimp
  constructor
  · intro z hz
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    have H:=norm_add_le (lab (ν z)-θ z) (θ z-mark)
    rw [sub_add_sub_cancel] at H
    linarith [hν z,hnear z hz]
  · intro n hn z hz
    have Hn:‖lab n-mark‖≤τ/4:=(mem_filter.mp hn).2
    apply replaceProbability_zero hτ
    have H:=norm_sub_le (lab n-mark) (θ z-mark)
    rw [sub_sub_sub_cancel_right] at H
    linarith [hnear z hz]

/-- No fixed hidden Markov probability space is needed: for actual
finite marginal transitions in a good string, total expected
replacement rate telescopes to a difference of two masses in [0,1]. -/
theorem good_string_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (S:Finset I) (N:ℕ)
    (hν:∀k< N,∀z,φ k z≠0→ ν k z∈S)
    (hzero:∀k< N,∀n∈S,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤1 := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  have htel:∀k≤ N,(∑j∈range k,expectedReplacement τ lab (θ j) (φ j) (marginals P u j))+
      subsetMass S u=subsetMass S (marginals P u k):=by
    intro k
    induction k with
    | zero => simp [marginals]
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) S
        (hν k (by omega)) (hzero k (by omega)) (marginals P u k)
      change subsetMass S (marginals P u (k+1))=_ at H
      linarith [ih (by omega)]
  have H1 := subsetMass_le_total S _ (hmn N)
  rw [hm N] at H1
  linarith [htel N le_rfl,subsetMass_nonneg S _ hu]

end
end R17

end

/-! ## R17.DirectionPathBudget -/

@[expose] public section

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma expectedReplacement_le_one {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (hs:∑z,φ z=1) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1):
    expectedReplacement τ lab θ φ u≤1 := by
  unfold expectedReplacement
  calc
    _≤∑n,u n*1:=sum_le_sum fun n _=>mul_le_mul_of_nonneg_left (replacementRate_le_one hτ lab θ φ hφ hs n) (hu n)
    _=1:=by simpa using hum

/-- Piecewise changing absorbing sets. A bad step (mark or angular
defect) is charged at most two, accounting both for a possible replacement
and for changing the reference absorbing set. Good stretches cost at
most one total by telescoping actual probability masses. -/
theorem replacement_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (S:ℕ→Finset I) (bad:ℕ→Bool) (N:ℕ)
    (hS:∀k< N,bad k=false→ S (k+1)=S k)
    (hν:∀k< N,bad k=false→∀z,φ k z≠0→ ν k z∈S k)
    (hzero:∀k< N,bad k=false→∀n∈S k,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  let R:=fun k=>expectedReplacement τ lab (θ k) (φ k) (marginals P u k)
  have hM0:∀k,0≤ M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm k)
  have hR1:∀k,R k≤1:=fun k=>expectedReplacement_le_one hτ lab (θ k) (φ k) (hφ k) (hs k)
    (marginals P u k) (hmn k) (hm k)
  have hstep:∀k< N,R k≤ M (k+1)-M k+2*(if bad k then 1 else (0:ℝ)) := by
    intro k hk
    cases he:bad k
    · have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k)
        (hν k hk he) (hzero k hk he) (marginals P u k)
      change subsetMass (S k) (marginals P u (k+1))=M k+R k at H
      have H':M (k+1)=M k+R k:=by
        unfold M
        rw [hS k hk he]
        exact H
      simp [he]
      linarith
    · simp [he]
      linarith [hR1 k,hM0 (k+1),hM1 k]
  have htel:∀k≤ N,(∑j∈range k,R j)+M 0≤ M k+2*∑j∈range k,(if bad j then 1 else (0:ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ,sum_range_succ]
      linarith [ih (by omega),hstep k (by omega)]
  change (∑k∈range N,R k)≤_
  linarith [htel N le_rfl,hM0 0,hM1 N]

/-- Concrete angular net specialization: all preferred target centers
during each good step lie within 3τ/16 of the current marked direction;
the good step cannot change that direction. This is the deterministic
path estimate used before integrating birth masses. -/
theorem angular_path_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) (N:ℕ)
    (hmark:∀k< N,bad k=false→ mark (k+1)=mark k)
    (hnear:∀k< N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤
      1+2*∑k∈range N,(if bad k then 1 else (0:ℝ)) := by
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  refine replacement_path_budget hτ lab θ ν φ hφ hs u hu hum S bad N ?_ ?_ ?_
  · intro k hk hb
    unfold S
    rw [hmark k hk hb]
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).1
  · intro k hk hb
    exact (good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)).2

end
end R17

end

/-! ## R17.MarginalHistoryTransfer -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- A uniform row-cost cap controls the cost of replacing a marginal
by a different one in a true finite marginal expectation. -/
lemma weighted_rowCost_compare (a b f:I→ℝ) {B:ℝ}
    (hf:∀i,0≤ f i∧f i≤ B):
    (∑i,a i*f i)≤(∑i,b i*f i)+B*rowL1 a b:=by
  unfold rowL1
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have H:=mul_le_mul_of_nonneg_right (le_abs_self (a i-b i)) (hf i).1
  have H':=mul_le_mul_of_nonneg_left (hf i).2 (abs_nonneg (a i-b i))
  nlinarith

/-- Endpoint-to-neighborhood propagation of the actual row costs.
All geometric weights remain literal powers of 1/2. -/
theorem marginal_history_cost (P Q:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0≤ u i) (hP:∀k,RowStochastic (P k)) (hQ:∀k,RowStochastic (Q k))
    (a c:ℕ→I→ℝ) (B C:ℝ) (hB:0≤ B) (hC:0≤ C)
    (ha:∀k i,0≤ a k i∧a k i≤ B) (hc:∀k i,0≤ c k i)
    {j:ℕ}
    (hrow:∀i,a j i≤ C*c j i)
    (hdiff:∀l< j,∀i,rowL1 (P l i) (Q l i)≤ C*(1/2:ℝ)^(j-l)*c l i):
    let g:=fun l=>∑i,marginals Q u l i*c l i
    (∑i,marginals P u j i*a j i)≤(C+B*C)*pastDecay g (j+1):=by
  let g:=fun l=>∑i,marginals Q u l i*c l i
  have hgn:∀l,0≤ g l:=fun l=>sum_nonneg (fun i _=>mul_nonneg (marginals_nonneg Q u hu hQ l i) (hc l i))
  have H:=weighted_rowCost_compare (marginals P u j) (marginals Q u j) (a j) (ha j)
  have H1:(∑i,marginals Q u j i*a j i)≤ C*g j:=by
    unfold g
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hrow i) (marginals_nonneg Q u hu hQ j i)
  have H2:rowL1 (marginals P u j) (marginals Q u j)≤ C*(pastDecay g j/2):=by
    refine (marginals_compare P Q u hu hP hQ j).trans ?_
    have Hbound:(∑l∈range j,∑i,marginals Q u l i*rowL1 (P l i) (Q l i))≤
      ∑l∈range j,C*(1/2:ℝ)^(j-l)*g l:=by
      apply sum_le_sum
      intro l hl
      unfold g
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simpa [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left (hdiff l (mem_range.mp hl) i) (marginals_nonneg Q u hu hQ l i)
    refine Hbound.trans_eq ?_
    simp_rw [mul_assoc]
    rw [←mul_sum]
    congr 1
    cases j with
    | zero=>simp [pastDecay]
    | succ j=>
      rw [pastDecay_sum_formula g j,sum_div]
      apply sum_congr rfl
      intro l hl
      have H:l≤ j:=by have h:=mem_range.mp hl;omega
      rw [show j+1-l=j-l+1 by omega,pow_succ]
      ring
  have H3:=mul_le_mul_of_nonneg_left H2 hB
  change _≤_
  rw [pastDecay]
  have hp:=pastDecay_nonneg g hgn j
  nlinarith [mul_nonneg (mul_nonneg hB hC) (hgn j),mul_nonneg hC hp]

variable {d:ℕ} {Z:Type*} [Fintype Z]

/-- The mixed process uses a forced row at zero and true replacement
rows thereafter. First forced rate is one, as in source §4. -/
def mixedDirectionRow (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (ν:ℕ→Z→I)
    (φ:ℕ→Z→ℝ) (k:ℕ):I→I→ℝ:=
  if k=0 then forcedRow (ν k) (φ k) else replacementRow τ lab (θ k) (ν k) (φ k)

def mixedDirectionRate (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (φ:ℕ→Z→ℝ)
    (u:I→ℝ) (k:ℕ):ℝ:=
  if k=0 then 1 else expectedReplacement τ lab (θ k) (φ k) u

lemma mixedDirection_stochastic {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1):
    ∀k,RowStochastic (mixedDirectionRow τ lab θ ν φ k):=by
  intro k
  unfold mixedDirectionRow
  split_ifs
  · exact forcedRow_stochastic _ _ (hφ k) (hs k)
  · exact replacementRow_stochastic hτ lab _ _ _ (hφ k) (hs k)

/-- Exact absorbing-string budget on an arbitrary suffix of the mixed
process. This handles arbitrary birth levels with the actual incoming
marginal and counts the forced initial transition as one exceptional step. -/
theorem mixedAngular_suffix {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) {m N:ℕ} (hm:m≤ N)
    (hinitial:bad 0=true)
    (hmark:∀k∈Icc m N,bad k=false→mark (k+1)=mark k)
    (hnear:∀k∈Icc m N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=mixedDirectionRow τ lab θ ν φ
    (∑k∈Icc m N,mixedDirectionRate τ lab θ φ (marginals P u k) k)≤
      1+2*∑k∈Icc m N,(if bad k then (1:ℝ) else 0):=by
  let P:=mixedDirectionRow τ lab θ ν φ
  let R:=fun k=>mixedDirectionRate τ lab θ φ (marginals P u k) k
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  have hP:=mixedDirection_stochastic hτ lab θ ν φ hφ hs
  have hmn:=marginals_nonneg P u hu hP
  have hm':∀k,∑i,marginals P u k i=1:=fun k=>(marginals_mass _ _ hP k).trans hum
  have hM0:∀k,0≤ M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm' k)
  have hR:∀k,R k≤1:=by
    intro k
    unfold R mixedDirectionRate
    split_ifs
    · exact le_rfl
    · exact expectedReplacement_le_one hτ lab _ _ (hφ k) (hs k) _ (hmn k) (hm' k)
  have H:∀k∈Icc m N,R k≤ M (k+1)-M k+2*(if bad k then (1:ℝ) else 0):=by
    intro k hk
    cases hb:bad k
    · have hk0:k≠0:=by intro H;rw [H,hinitial] at hb;contradiction
      have Hgeo:=good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)
      have Habs:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k) Hgeo.1 Hgeo.2 (marginals P u k)
      have He:M (k+1)=M k+R k:=by
        unfold M R mixedDirectionRate
        rw [if_neg hk0]
        unfold S
        rw [hmark k hk hb]
        change subsetMass _ (rowPush (marginals P u k) (P k))=_
        unfold P mixedDirectionRow
        rw [if_neg hk0]
        exact Habs
      simp [hb]
      linarith
    · simp [hb]
      linarith [hR k,hM0 (k+1),hM1 k]
  have Hb:=sum_le_sum (s:=Icc m N) (fun k hk=>H k hk)
  rw [sum_add_distrib,←mul_sum] at Hb
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  rw [he,sum_Ico_sub M (by omega),←he] at Hb
  change _≤_
  linarith [hM1 (N+1),hM0 m]

end
end R17

end

/-! ## R17.ForcedGridRow -/

@[expose] public section

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)]
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

/-- Difference of two actual forced first rows, with the same label
lookup. The signed difference costs at most the actual hat l1 gap. -/
lemma forcedRow_difference (ν:Z→I) (φ ψ:Z→ℝ) (n:I):
    rowL1 (forcedRow ν φ n) (forcedRow ν ψ n)≤∑z,|φ z-ψ z|:=by
  unfold rowL1 forcedRow
  simp_rw [←sum_sub_distrib,←sub_mul]
  refine (sum_le_sum (fun j _=>abs_sum_le_sum_abs _ _)).trans_eq ?_
  simp_rw [abs_mul,abs_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←mul_sum,pointMass_sum,mul_one]

lemma forcedRow_derivative (ν:Z→I) (φ:Z→X d→ℝ) {x:X d}
    (hd:∀z,DifferentiableAt ℝ (φ z) x) (n:I):
    (∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x‖)≤∑z,‖fderiv ℝ (φ z) x‖:=by
  have H:∀j,fderiv ℝ (fun y=>forcedRow ν (fun z=>φ z y) n j) x=
      ∑z,pointMass (ν z) j • fderiv ℝ (φ z) x:=by
    intro j
    unfold forcedRow
    exact (HasFDerivAt.fun_sum (fun z _=>(hd z).hasFDerivAt.mul_const (pointMass (ν z) j))).fderiv
  simp_rw [H]
  refine (sum_le_sum fun j _=>norm_sum_le _ _).trans_eq ?_
  simp_rw [norm_smul,Real.norm_of_nonneg (pointMass_nonneg _ _)]
  rw [sum_comm]
  simp_rw [←sum_mul,pointMass_sum,one_mul]

/-- Uniform derivative cap for all actual first rows, independent
of the size of the finite lattice index set. -/
theorem forcedGridRow_derivative_cap {s:ℝ} (hs:0< s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    s*(∑j,‖fderiv ℝ (fun y=>forcedRow ν (fun z=>paddedHat s z₀ z y) n j) x‖)≤(2^d:ℝ)*(d:ℝ):=by
  refine (mul_le_mul_of_nonneg_left (forcedRow_derivative ν (paddedHat s z₀) hd n) hs.le).trans ?_
  have hzero:∀z:LatticeIndex d M,paddedHat s z₀ z x=0→‖fderiv ℝ (paddedHat s z₀ z) x‖=0:=by
    intro z hz
    rw [nonnegative_zero_fderiv (paddedHat_nonneg s z₀ z) hz,norm_zero]
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0)
  have H:(∑z:LatticeIndex d M,‖fderiv ℝ (paddedHat s z₀ z) x‖)=
      ∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    exact hzero z (by simpa [S] using hz)
  rw [H]
  have Hs:(∑z∈S,‖fderiv ℝ (paddedHat s z₀ z) x‖)≤∑z∈S,(d:ℝ)/s:=
    sum_le_sum (fun z _=>paddedHat_derivative_interior hs z₀ z hx)
  rw [sum_const,nsmul_eq_mul] at Hs
  have hc:(S.card:ℝ)≤(2^d:ℝ):=by exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  refine (mul_le_mul_of_nonneg_left Hs hs.le).trans ?_
  have Hc:=mul_le_mul_of_nonneg_right hc (div_nonneg (Nat.cast_nonneg d) hs.le)
  refine (mul_le_mul_of_nonneg_left Hc hs.le).trans_eq ?_
  field_simp [hs.ne']

set_option backward.isDefEq.respectTransparency false in
/-- Physical first-row difference, retaining the uniform active-hat
count and actual Euclidean displacement. -/
theorem forcedGridRow_difference_cap {s:ℝ} (hs:0< s)
    (z₀:LatticeIndex d M) (ν:LatticeIndex d M→I) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ)) (n:I):
    rowL1 (forcedRow ν (fun z=>paddedHat s z₀ z x) n)
      (forcedRow ν (fun z=>paddedHat s z₀ z y) n)≤2*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖:=by
  refine (forcedRow_difference ν _ _ n).trans ?_
  let S:Finset (LatticeIndex d M):=univ.filter (fun z=>paddedHat s z₀ z x≠0∨paddedHat s z₀ z y≠0)
  have he:(∑z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|)=
      ∑z∈S,|paddedHat s z₀ z x-paddedHat s z₀ z y|:=by
    rw [←sum_subset (subset_univ S)]
    intro z hzu hz
    have H: paddedHat s z₀ z x=0∧paddedHat s z₀ z y=0:=by simpa [S] using hz
    simp [H.1,H.2]
  rw [he]
  have hh:∀z:LatticeIndex d M,|paddedHat s z₀ z x-paddedHat s z₀ z y|≤((d:ℝ)/s)*‖x-y‖:=by
    intro z
    rw [paddedHat_eq_interior hs z₀ _ hx,paddedHat_eq_interior hs z₀ _ hy]
    have H := (tensorHat_lipschitz hs z.1).dist_le_mul x y
    change dist (tensorHat s z.1 x) (tensorHat s z.1 y) ≤ (d • s⁻¹ : ℝ) * dist x y at H
    simpa only [Real.dist_eq,dist_eq_norm,Real.norm_eq_abs,nsmul_eq_mul,←div_eq_mul_inv] using H
  refine (sum_le_sum fun z _=>hh z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc:S.card≤2*2^d:=by
    unfold S
    rw [filter_or]
    exact (Finset.card_union_le _ _).trans ((add_le_add (paddedHat_active_card_interior hs z₀ hx)
      (paddedHat_active_card_interior hs z₀ hy)).trans_eq (by ring))
  have Hc:(S.card:ℝ)≤2*(2^d:ℝ):=by exact_mod_cast hc
  have H:=mul_le_mul_of_nonneg_right Hc (mul_nonneg (div_nonneg (Nat.cast_nonneg d) hs.le) (norm_nonneg (x-y)))
  convert H using 1 <;> ring

/-- True global upper row cost on the padded interior for replacement
steps (rate at most one and actual derivatives at most 2^d d/s). -/
theorem gridReplacementRow_cap {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) {x:X d} (hx:∀i,|x i|< s*(M:ℝ))
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridReplacementRate s τ z₀ lab θ x n+
      s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤
      1+2*(2^d:ℝ)*(d:ℝ):=by
  have hR:=replacementRate_le_one hτ lab θ (fun z=>paddedHat s z₀ z x)
    (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n
  have H:=replacementRow_gradient_active lab θ ν (paddedHat s z₀) (x:=x)
    (Eventually.of_forall (paddedHat_sum s z₀)) hd (paddedHat_nonneg s z₀) n
    (by norm_num:0≤(1:ℝ)) (div_nonneg (Nat.cast_nonneg d) hs.le)
    (fun z _=>replaceProbability_le_one hτ _ _)
    (fun z=>paddedHat_derivative_interior hs z₀ z hx)
  rw [mul_one] at H
  have hc:(((univ:Finset (LatticeIndex d M)).filter (fun z=>paddedHat s z₀ z x≠0)).card:ℝ)≤2^d:=by
    exact_mod_cast paddedHat_active_card_interior hs z₀ hx
  have Hb: s*(∑j,‖fderiv ℝ (fun y=>gridReplacementRow s τ z₀ lab θ ν y n j) x‖)≤2*(2^d:ℝ)*(d:ℝ):=by
    refine (mul_le_mul_of_nonneg_left H hs.le).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc
      (by norm_num:0≤(2:ℝ))) (div_nonneg (Nat.cast_nonneg d) hs.le)) hs.le).trans_eq ?_
    field_simp [hs.ne']
  exact add_le_add hR Hb

end
end R17

end

/-! ## R17.GridMarkovLaw -/

@[expose] public section

namespace R17
open Finset MeasureTheory Real Filter
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridMixedRow (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):I→I→ℝ:=
  if k=0 then forcedRow ν (fun z=>paddedHat s z₀ z x)
    else gridReplacementRow s τ z₀ lab θ ν x

def gridMixedRate (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):ℝ:=
  if k=0 then 1 else gridReplacementRate s τ z₀ lab θ x n

def gridMixedCost (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):ℝ:=
  gridMixedRate s τ z₀ lab θ k x n+
    s*∑j,‖fderiv ℝ (fun y=>gridMixedRow s τ z₀ lab θ ν k y n j) x‖

lemma gridMixedRate_nonneg (s τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    0≤ gridMixedRate s τ z₀ lab θ k x n:=by
  unfold gridMixedRate
  split_ifs
  · norm_num
  · exact gridReplacementRate_nonneg s τ z₀ lab θ x n

lemma gridMixedRate_le_one {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (k:ℕ) (x:X d) (n:I):
    gridMixedRate s τ z₀ lab θ k x n≤1:=by
  unfold gridMixedRate
  split_ifs
  · exact le_rfl
  · exact replacementRate_le_one hτ lab θ _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x) n

lemma gridMixedCost_nonneg {s τ:ℝ} (hs:0< s) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d) (n:I):
    0≤ gridMixedCost s τ z₀ lab θ ν k x n:=by
  unfold gridMixedCost
  exact add_nonneg (gridMixedRate_nonneg s τ z₀ lab θ k x n)
    (mul_nonneg hs.le (sum_nonneg fun j _=>norm_nonneg _))

lemma gridMixedRow_stochastic {s τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (x:X d):
    RowStochastic (gridMixedRow s τ z₀ lab θ ν k x):=by
  unfold gridMixedRow
  split_ifs
  · exact forcedRow_stochastic ν _ (fun z=>paddedHat_nonneg s z₀ z x) (paddedHat_sum s z₀ x)
  · exact gridReplacementRow_stochastic hτ z₀ lab θ ν x

lemma gridMixedRow_lipschitz {s:ℝ} (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) (n j:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>gridMixedRow s τ z₀ lab θ ν k x n j):=by
  unfold gridMixedRow
  by_cases h:k=0
  · simp only [if_pos h,forcedRow]
    apply finiteLipschitz_sum
    intro z
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ z
    let C:=pointMass (ν z) j
    refine ⟨K*‖C‖₊,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |paddedHat s z₀ z x*C-paddedHat s z₀ z y*C|≤(K*‖C‖₊:ℝ≥0)*dist x y
    rw [←sub_mul,abs_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
    have H:=hK.dist_le_mul x y
    rw [Real.dist_eq] at H
    nlinarith [mul_le_mul_of_nonneg_right H (abs_nonneg C)]
  · simp only [if_neg h]
    exact gridReplacementRow_lipschitz hs τ z₀ lab θ ν n j

def rowCap (d:ℕ):ℝ:=1+2*(2^d:ℝ)*(d:ℝ)
def rowCompareConstant (d:ℕ) (τ:ℝ):ℝ:=(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)

lemma rowCompareConstant_nonneg (d:ℕ) (τ:ℝ):0≤ rowCompareConstant d τ:=by unfold rowCompareConstant;positivity

/-- The true forced-or-replacement row has uniform interior cost. -/
theorem gridMixedCost_cap {s τ:ℝ} (hs:0< s) (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (θ:LatticeIndex d M→X d) (ν:LatticeIndex d M→I) (k:ℕ) {x:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    gridMixedCost s τ z₀ lab θ ν k x n≤ rowCap d:=by
  unfold gridMixedCost gridMixedRate gridMixedRow rowCap
  by_cases hk:k=0
  · simp only [if_pos hk]
    have H:=forcedGridRow_derivative_cap hs z₀ ν hx hd n
    linarith [show 0≤(2^d:ℝ)*(d:ℝ) by positivity]
  · simp only [if_neg hk]
    exact gridReplacementRow_cap hs hτ z₀ lab θ ν hx hd n

/-- Exact row comparison in the real physical coordinates of source
§4: rate+derivative at x and row distance to y are paid by the actual
endpoint rate at y plus the actual local angular defect. -/
theorem gridMixedRow_compare {s τ:ℝ} (hs:0< s) (hτ:0<τ)
    (z₀ q:LatticeIndex d M) (lab:I→X d)
    (a:LatticeIndex d M→ℝ) (θ:LatticeIndex d M→X d)
    (ν:LatticeIndex d M→I) (k:ℕ) {x y:X d}
    (hx:∀i,|x i|< s*(M:ℝ)) (hy:∀i,|y i|< s*(M:ℝ))
    (hactive:∀z,tensorHat s z.1 x≠0∨tensorHat s z.1 y≠0→z∈gridNeighborhood 80 q)
    (hd:∀z,DifferentiableAt ℝ (paddedHat s z₀ z) x) (n:I):
    let Θ:=preferredDirection a θ
    let c:=gridMixedRate s τ z₀ lab Θ k y n+spatialDefect a θ q
    gridMixedCost s τ z₀ lab Θ ν k x n≤ rowCompareConstant d τ*c ∧
    rowL1 (gridMixedRow s τ z₀ lab Θ ν k x n) (gridMixedRow s τ z₀ lab Θ ν k y n)≤
      rowCompareConstant d τ*(‖x-y‖/s)*c:=by
  let Θ:=preferredDirection a θ
  let e:=spatialDefect a θ q
  let c:=gridMixedRate s τ z₀ lab Θ k y n+e
  let L:ℝ:=(2^d:ℝ)*(d:ℝ)
  have hL:0≤ L:=by unfold L;positivity
  have he:0≤ e:=spatialDefect_nonneg a θ q
  have hc:0≤ c:=add_nonneg (gridMixedRate_nonneg s τ z₀ lab Θ k y n) he
  have hC:1+4*L≤ rowCompareConstant d τ:=by
    change 1+4*L≤(1+4*(2^d:ℝ)*(d:ℝ))*(2+8/τ^2)
    have HA:(1:ℝ)≤2+8/τ^2:=by linarith [show 0≤8/τ^2 by positivity]
    have HL:0≤1+4*L:=by linarith
    exact (show 1+4*L=(1+4*L)*1 by ring).le.trans
      ((mul_le_mul_of_nonneg_left HA HL).trans_eq (by unfold L;ring))
  change _≤ rowCompareConstant d τ*c ∧ _≤_
  by_cases hk:k=0
  · have hc1:1≤ c:=by unfold c gridMixedRate;rw [if_pos hk];linarith
    have Hcost:=gridMixedCost_cap hs hτ z₀ lab Θ ν k hx hd n
    have Hd:=forcedGridRow_difference_cap hs z₀ ν hx hy n
    refine ⟨Hcost.trans ?_,?_⟩
    · have Hb:rowCap d≤ rowCompareConstant d τ:=by unfold rowCap;unfold L at hC hL;linarith
      exact Hb.trans (by simpa using mul_le_mul_of_nonneg_left hc1 (rowCompareConstant_nonneg d τ))
    · unfold gridMixedRow
      simp only [if_pos hk]
      refine Hd.trans ?_
      have H0:2*L≤ rowCompareConstant d τ:=by linarith
      have H1:=mul_le_mul_of_nonneg_right H0 (div_nonneg (norm_nonneg (x-y)) hs.le)
      have H2:=mul_le_mul_of_nonneg_left hc1 (mul_nonneg (rowCompareConstant_nonneg d τ) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=2*L*(‖x-y‖/s) by unfold L;ring).le.trans (H1.trans ?_)
      simpa only [mul_one] using H2
  · have H:=actualGridRow_estimate hs hτ z₀ q lab a θ ν hx hy hactive hd n
    let R:=gridReplacementRate s τ z₀ lab Θ y n
    let A:=2+8/τ^2
    let V:=2*R+8*e/τ^2
    have hR:0≤ R:=gridReplacementRate_nonneg s τ z₀ lab Θ y n
    have hV:0≤ V:=by unfold V;positivity
    have hA:0≤ A:=by unfold A;positivity
    have hcR:c=R+e:=by unfold c gridMixedRate R;rw [if_neg hk]
    have HV:V≤ A*c:=by
      rw [hcR]
      unfold A V
      have hτ2:0≤8/τ^2:=by positivity
      nlinarith [mul_nonneg hτ2 hR,show 8*e/τ^2=(8/τ^2)*e by ring]
    have hcost:gridMixedCost s τ z₀ lab Θ ν k x n≤(1+2*L)*V:=by
      unfold gridMixedCost gridMixedRate gridMixedRow
      simp only [if_neg hk]
      have H1:=H.1
      have H2:=H.2.2
      change gridReplacementRate s τ z₀ lab Θ x n≤ V at H1
      have H2':s*(∑j,‖fderiv ℝ (fun z=>gridReplacementRow s τ z₀ lab Θ ν z n j) x‖)≤2*L*V:=H2.trans_eq (by unfold L V R e Θ;ring)
      nlinarith
    refine ⟨hcost.trans ?_,?_⟩
    · have HC:1+2*L≤1+4*L:=by linarith
      refine (mul_le_mul_of_nonneg_right HC hV).trans ?_
      have HH:=mul_le_mul_of_nonneg_left HV (show 0≤1+4*L by positivity)
      convert HH using 1 <;> (simp only [L,A,rowCompareConstant];ring)
    · unfold gridMixedRow
      simp only [if_neg hk]
      have Hd:=H.2.1
      change _≤ 4*(2^d:ℝ)*(d:ℝ)/s*‖x-y‖*V at Hd
      refine Hd.trans ?_
      have H1:=mul_le_mul_of_nonneg_right (show 4*L≤1+4*L by linarith)
        (mul_nonneg (div_nonneg (norm_nonneg (x-y)) hs.le) hV)
      have H2:=mul_le_mul_of_nonneg_left HV (mul_nonneg (show 0≤1+4*L by positivity) (div_nonneg (norm_nonneg (x-y)) hs.le))
      refine (show _=4*L*(‖x-y‖/s*V) by unfold L;ring).le.trans (H1.trans ?_)
      convert H2 using 1 <;> (simp only [L,A,rowCompareConstant];ring)

end
end R17

end

/-! ## R17.FiniteHistoryRegularity -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4500000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma actualRow_entry_bounds {P:I→I→ℝ} (hP:RowStochastic P) (i j:I):0 ≤ P i j∧P i j ≤ 1:=
  ⟨hP.1 i j,(single_le_sum (fun t _=>hP.1 i t) (Finset.mem_univ j)).trans_eq (hP.2 i)⟩

lemma actualMarginal_bounds (P:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1) (hP:∀l,RowStochastic (P l)) (k:ℕ) (i:I):
    0 ≤ marginals P u k i∧marginals P u k i ≤ 1:=
  ⟨marginals_nonneg P u hu hP k i,(single_le_sum (fun j _=>marginals_nonneg P u hu hP k j) (Finset.mem_univ i)).trans_eq
    ((marginals_mass P u hP k).trans hum)⟩

/-- Spatial probability marginals are genuinely globally Lipschitz
when each actual transition entry is. Constants may depend on the finite
depth; only the derivative receiver controls their uniform integral. -/
theorem actualMarginal_lipschitz (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)):
    ∀k i,∃K:ℝ≥0,LipschitzWith K (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>
    intro i
    exact ⟨0,by simpa [marginals] using (LipschitzWith.const (u i) : LipschitzWith 0 (fun _:X d=>u i))⟩
  | succ k ih=>
    intro i
    change ∃K:ℝ≥0,LipschitzWith K (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    apply finiteLipschitz_sum
    intro j
    obtain ⟨K,hK⟩:=ih j
    obtain ⟨L,hL⟩:=hLip k j i
    refine ⟨K*1+1*L,?_⟩
    change LipschitzWith _ (fun x=>marginals (fun l a b=>P l a b x) u k j *P k j i x)
    have hB:∀x,‖marginals (fun l a b=>P l a b x) u k j‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualMarginal_bounds (fun l a b=>P l a b x) u hu hum (fun l=>hP l x) k j
      simpa [Real.norm_of_nonneg H.1] using H.2
    have hB':∀x,‖P k j i x‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualRow_entry_bounds (hP k x) j i
      simpa [Real.norm_of_nonneg H.1] using H.2
    simpa [add_comm,mul_comm] using bounded_lipschitz_mul hK hL hB hB'

theorem runMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>runMass N (fun l a b=>P l a b x) u k i n):=by
  let Q:=fun l (a b:Fin (N+1)×I) (x:X d)=>runStartRow (timeTag N l) (fun j j'=>P l j j' x) a b
  have hQ:∀l x,RowStochastic (fun a b=>Q l a b x):=fun l x=>runStartRow_stochastic _ (hP l x)
  have hQL:∀l a b,∃K:ℝ≥0,LipschitzWith K (Q l a b):=by
    intro l a b
    unfold Q runStartRow
    split_ifs
    all_goals first | exact hLip _ _ _ | exact ⟨0,LipschitzWith.const 0⟩
  exact actualMarginal_lipschitz Q u hu hum hQ hQL (k+1) (i,n)

lemma blockMaximum_lipschitz (G:ℕ→X d→ℝ) {K:ℝ≥0} (hG:∀i,LipschitzWith K (G i))
    (i k:ℕ) : LipschitzWith K (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · exact finiteMaximum_lipschitz (nonempty_Icc.mpr hik) (fun j _=>hG j)
  · have he:Finset.Icc i k=∅:=by exact Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp only [he,Finset.coe_empty,Set.image_empty]
    exact (LipschitzWith.const (sSup (∅:Set ℝ))).weaken bot_le

lemma blockMaximum_compact (G:ℕ→X d→ℝ) (hG:∀i,HasCompactSupport (G i)) (i k:ℕ):
    HasCompactSupport (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · let U:=⋃j∈(Finset.Icc i k:Set ℕ),tsupport (G j)
    have hU:IsCompact U:=(Finset.Icc i k).isCompact_biUnion (f:=fun j=>tsupport (G j)) (fun j _=>hG j)
    refine HasCompactSupport.of_support_subset_isCompact hU ?_
    intro x hx
    obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
    exact Set.mem_iUnion₂.mpr ⟨j,hj,subset_tsupport _ (by intro H;exact hx (he.trans H))⟩
  · have he:Finset.Icc i k=∅:=Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp [he]
    exact HasCompactSupport.zero

lemma blockIncrement_lipschitz (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hG:∀i,LipschitzWith KG (G i)) (hH:∀i,LipschitzWith KH (H i)) (i k:ℕ):
    ∃K:ℝ≥0,LipschitzWith K (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · exact ⟨KG+KH,(blockMaximum_lipschitz G hG i k).sub (hH i)⟩
  · exact ⟨KG+KG,(blockMaximum_lipschitz G hG i k).sub (blockMaximum_lipschitz G hG i (k-1))⟩

lemma blockIncrement_compact (G H:ℕ→X d→ℝ)
    (hG:∀i,HasCompactSupport (G i)) (hH:∀i,HasCompactSupport (H i)) (i k:ℕ):
    HasCompactSupport (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · have he : (fun x => blockMaximum G i k x-H i x) = blockMaximum G i k + -(H i) := by
      funext x; simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
    rw [he]
    exact (blockMaximum_compact G hG i k).add (hH i).neg
  · have he : (fun x => blockMaximum G i k x-blockMaximum G i (k-1) x) = blockMaximum G i k + -(blockMaximum G i (k-1)) := by
      funext x; simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
    rw [he]
    exact (blockMaximum_compact G hG i k).add (blockMaximum_compact G hG i (k-1)).neg

lemma blockMaximum_succ (G:ℕ→X d→ℝ) {i k:ℕ} (hik:i ≤ k) (x:X d):
    blockMaximum G i (k+1) x=max (blockMaximum G i k x) (G (k+1) x):=by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (by omega:i ≤ k+1)) G x
    change blockMaximum G i (k+1) x=G j x at he
    rw [he]
    have hj':=(Finset.mem_Icc.mp hj)
    by_cases h:j ≤ k
    · exact (blockMaximum_ge G hj'.1 h x).trans (le_max_left _ _)
    · have he:j=k+1:=by omega
      rw [he];exact le_max_right _ _
  · apply max_le
    · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
      change blockMaximum G i k x=G j x at he
      rw [he]
      exact blockMaximum_ge G (Finset.mem_Icc.mp hj).1 (by have H:=(Finset.mem_Icc.mp hj).2;omega) x
    · exact blockMaximum_ge G (by omega) le_rfl x

/-- Exact shared-radius receiver for actual increments, conditional only
on the literal common reference values W and their oscillation envelope. -/
theorem blockIncrement_abs_bound (G H W:ℕ→X d→ℝ) (v:ℕ→X d→ℝ)
    (hprev:∀k>0,∀x,W k x ≤ G (k-1) x) (hcur:∀k x,W k x ≤ G k x)
    (hGH:∀k x,|G k x-H k x| ≤ v k x)
    (hGW:∀k x,|G k x-W k x| ≤ v k x)
    {i k:ℕ} (hik:i ≤ k) (x:X d):|blockIncrement G H i k x| ≤ v k x:=by
  unfold blockIncrement
  by_cases he:k=i
  · rw [if_pos he,he,blockMaximum_self]
    exact hGH _ _
  · rw [if_neg he]
    have hlt:i ≤ k-1:=by omega
    have hk:0 < k:=by omega
    have H:=blockMaximum_succ G hlt x
    rw [show k-1+1=k by omega] at H
    rw [H]
    have H1:=max_increment_shared ((hprev k hk x).trans (blockMaximum_ge G hlt le_rfl x))
      (hcur k x) ((le_abs_self _).trans (hGW k x))
    rw [abs_of_nonneg H1.1]
    exact H1.2

end
end R17

end

/-! ## R17.HistoryAssemblyPointwise -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def spatialRunMass (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):ℝ:=
  runMass N (fun l a b=>P l a b x) u k i n

lemma spatialRunMass_bounds (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):0 ≤ spatialRunMass N P u k i n x ∧ spatialRunMass N P u k i n x ≤ 1:=by
  exact actualMarginal_bounds _ u hu hum (fun l=>runStartRow_stochastic (timeTag N l) (hP l x)) (k+1) (i,n)

lemma spatialRunMass_future_zero (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) {k:ℕ} (hk:k ≤ N) {i:Fin (N+1)} (hi:k < i.val) (n:I):
    spatialRunMass N P u k i n=0:=by
  funext x
  exact runMass_future_zero N _ u hu0 k hk i hi n

lemma spatialRunMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (spatialRunMass N P u k i n):=runMass_lipschitz N P u hu hum hP hLip k i n

def runStartRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=∑n,spatialRunMass N P u k (timeTag N k) n x

def runLabelRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (n:I) (x:X d):ℝ:=∑i:Fin (N+1),spatialRunMass N P u k i n x

def runDerivativeRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=
  ∑i:Fin (N+1),∑n:I,‖fderiv ℝ (spatialRunMass N P u k i n) x‖

/-- Rearrange the actual running-increment sums from start-major to
time-major order, using the exact future-zero property of the true
Markov law. This equality applies to arbitrary signed rewards. -/
lemma runMass_reward_reorder (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) (reward:ℕ→Fin (N+1)→I→ℝ):
    (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,runMass N P u k i n*reward k i n:=by
  have H:∀i:Fin (N+1),∀n:I,
      (∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),runMass N P u k i n*reward k i n:=by
    intro i n
    apply sum_subset (by intro k hk;exact mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    intro k hk hnot
    have hi:k < i.val:=by
      have H1:=mem_range.mp hk
      rw [Finset.mem_Icc,not_and_or] at hnot
      omega
    rw [runMass_future_zero N P u hu0 k (by have H:=mem_range.mp hk;omega) i hi n,zero_mul]
  simp_rw [H]
  rw [sum_comm]
  calc
    _=∑n:I,∑k∈range (N+1),∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by
      apply sum_congr rfl;intro n _;rw [sum_comm]
    _=∑k∈range (N+1),∑n:I,∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by rw [sum_comm]
    _=_:=by apply sum_congr rfl;intro k _;rw [sum_comm]

/-- Literal finite signed-history inequality, in time-major order.
The baseline has the true start rate, and the cone error has the true
post-transition label marginal. -/
theorem fullMaximum_history_timeMajor (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0 ≤ u a) (hu0:∀a,0 < a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (G H:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1) {x:X d}
    (hg:∀k,DifferentiableAt ℝ (G k) x) (hh:∀k,DifferentiableAt ℝ (H k) x)
    (hq:∀i k,DifferentiableAt ℝ (blockMaximum G i k) x)
    {γ:ℝ} (hγ:0 ≤ γ):
    γ*‖gradient (blockMaximum G 0 N) x‖ ≤ (∑k∈range (N+1),runStartRate N P u k x*‖gradient (H k) x‖)+
      (∑k∈range (N+1),∑i:Fin (N+1),∑n:I,spatialRunMass N P u k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n))+
      (1+γ)*(∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ):=by
  let b:=fun k i n=>spatialRunMass N P u k i n x
  let p:=fun k=>gradient (G k) x
  let h:=fun k=>gradient (H k) x
  let q:=fun i k=>gradient (blockMaximum G i k) x
  have hSource:=fullMaximum_signed_history N (fun l a b=>P l a b x) u hu hu0 hum (fun l=>hP l x)
    G lab hlab p q h (fun k _=>(hg k).hasGradientAt) (fun i k _ _=>(hq i k).hasGradientAt) hγ
  have HB:∀i:Fin (N+1),∀n,0 ≤ b i.val i n:=fun i n=> (spatialRunMass_bounds N P u hu hum hP i.val i n x).1
  have hbase:(∑i:Fin (N+1),∑n:I,b i.val i n*@inner ℝ _ _ (lab n) (h i.val)) ≤ ∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
    calc
      _≤∑i:Fin (N+1),∑n:I,b i.val i n*‖h i.val‖:=by
        apply sum_le_sum;intro i _
        apply sum_le_sum;intro n _
        apply mul_le_mul_of_nonneg_left _ (HB i n)
        have HH:=real_inner_le_norm (lab n) (h i.val)
        simpa [hlab n] using HH
      _=∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
        rw [←Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl;intro i _
        have he:timeTag N i.val=i:=Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
        unfold runStartRate
        rw [he,sum_mul]
  have hinc:∀(i:Fin (N+1)) (k:ℕ) (n:I),i.val ≤ k→
      @inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k)=fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    intro i k n hik
    have HH:=blockIncrement_hasGradient G H q h (fun i k _=>(hq i k).hasGradientAt) (fun k=>(hh k).hasGradientAt) hik
    rw [←HH.gradient,←gradient_directional_inner]
    rfl
  have hincsum:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k))=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    calc
      _=∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro n _
        apply sum_congr rfl;intro k hk
        rw [hinc i k n (Finset.mem_Icc.mp hk).1]
      _=_:=runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 _
  have herr:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*reverseConeError (lab n) (p k) γ)=
      ∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (p k) γ:=by
    change (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N (fun l a b=>P l a b x) u k i n*reverseConeError (lab n) (p k) γ)=_
    rw [runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 (fun k _ n=>reverseConeError (lab n) (p k) γ)]
    apply sum_congr rfl;intro k _
    rw [sum_comm]
    simp_rw [←sum_mul]
    rfl
  change γ*‖q 0 N‖ ≤ ∑i:Fin (N+1),∑n:I,(b i.val i n*@inner ℝ _ _ (lab n) (h i.val)+
    (∑l∈Finset.Icc i.val N,b l i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val l))+
    (1+γ)*∑l∈Finset.Icc i.val N,b l i n*reverseConeError (lab n) (p l) γ) at hSource
  simp_rw [sum_add_distrib,←mul_sum] at hSource
  rw [hincsum,herr] at hSource
  exact hSource.trans (add_le_add_left (add_le_add_left hbase _) _)

end
end R17

end

/-! ## R17.HistoryIBPReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

lemma lipschitz_compact_derivative_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
  exact integrable_of_compact_support_bounded
    (measurable_fderiv ℝ f).norm.aestronglyMeasurable
    (hS.fderiv (𝕜:=ℝ)).norm K.coe_nonneg
    (fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hf (x₀:=x))

lemma lipschitz_compact_gradient_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖gradient f x‖) volume:=by
  simp_rw [gradient_norm_eq]
  exact lipschitz_compact_derivative_norm_integrable hf hS

lemma lipschitz_compact_direction_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d):
    Integrable (fun x=>fderiv ℝ f x w) volume:=
  integrable_of_compact_support_bounded (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
    (hS.fderiv_apply (𝕜:=ℝ) w) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hf w)

lemma lipschitz_compact_cone_error_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d) (γ:ℝ):
    Integrable (fun x=>reverseConeError w (gradient f x) γ) volume:=by
  have hm:Measurable (gradient f):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hmE:Measurable (fun x=>reverseConeError w (gradient f x) γ):=by
    unfold reverseConeError
    exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const
  apply (lipschitz_compact_gradient_norm_integrable hf hS).mono' hmE.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  unfold reverseConeError
  split_ifs <;> simp

/-- Genuine IBP with actual compact Lipschitz scalar increment and
actual bounded Lipschitz probability weight. A nonnegative integrable
oscillation envelope contributes its literal product with the operator
norm of the derivative of the weight. -/
theorem lipschitz_increment_IBP_bound {b Z v:X d→ℝ} {Kb KZ:ℝ≥0}
    (hb:LipschitzWith Kb b) (hZ:LipschitzWith KZ Z) (hbB:∀x,‖b x‖ ≤ (1:ℝ))
    (hS:HasCompactSupport Z) (hv:Integrable v volume) (hv0:∀x,0 ≤ v x)
    (hZv:∀x,|Z x| ≤ v x) {n:X d} (hn:‖n‖=1):
    Integrable (fun x=>b x*fderiv ℝ Z x n) volume ∧
    Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume ∧
    (∫x,b x*fderiv ℝ Z x n ∂volume) ≤ ∫x,v x*‖fderiv ℝ b x‖ ∂volume:=by
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuous hZ.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  have hM':∀x,‖Z x‖ ≤ M':=fun x=>(hM x).trans (le_max_left _ _)
  have hI1:Integrable (fun x=>b x*fderiv ℝ Z x n) volume:=
    (lipschitz_compact_direction_integrable hZ hS n).bdd_mul (c:=1) hb.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hbB))
  have hI2:Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume:=by
    have H:=hv.bdd_mul (c:=(Kb:ℝ)) (measurable_fderiv ℝ b).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hb (x₀:=x)))
    simpa only [mul_comm] using H
  refine ⟨hI1,hI2,?_⟩
  rw [lipschitz_product_IBP (F:=1) (G:=M') hb hZ (fun x=>by simpa using hbB x) hM' hS n,←integral_neg]
  have hI3:Integrable (fun x=>-(Z x*fderiv ℝ b x n)) volume:=by
    have hI:Integrable Z volume:=hZ.continuous.integrable_of_hasCompactSupport hS
    have H:=hI.bdd_mul (c:=(Kb:ℝ)*‖n‖) (measurable_fderiv_apply_const ℝ b n).aestronglyMeasurable
      (Filter.Eventually.of_forall (directional_derivative_norm_bound hb n))
    apply H.neg.congr
    exact Eventually.of_forall fun x=>by simp only [Pi.neg_apply,mul_comm]
  apply integral_mono hI3 hI2
  intro x
  have H:|fderiv ℝ b x n| ≤ ‖fderiv ℝ b x‖:=by
    rw [←Real.norm_eq_abs]
    simpa [hn] using (fderiv ℝ b x).le_opNorm n
  calc
    _ ≤ |Z x*fderiv ℝ b x n|:=neg_le_abs _
    _=|Z x| * |fderiv ℝ b x n|:=abs_mul _ _
    _ ≤ _:=mul_le_mul (hZv x) H (abs_nonneg _) (hv0 x)

end
end R17

end

/-! ## R17.BVCompactSmoothApprox -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A true nonnegative global BV datum's standard Euclidean mollification
is globally integrable, stays nonnegative, and has total first-order
smooth energy no larger than the actual input variation. -/
theorem actual_mollification_energy_and_integrable {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)(n:ℕ):
    let f:=R136.mollification u n
    ContDiff ℝ 1 f ∧ Integrable f volume ∧ (∀x,0≤ f x) ∧
      Integrable (fun x=>‖fderiv ℝ f x‖) volume ∧
      (∫ x,‖fderiv ℝ f x‖ ∂volume)≤(G.mass univ).toReal:=by
  let f:=R136.mollification u n
  let φ:=R136.shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkc:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hfi:Integrable f volume:=hu.integrable_convolution (lsmul ℝ ℝ) hkI
  have hfs:ContDiff ℝ 1 f:=
    φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable φ.contDiff_normed
  have hfN:∀ x,0≤ f x:=by
    intro x
    change 0≤(u ⋆[lsmul ℝ ℝ,volume] k) x
    rw [convolution_def]
    apply integral_nonneg
    intro y
    exact mul_nonneg (hN y) (φ.nonneg_normed (μ:=volume) _)
  have hE:=R136.mollification_total_energy hu.locallyIntegrable G n
  have hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
    refine ⟨(hfs.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))]
    exact hE.trans_lt G.finite
  refine ⟨hfs,hfi,hfN,hDf,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hDf (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))
  have h:=ENNReal.toReal_mono G.finite.ne (H.trans_le hE)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at h

/-- There is arbitrarily accurate L¹ mollification, using the proved
actual BV translation budget, not a smooth-density assumption. -/
theorem actual_mollification_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ n:ℕ,(∫x,|R136.mollification u n x-u x| ∂volume)<ε:=by
  have HT:Tendsto (fun n=> (R136.shrinkingBump d n).rOut*(G.mass univ).toReal)
      atTop (𝓝 0):=by simpa using (R136.shrinkingBump_radius_tends d).mul_const ((G.mass univ).toReal)
  obtain ⟨n,hn⟩:∃n:ℕ,(R136.shrinkingBump d n).rOut*(G.mass univ).toReal<ε:=
    (HT.eventually (Iio_mem_nhds hε)).exists
  have hF:Integrable (R136.mollification u n) volume:=(actual_mollification_energy_and_integrable hu hN G n).2.1
  have hI:Integrable (fun x=>|R136.mollification u n x-u x|) volume:=(hF.sub hu).abs
  have H:=R136.bv_mollification_L1_error hu.locallyIntegrable G n
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (R136.shrinkingBump d n).rOut_pos.le] at H
  exact ⟨n,((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (R136.shrinkingBump d n).rOut_pos.le ENNReal.toReal_nonneg)).mp H).trans_lt hn⟩

/-- True compact smooth cutoffs of a fixed smooth integrable function
converge in L¹, and their derivative error is an explicit inverse-radius
quantity. -/
theorem actual_cutoff_approx {f:X d→ℝ}(hf:Integrable f volume)(hfs:ContDiff ℝ 1 f)
    (hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume)
    {ε:ℝ}(hε:0<ε):
    ∃ h:X d→ℝ,ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      (∀x,0≤ f x→0≤ h x) ∧ (∫x,|h x-f x| ∂volume)<ε ∧
      (∫x,‖fderiv ℝ h x‖ ∂volume)≤(∫x,‖fderiv ℝ f x‖ ∂volume)+ε:=by
  let r:=fun n:ℕ=>(n:ℝ)+1
  have hr(n:ℕ):0< r n:=by unfold r;positivity
  let φ:=fun n=>R136.annularCutoff (0:X d) (r n) (r n)
  let p:=fun n x=>|(φ n x)*f x-f x|
  have hφS(n:ℕ):ContDiff ℝ 1 (φ n):=(R136.annularCutoff_smooth _ _ _).of_le (by norm_num)
  have hφK(n:ℕ):HasCompactSupport (φ n):=R136.annularCutoff_compact _ (hr n) (hr n)
  have hφ(n:ℕ)(x:X d):0≤φ n x∧φ n x≤1:=R136.annularCutoff_range _ _ _ _
  have hp(n:ℕ)(x:X d):‖p n x‖≤|f x|:=by
    change ‖|(φ n x)*f x-f x|‖≤|f x|
    rw [Real.norm_eq_abs,abs_abs,←sub_one_mul,abs_mul]
    have H:|φ n x-1|≤1:=abs_le.mpr ⟨by linarith [(hφ n x).1],by linarith [(hφ n x).2]⟩
    exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (one_mul _)
  have hMeas(n:ℕ):AEStronglyMeasurable (p n) volume:=
    ((hφS n).continuous.mul hfs.continuous |>.sub hfs.continuous).abs.aestronglyMeasurable
  have hPT:∀ᵐ x ∂(volume:Measure (X d)),Tendsto (fun n=>p n x) atTop (𝓝 0):=by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx:x∈closedBall (0:X d) (r n):=by
      rw [mem_closedBall,dist_zero_right]
      unfold r
      exact hN.le.trans (by exact_mod_cast (show N≤ n+1 by omega))
    simp only [p,φ,R136.annularCutoff_one _ (hr n) (hr n) hx,one_mul,sub_self,abs_zero]
  have hT:Tendsto (fun n=>∫x,p n x ∂volume) atTop (𝓝 0):=by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hMeas hf.abs
      (fun n=>Eventually.of_forall (hp n)) hPT
  have hCostT:Tendsto (fun n=>R136.annularCutoffC/r n*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>1/r n) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have H':Tendsto (fun n=>R136.annularCutoffC*(1/r n)*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
      simpa using (H.const_mul R136.annularCutoffC).mul_const (∫x,|f x| ∂volume)
    apply H'.congr
    intro n
    ring
  obtain ⟨n,hn1,hn2⟩:=((hT.eventually (Iio_mem_nhds hε)).and
    (hCostT.eventually (Iio_mem_nhds hε))).exists
  let h:=fun x=>φ n x*f x
  have hS:ContDiff ℝ 1 h:=(hφS n).mul hfs
  have hK:HasCompactSupport h:=(hφK n).mul_right
  refine ⟨h,hS,hK,fun x hfx=>mul_nonneg (hφ n x).1 hfx,hn1,?_⟩
  have hDf':Integrable (fun x=>‖fderiv ℝ h x‖) volume:=
    lipschitz_compact_derivative_norm_integrable
      (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport hK hS (by norm_num))) hK
  have hBound(x:X d):‖fderiv ℝ h x‖≤‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x|:=by
    have hP:‖fderiv ℝ (φ n) x‖≤ R136.annularCutoffC/r n:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg R136.annularCutoffC_pos.le (hr n).le)
      intro v
      rw [Real.norm_eq_abs,mul_comm]
      simpa only [φ,mul_comm] using R136.annularCutoff_deriv_bound (0:X d) (hr n) (hr n) x v
    unfold h
    rw [fderiv_fun_mul ((hφS n).differentiable (by norm_num) x) (hfs.differentiable (by norm_num) x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
    have H:=mul_le_mul_of_nonneg_right (hφ n x).2 (norm_nonneg (fderiv ℝ f x))
    have H':=mul_le_mul_of_nonneg_left hP (abs_nonneg (f x))
    nlinarith
  calc
    _≤∫x,‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x| ∂volume:=
      integral_mono hDf' (hDf.add (hf.abs.const_mul _)) hBound
    _=(∫x,‖fderiv ℝ f x‖ ∂volume)+(R136.annularCutoffC/r n)*(∫x,|f x| ∂volume):=by
      rw [integral_add hDf (hf.abs.const_mul _),integral_const_mul]
    _≤_:=add_le_add_right hn2.le _

/-- Actual smooth compact nonnegative approximants with arbitrarily
small L¹ error and variation energy slack. Exact unit leading factor from
the mollification mass identity. -/
theorem actual_BV_smooth_compact_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ f:X d→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀x,0≤ f x) ∧
      (∫x,|f x-u x| ∂volume)<ε ∧
      (∫x,‖gradient f x‖ ∂volume)≤(G.mass univ).toReal+ε:=by
  obtain ⟨n,hn⟩:=actual_mollification_approx hu hN G (show 0<ε/2 by positivity)
  let m:=R136.mollification u n
  obtain ⟨hms,hmi,hmN,hmD,hmE⟩:=actual_mollification_energy_and_integrable hu hN G n
  obtain ⟨f,hfs,hfK,hfN,hfE,hfD⟩:=actual_cutoff_approx hmi hms hmD (show 0<ε/2 by positivity)
  have hfi:Integrable f volume:=hfs.continuous.integrable_of_hasCompactSupport hfK
  refine ⟨f,hfs,hfK,fun x=>hfN x (hmN x),?_,?_⟩
  · refine (integral_mono ((hfi.sub hu).abs) (((hfi.sub hmi).abs).add ((hmi.sub hu).abs)) ?_).trans_lt ?_
    · intro x
      have H:=abs_add_le (f x-m x) (m x-u x)
      simpa only [sub_add_sub_cancel,Pi.sub_apply,Pi.add_apply] using H
    · have H:=integral_add ((hfi.sub hmi).abs) ((hmi.sub hu).abs)
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)=(∫x,|f x-m x| ∂volume)+(∫x,|m x-u x| ∂volume) at H
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)<ε
      rw [H]
      linarith
  · simp_rw [gradient_norm_eq]
    linarith

end
end R17

end
