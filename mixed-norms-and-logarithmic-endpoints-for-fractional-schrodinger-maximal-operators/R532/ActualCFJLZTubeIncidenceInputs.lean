module
public import R532.ActualCFJLZDiscardedTailSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

abbrev SelectionTubeIndex (T:BetaFrequencyTree):Type:=↥T.freqKeys×ℤ

def selectionTubeKey {T:BetaFrequencyTree}(t:SelectionTubeIndex T):ℕ:=t.1.val

def selectionTubeIntercept {T:BetaFrequencyTree}(W:ℝ)(t:SelectionTubeIndex T):ℝ:=(t.2:ℝ)*W

def selectionTubeMass (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(t:SelectionTubeIndex T):ℝ:=
  cfjlzTubeMass T h W t.1.val t.2

theorem selectionTube_separated {T:BetaFrequencyTree}{W:ℝ}(hW:0<W):
    ∀t u:SelectionTubeIndex T,selectionTubeKey t=selectionTubeKey u→t≠u→
      W≤|selectionTubeIntercept W t-selectionTubeIntercept W u|:=by
  intro t u hKey hNe
  have hL:t.2≠u.2:=fun h=>hNe (Prod.ext (Subtype.ext hKey) h)
  have hD:1≤|(t.2:ℝ)-(u.2:ℝ)|:=by
    rcases lt_or_gt_of_ne hL with H|H
    · have H':(t.2:ℝ)+1≤u.2:=by exact_mod_cast (show t.2+1≤u.2 by omega)
      rw [abs_of_nonpos (by linarith)];linarith
    · have H':(u.2:ℝ)+1≤t.2:=by exact_mod_cast (show u.2+1≤t.2 by omega)
      rw [abs_of_nonneg (by linarith)];linarith
  unfold selectionTubeIntercept
  rw [show (t.2:ℝ)*W-(u.2:ℝ)*W=((t.2:ℝ)-(u.2:ℝ))*W by ring,abs_mul,abs_of_pos hW]
  simpa using mul_le_mul_of_nonneg_right hD hW.le

theorem selectionTube_mass_budget (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    (W:ℝ)(hW:0<W):
    (∀t,0≤selectionTubeMass T h W t)∧Summable (selectionTubeMass T h W)∧
      (∑'t,selectionTubeMass T h W t)≤(1/4)*(∫ξ,‖h ξ‖^2):=by
  have hp:∀t,0≤selectionTubeMass T h W t:=fun t=>cfjlzTubeMass_nonneg T h W t.1.val t.2
  have hs:Summable (selectionTubeMass T h W):=(summable_prod_of_nonneg hp).mpr
    ⟨fun i=>(cfjlzTubeMass_hasSum T h hh hLp W hW i.val).summable,
      (hasSum_fintype _).summable⟩
  refine ⟨hp,hs,?_⟩
  rw [hs.tsum_prod,tsum_fintype]
  change (∑i:↥T.freqKeys,∑'l:ℤ,cfjlzTubeMass T h W i.val l)≤_
  have H:(∑i:↥T.freqKeys,∑'l:ℤ,cfjlzTubeMass T h W i.val l)=∑i∈T.freqKeys,∑'l:ℤ,cfjlzTubeMass T h W i l:=by
    apply Finset.sum_bij (fun i _=>i.val)
    · exact fun i _=>i.property
    · exact fun i _ j _ h=>Subtype.ext h
    · exact fun i hi=>⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
    · intros;rfl
  rw [H]
  exact cfjlzTube_total_mass T h hh hLp W hW

theorem selectionTube_retained_dominance (o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)
    {W V ω:ℝ}(hW:0<W)(hω:0≤ω)(φ:ℝ→ℝ)(i:ℕ)(hi:i∈T.freqKeys)
    (hv:|deriv φ (T.freq i)|≤V)(z:Plane):
    cfjlzRetainedMass o T h W V ω φ i z≤
      ∑t∈tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i
        (z.1-z.2*(-deriv φ (T.freq i))) (3*(1+V)*T.H^ω*W)
        (by positivity [T.H_pos,show 0≤V from (abs_nonneg _).trans hv]),selectionTubeMass T h W t:=by
  let F:=cfjlzRetainedAt o T W V ω φ i z
  let f:ℤ↪SelectionTubeIndex T:=⟨fun l=>(⟨i,hi⟩,l),fun a b H=>congrArg Prod.snd H⟩
  let G:=tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i
    (z.1-z.2*(-deriv φ (T.freq i))) (3*(1+V)*T.H^ω*W)
    (by positivity [T.H_pos,show 0≤V from (abs_nonneg _).trans hv])
  have hsub:F.map f⊆G:=by
    intro t ht
    obtain ⟨l,hl,rfl⟩:=Finset.mem_map.mp ht
    unfold G
    rw [tubeCandidateList_mem]
    refine ⟨rfl,?_⟩
    have H:=cfjlzRetainedAt_near o T hW hω φ i hv z l hl
    unfold cfjlzTubeRelDistance at H
    have HH:|z.1+z.2*deriv φ (T.freq i)-(l:ℝ)*W|≤3*(1+V)*T.H^ω*W:=(div_le_iff₀ hW).mp H
    convert HH using 1
    unfold selectionTubeIntercept f
    change |z.1-z.2*(-deriv φ (T.freq i))-(l:ℝ)*W|= _
    congr 1
    ring
  change (∑l∈F,cfjlzTubeMass T h W i l)≤∑t∈G,selectionTubeMass T h W t
  have he:∑l∈F,cfjlzTubeMass T h W i l=∑t∈F.map f,selectionTubeMass T h W t:=by rw [Finset.sum_map];rfl
  rw [he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>cfjlzTubeMass_nonneg T h W t.1.val t.2)

def cfjlzWeightedMass (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(φ:ℝ→ℝ)(N:ℕ)(i:ℕ)(z:Plane):ℝ:=
  ∑'l:ℤ,cfjlzTubeMass T h W i l*cfjlzTubeWeight W (deriv φ (T.freq i)) N l z

theorem cfjlzTubeWeight_le_one {W v:ℝ}(hW:0<W)(N:ℕ)(l:ℤ)(z:Plane):
    cfjlzTubeWeight W v N l z≤1:=by
  unfold cfjlzTubeWeight
  have hr:0≤cfjlzTubeRelDistance W v l z:=by unfold cfjlzTubeRelDistance;positivity
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))

theorem cfjlzWeightedMass_summable (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    {W:ℝ}(hW:0<W)(φ:ℝ→ℝ)(N:ℕ)(i:ℕ)(z:Plane):
    Summable (fun l:ℤ=>cfjlzTubeMass T h W i l*cfjlzTubeWeight W (deriv φ (T.freq i)) N l z):=by
  apply (cfjlzTubeMass_hasSum T h hh hLp W hW i).summable.of_nonneg_of_le
  · intro l
    exact mul_nonneg (cfjlzTubeMass_nonneg _ _ _ _ _) (cfjlzTubeWeight_nonneg hW _ _ _)
  · intro l
    simpa using mul_le_mul_of_nonneg_left (cfjlzTubeWeight_le_one hW N l z (v:=deriv φ (T.freq i))) (cfjlzTubeMass_nonneg T h W i l)

theorem cfjlzWeightedMass_measurable (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(φ:ℝ→ℝ)(N:ℕ)(i:ℕ):
    Measurable (cfjlzWeightedMass T h W φ N i):=by
  unfold cfjlzWeightedMass
  apply Measurable.tsum
  intro l
  unfold cfjlzTubeWeight cfjlzTubeRelDistance
  fun_prop

theorem cfjlzWeightedMass_nonneg (T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)(φ:ℝ→ℝ)(N:ℕ)(i:ℕ)(z:Plane):
    0≤cfjlzWeightedMass T h W φ N i z:=tsum_nonneg (fun l=>mul_nonneg (cfjlzTubeMass_nonneg _ _ _ _ _) (cfjlzTubeWeight_nonneg hW _ _ _))

end R532.CFJLZSelection
