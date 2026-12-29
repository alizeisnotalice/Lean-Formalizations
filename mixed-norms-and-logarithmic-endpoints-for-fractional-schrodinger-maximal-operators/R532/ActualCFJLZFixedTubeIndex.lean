module
public import R532.ActualCFJLZLowDimNumeric

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

abbrev FixedTubeIndex:=ℕ×ℤ

def fixedTubeMass (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(t:FixedTubeIndex):ℝ:=
  if t.1∈T.freqKeys then cfjlzTubeMass T h W t.1 t.2 else 0

def fixedTubeIntercept (W:ℝ)(t:FixedTubeIndex):ℝ:=(t.2:ℝ)*W

theorem fixedTubeMass_nonneg (T:BetaFrequencyTree)(h:ℝ→ℂ)(W:ℝ)(t:FixedTubeIndex):
    0≤fixedTubeMass T h W t:=by unfold fixedTubeMass;split_ifs;exact cfjlzTubeMass_nonneg _ _ _ _ _;exact le_rfl

def fixedTubeEmbedding (T:BetaFrequencyTree):SelectionTubeIndex T↪FixedTubeIndex:=
  ⟨fun t=>(t.1.val,t.2),fun t u h=>Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun t:FixedTubeIndex=>t.2) h)⟩

theorem fixedTubeMass_budget (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume){W:ℝ}(hW:0<W):
    Summable (fixedTubeMass T h W)∧(∑'t,fixedTubeMass T h W t)≤(1/4)*(∫ξ,‖h ξ‖^2):=by
  have hBudget:=selectionTube_mass_budget T h hh hLp W hW
  let f:=fixedTubeEmbedding T
  have hEq:fixedTubeMass T h W ∘ f=selectionTubeMass T h W:=by
    funext t
    change (if t.1.val∈T.freqKeys then cfjlzTubeMass T h W t.1.val t.2 else 0)=cfjlzTubeMass T h W t.1.val t.2
    rw [if_pos t.1.property]
  have hZero:∀t∉Set.range f,fixedTubeMass T h W t=0:=by
    intro t ht
    have hn:t.1∉T.freqKeys:=fun H=>ht ⟨(⟨t.1,H⟩,t.2),rfl⟩
    simp [fixedTubeMass,hn]
  have hS:HasSum (fixedTubeMass T h W) (∑'t,selectionTubeMass T h W t):=
    (f.injective.hasSum_iff hZero).mp (by rw [hEq];exact hBudget.2.1.hasSum)
  exact ⟨hS.summable,hS.tsum_eq.trans_le hBudget.2.2⟩

theorem fixedTube_separated {W:ℝ}(hW:0<W):
    ∀t u:FixedTubeIndex,t.1=u.1→t≠u→W≤|fixedTubeIntercept W t-fixedTubeIntercept W u|:=by
  intro t u hKey hNe
  have hL:t.2≠u.2:=fun h=>hNe (Prod.ext hKey h)
  have hD:1≤|(t.2:ℝ)-(u.2:ℝ)|:=by
    rcases lt_or_gt_of_ne hL with H|H
    · have H':(t.2:ℝ)+1≤u.2:=by exact_mod_cast (show t.2+1≤u.2 by omega)
      rw [abs_of_nonpos (by linarith)];linarith
    · have H':(u.2:ℝ)+1≤t.2:=by exact_mod_cast (show u.2+1≤t.2 by omega)
      rw [abs_of_nonneg (by linarith)];linarith
  unfold fixedTubeIntercept
  rw [show (t.2:ℝ)*W-(u.2:ℝ)*W=((t.2:ℝ)-(u.2:ℝ))*W by ring,abs_mul,abs_of_pos hW]
  simpa using mul_le_mul_of_nonneg_right hD hW.le

theorem fixedTube_candidate_enlarge (T:BetaFrequencyTree)(h:ℝ→ℂ){W:ℝ}(hW:0<W)(i:ℕ)(x R R':ℝ)
    (hR:0≤R)(hRR:R≤R'):
    (∑t∈tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i x R hR,selectionTubeMass T h W t)≤
      ∑t∈tubeCandidateList (α:=FixedTubeIndex) Prod.fst (fixedTubeIntercept W) hW (fixedTube_separated hW) i x R' (hR.trans hRR),fixedTubeMass T h W t:=by
  let F:=tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i x R hR
  let G:=tubeCandidateList (α:=FixedTubeIndex) Prod.fst (fixedTubeIntercept W) hW (fixedTube_separated hW) i x R' (hR.trans hRR)
  let f:=fixedTubeEmbedding T
  have hsub:F.map f⊆G:=by
    intro t ht
    obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ht
    have hU:selectionTubeKey u=i∧|x-selectionTubeIntercept W u|≤R:=(tubeCandidateList_mem _ _ _ _ _ _ _ _ _).mp hu
    unfold G
    rw [tubeCandidateList_mem]
    exact ⟨hU.1,hU.2.trans hRR⟩
  have he:(∑t∈F.map f,fixedTubeMass T h W t)=∑t∈F,selectionTubeMass T h W t:=by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro t ht
    change (if t.1.val∈T.freqKeys then cfjlzTubeMass T h W t.1.val t.2 else 0)=cfjlzTubeMass T h W t.1.val t.2
    rw [if_pos t.1.property]
  rw [←he]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>fixedTubeMass_nonneg _ _ _ _)

end R532.CFJLZSelection
