module
public import R529.GridStep

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {n:ℕ}

def expandingCorner (n k:ℕ):Coord n:=fun _=>-(k+1:ℝ)
def expandingSide (k:ℕ):ℝ:=2*(k+1)
def expandingCube (n k:ℕ):Set (Coord n):=cubeRect (expandingCorner n k) (expandingSide k)

lemma expandingCube_mem (x:Coord n)(k:ℕ):
    x∈expandingCube n k ↔ ∀i:Fin n,-(k+1:ℝ)<x i∧x i≤k+1:=by
  constructor <;> intro h
  · intro i
    have H:=h i (Set.mem_univ _)
    dsimp [expandingCorner,expandingSide] at H
    exact ⟨H.1,by linarith [H.2]⟩
  · intro i hi
    have H:=h i
    change -(k+1:ℝ)<x i ∧ x i≤-(k+1:ℝ)+2*(k+1)
    exact ⟨H.1,by linarith [H.2]⟩

lemma expandingCube_mono (n:ℕ):Monotone (expandingCube n):=by
  intro k l h x hx
  have hk:(k:ℝ)≤l:=by exact_mod_cast h
  rw [expandingCube_mem] at hx ⊢
  intro i
  exact ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩

lemma expandingCube_cover (n:ℕ):(⋃k,expandingCube n k)=Set.univ:=by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
  refine mem_iUnion.mpr ⟨k,(expandingCube_mem x k).mpr ?_⟩
  intro i
  have H:=norm_le_pi_norm x i
  rw [Real.norm_eq_abs] at H
  have H':=abs_le.mp H
  exact ⟨by linarith [H'.1],by linarith [H'.2]⟩

lemma expandingCube_tail {r:Coord n→ℝ}(hr:Integrable r volume){ε:ℝ}(hε:0<ε):
    ∃k, (∫x in (expandingCube n k)ᶜ, |r x|)≤ε:=by
  have h:=tendsto_setIntegral_of_monotone (μ:=volume) (f:=fun x=>|r x|)
    (fun k=>cubeRect_measurable _ _) (expandingCube_mono n) hr.abs.integrableOn
  change Tendsto (fun k=>∫x in expandingCube n k,|r x|) atTop (𝓝 (∫x in ⋃k,expandingCube n k,|r x|)) at h
  rw [expandingCube_cover n,setIntegral_univ] at h
  obtain ⟨k,hk⟩:=eventually_atTop.mp (h.eventually (Ioi_mem_nhds (show (∫x,|r x|)-ε < (∫x,|r x|) by linarith)))
  refine ⟨k,?_⟩
  rw [setIntegral_compl (show MeasurableSet (expandingCube n k) from cubeRect_measurable _ _) hr.abs]
  have H:=hk k le_rfl
  exact le_of_lt (by linarith [show (∫x,|r x|)-ε < (∫x in expandingCube n k,|r x|) from H])

lemma gridStep_continuous_integral_error (a:Coord n){s:ℝ}(hs:0<s){g:Coord n→ℝ}(hg:Continuous g){ε:ℝ}(hε:0<ε):
    ∃N₀:ℕ,∀N≥N₀,(∫x in cubeRect a s,|gridStep a s g N x-g x|)≤ε:=by
  let δ:=ε/(s^n)
  have hδ:0<δ:=by dsimp [δ];positivity
  obtain ⟨N₀,hN₀⟩:=gridMean_continuous_error a hs hg hδ
  refine ⟨N₀,fun N hN=>?_⟩
  have hI:=((gridStep_integrable a hs g N).integrableOn.sub (cubeRect_integrable hg a s)).abs
  have hV:(volume:Measure (Coord n)) (cubeRect a s)≠∞:=by rw [cubeRect_volume a hs.le];exact ENNReal.ofReal_ne_top
  calc
    _≤∫_x in cubeRect a s,δ:=setIntegral_mono_on hI (integrableOn_const hV) (cubeRect_measurable a s) (hN₀ N hN)
    _=_:=by rw [integral_const,measureReal_def,Measure.restrict_apply_univ,cubeRect_volume a hs.le,
      ENNReal.toReal_ofReal (pow_nonneg hs.le n),smul_eq_mul];dsimp [δ];field_simp [hs.ne']

/-- The expanding-box grid conditional averages approximate any actual L¹
density. True bounded-continuous density and cell mean contraction. -/
theorem actual_grid_L1_approximation {r:Coord n→ℝ}(hr:Integrable r volume){ε:ℝ}(hε:0<ε):
    ∃k N:ℕ, (∫x,|r x-gridStep (expandingCorner n k) (expandingSide k) r N x|)≤ε:=by
  obtain ⟨k,hk⟩:=expandingCube_tail hr (show 0<ε/4 by linarith)
  obtain ⟨g,hg,hgI⟩:=hr.exists_boundedContinuous_integral_sub_le (show 0<ε/8 by linarith)
  let a:=expandingCorner n k
  let s:=expandingSide k
  have hs:0<s:=by dsimp [s,expandingSide];positivity
  obtain ⟨N,hN⟩:=gridStep_continuous_integral_error a hs g.continuous (show 0<ε/4 by linarith)
  refine ⟨k,N,?_⟩
  let P:=gridStep a s r N
  let Q:=gridStep a s g N
  have hInt:Integrable (fun x=>|r x-P x|) volume:=(hr.sub (gridStep_integrable a hs r N)).abs
  have hcut:(∫x in cubeRect a s,|r x-g x|)≤ε/8:=by
    calc
      _≤∫x,|r x-g x|:=setIntegral_le_integral ((hr.sub hgI).abs) (Eventually.of_forall fun _=>abs_nonneg _)
      _≤_:=by simpa only [Real.norm_eq_abs] using hg
  have hPQ:=gridStep_L1_contract a hs hr.integrableOn hgI.integrableOn N
  have hQ:=hN N le_rfl
  change (∫x in cubeRect a s,|P x-Q x|)≤∫x in cubeRect a s,|r x-g x| at hPQ
  change (∫x in cubeRect a s,|Q x-g x|)≤ε/4 at hQ
  have h1:IntegrableOn (fun x=>|r x-g x|) (cubeRect a s) volume:=(hr.sub hgI).abs.integrableOn
  have h2:IntegrableOn (fun x=>|g x-Q x|) (cubeRect a s) volume:=(hgI.sub (gridStep_integrable a hs g N)).abs.integrableOn
  have h3:IntegrableOn (fun x=>|Q x-P x|) (cubeRect a s) volume:=((gridStep_integrable a hs g N).sub (gridStep_integrable a hs r N)).abs.integrableOn
  have hsum:IntegrableOn (fun x=>|r x-g x|+|g x-Q x|) (cubeRect a s) volume:=h1.add h2
  have htot:IntegrableOn (fun x=>|r x-g x|+|g x-Q x|+|Q x-P x|) (cubeRect a s) volume:=hsum.add h3
  have hinside:(∫x in cubeRect a s,|r x-P x|)≤ε/2:=by
    calc
      _≤∫x in cubeRect a s,(|r x-g x|+|g x-Q x|)+|Q x-P x|:=by
        apply integral_mono hInt.integrableOn htot
        intro x
        exact (abs_sub_le (r x) (g x) (P x)).trans (by linarith [abs_sub_le (g x) (Q x) (P x)])
      _≤_:=by
        rw [integral_add hsum h3,integral_add h1 h2]
        rw [show (fun x=>|g x-Q x|)=(fun x=>|Q x-g x|) from funext (fun x=>abs_sub_comm _ _),
          show (fun x=>|Q x-P x|)=(fun x=>|P x-Q x|) from funext (fun x=>abs_sub_comm _ _)]
        linarith [hcut,hPQ,hQ]
  have houtside:(∫x in (cubeRect a s)ᶜ,|r x-P x|)≤ε/4:=by
    have H : Set.EqOn (fun x=>|r x-P x|) (fun x=>|r x|) (cubeRect a s)ᶜ:=by
      intro x hx;change |r x-gridStep a s r N x|=|r x|;rw [gridStep_zero_off a hs r N hx,sub_zero]
    rw [setIntegral_congr_fun (cubeRect_measurable a s).compl H]
    exact hk
  rw [←integral_add_compl (cubeRect_measurable a s) hInt]
  linarith

end
end R529
