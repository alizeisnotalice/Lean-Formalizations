module
public import R529.ActualStepFactor
public import R529.ActualDensityCover
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def lineBound {n:ℕ}(G:Coord n×Space n→ℝ≥0∞)(B:ℝ≥0∞):Prop:=
  ∀x:Coord n,∀v:Space n,‖v‖=1→∫⁻t:ℝ,G (x+t•WithLp.ofLp v,v)≤B

lemma coordInsert_line {n:ℕ}(i:Fin (n+1))(z:Coord n)(t:ℝ):
    coordInsert i t z=coordInsert i 0 z+t•WithLp.ofLp (coordinateUnit i):=by
  funext j
  rcases i.eq_self_or_eq_succAbove j with h|⟨l,h⟩
  · subst j;simp [coordInsert_same,coordinateUnit,Pi.single_eq_same]
  · subst j;simp [coordInsert_other,coordinateUnit,Pi.single_eq_of_ne (Fin.succAbove_ne _ _)]

lemma rectangle_coordinate_lintegral {n:ℕ}(s:Fin (n+1)→Set ℝ)(hs:∀i,MeasurableSet (s i))
    (i:Fin (n+1)){f:Coord (n+1)→ℝ≥0∞}(hf:Measurable f):
    (∫⁻x in rectangle s,f x)=∫⁻z in rectangle (fun j=>s (i.succAbove j)),∫⁻t in s i,f (coordInsert i t z):=by
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm
  have H:=rectangle_coordinate_chart s hs i
  rw [←H.lintegral_comp_emb e.measurableEmbedding]
  change (∫⁻p,(f∘e) p ∂_) = _
  rw [lintegral_prod_symm _ (hf.comp e.measurable).aemeasurable]
  rfl

/-- The every-line bound gives a true locally finite coordinate integral,
not an incorrect assertion of global integrability. -/
theorem coordinate_local_integral {n:ℕ}(G:Coord n×Space n→ℝ≥0∞)(hG:Measurable G)
    {B:ℝ≥0∞}(hB:lineBound G B)(i:Fin n)(k:ℕ):
    (∫⁻x in expandingCube n k,G (x,coordinateUnit i))≤
      B*ENNReal.ofReal ((expandingSide k)^(n-1)):=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    let a:=expandingCorner (n+1) k
    let s:=expandingSide k
    have hs:0<s:=by unfold s expandingSide;positivity
    change (∫⁻x in rectangle (fun j=>Set.Ioc (a j) (a j+s)), G (x,coordinateUnit i))≤_
    rw [rectangle_coordinate_lintegral (f:=fun x=>G (x,coordinateUnit i)) _ (fun _=>measurableSet_Ioc) i (hG.comp (measurable_id.prodMk measurable_const))]
    calc
      _≤∫⁻z in rectangle (fun j=>Set.Ioc (a (i.succAbove j)) (a (i.succAbove j)+s)),B:=by
        apply lintegral_mono
        intro z
        apply (lintegral_mono_set (Set.subset_univ _)).trans
        rw [setLIntegral_univ]
        calc
          _=∫⁻t:ℝ,G (coordInsert i 0 z+t•WithLp.ofLp (coordinateUnit i),coordinateUnit i):=by
            apply lintegral_congr
            intro t
            rw [coordInsert_line i z t]
          _≤B:=hB _ _ (coordinateUnit_norm i)
      _=_:=by
        rw [lintegral_const,Measure.restrict_apply_univ]
        change B*volume (cubeRect (fun j=>a (i.succAbove j)) s)=_
        rw [cubeRect_volume _ hs.le,Nat.succ_sub_one]

end
end R529
