module
public import R529.DirectionCharts

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def fiberSpace {m:ℕ}(v:UnitDirection (m+1)):Submodule ℝ (Space (m+1)):=(ℝ ∙ v.val)ᗮ

lemma fiberPoint_add {m:ℕ}(v:UnitDirection (m+1))(x y:Coord m):
    fiberPoint v (x+y)=fiberPoint v x+fiberPoint v y:=by
  unfold fiberPoint
  rw [←map_add,←WithLp.toLp_add]
  congr 2
  funext i
  rcases (0:Fin (m+1)).eq_self_or_eq_succAbove i with h|⟨k,h⟩
  · subst i;simp [coordInsert_same]
  · subst i; simp only [coordInsert_other,Pi.add_apply]

lemma fiberPoint_smul {m:ℕ}(v:UnitDirection (m+1))(c:ℝ)(x:Coord m):
    fiberPoint v (c•x)=c•fiberPoint v x:=by
  unfold fiberPoint
  rw [←map_smul,←WithLp.toLp_smul]
  congr 2
  funext i
  rcases (0:Fin (m+1)).eq_self_or_eq_succAbove i with h|⟨k,h⟩
  · subst i;simp [coordInsert_same]
  · subst i; simp only [coordInsert_other,Pi.smul_apply]

lemma fiberPoint_norm {m:ℕ}(v:UnitDirection (m+1))(y:Space m):‖fiberPoint v y.ofLp‖=‖y‖:=by
  unfold fiberPoint
  rw [(orthogonalChart v).norm_map]
  have H:‖WithLp.toLp 2 (coordInsert 0 0 y.ofLp)‖^2=‖y‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [coordInsert_same]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Fin.zero_succAbove,coordInsert_other]

  nlinarith [norm_nonneg (WithLp.toLp 2 (coordInsert 0 0 y.ofLp):Space (m+1)),norm_nonneg y]

def fiberIsoLinear {m:ℕ}(v:UnitDirection (m+1)):Space m →ₗ[ℝ] fiberSpace v where
  toFun y:=⟨fiberPoint v y.ofLp,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (fiberPoint_orthogonal v _)⟩
  map_add' x y:=Subtype.ext (fiberPoint_add v x.ofLp y.ofLp)
  map_smul' c x:=Subtype.ext (fiberPoint_smul v c x.ofLp)

lemma fiberIsoLinear_apply {m:ℕ}(v:UnitDirection (m+1))(x:Space m):
    (fiberIsoLinear v x).val=fiberPoint v x.ofLp:=rfl

def fiberIsoEmbedding {m:ℕ}(v:UnitDirection (m+1)):Space m →ₗᵢ[ℝ] fiberSpace v where
  toLinearMap:=fiberIsoLinear v
  norm_map' y:=fiberPoint_norm v y

lemma fiberIsoEmbedding_apply {m:ℕ}(v:UnitDirection (m+1))(x:Space m):
    (fiberIsoEmbedding v x).val=fiberPoint v x.ofLp:=rfl

lemma fiberIsoEmbedding_surj {m:ℕ}(v:UnitDirection (m+1)):
    Function.Surjective (fiberIsoEmbedding v):=by
  intro y
  let z:Space (m+1):=(orthogonalChart v).symm y.val
  have hz:inner ℝ (coordinateUnit 0) z=0:=by
    rw [←(orthogonalChart v).inner_map_map,orthogonalChart_axis,LinearIsometryEquiv.apply_symm_apply]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
  have hz0:z.ofLp 0=0:=by
    change inner ℝ (EuclideanSpace.single (0:Fin (m+1)) (1:ℝ)) z=0 at hz
    simpa [EuclideanSpace.inner_single_left] using hz
  let t:Space m:=WithLp.toLp 2 (fun j:Fin m=>z.ofLp ((0:Fin (m+1)).succAbove j))
  refine ⟨t,?_⟩
  apply Subtype.ext
  rw [fiberIsoEmbedding_apply,fiberPoint]
  rw [←(orthogonalChart v).apply_symm_apply y.val]
  apply congrArg (orthogonalChart v)
  apply WithLp.ofLp_injective
  funext i
  change coordInsert 0 0 t.ofLp i=z.ofLp i
  rcases (0:Fin (m+1)).eq_self_or_eq_succAbove i with h|⟨k,h⟩
  · subst i;rw [coordInsert_same];exact hz0.symm
  · subst i;rw [coordInsert_other]

def fiberIso {m:ℕ}(v:UnitDirection (m+1)):Space m ≃ₗᵢ[ℝ] fiberSpace v:=
  LinearIsometryEquiv.ofSurjective (fiberIsoEmbedding v) (fiberIsoEmbedding_surj v)

def fiberLIntegral {m:ℕ}(f:DirectionBundle (m+1)→ℝ≥0∞)(v:UnitDirection (m+1)):ℝ≥0∞:=
  ∫⁻z:Coord m,f (fiberBundlePoint v z)

lemma fiberLIntegral_measurable {m:ℕ}{f:DirectionBundle (m+1)→ℝ≥0∞}(hf:Measurable f):
    Measurable (fiberLIntegral f):=
  (hf.comp (fiberBundlePoint_joint_measurable m)).lintegral_prod_right'

lemma fiberLIntegral_intrinsic {m:ℕ}(f:DirectionBundle (m+1)→ℝ≥0∞)(hf:Measurable f)(v:UnitDirection (m+1)):
    fiberLIntegral f v=∫⁻y:fiberSpace v,f ⟨(v,y.val),Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩:=by
  let h:fiberSpace v→DirectionBundle (m+1):=fun y=>⟨(v,y.val),Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property⟩
  have hm:Measurable (f∘h):=hf.comp ((measurable_const.prodMk measurable_subtypeVal).subtype_mk)
  have hpres:MeasurePreserving (fun z:Coord m=>fiberIso v (WithLp.toLp 2 z)):=
    (fiberIso v).measurePreserving.comp (PiLp.volume_preserving_toLp (Fin m))
  have H:=hpres.lintegral_comp hm
  unfold fiberLIntegral
  refine Eq.trans ?_ H
  apply lintegral_congr
  intro z
  congr 1

end
end R529
