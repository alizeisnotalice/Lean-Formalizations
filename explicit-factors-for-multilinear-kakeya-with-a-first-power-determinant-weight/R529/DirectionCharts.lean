module
public import R529.ActualManuscriptFactor
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

abbrev UnitDirection (n:ℕ):= {v:Space n // ‖v‖=1}


def orthogonalChart {m:ℕ}(v:UnitDirection (m+1)):Space (m+1) ≃ₗᵢ[ℝ] Space (m+1):=
  (ℝ ∙ (coordinateUnit (0:Fin (m+1))-v.val))ᗮ.reflection

lemma orthogonalChart_axis {m:ℕ}(v:UnitDirection (m+1)):
    orthogonalChart v (coordinateUnit 0)=v.val:=
  Submodule.reflection_sub (by rw [coordinateUnit_norm,v.property])

lemma orthogonalChart_formula {m:ℕ}(v:UnitDirection (m+1))(x:Space (m+1)):
    orthogonalChart v x=x-2•(inner ℝ (coordinateUnit 0-v.val) x / ‖coordinateUnit 0-v.val‖^2) • (coordinateUnit 0-v.val):=by
  unfold orthogonalChart
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  abel

lemma orthogonalChart_joint_measurable (m:ℕ):
    Measurable (fun p:UnitDirection (m+1)×Space (m+1)=>orthogonalChart p.1 p.2):=by
  simp_rw [orthogonalChart_formula]
  have hv:Measurable (fun p:UnitDirection (m+1)×Space (m+1)=>p.1.val):=measurable_subtype_coe.comp measurable_fst
  have hw:Measurable (fun p:UnitDirection (m+1)×Space (m+1)=>coordinateUnit 0-p.1.val):=measurable_const.sub hv
  exact measurable_snd.sub (measurable_const.smul ((hw.inner measurable_snd).div (hw.norm.pow_const 2) |>.smul hw))

def perpendicularProjection {n:ℕ}(v:UnitDirection n)(x:Space n):Space n:=x-inner ℝ v.val x • v.val

lemma perpendicularProjection_orthogonal {n:ℕ}(v:UnitDirection n)(x:Space n):
    inner ℝ v.val (perpendicularProjection v x)=0:=by
  rw [perpendicularProjection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,v.property]
  ring

lemma perpendicularProjection_joint_measurable (n:ℕ):
    Measurable (fun p:UnitDirection n×Space n=>perpendicularProjection p.1 p.2):=by
  have hv:Measurable (fun p:UnitDirection n×Space n=>p.1.val):=measurable_subtype_coe.comp measurable_fst
  have hi:Measurable (fun p:UnitDirection n×Space n=>inner ℝ p.1.val p.2):=Measurable.inner hv measurable_snd
  exact measurable_snd.sub (hi.smul hv)

abbrev DirectionBundle (n:ℕ):= {p:UnitDirection n×Space n // inner ℝ p.1.val p.2=0}


def bundleProjection {n:ℕ}(v:UnitDirection n)(x:Space n):DirectionBundle n:=
  ⟨(v,perpendicularProjection v x),perpendicularProjection_orthogonal v x⟩

lemma bundleProjection_measurable (n:ℕ):
    Measurable (fun p:UnitDirection n×Space n=>bundleProjection p.1 p.2):=
  (measurable_fst.prodMk (perpendicularProjection_joint_measurable n)).subtype_mk

def physicalLineChart {m:ℕ}(v:UnitDirection (m+1))(p:ℝ×Coord m):Coord (m+1):=
  WithLp.ofLp (orthogonalChart v (WithLp.toLp 2 (coordInsert 0 p.1 p.2)))

lemma physicalLineChart_measurePreserving {m:ℕ}(v:UnitDirection (m+1)):
    MeasurePreserving (physicalLineChart v)
      ((volume:Measure ℝ).prod (volume:Measure (Coord m))) volume:=by
  have h0:= (volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>ℝ) 0).symm
  have h1:=PiLp.volume_preserving_toLp (Fin (m+1))
  have h2:MeasurePreserving (orthogonalChart v):=(orthogonalChart v).measurePreserving
  have h3:=PiLp.volume_preserving_ofLp (Fin (m+1))
  exact h3.comp (h2.comp (h1.comp h0))

def fiberPoint {m:ℕ}(v:UnitDirection (m+1))(z:Coord m):Space (m+1):=
  orthogonalChart v (WithLp.toLp 2 (coordInsert 0 0 z))

lemma fiberPoint_orthogonal {m:ℕ}(v:UnitDirection (m+1))(z:Coord m):
    inner ℝ v.val (fiberPoint v z)=0:=by
  rw [←orthogonalChart_axis v,fiberPoint,(orthogonalChart v).inner_map_map]
  change inner ℝ (coordinateUnit 0) (WithLp.toLp 2 (coordInsert 0 0 z))=0
  change inner ℝ (EuclideanSpace.single (0:Fin (m+1)) (1:ℝ)) (WithLp.toLp 2 (coordInsert 0 0 z))=0
  rw [EuclideanSpace.inner_single_left]
  simp [coordInsert_same]

def fiberBundlePoint {m:ℕ}(v:UnitDirection (m+1))(z:Coord m):DirectionBundle (m+1):=
  ⟨(v,fiberPoint v z),fiberPoint_orthogonal v z⟩

lemma fiberPoint_joint_measurable (m:ℕ):
    Measurable (fun p:UnitDirection (m+1)×Coord m=>fiberPoint p.1 p.2):=by
  let X:=UnitDirection (m+1)×Coord m
  let ins:Coord m→Coord (m+1):=fun z=>coordInsert (0:Fin (m+1)) 0 z
  have hI:Measurable ins:=by
    apply measurable_pi_lambda
    intro j
    rcases (0:Fin (m+1)).eq_self_or_eq_succAbove j with h|⟨k,h⟩
    · subst j; change Measurable (fun z:Coord m=>coordInsert 0 0 z 0);simp_rw [coordInsert_same];exact measurable_const
    · subst j; change Measurable (fun z:Coord m=>coordInsert 0 0 z ((0:Fin (m+1)).succAbove k));simp_rw [coordInsert_other];exact measurable_pi_apply k
  let E:Coord m→Space (m+1):=fun z=>WithLp.toLp 2 (ins z)
  have hE:Measurable E:=(PiLp.continuous_toLp 2 (fun _:Fin (m+1)=>ℝ)).measurable.comp hI
  let T:X→UnitDirection (m+1)×Space (m+1):=fun p=>(p.1,E p.2)
  have hT:Measurable T:=measurable_fst.prodMk (hE.comp measurable_snd)
  change Measurable ((fun p:UnitDirection (m+1)×Space (m+1)=>orthogonalChart p.1 p.2) ∘ T)
  exact (orthogonalChart_joint_measurable m).comp hT

lemma fiberBundlePoint_joint_measurable (m:ℕ):
    Measurable (fun p:UnitDirection (m+1)×Coord m=>fiberBundlePoint p.1 p.2):=
  (measurable_fst.prodMk (fiberPoint_joint_measurable m)).subtype_mk

lemma physicalLineChart_apply {m:ℕ}(v:UnitDirection (m+1))(t:ℝ)(z:Coord m):
    physicalLineChart v (t,z)=WithLp.ofLp (fiberPoint v z)+t•v.val.ofLp:=by
  rw [physicalLineChart,coordInsert_line (0:Fin (m+1)) z t]
  rw [WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp,map_add,map_smul,orthogonalChart_axis,WithLp.ofLp_add,WithLp.ofLp_smul]
  rfl

lemma perpendicularProjection_physicalLineChart {m:ℕ}(v:UnitDirection (m+1))(t:ℝ)(z:Coord m):
    perpendicularProjection v (WithLp.toLp 2 (physicalLineChart v (t,z)))=fiberPoint v z:=by
  rw [physicalLineChart_apply]
  rw [WithLp.toLp_add,WithLp.toLp_smul,WithLp.toLp_ofLp,WithLp.toLp_ofLp]
  rw [perpendicularProjection,inner_add_right,real_inner_smul_right,fiberPoint_orthogonal,real_inner_self_eq_norm_sq,v.property]
  simp

lemma bundleProjection_physicalLineChart {m:ℕ}(v:UnitDirection (m+1))(t:ℝ)(z:Coord m):
    bundleProjection v (WithLp.toLp 2 (physicalLineChart v (t,z)))=fiberBundlePoint v z:=by
  apply Subtype.ext
  exact Prod.ext rfl (perpendicularProjection_physicalLineChart v t z)

end
end R529
