module
public import R529.GridCovariance
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section
namespace R529
open Set MeasureTheory Finset Filter
open scoped Topology BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]

def rectangle {n:ℕ}(s:Fin n→Set ℝ):Set (Fin n→ℝ):=Set.pi Set.univ s

lemma rect_measurable {n:ℕ}(s:Fin n→Set ℝ)(hs:∀i,MeasurableSet (s i)):
    MeasurableSet (rectangle s):=MeasurableSet.univ_pi hs

lemma rect_restrict_pi {n:ℕ}(s:Fin n→Set ℝ)(hs:∀i,MeasurableSet (s i)):
    (volume:Measure (Fin n→ℝ)).restrict (rectangle s)=Measure.pi (fun i=>(volume:Measure ℝ).restrict (s i)):=by
  rw [rectangle,volume_pi,Measure.restrict_pi_pi _ _]

def coordInsert {n:ℕ}(i:Fin (n+1))(t:ℝ)(z:Fin n→ℝ):Fin (n+1)→ℝ:=i.insertNth t z

def axisEval {n:ℕ}(i:Fin (n+1))(z:Fin n→ℝ)(t:ℝ):Fin (n+1)→ℝ:=coordInsert i t z

lemma coordInsert_same {n:ℕ}(i:Fin (n+1))(t:ℝ)(z:Fin n→ℝ):coordInsert i t z i=t:=Fin.insertNth_apply_same _ _ _
lemma coordInsert_other {n:ℕ}(i:Fin (n+1))(t:ℝ)(z:Fin n→ℝ)(j:Fin n):
    coordInsert i t z (i.succAbove j)=z j:=Fin.insertNth_apply_succAbove _ _ _ _

lemma coordInsert_continuous {n:ℕ}(i:Fin (n+1)):
    Continuous (fun p:ℝ×(Fin n→ℝ)=>coordInsert i p.1 p.2):=by
  apply continuous_pi
  intro j
  rcases i.eq_self_or_eq_succAbove j with h|⟨k,h⟩
  · subst j;simpa only [coordInsert_same] using (continuous_fst:Continuous (fun p:ℝ×(Fin n→ℝ)=>p.1))
  · subst j; simp only [coordInsert_other];exact (continuous_apply k).comp continuous_snd

lemma rectangle_coordinate_chart {n:ℕ}(s:Fin (n+1)→Set ℝ)(hs:∀i,MeasurableSet (s i))(i:Fin (n+1)):
    MeasurePreserving ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm)
      (((volume:Measure ℝ).restrict (s i)).prod ((volume:Measure (Fin n→ℝ)).restrict (rectangle fun j=>s (i.succAbove j))))
      ((volume:Measure (Fin (n+1)→ℝ)).restrict (rectangle s)):=by
  rw [rect_restrict_pi _ (fun j=>hs _),rect_restrict_pi _ hs]
  exact (measurePreserving_piFinSuccAbove (fun j=>(volume:Measure ℝ).restrict (s j)) i).symm

lemma rectangle_coordinate_integral {n:ℕ}(s:Fin (n+1)→Set ℝ)(hs:∀i,MeasurableSet (s i))
    (i:Fin (n+1)){f:(Fin (n+1)→ℝ)→E}(hf:IntegrableOn f (rectangle s) volume):
    (∫x in rectangle s,f x)=
      ∫z in rectangle (fun j=>s (i.succAbove j)),∫t in s i,f (coordInsert i t z):=by
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i).symm
  have h:=rectangle_coordinate_chart s hs i
  have hI:=h.integrable_comp_emb e.measurableEmbedding |>.mpr hf
  rw [← h.integral_comp e.measurableEmbedding]
  change (∫p,(f∘e) p ∂_) = _
  rw [integral_prod_symm _ hI]
  rfl

lemma rectangle_coordinate_independent {n:ℕ}(s:Fin (n+1)→Set ℝ)(hs:∀i,MeasurableSet (s i))
    (i:Fin (n+1)){f:(Fin (n+1)→ℝ)→E}(hf:IntegrableOn f (rectangle s) volume)
    (g:(Fin n→ℝ)→E)(hfg:∀t z,f (coordInsert i t z)=g z):
    (∫x in rectangle s,f x)=((volume:Measure ℝ) (s i)).toReal •
      ∫z in rectangle (fun j=>s (i.succAbove j)),g z:=by
  rw [rectangle_coordinate_integral s hs i hf]
  simp_rw [hfg,integral_const,measureReal_def,Measure.restrict_apply_univ]
  rw [integral_smul]

end
end R529
