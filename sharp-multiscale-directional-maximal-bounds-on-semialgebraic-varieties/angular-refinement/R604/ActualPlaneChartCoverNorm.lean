module
public import R604.ActualPlaneChartNorm

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000

def planeChartLabels {n d:ℕ}(e:Fin d↪Fin n)(E:Finset (PlaneMatrix n)):Finset (PlaneMatrix n):=
  E.filter (fun P=>∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J)

def planeChosenChartGraph {n d:ℕ}(e:Fin d↪Fin n)(P:PlaneMatrix n):Matrix (Fin n) (Fin d) ℝ:=
  if h:∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J then Classical.choose h else 0

theorem planeChosenChartGraph_spec {n d:ℕ}(e:Fin d↪Fin n)(E:Finset (PlaneMatrix n))
    {P:PlaneMatrix n}(hP:P∈planeChartLabels e E):
    ActualPlaneGraphChart P e (planeChosenChartGraph e P):=by
  have h:∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J:=(Finset.mem_filter.mp hP).2
  unfold planeChosenChartGraph
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem actual_plane_finite_cover_norm {n d:ℕ}{β:Type*}(hd:0<d)
    (I:Finset β)(E:Finset (PlaneMatrix n))(F:β→Finset (PlaneMatrix n))
    (hP:∀P∈E,IsPlaneProjection d P)(hSub:∀i∈I,F i⊆E)(hCover:∀P∈E,∃i∈I,P∈F i):
    strongOperatorNorm 2 (planeMaximal d E)≤
      ∑i∈I,strongOperatorNorm 2 (planeMaximal d (F i)):=by
  unfold strongOperatorNorm
  refine iSup_le fun f=>iSup_le fun hf=>iSup_le fun h0=>?_
  have hFin:=memLp_two_power_finite hf
  have hMeans:∀i∈I,AEMeasurable (planeMaximal d (F i) f) volume:=fun i hi=>
    (plane_finite_strong_two hd (F i) (fun P hp=>hP P (hSub i hi hp)) f hf.aestronglyMeasurable hFin).1
  have hMeas: AEMeasurable (planeMaximal d E f) volume:=
    (plane_finite_strong_two hd E hP f hf.aestronglyMeasurable hFin).1
  have hPoint:planeMaximal d E f≤fun x=>∑i∈I,planeMaximal d (F i) f x:=by
    intro x
    unfold planeMaximal
    refine iSup₂_le fun P hp=>iSup₂_le fun R hR=>?_
    obtain ⟨i,hi,hiP⟩:=hCover P hp
    have HH:ENNReal.ofReal (planeAverage d P R f x)≤planeMaximal d (F i) f x:=by
      unfold planeMaximal
      exact le_iSup_of_le P (le_iSup_of_le hiP (le_iSup_of_le R (le_iSup_of_le hR le_rfl)))
    exact HH.trans (Finset.single_le_sum (f:=fun i=>planeMaximal d (F i) f x) (fun _ _=>zero_le) hi)
  have hL:ennL2Size volume (planeMaximal d E f)≤∑i∈I,ennL2Size volume (planeMaximal d (F i) f):=
    (ennL2Size_mono_ae (Filter.Eventually.of_forall hPoint)).trans (ennL2Size_sum volume I _ hMeans)
  have hL':eLpNorm (planeMaximal d E f) 2 volume≤∑i∈I,eLpNorm (planeMaximal d (F i) f) 2 volume:=by
    rw [eLpNorm_ENN_two_power hMeas]
    change ennL2Size volume (planeMaximal d E f) ≤ _
    apply hL.trans_eq
    apply Finset.sum_congr rfl
    intro i hi
    exact (eLpNorm_ENN_two_power (hMeans i hi)).symm
  have H:=ENNReal.div_le_div hL' (le_refl (eLpNorm f 2 volume))
  simp only [div_eq_mul_inv,Finset.sum_mul] at H
  rw [div_eq_mul_inv]
  apply H.trans
  apply Finset.sum_le_sum
  intro i hi
  rw [←div_eq_mul_inv]
  exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le h0 le_rfl))

/-- Finite chart sum with a single fixed natural polynomial in
the original carrier complexity. No growth in the directional
cardinality factor or additional geometric restriction. -/
theorem actual_plane_codimension_upper_poly (n d k:ℕ)(hd:0<d):
    ∃p:ℕ[X],∀{D N:ℕ},1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) 2≤actualPlaneChartNormFactor (n+1) d*
        ((p.eval D:ℕ):ℝ≥0∞)*ENNReal.ofReal (directionalPhi (min k (n+1-d)) N):=by
  choose C M H using fun e:Fin d↪Fin (n+1)=>actual_plane_chart_codim_upper e k hd
  let p:ℕ[X]:=∑e:Fin d↪Fin (n+1),Polynomial.C (M e)*
      ((cadExistBlockBudgetPoly (n+1) ((n+1)*(n+1)+(n+1))).comp
        (X+Polynomial.C (C e+2*(n+1)+2))+Polynomial.C (C e))^(M e)
  refine ⟨p,?_⟩
  intro D N hN Z hZ
  unfold worstSubsetNorm
  refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
  let F:=fun e:Fin d↪Fin (n+1)=>planeChartLabels e E
  have hSub:∀e:Fin d↪Fin (n+1),F e⊆E:=fun e _ h=>(Finset.mem_filter.mp h).1
  have hCover:∀P∈E,∃e∈(Finset.univ:Finset (Fin d↪Fin (n+1))),P∈F e:=by
    intro P hp
    obtain ⟨e,J,hJ⟩:=actual_plane_graph_chart_exists P (hZ.1 P (hE hp))
    exact ⟨e,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,J,hJ⟩⟩
  have hNorm:=actual_plane_finite_cover_norm hd Finset.univ E F (fun P hp=>hZ.1 P (hE hp))
    (fun e _=>hSub e) hCover
  apply hNorm.trans
  have hSum:∀e:Fin d↪Fin (n+1),strongOperatorNorm 2 (planeMaximal d (F e))≤
      actualPlaneChartNormFactor (n+1) d*((M e:ℝ≥0∞)*
        ((cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C e+2*(n+1)+2)+C e:ℕ):ℝ≥0∞)^(M e)*
        ENNReal.ofReal (directionalPhi (min k (n+1-d)) N)):=
    fun e=>H e hN hZ (F e) (fun P hp=>hE (hSub e hp))
      ((Finset.card_le_card (hSub e)).trans hCard) (planeChosenChartGraph e)
      (fun P hp=>planeChosenChartGraph_spec e E hp)
  apply (Finset.sum_le_sum (fun e _=>hSum e)).trans
  have hp: p.eval D=∑e:Fin d↪Fin (n+1),M e*
      (cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C e+2*(n+1)+2)+C e)^(M e):=by
    unfold p
    change (Polynomial.evalRingHom D) _=_
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp [Polynomial.eval_comp,cadExistBlockBudgetPoly_eval,Nat.add_assoc]
  rw [hp,Nat.cast_sum,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  push_cast
  exact le_of_eq (by ac_rfl)

end
end R604
