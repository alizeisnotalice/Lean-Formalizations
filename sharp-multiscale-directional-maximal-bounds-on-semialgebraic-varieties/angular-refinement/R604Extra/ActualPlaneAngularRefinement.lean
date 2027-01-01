module
public import R604.ActualPlaneChartCoverNorm

public import R604.ActualIdentityLineGroupCarrier
public import R604Extra.ActualAngularBallAE
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter Polynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
/-- Uniform direction-group estimate with any given intrinsic dimension bound. -/
theorem actual_plane_direction_group_upper_dimension {n d:ℕ}(e:Fin d↪Fin (n+1))(k j:ℕ):
    ∃C M:ℕ,∀{D N:ℕ},1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      ∀ω:Ambient d,realDimensionLE (planeChartDirections Z e ω) j→∀F:Finset (Ambient (n+1)),(∀v∈F,v∈planeChartDirections Z e ω)→F.card≤N→
      strongOperatorNorm 2 (groupMaximal F (fun v (_:Fin 1)=>v))≤
        (M:ℝ≥0∞)*((cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2)+C:ℕ):ℝ≥0∞)^M*
          ENNReal.ofReal (directionalPhi j N):=by
  obtain ⟨C1,hC1⟩:=actual_plane_direction_image e
  obtain ⟨C2,hC2⟩:=actual_identity_line_group_carrier (n+1)
  obtain ⟨M,hM,HM⟩:=actual_theorem_2_1 (n+1) n 1 j
  let C:=C1+C2+2
  refine ⟨C,M,?_⟩
  intro D N hN Z hZ ω hDim F hF hCard
  obtain ⟨hS,_⟩:=hC1 hZ ω
  have hGC:=hC2 hS hDim
  let B:=cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2)+C
  have hBudget:cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C1+2*(n+1)+2)+C2≤B:=by
    have H:cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C1+2*(n+1)+2)≤
      cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2):=by
      rw [←cadExistBlockBudgetPoly_eval,←cadExistBlockBudgetPoly_eval]
      exact paramNatPoly_eval_mono _ (by dsimp [C];omega)
    dsimp [B,C] at *;omega
  have hGC':GroupCarrier B j (planeChartDirections Z e ω) (fun v (_:Fin 1)=>v):=by
    obtain ⟨hA,hB,hDim'⟩:=hGC
    obtain ⟨A,hAS,hAD,hA⟩:=hA
    obtain ⟨G,hGS,hGD,hG⟩:=hB
    exact ⟨⟨A,hAS.trans hBudget,hAD.trans hBudget,hA⟩,⟨G,hGS.trans hBudget,hGD.trans hBudget,hG⟩,hDim'⟩
  exact HM (D:=B) (N:=N) (by dsimp [B,C];omega) hN hGC' F hF hCard


/-- Single physical chart with a uniformly bounded slope dimension
in almost every spherical direction, rather than in every direction. -/
theorem actual_plane_chart_angular_upper {n d:ℕ}(e:Fin d↪Fin (n+1))(k j:ℕ)(hd:0<d):
    ∃C M:ℕ,∀{D N:ℕ},1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      (∀ᵐ ω:sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,
        realDimensionLE (planeChartDirections Z e (ω:Ambient d)) j)→
      ∀E:Finset (PlaneMatrix (n+1)),(∀P∈E,P∈Z)→E.card≤N→
      ∀J:PlaneMatrix (n+1)→Matrix (Fin (n+1)) (Fin d) ℝ,
      (∀P∈E,ActualPlaneGraphChart P e (J P))→
      strongOperatorNorm 2 (planeMaximal d E)≤actualPlaneChartNormFactor (n+1) d*
        ((M:ℝ≥0∞)*((cadExistBlockBudget (n+1) ((n+1)*(n+1)+(n+1)) (D+C+2*(n+1)+2)+C:ℕ):ℝ≥0∞)^M*
          ENNReal.ofReal (directionalPhi j N)):=by
  obtain ⟨C,M,H⟩:=actual_plane_direction_group_upper_dimension e k j
  refine ⟨C,M,?_⟩
  intro D N hN Z hZ hAngular E hE hCard J hJ
  apply actual_plane_chart_norm_from_lines_ae hd E e J (fun P hp=>hZ.1 P (hE P hp)) hJ
  apply actual_angular_ball_ae hd
  · intro z a ha h
    have hEq:groupMaximal E (fun P (_:Fin 1)=>actualGraphLinear (J P) (a • z))=
        groupMaximal E (fun P (_:Fin 1)=>actualGraphLinear (J P) z):=by
      simp only [map_smul]
      exact actual_group_positive_scale E _ a ha
    rw [hEq]
    exact h
  · filter_upwards [hAngular] with ω hDim
    let F:=E.image (fun P=>actualGraphLinear (J P) (ω:Ambient d))
    have hEq:groupMaximal E (fun P (_:Fin 1)=>actualGraphLinear (J P) (ω:Ambient d))=
        groupMaximal F (fun v (_:Fin 1)=>v):=actual_group_image_eq E (fun P=>actualGraphLinear (J P) (ω:Ambient d)) _ _ (fun P _=>rfl)
    rw [hEq]
    exact H hN hZ (ω:Ambient d) hDim F (fun v hv=>by
      obtain ⟨P,hP,rfl⟩:=Finset.mem_image.mp hv
      exact ⟨P,hE P hP,J P,hJ P hP,rfl⟩) ((Finset.card_image_le).trans hCard)

/-- Finite chart sum with a single fixed natural polynomial in
the original carrier complexity. No growth in the directional
cardinality factor or additional geometric restriction. -/
theorem actual_plane_angular_upper_poly (n d k j:ℕ)(hd:0<d):
    ∃p:ℕ[X],∀{D N:ℕ},1≤N→∀{Z:Set (PlaneMatrix (n+1))},PlaneCarrier d k D Z→
      (∀e:Fin d↪Fin (n+1),∀ᵐ ω:sphere (0:Ambient d) 1 ∂(volume:Measure (Ambient d)).toSphere,
        realDimensionLE (planeChartDirections Z e (ω:Ambient d)) j)→
      worstSubsetNorm Z N (planeMaximal d) 2≤actualPlaneChartNormFactor (n+1) d*
        ((p.eval D:ℕ):ℝ≥0∞)*ENNReal.ofReal (directionalPhi j N):=by
  choose C M H using fun e:Fin d↪Fin (n+1)=>actual_plane_chart_angular_upper e k j hd
  let p:ℕ[X]:=∑e:Fin d↪Fin (n+1),Polynomial.C (M e)*
      ((cadExistBlockBudgetPoly (n+1) ((n+1)*(n+1)+(n+1))).comp
        (X+Polynomial.C (C e+2*(n+1)+2))+Polynomial.C (C e))^(M e)
  refine ⟨p,?_⟩
  intro D N hN Z hZ hAngular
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
        ENNReal.ofReal (directionalPhi j N)):=
    fun e=>H e hN hZ (hAngular e) (F e) (fun P hp=>hE (hSub e hp))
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
