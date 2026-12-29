module
public import R532.ActualAnnularTestDual

@[expose] public section
namespace R532
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace Interval BigOperators
noncomputable section

/-- The actual Lp representatives cause no ambiguity in the pointwise
forward integral. Subtraction uses the true AE linear identity. -/
theorem annularForward_Lp_sub (ν:Measure ℝ)[IsFiniteMeasure ν](k:ℝ→ℝ→ℂ)
    (hk:Measurable (uncurry k))(B:ℝ)(hB:0≤B)(hK:∀u ξ,‖k u ξ‖≤B)
    (g f:AnnularL2 ν)(u:ℝ):
    annularFiniteForward ν k ((g-f:AnnularL2 ν):ℝ→ℂ) u=annularFiniteForward ν k g u-annularFiniteForward ν k f u:=by
  have hI (g':AnnularL2 ν):Integrable (fun ξ=>k u ξ*g' ξ) ν:=by
    have H:Integrable (g':ℝ→ℂ) ν:=(Lp.memLp g').integrable (by norm_num)
    have hME:Measurable (k u):=hk.comp (measurable_const.prodMk measurable_id)
    apply (H.norm.const_mul B).mono' (hME.aestronglyMeasurable.mul H.aestronglyMeasurable)
    filter_upwards with ξ
    change ‖k u ξ*g' ξ‖≤B*‖g' ξ‖
    rw[norm_mul]
    exact mul_le_mul_of_nonneg_right (hK _ _) (norm_nonneg _)
  unfold annularFiniteForward
  rw[←integral_sub (hI g) (hI f)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub g f] with ξ h
  rw[h]
  change k u ξ*(g ξ-f ξ)=k u ξ*g ξ-k u ξ*f ξ
  ring

namespace AnnularPhase
variable {a b:ℝ} {E:Set ℝ}

/-- Actual Hilbert localization to the original measurable graph
pieces. The same finite family satisfies the L² budget and all
point-dependent sharp/smooth-full interval tests simultaneously. -/
theorem physical_localization {ι:Type*}[DecidableEq ι]
    (P:AnnularPhase a b)(G:AnnularGraph E)(χ dA:ℝ→ℂ)
    (hab:a≤b)(hLen:b-a≤4)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B D K m:ℝ)(hB:0≤B)(hD:0<D)(hK:1≤K)(hm:0<m)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSup:∀x∈Icc a b,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (U:ι→Set ℝ)(hU:∀i,MeasurableSet (U i))(hVol:∀i,volume (U i)≠⊤)
    (hMass:∀i,0<volume.real (U i))
    (hSep:∀i j,i≠j→∀u∈U i,∀v∈U j,K^2≤G.distance u v)
    (g:AnnularL2 (volume.restrict (Ioc a b)))(hg:‖g‖≤1):
    let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
    ∃L:List (AnnularProjectionPiece ι (AnnularL2 (volume.restrict (Ioc a b)))),
      (∑i∈(L.map AnnularProjectionPiece.label).toFinset,‖annularGroupedValue L i‖^2)≤4+C*m^2 ∧
      ∀i (lo hi:ℝ→ℝ),Measurable lo→Measurable hi→(∀u,a≤lo u∧hi u≤b)→
        ∫u in U i,‖annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) g u-
          annularFiniteForward (volume.restrict (Ioc a b)) (P.intervalTest G χ lo hi) ((annularGroupedValue L i : AnnularL2 (volume.restrict (Ioc a b))):ℝ→ℂ) u‖≤
          volume.real (U i)/m+C*volume.real (U i)*m:=by
  let ν:=volume.restrict (Ioc a b)
  let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
  let W(i:ι):Set (AnnularL2 ν):=P.localTestSet G χ (U i)
  let mass(i:ι):ℝ:=volume.real (U i)
  let D0:ℝ:=1+D*Real.sqrt (volume.real (Ioc a b))
  have hD0:0<D0:=by dsimp[D0];positivity
  have hC:0≤C:=by
    have hK0:0<K:=by linarith
    dsimp[C];positivity
  have hW:∀i w,w∈W i→‖w‖≤D0*mass i:=by
    intro i w hw
    refine (P.localTestSet_norm G χ (U i) (hU i) (hVol i) hχ hφ D hD.le hχD w hw).trans ?_
    dsimp[D0,mass]
    exact mul_le_mul_of_nonneg_right (by linarith) (measureReal_nonneg)
  have hCross:∀i j,i≠j→∀u∈W i,∀v∈W j,|inner ℝ u v|≤C*mass i*mass j:=by
    intro i j hij u hu v hv
    exact P.localTestSet_cross G χ dA hab hLen hχ hφ hA hdA hDA B D K hB hD.le hK hχD hSup
      (U i) (U j) (hU i) (hU j) ⟨hVol i,hVol j⟩ (hSep i j hij) u v hu hv
  obtain ⟨L,hL,hcost,hEnergy,hErr⟩:=annularGreedy_localization W mass m D0 C hm hD0 hC hMass hW hCross g hg
  refine ⟨L,hEnergy,?_⟩
  intro i lo hi hlo hhi hBounds
  have hT:=P.localTestSet_L1 G χ (U i) (hU i) (hVol i) hχ hφ D hD.le hχD
    (g-annularGroupedValue L i) (mass i/m+C*mass i*m) (hErr i) lo hi hlo hhi hBounds
  haveI:IsFiniteMeasure ν:=by dsimp[ν];infer_instance
  have hE:=annularForward_Lp_sub ν (P.intervalTest G χ lo hi)
    (P.intervalTest_measurable G χ lo hi hχ hφ hlo hhi) D hD.le (P.intervalTest_bound G χ lo hi D hD.le hχD)
    g (annularGroupedValue L i)
  change (∫u in U i,‖annularFiniteForward ν (P.intervalTest G χ lo hi) ((g-annularGroupedValue L i : AnnularL2 ν):ℝ→ℂ) u‖)≤_ at hT
  refine (integral_congr_ae (ae_of_all _ fun u=>?_) ).trans_le hT
  exact congrArg norm (hE u).symm

end AnnularPhase
end
end R532
