module
public import R532.ActualAnnularGridPositive
public import R532.ActualAnnularPhysicalLocalization

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal
noncomputable section
variable {a b:ℝ}{E:Set ℝ}

/-- One true color of the countable physical grid, with no mass-zero
cells and a single finite Hilbert localization list. Each measurable
choice of the interval test (including independent choices by cell)
has summable total residual bounded by the stated expression. -/
theorem gridColor_localization
    (P:AnnularPhase a b)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ dA:ℝ→ℂ)(hab:a≤b)(hLen:b-a≤4)(hχ:Measurable χ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc a b))(hdA:ContinuousOn dA (Icc a b))
    (hDA:∀x∈Icc a b,HasDerivAt (cutoffSquare χ) (dA x) x)
    (B D K:ℝ)(hB:0≤B)(hD:0<D)(hK:1≤K)(hm:0<volume.real E)(hχD:∀ξ,‖χ ξ‖≤D)
    (hSup:∀x∈Icc a b,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (c:ℤ×ℤ)(g:AnnularL2 (volume.restrict (Ioc a b)))(hg:‖g‖≤1):
    let ν:=volume.restrict (Ioc a b)
    let m:=volume.real E
    let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
    let ι:=G.positiveColorCell (K^2) c
    ∃L:List (AnnularProjectionPiece ι (AnnularL2 ν)),
      (∑i∈(L.map AnnularProjectionPiece.label).toFinset,‖annularGroupedValue L i‖^2)≤4+C*m^2 ∧
      ∀(lo hi:ι→ℝ→ℝ),(∀i,Measurable (lo i))→(∀i,Measurable (hi i))→(∀i u,a≤lo i u∧hi i u≤b)→
        let err:=fun i:ι=>∫u in G.gridCell (K^2) i,‖
          annularFiniteForward ν (P.intervalTest G χ (lo i) (hi i)) g u-
          annularFiniteForward ν (P.intervalTest G χ (lo i) (hi i))
            ((annularGroupedValue L i:AnnularL2 ν):ℝ→ℂ) u‖
        Summable err ∧ (∑'i,err i)≤1+C*m^2:=by
  classical
  let μ:=volume.restrict (Ioc a b)
  let m:=volume.real E
  let C:ℝ:=((16+10*Real.sqrt ((2*P.M+1)/P.c))*5*B/K)
  let ι:=G.positiveColorCell (K^2) c
  let U(i:ι):Set ℝ:=G.gridCell (K^2) i
  have hK0:0<K:=by linarith
  have hC:0≤C:=by dsimp[C];positivity
  have hSep:∀i j:ι,i≠j→∀u∈U i,∀v∈U j,K^2≤G.distance u v:=by
    intro i j hij u hu v hv
    have H:=G.gridColor_separated (K^2) (by positivity) i j (fun h=>hij (Subtype.ext h))
      (i.2.1.trans j.2.1.symm) u v hu hv
    nlinarith
  obtain ⟨L,hL,hErr⟩:=P.physical_localization G χ dA hab hLen hχ hφ hA hdA hDA B D K m
    hB hD hK hm hχD hSup U (fun i=>G.gridCell_measurable hE _ i)
      (fun i=>G.gridCell_finite _ i hVol) (fun i=>i.2.2) hSep g hg
  refine ⟨L,hL,?_⟩
  intro lo hi hlo hhi hBounds
  let err:=fun i:ι=>∫u in U i,‖
    annularFiniteForward μ (P.intervalTest G χ (lo i) (hi i)) g u-
    annularFiniteForward μ (P.intervalTest G χ (lo i) (hi i))
      ((annularGroupedValue L i:AnnularL2 μ):ℝ→ℂ) u‖
  let mass:=fun i:ι=>volume.real (U i)
  have hE0:∀i,0≤err i:=fun _=>integral_nonneg fun _=>norm_nonneg _
  have he:∀i,err i≤(m⁻¹+C*m)*mass i:=by
    intro i
    refine (hErr i (lo i) (hi i) (hlo i) (hhi i) (hBounds i)).trans_eq ?_
    dsimp[mass];ring
  obtain ⟨hS,hSM⟩:=G.positiveColor_mass_sum (K^2) (by positivity) c hE hVol
  have hFactor:0≤m⁻¹+C*m:=add_nonneg (inv_nonneg.mpr hm.le) (mul_nonneg hC hm.le)
  have hSE:Summable err:=Summable.of_nonneg_of_le hE0 he (hS.mul_left _)
  refine ⟨hSE,?_⟩
  refine (hSE.tsum_le_tsum he (hS.mul_left _)).trans ?_
  rw[tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hSM hFactor).trans_eq ?_
  rw[add_mul,inv_mul_cancel₀ hm.ne']
  ring
end
end R532.AnnularPhase
