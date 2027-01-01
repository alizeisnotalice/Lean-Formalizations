module
public import R604.HelperAugmentedMarkerFamily
public import R604.ActualSamplingGeometryAE
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal InnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem augmentedNatPoly_eval_mono (P:ℕ[X]) {x y:ℕ}(h:x≤y):P.eval x≤P.eval y:=by
  rw [Polynomial.eval_eq_sum_range,Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

def augmentedRootBudget (m n E:ℕ):ℕ:=(samplingRootPoly m n).eval E

theorem augmentedRootBudget_ge (m n E:ℕ):E≤augmentedRootBudget m n E:=by
  unfold augmentedRootBudget samplingRootPoly
  simp;omega

def augmentedSampleCountPoly (m n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  Polynomial.C (2*(s+q)+2)*samplingRootPoly m n*((augmentedNamedCountPoly m n s q b).comp (samplingRootPoly m n))

def augmentedSampleCarrierPoly (m n s q:ℕ)(b:Fin (s+q)→ℕ):ℕ[X]:=
  (augmentedNamedCarrierPoly m n s q b).comp (samplingRootPoly m n)

theorem actual_augmented_sampling_geometry {m n s q E r:ℕ}{α:Type*}
    (Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ)
    (P:SamplingPreparedCell m n (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (R:Fin r→Ambient n)(hFin:∀z i,(actualFiberMarkers (P.D z) (R i)).Finite)
    (hNearest:∀z,∃e∈actualSampleMarkerSet (P.D z) R,
      0< |e-P.t z|∧ |e-P.t z|=actualSampleRadius (P.D z) (P.t z) R∧
      |e-P.t z|≤markerDistance (P.a z) (P.c z) (P.t z)):
    ∃J:Finset (AugmentedSamplingLabel m n s q),
      ∃F:ActualAugmentedComparisonFamily n s q (s*n) 1 α (augmentedSmoothOriginal P) (augmentedSignOriginal P),
      ∃g:α→AugmentedSamplingLabel m n s q,
        F.Ψ=Ψ∧F.B=samplingAnalyticBudget m n (s+q) P.b Q (augmentedRootBudget m n E)∧
        (∀z,F.bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        J.card≤(augmentedSampleCountPoly m n s q P.b).eval E*(r+1)∧
        (∀z,g z∈J)∧
        ∀B∈J,∃S:Set (Ambient m),∃W:Ambient m→Fin (s*n+q)→Ambient n,
          GroupCarrier ((augmentedSampleCarrierPoly m n s q P.b).eval E) m S W∧
          ∀z,g z=B→P.y z∈S∧W (P.y z)=Fin.addCases (F.w z) (F.signAt z):=by
  obtain ⟨J,hJC,hJP,hCov⟩:=actual_sampling_marker_roster P.V P.S P.X P.A P.hAS P.hAD P.hA
    P.y P.hy P.a P.c P.D P.hac P.hDom P.hX P.Aleft P.Aright P.hLeft P.hRight P.hLS P.hLD P.hRS P.hRD P.hLa P.hRc R hFin
  choose e he hρ hEq hDist using hNearest
  choose name hName hN using fun z=>hCov z (e z) (he z)
  let D:=augmentedRootBudget m n E
  let P':=P.rebudget (augmentedRootBudget_ge m n E)
  have hQ':P'.K≤((Q.eval D:ℕ):ℝ):=hQ.trans (by exact_mod_cast augmentedNatPoly_eval_mono Q (augmentedRootBudget_ge m n E))
  have hBound:(markerRootBudgetPoly m n).eval E+E+1=D:=by simp [D,augmentedRootBudget,samplingRootPoly]
  let G:↥J→SAExpr (m+1):=Subtype.val
  let nm:α→↥J:=fun z=>⟨name z,hName z⟩
  have hGS:∀k:↥J,(G k).size≤(physicalMarkHeightBudgetPoly m n (s+q)).eval D:=fun k=>
    (hJP k.val k.property).2.1.trans (hBound ▸ physicalMarkHeightBudgetPoly_ge_base m n (s+q) D)
  have hGD:∀k:↥J,(G k).degree≤(physicalMarkHeightBudgetPoly m n (s+q)).eval D:=fun k=>
    (hJP k.val k.property).2.2.trans (hBound ▸ physicalMarkHeightBudgetPoly_ge_base m n (s+q) D)
  obtain ⟨F,g,L,hΨF,hB,hBad,hLC,hLg,hGeo⟩:=actual_augmented_named_family Ψ hΨ P' Q hQ' R G
    (fun k=>(hJP k.val k.property).1) hGS hGD nm e hN hρ hEq hDist
  let J' := Finset.univ.biUnion L
  refine ⟨J',F,g,hΨF,hB,hBad,?_,fun z=>Finset.mem_biUnion.mpr ⟨nm z,Finset.mem_univ _,hLg z⟩,?_⟩
  · have hL:J'.card≤J.card*(augmentedNamedCountPoly m n s q P.b).eval D:=by
      apply Finset.card_biUnion_le.trans
      apply (Finset.sum_le_sum (fun k _=>hLC k)).trans_eq
      change ∑_∈(Finset.univ:Finset (↥J)),(augmentedNamedCountPoly m n s q P.b).eval D=J.card* (augmentedNamedCountPoly m n s q P.b).eval D
      simp
    have hJ:J.card≤(2*(s+q)*r+2)*D:=by rwa [hBound] at hJC
    apply (hL.trans (Nat.mul_le_mul_right _ hJ)).trans
    simp only [augmentedSampleCountPoly,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp]
    change (2*(s+q)*r+2)*D*(augmentedNamedCountPoly m n s q P.b).eval D≤
      (2*(s+q)+2)*D*(augmentedNamedCountPoly m n s q P.b).eval D*(r+1)
    calc
      _≤((2*(s+q)+2)*(r+1))*D*(augmentedNamedCountPoly m n s q P.b).eval D:=by
        gcongr
        nlinarith
      _=_:=by ring
  · intro B hB'
    obtain ⟨k,hk,hm⟩:=Finset.mem_biUnion.mp hB'
    obtain ⟨S,W,hS,hW⟩:=hGeo B ⟨k,hm⟩
    exact ⟨S,W,by rw [augmentedSampleCarrierPoly,Polynomial.eval_comp];exact hS,hW⟩

end
end R604
