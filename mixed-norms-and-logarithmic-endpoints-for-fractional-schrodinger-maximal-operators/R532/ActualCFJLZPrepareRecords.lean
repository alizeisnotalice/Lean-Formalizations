module
public import R532.ActualCFJLZInductionSelection

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def inductionTubeMass (d:ℝ)(o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(K V ω:ℝ)(φ:ℝ→ℝ)(N:ℕ):ℕ→Plane→ℝ:=
  if d<3/2 then cfjlzRetainedMass o T h (K^2/T.H) V ω φ else cfjlzWeightedMass T h (K^2/T.H) φ N

def inductionHeavyNodes (d:ℝ)(o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(K V ω δ τ:ℝ)(φ:ℝ→ℝ)(N:ℕ)(z:Plane):Finset FrequencyNode:=
  firstHeavyNodes T T.freqKeys BetaFrequencyTree.freqLeaf
    (inductionTubeMass d o T h K V ω φ N) (d/3) (T.H^(-2*(d/3)+δ)) (T.H^(-(τ/100))) z

def InductionRecordGood (d:ℝ)(o:Plane)(T:BetaFrequencyTree)(h:ℝ→ℂ)(K V ω δ τ:ℝ)(φ:ℝ→ℝ)(N:ℕ)
    (u v p lam:ℝ)(z:Plane):Prop:=
  ∃R:Finset FrequencyNode,
    (∀I∈R,T.validNode I)∧(↑R:Set FrequencyNode).PairwiseDisjoint T.nodeInterval∧
    (R.card:ℝ)≤K^(u/4)∧
    (∑I∈R,‖actualPhaseEvolution φ h (fun ξ=>(treePartitionMultiplier T I ξ:ℂ)) z‖)≤2*K^(-p)*lam∧
    (∑I∈(inductionHeavyNodes d o T h K V ω δ τ φ N z).filter (fun I=>∀J∈R,¬T.ancestor I J),T.intervalScore φ h I z)≤K^(-v)*lam

/-- Genuine positive-dimensional point-selection stage (Lemmas 2.4/5 and
Proposition 2.6), on the exact literal packet-derived masses. Here the
selected set E and its proven dimension growth are inputs from Lemma 2.4;
the only external estimates are the two exact Lemma 2.3 instances and B(D). -/
theorem cfjlz_prepare_records
    (L:ℕ)(hL:2≤L)(d η25 τ δ ζ ω b₀ Cg c V cI25 δmax25:ℝ)
    (hd:0<d)(hd3:d≤3/2)(hη25:η25≤d/3)(hτ25:τ<η25^3)
    (hDisc:0<9-2*(d/3)+δ-τ)(hGain:2*ω+ζ+2*η25+3*τ/2<δ)
    (hζ:ζ=τ/200)(hb₀:0<b₀)(hCg:0<Cg)(hc:0<c)(hV:0≤V)(hω:0≤ω)(hcI25:0<cI25)(hδmax25:0<δmax25)
    (hInc25:CFJLZIncidenceUniform d η25 V δmax25 cI25)
    (N:ℕ)(hN:20≤ω*N)
    (a D γ₁ b₁ e Cb:ℝ)(ha:1<a)(ha':a<5/4)(hD:0≤D)(hγ₁:0<γ₁)(hγ₁':4*γ₁<1/2)
    (hb₁:0<b₁)(he:0<e)(he1:e≤1)(hCb:0≤Cb)
    (hGap₁:20<100*(1/2-4*γ₁))(hGap₂:100*(4*γ₁)<e)
    (Cphase Ctest:ℕ→ℝ)(hCphase:∀j,0≤Cphase j)(hCtest:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)(hCV:Cphase 1≤V)
    (hBroad:ActualBroadBound a D γ₁ b₁ Cb Cphase Ctest c)
    (θ η η' δmax cInc v c₀ F:ℝ)(mCover:ℕ)
    (hη:0<η)(hη':0<η')(hηle:η'≤η)(hηa:η'≤(b₀*τ/4)*η)
    (hδmax:0<δmax)(hδmax1:δmax≤1)(hSep₀:10*δmax≤88*c/12)
    (hθ:0<θ)(hθgap:θ<(b₀*τ/4)*η'^3)(hE:2*η'<2*e)(hcInc:0<cInc)
    (hF:1≤F)(hFδ:1≤F*δmax)(hmCover:1+V≤mCover)
    (hInc₁:CFJLZIncidenceUniform 1 η' V δmax cInc)(hInc₂:CFJLZIncidenceUniform d η' V δmax cInc)
    (hτ:0<τ)(hev:5*e+2*v≤6*e)(hv:v<14)(hGap:6*e+2*c₀<29*b₀*τ/120)
    (γ b u p:ℝ)(hγ:η<γ)(hb:b<θ/η)(hu:η<u/4)(hp:0<p)(hps:p<θ*γ/η):
    ∃Cparent:ℕ→ℝ,(∀j,0<Cparent j)∧∀ᶠK:ℝ in atTop,
      ∀(T:BetaFrequencyTree),T.branching=L→K^b₀/(L:ℝ)≤T.H→T.H≤K→
      ∀(μ:Measure Plane)[IsFiniteMeasure μ](o:Plane),o.2=0→
      (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
      ∀(E:Set Plane)(M P:ℝ),0<M→0<P→MeasurableSet E→E⊆halfOpenSquare o (K^2)→
      μ.real E≤M→M/P≤μ.real E→P≤T.H^ζ→4*P≤(Real.log (2*K))^2→
      (∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤Cg*M*T.H^ζ*(l/K^2)^d)→
      ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
      Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
      ∀lam:ℝ,K^(-5:ℝ)≤lam→
      E⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Cparent→
      (∀z∈E,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam)→
      K^(D-2*c₀)<lam^2*(μ.real E)^(2/3:ℝ)→
      ∃A⊆E,MeasurableSet A∧M/(2*P)≤μ.real A∧0<μ.real A∧
        ∀z∈A,InductionRecordGood d o T h K V ω δ τ φ N u v p lam z:=by
  have hLr:2≤(L:ℝ):=by exact_mod_cast hL
  have hβ:0≤d/3:=by positivity
  have hβ2:d/3≤1/2:=by linarith
  have hβd:d/3≤min d (2-d):=le_min (by linarith) (by linarith)
  have h25:=actual_CFJLZ_lemma25_physical L hL d η25 τ δ ζ ω b₀ Cg 1 c V cI25 δmax25 hd hd3 hη25 hτ25 hDisc hGain hb₀ hCg
    (by norm_num) hc hV hω hcI25 hδmax25 hInc25 N hN Cphase hCV
  obtain ⟨Cparent,hCP,h26⟩:=actual_CFJLZ_prop26_of_incidence a D γ₁ b₁ e Cb ha ha' hD hγ₁ hγ₁' hb₁ he he1 hCb hGap₁ hGap₂
    Cphase Ctest c hCphase hCtest hC₀ hC₁ hBroad L (d/3) d τ θ η η' δmax 1 1 Cg v b₀ c₀ L cInc V F mCover
    (by linarith) hβ hβ2 hβd (by ring) hη hη' hηle hηa hδmax hδmax1 hc hSep₀ hθ hθgap (by norm_num) (by norm_num) hCg
    hE hcInc hF hFδ hmCover hCV hInc₁ hInc₂ hτ hb₀ (by linarith) hev hv hGap γ b u p hγ hb hu hp hps
  refine ⟨Cparent,hCP,?_⟩
  filter_upwards [h25,h26,eventually_ge_atTop (2:ℝ)] with K h25 h26 hK
    T hTL hHlb hHK μ _ o ho hMu E M P hM hP hEM hSub hEMu hMass hPH hPq hGrowth φ h hφM hφ hh hLp hEn hSupp lam hLam hParent hAmp hLarge
  let W:=K^2/T.H
  have hW:0<W:=by unfold W;positivity [T.H_pos,show 0<K by linarith]
  let data:=inductionTubeMass d o T h K V ω φ N
  let Λ:=T.H^(-2*(d/3)+δ)
  have hΛ:0<Λ:=Real.rpow_pos_of_pos T.H_pos _
  have hdata:∀i∈T.freqKeys,∀z,0≤data i z:=by
    intro i hi z
    unfold data inductionTubeMass
    split_ifs
    · exact cfjlzRetainedMass_nonneg _ _ _ _ _ _ _ _ _
    · exact cfjlzWeightedMass_nonneg T h hW φ N i z
  have hdataM:∀i∈T.freqKeys,Measurable (data i):=by
    intro i hi
    unfold data inductionTubeMass
    split_ifs
    · exact cfjlzRetainedMass_measurable o T h hW V ω φ i
    · exact cfjlzWeightedMass_measurable T h W φ N i
  let B₁:=E∩{z|Λ*T.H^(-τ)<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf data (d/3) Λ T.depth 0 z}
  let E':=E\B₁
  have hB₁:MeasurableSet B₁:=hEM.inter (measurableSet_lt measurable_const (betaTreeMassWeight_measurable T T.freqKeys BetaFrequencyTree.freqLeaf data (d/3) Λ hdataM _ _).2)
  have hE':MeasurableSet E':=hEM.diff hB₁
  have hEpos:0<μ.real E:=(div_pos hM hP).trans_le hMass
  have hHlb':K^b₀≤(L:ℝ)*T.H:=by
    have H:K^b₀≤T.H*(L:ℝ):=(div_le_iff₀ (show 0<(L:ℝ) by linarith)).mp hHlb
    linarith only [H,show T.H*(L:ℝ)=(L:ℝ)*T.H by ring]
  have hBad1:μ.real B₁<M/(Real.log (2*K))^2:=h25 T hTL hHlb' hHK μ o E M hM hEM hSub hGrowth h hh hLp (by simpa using hEn) φ hφ
  have hRoot:∀z∈E',betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf data (d/3) Λ T.depth 0 z≤T.H^(-τ)*Λ:=by
    intro z hz
    have H: ¬Λ*T.H^(-τ)<betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf data (d/3) Λ T.depth 0 z:=fun H=>hz.2 ⟨hz.1,H⟩
    simpa only [mul_comm] using le_of_not_gt H
  obtain ⟨DN,hDN,hDNM,hDNeq,hCount,hAnc⟩:=firstHeavy_actual_counts T T.freqKeys BetaFrequencyTree.freqLeaf data (d/3) Λ τ hΛ hτ hdata hdataM E' hE' hRoot
  have hGrowth':∀x l,K≤l→l≤K^2→μ.real (E∩closedSquare x l)≤Cg*μ.real E*T.H^(τ/100)*(l/K^2)^d:=by
    intro x l hl hl'
    have h1:M≤μ.real E*P:=(div_le_iff₀ hP).mp hMass
    have h2:M*T.H^ζ≤μ.real E*T.H^(τ/100):=by
      calc
        _≤(μ.real E*P)*T.H^ζ:=mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg T.H_pos.le _)
        _≤(μ.real E*T.H^ζ)*T.H^ζ:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPH measureReal_nonneg) (Real.rpow_nonneg T.H_pos.le _)
        _=_:=by rw [mul_assoc,←Real.rpow_add T.H_pos,show ζ+ζ=τ/100 by linarith]
    exact (hGrowth x l hl hl').trans (by
      have H:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hCg.le) (Real.rpow_nonneg (div_nonneg (show 0≤l by linarith) (sq_nonneg K)) d)
      nlinarith only [H])
  let R₀:=|o.1|+K^2
  have hR₀:0≤R₀:=by unfold R₀;positivity
  have hTime:∀z∈E,|z.2|≤K^2:=by
    intro z hz
    have H:=hSub hz
    have H':0≤z.2∧z.2<K^2:=by simpa [halfOpenSquare,ho] using H.2
    rw [abs_of_nonneg H'.1]
    exact H'.2.le
  have hBound:∀z∈E,|z.1|≤R₀∧|z.2|≤R₀:=by
    intro z hz
    have H:= (hSub hz).1
    have H':|z.1-o.1|≤K^2:=abs_le.mpr ⟨by linarith only [H.1,sq_nonneg K],by linarith only [H.2]⟩
    refine ⟨?_,(hTime z hz).trans (by unfold R₀;linarith [abs_nonneg o.1])⟩
    calc
      _=|z.1-o.1+o.1|:=by ring_nf
      _≤|z.1-o.1|+|o.1|:=abs_add_le _ _
      _≤_:=by unfold R₀;linarith
  obtain ⟨B₂,hB₂sub,hB₂,hBad2,R,hRM,hRec⟩:=h26 (by linarith) T (by exact_mod_cast hTL.le) hHK hHlb μ E E' hEM hE'
    diff_subset o hSub hEpos R₀ lam hR₀ hLam hBound hTime hMu hGrowth' DN hDN (fun I _=>hDNM I)
    (fun z hz r hr=>by simpa using hCount z hz r hr) (fun z hz r hr J hJ hrJ=>by simpa using hAnc z hz r hr J hJ hrJ)
    φ hφM hφ h hh hLp hEn hSupp (diff_subset.trans hParent) (fun z hz=>(hAmp z hz.1).2) hLarge
  let A:=E'\B₂
  have hBad2':μ.real B₂≤M/(Real.log (2*K))^2:=hBad2.le.trans (div_le_div_of_nonneg_right hEMu (sq_nonneg _))
  have hLog:0<(Real.log (2*K))^2:=sq_pos_of_pos (Real.log_pos (by linarith))
  have hAMass:=selection_mass_shrink μ E B₁ B₂ hEM hB₁ hB₂ M P _ hM hP hLog hMass hBad1.le hBad2' hPq
  refine ⟨A,diff_subset.trans diff_subset,hE'.diff hB₂,hAMass,(div_pos hM (by positivity)).trans_le hAMass,?_⟩
  intro z hz
  obtain ⟨hR,hDis,hCard,hSmall,hScore⟩:=hRec z hz
  rw [hDNeq z hz.1] at hScore
  exact ⟨R z,hR,hDis,hCard,hSmall,hScore⟩

end R532.CFJLZSelection
