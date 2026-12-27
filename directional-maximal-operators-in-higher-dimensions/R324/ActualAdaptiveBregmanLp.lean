module

public import R324.ActualAngularJumpCost
public import R324.ActualFrameOrlicz
public import R324.ActualAngularAtomCosts
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import R324.FiniteAveragePower

/-! ## R324.ActualAngularTailCutoff -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def angularPiece {n:ℕ}(K:Circle→ℂ):Option (Fin n)→Circle→ℂ
  | none=>angularAtom K (angularLowBand K)
  | some m=>angularAtom K (angularDyadicBand K m.1)
lemma angularPiece_measurable {K:Circle→ℂ}(hmK:Measurable K){n:ℕ}(i:Option (Fin n)):
    Measurable (angularPiece K i):=by
  cases i with
  | none=>exact angularAtom_measurable hmK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_measurable hmK (angularDyadicBand_measurable hmK m.1)
lemma angularPiece_integrable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb){n:ℕ}(i:Option (Fin n)):
    Integrable (angularPiece K i) circleProb:=by
  cases i with
  | none=>exact angularAtom_integrable hK (angularLowBand_measurable hmK)
  | some m=>exact angularAtom_integrable hK (angularDyadicBand_measurable hmK m.1)

lemma FourierFunctionClass.ext_of_fourier {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g)
    (h:∀ξ,𝓕 f ξ=𝓕 g ξ):f=g:=by
  have he:𝓕 f=𝓕 g:=funext h
  funext x
  calc
    f x=𝓕⁻ (𝓕 f) x:=(congrFun (hf.continuous.fourierInv_fourier_eq hf.integrable hf.fourier) x).symm
    _=𝓕⁻ (𝓕 g) x:=by rw [he]
    _=g x:=congrFun (hg.continuous.fourierInv_fourier_eq hg.integrable hg.fourier) x

lemma annularTail_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(ξ:Plane):
    𝓕 (annularTail K S l f) ξ=(∑j∈S.filter (fun j=>l ≤ j),actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 f ξ:=
  dyadicAnnuliSum_fourier hmK hK _ hf.continuous.measurable hf.integrable ξ

lemma actual_annularTail_cutoff_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:ℤ)(n:ℕ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    annularTail (angularAtom K (angularCutoff K n)) S l f x=
      ∑i:Option (Fin n),annularTail (angularPiece K i) S l f x:=by
  let Q:=angularAtom K (angularCutoff K n)
  have hmQ:=angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:=angularAtom_integrable hK (angularCutoff_measurable hmK n)
  have hC:∀i:Option (Fin n),FourierFunctionClass (annularTail (angularPiece K i) S l f):=
    fun i=>hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S l
  apply congrFun (FourierFunctionClass.ext_of_fourier (hf.annularTail hmQ hQ S l)
    (FourierFunctionClass.sum Finset.univ _ (fun i _=>hC i)) _)
  intro ξ
  rw [annularTail_fourier hmQ hQ S l hf ξ,
    actual_fourier_sum Finset.univ _ (fun i _=>(hC i).integrable)]
  simp_rw [annularTail_fourier (angularPiece_measurable hmK _) (angularPiece_integrable hmK hK _) S l hf ξ]
  rw [←Finset.sum_mul,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fintype.sum_option]
  change actualAnnularSymbol Q ((2:ℝ)^j) ξ=actualAnnularSymbol (angularAtom K (angularLowBand K)) ((2:ℝ)^j) ξ+
    ∑m:Fin n,actualAnnularSymbol (angularAtom K (angularDyadicBand K m.1)) ((2:ℝ)^j) ξ
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) ((2:ℝ)^j) ξ) n]
  exact actualAnnularSymbol_sum_cutoff hmK hK n _ _

lemma angularAtom_mass_le_total {K:Circle→ℂ}(hK:Integrable K circleProb){E:Set Circle}(hmE:MeasurableSet E):
    angularAtomMass K E≤∫z,‖K z‖ ∂circleProb:=by
  unfold angularAtomMass
  apply integral_mono (hK.indicator hmE).norm hK.norm
  intro z
  by_cases hz:z∈E <;> simp [hz]
lemma annularSymbol_cutoff_uniform {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (n:ℕ)(R:ℝ)(ξ:Plane):
    ‖actualAnnularSymbol (angularAtom K (angularCutoff K n)) R ξ‖≤2*(∫z,‖K z‖ ∂circleProb):=by
  let E:=angularCutoff K n
  have hmE:=angularCutoff_measurable hmK n
  have hQ:=angularAtom_integrable hK hmE
  have hmQ:=angularAtom_measurable hmK hmE
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero hmQ hQ (angularAtom_zero hK hmE),norm_zero]
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
  exact (annularSymbol_uniform hmQ hQ (R:=R) (norm_pos_iff.mpr hξ)).trans <|
    (angularAtom_L1 hK hmE).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (angularAtom_mass_le_total hK hmE) (by norm_num)))

/-- Actual cutoff family converges pointwise on all genuine Fourier-L1
test functions, by exact angular-symbol convergence and inversion. -/
theorem actual_annularTail_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(l:ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(x:Plane):
    Tendsto (fun n=>annularTail (angularAtom K (angularCutoff K n)) S l f x) atTop (𝓝 (annularTail K S l f x)):=by
  let Q:ℕ→Circle→ℂ:=fun n=>angularAtom K (angularCutoff K n)
  let B:ℝ:=S.card*(2*(∫z,‖K z‖ ∂circleProb))
  have hmQ:∀n,Measurable (Q n):=fun n=>angularAtom_measurable hmK (angularCutoff_measurable hmK n)
  have hQ:∀n,Integrable (Q n) circleProb:=fun n=>angularAtom_integrable hK (angularCutoff_measurable hmK n)
  apply actual_fourier_dominated_pointwise_limit _ _ (fun n=>hf.annularTail (hmQ n) (hQ n) S l)
    (hf.annularTail hmK hK S l) (fun ξ=>B*‖𝓕 f ξ‖) (hf.fourier.norm.const_mul B) _ _ x
  · intro n ξ
    rw [annularTail_fourier (hmQ n) (hQ n) S l hf ξ,norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun j _=>annularSymbol_cutoff_uniform hmK hK n ((2:ℝ)^j) ξ)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  · intro ξ
    simp_rw [annularTail_fourier (hmQ _) (hQ _) S l hf ξ,annularTail_fourier hmK hK S l hf ξ]
    exact (tendsto_finsetSum _ (fun j _=>actualAnnularSymbol_cutoff_tendsto hmK hK hZero ((2:ℝ)^j) ξ)).mul_const (𝓕 f ξ)
end
end R324

end

/-! ## R324.ActualLlogLAnnularTailJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def angularPieceJumpBudget {n:ℕ}(K:Circle→ℂ)(J:ℝ):Option (Fin n)→ℝ
  | none=>7*offsetSumBudget 0 8 J
  | some m=>7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J
lemma angularPieceJumpBudget_pos {n:ℕ}(K:Circle→ℂ){J:ℝ}(hJ:0<J)(i:Option (Fin n)):
    0<angularPieceJumpBudget K J i:=by
  cases i with
  | none=>unfold angularPieceJumpBudget offsetSumBudget; positivity
  | some m=>
    unfold angularPieceJumpBudget offsetSumBudget
    have h:=angularJumpAtomA_pos K m.1
    positivity

def angularTotalJumpBudget (K:Circle→ℂ)(J:ℝ):ℝ:=
  42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*
    (2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64))

lemma angularPieceJumpBudget_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤){J:ℝ}(hJ:0<J)(n:ℕ):
    ∑i:Option (Fin n),angularPieceJumpBudget K J i≤ angularTotalJumpBudget K J:=by
  rw [Fintype.sum_option]
  change 7*offsetSumBudget 0 8 J+
    ∑m:Fin n,7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J) n]
  have h1:∀m:ℕ,7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J≤
      (42000*J*(14+annularGeom.toReal))*((m+1:ℝ)*angularJumpAtomA K m):=by
    intro m
    unfold offsetSumBudget
    push_cast
    have hA:=angularJumpAtomA_pos K m
    have hm:0≤(m:ℝ):=by positivity
    have hg:0≤ annularGeom.toReal:=ENNReal.toReal_nonneg
    have he:2+3*(4*(m:ℝ)+4)+annularGeom.toReal≤(14+annularGeom.toReal)*(m+1):=by
      nlinarith only [hm,hg,mul_nonneg hm hg]
    calc
      _=(42000*J*angularJumpAtomA K m)*(2+3*(4*(m:ℝ)+4)+annularGeom.toReal):=by ring
      _≤(42000*J*angularJumpAtomA K m)*((14+annularGeom.toReal)*(m+1)):=mul_le_mul_of_nonneg_left he (by positivity)
      _=_:=by ring
  refine (add_le_add_right (Finset.sum_le_sum (fun m _=>h1 m)) _).trans ?_
  rw [←Finset.mul_sum]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (angularJumpAtom_weighted_sum hmK hK hFin n) (by positivity)) _).trans_eq ?_
  unfold angularTotalJumpBudget offsetSumBudget
  push_cast
  ring

theorem actual_angular_cutoff_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail
      (angularAtom K (angularCutoff K n)) S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=angularPieceJumpBudget K J
  have hw:∀i,0<w i:=angularPieceJumpBudget_pos K hJ
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),∀u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,
      (finiteJumpCount (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w i)^2):=by
    intro i u hu
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget 0 8 J)^2≤(7*offsetSumBudget 0 8 J)^2
      nlinarith only [sq_nonneg (offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2
      nlinarith only [sq_nonneg (offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw hW rfl hlam hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hW.le (angularPieceJumpBudget_sum hmK hK hFin hJ n) 2) (by norm_num)))

/-- Full genuine planar L² long jump of arbitrary measurable mean-zero
LlogL circle kernel, all finite dyadic annuli and increasing samples;
unit modular at scale 1 need not be bounded by 1, only finite. -/
theorem actual_LlogL_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_angular_cutoff_annularTail_jump_L2 hmK hK hFin S n l hl hf hJ hlam hBudget)
end
end R324

end

/-! ## R324.ActualMonotoneJumpReindex -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Non-strict monotone reindex, repetitions cause no additional
positive-threshold jumps. Injection is only on genuine jump pairs. -/
lemma finiteJumpCount_monotone_subsequence (a:Time N→E)(e:Time M→Time N)(he:Monotone e)
    {lam:ℝ}(hlam:0<lam):
    finiteJumpCount (fun i=>a (e i)) lam≤ finiteJumpCount a lam:=by
  classical
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  have hStrict:∀p∈S,e p.1<e p.2:=by
    intro p hp
    refine lt_of_le_of_ne (he (hJ.1.1 p hp).le) ?_
    intro h
    have hh:=hJ.2 p hp
    change lam<‖a (e p.2)-a (e p.1)‖ at hh
    rw [h,sub_self,norm_zero] at hh
    exact (not_lt_of_ge hlam.le) hh
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:∀p∈S,∀q∈S,g p=g q→p=q:=by
    intro p hp q hq heq
    by_contra hn
    have h1:e p.1=e q.1:=congrArg Prod.fst heq
    have h2:e p.2=e q.2:=congrArg Prod.snd heq
    rcases hJ.1.2 p hp q hq hn with h|h
    · exact (not_le_of_gt (hStrict p hp)) (h1 ▸ he h)
    · exact (not_le_of_gt (hStrict q hq)) (h1.symm ▸ he h)
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hStrict q hq
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      exact (hJ.1.2 p' hp' q' hq' (fun h=>hpq (congrArg g h))).imp (fun h=>he h) (fun h=>he h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injOn hg]
  exact finiteJumpCount_ge hT
end
end R324

end

/-! ## R324.ActualAnnularMonotoneJump -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2100000

theorem actual_LlogL_annularTail_jump_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_right (show (i.1:ℤ)<(j.1:ℤ) by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤ l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤ M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have he:Monotone e:=by
    intro i j hij
    exact Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_jump_L2 hmK hK hZero hFin S L hL hf hJ hlam hBudget
  apply le_trans _ h
  apply mul_le_mul_right
  apply lintegral_mono
  intro x
  have hh:=finiteJumpCount_monotone_subsequence (fun i=>annularTail K S (L i) f x) e he hlam
  simp_rw [hEq] at hh
  change (finiteJumpCount (fun i=>annularTail K S (l i) f x) lam:ℝ≥0∞)≤(finiteJumpCount (fun i=>annularTail K S (L i) f x) lam:ℝ≥0∞)
  exact_mod_cast hh
end
end R324

end

/-! ## R324.ActualPlanarAllRadiiJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def longUnitJumpBudget:ℝ:=42000*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64))
lemma longUnitJumpBudget_pos:0<longUnitJumpBudget:=by
  unfold longUnitJumpBudget
  have h:=Real.log_pos (by norm_num:1<(2:ℝ))
  positivity
lemma angularTotalJumpBudget_unit {K:Circle→ℂ}(hMod:orliczModular circleProb K 1≤1){J:ℝ}(hJ:0<J):
    angularTotalJumpBudget K J≤ longUnitJumpBudget*J:=by
  have hM: (orliczModular circleProb K 1).toReal≤1:=by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hMod
  unfold angularTotalJumpBudget longUnitJumpBudget
  have hlog:=Real.log_pos (by norm_num:1<(2:ℝ))
  have h:=mul_le_mul_of_nonneg_left hM (show 0≤2*(1+(Real.log 2)⁻¹) by positivity)
  calc
    _≤42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*(2*(1+(Real.log 2)⁻¹)+64)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left (h.trans_eq (mul_one _)) _) (by positivity)) _
    _=_:=by ring

def planarUnitJumpBudget:ℝ≥0∞:=4*(ENNReal.ofReal (48*longUnitJumpBudget^2)+5*shortUnitBudget^2)
lemma planarUnitJumpBudget_finite:planarUnitJumpBudget≠⊤:=by
  unfold planarUnitJumpBudget
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)))⟩

/-- Genuine all finite positive radial samples, arbitrary monotone
(not just dyadic), actual mean-zero unit LlogL kernel, Schwartz data.
Long heat-offset argument and short radial square budget are combined
with the exact same physical outer truncation radius. -/
theorem actual_planar_unit_jump_all_radii_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤ R)
    (f:SchwartzMap Plane ℂ){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  have hf:=fourierFunction_schwartz f
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤ B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤ b:=show k i+1≤ k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (long x) (lam/2):ℝ≥0∞)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=jumpCount_ennreal_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK f.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK f.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK f.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hNeg:∀x,finiteJumpCount (fun i=>-short x i) (lam/2)=finiteJumpCount (short x) (lam/2):=by
    intro x
    unfold finiteJumpCount
    congr 1
    apply Finset.filter_congr
    intro T hT
    unfold FiniteJumpFamily
    simp_rw [show ∀a b:ℂ,-a- -b=-(a-b) by intro a b;ring,norm_neg]
  let c:=ENNReal.ofReal ((lam/2)^2)
  have hPt:∀x,c*(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)≤ c*U x+5*V x:=by
    intro x
    rw [actual_radial_tail_jump_invariance hmK hK f.continuous.measurable hM x r hr hr0 R B hR hB lam]
    simp_rw [he]
    have h:=finiteJumpCount_add (long x) (fun i=>-short x i) (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring,hNeg x] at h
    have h':(finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
      U x+(finiteJumpCount (short x) (lam/2):ℝ≥0∞):=by
      change (finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (long x) (lam/2):ℝ≥0∞)+(finiteJumpCount (short x) (lam/2):ℝ≥0∞)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h)
    refine (mul_le_mul_right h' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (actual_shortError_jump_pointwise hmK hK f.continuous.measurable hM r hr hr0 S hS x (show 0<lam/2 by positivity)) _
  have hMe:Measurable (fun x:Plane=>(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)):=by
    apply jumpCount_ennreal_measurable
    intro i
    simp_rw [actual_euclideanPlaneAnnulus_eq hmK hK f.continuous.measurable hM (hr0 i) (hR i)]
    exact (planeAnnulus_measurable hmK (f.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable) (r i) R).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).continuous.measurable
  have hJoin:c*(∫⁻x,(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      c*(∫⁻x,U x)+5*(∫⁻x,V x):=by
    rw [←lintegral_const_mul _ hMe,←lintegral_const_mul _ hU,←lintegral_const_mul _ hV,
      ←lintegral_add_left (f:=fun x=>c*U x) (measurable_const.mul hU) (fun x=>5*V x)]
    exact lintegral_mono hPt
  have hLong:c*(∫⁻x,U x)≤ ENNReal.ofReal (48*(longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_jump_L2_monotone hmK hK hZero hFin S k hk hf hJ (by positivity) hInput).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2) (by norm_num)))
  have hShort:(∫⁻x,V x)≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy hmK hZero hMod S f).trans (mul_le_mul_right hInput _)
  have hLambda:ENNReal.ofReal (lam^2)=4*c:=by
    unfold c
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hLambda,mul_assoc]
  refine (mul_le_mul_right hJoin 4).trans ((mul_le_mul_right (add_le_add hLong (mul_le_mul_right hShort 5)) 4).trans_eq ?_)
  have hE:ENNReal.ofReal (48*(longUnitJumpBudget*J)^2)=ENNReal.ofReal (48*longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitJumpBudget
  ring
end
end R324

end

/-! ## R324.ActualCircularEnergyParsevalClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Tonelli + actual Fourier squared identity, for continuous angular
averages of translates, at every real radius and all Schwartz input. -/
theorem actual_circular_energy_parseval_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {f:Plane→ℂ}(hf:FourierFunctionClass f)(R:ℝ):
    (∫⁻x,spatialCircularEnergy K R f x)=∫⁻ξ,frequencyCircularEnergy K R ξ*ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let A:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularConvolution K (R*p.2) f p.1‖^2)
  let B:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (R*p.2) p.1‖^2)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hM:Measurable (fun p:Plane×ℝ=>(R*p.2,p.1)):=(measurable_const.mul measurable_snd).prodMk measurable_fst
  have hmA:Measurable A:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmB:Measurable B:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularSymbol_joint_measurable hmK).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmBF:Measurable (fun p:Plane×ℝ=>B p*F p.1):=hmB.mul (hmF.comp measurable_fst)
  have hL:(∫⁻x,spatialCircularEnergy K R f x)=∫⁻t,∫⁻x,A (x,t) ∂volume ∂η:=by
    change (∫⁻x,∫⁻t,A (x,t) ∂η ∂volume)=_
    rw [←lintegral_prod _ hmA.aemeasurable,lintegral_prod_symm _ hmA.aemeasurable]
  have hR:(∫⁻ξ,frequencyCircularEnergy K R ξ*F ξ)=∫⁻t,∫⁻ξ,B (ξ,t)*F ξ ∂volume ∂η:=by
    change (∫⁻ξ,(∫⁻t,B (ξ,t) ∂η)*F ξ)=_
    have he:∀ξ:Plane,(∫⁻t,B (ξ,t) ∂η)*F ξ=∫⁻t,B (ξ,t)*F ξ ∂η:=by
      intro ξ
      exact (lintegral_mul_const _ (hmB.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [he]
    rw [←lintegral_prod _ hmBF.aemeasurable,lintegral_prod_symm _ hmBF.aemeasurable]
  rw [hL,hR]
  apply lintegral_congr
  intro t
  have hClass:FourierFunctionClass (circularConvolution K (R*t) f):=hf.shift circleProb hmK hK (circularShift_measurable _)
  have hEq:=fourierFunction_parseval hClass
  simp_rw [show ∀ξ,𝓕 (circularConvolution K (R*t) f) ξ=circularSymbol K (R*t) ξ*𝓕 f ξ by
    intro ξ;exact actual_shiftConvolution_fourier circleProb hmK hK (circularShift_measurable _) hf.continuous.measurable hf.integrable ξ,norm_mul,mul_pow] at hEq
  have hSym:Measurable (circularSymbol K (R*t)):=shiftMultiplier_measurable circleProb hmK (circularShift_measurable _)
  have hC:Measurable (circularConvolution K (R*t) f):=
    ((circularConvolution_joint_measurable hmK hf.continuous.measurable).comp (measurable_const.prodMk measurable_id))
  have hFm:Measurable (fun ξ:Plane=>‖𝓕 (f:Plane→ℂ) ξ‖^2):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2
  have hProd:Measurable (fun ξ:Plane=>ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=
    ((hSym.norm.pow_const 2).mul hFm).ennreal_ofReal
  have hAlin:(∫⁻x,A (x,t) ∂volume)=radialEnergyWeight t*(∫⁻x,ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=by
    change (∫⁻x:Plane,radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2) ∂(volume:Measure Plane))=_
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) (hC.norm.pow_const 2 |>.ennreal_ofReal)
  have hBlin:(∫⁻ξ,B (ξ,t)*F ξ ∂volume)=radialEnergyWeight t*(∫⁻ξ,ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=by
    have hEqPoint:∀ξ:Plane,B (ξ,t)*F ξ=radialEnergyWeight t*ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
      intro ξ
      unfold B F
      rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
    simp_rw [hEqPoint]
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) hProd
  rw [hAlin,hBlin,hEq]
end
end R324

end

/-! ## R324.ActualCircularEnergyClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
theorem actual_circular_spatial_energy_receiver_class {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f)(B:ℝ≥0∞)
    (hB:∀ξ:Plane,∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤ B):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ B*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:ℤ→Plane→ℝ≥0∞:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f
  let W:ℤ→Plane→ℝ≥0∞:=fun j=>frequencyCircularEnergy K ((2:ℝ)^j)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _
  have hW:∀j,Measurable (W j):=fun j=>frequencyCircularEnergy_measurable hmK _
  have hF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x,∑j∈S,E j x)≤_
  rw [lintegral_finsetSum S (fun j _=>hE j)]
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=fun j=>actual_circular_energy_parseval_class hmK hK hf _
  simp_rw [hEq]
  rw [←lintegral_finsetSum (f:=fun j ξ=>W j ξ*F ξ) S (fun j _=>(hW j).mul hF)]
  have hh:(∫⁻ξ,∑j∈S,W j ξ*F ξ)≤∫⁻ξ,B*F ξ:=by
    apply lintegral_mono
    intro ξ
    change (∑j∈S,W j ξ*F ξ)≤ B*F ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_left
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact hB ξ
  exact hh.trans_eq (by rw [lintegral_const_mul _ hF];unfold F;rw [←fourierFunction_parseval hf])
theorem actual_LlogL_unit_short_energy_class {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ){f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_circular_spatial_energy_receiver_class hmK hK S hf (shortUnitBudget^2)
  intro ξ
  have h:=actual_frequencyEnergyNorm_LlogL_budget hmK hK hZero S ξ
  have hB:shortModularBudget K≤ shortUnitBudget:=by
    unfold shortModularBudget shortUnitBudget
    apply mul_le_mul_right
    exact add_le_add_right (mul_le_of_le_one_right' hMod) _
  have hh:=ENNReal.rpow_le_rpow (h.trans hB) (by norm_num:0≤(2:ℝ))
  unfold frequencyEnergyNorm at hh
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hh
  simp_rw [frequencyCircularEnergy_eq K hmK] at hh
  simpa only [show shortUnitBudget^(2:ℝ)=shortUnitBudget^(2:ℕ) from ENNReal.rpow_natCast shortUnitBudget 2] using hh
end
end R324

end

/-! ## R324.ActualPlanarClassAllRadiiJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000
theorem actual_planar_unit_jump_all_radii_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤ R)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      planarUnitJumpBudget*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤ B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤ b:=show k i+1≤ k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (long x) (lam/2):ℝ≥0∞)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=jumpCount_ennreal_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hNeg:∀x,finiteJumpCount (fun i=>-short x i) (lam/2)=finiteJumpCount (short x) (lam/2):=by
    intro x
    unfold finiteJumpCount
    congr 1
    apply Finset.filter_congr
    intro T hT
    unfold FiniteJumpFamily
    simp_rw [show ∀a b:ℂ,-a- -b=-(a-b) by intro a b;ring,norm_neg]
  let c:=ENNReal.ofReal ((lam/2)^2)
  have hPt:∀x,c*(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)≤ c*U x+5*V x:=by
    intro x
    rw [actual_radial_tail_jump_invariance hmK hK hf.continuous.measurable hM x r hr hr0 R B hR hB lam]
    simp_rw [he]
    have h:=finiteJumpCount_add (long x) (fun i=>-short x i) (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring,hNeg x] at h
    have h':(finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
      U x+(finiteJumpCount (short x) (lam/2):ℝ≥0∞):=by
      change (finiteJumpCount (fun i=>long x i-short x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (long x) (lam/2):ℝ≥0∞)+(finiteJumpCount (short x) (lam/2):ℝ≥0∞)
      exact_mod_cast (by simpa only [sub_eq_add_neg] using h)
    refine (mul_le_mul_right h' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (actual_shortError_jump_pointwise hmK hK hf.continuous.measurable hM r hr hr0 S hS x (show 0<lam/2 by positivity)) _
  have hMe:Measurable (fun x:Plane=>(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞)):=by
    apply jumpCount_ennreal_measurable
    intro i
    simp_rw [actual_euclideanPlaneAnnulus_eq hmK hK hf.continuous.measurable hM (hr0 i) (hR i)]
    exact (planeAnnulus_measurable hmK (hf.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).symm.continuous.measurable) (r i) R).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2=>ℝ)).continuous.measurable
  have hJoin:c*(∫⁻x,(finiteJumpCount (fun i=>euclideanPlaneAnnulus K f (r i) R x) lam:ℝ≥0∞))≤
      c*(∫⁻x,U x)+5*(∫⁻x,V x):=by
    rw [←lintegral_const_mul _ hMe,←lintegral_const_mul _ hU,←lintegral_const_mul _ hV,
      ←lintegral_add_left (f:=fun x=>c*U x) (measurable_const.mul hU) (fun x=>5*V x)]
    exact lintegral_mono hPt
  have hLong:c*(∫⁻x,U x)≤ ENNReal.ofReal (48*(longUnitJumpBudget*J)^2):=
    (actual_LlogL_annularTail_jump_L2_monotone hmK hK hZero hFin S k hk hf hJ (by positivity) hInput).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)
        (angularTotalJumpBudget_unit hMod hJ) 2) (by norm_num)))
  have hShort:(∫⁻x,V x)≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_right hInput _)
  have hLambda:ENNReal.ofReal (lam^2)=4*c:=by
    unfold c
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hLambda,mul_assoc]
  refine (mul_le_mul_right hJoin 4).trans ((mul_le_mul_right (add_le_add hLong (mul_le_mul_right hShort 5)) 4).trans_eq ?_)
  have hE:ENNReal.ofReal (48*(longUnitJumpBudget*J)^2)=ENNReal.ofReal (48*longUnitJumpBudget^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitJumpBudget
  ring
end
end R324

end

/-! ## R324.ActualMollifiedCompactApprox -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators Convolution ContDiff
noncomputable section
set_option maxHeartbeats 2300000

def compactSmoothSchwartz (g:Plane→ℂ)(hc:ContDiff ℝ ∞ g)(hs:HasCompactSupport g):SchwartzMap Plane ℂ where
  toFun:=g
  smooth':=hc
  decay':=by
    intro k n
    let w:Plane→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ n g x‖
    have hW:Continuous w:=(continuous_norm.pow _).mul (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm
    have hC:HasCompactSupport w:=(hs.iteratedFDeriv (𝕜:=ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩:=hC.exists_bound_of_continuous hW
    exact ⟨C,fun x=>by simpa only [w,Real.norm_of_nonneg (by positivity:0≤‖x‖^k*‖iteratedFDeriv ℝ n g x‖)] using hC x⟩

def inputBump (n:ℕ):ContDiffBump (0:Plane) where
  rIn:=(1/((n:ℝ)+1))/2
  rOut:=1/((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=half_lt_self (by positivity)
def inputCutoff (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (Metric.closedBall (0:Plane) ((n:ℝ)+1)).indicator f
def inputMollified (f:Plane→ℂ)(n:ℕ):Plane→ℂ:=
  (inputBump n).normed volume ⋆[lsmul ℝ ℝ,volume] inputCutoff f n

lemma inputCutoff_measurable {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):Measurable (inputCutoff f n):=
  hmf.indicator Metric.isClosed_closedBall.measurableSet
lemma inputCutoff_bound {f:Plane→ℂ}{M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    ‖inputCutoff f n x‖≤ M:=by
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1)
  · simpa [hx] using hM x
  · simpa [hx] using (norm_nonneg (f x)).trans (hM x)
lemma inputCutoff_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputCutoff f n):=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) (Set.support_indicator_subset)
lemma inputCutoff_integrable {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):
    Integrable (inputCutoff f n):=by
  rw [inputCutoff,integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact (integrableOn_const (C:=M) (isCompact_closedBall (0:Plane) ((n:ℝ)+1)).measure_lt_top.ne).mono'
    hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
lemma inputMollified_smooth {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):
    ContDiff ℝ ∞ (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.contDiff_convolution_left _ (inputBump n).contDiff_normed
    (inputCutoff_integrable hmf hM n).locallyIntegrable
lemma inputMollified_compact (f:Plane→ℂ)(n:ℕ):HasCompactSupport (inputMollified f n):=
  (inputBump n).hasCompactSupport_normed.convolution _ (inputCutoff_compact f n)

def inputMollifiedSchwartz {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ):SchwartzMap Plane ℂ:=
  compactSmoothSchwartz (inputMollified f n) (inputMollified_smooth hmf hM n) (inputMollified_compact f n)
lemma inputMollifiedSchwartz_eq {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    inputMollifiedSchwartz hmf hM n x=inputMollified f n x:=rfl

def inputBumpMeasure (n:ℕ):Measure Plane:=
  volume.withDensity (fun x=>ENNReal.ofReal ((inputBump n).normed volume x))
instance inputBumpMeasure_probability (n:ℕ):IsProbabilityMeasure (inputBumpMeasure n):=by
  constructor
  unfold inputBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((inputBump n).integrable_normed (μ:=volume))
      (Eventually.of_forall ((inputBump n).nonneg_normed (μ:=volume))),(inputBump n).integral_normed (μ:=volume),ENNReal.ofReal_one]

lemma inputMollified_eq_prob (f:Plane→ℂ)(n:ℕ)(x:Plane):
    inputMollified f n x=∫z,inputCutoff f n (x-z) ∂inputBumpMeasure n:=by
  unfold inputMollified inputBumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((inputBump n).continuous_normed.measurable.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((inputBump n).nonneg_normed (μ:=volume) _)]
  rfl
lemma inputMollified_bound {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(n:ℕ)(x:Plane):
    ‖inputMollified f n x‖≤ M:=by
  rw [inputMollified_eq_prob]
  have hm:Measurable (fun z=>inputCutoff f n (x-z)):=
    (inputCutoff_measurable hmf n).comp (measurable_const.sub measurable_id)
  have hi:Integrable (fun z=>inputCutoff f n (x-z)) (inputBumpMeasure n):=(integrable_const M).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z=>inputCutoff_bound hM n (x-z))
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (integrable_const M) (fun z=>inputCutoff_bound hM n (x-z))).trans_eq (by simp))

/-- Genuine a.e. convergence of uniformly bounded smooth compact
mollifications of arbitrary bounded measurable input; cutoff does not
affect any fixed shrinking mollification neighborhood eventually. -/
theorem actual_inputMollified_ae_tendsto {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    ∀ᵐx:Plane∂volume,Tendsto (fun n=>inputMollified f n x) atTop (𝓝 (f x)):=by
  have hLoc:LocallyIntegrable f volume:=by
    rw [locallyIntegrable_iff]
    intro S hS
    exact (integrableOn_const (C:=M) hS.measure_lt_top.ne).mono' hmf.aestronglyMeasurable.restrict (Eventually.of_forall hM)
  have hr:Tendsto (fun n=>(inputBump n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hr2:∀ᶠn in (atTop:Filter ℕ),(inputBump n).rOut≤2*(inputBump n).rIn:=by
    exact Eventually.of_forall (fun n=>by unfold inputBump;dsimp;ring_nf;exact le_rfl)
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hr hr2 hLoc] with x hx
  apply hx.congr'
  have hN:∀ᶠn:ℕ in atTop,‖x‖≤(n:ℝ):=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop ‖x‖)
  filter_upwards [hN] with n hn
  unfold inputMollified
  change (∫z,(inputBump n).normed volume z • f (x-z))=
    ∫z,(inputBump n).normed volume z • inputCutoff f n (x-z)
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  by_cases hz:z∈Metric.ball (0:Plane) (inputBump n).rOut
  · have hz':‖z‖<1:=by
      have hh:‖z‖<(inputBump n).rOut:=by simpa only [Metric.mem_ball,dist_zero_right] using hz
      exact hh.trans_le (by unfold inputBump;exact (div_le_one₀ (by positivity)).2 (by linarith [(show 0≤(n:ℝ) by positivity)]))
    have hq:x-z∈Metric.closedBall (0:Plane) ((n:ℝ)+1):=by
      simp only [Metric.mem_closedBall,dist_zero_right]
      exact (norm_sub_le x z).trans (add_le_add hn hz'.le)
    simp [inputCutoff,hq]
  · have he:(inputBump n).normed volume z=0:=by
      apply Function.notMem_support.mp
      rw [(inputBump n).support_normed_eq]
      exact hz
    simp [he]
end
end R324

end

/-! ## R324.ActualProbabilityShiftL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- Actual norm square Jensen bound on a probability, using ordinary
Bochner norm inequality and ENNReal Hölder. No finiteness on the
spatial L² input is needed in the resulting nonnegative inequality. -/
lemma actual_probability_integral_square {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (g:Y→ℂ)(hg:Measurable g):
    ENNReal.ofReal (‖∫y,g y ∂ν‖^2)≤∫⁻y,ENNReal.ofReal (‖g y‖^2) ∂ν:=by
  let F:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖g y‖
  have hF:Measurable F:=hg.norm.ennreal_ofReal
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hF.aemeasurable
    (measurable_const.aemeasurable:AEMeasurable (fun _:Y=>(1:ℝ≥0∞)) ν)
  simp only [mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.rpow_one] at hH
  change (∫⁻y,F y*1 ∂ν)≤_ at hH
  simp only [mul_one] at hH
  have hN:ENNReal.ofReal ‖∫y,g y ∂ν‖≤∫⁻y,F y ∂ν:=by
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm g).trans_eq (lintegral_congr fun y=>(ofReal_norm _).symm)
  have hS:=ENNReal.rpow_le_rpow (hN.trans hH) (show 0≤(2:ℝ) by norm_num)
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hS
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
  rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at hS
  simpa only [F,ENNReal.rpow_natCast] using hS

theorem actual_probability_translation_L2 {Y:Type*}[MeasurableSpace Y](ν:Measure Y)[IsProbabilityMeasure ν]
    (z:Y→Plane)(hz:Measurable z){f:Plane→ℂ}(hmf:Measurable f):
    (∫⁻x,ENNReal.ofReal (‖∫y,f (x-z y) ∂ν‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  refine (lintegral_mono (fun x=>actual_probability_integral_square ν (fun y=>f (x-z y))
    (hmf.comp (measurable_const.sub hz)))).trans ?_
  have hM:Measurable (fun p:Plane×Y=>ENNReal.ofReal (‖f (p.1-z p.2)‖^2)):=
    ((hmf.comp (measurable_fst.sub (hz.comp measurable_snd))).norm.pow_const 2).ennreal_ofReal
  rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
  have he:∀y:Y,(∫⁻x:Plane,ENNReal.ofReal (‖f (x-z y)‖^2))=∫⁻x:Plane,ENNReal.ofReal (‖f x‖^2):=by
    intro y
    have hMap:Measure.map (fun x:Plane=>x-z y) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure Plane)) (-z y)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const 2).ennreal_ofReal (show Measurable (fun x:Plane=>x-z y) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  simp_rw [he]
  simp
theorem actual_inputMollified_L2_contraction {f:Plane→ℂ}(hmf:Measurable f)(n:ℕ):
    (∫⁻x,ENNReal.ofReal (‖inputMollified f n x‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  simp_rw [inputMollified_eq_prob]
  refine (actual_probability_translation_L2 (inputBumpMeasure n) id measurable_id (inputCutoff_measurable hmf n)).trans ?_
  apply lintegral_mono
  intro x
  unfold inputCutoff
  by_cases hx:x∈Metric.closedBall (0:Plane) ((n:ℝ)+1) <;> simp [hx]
end
end R324

end

/-! ## R324.ActualHeatMaxL2 -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxSq (a:Time N→E):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^2))
lemma finiteMaxSq_ge (a:Time N→E)(i:Time N):ENNReal.ofReal (‖a i‖^2)≤ finiteMaxSq a:=Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (Finset.mem_univ _)
lemma finiteMaxSq_le (a:Time N→E){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^2)≤ B):finiteMaxSq a≤ B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxSq_add (a b:Time N→E):finiteMaxSq (fun i=>a i+b i)≤2*(finiteMaxSq a+finiteMaxSq b):=by
  apply finiteMaxSq_le
  intro i
  have h:‖a i+b i‖^2≤2*(‖a i‖^2+‖b i‖^2):=(pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖a i‖-‖b i‖)])
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_right (add_le_add (finiteMaxSq_ge a i) (finiteMaxSq_ge b i)) _
lemma finiteMaxSq_le_square_sum (a:Time N→E):finiteMaxSq a≤∑i,ENNReal.ofReal (‖a i‖^2):=
  finiteMaxSq_le a (fun i=>Finset.single_le_sum (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) (fun _ _=>bot_le) (Finset.mem_univ i))

lemma finiteMaxSq_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>finiteMaxSq (a x)):=by
  unfold finiteMaxSq
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^2))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const 2 |>.ennreal_ofReal).max ih
  exact h _
theorem actual_heatPath_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻p,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2) ∂gaussianPathMeasure n s)≤
      4*(∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s):=by
  apply actual_predictable_max_L2 (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    (heatPath_bound s hmf hM) (n+1)
  intro k j hkj
  let B:=fun p:Plane×(Fin (n+1)→Plane)=>maxPayCoeff (fun i=>heatPath s f i p) k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (maxPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) k)
    (fun p=>by unfold B;rw [maxPayCoeff_abs];exact (runningAbsIncrement_le _ _).trans (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i p) _))
  intro i hi x z t
  apply maxPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

theorem actual_heatReal_long_max_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun p k=>rootedHeatPath s f k p
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun p=>runningAbsMax (a p) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀p,0≤ G p∧G p≤ M:=fun p=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (p.2+(∑i:Fin (n+1),p.1 i),p.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxSq (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x)≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^2) ∂ν:=by
    intro x
    apply finiteMaxSq_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hB 2)).trans ?_
    have hh:=actual_probability_integral_square ν (fun z=>(G (z,x):ℂ))
      (Complex.continuous_ofReal.measurable.comp (hG.comp (measurable_id.prodMk measurable_const)))
    change ENNReal.ofReal (‖∫z,(G (z,x):ℂ) ∂ν‖^2)≤∫⁻z,ENNReal.ofReal (‖(G (z,x):ℂ)‖^2) ∂ν at hh
    have he:(∫z,(G (z,x):ℂ) ∂ν)=((∫z,G (z,x) ∂ν : ℝ):ℂ):=integral_ofReal
    rw [he] at hh
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos,
      abs_of_nonneg (hGb _).1,sq_abs] using hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G p)^2)):=hG.pow_const 2 |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k p) (n+1))^2)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const 2 |>.ennreal_ofReal
  change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy s hEnd f hmf]
  exact actual_heatPath_max_L2 s hs hmf hf hM

theorem actual_heatReal_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,|f x|≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatReal (t i) f x))≤4*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_L2 s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxSq_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxSq_ge (fun j : Time (N+1) => heatReal (s j.val+s j.val) f x) (Fin.castSucc i.rev)

theorem actual_complex_heat_monotone_max_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M:ℝ}(hM:∀x,‖f x‖≤ M):
    (∫⁻x,finiteMaxSq (fun i:Time N=>heatConvolution (t i) f x))≤8*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fr x)
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxSq (fun i=>heatReal (t i) fi x)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_L2 t ht hmr hr hMr
  have hI:=actual_heatReal_monotone_max_L2 t ht hmi hi hMi
  have hmR:Measurable R:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmr)
  have hmI:Measurable I:=finiteMaxSq_measurable _ (fun i=>heatReal_measurable (t i) hmi)
  have hPt:∀x:Plane,finiteMaxSq (fun i=>heatConvolution (t i) f x)≤ R x+I x:=by
    intro x
    apply finiteMaxSq_le
    intro i
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM,
      ←pow_two,←pow_two,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact add_le_add (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fr x) i)
      (by simpa only [Real.norm_eq_abs,sq_abs] using finiteMaxSq_ge (fun j=>heatReal (t j) fi x) i)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))
  exact (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualAdaptiveMoment -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveResetSquare_measurable (hm:∀k,Measurable (f k))(c:ℝ)(j:ℕ):
    Measurable (fun x=>adaptiveResetSquare (fun i=>f i x) c j):=by
  unfold adaptiveResetSquare
  split_ifs with hj
  · exact measurable_const
  · let g:=fun x=>f j x-adaptiveHeld (fun i=>f i x) c (j-1)
    have h:Measurable g:=(hm j).sub (adaptiveHeld_measurable hm c _)
    exact Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j)) h.abs)
      (h.pow_const 2) measurable_const
lemma adaptiveCompletedEnergy_measurable (hm:∀k,Measurable (f k))(c:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveCompletedEnergy (fun i=>f i x) c N):=by
  unfold adaptiveCompletedEnergy
  exact Finset.measurable_sum _ (fun j _=>adaptiveResetSquare_measurable hm c j)
lemma adaptiveVarEnergy_measurable (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveVarEnergy (fun i=>f i x) q N):=by
  unfold adaptiveVarEnergy
  exact Measurable.tsum (fun m=>measurable_const.mul ((adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal))

def adaptiveGeom (q:ℝ):ℝ≥0∞:=∑'m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))
lemma adaptiveGeom_ne_top {q:ℝ}(hq:2<q):adaptiveGeom q≠⊤:=by
  let w:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)^(q-2))
  let b:ℝ≥0∞:=ENNReal.ofReal ((1/2:ℝ)^(q-2))
  have hb:b<1:=by
    unfold b
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have h:∀m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))=w*b^m:=by
    intro m
    unfold adaptiveLevel b w
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    have hh:((((2:ℝ)⁻¹)^m)^(q-2))=(((1/2:ℝ)^(q-2))^m):=by
      rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)⁻¹),←Real.rpow_natCast (((1/2:ℝ)^(q-2))) m,←Real.rpow_mul (by norm_num:0≤(1/2:ℝ))]
      norm_num
      ring_nf
    rw [hh,show (4:ℝ)⁻¹=1/4 by norm_num,mul_comm]
  unfold adaptiveGeom
  simp_rw [h]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hb)))

lemma actual_adaptive_completed_budget (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(N:ℕ)
    (hCross:∀k,(∫x,adaptivePending (fun i=>f i x) c k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) c N) ∂μ)≤
      ∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_adaptive_energy hm hf hM hc N hCross hCrossF
  have hN:∀x,0≤ adaptiveTotalEnergy (fun i=>f i x) c N:=fun x=>add_nonneg (adaptiveCompleted_nonneg _ _ _) (sq_nonneg _)
  have hf2:=integrable_sq_of_bounded (hf N) (hM N)
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (adaptiveTotalEnergy (fun i=>f i x) c N)) (fun x=>ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB

lemma actual_adaptiveVarEnergy_budget (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ)(B:ℝ≥0∞)
    (hB:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤ B):
    (∫⁻x,adaptiveVarEnergy (fun i=>f i x) q N ∂μ)≤ adaptiveGeom q*B:=by
  unfold adaptiveVarEnergy adaptiveGeom
  rw [lintegral_tsum (f:=fun m x=>ENNReal.ofReal (adaptiveLevel m^(q-2))*ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)) (fun m=>(measurable_const.mul (adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal).aemeasurable)]
  simp_rw [lintegral_const_mul _ (adaptiveCompletedEnergy_measurable hm _ N).ennreal_ofReal]
  rw [←ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum (fun m=>mul_le_mul_right (hB m) _)

def adaptiveMomentC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal (1024*16^(q-2)))^(2/q)
lemma adaptiveMomentC_ne_top {q:ℝ}(hq:2<q):adaptiveMomentC q≠⊤:=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

lemma actual_adaptive_variation_squared_bound (a:ℕ→ℝ){q:ℝ}(hq:2<q)(N:ℕ):
    (finiteVariationPower (fun i:Time N=>a i.val) q)^(2/q)≤
      adaptiveMomentC q*(ENNReal.ofReal ((runningAbsMax a N)^2)+adaptiveVarEnergy a q N):=by
  have hq0:0<q:=by linarith
  have hq2:0≤ q-2:=by linarith
  have hs:0≤2/q:=by positivity
  have hu:0≤(q-2)/q:=div_nonneg hq2 hq0.le
  have hG:=runningAbsMax_nonneg a N
  let G:=ENNReal.ofReal ((runningAbsMax a N)^2)
  let Y:=adaptiveVarEnergy a q N
  have h:=ENNReal.rpow_le_rpow (actual_adaptive_variation_power_bound a hq N) hs
  have hPow: (ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2)))^(2/q)
      =adaptiveMomentC q*G^((q-2)/q):=by
    rw [Real.mul_rpow (by norm_num:0≤(16:ℝ)) hG]
    rw [←mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)),
      ENNReal.mul_rpow_of_nonneg _ _ hs,show (ENNReal.ofReal (1024*16^(q-2)))^(2/q)=adaptiveMomentC q from rfl]
    congr 1
    unfold G
    rw [←ENNReal.ofReal_rpow_of_nonneg hG hq2,←ENNReal.rpow_mul,
      ENNReal.ofReal_pow hG 2,←ENNReal.rpow_natCast (ENNReal.ofReal (runningAbsMax a N)) 2,←ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,hPow,mul_assoc] at h
  refine h.trans (mul_le_mul_right ?_ _)
  change G^((q-2)/q)*Y^(2/q)≤ G+Y
  calc
    _≤(G+Y)^((q-2)/q)*(G+Y)^(2/q):=mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hu)
      (ENNReal.rpow_le_rpow le_add_self hs)
    _=(G+Y)^((q-2)/q+2/q):=(ENNReal.rpow_add_of_nonneg _ _ hu hs).symm
    _=_:=by rw [show (q-2)/q+2/q=1 by field_simp <;> ring,ENNReal.rpow_one]

theorem actual_adaptive_variation_L2 (hm:∀k,Measurable (f k)){q:ℝ}(hq:2<q)(N:ℕ)(B:ℝ≥0∞)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2) ∂μ)≤4*B)
    (hMore:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤ B):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(2/q) ∂μ)≤
      adaptiveMomentC q*(4+adaptiveGeom q)*B:=by
  refine (lintegral_mono (fun x=>actual_adaptive_variation_squared_bound (fun i=>f i x) hq N)).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>ENNReal.ofReal (runningAbsMax (fun i=>f i x) N ^ 2)+adaptiveVarEnergy (fun i=>f i x) q N) (((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal.add (adaptiveVarEnergy_measurable hm q N)),
    lintegral_add_left ((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal]
  exact (mul_le_mul_right (add_le_add hMax (actual_adaptiveVarEnergy_budget hm q N B hMore)) _).trans_eq (by ring)

end
end R324

end

/-! ## R324.ActualPredictablePowerMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def runningPowerIncrement (a:ℕ→ℝ)(p:ℝ):ℕ→ℝ
  | 0=>|a 0|^(p-1)
  | k+1=>(runningAbsMax a (k+1))^(p-1)-(runningAbsMax a k)^(p-1)
def powerPayCoeff (a:ℕ→ℝ)(p:ℝ)(k:ℕ):ℝ:=runningPowerIncrement a p k*(if 0≤ a k then 1 else -1)

lemma runningPowerIncrement_nonneg (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):0≤ runningPowerIncrement a p k:=by
  cases k with
  | zero=>exact Real.rpow_nonneg (abs_nonneg _) _
  | succ k=>exact sub_nonneg.mpr (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (le_max_left _ _) (by linarith))
lemma runningPowerIncrement_le (a:ℕ→ℝ)(p:ℝ)(k:ℕ):runningPowerIncrement a p k≤(runningAbsMax a k)^(p-1):=by
  cases k with
  | zero=>rfl
  | succ k=>exact sub_le_self _ (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _)
lemma powerPayCoeff_abs (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):|powerPayCoeff a p k|=runningPowerIncrement a p k:=by
  unfold powerPayCoeff
  rw [abs_mul,abs_of_nonneg (runningPowerIncrement_nonneg _ hp _)]
  split_ifs <;> simp
lemma powerPayCoeff_mul (a:ℕ→ℝ)(p:ℝ)(k:ℕ):powerPayCoeff a p k*a k=runningPowerIncrement a p k*|a k|:=by
  unfold powerPayCoeff
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)];ring
lemma runningPowerIncrement_sum (a:ℕ→ℝ)(p:ℝ)(k:ℕ):
    ∑j∈Finset.range (k+1),runningPowerIncrement a p j=(runningAbsMax a k)^(p-1):=by
  induction k with
  | zero=>simp [runningPowerIncrement,runningAbsMax]
  | succ k ih=>rw [Finset.sum_range_succ,ih,runningPowerIncrement];ring

lemma power_increment_tangent {a b p:ℝ}(ha:0≤ a)(hb:a≤ b)(hp:1<p):
    b^p-a^p≤(p/(p-1))*b*(b^(p-1)-a^(p-1)):=by
  have hb0:=ha.trans hb
  have hp0:0<p:=by linarith
  have hpp:0<p-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg hb0 (Real.rpow_nonneg ha (p-1)) (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul ha,Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp] at hY
  have hbPow:b*b^(p-1)=b^p:=by
    calc
      _=b^(1:ℝ)*b^(p-1):=by rw [Real.rpow_one]
      _=b^(1+(p-1)):=(Real.rpow_add_of_nonneg hb0 (by norm_num) hpp.le).symm
      _=_:=by congr 1;ring
  have h1:b*a^(p-1)*p≤ b^p+(p-1)*a^p:=by
    have hh:=(mul_le_mul_of_nonneg_right hY hp0.le)
    field_simp at hh ⊢
    nlinarith
  calc
    _≤(p*b*(b^(p-1)-a^(p-1)))/(p-1):=by
      apply (le_div_iff₀ hpp).2
      conv_rhs=>rw [mul_sub,show p*b*b^(p-1)=p*(b*b^(p-1)) by ring,hbPow]
      nlinarith only [h1]
    _=_:=by ring

lemma runningAbsMax_power_payment (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):
    (runningAbsMax a k)^p≤(p/(p-1))*∑j∈Finset.range (k+1),runningPowerIncrement a p j*|a j|:=by
  have hC:1≤ p/(p-1):=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  induction k with
  | zero=>
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,runningAbsMax,runningPowerIncrement]
    have he:|a 0|^p=|a 0|^(p-1)*|a 0|:=by
      calc
        _=|a 0|^(p-1+1):=by congr 1;ring
        _=|a 0|^(p-1)*|a 0|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    rw [he]
    exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hC
  | succ k ih=>
    rw [Finset.sum_range_succ,mul_add]
    by_cases h:|a (k+1)|≤ runningAbsMax a k
    · rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_left h,sub_self,zero_mul,mul_zero,add_zero]
      exact ih
    · have h' := le_of_not_ge h
      rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_right h']
      have hPay:=power_increment_tangent (runningAbsMax_nonneg a k) h' hp
      linarith only [hPay,ih]

lemma powerPayCoeff_prefix_congr {a b:ℕ→ℝ}(p:ℝ)(k:ℕ)(h:∀j≤ k,a j=b j):
    powerPayCoeff a p k=powerPayCoeff b p k:=by
  unfold powerPayCoeff
  rw [h k le_rfl]
  cases k with
  | zero=>simp [runningPowerIncrement,h 0 le_rfl]
  | succ k=>rw [runningPowerIncrement,runningPowerIncrement,runningAbsMax_prefix_congr (k+1) h,
      runningAbsMax_prefix_congr k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma runningPowerIncrement_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>runningPowerIncrement (fun j=>f j x) p k):=by
  cases k with
  | zero=>exact (hm 0).abs.pow_const _
  | succ k=>exact ((runningAbsMax_measurable hm (k+1)).pow_const _).sub ((runningAbsMax_measurable hm k).pow_const _)
lemma powerPayCoeff_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>powerPayCoeff (fun j=>f j x) p k):=
  (runningPowerIncrement_measurable hm p k).mul (Measurable.ite (measurableSet_le measurable_const (hm k)) measurable_const measurable_const)

lemma integrable_power_of_bounded {g:X→ℝ}(hg:Integrable g μ){M p:ℝ}(hM:∀x,|g x|≤ M)(hM0:0≤ M)(hp:1≤ p):
    Integrable (fun x=>|g x|^p) μ:=by
  apply (hg.abs.const_mul (M^(p-1))).mono' ((hg.abs.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards with x
  change ‖|g x|^p‖≤ M^(p-1)*|g x|
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _=|g x|^(p-1)*|g x|:=by
      calc
        _=|g x|^(p-1+1):=by congr 1;ring
        _=|g x|^(p-1)*|g x|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hM _) (by linarith)) (abs_nonneg _)
end
end R324

end

/-! ## R324.ActualPredictableDoobLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma real_doob_young {p G y:ℝ}(hp:1<p)(hG:0≤ G)(hy:0≤ y):
    p/(p-1)* (G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)* (2*(p/(p-1)))^p*y^p:=by
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hc1:1≤ c:=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:p.HolderConjugate c:=Real.HolderConjugate.conjExponent hp
  have hY:=Real.young_inequality_of_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) hc.le) hy)
    (Real.rpow_nonneg hG (p-1)) hpq
  rw [←Real.rpow_mul hG,show (p-1)*c=p by unfold c;field_simp [show p-1≠0 by linarith],Real.mul_rpow (by positivity) hy] at hY
  have h1:(2*c)^p*y^p/p≤(2*c)^p*y^p:=div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hy _)) hp.le
  have h2:G^p/c≤ G^p:=div_le_self (Real.rpow_nonneg hG _) hc1
  change c*(G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)*(2*c)^p*y^p
  linarith only [hY,h1,h2]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
/-- Actual arbitrary real p>1 Doob receiver on sigma-finite or infinite
mass, for bounded integrable signed finite paths with the literal
predictable weighted cross-orthogonality. -/
theorem actual_predictable_max_Lp (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(N:ℕ)
    (hCross:∀k j,k≤ j→(∫x,powerPayCoeff (fun i=>f i x) p k*(f (j+1) x-f j x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      ENNReal.ofReal ((2*(p/(p-1)))^p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  let a:=fun x k=>f k x
  let G:=fun x=>runningAbsMax (a x) N
  let D:=fun k x=>runningPowerIncrement (a x) p k
  let B:=fun k x=>powerPayCoeff (a x) p k
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hP:0≤ p-1:=by linarith
  have hG0:∀x,0≤ G x:=fun x=>runningAbsMax_nonneg _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hM':∀x,|G x|≤ M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hGp:Integrable (fun x=>(G x)^p) μ:= (integrable_power_of_bounded hGI hM' hM0 hp.le).congr
    (Eventually.of_forall fun x=>by change |G x|^p=G x^p;rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hB:∀k x,|B k x|≤ M^(p-1):=fun k x=>by
    rw [show |B k x|=D k x from powerPayCoeff_abs _ hp _]
    exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun j=>hM j x) _) hP)
  have hBI:∀k j,Integrable (fun x=>B k x*f j x) μ:=fun k j=>by
    simpa only [mul_comm] using (hf j).bdd_mul_uniform (powerPayCoeff_measurable hm p k).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hB k x⟩
  have hPay:∀k j,k≤ j→(∫x,B k x*f k x ∂μ)=∫x,B k x*f j x ∂μ:=by
    intro k j hj
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [show k+(l+1)=k+l+1 by omega,ih (by omega)]
      have h:=hCross k (k+l) (by omega)
      simp_rw [mul_sub] at h
      rw [integral_sub (hBI _ _) (hBI _ _),sub_eq_zero] at h
      exact h.symm
  have hD:∀k,Integrable (fun x=>D k x*|f k x|) μ:=fun k=>(hBI k k).congr
    (Eventually.of_forall fun x=>powerPayCoeff_mul _ _ _)
  have hGprod:Integrable (fun x=>G x^(p-1) * |f N x|) μ:=by
    simpa only [mul_comm] using (hf N).abs.bdd_mul_uniform ((runningAbsMax_measurable hm N).pow_const _).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by
        change ‖G x^(p-1)‖≤_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG0 x) _)]
        exact Real.rpow_le_rpow (hG0 x) (by have h:=hM' x;rw [abs_of_nonneg (hG0 x)] at h;exact h) hP⟩
  have h1:(∫x,G x^p ∂μ)≤ c*∑k∈Finset.range (N+1),∫x,D k x*|f k x| ∂μ:=by
    rw [←integral_finsetSum _ (fun k _=>hD k),←integral_const_mul]
    exact integral_mono hGp ((integrable_finsetSum _ (fun k _=>hD k)).const_mul c)
      (fun x=>runningAbsMax_power_payment (a x) hp N)
  have h2:∑k∈Finset.range (N+1),(∫x,D k x*|f k x| ∂μ)≤∫x,G x^(p-1) * |f N x| ∂μ:=by
    have hEq:∀k,(∫x,D k x*|f k x| ∂μ)=∫x,B k x*f k x ∂μ:=fun k=>integral_congr_ae (Eventually.of_forall fun x=>(powerPayCoeff_mul _ _ _).symm)
    simp_rw [hEq]
    have hEqPay:∀k∈Finset.range (N+1),(∫x,B k x*f k x ∂μ)=∫x,B k x*f N x ∂μ:=fun k hk=>hPay k N (by have h:=Finset.mem_range.mp hk;omega)
    rw [Finset.sum_congr rfl hEqPay,←integral_finsetSum _ (fun k _=>hBI k N)]
    apply integral_mono (integrable_finsetSum _ (fun k _=>hBI k N)) hGprod
    intro x
    calc
      _≤∑k∈Finset.range (N+1),|B k x| * |f N x|:=Finset.sum_le_sum (fun k _=>by rw [←abs_mul];exact le_abs_self _)
      _=(∑k∈Finset.range (N+1),D k x) * |f N x|:=by unfold B D;simp_rw [powerPayCoeff_abs _ hp];rw [Finset.sum_mul]
      _=_:=by rw [show (∑k∈Finset.range (N+1),D k x)=G x^(p-1) from runningPowerIncrement_sum _ _ _]
  let K:ℝ:=(2*c)^p
  have hK:0≤ K:=Real.rpow_nonneg (by positivity) _
  have h3:c*(∫x,G x^(p-1) * |f N x| ∂μ)≤(1/2:ℝ)*(∫x,G x^p ∂μ)+(K/2)*(∫x,|f N x|^p ∂μ):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add (hGp.const_mul _) (hFp.const_mul _)]
    apply integral_mono (hGprod.const_mul c) ((hGp.const_mul _).add (hFp.const_mul _))
    intro x
    change c*(G x^(p-1) * |f N x|)≤(1/2:ℝ)*G x^p+(K/2) * |f N x|^p
    exact (real_doob_young hp (hG0 x) (abs_nonneg _)).trans_eq (by unfold K;ring)
  have h4:(∫x,G x^p ∂μ)≤ K*(∫x,|f N x|^p ∂μ):=by nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hc.le,h3]
  rw [←ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _),
    ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),←ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h4
end
end R324

end

/-! ## R324.ActualHeatMaxLp -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxPower (a:Time N→E)(p:ℝ):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^p))
lemma finiteMaxPower_ge (a:Time N→E)(p:ℝ)(i:Time N):ENNReal.ofReal (‖a i‖^p)≤ finiteMaxPower a p:=
  Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^p)) (Finset.mem_univ _)
lemma finiteMaxPower_le (a:Time N→E)(p:ℝ){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^p)≤ B):finiteMaxPower a p≤ B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxPower_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(p:ℝ):
    Measurable (fun x=>finiteMaxPower (a x) p):=by
  unfold finiteMaxPower
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^p))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const p |>.ennreal_ofReal).max ih
  exact h _

def heatMaxLpC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*(p/(p-1)))^p)
theorem actual_heatPath_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p) ∂gaussianPathMeasure n s)≤
      heatMaxLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s f (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:= (abs_nonneg (f 0)).trans (hM 0)
  apply actual_predictable_max_Lp (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    hM0 (heatPath_bound s hmf hM) hp (n+1)
  intro k j hkj
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerPayCoeff (fun i=>heatPath s f i z) p k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (powerPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) p k)
    (fun z=>by
      unfold B
      rw [powerPayCoeff_abs _ hp]
      exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i z) _) (by linarith)))
  intro i hi x z t
  apply powerPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

lemma actual_terminal_path_energy_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f)(p:ℝ):
    (∫⁻z,ENNReal.ofReal (|heatPath (n:=n) s f (n+1) z|^p) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal (|f x|^p):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal (|heatPath s f (n+1) z|^p)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).abs.pow_const p).ennreal_ofReal
  have he:∀z:(Fin (n+1)→Plane)×Plane,F (z.2+(∑i:Fin (n+1),z.1 i),z.1)=ENNReal.ofReal (|f z.2|^p):=by
    intro z
    unfold F
    change ENNReal.ofReal (|rootedHeatPath s f (n+1) z|^p)=_
    rw [rootedHeatPath_eq s f le_rfl z.1 z.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻z,F z ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (|f z.2|^p)):=((hmf.comp measurable_snd).abs.pow_const p).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

theorem actual_heatReal_long_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun z k=>rootedHeatPath s f k z
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun z=>runningAbsMax (a z) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀z,0≤ G z∧G z≤ M:=fun z=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (z.2+(∑i:Fin (n+1),z.1 i),z.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^p) ∂ν:=by
    intro x
    apply finiteMaxPower_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hB (by linarith))).trans ?_
    have hh:=lintegral_prob_power_le ν (fun z=>ENNReal.ofReal (G (z,x)))
      ((hG.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal) hp.le
    rw [←ofReal_integral_eq_lintegral_ofReal (hGI x) (Eventually.of_forall fun z=>(hGb _).1),
      ENNReal.ofReal_rpow_of_nonneg hPos (by linarith:0≤ p)] at hh
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hGb _).1 (by linarith:0≤ p)] at hh
    exact hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G z)^p)):=hG.pow_const p |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const p |>.ennreal_ofReal
  change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy_Lp s hEnd f hmf p]
  exact actual_heatPath_max_Lp s hs hmf hf hM hp

theorem actual_heatReal_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatReal (t i) f x) p)≤ heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_Lp s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hp
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxPower_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxPower_ge (fun j : Time (N+1) => heatReal (s j.val+s j.val) f x) p (Fin.castSucc i.rev)

theorem actual_complex_heat_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,‖f x‖≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatConvolution (t i) f x) p)≤
      ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fr x) p
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fi x) p
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_Lp t ht hmr hr hMr hp
  have hI:=actual_heatReal_monotone_max_Lp t ht hmi hi hMi hp
  have hmR:Measurable R:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _
  have hmI:Measurable I:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _
  have hPt:∀x:Plane,finiteMaxPower (fun i=>heatConvolution (t i) f x) p≤ ENNReal.ofReal ((2:ℝ)^p)*(R x+I x):=by
    intro x
    apply finiteMaxPower_le
    intro i
    let z:=heatConvolution (t i) f x
    let u:=heatReal (t i) fr x
    let v:=heatReal (t i) fi x
    have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    have hh:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
    rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at hh
    have h1:‖z‖≤|u|+|v|:=by simpa only [z,u,v,fr,fi,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM,Real.norm_eq_abs] using hh
    have h2:‖z‖≤2*max |u| |v|:=h1.trans (by linarith [le_max_left |u| |v|,le_max_right |u| |v|])
    change ENNReal.ofReal (‖z‖^p)≤_
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith))).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _)),ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    apply mul_le_mul_right
    rcases le_total |u| |v| with huv|hvu
    · rw [max_eq_right huv]
      exact (show ENNReal.ofReal (‖v‖^p)≤ I x from finiteMaxPower_ge (fun j : Time N=>heatReal (t j) fi x) p i).trans le_add_self
    · rw [max_eq_left hvu]
      exact (show ENNReal.ofReal (‖u‖^p)≤ R x from finiteMaxPower_ge (fun j : Time N=>heatReal (t j) fr x) p i).trans le_self_add
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>R x+I x) (hmR.add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))
  exact (mul_le_mul_right (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))) _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualPowerBregman -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def powerPhi (p x:ℝ):ℝ:=|x|^p
def powerGrad (p x:ℝ):ℝ:=p*|x|^(p-2)*x
def powerBregman (p x y:ℝ):ℝ:=powerPhi p y-powerPhi p x-powerGrad p x*(y-x)

lemma powerPhi_hasDerivAt {p:ℝ}(hp:1<p)(x:ℝ):HasDerivAt (powerPhi p) (powerGrad p x) x:=
  hasDerivAt_abs_rpow x hp
lemma powerGrad_pos_eq {p:ℝ}(hp:1<p){x:ℝ}(hx:0≤ x):powerGrad p x=p*x^(p-1):=by
  unfold powerGrad
  rw [abs_of_nonneg hx]
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,mul_zero,Real.zero_rpow (by linarith:p-1≠0),mul_zero]
  · conv_lhs=>rw [mul_assoc,show x^(p-2)*x=x^(p-1) by
      calc
        _=x^(p-2)*x^(1:ℝ):=by rw [Real.rpow_one]
        _=x^(p-2+1):=(Real.rpow_add h _ _).symm
        _=_:=by congr 1;ring]
lemma powerGrad_neg (p x:ℝ):powerGrad p (-x)= -powerGrad p x:=by unfold powerGrad;rw [abs_neg];ring
lemma powerGrad_abs {p:ℝ}(hp:1<p)(x:ℝ):|powerGrad p x|=p*|x|^(p-1):=by
  by_cases h:0≤ x
  · rw [powerGrad_pos_eq hp h,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h _)),abs_of_nonneg h]
  · have hn:0≤-x:=by linarith
    have he:=powerGrad_pos_eq hp hn
    rw [powerGrad_neg] at he
    have hh:powerGrad p x= -(p*(-x)^(p-1)):=by linarith only [he]
    rw [hh,abs_neg,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hn _)),abs_of_neg (lt_of_not_ge h)]
lemma powerGrad_measurable (p:ℝ):Measurable (powerGrad p):=
  (measurable_const.mul ((measurable_id.abs).pow_const (p-2))).mul measurable_id
lemma powerPhi_measurable (p:ℝ):Measurable (powerPhi p):=measurable_id.abs.pow_const _
lemma powerBregman_nonneg {p:ℝ}(hp:1<p)(x y:ℝ):0≤ powerBregman p x y:=by
  have hp0:0<p:=by linarith
  have hp1:0<p-1:=by linarith
  have hXY:powerGrad p x*x=p*|x|^p:=by
    have hN:0≤ powerGrad p x*x:=by unfold powerGrad;rw [mul_assoc,mul_assoc,←pow_two];positivity
    calc
      _=|powerGrad p x*x|:=(abs_of_nonneg hN).symm
      _=(p*|x|^(p-1))*|x|:=by rw [abs_mul,powerGrad_abs hp]
      _=_:=by
        rw [mul_assoc]
        congr 1
        calc
          _=|x|^(p-1)*|x|^(1:ℝ):=by rw [Real.rpow_one]
          _=|x|^(p-1+1):=(Real.rpow_add_of_nonneg (abs_nonneg _) hp1.le (by norm_num)).symm
          _=_:=by congr 1;ring
  have hG:powerGrad p x*y≤ p*(|x|^(p-1)*|y|):=by
    calc
      _≤|powerGrad p x*y|:=le_abs_self _
      _=_:=by rw [abs_mul,powerGrad_abs hp,mul_assoc]
  have hY:=Real.young_inequality_of_nonneg (abs_nonneg y) (Real.rpow_nonneg (abs_nonneg x) (p-1))
    (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul (abs_nonneg x),Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp [hp1.ne']] at hY
  have hBY:=mul_le_mul_of_nonneg_right hY hp0.le
  have hBy:p*(|x|^(p-1)*|y|)≤|y|^p+(p-1)*|x|^p:=by field_simp at hBY ⊢;nlinarith
  unfold powerBregman powerPhi
  rw [mul_sub,hXY]
  linarith only [hG,hBy]

def lowerPowerCurvature (p G:ℝ):ℝ:=p*(p-1)*G^(p-2)

/-- For 1<p<2, the absolute p-power has a uniform quadratic
Bregman lower bound inside every actual bounded interval, including
segments crossing zero. -/
theorem powerBregman_strong_lower {p G x y:ℝ}(hp:1<p)(hp2:p≤2)(hG:0<G)
    (hx:|x|≤ G)(hy:|y|≤ G):
    (1/2:ℝ)*lowerPowerCurvature p G*(y-x)^2≤ powerBregman p x y:=by
  let K:=lowerPowerCurvature p G
  let g:ℝ→ℝ:=fun t=>powerGrad p t-K*t
  let g0:ℝ→ℝ:=fun t=>p*t^(p-1)-K*t
  have hK:0<K:=by unfold K lowerPowerCurvature;exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hG _)
  have hPos:∀t≥0,g t=g0 t:=fun t ht=>by unfold g g0;rw [powerGrad_pos_eq hp ht]
  have hNeg:∀t,g (-t)= -g t:=fun t=>by unfold g;rw [powerGrad_neg];ring
  have hz:g 0=0:=by unfold g powerGrad;ring
  have hMono0:MonotoneOn g0 (Set.Icc 0 G):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith:0≤ p-1))).sub (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        convert (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K) using 1
        · funext y
          rfl
        · simp [id]
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        convert (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K) using 1
        · funext y
          rfl
        · simp [id]
      rw [hd.deriv,show p-1-1=p-2 by ring]
      unfold K lowerPowerCurvature
      have hh:=Real.rpow_le_rpow_of_nonpos ht'.1 ht'.2.le (sub_nonpos.mpr hp2)
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤ p*(p-1) from mul_nonneg (by linarith) (by linarith))]
  have hMonoP:MonotoneOn g (Set.Icc 0 G):=by
    intro a ha b hb hab
    rw [hPos a ha.1,hPos b hb.1]
    exact hMono0 ha hb hab
  have hMono:MonotoneOn g (Set.Icc (-G) G):=by
    intro a ha b hb hab
    by_cases ha0:0≤ a
    · exact hMonoP ⟨ha0,ha.2⟩ ⟨ha0.trans hab,hb.2⟩ hab
    · by_cases hb0:b≤0
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hbN:-b∈Set.Icc 0 G:=⟨by linarith,by linarith [hb.1]⟩
        have hh:=hMonoP hbN haN (by linarith: -b≤ -a)
        rw [hNeg,hNeg] at hh
        linarith
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hh:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) haN haN.1
        have hw:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) ⟨by linarith,hb.2⟩ (show 0≤ b by linarith)
        rw [hz,hNeg] at hh
        rw [hz] at hw
        linarith
  let F:ℝ→ℝ:=fun t=>powerPhi p t-(K/2)*t^2
  have hD:∀t,HasDerivAt F (g t) t:=by
    intro t
    unfold F g
    convert (powerPhi_hasDerivAt hp t).sub (((hasDerivAt_id t).pow 2).const_mul (K/2)) using 1
    · funext y
      rfl
    · simp [id]
      <;> ring
  have hConv:ConvexOn ℝ (Set.Icc (-G) G) F:=MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun t ht=>(hD t).continuousAt.continuousWithinAt) (fun t ht=>(hD t).differentiableAt.differentiableWithinAt)
    (fun a ha b hb hab=>by rw [(hD a).deriv,(hD b).deriv];exact hMono (interior_subset ha) (interior_subset hb) hab)
  have hxI:x∈Set.Icc (-G) G:=abs_le.mp hx
  have hyI:y∈Set.Icc (-G) G:=abs_le.mp hy
  have hTang:F x+g x*(y-x)≤ F y:=by
    rcases lt_trichotomy x y with h|rfl|h
    · have hS:=hConv.le_slope_of_hasDerivAt hxI hyI h (hD x)
      rw [slope_def_field] at hS
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hS]
    · simp
    · have hS:=hConv.slope_le_of_hasDerivAt hyI hxI h (hD x)
      rw [slope_def_field] at hS
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hS]
  unfold F g at hTang
  unfold powerBregman
  change (1/2:ℝ)*K*(y-x)^2≤_
  nlinarith only [hTang]
end
end R324

end

/-! ## R324.ActualAdaptivePowerAlgebra -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma adaptiveCompleted_zero (a:ℕ→ℝ)(c:ℝ):adaptiveCompletedEnergy a c 0=0:=by simp [adaptiveCompletedEnergy,adaptiveResetSquare]
lemma adaptiveCompleted_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveCompletedEnergy a c (k+1)=adaptiveCompletedEnergy a c k+adaptiveResetSquare a c (k+1):=by
  unfold adaptiveCompletedEnergy
  rw [Finset.sum_range_succ]
lemma adaptiveCompleted_mono (a:ℕ→ℝ)(c:ℝ):Monotone (adaptiveCompletedEnergy a c):=
  monotone_nat_of_le_succ (fun k=>by rw [adaptiveCompleted_step];exact le_add_of_nonneg_right (adaptiveResetSquare_nonneg _ _ _))
lemma adaptiveResetSquare_le_absMax (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveResetSquare a c k≤4*(runningAbsMax a k)^2:=by
  unfold adaptiveResetSquare
  split_ifs with hj hr
  · positivity
  · have hB:|a k-adaptiveHeld a c (k-1)|≤2*runningAbsMax a k:=
      (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤ k from le_rfl),
        (adaptiveHeld_bound a c (k-1)).trans (runningAbsMax_mono a (Nat.sub_le _ _))])
    have h:=pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith only [h]
  · positivity
lemma adaptiveWeight_increment_pending_zero (a:ℕ→ℝ)(c r:ℝ)(k:ℕ):
    ((adaptiveCompletedEnergy a c (k+1))^(r-1)-(adaptiveCompletedEnergy a c k)^(r-1))*
      (adaptivePending a c (k+1))^2=0:=by
  by_cases h:c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k|
  · rw [adaptivePending,adaptiveHeld,if_pos h,sub_self,zero_pow (by norm_num:2≠0),mul_zero]
  · rw [adaptiveCompleted_step]
    have he:adaptiveResetSquare a c (k+1)=0:=by unfold adaptiveResetSquare;rw [if_neg (by omega),Nat.add_sub_cancel,if_neg h]
    rw [he,add_zero,sub_self,zero_mul]

/-- Literal predictable weighted completed-energy payment; exact
compensation term vanishes whenever a new adaptive reset occurs. -/
lemma adaptive_weighted_completed_le_total (a:ℕ→ℝ)(c r:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))≤
    ∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*
      (adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k):=by
  let w:=fun k=>(adaptiveCompletedEnergy a c k)^(r-1)
  let H:=fun k=>w k*(adaptivePending a c k)^2
  have hIdentity:∀k,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)=
      w k*adaptiveResetSquare a c (k+1)+(H (k+1)-H k):=by
    intro k
    unfold adaptiveTotalEnergy H
    rw [adaptiveCompleted_step]
    have h:=adaptiveWeight_increment_pending_zero a c r k
    change (w (k+1)-w k)*(adaptivePending a c (k+1))^2=0 at h
    rw [sub_mul] at h
    ring_nf at h ⊢
    linarith only [h]
  change (∑k∈Finset.range N,w k*adaptiveResetSquare a c (k+1))≤∑k∈Finset.range N,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)
  simp_rw [hIdentity,Finset.sum_add_distrib]
  have hTel:∑k∈Finset.range N,(H (k+1)-H k)=H N-H 0:=Finset.sum_range_sub H N
  have h0:H 0=0:=by unfold H; simp [adaptivePending,adaptiveHeld]
  rw [hTel,h0,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _) (sq_nonneg _))

lemma weighted_increasing_square_payment (w a:ℕ→ℝ)(hw:Monotone w)(hw0:∀k,0≤ w k)(N:ℕ):
    (∑k∈Finset.range N,w k*((a (k+1))^2-(a k)^2))≤ w N*(a N)^2:=by
  induction N with
  | zero=>simp only [Finset.range_zero,Finset.sum_empty];exact mul_nonneg (hw0 _) (sq_nonneg _)
  | succ k ih=>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    calc
      _=w k*(a (k+1))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (hw (Nat.le_succ _)) (sq_nonneg _)

lemma power_increment_upper {a b r:ℝ}(ha:0≤ a)(hb:a≤ b)(hr:1<r):
    b^r-a^r≤ r*b^(r-1)*(b-a):=by
  have hb0:=ha.trans hb
  have hr0:0<r:=by linarith
  have hrr:0<r-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb0 (r-1)) (Real.HolderConjugate.conjExponent hr)
  rw [←Real.rpow_mul hb0,Real.conjExponent,show (r-1)*(r/(r-1))=r by field_simp [hrr.ne']] at hY
  have hbPow:b^(r-1)*b=b^r:=by
    calc
      _=b^(r-1)*b^(1:ℝ):=by rw [Real.rpow_one]
      _=b^(r-1+1):=(Real.rpow_add_of_nonneg hb0 hrr.le (by norm_num)).symm
      _=_:=by congr 1;ring
  have h1:a*b^(r-1)*r≤ a^r+(r-1)*b^r:=by
    have hh:=mul_le_mul_of_nonneg_right hY hr0.le
    field_simp at hh ⊢
    nlinarith
  conv_rhs=>rw [mul_sub,show r*b^(r-1)*b=r*(b^(r-1)*b) by ring,hbPow]
  nlinarith only [h1]

lemma real_rpow_add_coarse {a b r:ℝ}(ha:0≤ a)(hb:0≤ b)(hr:0≤ r):
    (a+b)^r≤(2:ℝ)^r*(a^r+b^r):=by
  have h:a+b≤2*max a b:=by linarith [le_max_left a b,le_max_right a b]
  refine (Real.rpow_le_rpow (add_nonneg ha hb) h hr).trans ?_
  rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total a b with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · rw [max_eq_left h];exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

lemma adaptive_completed_power_budget (a:ℕ→ℝ)(c:ℝ){r:ℝ}(hr:1<r)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^r≤ r*(2:ℝ)^(r-1)*
      ((∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))+
      (4*(runningAbsMax a N)^2)^(r-1)*adaptiveCompletedEnergy a c N):=by
  let C:=adaptiveCompletedEnergy a c
  let d:=fun k=>adaptiveResetSquare a c (k+1)
  let G:=4*(runningAbsMax a N)^2
  let H:=r*(2:ℝ)^(r-1)
  have hH:0≤ H:=by unfold H;positivity
  have hC:∀k,0≤ C k:=fun k=>adaptiveCompleted_nonneg a c k
  have hd:∀k,0≤ d k:=fun k=>adaptiveResetSquare_nonneg _ _ _
  have hInc:∀k,C (k+1)=C k+d k:=adaptiveCompleted_step a c
  have hB:∀k<N,d k≤ G:=fun k hk=>(adaptiveResetSquare_le_absMax _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (by omega)) 2) (by norm_num))
  have hPay:∀k<N,C (k+1)^r-C k^r≤ H*(C k^(r-1)*d k+G^(r-1)*d k):=by
    intro k hk
    refine (power_increment_upper (hC k) (adaptiveCompleted_mono a c (Nat.le_succ _)) hr).trans ?_
    change r*C (k+1)^(r-1)*(C (k+1)-C k)≤_
    rw [hInc,add_sub_cancel_left,show H*(C k^(r-1)*d k+G^(r-1)*d k)=r*((2:ℝ)^(r-1)*(C k^(r-1)+G^(r-1)))*d k by unfold H;ring]
    apply mul_le_mul_of_nonneg_right _ (hd k)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (real_rpow_add_coarse (hC k) (hd k) (by linarith:0≤ r-1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (Real.rpow_le_rpow (hd k) (hB k hk) (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
  have hTel:∑k∈Finset.range N,(C (k+1)^r-C k^r)=C N^r:=by
    have h:=Finset.sum_range_sub (fun k=>C k^r) N
    change (∑k∈Finset.range N,(C (k+1)^r-C k^r))=C N^r-C 0^r at h
    rw [show C 0=0 from adaptiveCompleted_zero a c,Real.zero_rpow (by linarith:r≠0),sub_zero] at h
    exact h
  have hdSum:∑k∈Finset.range N,d k=C N:=by
    have h:∀J:ℕ,∑k∈Finset.range J,d k=C J:=by
      intro J
      induction J with
      | zero=>simp [C,adaptiveCompleted_zero]
      | succ J ih=>rw [Finset.sum_range_succ,ih,hInc]
    exact h N
  rw [←hTel]
  refine (Finset.sum_le_sum (fun k hk=>hPay k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hdSum]
end
end R324

end

/-! ## R324.ActualAdaptiveBregmanEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def adaptiveBregmanReset (a:ℕ→ℝ)(c p:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)| then
    powerBregman p (adaptiveHeld a c (j-1)) (a j) else 0
def adaptiveBregmanCompleted (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  ∑j∈Finset.range (N+1),adaptiveBregmanReset a c p j
def adaptiveBregmanTotal (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  adaptiveBregmanCompleted a c p N+powerBregman p (adaptiveHeld a c N) (a N)

lemma adaptiveBregmanReset_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(j:ℕ):0≤ adaptiveBregmanReset a c p j:=by
  unfold adaptiveBregmanReset
  split_ifs <;> first | exact le_rfl | exact powerBregman_nonneg hp _ _
lemma adaptiveBregmanTotal_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(N:ℕ):0≤ adaptiveBregmanTotal a c p N:=
  add_nonneg (Finset.sum_nonneg (fun j _=>adaptiveBregmanReset_nonneg a c hp j)) (powerBregman_nonneg hp _ _)
lemma adaptiveBregmanTotal_zero (a:ℕ→ℝ)(c p:ℝ):adaptiveBregmanTotal a c p 0=0:=by
  simp [adaptiveBregmanTotal,adaptiveBregmanCompleted,adaptiveBregmanReset,powerBregman,adaptiveHeld]
lemma adaptiveBregmanTotal_step (a:ℕ→ℝ)(c p:ℝ)(k:ℕ):
    adaptiveBregmanTotal a c p (k+1)=adaptiveBregmanTotal a c p k+
      (powerPhi p (a (k+1))-powerPhi p (a k))-powerGrad p (adaptiveHeld a c k)*(a (k+1)-a k):=by
  unfold adaptiveBregmanTotal adaptiveBregmanCompleted
  rw [Finset.sum_range_succ,adaptiveBregmanReset,if_neg (by omega),Nat.add_sub_cancel]
  rw [adaptiveHeld]
  split_ifs <;> unfold powerBregman <;> ring

lemma adaptiveCompleted_le_absMax (a:ℕ→ℝ)(c:ℝ)(N:ℕ):
    adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*(runningAbsMax a N)^2):=by
  unfold adaptiveCompletedEnergy
  refine (Finset.sum_le_sum (g:=fun (_:ℕ)=>4*(runningAbsMax a N)^2) fun j hj=>?_).trans_eq ?_
  · exact (adaptiveResetSquare_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2) (by norm_num))
  · simp [Finset.sum_const,nsmul_eq_mul]

lemma adaptive_completed_lt_two_budget (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (runningAbsMax a N)^(p-2)*adaptiveCompletedEnergy a c N≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N:=by
  let G:=runningAbsMax a N
  have hG0:0≤ G:=runningAbsMax_nonneg _ _
  have hP:0<p*(p-1):=mul_pos (by linarith) (by linarith)
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hC:adaptiveCompletedEnergy a c N=0:=le_antisymm (by
        have hh:=adaptiveCompleted_le_absMax a c N
        change adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*G^2) at hh
        rw [←hz] at hh
        simpa using hh) (adaptiveCompleted_nonneg _ _ _)
    rw [hC,mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (hP.le)) (adaptiveBregmanTotal_nonneg _ _ hp _)
  have hK:∀j≤ N,(1/2:ℝ)*lowerPowerCurvature p G*adaptiveResetSquare a c j≤ adaptiveBregmanReset a c p j:=by
    intro j hj
    unfold adaptiveResetSquare adaptiveBregmanReset
    by_cases hj0:j=0
    · simp [hj0]
    · rw [if_neg hj0,if_neg hj0]
      split_ifs with hr
      · exact powerBregman_strong_lower hp hp2 hG ((adaptiveHeld_bound a c (j-1)).trans (runningAbsMax_mono a (by omega))) (runningAbsMax_ge a hj)
      · simp
  have hS:(1/2:ℝ)*lowerPowerCurvature p G*adaptiveCompletedEnergy a c N≤ adaptiveBregmanCompleted a c p N:=by
    unfold adaptiveCompletedEnergy adaptiveBregmanCompleted
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hK j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hE:=hS.trans (show adaptiveBregmanCompleted a c p N≤ adaptiveBregmanTotal a c p N from
    le_add_of_nonneg_right (powerBregman_nonneg hp _ _))
  unfold lowerPowerCurvature at hE
  change G^(p-2)*adaptiveCompletedEnergy a c N≤_
  calc
    _=(2/(p*(p-1)))*((1/2:ℝ)*(p*(p-1)*G^(p-2))*adaptiveCompletedEnergy a c N):=by field_simp [hP.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left hE (by positivity)

lemma adaptive_completed_power_lt_two_bound (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^(p/2)≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N+(runningAbsMax a N)^p:=by
  let G:=runningAbsMax a N
  let C:=adaptiveCompletedEnergy a c N
  have hG0:0≤ G:=runningAbsMax_nonneg _ _
  have hC:0≤ C:=adaptiveCompleted_nonneg _ _ _
  have hP:0<p:=by linarith
  have h1:0≤ p/2:=by positivity
  have h2:0≤1-p/2:=by linarith
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hh:=adaptiveCompleted_le_absMax a c N
    change C≤(N+1:ℝ)*(4*G^2) at hh
    have hC0:C=0:=le_antisymm (by simpa [←hz] using hh) hC
    change C^(p/2)≤_
    rw [hC0,Real.zero_rpow (ne_of_gt (div_pos hP (by norm_num)))]
    exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hP.le (by linarith))) (adaptiveBregmanTotal_nonneg _ _ hp _)) (Real.rpow_nonneg hG0 _)
  let Z:=G^(p-2)*C
  have hZ:0≤ Z:=mul_nonneg (Real.rpow_nonneg hG0 _) hC
  have he:C^(p/2)=Z^(p/2)*(G^p)^(1-p/2):=by
    unfold Z
    rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) hC,←Real.rpow_mul hG0,←Real.rpow_mul hG0]
    rw [mul_comm (G^((p-2)*(p/2))) (C^(p/2)),mul_assoc,←Real.rpow_add hG]
    rw [show (p-2)*(p/2)+p*(1-p/2)=0 by ring,Real.rpow_zero,mul_one]
  change C^(p/2)≤_
  rw [he]
  calc
    _≤(Z+G^p)^(p/2)*(Z+G^p)^(1-p/2):=mul_le_mul
      (Real.rpow_le_rpow hZ (le_add_of_nonneg_right (Real.rpow_nonneg hG0 _)) h1)
      (Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) (le_add_of_nonneg_left hZ) h2)
      (Real.rpow_nonneg (Real.rpow_nonneg hG0 _) _) (Real.rpow_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) _)
    _=(Z+G^p)^(p/2+(1-p/2)):=(Real.rpow_add_of_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) h1 h2).symm
    _=Z+G^p:=by rw [show p/2+(1-p/2)=1 by ring,Real.rpow_one]
    _≤_:=add_le_add_left (adaptive_completed_lt_two_budget a c hp hp2 N) _
end
end R324

end

/-! ## R324.ActualAdaptiveBregmanLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma actual_cross_zero_Bregman_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N) μ∧
      (∫x,adaptiveBregmanTotal (fun i=>f i x) c p N ∂μ)≤∫x,powerPhi p (f N x) ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>adaptiveBregmanTotal (fun i=>f i x) c p k
  let H:ℕ→X→ℝ:=fun k x=>powerGrad p (adaptiveHeld (fun i=>f i x) c k)
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  let P:ℕ→X→ℝ:=fun k x=>powerPhi p (f k x)
  have hP:∀k,Integrable (P k) μ:=fun k=>integrable_power_of_bounded (hf k) (hM k) hM0 hp.le
  have hD:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hHm:∀k,Measurable (H k):=fun k=>(powerGrad_measurable p).comp (adaptiveHeld_measurable hm c k)
  have hHb:∀k x,|H k x|≤ p*M^(p-1):=by
    intro k x
    unfold H
    rw [powerGrad_abs hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ((adaptiveHeld_bound _ _ _).trans
      (runningAbsMax_le _ (fun j=>hM j x) _)) (by linarith)) (by linarith)
  have hHd:∀k,Integrable (fun x=>H k x*d k x) μ:=fun k=>by
    simpa only [mul_comm] using (hD k).bdd_mul_uniform (hHm k).aestronglyMeasurable
      ⟨p*M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hHb k x⟩
  have he:∀k,e (k+1)=(fun x=>e k x+(P (k+1) x-P k x)-H k x*d k x):=fun k=>funext fun x=>adaptiveBregmanTotal_step _ _ _ _
  have hI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,adaptiveBregmanTotal_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>rw [he];exact (ih.add ((hP _).sub (hP _))).sub (hHd k)
  have hB:∀k,(∫x,e k x ∂μ)≤∫x,P k x ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>adaptiveBregmanTotal_zero _ _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>Real.rpow_nonneg (abs_nonneg _) _
    | succ k ih=>
      rw [he]
      have hE:=integral_sub ((hI k).add ((hP (k+1)).sub (hP k))) (hHd k)
      simp only [Pi.add_apply,Pi.sub_apply] at hE
      have hAdd:=integral_add (hI k) ((hP (k+1)).sub (hP k))
      have hSub:=integral_sub (hP (k+1)) (hP k)
      simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub
      rw [hE,hAdd,hSub,
        show (∫x,H k x*d k x ∂μ)=0 from hCross k,sub_zero]
      linarith
  exact ⟨hI N,hB N⟩

theorem actual_adaptive_completed_Lp_below_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(hp2:p≤2)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2)) ∂μ)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_Bregman_energy hm hf hM0 hM hp N hCross
  have hN:∀x,0≤ adaptiveBregmanTotal (fun i=>f i x) c p N:=fun x=>adaptiveBregmanTotal_nonneg _ _ hp _
  let C:=2/(p*(p-1))
  have hC:0<C:=div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  let e:=fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N
  have hEm:Measurable e:=by
    unfold e adaptiveBregmanTotal adaptiveBregmanCompleted
    apply Measurable.add
    · exact Finset.measurable_sum _ (fun j _=>by
        unfold adaptiveBregmanReset
        by_cases hj:j=0
        · simp [hj]
        · simp only [if_neg hj]
          apply Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j))
            ((hm j).sub (adaptiveHeld_measurable hm c (j-1))).abs)
          unfold powerBregman
          exact (((powerPhi_measurable p).comp (hm j)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c (j-1)))).sub
            (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c (j-1))).mul ((hm j).sub (adaptiveHeld_measurable hm c (j-1))))
          exact measurable_const)
    · unfold powerBregman
      exact (((powerPhi_measurable p).comp (hm N)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c N))).sub
        (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c N)).mul ((hm N).sub (adaptiveHeld_measurable hm c N)))
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hE:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPt:∀x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2))≤
      ENNReal.ofReal C*ENNReal.ofReal (e x)+ENNReal.ofReal ((G x)^p):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (adaptive_completed_power_lt_two_bound (fun i=>f i x) c hp hp2 N)).trans_eq ?_
    change ENNReal.ofReal (C*e x+(G x)^p)=_
    rw [ENNReal.ofReal_add (mul_nonneg hC.le (hN x)) (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _),ENNReal.ofReal_mul hC.le]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left (f:=fun x=>ENNReal.ofReal C*ENNReal.ofReal (e x)) (measurable_const.mul hEm.ennreal_ofReal) _,lintegral_const_mul _ hEm.ennreal_ofReal]
  exact (add_le_add (mul_le_mul_right hE _) hMax).trans_eq (by unfold C;ring)

theorem actual_heatPath_adaptive_completed_Lp_below_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤ M)(hp:1<p)(hp2:p≤2):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:0≤ M:=(abs_nonneg (g 0)).trans (hM 0)
  apply actual_adaptive_completed_Lp_below_two (fun k=>heatPath_measurable s hmg k)
    (fun k=>heatPath_integrable s hmg hg hM k) hM0 (heatPath_bound s hmg hM) hp hp2 (n+1) _
    (actual_heatPath_max_Lp s hs hmg hg hM hp)
  intro k
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerGrad p (adaptiveHeld (fun j=>heatPath s g j z) c k)
  apply actual_heatPath_cross_zero s hs hmg hg hM k B
    ((powerGrad_measurable p).comp (adaptiveHeld_measurable (fun j=>heatPath_measurable s hmg j) c k))
    (fun z=>by unfold B;rw [powerGrad_abs hp];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      ((adaptiveHeld_bound _ _ _).trans (runningAbsMax_le _ (fun j=>heatPath_bound s hmg hM j z) _)) (by linarith)) (by linarith))
  intro i hi x z t
  unfold B
  congr 1
  apply adaptiveHeld_prefix_congr
  intro j hj
  exact heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
end
end R324

end
