module

public import R163.ActualCoerciveLinearPerturb
public import Mathlib.Analysis.Convex.Topology
public import R163.ActualGenericFiberOpen
public import R163.ActualConstructibleGate

/-! ## R163.ActualPolynomialLevelReceiver -/

@[expose] public section

/-! A real polynomial zero-set receiver with a single smooth perturbed
low-degree level. All prescribed labels survive on the actual original
cut complement, with controlled high-degree coercive objective. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_real_gate_in_open {n:ℕ} {G:CoordRing n} (hG:G≠0)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ x∈U,MvPolynomial.eval (realEmbed x) G≠0:=by
  by_contra H
  push_neg at H
  exact hG (complexPoly_zero_of_real_open G U hU hne H)

theorem actual_map_real_poly_degree {n:ℕ} (F:MvPolynomial (Fin n) ℝ):
    (MvPolynomial.map Complex.ofRealHom F).totalDegree=F.totalDegree:=by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ Complex.ofReal_injective]

theorem actual_map_real_poly_ne {n:ℕ} {F:MvPolynomial (Fin n) ℝ} (hF:F≠0):
    MvPolynomial.map Complex.ofRealHom F≠0:=fun h=> hF (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa using h))

theorem actual_real_polynomial_deriv_eval {n:ℕ} (F:MvPolynomial (Fin n) ℝ) (x:RealCoords n) (i:Fin n):
    MvPolynomial.eval (realEmbed x) (pderiv i (MvPolynomial.map Complex.ofRealHom F))=
      Complex.ofReal (MvPolynomial.eval x (pderiv i F)):=by
  rw [MvPolynomial.pderiv_map,actual_map_real_eval]

theorem continuous_linearPerturb_parameter {n:ℕ} (x:RealCoords n):
    Continuous (fun b:RealCoords n=> MvPolynomial.eval x (linearPerturb b)):=by
  simp only [linearPerturb_eval]
  exact continuous_finsetSum _ (fun i _=> (continuous_apply i).mul continuous_const)

theorem actual_polynomial_level_receiver {n:ℕ} {T:Type*} [Fintype T] [Nonempty T]
    (F P:MvPolynomial (Fin (n+1)) ℝ) (hF:F≠0)
    (x:T → RealCoords (n+1)) (hx:∀ i,x i∈polynomialComplement P)
    (hxF:∀ i,MvPolynomial.eval (x i) F=0):
    ∃ (H Q:MvPolynomial (Fin (n+1)) ℝ) (e:ℝ),
      H.totalDegree ≤ max 1 (2*F.totalDegree)  ∧  Q.totalDegree ≤ 2*P.totalDegree+2  ∧ 
      (∀ z:ComplexCoords (n+1),MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom H)=(e:ℂ) → 
        ∃ i,MvPolynomial.eval z (pderiv i (MvPolynomial.map Complex.ofRealHom H))≠0)  ∧ 
      (complexStationarySet (MvPolynomial.map Complex.ofRealHom H) (MvPolynomial.map Complex.ofRealHom Q) (e:ℂ)).Finite  ∧ 
      (∀ z,0 < MvPolynomial.eval z Q → z∈polynomialComplement P)  ∧ 
      (∃ R:ℝ,∀ z:RealCoords (n+1),R < ‖z‖ → MvPolynomial.eval z Q ≤ 0)  ∧ 
      ∀ i,∃ y∈connectedComponentIn (polynomialComplement P) (x i),
        MvPolynomial.eval y H=e  ∧  0 < MvPolynomial.eval y Q := by
  classical
  let U:=polynomialComplement P
  obtain ⟨δ,hδ,hxδ⟩:=actual_coercive_positive_at_finite P x hx
  let Q0:=coercivePoly P δ
  let Q1:=coercivePoly P (2*δ)
  let V (i:T):Set (RealCoords (n+1)):=connectedComponentIn U (x i)∩{z|0 < MvPolynomial.eval z Q1}
  have hV:∀ i,IsOpen (V i):=fun i=> (polynomialComplement_open P).connectedComponentIn.inter
    (isOpen_lt continuous_const (MvPolynomial.continuous_eval Q1))
  have hxV:∀ i,x i∈V i:=fun i=> ⟨mem_connectedComponentIn (hx i),hxδ i⟩
  have hboxes:∀ i,∃ r:ℝ,0 < r ∧ Metric.ball (x i) r⊆V i:=fun i=> 
    Metric.isOpen_iff.mp (hV i) (x i) (hxV i)
  choose r hr hrsub using hboxes
  let H0:=F^2
  let HC0:=MvPolynomial.map Complex.ofRealHom H0
  have hb0:∀ i,∃ y∈Metric.ball (x i) (r i),0 < MvPolynomial.eval y H0:=by
    intro i
    obtain ⟨y,hy,hyF⟩:=actual_real_gate_in_open (actual_map_real_poly_ne hF) _ Metric.isOpen_ball ⟨x i,Metric.mem_ball_self (hr i)⟩
    rw [actual_map_real_eval] at hyF
    refine ⟨y,hy,?_⟩
    rw [show H0=F^2 from rfl,map_pow]
    exact sq_pos_of_ne_zero (fun H=> hyF (by rw [H,Complex.ofReal_zero]))
  choose x1 hx1 hx1H using hb0
  have hx0:∀ i,MvPolynomial.eval (x i) H0=0:=fun i=> by simp [H0,hxF]
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) (fun i=> MvPolynomial.eval (x1 i) H0) Finset.univ_nonempty
  let lo:=MvPolynomial.eval (x1 i0) H0/4
  let hi:=MvPolynomial.eval (x1 i0) H0/2
  have hlo:0 < lo:=div_pos (hx1H i0) (by norm_num)
  have hhi:lo < hi:=by dsimp [lo,hi];linarith [hx1H i0]
  have hhi1:∀ i,hi < MvPolynomial.eval (x1 i) H0:=fun i=> 
    (half_lt_self (hx1H i0)).trans_le (hmin i (Finset.mem_univ _))
  let B: Set (RealCoords (n+1)):={b|∀ i,MvPolynomial.eval (x i) (H0+linearPerturb b) < lo ∧ 
    hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)}
  have hB:IsOpen B:=by
    have he:B=(⋂ i:T,{b:RealCoords (n+1)|MvPolynomial.eval (x i) (H0+linearPerturb b) < lo ∧ 
      hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)}):=by ext b; simp [B]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    change IsOpen ({b:RealCoords (n+1)|MvPolynomial.eval (x i) (H0+linearPerturb b) < lo}∩
      {b:RealCoords (n+1)|hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)})
    simp only [map_add]
    exact (isOpen_lt (continuous_const.add (continuous_linearPerturb_parameter _)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_linearPerturb_parameter _)))
  have hB0:(0:RealCoords (n+1))∈B:=by
    intro i
    simp only [map_add,linearPerturb_eval,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,hx0]
    exact ⟨hlo,hhi1 i⟩
  obtain ⟨G,hG,hGf⟩:=actual_regular_gradient_gate HC0
  obtain ⟨b,hb,hbG⟩:=actual_real_gate_in_open hG B hB ⟨0,hB0⟩
  let H:=H0+linearPerturb b
  let HC:=MvPolynomial.map Complex.ofRealHom H
  have hHC:HC=HC0+linearPerturb (realEmbed b):=by simp [HC,HC0,H,linearPerturb_map]
  have hsing:({z:ComplexCoords (n+1)|∀ i,MvPolynomial.eval z (pderiv i HC)=0}:Set (ComplexCoords (n+1))).Finite:=by
    rw [hHC]
    exact hGf (realEmbed b) hbG
  let Bad:= (fun z:ComplexCoords (n+1)=> MvPolynomial.eval z HC) '' {z|∀ i,MvPolynomial.eval z (pderiv i HC)=0}
  have hBad:Bad.Finite:=hsing.image _
  let BadR: Set ℝ:=Complex.ofReal ⁻¹' Bad
  have hBadR:BadR.Finite:=hBad.preimage Complex.ofReal_injective.injOn
  let I:=Ioo lo hi\BadR
  have hI:IsOpen I:=isOpen_Ioo.sdiff hBadR.isClosed
  obtain ⟨e0,he0,he0B⟩:∃ e:ℝ,e∈Ioo lo hi ∧ e∉BadR:=(Set.Ioo_infinite hhi).exists_notMem_finite hBadR
  let A:=δ/(2*(n+1:ℝ))
  have hA:0 < A:=by dsimp [A];positivity
  let O: Set (RealCoords (n+2)):={w|w 0∈I ∧ ‖Fin.tail w‖ < A}
  have hO:IsOpen O:=by
    change IsOpen ((fun w:RealCoords (n+2)=> w 0)⁻¹'I∩{w:RealCoords (n+2)|‖Fin.tail w‖ < A})
    have ht:Continuous (fun w:RealCoords (n+2)=> Fin.tail w):=continuous_pi (fun i=> continuous_apply i.succ)
    exact ((continuous_apply 0).isOpen_preimage I hI).inter (isOpen_lt ht.norm continuous_const)
  have hOne:O.Nonempty:=⟨Fin.cons (α:=fun _=>ℝ) e0 0,by
    change Fin.cons (α:=fun _=>ℝ) e0 (0:RealCoords (n+1)) 0∈I ∧ ‖Fin.tail (Fin.cons (α:=fun _=>ℝ) e0 (0:RealCoords (n+1)))‖ < A
    simp only [Fin.cons_zero,Fin.tail_cons,norm_zero]
    exact ⟨⟨he0,he0B⟩,hA⟩⟩
  let QC0:=MvPolynomial.map Complex.ofRealHom Q0
  obtain ⟨K,hK,hKf⟩:=actual_stationary_parameter_gate HC QC0
  obtain ⟨w,hw,hwK⟩:=actual_real_gate_in_open hK O hO hOne
  let e:=w 0
  let a:=Fin.tail w
  have hwe:w=Fin.cons e a:=(Fin.cons_self_tail w).symm
  have he: e∈I:=hw.1
  have ha:‖a‖ < A:=hw.2
  let Q:=Q0+linearPerturb a
  let QC:=MvPolynomial.map Complex.ofRealHom Q
  have hQC:QC=QC0+linearPerturb (realEmbed a):=by simp [QC,QC0,Q,linearPerturb_map]
  have hreg:∀ z:ComplexCoords (n+1),MvPolynomial.eval z HC=(e:ℂ)  → ∃ i,MvPolynomial.eval z (pderiv i HC)≠0:=by
    intro z hz
    by_contra Hbad
    push_neg at Hbad
    exact he.2 (show (e:ℂ)∈Bad from ⟨z,Hbad,hz⟩)
  have hfstat:(complexStationarySet HC QC (e:ℂ)).Finite:=by
    rw [hQC]
    apply hKf
    have heq:realEmbed w=Fin.cons (e:ℂ) (realEmbed a):=by funext i;cases i using Fin.cases  <;>  rfl
    rwa [heq] at hwK
  have hQpos:∀ z,0 < MvPolynomial.eval z Q → z∈U:=fun z hz=> 
    coercivePoly_pos_subset P (half_pos hδ) z (hz.trans_le (actual_coercive_linear_sandwich P δ hδ a ha z).2)
  obtain ⟨R,hR⟩:=coercivePoly_coercive P (half_pos hδ)
  have hQc:∀ z:RealCoords (n+1),R < ‖z‖ → MvPolynomial.eval z Q ≤ 0:=fun z hz=> 
    ((actual_coercive_linear_sandwich P δ hδ a ha z).2).trans (hR z hz)
  refine ⟨H,Q,e,?_,?_,hreg,hfstat,hQpos,⟨R,hQc⟩,?_⟩
  · apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_pow F 2).trans (by omega)) ((linearPerturb_degree b).trans (le_max_left _ _))
  · apply (totalDegree_add _ _).trans
    exact max_le (actual_coercivePoly_degree P δ) ((linearPerturb_degree a).trans (by omega))
  · intro i
    let l:ℝ → RealCoords (n+1):=fun t=> (1-t) • x i+t • x1 i
    have hl:Continuous l:=((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hstart:l 0=x i:=by simp [l]
    have hend:l 1=x1 i:=by simp [l]
    let f:ℝ → ℝ:=fun t=> MvPolynomial.eval (l t) H
    have hf:Continuous f:=(MvPolynomial.continuous_eval H).comp hl
    have hf0:f 0 < e:=by dsimp [f];rw [hstart];exact (hb i).1.trans he.1.1
    have hf1:e < f 1:=by dsimp [f];rw [hend];exact he.1.2.trans (hb i).2
    obtain ⟨t,ht,htf⟩:=intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn ⟨hf0.le,hf1.le⟩
    have htB:l t∈Metric.ball (x i) (r i):=by
      apply (convex_ball _ _).segment_subset (Metric.mem_ball_self (hr i)) (hx1 i)
      exact ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
    have htV:=hrsub i htB
    exact ⟨l t,htV.1,htf,htV.2.trans_le (actual_coercive_linear_sandwich P δ hδ a ha (l t)).1⟩

end
end R163.Actual

end

/-! ## R163.ActualHypersurfaceSharpDegree -/

@[expose] public section

/-! Sharper real hypersurface crossing degree: track the actual resultant
sum and absorb d² into dD when the cut degree dominates. For m real
coordinates the count is O_m(E^m D^(m−1)), matching the hypersurface
exponents, not the arbitrary lower-dimensional singular real locus. -/
namespace R163.Actual
open Set Polynomial MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_hypersurface_crossing_finite_sharp_degree {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hED:F.totalDegree≤D) (hq:q.totalDegree≤D)
    (T:Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))))
    (hT:∀ ℓ∈T,ℓ∈projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v) :
    T.card≤(2*F.totalDegree)*(33*F.totalDegree*D)^n := by
  classical
  by_cases hTN:T.Nonempty
  · let U:=polynomialComplement q
    have hchoose:∀ ℓ:T,∃ x:RealCoords (n+1),MvPolynomial.eval x F=0 ∧ x∈U ∧ x-v∈U ∧ realCellPair U v x=ℓ.val:=by
      intro ℓ
      obtain ⟨x,⟨⟨h1,h2⟩,h3⟩,he⟩:=hT ℓ.val ℓ.2
      exact ⟨x,h1,h2,h3,he⟩
    choose x hxF hxU hxv hxℓ using hchoose
    have hE:0<F.totalDegree:=by
      by_contra! hn
      have h0:F.totalDegree=0:=by omega
      have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have HH:=hxF ⟨hTN.choose,hTN.choose_spec⟩
      rw [he,MvPolynomial.eval_C] at HH
      exact hF (by rw [he,HH,map_zero])
    let P:=F^2
    have hP:P≠0:=pow_ne_zero _ hF
    let d:=P.totalDegree
    have hdE:d=2*F.totalDegree:=by
      unfold d P
      rw [pow_two,totalDegree_mul_of_isDomain hF hF]
      ring
    have hd:0<d:=by omega
    let Pc:=MvPolynomial.map Complex.ofRealHom P
    have hPc:Pc≠0:=fun h=>hP (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa [Pc] using h))
    have hPcdeg:Pc.totalDegree=d:=by
      unfold Pc d MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ Complex.ofReal_injective]
    obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hPc
    let a:=MvPolynomial.eval (realEmbed c) (homogeneousComponent Pc.totalDegree Pc)
    have ha:a≠0:=htop
    let A:=linearElimHom c Pc
    let B:=linearElimHom c (MvPolynomial.map Complex.ofRealHom q)
    let C:=linearElimHom c (translatePoly (realEmbed v) (MvPolynomial.map Complex.ofRealHom q))
    have hatop:=linearElim_top hc htop
    have hAd:A.natDegree=d:=hatop.1.trans hPcdeg
    have hAa:A.leadingCoeff=MvPolynomial.C a:=hatop.2
    have hAw:WeightedDegreeLE A d:=by rw [←hPcdeg];exact linearElim_weighted_degree _ _
    have hqd:(MvPolynomial.map Complex.ofRealHom q).totalDegree≤D:=(Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have hBw:WeightedDegreeLE B D:=weightedDegree_mono (linearElim_weighted_degree _ _) hqd
    have hCw:WeightedDegreeLE C D:=weightedDegree_mono (linearElim_weighted_degree _ _) ((translatePoly_degree _ _).trans hqd)
    let z:T→RealCoords n:=fun ℓ=>realLineBase c (x ℓ)
    let t0:T→ℝ:=fun ℓ=>x ℓ 0/c 0
    have hrec:∀ ℓ,realLineParam c (z ℓ) (t0 ℓ)=x ℓ:=fun ℓ=>realLineParam_reconstruct c (hc 0) _
    let A0:=fun ℓ:T=>A.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let B0:=fun ℓ:T=>B.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let C0:=fun ℓ:T=>C.map (MvPolynomial.eval (realEmbed (z ℓ)))
    have hA0:∀ ℓ,(A0 ℓ).natDegree=d:=by
      intro ℓ
      rw [show A0 ℓ=A.map (MvPolynomial.eval (realEmbed (z ℓ))) from rfl,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by rw [hAa,MvPolynomial.eval_C];exact ha),hAd]
    have hB0:∀ ℓ,B0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_polynomial_eval_complex c q (z ℓ) (t0 ℓ)
      change (B0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxU ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    have hC0:∀ ℓ,C0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_cut_eval c q (z ℓ) (t0 ℓ) v
      change (C0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxv ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    let bad:=fun ℓ:T=>badLevels (A0 ℓ) (B0 ℓ) (C0 ℓ)
    have hbad:∀ ℓ,(bad ℓ).Finite:=fun ℓ=>badLevels_finite _ _ _ (by rw [hA0];exact hd) (hB0 ℓ) (hC0 ℓ)
    let f:=fun ℓ:T=>fun t:ℝ=>MvPolynomial.eval (realLineParam c (z ℓ) t) P
    let L:=fun ℓ:T=>fun t:ℝ=>realCellPair U v (realLineParam c (z ℓ) t)
    haveI : Nonempty T:=⟨⟨hTN.choose,hTN.choose_spec⟩⟩
    have hcont:∀ ℓ,Continuous (fun t:ℝ=>realLineParam c (z ℓ) t):=fun ℓ=>(realLineParam_continuous c).comp (continuous_const.prodMk continuous_id)
    have hf:∀ ℓ,Continuous (f ℓ):=fun ℓ=>(MvPolynomial.continuous_eval P).comp (hcont ℓ)
    have hf0:∀ ℓ,f ℓ (t0 ℓ)=0:=by intro ℓ; change MvPolynomial.eval (realLineParam c (z ℓ) (t0 ℓ)) (F^2)=0;rw [hrec,map_pow,hxF,zero_pow (by decide)]
    have hfn:∀ ℓ t,0≤f ℓ t:=by intro ℓ t;change 0≤MvPolynomial.eval _ (F^2);rw [map_pow];exact sq_nonneg _
    have hff:∀ ℓ,({t:ℝ|f ℓ t=0}:Set ℝ).Finite:=by
      intro ℓ
      let p:=realLinePoly c (z ℓ) P
      have hp:p≠0:=by
        intro he
        have hh:=realLinePoly_map c (z ℓ) P
        change p.map Complex.ofRealHom=A0 ℓ at hh
        rw [he,Polynomial.map_zero] at hh
        have H:=hA0 ℓ
        rw [←hh,Polynomial.natDegree_zero] at H
        omega
      have he : {t:ℝ|f ℓ t=0}={t:ℝ|p.eval t=0}:=by ext t;change f ℓ t=0↔p.eval t=0;rw [realLinePoly_eval]
      rw [he]
      exact (real_polynomial_roots_finite_bound p hp).1
    have hL:∀ ℓ,∀ᶠ t in 𝓝 (t0 ℓ),L ℓ t=L ℓ (t0 ℓ):=by
      intro ℓ
      have H:=realCellPair_locally_constant_at U (polynomialComplement_open q) v (x ℓ) (hxU ℓ) (hxv ℓ)
      have hc':Tendsto (fun t:ℝ=>realLineParam c (z ℓ) t) (𝓝 (t0 ℓ)) (𝓝 (x ℓ)):=by
        have hh:ContinuousAt (fun t:ℝ=>realLineParam c (z ℓ) t) (t0 ℓ):=(hcont ℓ).continuousAt
        change Tendsto _ _ (𝓝 (realLineParam c (z ℓ) (t0 ℓ))) at hh
        rw [hrec] at hh;exact hh
      have H':=hc'.eventually H
      simpa only [L,hrec] using H'
    obtain ⟨ε,hε,hperturb⟩:=finite_common_positive_perturbation f L t0 bad hbad hf hf0 hfn hff hL
    let a1:=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ)))
    have ha1:=monic_normalized_sub ha hd hAd hAa ε
    have ha1w:WeightedDegreeLE a1 d:=weightedDegree_scale (weightedDegree_sub_C hAw (ε:ℂ)) _
    obtain ⟨R,hR,hgate⟩:=resultant_gate ha1.1 ha1.2 hd ha1w hBw hCw
    let p:=fun w:RealCoords n=>realLinePoly c w P-Polynomial.C ε
    obtain ⟨aR,haR,hp0⟩:=realLinePoly_exact_degree c P hc htop
    have hpdeg:∀ w,(p w).natDegree=d:=by
      intro w
      change (realLinePoly c w P-Polynomial.C ε).natDegree=d
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C,(hp0 w).1];exact hd),(hp0 w).1]
    have hplead:∀ w,(p w).leadingCoeff=aR:=by
      intro w
      have hlt:(Polynomial.C ε:Polynomial ℝ).degree<(realLinePoly c w P).degree:=by
        apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        rw [Polynomial.natDegree_C,Polynomial.degree_eq_natDegree (by intro he;exact haR (by rw [←(hp0 w).2,he,Polynomial.leadingCoeff_zero]))]
        exact_mod_cast hd.trans_eq (hp0 w).1.symm
      exact (Polynomial.leadingCoeff_sub_of_degree_lt hlt).trans (hp0 w).2
    have hpcoeff:∀ i,Continuous (fun w=>(p w).coeff i):=by
      intro i
      simpa only [p,Polynomial.coeff_sub] using (realLinePoly_coeff_continuous c P i).fun_sub (continuous_const (y:=(Polynomial.C ε).coeff i))
    have hpcont:Continuous (fun w:RealCoords n×ℝ=>(p w.1).eval w.2):=by
      have hh:Continuous (fun w:RealCoords n×ℝ=>MvPolynomial.eval (realLineParam c w.1 w.2) P - ε):=
        ((MvPolynomial.continuous_eval P).comp (realLineParam_continuous c)).sub continuous_const
      exact hh.congr (fun w=>by simp [p,realLinePoly_eval])
    have hpspec:∀ w:RealCoords n,a1.map (MvPolynomial.eval (realEmbed w))=
      Polynomial.C a⁻¹*(p w).map Complex.ofRealHom := by
      intro w
      rw [show a1=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ))) from rfl,normalized_eval_specialized]
      simp only [p,Polynomial.map_sub,Polynomial.map_C,realLinePoly_map]
      rfl
    have hgood:∀ w∈polynomialComplement R,∀ t,(p w).eval t=0→
      (p w).derivative.eval t≠0 ∧ realLineParam c w t∈U ∧ realLineParam c w t-v∈U := by
      intro w hw t ht
      have hroot:((a1.map (MvPolynomial.eval (realEmbed w))).eval (t:ℂ))=0:=by
        rw [hpspec,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,ht,map_zero,mul_zero]
      have HH:=(hgate w).mp hw (t:ℂ) hroot
      refine ⟨?_,?_,?_⟩
      · intro H
        apply HH.1
        rw [←Polynomial.derivative_map,hpspec,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_map,
          Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,H,map_zero,mul_zero]
      · intro H
        exact HH.2.1 ((line_polynomial_eval_complex c q w t).trans (by rw [H,Complex.ofReal_zero]))
      · intro H
        exact HH.2.2 ((line_cut_eval c q w t v).trans (by rw [H,Complex.ofReal_zero]))
    obtain ⟨hfinS,hcardS⟩:=good_base_root_label_bound c q v R p d aR haR hpdeg hplead hpcoeff hpcont hgood
    let S:={ℓ|∃ w∈polynomialComplement R,∃ t,(p w).eval t=0 ∧ ℓ=realCellPair U v (realLineParam c w t)}
    have hsub:(T:Set (Set (RealCoords (n+1))×Set (RealCoords (n+1))))⊆S := by
      intro ℓ hℓ
      let ℓ':T:=⟨ℓ,hℓ⟩
      obtain ⟨hbad',t,ht,hLt⟩:=hperturb ℓ'
      have hgate' : MvPolynomial.eval (z ℓ') R≠0 := by
        apply (hgate _).mpr
        have H:=outside_badLevels (A0 ℓ') (B0 ℓ') (C0 ℓ') hbad' ha
        rw [normalized_eval_specialized,←Polynomial.derivative_map,normalized_eval_specialized]
        exact H
      refine ⟨z ℓ',hgate',t,?_,?_⟩
      · change (realLinePoly c (z ℓ') P-Polynomial.C ε).eval t=0
        rw [Polynomial.eval_sub,realLinePoly_eval,Polynomial.eval_C]
        exact sub_eq_zero.mpr ht
      · change ℓ=L ℓ' t
        rw [hLt]
        change ℓ=realCellPair U v (realLineParam c (z ℓ') (t0 ℓ'))
        rw [hrec,hxℓ]
    have hcard := (Set.ncard_le_ncard hsub hfinS).trans hcardS
    rw [Set.ncard_coe_finset] at hcard
    apply hcard.trans
    rw [hdE]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hE1:1≤F.totalDegree:=by omega
    let E:=F.totalDegree
    have hE2:E*E≤E*D:=Nat.mul_le_mul_left E hED
    have hED1:1≤E*D:=by have H:0<E*D:=Nat.mul_pos (by omega) (by omega);omega
    have h5: R.totalDegree≤2*(2*E*(2*E-1)+2*(2*E)*D):=by simpa only [hdE] using hR
    nlinarith [Nat.sub_le (2*E) 1, Nat.mul_le_mul_left (2*E) (Nat.sub_le (2*E) 1)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTN,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_hypersurface_crossing_bound_sharp_degree {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hED:F.totalDegree≤D) (hq:q.totalDegree≤D) :
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard≤(2*F.totalDegree)*(33*F.totalDegree*D)^n := by
  classical
  let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
  let M:=(2*F.totalDegree)*(33*F.totalDegree*D)^n
  have hfin:S.Finite:=by
    by_contra hn
    have hn':S.Infinite:=hn
    obtain ⟨T,hT,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq hn' (M+1)
    have hh:=actual_hypersurface_crossing_finite_sharp_degree F q hF v D hD hED hq hTf.toFinset (fun x hx=>hT (hTf.mem_toFinset.mp hx))
    rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at hh
    change M+1≤M at hh
    omega
  exact ⟨hfin,by rw [Set.ncard_eq_toFinset_card _ hfin]; exact actual_hypersurface_crossing_finite_sharp_degree F q hF v D hD hED hq hfin.toFinset (fun x hx=> hfin.mem_toFinset.mp hx)⟩

end
end R163.Actual

end

/-! ## R163.ActualPlaneBezoutGeneral -/

@[expose] public section

/-! Exact B₁B₂ bound for any two nonzero bivariate polynomials with
finite common complex zero set, without a primality premise. This is
a reusable additional step toward nonproper higher-dimensional affine
Bézout, not a proof of that entire theorem. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem plane_prime_zeros_infinite {p:CoordRing 2} (hp:Prime p):
    ({x:ComplexCoords 2 | MvPolynomial.eval x p=0}:Set (ComplexCoords 2)).Infinite := by
  let V:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0}
  have hV:V=MvPolynomial.zeroLocus ℂ (Ideal.span {p}):=by
    rw [complex_zeroLocus_span]
    ext x;simp [V]
  have hI:(Ideal.span {p}).IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hvan:MvPolynomial.vanishingIdeal ℂ V=Ideal.span {p}:=by
    rw [hV]
    letI:(Ideal.span {p}).IsPrime:=hI
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) _
  have hVir:IsIrreducibleAlgebraic V:=⟨hV.symm ▸ actual_zeroLocus_algebraic _,hvan.symm ▸ hI⟩
  have hd:complexDimension V=(1:WithBot ℕ∞):=by
    change ringKrullDim (CoordRing 2⧸MvPolynomial.vanishingIdeal ℂ V)=_
    rw [hvan]
    exact prime_hypersurface_dim hp
  have hd':complexDimension V=((1:ℕ):WithBot ℕ∞):=by simpa using hd
  obtain ⟨g,M,hgi,hgin,hg⟩:=actual_exact_linear_normalization hVir hd'
  have hsurj:=linearNormalization_surjective hVir.1 g M hg hgin hgi
  haveI:Infinite (ComplexCoords 1):=Infinite.of_injective (fun a:ℂ=>fun _:Fin 1=>a) (fun a b h=>congrFun h 0)
  intro hfin
  have H: (univ:Set (ComplexCoords 1)).Finite:=hsurj ▸ hfin.image _
  exact Set.infinite_univ H

theorem finite_plane_common_zeros_factor_not_dvd {p q r:CoordRing 2}
    (hr:Prime r) (hrp:r∣p)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ¬r∣q := by
  intro hrq
  have hs:{x:ComplexCoords 2|MvPolynomial.eval x r=0}⊆{x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:=by
    intro x hx
    obtain ⟨u,hu⟩:=hrp
    obtain ⟨v,hv⟩:=hrq
    have hh:MvPolynomial.eval x r=0:=hx
    simp [hu,hv,hh]
  exact plane_prime_zeros_infinite hr (hf.subset hs)

theorem totalDegree_multiset_prod {L:Multiset (CoordRing 2)}
    (hn:∀ p∈L,p≠0):L.prod.totalDegree=(L.map MvPolynomial.totalDegree).sum:=by
  induction L using Multiset.induction_on with
  | empty=>simp
  | cons a L ih=>
    have ha:a≠0:=hn a (Multiset.mem_cons_self _ _)
    have hL:∀ p∈L,p≠0:=fun p hp=>hn p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.prod_cons,totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero (fun h=>hL 0 h rfl)),
      Multiset.map_cons,Multiset.sum_cons,ih hL]

/-- Full sharp product degree bound for any finite common zero set of
two nonzero actual complex bivariate polynomials. -/
theorem actual_plane_bezout_finite {p q:CoordRing 2} (hp:p≠0) (hq:q≠0)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).ncard≤p.totalDegree*q.totalDegree := by
  classical
  let S:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  let F:=hf.toFinset
  letI:StrongNormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
  let L:=UniqueFactorizationMonoid.normalizedFactors p
  let R:=L.toFinset
  have hprime:∀ r∈R,Prime r:=fun r hr=>UniqueFactorizationMonoid.prime_of_normalized_factor r (Multiset.mem_toFinset.mp hr)
  have hdvd:∀ r∈R,r∣p:=fun r hr=>UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hr)
  let T (r:CoordRing 2):Finset (ComplexCoords 2):=F.filter (fun x=>MvPolynomial.eval x r=0)
  have hcover:F⊆R.biUnion T:=by
    intro x hx
    have hs:x∈S:=hf.mem_toFinset.mp hx
    have hpx:MvPolynomial.eval x p=0:=hs.1
    obtain ⟨u,he⟩:=UniqueFactorizationMonoid.prod_normalizedFactors hp
    have hL:MvPolynomial.eval x L.prod=0:=by
      -- Associated normalized factor product and p have the same zero locus.
      have H:=congrArg (MvPolynomial.eval x) he
      simp only [map_mul,hpx] at H
      exact (mul_eq_zero.mp H).resolve_right ((u.isUnit.map (MvPolynomial.eval x)).ne_zero)
    rw [map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hL
    obtain ⟨r,hr,hzero⟩:=hL
    have hrR:r∈R:=Multiset.mem_toFinset.mpr hr
    exact Finset.mem_biUnion.mpr ⟨r,hrR,Finset.mem_filter.mpr ⟨hx,hzero⟩⟩
  have hT:∀ r∈R,(T r).card≤r.totalDegree*q.totalDegree:=by
    intro r hr
    apply actual_plane_bezout (hprime r hr) hq (finite_plane_common_zeros_factor_not_dvd (hprime r hr) (hdvd r hr) hf) (T r)
    intro x hx
    have H:=Finset.mem_filter.mp hx
    exact ⟨H.2,(hf.mem_toFinset.mp H.1).2⟩
  have hsum:(∑ r∈R,r.totalDegree)≤p.totalDegree:=by
    have hL:∀ r∈L,r≠0:=fun r hr=>(UniqueFactorizationMonoid.prime_of_normalized_factor r hr).ne_zero
    have hprod:=totalDegree_multiset_prod hL
    have hassoc:=UniqueFactorizationMonoid.prod_normalizedFactors hp
    obtain ⟨u,he⟩:=hassoc
    have hLne:L.prod≠0:=Multiset.prod_ne_zero (fun h=>hL 0 h rfl)
    have hd:L.prod.totalDegree≤p.totalDegree:=by
      rw [←he,totalDegree_mul_of_isDomain hLne u.ne_zero]
      exact Nat.le_add_right _ _
    apply le_trans _ hd
    rw [hprod]
    change ((L.dedup).map MvPolynomial.totalDegree).sum≤(L.map MvPolynomial.totalDegree).sum
    obtain ⟨S',hS'⟩:=Multiset.le_iff_exists_add.mp (Multiset.dedup_le L)
    have HH:=congrArg (fun M:Multiset (CoordRing 2)=>(M.map MvPolynomial.totalDegree).sum) hS'
    change (L.map MvPolynomial.totalDegree).sum=((L.dedup+S').map MvPolynomial.totalDegree).sum at HH
    rw [Multiset.map_add,Multiset.sum_add] at HH
    rw [HH]
    exact Nat.le_add_right _ _

  rw [Set.ncard_eq_toFinset_card S hf]
  calc
    F.card≤(R.biUnion T).card:=Finset.card_le_card hcover
    _≤∑ r∈R,(T r).card:=Finset.card_biUnion_le
    _≤∑ r∈R,r.totalDegree*q.totalDegree:=Finset.sum_le_sum hT
    _=(∑ r∈R,r.totalDegree)*q.totalDegree:=by rw [Finset.sum_mul]
    _≤_:=Nat.mul_le_mul_right _ hsum

end
end R163.Actual

end

/-! ## R163.ActualAffinePlaneSections -/

@[expose] public section

/-! Exact degree-product bound on any genuine finite section by an
affine complex two-plane, even when polynomial restrictions vanish
identically. The higher-dimensional total-degree/additivity step is
separate. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_plane_bezout_finite_any (p q:CoordRing 2)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).ncard≤p.totalDegree*q.totalDegree := by
  classical
  let S:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  have hf':S.Finite:=hf
  by_cases hp:p=0
  · have he:S=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      by_cases hq:q=0
      · have hu:S=univ:=by ext z;simp [S,hp,hq]
        haveI:Infinite (ComplexCoords 2):=Infinite.of_injective (fun t:ℂ=>fun _:Fin 2=>t) (fun a b h=>congrFun h 0)
        exact Set.infinite_univ (hu ▸ hf')
      · let I:=MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords 2))
        letI:I.IsMaximal:=inferInstance
        letI:I.IsPrime:=Ideal.IsMaximal.isPrime inferInstance
        have hqI:q∈I:=(mem_complex_point_ideal x q).mpr hx.2
        letI:StrongNormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
        obtain ⟨r,hr,hrq,hrI⟩:=prime_factor_in_ideal I hq hqI
        have hs:{z:ComplexCoords 2|MvPolynomial.eval z r=0}⊆ S:=by
          intro z hz
          obtain ⟨b,hb⟩:=hrq
          have H:MvPolynomial.eval z r=0:=hz
          simp [S,hp,hb,H]
        exact plane_prime_zeros_infinite hr (hf'.subset hs)
    rw [show ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2))=S from rfl,he]
    simp
  by_cases hq:q=0
  · have he:S=∅:=by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let I:=MvPolynomial.vanishingIdeal ℂ ({x}:Set (ComplexCoords 2))
      letI:I.IsMaximal:=inferInstance
      letI:I.IsPrime:=Ideal.IsMaximal.isPrime inferInstance
      have hpI:p∈I:=(mem_complex_point_ideal x p).mpr hx.1
      letI:StrongNormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
      obtain ⟨r,hr,hrp,hrI⟩:=prime_factor_in_ideal I hp hpI
      have hs:{z:ComplexCoords 2|MvPolynomial.eval z r=0}⊆ S:=by
        intro z hz
        obtain ⟨b,hb⟩:=hrp
        have H:MvPolynomial.eval z r=0:=hz
        simp [S,hq,hb,H]
      exact plane_prime_zeros_infinite hr (hf'.subset hs)
    rw [show ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2))=S from rfl,he]
    simp
  exact actual_plane_bezout_finite hp hq hf

theorem complexLinearPullback_degree {n s:ℕ}
    (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (p:CoordRing s):
    (complexLinearPullback L p).totalDegree≤p.totalDegree := by
  classical
  let F:CoordRing s→ₐ[ℂ]CoordRing n:=MvPolynomial.aeval (linearComponentPoly L)
  change (F p).totalDegree≤_
  have he:F p=∑ m∈p.support,F (MvPolynomial.monomial m (p.coeff m)):=by
    rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hsum:∑ i:Fin s,(linearComponentPoly L i^m i).totalDegree≤∑ i,m i:=by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (linearComponentPoly_degree L i))
  apply hsum.trans
  have he:m.sum (fun _ e=>e)=∑ i,m i:=Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←he]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

def actualAffinePullback {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s):CoordRing n:=complexLinearPullback L (translatePoly (-a) p)

theorem actualAffinePullback_eval {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s) (x:ComplexCoords n):
    MvPolynomial.eval x (actualAffinePullback L a p)=MvPolynomial.eval (a+L x) p:=by
  rw [actualAffinePullback,complexLinearPullback_eval,translatePoly_eval]
  simp [add_comm]

theorem actualAffinePullback_degree {n s:ℕ} (L:ComplexCoords n →ₗ[ℂ] ComplexCoords s) (a:ComplexCoords s)
    (p:CoordRing s):(actualAffinePullback L a p).totalDegree≤p.totalDegree:=
  (complexLinearPullback_degree L _).trans (translatePoly_degree (-a) p)

theorem actual_affine_plane_section_Bezout {n:ℕ} (L:ComplexCoords 2 →ₗ[ℂ] ComplexCoords n)
    (hL:Function.Injective L) (a:ComplexCoords n) (p q:CoordRing n)
    (hf:({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n)).Finite):
    ({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n)).ncard≤p.totalDegree*q.totalDegree := by
  let f:=fun z:ComplexCoords 2=>a+L z
  let P:=actualAffinePullback L a p
  let Q:=actualAffinePullback L a q
  let S:Set (ComplexCoords 2):={z|MvPolynomial.eval z P=0∧MvPolynomial.eval z Q=0}
  let T:Set (ComplexCoords n):={x| x∈Set.range f∧MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  have hfi:Function.Injective f:=fun x y h=>hL (add_left_cancel h)
  have hST:f '' S=T:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨⟨z,rfl⟩,?_⟩
      have hp:MvPolynomial.eval z P=0:=hz.1
      have hq:MvPolynomial.eval z Q=0:=hz.2
      rw [show P=actualAffinePullback L a p from rfl,actualAffinePullback_eval] at hp
      rw [show Q=actualAffinePullback L a q from rfl,actualAffinePullback_eval] at hq
      exact ⟨hp,hq⟩
    · intro hx
      obtain ⟨z,rfl⟩:=hx.1
      refine ⟨z,⟨?_,?_⟩,rfl⟩
      · change MvPolynomial.eval z (actualAffinePullback L a p)=0
        rw [actualAffinePullback_eval]
        exact hx.2.1
      · change MvPolynomial.eval z (actualAffinePullback L a q)=0
        rw [actualAffinePullback_eval]
        exact hx.2.2
  have hT:T.Finite:=hf
  have hS:S.Finite:=(hST.symm ▸ hT).of_finite_image hfi.injOn
  rw [show ({x:ComplexCoords n| x∈Set.range (fun z:ComplexCoords 2=>a+L z)∧
      MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords n))=T from rfl,←hST,Set.ncard_image_of_injective _ hfi]
  exact (actual_plane_bezout_finite_any P Q hS).trans (Nat.mul_le_mul (actualAffinePullback_degree L a p) (actualAffinePullback_degree L a q))

end
end R163.Actual

end

/-! ## R163.ActualSylvesterUnequalWeights -/

@[expose] public section

/-! Sylvester determinant product-degree bound even when the actual
degrees in the eliminated variable are strictly smaller than the total
multivariate degrees. No artificial padded leading rows are used.
This is the exact degree budget useful in the general affine projection
Bézout bridge. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000

def unequalColumnBudget (a b d e:ℕ) (j:Fin (e+d)):ℕ :=
  Fin.addCases (fun i:Fin e=>a+i.val) (fun i:Fin d=>b+i.val) j

theorem unequalColumnBudget_sum (a b d e:ℕ) (hd:d≤a) (he:e≤b):
    ∑ j:Fin (e+d),unequalColumnBudget a b d e j=
      ((a-d)*e+(b-e)*d+d*e)+∑ j:Fin (e+d),j.val := by
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [unequalColumnBudget,Fin.addCases_left,Fin.addCases_right]
  change (Finset.univ.sum (fun i:Fin e=>a+i.val))+(Finset.univ.sum (fun i:Fin d=>b+i.val))=
    ((a-d)*e+(b-e)*d+d*e)+((Finset.univ.sum (fun i:Fin e=>i.val))+(Finset.univ.sum (fun i:Fin d=>e+i.val)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ha:a=(a-d)+d:=by omega
  have hb:b=(b-e)+e:=by omega
  conv_lhs => rw [ha,hb]
  simp only [Nat.cast_id]
  ring

theorem sylvesterColumn_unequal_weightedDegree {n a b d e:ℕ}
    {f g:Polynomial (CoordRing n)} (hf:WeightedDegreeLE f a) (hg:WeightedDegreeLE g b)
    (j:Fin (e+d)):
    WeightedDegreeLE (sylvesterColumn f g j) (unequalColumnBudget a b d e j) := by
  cases j using Fin.addCases
  · rename_i j
    rw [sylvesterColumn,unequalColumnBudget,Fin.addCases_left,Fin.addCases_left]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hf (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)
  · rename_i j
    rw [sylvesterColumn,unequalColumnBudget,Fin.addCases_right,Fin.addCases_right]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hg (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)

theorem sylvester_weighted_degree_actual_sizes {n a b d e:ℕ}
    {f g:Polynomial (CoordRing n)} (hf:WeightedDegreeLE f a) (hg:WeightedDegreeLE g b)
    (hd:d≤a) (he:e≤b) :
    (sylvester d e f g).totalDegree≤a*b := by
  unfold sylvester
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ hσ
  apply (totalDegree_smul_le _ _).trans
  by_cases hz:(∏ i:Fin (e+d),sylvesterMatrix d e f g (σ i) i)=0
  · simp [hz]
  · apply (totalDegree_finsetProd _ _).trans
    have H : ∀ i:Fin (e+d),(sylvesterMatrix d e f g (σ i) i).totalDegree+(σ i).val≤unequalColumnBudget a b d e i := by
      intro i
      exact (sylvesterColumn_unequal_weightedDegree hf hg i) (σ i).val
        ((Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i))
    have hb:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>H i)
    rw [Finset.sum_add_distrib,unequalColumnBudget_sum a b d e hd he] at hb
    rw [Equiv.sum_comp σ Fin.val] at hb
    have hcut:(∑ i:Fin (e+d),(sylvesterMatrix d e f g (σ i) i).totalDegree)≤(a-d)*e+(b-e)*d+d*e:=by omega
    apply hcut.trans
    have ha:a=(a-d)+d:=by omega
    have hb':b=(b-e)+e:=by omega
    calc
      _≤(a-d)*(b-e)+((a-d)*e+(b-e)*d+d*e):=Nat.le_add_left _ _
      _=a*b:=by
        calc
          _=((a-d)+d)*((b-e)+e):=by ring
          _=a*b:=by rw [←ha,←hb']

theorem actual_multivariate_resultant_degree {n:ℕ} (p q:CoordRing (n+1)):
    let f:=MvPolynomial.finSuccEquiv ℂ n p
    let g:=MvPolynomial.finSuccEquiv ℂ n q
    (sylvester f.natDegree g.natDegree f g).totalDegree≤p.totalDegree*q.totalDegree:=by
  dsimp only
  exact sylvester_weighted_degree_actual_sizes (weightedDegree_finSucc p) (weightedDegree_finSucc q)
    (weightedDegree_natDegree (weightedDegree_finSucc p)) (weightedDegree_natDegree (weightedDegree_finSucc q))
/-- Nonzero Sylvester determinant over an arbitrary field, by actual
linear dependence of its coefficients and the coprime syzygy. -/
theorem sylvester_ne_zero_of_isCoprime {K:Type*} [Field K] {d D:ℕ}
    (f g:Polynomial K) (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (hcop:IsCoprime f g):sylvester d D f g≠0 := by
  intro h
  have hf0:f≠0:=by intro hz;simp [hz] at hf;omega
  obtain ⟨z,hz,hM⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w:=coeffBlock (fun i:Fin D=>z (Fin.castAdd d i))
  let v:=coeffBlock (fun i:Fin d=>z (Fin.natAdd D i))
  have hp : f*w+g*v=∑ j:Fin (D+d),Polynomial.C (z j)*sylvesterColumn f g j := by
    rw [Fin.sum_univ_add]
    unfold w v coeffBlock
    simp only [sylvesterColumn,Fin.addCases_left,Fin.addCases_right,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hdeg : (f*w+g*v).natDegree<D+d := by
    rw [hp]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=D+d-1) ?_).trans_lt (by omega)
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (sylvesterColumn_degree f g hf.le hg j))
  have hsum0 : f*w+g*v=0 := by
    ext i
    by_cases hi:i<D+d
    · have he:=congrFun hM (⟨i,hi⟩:Fin (D+d))
      rw [hp,Polynomial.finsetSum_coeff]
      change ∑ j:Fin (D+d),(Polynomial.C (z j)*sylvesterColumn f g j).coeff i=0
      simp only [Polynomial.coeff_C_mul]
      change (∑ j:Fin (D+d),(sylvesterColumn f g j).coeff i*z j)=0 at he
      simpa only [mul_comm] using he
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hi)),Polynomial.coeff_zero]
  have hdvd:f∣v := hcop.dvd_of_dvd_mul_left (show f∣g*v by
    refine ⟨-w,?_⟩
    rw [mul_neg,eq_neg_iff_add_eq_zero,add_comm]
    exact hsum0)
  have hv0:v=0 := by
    by_cases hzero:v=0
    · exact hzero
    · exfalso
      have hh:=natDegree_le_of_dvd hdvd hzero
      have hdv : v.degree<d := coeffBlock_degree (fun i:Fin d=>z (Fin.natAdd D i))
      rw [degree_eq_natDegree hzero] at hdv
      rw [hf] at hh
      exact not_lt_of_ge hh (WithBot.coe_lt_coe.mp hdv)
  have hw0:w=0 := (mul_eq_zero.mp (by simpa [hv0] using hsum0)).resolve_left hf0
  apply hz
  funext j
  cases j using Fin.addCases
  · exact (coeffBlock_coeff (fun i:Fin D=>z (Fin.castAdd d i)) _).symm.trans (by rw [show coeffBlock _=w from rfl,hw0,Polynomial.coeff_zero]; rfl)
  · exact (coeffBlock_coeff (fun i:Fin d=>z (Fin.natAdd D i)) _).symm.trans (by rw [show coeffBlock _=v from rfl,hv0,Polynomial.coeff_zero]; rfl)

theorem actual_prime_resultant_ne_zero {n:ℕ} {p q:CoordRing (n+1)}
    (hp:Prime p) (hq:Prime q) (hn:¬p∣q)
    (hfpos:0<(MvPolynomial.finSuccEquiv ℂ n p).natDegree)
    (hgpos:0<(MvPolynomial.finSuccEquiv ℂ n q).natDegree):
    let f:=MvPolynomial.finSuccEquiv ℂ n p
    let g:=MvPolynomial.finSuccEquiv ℂ n q
    sylvester f.natDegree g.natDegree f g≠0 := by
  classical
  dsimp only
  let e:=MvPolynomial.finSuccEquiv ℂ n
  let f:=e p
  let g:=e q
  change sylvester f.natDegree g.natDegree f g≠0
  have hfirr:Irreducible f:=(MulEquiv.irreducible_iff e).mpr hp.irreducible
  have hgirr:Irreducible g:=(MulEquiv.irreducible_iff e).mpr hq.irreducible
  have hnd:¬f∣g:=by
    rintro ⟨r,hr⟩
    apply hn
    refine ⟨e.symm r,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply]
    exact hr
  let A:=CoordRing n
  letI:StrongNormalizationMonoid A:=UniqueFactorizationMonoid.normalizationMonoid
  letI:=UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let K:=FractionRing A
  letI:Field K:=by dsimp [K];infer_instance
  letI:DecidableEq K:=Classical.decEq K
  letI:IsPrincipalIdealRing K[X]:=by infer_instance
  let φ:=algebraMap A K
  let F:=f.map φ
  let G:=g.map φ
  have hfprim:=hfirr.isPrimitive (Nat.ne_of_gt hfpos)
  have hgprim:=hgirr.isPrimitive (Nat.ne_of_gt hgpos)
  have hFirr:Irreducible F:=hfprim.irreducible_iff_irreducible_map_fraction_map.mp hfirr
  have hGirr:Irreducible G:=hgprim.irreducible_iff_irreducible_map_fraction_map.mp hgirr
  have hFG:¬F∣G:=fun h=>hnd ((hfprim.dvd_iff_fraction_map_dvd_fraction_map K (q:=g)).mpr h)
  have hcop:IsCoprime F G:=isCoprime_of_irreducible_dvd (x:=F) (y:=G) (fun h=>hFirr.ne_zero h.1)
    (fun z hz hzf hzg=>hFG ((hz.dvd_symm hFirr hzf).trans hzg))
  have hfdeg:F.natDegree=f.natDegree:=Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (fun h=> (Polynomial.leadingCoeff_ne_zero.mpr hfirr.ne_zero) ((IsFractionRing.injective A K) (h.trans (map_zero φ).symm)))
  have hgdeg:G.natDegree=g.natDegree:=Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (fun h=> (Polynomial.leadingCoeff_ne_zero.mpr hgirr.ne_zero) ((IsFractionRing.injective A K) (h.trans (map_zero φ).symm)))
  have hR:=sylvester_ne_zero_of_isCoprime F G hfpos hfdeg hgdeg.le hcop
  intro hz
  apply hR
  rw [←sylvester_map φ,hz,map_zero]

/-- The common zero locus of two distinct prime hypersurfaces, projected
by deleting the first coordinate, is annihilated by a genuine nonzero
polynomial of product total degree, provided both have positive degree
in that coordinate. -/
theorem actual_prime_intersection_projection_equation {n:ℕ} {p q:CoordRing (n+1)}
    (hp:Prime p) (hq:Prime q) (hn:¬p∣q)
    (hfpos:0<(MvPolynomial.finSuccEquiv ℂ n p).natDegree)
    (hgpos:0<(MvPolynomial.finSuccEquiv ℂ n q).natDegree):
    ∃ R:CoordRing n,R≠0∧R.totalDegree≤p.totalDegree*q.totalDegree∧
      ∀ z:ComplexCoords (n+1),MvPolynomial.eval z p=0→MvPolynomial.eval z q=0→
        MvPolynomial.eval (Fin.tail z) R=0 := by
  let f:=MvPolynomial.finSuccEquiv ℂ n p
  let g:=MvPolynomial.finSuccEquiv ℂ n q
  let R:=sylvester f.natDegree g.natDegree f g
  refine ⟨R,actual_prime_resultant_ne_zero hp hq hn hfpos hgpos,actual_multivariate_resultant_degree p q,?_⟩
  intro z hpz hqz
  let y:=Fin.tail z
  let a:=z 0
  have he:z=Fin.cons a y:=(Fin.cons_self_tail z).symm
  have hp0:(f.map (MvPolynomial.eval y)).eval a=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval',←he]
    exact hpz
  have hq0:(g.map (MvPolynomial.eval y)).eval a=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval',←he]
    exact hqz
  change MvPolynomial.eval y (sylvester f.natDegree g.natDegree f g)=0
  rw [sylvester_map]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i=>a^i.val,?_,?_⟩
  · intro h
    have hfpos':0<f.natDegree:=hfpos
    have H:=congrFun h (⟨0,by omega⟩:Fin (g.natDegree+f.natDegree))
    simp at H
  · funext j
    change ∑ i:Fin (g.natDegree+f.natDegree),a^i.val*(sylvesterColumn (f.map (MvPolynomial.eval y)) (g.map (MvPolynomial.eval y)) j).coeff i.val=0
    simp_rw [mul_comm (a^_)]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(sylvesterColumn (f.map (MvPolynomial.eval y)) (g.map (MvPolynomial.eval y)) j).coeff i*a^i)]
    rw [←Polynomial.eval_eq_sum_range' (sylvesterColumn_degree _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le j)]
    exact sylvesterColumn_eval _ _ a hp0 hq0 j


end
end R163.Actual

end

/-! ## R163.ActualProjectedIntersectionB2 -/

@[expose] public section

/-! A sharper B²-degree annihilator of the true translated intersection
after a single chosen finite normalization. This is an upper bound on
the degree of an annihilating polynomial, not on the sum of the
irreducible-component projective degrees of the intersection itself. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem positive_first_degree_of_surjective_tail {k:ℕ} {p:CoordRing (k+1)} (hp:p≠0)
    (hs:∀ y:ComplexCoords k,∃ a:ℂ,MvPolynomial.eval (Fin.cons a y) p=0):
    0<(MvPolynomial.finSuccEquiv ℂ k p).natDegree := by
  by_contra! h
  let f:=MvPolynomial.finSuccEquiv ℂ k p
  have hd:f.natDegree=0:=Nat.eq_zero_of_le_zero (show f.natDegree≤0 from h)
  have he:=Polynomial.eq_C_of_natDegree_eq_zero hd
  have H:f.coeff 0=0:=by
    apply MvPolynomial.funext
    intro y
    obtain ⟨a,ha⟩:=hs y
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at ha
    change (f.map (MvPolynomial.eval y)).eval a=0 at ha
    have ha':((Polynomial.C (f.coeff 0)).map (MvPolynomial.eval y)).eval a=0:=by rw [←he];exact ha
    rwa [Polynomial.map_C,Polynomial.eval_C] at ha'
  exact hp ((MvPolynomial.finSuccEquiv ℂ k).injective (by change f=0;rw [he,H,map_zero]))

theorem translated_set_has_exterior {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ∃ x∈translated V (realEmbed t),x∉V := by
  by_contra! H
  apply hl
  have hsub:V⊆translated V (realEmbed (-t)):=by
    intro x hx
    change x-realEmbed (-t)∈V
    rw [show realEmbed (-t)= -realEmbed t from by funext i;simp [realEmbed,Pi.neg_apply]]
    rw [sub_neg_eq_add]
    apply H
    change x+realEmbed t-realEmbed t∈V
    simpa
  exact real_line_of_translation_subset hV hp (neg_ne_zero.mpr ht) hsub

theorem actual_projected_translation_annihilator {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧(V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B)∧
      ∀ t:RealCoords n,t≠0→∃ F:MvPolynomial (Fin k) ℝ,F≠0∧F.totalDegree≤B^2∧
        ∀ x∈realPart V∩{x|x-t∈realPart V},MvPolynomial.eval (realMatrixProjection M x) F=0 := by
  obtain ⟨H,hH,hgen⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgin,hM⟩:=actual_normalization_dense n k hV.1 hV.2.1 U (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let π:=complexMatrixProjection M
  have hsurj:π '' V=univ:=linearNormalization_surjective hV.1.1 g M hM hgin hgi
  refine ⟨M,hsurj,fun y=>exact_projective_normalization_fiber hV.1 hV.2.1 H hgen M y0 hMU g hgin hM y,?_⟩
  intro t ht
  obtain ⟨z,hz,hzV⟩:=translated_set_has_exterior hV.1.1 hp hl ht
  let T:=V∩π⁻¹'{π z}
  have hTf:T.Finite:=linearNormalization_finite_fibers g M hM hgin _
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hTf (fun h=>hzV h.1)
  let π':=complexMatrixProjection (Fin.cons a M)
  obtain ⟨p',hp',himage⟩:=integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgin a
  have hPd:p'.totalDegree≤B:=actual_projective_extra_image_degree H hgen M y0 hMU a hp' himage
  have hpx:MvPolynomial.eval (π' z) p'≠0:=by
    intro he
    have H':π' z∈π' '' V:=himage.symm ▸ (show π' z∈{u|MvPolynomial.eval u p'=0} from he)
    obtain ⟨u,hu,huz⟩:=H'
    have huT:u∈T:=⟨hu,by
      have H:=congrArg Fin.tail huz
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha u huT (congrFun huz 0).symm
  let q:=translatePoly (π' (realEmbed t)) p'
  have hq:Prime q:=translatePoly_prime _ hp'
  have hqd:q.totalDegree≤B:=(translatePoly_degree _ _).trans hPd
  have hqzero (w:ComplexCoords n) (hw:w∈translated V (realEmbed t)):MvPolynomial.eval (π' w) q=0:=by
    change w-realEmbed t∈V at hw
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H':π' (w-realEmbed t)∈π' '' V:=⟨_,hw,rfl⟩
    rw [himage] at H'
    exact H'
  have hnd:¬p'∣q:=by
    rintro ⟨r,hr⟩
    have hu:IsUnit r:=(hq.irreducible.isUnit_or_isUnit hr).resolve_left hp'.not_unit
    have hev:=hqzero z hz
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' z))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  have hpfirst:0<(MvPolynomial.finSuccEquiv ℂ k p').natDegree:=by
    apply positive_first_degree_of_surjective_tail hp'.ne_zero
    intro y
    obtain ⟨x,hx,hxy⟩:(∃ x∈V,π x=y):=by
      have H:y∈π '' V:=by rw [hsurj];trivial
      exact H
    refine ⟨π' x 0,?_⟩
    have H:Fin.cons (π' x 0) y=π' x:=by
      rw [←hxy,←extraProjection_tail a M x,Fin.cons_self_tail]
    rw [H]
    change π' x∈{z|MvPolynomial.eval z p'=0}
    rw [←himage]
    exact ⟨x,hx,rfl⟩
  have hqfirst:0<(MvPolynomial.finSuccEquiv ℂ k q).natDegree:=by
    apply positive_first_degree_of_surjective_tail hq.ne_zero
    intro y
    have H:y-π (realEmbed t)∈π '' V:=by rw [hsurj];trivial
    obtain ⟨x,hx,hxy⟩:=H
    let w:=x+realEmbed t
    have hw:π w=y:=by simp [w,map_add,hxy]
    have hw' : w∈translated V (realEmbed t):=by change x+realEmbed t-realEmbed t∈V;simpa
    refine ⟨π' w 0,?_⟩
    have H':Fin.cons (π' w 0) y=π' w:=by rw [←hw,←extraProjection_tail a M w,Fin.cons_self_tail]
    rw [H']
    exact hqzero w hw'
  obtain ⟨R,hR,hRd,hRzero⟩:=actual_prime_intersection_projection_equation hp' hq hnd hpfirst hqfirst
  have hRd':R.totalDegree≤B^2:=
    hRd.trans (by rw [pow_two];exact Nat.mul_le_mul hPd hqd)
  have hRreal:∀ x∈realPart V∩{x|x-t∈realPart V},MvPolynomial.eval (realEmbed (realMatrixProjection M x)) R=0:=by
    intro x hx
    rw [←matrixProjection_real_compatible]
    change MvPolynomial.eval (π (realEmbed x)) R=0
    rw [←extraProjection_tail a M]
    apply hRzero
    · change π' (realEmbed x)∈{z|MvPolynomial.eval z p'=0}
      rw [←himage]
      exact ⟨_,hx.1,rfl⟩
    · apply hqzero
      change realEmbed x-realEmbed t∈V
      rw [←realEmbed_sub]
      exact hx.2
  by_cases hre:realCoeffPoly R≠0
  · refine ⟨realCoeffPoly R,hre,(realCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [realCoeffPoly_eval,hRreal x hx,Complex.zero_re]
  · have him:imagCoeffPoly R≠0:=by
      intro he
      apply hR
      apply complexPoly_eq_zero_of_real_eval
      intro x
      apply Complex.ext
      · rw [←realCoeffPoly_eval,not_ne_iff.mp hre,map_zero,Complex.zero_re]
      · rw [←imagCoeffPoly_eval,he,map_zero,Complex.zero_im]
    refine ⟨imagCoeffPoly R,him,(imagCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [imagCoeffPoly_eval,hRreal x hx,Complex.zero_im]

/-- Restricted genuine source K=C_n B^n D^(k−1) crossing estimate.
It holds for all D≥1 when ambient n≥4k−2; if D≥B², n≥2k suffices.
This does not assert the original bound for the remaining dimensions. -/
theorem actual_projective_crossing_large_codim {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2≤k):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧(V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B)∧
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1≤D→q.totalDegree≤D→
        (4*k-2≤n ∨ (2*k≤n∧B^2≤D))→
        ∀ t:RealCoords n,t≠0→
        let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V}))
          (polynomialComplement q) (realMatrixProjection M t)
        S.Finite∧S.ncard≤(2*33^n)*B^n*D^(k-1) := by
  obtain ⟨M,hM,hfib,hann⟩:=actual_projected_translation_annihilator hV hp hl
  refine ⟨M,hM,hfib,?_⟩
  intro D q hD hq hlarge t ht
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨F,hFn,hFd,hF⟩:=hann t ht
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
  have hST:S⊆T:=by
    apply image_mono
    intro x hx
    refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
    obtain ⟨y,hy,rfl⟩:=hx.1.1
    exact hF y hy
  have hB:1≤B:=hV.2.2.1
  have hj:j≤n:=by have hh:=actual_irred_dimension_le_ambient hV.1 hV.2.1;omega
  rcases hlarge with hlarge|⟨hlarge,hBD⟩
  · obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_bound F q hFn (π t) D hD hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _≤(2*B^2)*(33*(B^2)^2*D)^j:=by gcongr
      _=(2*33^j)*B^(4*j+2)*D^j:=by
        have hpow:((B^2)^2)^j=B^(4*j):=by rw [←pow_mul,←pow_mul];congr 1;ring
        rw [mul_pow,mul_pow,hpow,pow_add]
        ring
      _≤_:=by
        have hh:4*j+2≤n:=by omega
        rw [Nat.add_sub_cancel]
        gcongr <;> first | assumption | decide
  · obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_bound_sharp_degree F q hFn (π t) D hD (hFd.trans hBD) hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _≤(2*B^2)*(33*B^2*D)^j:=by gcongr
      _=(2*33^j)*B^(2*j+2)*D^j:=by
        rw [mul_pow,mul_pow,←pow_mul,pow_add]
        ring
      _≤_:=by
        have hh:2*j+2≤n:=by omega
        rw [Nat.add_sub_cancel]
        gcongr <;> first | assumption | decide


end
end R163.Actual

end

/-! ## R163.ActualHypersurfaceMixedCrossing -/

@[expose] public section

/-! Sharp crossing count using the genuine low-degree hypersurface
projection, regular level perturbation, compact polynomial maxima, and
mixed-degree critical-point budget. This replaces the cited general
Barone--Basu passage by a direct proof of the exact needed label count. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def realTranslatePoly {n:ℕ} (v:RealCoords n) (q:MvPolynomial (Fin n) ℝ):MvPolynomial (Fin n) ℝ:=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i=>MvPolynomial.X i-MvPolynomial.C (v i)) q

theorem realTranslatePoly_eval {n:ℕ} (v x:RealCoords n) (q:MvPolynomial (Fin n) ℝ):
    MvPolynomial.eval x (realTranslatePoly v q)=MvPolynomial.eval (x-v) q:=by
  unfold realTranslatePoly
  rw [MvPolynomial.map_eval₂Hom]
  have hC:(MvPolynomial.eval x).comp MvPolynomial.C=RingHom.id ℝ:=by ext c;simp
  rw [hC]
  congr 1
  ext i <;> simp [MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X,Pi.sub_apply]

theorem realTranslatePoly_degree {n:ℕ} (v:RealCoords n) (P:MvPolynomial (Fin n) ℝ):
    (realTranslatePoly v P).totalDegree  ≤  P.totalDegree:=by
  unfold realTranslatePoly
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq']
  apply totalDegree_finsetSum_le
  intro m hm
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _  ≤  ∑ i:Fin n,m i:=by
      apply Finset.sum_le_sum
      intro i hi
      have hd:(MvPolynomial.X i-MvPolynomial.C (v i)).totalDegree  ≤  1:=(totalDegree_sub _ _).trans (by simp)
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) hd)
    _=m.sum (fun _ e=>e):=by symm;exact Finsupp.sum_fintype _ _ (fun _=>rfl)
    _  ≤  _:=le_totalDegree hm

def combinedCutPoly {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):MvPolynomial (Fin n) ℝ:=
  q*realTranslatePoly v q

theorem combinedCutPoly_complement {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v x:RealCoords n):
    x∈polynomialComplement (combinedCutPoly q v) ↔ x∈polynomialComplement q ∧ x-v∈polynomialComplement q:=by
  change MvPolynomial.eval x (combinedCutPoly q v)≠0↔
    MvPolynomial.eval x q≠0 ∧ MvPolynomial.eval (x-v) q≠0
  rw [combinedCutPoly,map_mul,realTranslatePoly_eval,mul_ne_zero_iff]

theorem combinedCutPoly_degree {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):
    (combinedCutPoly q v).totalDegree  ≤  2*q.totalDegree:=
  (totalDegree_mul _ _).trans (by have H:=realTranslatePoly_degree v q;omega)

theorem combined_cell_pair_eq {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n)
    {x y:RealCoords n} (hx:x∈polynomialComplement (combinedCutPoly q v))
    (hy:y∈connectedComponentIn (polynomialComplement (combinedCutPoly q v)) x):
    realCellPair (polynomialComplement q) v x=realCellPair (polynomialComplement q) v y:=by
  have H:=cell_labels_of_component id continuous_id (U:=polynomialComplement q) v hx hy
    (fun z hz=>(combinedCutPoly_complement q v z).mp hz |>.1)
    (fun z hz=>(combinedCutPoly_complement q v z).mp hz |>.2)
  exact Prod.ext H.1 H.2

theorem finite_bound_of_finsets {α:Type*} (S:Set α) (M:ℕ)
    (h:∀ T:Finset α,(T:Set α)⊆S → T.card  ≤  M):S.Finite ∧ S.ncard  ≤  M:=by
  classical
  have hf:S.Finite:=by
    by_contra hn
    obtain ⟨T,hT,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq (show S.Infinite from hn) (M+1)
    have H:=h hTf.toFinset (fun a ha=>hT (hTf.mem_toFinset.mp ha))
    rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at H
    omega
  refine ⟨hf,?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact h hf.toFinset (fun _ hx=>hf.mem_toFinset.mp hx)

theorem actual_all_cross_labels_bound {n:ℕ} (q:MvPolynomial (Fin n) ℝ) (v:RealCoords n):
    let S:=projectedCrossLabels univ (polynomialComplement q) v
    S.Finite ∧ S.ncard  ≤  (4*q.totalDegree+1)^n:=by
  classical
  let S:=projectedCrossLabels univ (polynomialComplement q) v
  let P:=combinedCutPoly q v
  obtain ⟨hf,hc⟩:=actual_complement_component_bound P
  apply finite_bound_of_finsets
  intro T hT
  have hw:∀ ℓ:T,∃ x:RealCoords n,x∈polynomialComplement P ∧ realCellPair (polynomialComplement q) v x=ℓ.val:=by
    intro ℓ
    obtain ⟨x,⟨⟨_,hx⟩,hxv⟩,he⟩:=hT ℓ.property
    exact ⟨x,(combinedCutPoly_complement q v x).mpr ⟨hx,hxv⟩,he⟩
  choose x hx hxℓ using hw
  let f: T → Set (RealCoords n):=fun ℓ=>connectedComponentIn (polynomialComplement P) (x ℓ)
  have hf':Function.Injective f:=by
    intro ℓ ℓ' he
    have hh:x ℓ'∈connectedComponentIn (polynomialComplement P) (x ℓ):=by
      change connectedComponentIn (polynomialComplement P) (x ℓ)=connectedComponentIn (polynomialComplement P) (x ℓ') at he
      rw [he]; exact mem_connectedComponentIn (hx ℓ')
    exact Subtype.ext ((hxℓ ℓ).symm.trans ((combined_cell_pair_eq q v (hx ℓ) hh).trans (hxℓ ℓ')))
  let K:=Finset.univ.image f
  have hK:(K:Set (Set (RealCoords n)))⊆componentsOf (polynomialComplement P):=by
    intro C hC
    obtain ⟨ℓ,_,rfl⟩:=Finset.mem_image.mp hC
    exact ⟨x ℓ,hx ℓ,rfl⟩
  have hD:=Set.ncard_le_ncard hK hf
  rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ hf',Finset.card_univ,Fintype.card_coe] at hD
  exact hD.trans (hc.trans (Nat.pow_le_pow_left (by have hh:P.totalDegree ≤ 2*q.totalDegree:=combinedCutPoly_degree q v;omega) _))

theorem actual_hypersurface_crossing_mixed_finite {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1  ≤  D) (hFD:F.totalDegree  ≤  D) (hq:q.totalDegree  ≤  D)
    (T:Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))))
    (hT:∀ ℓ∈T,ℓ∈projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v):
    T.card  ≤  (n+1)*(2*F.totalDegree)*(8*D)^n:=by
  classical
  by_cases hTN:T.Nonempty
  · let U:=polynomialComplement q
    let P:=combinedCutPoly q v
    have hchoose:∀ ℓ:T,∃ x:RealCoords (n+1),MvPolynomial.eval x F=0 ∧ 
        x∈polynomialComplement P ∧ realCellPair U v x=ℓ.val:=by
      intro ℓ
      obtain ⟨x,⟨⟨h1,h2⟩,h3⟩,he⟩:=hT ℓ.val ℓ.2
      exact ⟨x,h1,(combinedCutPoly_complement q v x).mpr ⟨h2,h3⟩,he⟩
    choose x hxF hxU hxℓ using hchoose
    haveI:Nonempty T:=⟨⟨hTN.choose,hTN.choose_spec⟩⟩
    have hE:0 < F.totalDegree:=by
      by_contra! hn
      have h0:F.totalDegree=0:=by omega
      have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have HH:=hxF ⟨hTN.choose,hTN.choose_spec⟩
      rw [he,MvPolynomial.eval_C] at HH
      exact hF (by rw [he,HH,map_zero])
    obtain ⟨H,Q,e,hH,hQ,hreg,hstat,hQpos,hQc,hy⟩:=actual_polynomial_level_receiver F P hF x hxU hxF
    let HC:=MvPolynomial.map Complex.ofRealHom H
    let QC:=MvPolynomial.map Complex.ofRealHom Q
    let S: Set (RealCoords (n+1)):={z|MvPolynomial.eval z H=e}
    have hS:IsClosed S:=isClosed_eq (MvPolynomial.continuous_eval H) continuous_const
    choose y hyC hyH hyQ using hy
    have hmax:∀ ℓ:T,∃ z∈connectedComponentIn (polynomialComplement P) (x ℓ),
        z∈S ∧ IsLocalMaxOn (fun z=>MvPolynomial.eval z Q) S z:=by
      intro ℓ
      obtain ⟨z,hz,hzS,hzQ,hmax⟩:=component_positive_local_max_on_closed (polynomialComplement P) S
        (polynomialComplement_open P) hS _ (MvPolynomial.continuous_eval Q) hQpos hQc (hyH ℓ) (hyQ ℓ)
      exact ⟨z,connectedComponentIn_eq (hyC ℓ) ▸ hz,hzS,hmax⟩
    choose z hzC hzS hzMax using hmax
    let Z:=complexStationarySet HC QC (e:ℂ)
    have hzZ:∀ ℓ,realEmbed (z ℓ)∈Z:=by
      intro ℓ
      have he: MvPolynomial.eval (realEmbed (z ℓ)) HC=(e:ℂ):=by
        rw [show HC=MvPolynomial.map Complex.ofRealHom H from rfl,actual_map_real_eval,show MvPolynomial.eval (z ℓ) H=e from hzS ℓ]
      have hregR:∃ i,MvPolynomial.eval (z ℓ) (pderiv i H)≠0:=by
        obtain ⟨i,hi⟩:=hreg (realEmbed (z ℓ)) he
        rw [actual_real_polynomial_deriv_eval] at hi
        exact ⟨i,fun h=>hi (by rw [h,Complex.ofReal_zero])⟩
      have hloc:IsLocalMaxOn (fun z=>MvPolynomial.eval z Q)
          {w|MvPolynomial.eval w H=MvPolynomial.eval (z ℓ) H} (z ℓ):=by
        rw [show MvPolynomial.eval (z ℓ) H=e from hzS ℓ]
        exact hzMax ℓ
      obtain ⟨t,ht⟩:=actual_poly_lagrange H Q (z ℓ) hregR hloc
      refine ⟨he,(t:ℂ),fun i=>?_⟩
      rw [actual_real_polynomial_deriv_eval,actual_real_polynomial_deriv_eval,ht i,Complex.ofReal_mul]
    have hzInj:Function.Injective (fun ℓ:T=>realEmbed (z ℓ)):=by
      intro i j hij
      have he:=realEmbed_injective hij
      have h1:=combined_cell_pair_eq q v (hxU i) (hzC i)
      have h2:=combined_cell_pair_eq q v (hxU j) (hzC j)
      exact Subtype.ext ((hxℓ i).symm.trans (h1.trans ((congrArg (realCellPair U v) he).trans (h2.symm.trans (hxℓ j)))))
    have hdegreeH:HC.totalDegree  ≤  2*F.totalDegree:=by rw [actual_map_real_poly_degree];exact hH.trans (max_le (by omega) le_rfl)
    have hdegreeQ:QC.totalDegree  ≤  4*D+2:=by
      rw [actual_map_real_poly_degree]
      have hp:P.totalDegree ≤ 2*q.totalDegree:=combinedCutPoly_degree q v
      omega
    have hcount:=actual_stationary_count HC QC (e:ℂ) hstat hreg
      (E:=2*F.totalDegree) (L:=8*D) (by omega) (by omega) hdegreeH (by omega)
    let K:=Finset.univ.image (fun ℓ:T=>realEmbed (z ℓ))
    have hK:(K:Set (ComplexCoords (n+1)))⊆Z:=by
      intro w hw
      obtain ⟨ℓ,_,rfl⟩:=Finset.mem_image.mp hw
      exact hzZ ℓ
    have hcard:=Set.ncard_le_ncard hK hstat
    rw [Set.ncard_coe_finset,Finset.card_image_of_injective _ hzInj,Finset.card_univ,Fintype.card_coe] at hcard
    exact hcard.trans hcount
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTN,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_hypersurface_crossing_mixed {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1  ≤  D) (hFD:F.totalDegree  ≤  D) (hq:q.totalDegree  ≤  D):
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard  ≤  (n+1)*(2*F.totalDegree)*(8*D)^n:=by
  apply finite_bound_of_finsets
  intro T hT
  exact actual_hypersurface_crossing_mixed_finite F q hF v D hD hFD hq T (fun _ hx=>hT hx)

end
end R163.Actual

end

/-! ## R163.ActualProjectiveCrossingFull -/

@[expose] public section

/-! Exact original B^n D^(k−1) crossing proposition for every dimension
and degree in V10. No real component-count theorem is an input: labels
are counted on the genuine low-degree projected translated intersection. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def sharpCrossingConstant (n:ℕ):ℕ:=5^n+2*n*8^n

theorem actual_projective_crossing_full {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2 ≤ k):
    ∃ M:Fin k  →  RealCoords n,
      (complexMatrixProjection M) '' V=univ ∧ 
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧ (V∩(complexMatrixProjection M)⁻¹'{y}).ncard ≤ B) ∧ 
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1 ≤ D → q.totalDegree ≤ D → 
        ∀ t:RealCoords n,t≠0 → 
        let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V}))
          (polynomialComplement q) (realMatrixProjection M t)
        S.Finite ∧ S.ncard ≤ sharpCrossingConstant n*B^n*D^(k-1) := by
  obtain ⟨M,hM,hfib,hann⟩:=actual_projected_translation_annihilator hV hp hl
  refine ⟨M,hM,hfib,?_⟩
  intro D q hD hq t ht
  have hkn:k ≤ n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  have hB:1 ≤ B:=hV.2.2.1
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  by_cases hsmall:D ≤ B^2
  · let T:=projectedCrossLabels univ (polynomialComplement q) (π t)
    have hST:S⊆T:=image_mono (by intro z hz;exact ⟨⟨mem_univ _,hz.1.2⟩,hz.2⟩)
    obtain ⟨hTf,hTc⟩:=actual_all_cross_labels_bound q (π t)
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _ ≤ (5*D)^k:=Nat.pow_le_pow_left (by omega) _
      _=5^k*D*D^(k-1):=by
        obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
        rw [mul_pow,pow_succ (D:ℕ) j,Nat.add_sub_cancel]
        ring
      _ ≤ sharpCrossingConstant n*B^n*D^(k-1):=by
        have h5:5^k ≤ sharpCrossingConstant n:=(Nat.pow_le_pow_right (by decide) hkn).trans (Nat.le_add_right _ _)
        have hB2:D ≤ B^n:=hsmall.trans (Nat.pow_le_pow_right hB (by omega))
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h5 hB2)
  · obtain ⟨F,hFn,hFd,hF⟩:=hann t ht
    obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
    let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
    have hST:S⊆T:=by
      apply image_mono
      intro x hx
      refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
      obtain ⟨y,hy,rfl⟩:=hx.1.1
      exact hF y hy
    obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_mixed F q hFn (π t) D hD (hFd.trans (by omega)) hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    have hh:(j+1) ≤ n:=hkn
    have hB2:B^2 ≤ B^n:=Nat.pow_le_pow_right hB (by omega)
    have h8:8^j ≤ 8^n:=Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ ≤ (j+1)*(2*B^2)*(8*D)^j:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hFd))
      _=(2*(j+1)*8^j)*B^2*D^j:=by rw [mul_pow];ring
      _ ≤ sharpCrossingConstant n*B^n*D^j:=by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul _ hB2
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hh) h8).trans (Nat.le_add_left _ _)

theorem actual_labelled_partition_cross_energy {n k:ℕ} {V:Set (ComplexCoords n)}
    (π:RealCoords n →ₗ[ℝ] RealCoords k) (U:Set (RealCoords k)) {ι:Type*} [DecidableEq ι]
    (I:Finset ι) (cell:ι → Finset (RealCoords n)) (label:ι → Set (RealCoords k))
    (hlabel:Set.InjOn label (I:Set ι)) (hdisj:(I:Set ι).PairwiseDisjoint cell)
    (hcell:∀ i∈I,∀ x∈cell i,x∈realPart V ∧ π x∈U ∧ connectedComponentIn U (π x)=label i)
    (K:ℕ)
    (hcross:∀ t:RealCoords n,t≠0 → 
      let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)
      S.Finite ∧ S.ncard ≤ K):
    (addEnergy (I.biUnion cell):ℝ) ≤ (1+(K:ℝ))*((I.biUnion cell).card:ℝ)^2+
      (K:ℝ)^2*∑ i∈I,(addEnergy (cell i):ℝ):=by
  classical
  apply addEnergy_partition_cross_bound I cell hdisj (K:ℝ) (by positivity)
  intro t ht
  obtain ⟨hf,hK⟩:=hcross t ht
  let T:=(I ×ˢ I).filter (fun p=>0 < diffCount (cell p.1) (cell p.2) t)
  let f:=fun p:ι×ι=>(label p.1,label p.2)
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) U (π t)
  have hf_in:∀ p∈T,f p∈S:=by
    intro p hp
    obtain ⟨hpI,hpos⟩:=Finset.mem_filter.mp hp
    obtain ⟨⟨x,y⟩,hxy⟩:=Finset.card_pos.mp hpos
    obtain ⟨hmem,hxy⟩:=Finset.mem_filter.mp hxy
    obtain ⟨hx,hy⟩:=Finset.mem_product.mp hmem
    obtain ⟨hi,hj⟩:=Finset.mem_product.mp hpI
    obtain ⟨hxV,hxU,hxL⟩:=hcell p.1 hi x hx
    obtain ⟨hyV,hyU,hyL⟩:=hcell p.2 hj y hy
    have hyx:x-t=y:=by rw [←hxy];abel
    have hπyx:π x-π t=π y:=by rw [←map_sub,hyx]
    refine ⟨π x,⟨⟨⟨x,⟨hxV,by change x-t∈realPart V;rw [hyx];exact hyV⟩,rfl⟩,hxU⟩,?_⟩,?_⟩
    · change π x-π t∈U
      rwa [hπyx]
    · change (connectedComponentIn U (π x),connectedComponentIn U (π x-π t))=_
      rw [hπyx,hxL,hyL]
  have hinj2:Set.InjOn f (T:Set (ι×ι)):=by
    intro p hp q hq he
    have hp':=Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hq':=Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    exact Prod.ext (hlabel hp'.1 hq'.1 (congrArg Prod.fst he)) (hlabel hp'.2 hq'.2 (congrArg Prod.snd he))
  have hh:T.card ≤ hf.toFinset.card:=Finset.card_le_card_of_injOn f (fun p hp=>hf.mem_toFinset.mpr (hf_in p hp)) hinj2
  rw [←Set.ncard_eq_toFinset_card _ hf] at hh
  exact_mod_cast hh.trans hK

/-- The exact original energy proposition for actual cells and real
projective normalization, at K=C_n B^n D^(k−1). N=|Y| is stronger than
the paper's N=|A|. The identical normalization works for all D and q. -/
theorem paper_R163_crossing_proposition {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2 ≤ k):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ ∧ 
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite ∧ (V∩(complexMatrixProjection M)⁻¹'{y}).ncard ≤ B) ∧ 
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1 ≤ D → q.totalDegree ≤ D → 
      ∀ (I:Finset ℕ) (cell:ℕ → Finset (RealCoords n)) (label:ℕ → Set (RealCoords k)),
        Set.InjOn label (I:Set ℕ) → (I:Set ℕ).PairwiseDisjoint cell → 
        (∀ i∈I,∀ x∈cell i,x∈realPart V ∧ realMatrixProjection M x∈polynomialComplement q ∧ 
          connectedComponentIn (polynomialComplement q) (realMatrixProjection M x)=label i) → 
      let K:ℝ:=(sharpCrossingConstant n:ℝ)*(B:ℝ)^n*(D:ℝ)^(k-1)
      (addEnergy (I.biUnion cell):ℝ) ≤ (1+K)*((I.biUnion cell).card:ℝ)^2+
        K^2*∑ i∈I,(addEnergy (cell i):ℝ):=by
  obtain ⟨M,hM,hF,hcross⟩:=actual_projective_crossing_full hV hp hl hk
  refine ⟨M,hM,hF,?_⟩
  intro D q hD hq I cell label hlabel hdisj hcell
  simpa only [Nat.cast_mul,Nat.cast_pow] using
    actual_labelled_partition_cross_energy (realMatrixProjection M) (polynomialComplement q) I cell label
      hlabel hdisj hcell (sharpCrossingConstant n*B^n*D^(k-1)) (hcross D q hD hq)

end
end R163.Actual

end

/-! ## R163.ActualV10Full -/

@[expose] public section

/-! All source-numbered mathematical conclusions of R163 V10 in the
same actual complex-affine projective-degree convention. Sharp geometric
auxiliaries have independent proofs, while the original main theorem
also has a previously verified alternate proof absorbing polynomial
degree inflation into the source's existential constants. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

theorem paper_R163_translation_intersection {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    complexDimension (V∩translated V (realEmbed t))+1≤((k+1:ℕ):WithBot ℕ∞) ∧
      ProjectiveVarietyBudget k (B^2) (V∩translated V (realEmbed t)) :=
  ⟨actual_projective_translation_dimension hV hp hl ht,actual_translation_intersection_degree_full hV hp hl ht⟩

end
end R163.Actual

end
