module

public import R210.ActualTranslateSchwartz
public import Mathlib
public import R210.Basic
public import R210.ActualRotatingMax

/-! ## R210.ActualNormalizedPackets -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex Finset
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2600000

abbrev PacketParameter:=Fin 12→ℝ

def normalizedPoly (p:PacketParameter) (z:Plane):ℝ:=
  p 0+p 1*z 0+p 2*z 1+p 3*(z 0)^2+p 4*z 0*z 1+p 5*(z 1)^2

def normalizedAffine (p:PacketParameter) (z:Plane):Plane:=
  !₂[p 6+p 7*z 0+p 8*z 1,p 9+p 10*z 0+p 11*z 1]

def normalizedPacketFamily (F0:ℝ→ℝ) (Q:Plane→ℝ) (ω ν:ContDiffBump (0:ℝ))
    (p:PacketParameter×Plane):ℂ:=
  ↑(F0 (normalizedPoly p.1 p.2)*Q (normalizedAffine p.1 p.2)*ω (p.2 0)*ν (p.2 1))

def packetBox (ω ν:ContDiffBump (0:ℝ)):Set Plane:=
  {z| |z 0|≤ω.rOut∧|z 1|≤ν.rOut}

lemma packetBox_compact (ω ν:ContDiffBump (0:ℝ)):IsCompact (packetBox ω ν):=by
  apply (isCompact_closedBall (0:Plane) (ω.rOut+ν.rOut)).of_isClosed_subset
  · exact (isClosed_le (show Continuous (fun z:Plane=>|z 0|) by fun_prop) continuous_const).inter (isClosed_le (show Continuous (fun z:Plane=>|z 1|) by fun_prop) continuous_const)
  · intro x hx
    have H:=scale_ge_norm x
    change |x 0|≤ω.rOut∧|x 1|≤ν.rOut at hx
    rw [mem_closedBall,dist_zero_right]
    unfold weightScale at H
    linarith [hx.1,hx.2]

lemma normalizedPacket_smooth {F0:ℝ→ℝ} {Q:Plane→ℝ}
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)):
    ContDiff ℝ (↑(⊤:ℕ∞)) (normalizedPacketFamily F0 Q ω ν):=by
  have HP:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>normalizedPoly p.1 p.2):=by unfold normalizedPoly;fun_prop
  have HA:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>normalizedAffine p.1 p.2):=by
    unfold normalizedAffine
    apply contDiff_piLp'
    intro i;fin_cases i <;> simp <;> fun_prop
  have H1:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>ω (p.2 0)):=ω.contDiff.comp (by fun_prop)
  have H2:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>ν (p.2 1)):=ν.contDiff.comp (by fun_prop)
  unfold normalizedPacketFamily
  exact Complex.ofRealCLM.contDiff.comp (((hF.comp HP).mul (hQ.comp HA)).mul H1 |>.mul H2)

lemma normalizedPacket_support (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter) (z:Plane) (hz:z∉packetBox ω ν):
    normalizedPacketFamily F0 Q ω ν (p,z)=0:=by
  change ¬(|z 0|≤ω.rOut∧|z 1|≤ν.rOut) at hz
  by_cases h0:|z 0|≤ω.rOut
  · have h1:¬|z 1|≤ν.rOut:=fun h=>hz ⟨h0,h⟩
    have hV:ν (z 1)=0:=ν.zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact le_of_not_ge h1)
    simp [normalizedPacketFamily,hV]
  · have hV:ω (z 0)=0:=ω.zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact le_of_not_ge h0)
    simp [normalizedPacketFamily,hV]

def normalizedPacketSchwartz (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):𝓢(Plane,ℂ):=
  parameterSlice (normalizedPacketFamily F0 Q ω ν) (normalizedPacket_smooth hF hQ ω ν)
    p (packetBox ω ν) (packetBox_compact ω ν) (normalizedPacket_support F0 Q ω ν p)

lemma normalizedPacketSchwartz_apply (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter) (z:Plane):
    normalizedPacketSchwartz F0 Q hF hQ ω ν p z=normalizedPacketFamily F0 Q ω ν (p,z):=rfl

lemma normalizedPacketSchwartz_tsupp (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):
    tsupport (⇑(normalizedPacketSchwartz F0 Q hF hQ ω ν p))⊆packetBox ω ν:=by
  apply closure_minimal _ (packetBox_compact ω ν).isClosed
  intro z hz
  by_contra hh
  exact hz (normalizedPacket_support F0 Q ω ν p z hh)

lemma normalizedPacketSchwartz_compact (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):
    HasCompactSupport (⇑(normalizedPacketSchwartz F0 Q hF hQ ω ν p)):=
  (packetBox_compact ω ν).of_isClosed_subset isClosed_closure (normalizedPacketSchwartz_tsupp F0 Q hF hQ ω ν p)

/-- Actual uniform derivative energies for the entire bounded polynomial
coefficient family, including the six-order and two-order kernels. -/
theorem normalizedPacket_uniform_energy (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (P:ℝ):
    ∃ B:ℝ,0≤B∧∀ p:PacketParameter,(∀ i,|p i|≤P)→∀ (i:Fin 2) (k l:ℕ),
      k≤6→1≤l→l≤2→
      (∫ x,‖partialIter i k (normalizedPacketSchwartz F0 Q hF hQ ω ν p) x‖^l)≤B:=by
  let U:=closedBall (0:PacketParameter) P
  have hU:IsCompact U:=isCompact_closedBall _ _
  have H (i:Fin 2) (k:Fin 7) (l:Fin 2):
      ∃ B:ℝ,0≤B∧∀ p∈U,(∫ x,‖partialIter i k.val (normalizedPacketSchwartz F0 Q hF hQ ω ν p) x‖^(l.val+1))≤B:=by
    exact uniform_derivative_energy (normalizedPacketFamily F0 Q ω ν) (normalizedPacket_smooth hF hQ ω ν)
      U hU (packetBox ω ν) (packetBox_compact ω ν) (fun p _=>normalizedPacket_support F0 Q ω ν p)
      i k (l.val+1) (by omega)
  choose B hB HB using H
  let C:=∑ i:Fin 2,∑ k:Fin 7,∑ l:Fin 2,B i k l
  refine ⟨C,Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun l _=>hB i k l))),?_⟩
  intro p hp i k l hk hl hl'
  have hP:p∈U:=by
    unfold U
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by linarith [hp 0,abs_nonneg (p 0)])).mpr (fun i=>by simpa [Real.norm_eq_abs] using hp i)
  let k':Fin 7:=⟨k,by omega⟩
  let l':Fin 2:=⟨l-1,by omega⟩
  have H0:=HB i k' l' p hP
  have hE:l'.val+1=l:=by unfold l';dsimp;omega
  rw [hE] at H0
  refine H0.trans ?_
  unfold C
  calc
    _≤∑ l:Fin 2,B i k' l:=Finset.single_le_sum (fun l _=>hB i k' l) (mem_univ l')
    _≤∑ k:Fin 7,∑ l:Fin 2,B i k l:=Finset.single_le_sum (fun k _=>sum_nonneg (fun l _=>hB i k l)) (mem_univ k')
    _≤_:=Finset.single_le_sum (fun i _=>sum_nonneg (fun k _=>sum_nonneg (fun l _=>hB i k l))) (mem_univ i)

end
end R210.Actual

end

/-! ## R210.ActualWeightedMax -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma weight_sq_integrable_of_bounded {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    Integrable (fun x=>weight x*g x^2):=by
  have B0:0≤B:=(hB 0).1.trans (hB 0).2
  apply (weight_integrable.mul_const (B^2)).mono' (weight_continuous.measurable.mul (hg.pow_const 2)).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB x).1 (hB x).2 2) (weight_positive x).le

lemma weight_mul_integrable_of_bounded {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    Integrable (fun x=>weight x*g x):=by
  apply (weight_integrable.mul_const B).mono' (weight_continuous.measurable.mul hg).aestronglyMeasurable
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive x).le (hB x).1)]
  exact mul_le_mul_of_nonneg_left (hB x).2 (weight_positive x).le

lemma weighted_Cauchy {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    (∫ x,weight x*g x)^2≤(∫ x,weight x)*(∫ x,weight x*g x^2):=by
  let A:=∫ x,weight x
  let a:=∫ x,weight x*g x
  let b:=∫ x,weight x*g x^2
  have hA:0<A:=by
    unfold A
    rw [integral_pos_iff_support_of_nonneg (fun x=>(weight_positive x).le) weight_integrable]
    have h:Function.support weight=univ:=by ext x;simp [(weight_positive x).ne']
    rw [h]
    simp
  have ha:=weight_mul_integrable_of_bounded hg hB
  have hb:=weight_sq_integrable_of_bounded hg hB
  have H:Integrable (fun x=>A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x):=
    ((hb.const_mul _).sub (ha.const_mul _)).add (weight_integrable.const_mul _)
  have hNN:0≤∫ x,(A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x):=by
    apply integral_nonneg
    intro x
    have h: A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x=weight x*(A*g x-a)^2:=by ring
    change 0≤A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x
    rw [h];exact mul_nonneg (weight_positive x).le (sq_nonneg _)
  have E:(∫ x,A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x)=A^2*b-(2*A*a)*a+a^2*A:=by
    rw [integral_add (f:=fun x=>A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)) (g:=fun x=>a^2*weight x) ((hb.const_mul _).sub (ha.const_mul _)) (weight_integrable.const_mul _),
      integral_sub (f:=fun x=>A^2*(weight x*g x^2)) (g:=fun x=>(2*A*a)*(weight x*g x)) (hb.const_mul _) (ha.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  rw [E] at hNN
  change 0≤A^2*b-(2*A*a)*a+a^2*A at hNN
  change a^2≤A*b
  have H':0≤A*(A*b-a^2):=by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H' hA)

lemma weighted_square_transport (g:Plane→Plane→ℝ)
    (hgm:Measurable (Function.uncurry g)) {B K:ℝ} (hB:∀ z x,0≤g z x∧g z x≤B)
    (hK:0≤K)
    (hL:∀ z,Integrable (fun x=>g z x^2)∧(∫ x,g z x^2)≤K*(weightScale z)^2):
    Integrable (fun x=>(∫ z,weight z*g z x)^2)∧
    (∫ x,(∫ z,weight z*g z x)^2)≤(∫ z,weight z)*(∫ z,weightMoment z)*K:=by
  let Q:Plane×Plane→ℝ:=fun p=>weight p.1*g p.1 p.2 ^2
  have hQm:Measurable Q:=(weight_continuous.measurable.comp measurable_fst).mul (hgm.pow_const 2)
  have hQn:∀ p,0≤Q p:=fun p=>mul_nonneg (weight_positive p.1).le (sq_nonneg _)
  have hQi:Integrable Q (volume.prod volume):=by
    apply (integrable_prod_iff hQm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>show Integrable (fun x=>weight z*g z x^2) from (hL z).1.const_mul _
    · apply (weightMoment_integrable.mul_const K).mono'
        hQm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with z
      have H:(∫ x,‖Q (z,x)‖)=weight z*(∫ x,g z x^2):=by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (hQn (z,_))]
        change (∫ x,weight z*g z x^2)=_;rw [integral_const_mul]
      rw [H,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive z).le (integral_nonneg (fun _=>sq_nonneg _))),weightMoment]
      calc
        _ ≤weight z*(K*(weightScale z)^2):=mul_le_mul_of_nonneg_left (hL z).2 (weight_positive z).le
        _ = _:=by ring
  have hGm:Measurable (fun p:Plane×Plane=>weight p.1*g p.1 p.2):=
    (weight_continuous.measurable.comp measurable_fst).mul hgm
  have hG:Measurable (fun x=>∫ z,weight z*g z x):=
    hGm.stronglyMeasurable.integral_prod_left'.measurable
  have hI:Integrable (fun x=>(∫ z,weight z*g z x)^2):=by
    apply (hQi.integral_prod_right.const_mul (∫ z,weight z)).mono' (hG.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact weighted_Cauchy ((hgm.comp (measurable_id.prodMk measurable_const))) (fun z=>hB z x)
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ x,(∫ z,weight z)*(∫ z,Q (z,x)):=integral_mono hI (hQi.integral_prod_right.const_mul _)
      (fun x=>weighted_Cauchy (hgm.comp (measurable_id.prodMk measurable_const)) (fun z=>hB z x))
    _ = (∫ z,weight z)*(∫ z,∫ x,Q (z,x)):=by rw [integral_const_mul,←integral_integral_swap hQi]
    _ ≤ (∫ z,weight z)*(∫ z,weightMoment z*K):=by
      apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun x=>(weight_positive x).le))
      apply integral_mono hQi.integral_prod_left (weightMoment_integrable.mul_const K)
      intro z
      change (∫ x,weight z*g z x^2)≤weight z*(weightScale z)^2*K
      rw [integral_const_mul,show weight z*(weightScale z)^2*K=weight z*(K*(weightScale z)^2) by ring]
      exact mul_le_mul_of_nonneg_left (hL z).2 (weight_positive z).le
    _ = _:=by rw [integral_mul_const];ring

end
end R210.Actual

end

/-! ## R210.ActualRotatingConvolution -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma finiteMax_measurable (g:ℕ→Plane→ℝ) (hg:∀ j,Measurable (g j)) (M:ℕ):Measurable (finiteMax g M):=by
  induction M with
  | zero=>exact hg 0
  | succ M ih=>exact ih.max (hg (M+1))

lemma joint_translatedMax_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    Continuous (fun p:Plane×Plane=>translatedMax β γ lam mu (p.1 0) (p.1 1) H θ f M p.2):=by
  induction M with
  | zero=>
    have hC:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ 0) 0 0 H) f
    have H0:Continuous (fun p:Plane×Plane=>p.2-shift lam mu (θ 0) (p.1 0) (p.1 1)):=by
      simp_rw [←shiftLinear_apply]
      exact continuous_snd.sub ((shiftLinear lam mu (θ 0)).continuous_of_finiteDimensional.comp continuous_fst)
    exact (hC.comp H0).norm
  | succ M ih=>
    have hC:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ (M+1)) 0 0 H) f
    have H0:Continuous (fun p:Plane×Plane=>p.2-shift lam mu (θ (M+1)) (p.1 0) (p.1 1)):=by
      simp_rw [←shiftLinear_apply]
      exact continuous_snd.sub ((shiftLinear lam mu (θ (M+1))).continuous_of_finiteDimensional.comp continuous_fst)
    exact ih.max ((hC.comp H0).norm)

def convMax (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):Plane→ℝ:=
  finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (x-z)‖) M

lemma convMax_measurable (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):Measurable (convMax β γ lam mu H θ f M):=by
  unfold convMax
  apply finiteMax_measurable
  intro j
  have hc:=pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f
  have hC:Continuous (fun p:Plane×Plane=>kernelP lam mu (θ j) p.2*‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f (p.1-p.2)‖):=
    ((kernelP_continuous hlam hmu (θ j)).comp continuous_snd).mul ((hc.comp (continuous_fst.sub continuous_snd)).norm)
  exact hC.measurable.stronglyMeasurable.integral_prod_right'.measurable

lemma translatedMax_nonneg (β γ:Cutoff) (lam mu u v:ℝ) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):
    0≤translatedMax β γ lam mu u v H θ f M x:=by
  unfold translatedMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  exact norm_nonneg _

lemma translatedMax_uniform (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ):
    ∃ B:ℝ,∀ (z x:Plane),0≤translatedMax β γ lam mu (z 0) (z 1) H θ f M x∧
       translatedMax β γ lam mu (z 0) (z 1) H θ f M x≤B:=by
  let A:=fun j=>∫ ξ,‖rotateSymbol β γ lam mu (θ j) 0 0 H ξ*F f ξ‖
  refine ⟨∑ j∈range (M+1),A j,fun z x=>⟨translatedMax_nonneg β γ lam mu (z 0) (z 1) H θ f M x,?_⟩⟩
  unfold translatedMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  have hb:=pointwiseT_bound (rotateSymbol β γ lam mu (θ j) 0 0 H) (rotate_compact β γ hlam hmu _ _ _ _) f (x-shift lam mu (θ j) (z 0) (z 1))
  change ‖pointwiseT _ f _‖≤∑ k∈range (M+1),A k
  exact hb.trans (single_le_sum (f:=A) (s:=range (M+1)) (fun k _=>integral_nonneg (fun _=>norm_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- Generic actual positive convolution comparison before introducing any
Fourier multipliers: this isolates measurable functions from large spectral definitions. -/
lemma convMax_le_weighted_generic (g:ℕ→Plane→ℝ) (hg:∀ j,Measurable (g j))
    {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℕ→ℝ) (M:ℕ)
    (G:Plane→Plane→ℝ) (hG:Measurable (Function.uncurry G)) {B:ℝ}
    (hB:∀ z x,0≤G z x∧G z x≤B)
    (hdom:∀ j≤M,∀ z x,0≤g j (x-shiftLinear lam mu (θ j) z)∧
      g j (x-shiftLinear lam mu (θ j) z)≤G z x) (x:Plane):
    0≤finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x ∧
    finiteMax (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x≤∫ z,weight z*G z x:=by
  obtain ⟨j,hj,he⟩:=finiteMax_select (fun j x=>∫ z,kernelP lam mu (θ j) z*g j (x-z)) M x
  rw [he]
  let F0:Plane→ℝ:=fun z=>g j (x-z)
  have hF0:Measurable F0:=(hg j).comp (measurable_const.sub measurable_id)
  rw [show (∫ z,kernelP lam mu (θ j) z*g j (x-z))=(∫ z,kernelP lam mu (θ j) z*F0 z) from rfl,
    kernelP_integral_change hlam hmu (θ j) F0 hF0]
  let φ:Plane→Plane:=shiftLinear lam mu (θ j)
  have hφ:Measurable φ:=(shiftLinear lam mu (θ j)).continuous_of_finiteDimensional.measurable
  let U:Plane→ℝ:=F0∘φ
  let V:Plane→ℝ:=Function.uncurry G∘fun z:Plane=>(z,x)
  have hU:Measurable U:=hF0.comp hφ
  have hV:Measurable V:=hG.comp (measurable_id.prodMk measurable_const)
  have H:∀ z,0≤U z ∧ U z≤V z:=fun z=>hdom j hj z x
  have HV:∀ z,0≤V z∧V z≤B:=fun z=>hB z x
  have HU:∀ z,0≤U z∧U z≤B:=fun z=>⟨(H z).1,(H z).2.trans (HV z).2⟩
  change 0≤(∫ z,weight z*U z) ∧ (∫ z,weight z*U z)≤(∫ z,weight z*V z)
  exact ⟨integral_nonneg (fun z=>mul_nonneg (weight_positive z).le (H z).1),
    integral_mono (weight_mul_integrable_of_bounded hU HU) (weight_mul_integrable_of_bounded hV HV)
      (fun z=>mul_le_mul_of_nonneg_left (H z).2 (weight_positive z).le)⟩

/-- Lemma 2.1, second inequality: the actual positive anisotropic convolution
maximal function has the same logarithmic cost. Uses exact 2D change of
variables and a finite second moment of the common weight. -/
theorem actual_rotating_convolution_max (β γ:Cutoff):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ H (θ:ℕ→ℝ),
      Monotone θ→(∀ j,θ j∈Icc 0 (2*Real.pi))→∀ M (f:L2),
      Integrable (fun x=>convMax β γ lam mu H θ f M x^2)∧
      (∫ x,convMax β γ lam mu H θ f M x^2)≤(C*Real.log (2+(M:ℝ))*‖f‖)^2:=by
  obtain ⟨A,hA,h⟩:=actual_rotating_max β γ
  let C:=A*Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1)
  have w0:0≤∫ z,weight z:=integral_nonneg fun z=>(weight_positive z).le
  have w1:0≤∫ z,weightMoment z:=integral_nonneg (fun z=>mul_nonneg (weight_positive z).le (sq_nonneg _))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu hlam hmu H θ hm hθ M f
  let K:ℝ:=(A*Real.log (2+(M:ℝ))*‖f‖)^2
  let G:Plane→Plane→ℝ:=fun z x=>translatedMax β γ lam mu (z 0) (z 1) H θ f M x
  have hG:Measurable (Function.uncurry G):=(joint_translatedMax_continuous β γ hlam hmu H θ f M).measurable
  obtain ⟨B,hB⟩:=translatedMax_uniform β γ hlam hmu H θ f M
  have hGL:∀ z,Integrable (fun x=>G z x^2)∧(∫ x,G z x^2)≤K*(weightScale z)^2:=by
    intro z
    have H:=h lam mu (z 0) (z 1) hlam hmu H θ hm hθ M f
    refine ⟨H.1,H.2.trans_eq ?_⟩
    unfold K weightScale
    ring
  obtain ⟨hi,hBound⟩:=weighted_square_transport G hG hB (sq_nonneg _) hGL
  let g0:ℕ→Plane→ℝ:=fun j x=>‖pointwiseT (rotateSymbol β γ lam mu (θ j) 0 0 H) f x‖
  have hg0:∀ j,Measurable (g0 j):=fun j=>(pointwiseT_continuous _ (rotate_compact β γ hlam hmu (θ j) 0 0 H) f).norm.measurable
  have hdom:∀ j≤M,∀ z x,0≤g0 j (x-shiftLinear lam mu (θ j) z)∧g0 j (x-shiftLinear lam mu (θ j) z)≤G z x:=by
    intro j hj z x
    rw [shiftLinear_apply]
    refine ⟨norm_nonneg _,?_⟩
    change g0 j (x-shift lam mu (θ j) (z 0) (z 1))≤finiteMax (fun k y=>g0 k (y-shift lam mu (θ k) (z 0) (z 1))) M x
    exact finiteMax_ge (fun k y=>g0 k (y-shift lam mu (θ k) (z 0) (z 1))) hj x
  have hpt:∀ x,0≤convMax β γ lam mu H θ f M x ∧
    convMax β γ lam mu H θ f M x≤∫ z,weight z*G z x:=
      convMax_le_weighted_generic g0 hg0 hlam hmu θ M G hG hB hdom
  have hsq:∀ x,convMax β γ lam mu H θ f M x^2≤(∫ z,weight z*G z x)^2:=
    fun x=>pow_le_pow_left₀ (hpt x).1 (hpt x).2 2
  have hInt:Integrable (fun x=>convMax β γ lam mu H θ f M x^2):=hi.mono'
    ((convMax_measurable β γ hlam hmu H θ f M).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hsq x)
  refine ⟨hInt,(integral_mono hInt hi hsq).trans (hBound.trans ?_)⟩
  dsimp [C,K]
  rw [show (A*Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1)*Real.log (2+(M:ℝ))*‖f‖)^2=
     (A*Real.log (2+(M:ℝ))*‖f‖)^2*(Real.sqrt ((∫ z,weight z)*(∫ z,weightMoment z)+1))^2 by ring,
    Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (A*Real.log (2+(M:ℝ))*‖f‖)]

end
end R210.Actual

end

/-! ## R210.ActualKernelCS -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma kernelP_integrable {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):Integrable (kernelP lam mu θ):=by
  have H:Integrable (fun x=>kernelP lam mu θ (shiftLinear lam mu θ x)):=by
    simp_rw [kernelP_change hlam hmu θ]
    exact weight_integrable.const_mul _
  have H':Integrable (kernelP lam mu θ) (Measure.map (shiftLinear lam mu θ) volume):=
    (integrable_map_measure (kernelP_continuous hlam hmu θ).aestronglyMeasurable
      (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable.aemeasurable).mpr H
  rw [shiftLinear_map hlam hmu θ,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hlam hmu)) ENNReal.ofReal_ne_top] at H'
  exact H'

lemma kernelP_nonneg {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ) (z:Plane):0≤kernelP lam mu θ z:=by
  unfold kernelP
  positivity

lemma kernelP_even (lam mu θ:ℝ) (z:Plane):kernelP lam mu θ (-z)=kernelP lam mu θ z:=by
  unfold kernelP coord tac
  have h1:-(z 0)*Real.cos θ+-(z 1)*Real.sin θ= -(z 0*Real.cos θ+z 1*Real.sin θ):=by ring
  have h2:-(-z 0)*Real.sin θ+-z 1*Real.cos θ= -(-(z 0)*Real.sin θ+z 1*Real.cos θ):=by ring
  simp only [PiLp.neg_apply,h1,h2,abs_neg]

lemma kernelP_Cauchy {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ)
    {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x∧g x≤B):
    (∫ z,kernelP lam mu θ z*g z)^2 ≤ (∫ z,weight z)*(∫ z,kernelP lam mu θ z*g z^2):=by
  rw [kernelP_integral_change hlam hmu θ g hg,
    kernelP_integral_change hlam hmu θ (fun z=>g z^2) (hg.pow_const 2)]
  exact weighted_Cauchy (hg.comp (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable) (fun z=>hB _)

def positiveConv (p g:Plane→ℝ) (x:Plane):ℝ:=∫ z,p z*g (x-z)

lemma smooth_kernel_bound_actual {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (θ:ℝ) (a s:Spectrum) {C:ℝ} (hC:0≤C)
    (hk:∀ z,‖a.inverse z‖≤C*kernelP lam mu θ z) (x:Plane):
    ‖(s.apply a.symbol).inverse x‖^2≤(C^2*∫ z,weight z)*positiveConv (kernelP lam mu θ) (fun y=>‖s.inverse y‖^2) x:=by
  have hP:=kernelP_integrable hlam hmu θ
  have hK:Integrable a.inverse:=(hP.const_mul C).mono' a.inverse_continuous.aestronglyMeasurable (Eventually.of_forall hk)
  rw [Spectrum.inverse_apply_convolution a s hK]
  let g:Plane→ℝ:=fun z=>‖s.inverse (x-z)‖
  have hg:Measurable g:=((s.inverse_continuous.comp (continuous_const.sub continuous_id)).norm).measurable
  let B:=∫ ξ,‖s ξ‖
  have hg0:∀ z,0≤g z∧g z≤B:=fun z=>⟨norm_nonneg _,s.inverse_bound _⟩
  have hi:Integrable (fun z=>kernelP lam mu θ z*g z):=by
    apply (hP.mul_const B).mono' ((kernelP_continuous hlam hmu θ).measurable.mul hg).aestronglyMeasurable
    filter_upwards with z
    rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (kernelP_nonneg hlam hmu θ z) (hg0 z).1)]
    exact mul_le_mul_of_nonneg_left (hg0 z).2 (kernelP_nonneg hlam hmu θ z)
  have hpt:‖∫ z,a.inverse z*s.inverse (x-z)‖≤C*(∫ z,kernelP lam mu θ z*g z):=by
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.const_mul C)
    filter_upwards with z
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hk z) (norm_nonneg _)).trans_eq (by unfold g;ring)
  have H:=kernelP_Cauchy hlam hmu θ hg hg0
  have hSq:=pow_le_pow_left₀ (norm_nonneg _) hpt 2
  rw [mul_pow] at hSq
  refine hSq.trans ?_
  calc
    _ ≤ C^2*((∫ z,weight z)*(∫ z,kernelP lam mu θ z*g z^2)):=mul_le_mul_of_nonneg_left H (sq_nonneg _)
    _ = _:=by unfold g positiveConv;ring

end
end R210.Actual

end

/-! ## R210.ActualPositivePairing -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma translated_real_mem2 {g:Plane→ℝ} (hg:MemLp g 2 volume) (z:Plane):
    MemLp (fun x=>g (x-z)) 2 volume:=by
  simpa [Function.comp_def,sub_eq_add_neg] using hg.comp_measurePreserving (measurePreserving_add_right (volume:Measure Plane) (-z))

lemma actual_positive_pair {p g w:Plane→ℝ} (hp:Integrable p) (hpm:Measurable p)
    (hp0:∀ x,0≤p x) (hpEven:∀ x,p (-x)=p x) (hg:MemLp g 2 volume) (hgm:Measurable g)
    (hg0:∀ x,0≤g x) (hw:MemLp w 2 volume) (hwm:Measurable w) (hw0:∀ x,0≤w x):
    Integrable (fun x=>positiveConv p g x*w x) ∧
      (∫ x,positiveConv p g x*w x)=∫ x,g x*positiveConv p w x:=by
  let Q:Plane×Plane→ℝ:=fun z=>p z.1*g (z.2-z.1)*w z.2
  have hQm:Measurable Q:=((hpm.comp measurable_fst).mul
    (hgm.comp (by fun_prop : Measurable (fun z:Plane×Plane=>z.2-z.1)))).mul (hwm.comp measurable_snd)
  have hQ0:∀ z,0≤Q z:=fun z=>mul_nonneg (mul_nonneg (hp0 _) (hg0 _)) (hw0 _)
  have hQi:Integrable Q (volume.prod volume):=by
    apply (integrable_prod_iff hQm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>by
        have H:Integrable (fun x=>g (x-z)*w x):=(translated_real_mem2 hg z).integrable_mul hw
        change Integrable (fun x=>p z*g (x-z)*w x)
        simpa only [mul_assoc] using H.const_mul (p z)
    · let K:=Real.sqrt (∫ x,g x^2)*Real.sqrt (∫ x,w x^2)
      have hK:0≤K:=by unfold K;positivity
      apply (hp.mul_const K).mono' hQm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with z
      have H0:(∫ x,‖Q (z,x)‖)=p z*(∫ x,g (x-z)*w x):=by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (hQ0 (z,_))]
        change (∫ x,p z*g (x-z)*w x)=_
        simp_rw [mul_assoc,integral_const_mul]
      rw [H0,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp0 _) (integral_nonneg (fun x=>mul_nonneg (hg0 _) (hw0 _))))]
      have H:=weighted_cs_real (translated_real_mem2 hg z) hw (fun x=>hg0 (x-z)) hw0
      rw [integral_sub_right_eq_self (fun x=>g x^2) z] at H
      exact mul_le_mul_of_nonneg_left H (hp0 z)
  have Hleft:∀ x,(∫ z,Q (z,x))=positiveConv p g x*w x:=by
    intro x
    change (∫ z,p z*g (x-z)*w x)=(∫ z,p z*g (x-z))*w x
    rw [integral_mul_const]
  have Hright:∀ z,(∫ x,Q (z,x))=p z*(∫ y,g y*w (y+z)):=by
    intro z
    unfold Q
    simp_rw [mul_assoc,integral_const_mul]
    congr 1
    rw [←integral_add_right_eq_self (fun x:Plane=>g (x-z)*w x) z]
    congr 1;funext y;rw [add_sub_cancel_right]
  refine ⟨hQi.integral_prod_right.congr (Eventually.of_forall Hleft),?_⟩
  calc
    _ =∫ x,∫ z,Q (z,x):=by simp_rw [Hleft]
    _ =∫ z,∫ x,Q (z,x):=(integral_integral_swap hQi).symm
    _ =∫ z,∫ y,p z*g y*w (y+z):=by simp_rw [Hright,mul_assoc,integral_const_mul]
    _ =∫ y,∫ z,p z*g y*w (y+z):=by
      apply integral_integral_swap
      have hPi:Integrable (fun p':Plane×Plane=>p p'.1*g (p'.2-p'.1)*w p'.2) (volume.prod volume):=hQi
      have hM:MeasurePreserving (fun z:Plane×Plane=>(z.1,z.2+z.1)) (volume.prod volume) (volume.prod volume):=by
        simpa [add_comm] using measurePreserving_prod_add_right (volume:Measure Plane) (volume:Measure Plane)
      simpa [Function.comp_def,Function.uncurry_def,add_sub_cancel_right] using (hM.integrable_comp hPi.aestronglyMeasurable).mpr hPi
    _ =∫ y,g y*positiveConv p w y:=by
      congr 1
      funext y
      have H:(∫ z,p z*g y*w (y+z))=g y*(∫ z,p z*w (y+z)):=by
        rw [←integral_const_mul]
        congr 1
        funext z;ring
      rw [H,positiveConv,←integral_neg_eq_self (fun z=>p z*w (y+z))]
      congr 2;funext z
      rw [hpEven,sub_eq_add_neg]
end
end R210.Actual

end

/-! ## R210.HalfSpace -/

@[expose] public section

/-!
# R210 Section 3: Cotlar Identity & Proposition 3.1 (Half-Space Cuts)

Formalizes:
1. Algebraic Cotlar multiplier identity for `hilbertSymbol s = -i sgn(s)`:
   whenever `η ≠ 0`, `ζ ≠ 0`, and `η + ζ ≠ 0`,
   `m(η + ζ) * (m(η) + m(ζ)) = m(η) * m(ζ) - 1`.
2. Half-space demodulation identity:
   `(1 - i * (-i * sgn s)) / 2 = if s < 0 then 1 else 0` for `s ≠ 0`.
3. Cauchy–Schwarz mixed-term bound and bootstrap absorption inequality for Proposition 3.1:
   if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
   `F² ≤ 2 * C * L_M * E² + C² * L_M² * E²` and
   `F ≤ (C * L_M + √(2 * C * L_M)) * E`.
-/

noncomputable section

namespace R210

open scoped BigOperators

/-- Algebraic Cotlar multiplier identity (Section 3, eq. 3.2):
for `m(s) = -i sgn(s)` and `η, ζ, η + ζ ≠ 0`,
`m(η + ζ) * (m(η) + m(ζ)) = m(η) * m(ζ) - 1`. -/
theorem cotlar_multiplier_identity {η ζ : ℝ} (hη : η ≠ 0) (hζ : ζ ≠ 0) (hsum : η + ζ ≠ 0) :
    hilbertSymbol (η + ζ) * (hilbertSymbol η + hilbertSymbol ζ) =
      hilbertSymbol η * hilbertSymbol ζ - 1 := by
  rcases lt_or_gt_of_ne hη with hη_neg | hη_pos <;>
  rcases lt_or_gt_of_ne hζ with hζ_neg | hζ_pos
  · -- both negative: η + ζ < 0
    have hs : η + ζ < 0 := by linarith
    rw [hilbertSymbol_of_neg hs, hilbertSymbol_of_neg hη_neg, hilbertSymbol_of_neg hζ_neg]
    ring_nf; simp [Complex.I_sq]; norm_num
  · -- η < 0, ζ > 0: m(η) + m(ζ) = i + (-i) = 0, m(η)*m(ζ) - 1 = i*(-i) - 1 = 0
    rw [hilbertSymbol_of_neg hη_neg, hilbertSymbol_of_pos hζ_pos]
    ring_nf; simp [Complex.I_sq]
  · -- η > 0, ζ < 0: m(η) + m(ζ) = -i + i = 0, m(η)*m(ζ) - 1 = (-i)*i - 1 = 0
    rw [hilbertSymbol_of_pos hη_pos, hilbertSymbol_of_neg hζ_neg]
    ring_nf; simp [Complex.I_sq]
  · -- both positive: η + ζ > 0
    have hs : 0 < η + ζ := by linarith
    rw [hilbertSymbol_of_pos hs, hilbertSymbol_of_pos hη_pos, hilbertSymbol_of_pos hζ_pos]
    ring_nf; simp [Complex.I_sq]; norm_num

/-- Directional Hilbert transform Cotlar identity on `ℝ²` along normal `n`:
off the null hyperplanes `n · η = 0`, `n · ζ = 0`, `n · (η + ζ) = 0`,
`m_n(η + ζ) * (m_n(η) + m_n(ζ)) = m_n(η) * m_n(ζ) - 1`. -/
theorem cotlar_directional_identity (n η ζ : ℝ × ℝ)
    (hη : dot n η ≠ 0) (hζ : dot n ζ ≠ 0) (hsum : dot n (η.1 + ζ.1, η.2 + ζ.2) ≠ 0) :
    hilbertSymbol (dot n (η.1 + ζ.1, η.2 + ζ.2)) *
      (hilbertSymbol (dot n η) + hilbertSymbol (dot n ζ)) =
    hilbertSymbol (dot n η) * hilbertSymbol (dot n ζ) - 1 := by
  have hlin : dot n (η.1 + ζ.1, η.2 + ζ.2) = dot n η + dot n ζ := by
    simp [dot]; ring
  rw [hlin] at hsum ⊢
  exact cotlar_multiplier_identity hη hζ hsum

/-- Half-space demodulation identity (Section 3):
`(1 - i * (-i * sgn s)) / 2 = if s < 0 then 1 else 0` for all `s ≠ 0`. -/
theorem half_space_demodulation {s : ℝ} (hs : s ≠ 0) :
    (1 - Complex.I * hilbertSymbol s) / 2 = if s < 0 then (1 : ℂ) else 0 := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · rw [hilbertSymbol_of_neg hneg, if_pos hneg]
    simp [Complex.I_mul_I]
  · rw [hilbertSymbol_of_pos hpos, if_neg (not_lt.mpr hpos.le)]
    simp [mul_neg, Complex.I_mul_I]

/-- Cauchy–Schwarz bound for the mixed term in Proposition 3.1 (Section 3, eq. 3.3):
for weighted nonnegative sequences `y, q, w`,
`2 * ∑ i, y i * q i * w i ≤ 2 * √(∑ i, y i ^ 2 * w i) * √(∑ i, q i ^ 2 * w i)`. -/
theorem mixed_term_cauchy_schwarz {ι : Type*} (s : Finset ι)
    (y q w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    2 * ∑ i ∈ s, y i * q i * w i ≤
      2 * Real.sqrt (∑ i ∈ s, y i ^ 2 * w i) * Real.sqrt (∑ i ∈ s, q i ^ 2 * w i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => y i * Real.sqrt (w i)) (fun i => q i * Real.sqrt (w i))
  have hlhs : ∑ i ∈ s, y i * Real.sqrt (w i) * (q i * Real.sqrt (w i)) =
      ∑ i ∈ s, y i * q i * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
    calc y i * Real.sqrt (w i) * (q i * Real.sqrt (w i))
        = y i * q i * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = y i * q i * w i := by rw [hsq]
  have hrhs1 : ∑ i ∈ s, (y i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, y i ^ 2 * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  have hrhs2 : ∑ i ∈ s, (q i * Real.sqrt (w i)) ^ 2 = ∑ i ∈ s, q i ^ 2 * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnn1 : 0 ≤ ∑ i ∈ s, y i ^ 2 * w i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi))
  have hnn2 : 0 ≤ ∑ i ∈ s, q i ^ 2 * w i :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (sq_nonneg _) (hw i hi))
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_mul hnn1] at hsqrt
  have hle : ∑ i ∈ s, y i * q i * w i ≤
      Real.sqrt (∑ i ∈ s, y i ^ 2 * w i) * Real.sqrt (∑ i ∈ s, q i ^ 2 * w i) :=
    (le_abs_self _).trans (by rwa [Real.sqrt_sq_eq_abs] at hsqrt)
  linarith

/-- Bootstrap absorption inequality (Proposition 3.1):
if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
`F² ≤ 2 * C * L_M * E² + C² * L_M² * E²`. -/
theorem bootstrap_absorption_sq {F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    F ^ 2 ≤ 2 * C * L_M * E ^ 2 + C ^ 2 * L_M ^ 2 * E ^ 2 := by
  have hyoung : C * L_M * E * F ≤ F ^ 2 / 2 + C ^ 2 * L_M ^ 2 * E ^ 2 / 2 := by
    nlinarith [sq_nonneg (F - C * L_M * E)]
  linarith

/-- Bootstrap absorption linear bound (Proposition 3.1):
if `F ≥ 0, E ≥ 0, L_M ≥ 0, C ≥ 0` and `F² ≤ C * L_M * (E² + E * F)`, then
`F ≤ (C * L_M + √(2 * C * L_M)) * E`. -/
theorem bootstrap_absorption {F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    F ≤ (C * L_M + Real.sqrt (2 * C * L_M)) * E := by
  have hsq := bootstrap_absorption_sq hF hE hLM hC hboot
  have h2clm : 0 ≤ 2 * C * L_M := by positivity
  have hclm : 0 ≤ C * L_M := by positivity
  have hsqrt_nn : 0 ≤ Real.sqrt (2 * C * L_M) := Real.sqrt_nonneg _
  have hrhs_sq : F ^ 2 ≤ ((C * L_M + Real.sqrt (2 * C * L_M)) * E) ^ 2 := by
    calc F ^ 2
        ≤ 2 * C * L_M * E ^ 2 + C ^ 2 * L_M ^ 2 * E ^ 2 := hsq
      _ = ((C * L_M) ^ 2 + (Real.sqrt (2 * C * L_M)) ^ 2) * E ^ 2 := by
          rw [Real.sq_sqrt h2clm]; ring
      _ ≤ (C * L_M + Real.sqrt (2 * C * L_M)) ^ 2 * E ^ 2 := by
          have : 0 ≤ 2 * (C * L_M) * Real.sqrt (2 * C * L_M) := by positivity
          nlinarith
      _ = ((C * L_M + Real.sqrt (2 * C * L_M)) * E) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (C * L_M + Real.sqrt (2 * C * L_M)) * E := by positivity
  nlinarith

/-- Proposition 3.1 conclusion combining the bootstrap bound on `Q = H_j Y_j`
with demodulation `R_j A_j X_j = (Y_j - i Q_j) / 2`. -/
theorem prop_3_1_half_space_bound {Rnorm Ynorm F E L_M C : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E) (hLM : 0 ≤ L_M) (hC : 0 ≤ C)
    (hdemod : Rnorm ≤ (Ynorm + F) / 2)
    (hY : Ynorm ≤ Real.sqrt (C * L_M) * E)
    (hboot : F ^ 2 ≤ C * L_M * (E ^ 2 + E * F)) :
    Rnorm ≤ ((Real.sqrt (C * L_M) + C * L_M + Real.sqrt (2 * C * L_M)) / 2) * E := by
  have hF_bd := bootstrap_absorption hF hE hLM hC hboot
  linarith

end R210

end
end

/-! ## R210.ActualCotlar -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def hilbert (θ:ℝ):Symbol:=⟨fun ξ=>R210.hilbertSymbol (coord θ ξ),
  measurable_const.mul (Complex.measurable_ofReal.comp (sign_measurable.comp (coord_continuous θ).measurable)),
  ⟨1,fun ξ=>hilbertSymbol_norm_le _⟩⟩

lemma coord_add (θ:ℝ) (x y:Plane):coord θ (x+y)=coord θ x+coord θ y:=by unfold coord;simp;ring
lemma coord_sub (θ:ℝ) (x y:Plane):coord θ (x-y)=coord θ x-coord θ y:=by unfold coord;simp;ring
lemma coord_neg (θ:ℝ) (x:Plane):coord θ (-x)= -coord θ x:=by unfold coord;simp;ring

lemma normal_nonzero (θ:ℝ):normal θ≠0:=by
  intro h
  have h0:=congrArg (fun x:Plane=>x 0) h
  have h1:=congrArg (fun x:Plane=>x 1) h
  simp [normal] at h0 h1
  nlinarith [Real.cos_sq_add_sin_sq θ]

theorem coord_ne_zero_ae (θ:ℝ):∀ᵐ ξ ∂(volume:Measure Plane),coord θ ξ≠0:=by
  let B := (innerSL ℝ (normal θ)).toLinearMap
  have hker : LinearMap.ker B ≠ ⊤ := by
    intro h
    have hvk : normal θ ∈ LinearMap.ker B := h.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hvk
    change inner ℝ (normal θ) (normal θ) = 0 at hvk
    exact normal_nonzero θ ((inner_self_eq_zero).mp hvk)
  have hz := (volume : Measure Plane).addHaar_submodule (LinearMap.ker B) hker
  rw [ae_iff]
  have heq : {ξ : Plane | ¬coord θ ξ ≠ 0} = (LinearMap.ker B : Set Plane) := by
    ext ξ
    simp only [Set.mem_setOf_eq,not_ne_iff,SetLike.mem_coe,LinearMap.mem_ker]
    change coord θ ξ = 0 ↔ inner ℝ (normal θ) ξ = 0
    rw [normal_inner]
  rw [heq];exact hz

lemma coord_translate_ne_zero_ae (θ:ℝ) (z:Plane):∀ᵐ ξ ∂(volume:Measure Plane),coord θ (z-ξ)≠0:=by
  have H:MeasurePreserving (fun ξ:Plane=>z-ξ) volume volume:=
    by simpa [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left (volume:Measure Plane) z).comp (Measure.measurePreserving_neg (volume:Measure Plane))
  exact H.quasiMeasurePreserving.ae (coord_ne_zero_ae θ)

lemma hilbert_conj (θ:ℝ) (ξ:Plane):star (hilbert θ ξ)= -hilbert θ ξ:=by change star (R210.hilbertSymbol _)=_;simp [hilbert,R210.hilbertSymbol]

lemma sign_neg (s:ℝ):R210.realSign (-s)= -R210.realSign s:=by
  unfold R210.realSign
  split_ifs <;> linarith
lemma hilbert_neg (θ:ℝ) (ξ:Plane):hilbert θ (-ξ)= -hilbert θ ξ:=by
  change R210.hilbertSymbol (coord θ (-ξ))= -R210.hilbertSymbol (coord θ ξ)
  rw [coord_neg,R210.hilbertSymbol,R210.hilbertSymbol,sign_neg,Complex.ofReal_neg];ring

lemma Spectrum.reflect_hilbert (θ:ℝ) (s:Spectrum):
    (s.apply (hilbert θ)).reflectConj.fn=(s.reflectConj.apply (hilbert θ)).fn:=by
  funext ξ
  change star (hilbert θ (-ξ)*s (-ξ))=hilbert θ ξ*star (s (-ξ))
  rw [star_mul,hilbert_conj,hilbert_neg,neg_neg];ring

lemma cotlar_frequency (θ:ℝ) (s t:Spectrum) (z:Plane) (hz:coord θ z≠0):
    (s.apply (hilbert θ)).product (t.apply (hilbert θ)) z =
      s.product t z + hilbert θ z*(s.product (t.apply (hilbert θ)) z + (s.apply (hilbert θ)).product t z):=by
  let h:=hilbert θ
  have hi (a b:Spectrum):Integrable (fun ξ=>a ξ*b (z-ξ)):=by
    obtain ⟨C,hC⟩:=a.bound
    exact (b.int.comp_sub_left z).bdd_mul a.meas.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hi1:=hi s t
  have hi2:=hi s (t.apply h)
  have hi3:=hi (s.apply h) t
  have hi4:=hi (s.apply h) (t.apply h)
  change (∫ ξ,(h ξ*s ξ)*(h (z-ξ)*t (z-ξ)))=
      (∫ ξ,s ξ*t (z-ξ))+h z*((∫ ξ,s ξ*(h (z-ξ)*t (z-ξ)))+(∫ ξ,(h ξ*s ξ)*t (z-ξ)))
  have h2:Integrable (fun ξ=>s ξ*(h (z-ξ)*t (z-ξ))):=hi2
  have h3:Integrable (fun ξ=>(h ξ*s ξ)*t (z-ξ)):=hi3
  rw [←integral_add h2 h3,←integral_const_mul]
  rw [←integral_add (f:=fun ξ=>s ξ*t (z-ξ)) (g:=fun ξ=>h z*(s ξ*(h (z-ξ)*t (z-ξ))+(h ξ*s ξ)*t (z-ξ))) hi1 ((h2.add h3).const_mul (h z))]
  apply integral_congr_ae
  filter_upwards [coord_ne_zero_ae θ,coord_translate_ne_zero_ae θ z] with ξ hξ hξ'
  have hsum:coord θ ξ+coord θ (z-ξ)=coord θ z:=by rw [coord_sub];ring
  have H:=R210.cotlar_multiplier_identity hξ hξ' (by rw [hsum];exact hz)
  rw [hsum] at H
  change h z*(h ξ+h (z-ξ))=h ξ*h (z-ξ)-1 at H
  linear_combination (s ξ*t (z-ξ))*H.symm

/-- Genuine polarized Cotlar identity on actual frequency functions, transported
through the true Fourier transform and actual physical multiplication. -/
theorem actual_cotlar_spectrum (θ:ℝ) (s t:Spectrum) :
    ((s.apply (hilbert θ)).product (t.apply (hilbert θ))).inverse =
      fun x=>s.inverse x*t.inverse x+ ((s.product (t.apply (hilbert θ))).apply (hilbert θ)).inverse x+
        (((s.apply (hilbert θ)).product t).apply (hilbert θ)).inverse x:=by
  funext x
  unfold Spectrum.inverse
  simp only [Real.fourierInv_eq']
  have H:=coord_ne_zero_ae θ
  let h:=hilbert θ
  let a:= (s.apply h).product (t.apply h)
  let b:=s.product t
  let c:=(s.product (t.apply h)).apply h
  let d:=((s.apply h).product t).apply h
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have Hfreq:a.fn=ᵐ[volume] fun z=>b z+c z+d z:=by
    filter_upwards [H] with z hz
    have Q:=cotlar_frequency θ s t z hz
    change a z=b z+h z*(s.product (t.apply h) z+(s.apply h).product t z) at Q
    exact Q.trans (by change b z+h z*(_+_)=b z+h z*_+h z*_;rw [mul_add];ring)
  have hInt (e:Spectrum):Integrable (fun ξ=>E ξ*e ξ):=e.int.bdd_mul (c := 1) hE.aestronglyMeasurable (Filter.Eventually.of_forall hEn)
  have H1:(∫ v,E v*a v)=(∫ v,E v*b v)+(∫ v,E v*c v)+(∫ v,E v*d v):=by
    rw [←integral_add (hInt b) (hInt c),←integral_add (f:=fun ξ=>E ξ*b ξ+E ξ*c ξ) (g:=fun ξ=>E ξ*d ξ) ((hInt b).add (hInt c)) (hInt d)]
    apply integral_congr_ae
    filter_upwards [Hfreq] with ξ hx
    change a ξ=b ξ+c ξ+d ξ at hx
    rw [hx];ring
  have Hb:(∫ v,E v*b v)=(∫ v,E v*s v)*(∫ v,E v*t v):=by
    have H:=Spectrum.inverse_product s t x
    simpa [Spectrum.inverse,Real.fourierInv_eq',smul_eq_mul,E,b] using H
  rw [Hb] at H1
  simpa [E,a,b,c,d,h,smul_eq_mul] using H1

end
end R210.Actual

end

/-! ## R210.ActualAdjoint -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

def Symbol.conj (m:Symbol):Symbol:=⟨fun x=>star (m x),continuous_star.measurable.comp m.meas,
  by obtain ⟨C,hC⟩:=m.bounded;exact ⟨C,fun x=>by simpa using hC x⟩⟩

theorem actual_adjoint (m:Symbol) (f g:L2):
    inner ℂ (T m f) g=inner ℂ f (T m.conj g):=by
  rw [←F.inner_map_map (T m f) g,←F.inner_map_map f (T m.conj g),T_fourier,T_fourier,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequency_ae m (F f),frequency_ae m.conj (F g)] with ξ h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply]
  change (F g ξ)*star (m ξ*F f ξ)=star (m ξ)*F g ξ*star (F f ξ)
  rw [star_mul];ring

lemma Spectrum.T_fixed (m:Symbol) (s:Spectrum) (h:∀ ξ,m ξ*s ξ=s ξ):T m s.l2=s.l2:=by
  rw [Spectrum.T_eq]
  apply F.injective
  rw [show F (s.apply m).l2=(s.apply m).mem2.toLp _ from F.apply_symm_apply _,
      show F s.l2=s.mem2.toLp _ from F.apply_symm_apply _]
  apply Lp.ext
  filter_upwards [(s.apply m).mem2.coeFn_toLp,s.mem2.coeFn_toLp] with x h1 h2
  rw [h1,h2]
  exact h x

lemma Spectrum.T_fixed_support (m:Symbol) (s:Spectrum) {E:Set Plane}
    (hs:∀ ξ,ξ∉E→s ξ=0) (hm:∀ ξ∈E,m ξ=1):T m s.l2=s.l2:=by
  apply Spectrum.T_fixed
  intro ξ
  by_cases h:ξ∈E
  · rw [hm _ h,one_mul]
  · rw [hs _ h,mul_zero]

lemma Symbol.conj_real_eq (m:Symbol) (h:∀ ξ,star (m ξ)=m ξ):m.conj=m:=by
  cases m with
  | mk fn meas bounded =>
    have he:(fun x=>star (fn x))=fn:=funext h
    unfold Symbol.conj
    congr 1

lemma T_real_self_adjoint (m:Symbol) (h:∀ ξ,star (m ξ)=m ξ) (f g:L2):
    inner ℂ (T m f) g=inner ℂ f (T m g):=by rw [actual_adjoint,Symbol.conj_real_eq m h]

lemma T_symbol_neg (m n:Symbol) (h:∀ ξ,n ξ= -m ξ) (f:L2):T n f= -T m f:=by
  apply F.injective
  rw [map_neg,T_fourier,T_fourier]
  apply Lp.ext
  filter_upwards [frequency_ae n (F f),frequency_ae m (F f),Lp.coeFn_neg (frequency m (F f))] with ξ h1 h2 h3
  rw [h1,h3,Pi.neg_apply,h2,h ξ,neg_mul]

lemma T_imag_skew_adjoint (m:Symbol) (h:∀ ξ,star (m ξ)= -m ξ) (f g:L2):
    inner ℂ (T m f) g= -inner ℂ f (T m g):=by
  rw [actual_adjoint,T_symbol_neg m m.conj (fun ξ=>h ξ),inner_neg_right]

end
end R210.Actual

end

/-! ## R210.ActualLocalization -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2400000

def rectangle (lam mu θ r:ℝ):Set Plane:={ξ| |tac θ ξ|≤r*lam ∧ |coord θ ξ|≤r*mu}
def Spectrum.on (s:Spectrum) (E:Set Plane):Prop:=∀ ξ,ξ∉ E→s ξ=0

lemma tac_add (θ:ℝ) (x y:Plane):tac θ (x+y)=tac θ x+tac θ y:=by unfold tac;simp;ring
lemma tac_neg (θ:ℝ) (x:Plane):tac θ (-x)= -tac θ x:=by unfold tac;simp;ring

lemma rectangle_neg (lam mu θ r:ℝ):-(rectangle lam mu θ r)=rectangle lam mu θ r:=by
  ext x
  change -x∈rectangle lam mu θ r↔x∈rectangle lam mu θ r
  simp [rectangle,tac_neg,coord_neg]

lemma rectangle_sum_subset (lam mu θ r:ℝ):
    rectangle lam mu θ r+rectangle lam mu θ r⊆rectangle lam mu θ (2*r):=by
  rintro z ⟨x,hx,y,hy,rfl⟩
  obtain ⟨h1,h2⟩:=hx
  obtain ⟨h3,h4⟩:=hy
  rw [rectangle,mem_setOf_eq,tac_add,coord_add]
  exact ⟨(abs_add_le _ _).trans (by linarith),(abs_add_le _ _).trans (by linarith)⟩

lemma Spectrum.on_apply {s:Spectrum} {E:Set Plane} (hs:s.on E) (m:Symbol):(s.apply m).on E:=by
  intro ξ hξ
  change m ξ*s ξ=0
  rw [hs ξ hξ,mul_zero]

lemma Spectrum.on_product {s t:Spectrum} {E G:Set Plane} (hs:s.on E) (ht:t.on G):
    (s.product t).on (E+G):=Spectrum.product_support hs ht

lemma Spectrum.on_reflect {s:Spectrum} {E:Set Plane} (hs:s.on E):s.reflectConj.on (-E):=Spectrum.reflect_support _ hs

def Spectrum.squared (s:Spectrum):Spectrum:=s.product s.reflectConj
lemma Spectrum.squared_inverse (s:Spectrum) (x:Plane):s.squared.inverse x=(‖s.inverse x‖^2:ℝ):=by
  rw [Spectrum.squared,Spectrum.inverse_product,Spectrum.inverse_reflectConj,Complex.ofReal_pow]
  exact Complex.mul_conj' _

lemma Spectrum.mixed_on_doubled {s t:Spectrum} {lam mu θ r:ℝ}
    (hs:s.on (rectangle lam mu θ r)) (ht:t.on (rectangle lam mu θ r)):
    (s.product t.reflectConj).on (rectangle lam mu θ (2*r)):=by
  have H:=Spectrum.on_product hs (Spectrum.on_reflect ht)
  rw [rectangle_neg] at H
  exact fun ξ hξ=>H ξ (fun h=>hξ (rectangle_sum_subset _ _ _ _ h))

def localB (β γ:Cutoff) (lam mu θ:ℝ):Symbol:=rotateSymbol β γ lam mu θ 0 0 false
def localHB (β γ:Cutoff) (lam mu θ:ℝ):Symbol:=rotateSymbol β γ lam mu θ 0 0 true

lemma localB_fn (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):localB β γ lam mu θ ξ=
    (β (tac θ ξ/lam):ℂ)*(γ (coord θ ξ/mu):ℂ):=by
  change rotateWave β γ lam mu θ 0 0 false ξ=_
  simp [rotateWave,wave,phase]

lemma localHB_fn (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):
    localHB β γ lam mu θ ξ=localB β γ lam mu θ ξ*hilbert θ ξ:=by
  rw [localB_fn]
  change rotateWave β γ lam mu θ 0 0 true ξ=_*R210.hilbertSymbol (coord θ ξ)
  simp [rotateWave,wave,phase]

lemma localB_real (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):star (localB β γ lam mu θ ξ)=localB β γ lam mu θ ξ:=by rw [localB_fn];simp

lemma localHB_apply (β γ:Cutoff) (lam mu θ:ℝ) (h:L2):
    T (localHB β γ lam mu θ) h=T (localB β γ lam mu θ) (T (hilbert θ) h):=by
  rw [←T_mul]
  apply T_ae_congr
  apply Eventually.of_forall
  intro ξ
  exact localHB_fn β γ lam mu θ ξ

lemma localB_one (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    {ξ:Plane} (hx:ξ∈rectangle lam mu θ (2*r)):
    localB β γ lam mu θ ξ=1:=by
  obtain ⟨hx1,hx2⟩:=hx
  rw [localB_fn,hβ _ (by rw [abs_div,abs_of_pos hlam,div_le_iff₀ hlam];exact hx1),
    hγ _ (by rw [abs_div,abs_of_pos hmu,div_le_iff₀ hmu];exact hx2)]
  simp

lemma Spectrum.inner_inverse (s:Spectrum) (h:L2):
    inner ℂ h s.l2=∫ x,s.inverse x*star (h x):=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [s.inverse_ae] with x hx
  rw [RCLike.inner_apply,←hx]
  rfl

/-- True localization of the pairing using the multiplier equal to one on the
actual Fourier support. -/
lemma Spectrum.localized_pair (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ (2*r))) (h:L2):
    inner ℂ h s.l2=inner ℂ (T (localB β γ lam mu θ) h) s.l2:=by
  have H:=T_real_self_adjoint (localB β γ lam mu θ) (localB_real β γ lam mu θ) h s.l2
  rw [Spectrum.T_fixed_support _ s hs (fun _ hξ=>localB_one β γ hlam hmu θ r hβ hγ hξ)] at H
  exact H.symm

lemma Spectrum.localized_hilbert_pair (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ (2*r))) (h:L2):
    inner ℂ h (s.apply (hilbert θ)).l2= -inner ℂ (T (localHB β γ lam mu θ) h) s.l2:=by
  have H:=T_imag_skew_adjoint (hilbert θ) (hilbert_conj θ) h s.l2
  rw [Spectrum.T_eq] at H
  rw [localHB_apply]
  have G:=Spectrum.localized_pair s hlam hmu β γ θ r hβ hγ hs (T (hilbert θ) h)
  rw [←G]
  rw [H,neg_neg]

end
end R210.Actual

end

/-! ## R210.ActualHalfspacePair -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def realTest {h:Plane→ℝ} (hh:MemLp h 2 volume):L2 :=
  (hh.ofReal (K:=ℂ)).toLp (fun x=>(h x:ℂ))
lemma realTest_ae {h:Plane→ℝ} (hh:MemLp h 2 volume):realTest hh=ᵐ[volume] (fun x=>(h x:ℂ)):=
  (hh.ofReal (K:=ℂ)).coeFn_toLp

lemma realTest_norm {h:Plane→ℝ} (hh:MemLp h 2 volume):‖realTest hh‖=Real.sqrt (∫ x,h x^2):=by
  rw [←Real.sqrt_sq (norm_nonneg (realTest hh)),l2_energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [realTest_ae hh] with x hx
  rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma Spectrum.pair_squares {h:Plane→ℝ} (hh:MemLp h 2 volume) (s:Spectrum):
    inner ℂ (realTest hh) s.squared.l2=(∫ x,‖s.inverse x‖^2*h x:ℝ):=by
  rw [Spectrum.inner_inverse,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realTest_ae hh] with x hx
  rw [hx,Spectrum.squared_inverse]
  simp

lemma Spectrum.pair_bound (s:Spectrum) (h:L2):
    ‖inner ℂ h s.l2‖≤∫ x,‖s.inverse x‖*‖h x‖:=by
  rw [Spectrum.inner_inverse]
  apply norm_integral_le_of_norm_le (s.inverse_mem2.norm.integrable_mul (Lp.memLp h).norm)
  filter_upwards with x
  simp [norm_mul]

lemma Spectrum.pair_bound_pointwise (s:Spectrum) (m:Symbol) (hc:CompactFrequency m) (h:L2):
    ‖inner ℂ (T m h) s.l2‖≤∫ x,‖s.inverse x‖*‖pointwiseT m h x‖:=by
  refine (s.pair_bound (T m h)).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [pointwiseT_ae m hc h] with x hx
  rw [hx]

/-- Actual paired |Y|² localization: replaces a real nonnegative dual
test by the absolute value of its genuinely localized Fourier output. -/
lemma actual_paired_square (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ r)) {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∫ x,‖s.inverse x‖^2*h x)≤∫ x,‖s.inverse x‖^2*‖pointwiseT (localB β γ lam mu θ) (realTest hh) x‖:=by
  have H:=Spectrum.localized_pair s.squared hlam hmu β γ θ r hβ hγ (Spectrum.mixed_on_doubled hs hs) (realTest hh)
  rw [Spectrum.pair_squares hh s] at H
  have hn:0≤∫ x,‖s.inverse x‖^2*h x:=integral_nonneg (fun x=>mul_nonneg (sq_nonneg _) (hh0 x))
  have C:=Spectrum.pair_bound_pointwise s.squared (localB β γ lam mu θ)
    (rotate_compact β γ hlam hmu θ 0 0 false) (realTest hh)
  rw [←H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at C
  have hS:∀ x,‖s.squared.inverse x‖=‖s.inverse x‖^2:=by intro x;rw [Spectrum.squared_inverse,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simp_rw [hS] at C
  exact C

lemma Spectrum.cotlar_paired (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ r)) {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∫ x,‖(s.apply (hilbert θ)).inverse x‖^2*h x)≤
      (∫ x,‖s.inverse x‖^2*h x)+
      2*(∫ x,‖s.inverse x‖*‖(s.apply (hilbert θ)).inverse x‖*
          ‖pointwiseT (localHB β γ lam mu θ) (realTest hh) x‖):=by
  let q:=s.apply (hilbert θ)
  let c:=s.product q.reflectConj
  let d:=q.product s.reflectConj
  let H:=hilbert θ
  have hq:q.on (rectangle lam mu θ r):=Spectrum.on_apply hs H
  have hc:c.on (rectangle lam mu θ (2*r)):=Spectrum.mixed_on_doubled hs hq
  have hd:d.on (rectangle lam mu θ (2*r)):=Spectrum.mixed_on_doubled hq hs
  have E:(s.reflectConj.apply H).fn=q.reflectConj.fn:=(Spectrum.reflect_hilbert θ s).symm
  have hE:(s.reflectConj.apply H)=q.reflectConj:=by
    cases h1:s.reflectConj.apply H with
    | mk f hf hi hbd =>
      cases h2:q.reflectConj with
      | mk f' hf' hi' hbd' =>
        rw [h1,h2] at E
        congr 1
  have hCot:=actual_cotlar_spectrum θ s s.reflectConj
  rw [hE] at hCot
  have hCot':∀ x,((‖q.inverse x‖^2:ℝ):ℂ)=((‖s.inverse x‖^2:ℝ):ℂ)+(c.apply H).inverse x+(d.apply H).inverse x:=by
    intro x
    have HH:=congrFun hCot x
    change q.squared.inverse x=s.inverse x*s.reflectConj.inverse x+(c.apply H).inverse x+(d.apply H).inverse x at HH
    rw [Spectrum.squared_inverse,Spectrum.inverse_reflectConj] at HH
    have HS:s.inverse x*star (s.inverse x)=((‖s.inverse x‖^2:ℝ):ℂ):=by rw [Complex.ofReal_pow];exact Complex.mul_conj' _
    rw [HS] at HH
    exact HH
  have hI (a:Spectrum):Integrable (fun x=>a.inverse x*(h x:ℂ)):=a.inverse_mem2.integrable_mul hh.ofReal
  have hPair:inner ℂ (realTest hh) q.squared.l2=
      inner ℂ (realTest hh) s.squared.l2+inner ℂ (realTest hh) (c.apply H).l2+
      inner ℂ (realTest hh) (d.apply H).l2:=by
    simp_rw [Spectrum.inner_inverse]
    have hi (a:Spectrum): (∫ x,a.inverse x*star (realTest hh x))=∫ x,a.inverse x*(h x:ℂ):=by
      apply integral_congr_ae
      filter_upwards [realTest_ae hh] with x hx
      rw [hx];simp
    simp_rw [hi]
    rw [←integral_add (hI s.squared) (hI (c.apply H)),←integral_add (f:=fun x=>s.squared.inverse x*(h x:ℂ)+(c.apply H).inverse x*(h x:ℂ))
      (g:=fun x=>(d.apply H).inverse x*(h x:ℂ)) ((hI s.squared).add (hI (c.apply H))) (hI (d.apply H))]
    apply integral_congr_ae
    filter_upwards with x
    rw [Spectrum.squared_inverse,Spectrum.squared_inverse]
    have HH:=hCot' x
    linear_combination (h x:ℂ)*HH
  rw [Spectrum.pair_squares hh q,Spectrum.pair_squares hh s,
    Spectrum.localized_hilbert_pair c hlam hmu β γ θ r hβ hγ hc,
    Spectrum.localized_hilbert_pair d hlam hmu β γ θ r hβ hγ hd] at hPair
  have HP:=congrArg Complex.re hPair
  simp only [Complex.ofReal_re,Complex.add_re,Complex.neg_re] at HP
  have HC:=Spectrum.pair_bound_pointwise c (localHB β γ lam mu θ) (rotate_compact β γ hlam hmu θ 0 0 true) (realTest hh)
  have HD:=Spectrum.pair_bound_pointwise d (localHB β γ lam mu θ) (rotate_compact β γ hlam hmu θ 0 0 true) (realTest hh)
  have hcn:∀ x,‖c.inverse x‖=‖s.inverse x‖*‖q.inverse x‖:=by intro x;unfold c;rw [Spectrum.inverse_product,Spectrum.inverse_reflectConj,norm_mul,norm_star]
  have hdn:∀ x,‖d.inverse x‖=‖s.inverse x‖*‖q.inverse x‖:=by intro x;unfold d;rw [Spectrum.inverse_product,Spectrum.inverse_reflectConj,norm_mul,norm_star,mul_comm]
  simp_rw [hcn] at HC
  simp_rw [hdn] at HD
  have hC':-(inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) c.l2).re≤
      ‖inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) c.l2‖:=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hD':-(inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) d.l2).re≤
      ‖inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) d.l2‖:=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  change (∫ x,‖q.inverse x‖^2*h x)≤_
  linarith
end
end R210.Actual

end

/-! ## R210.ActualHalfspaceWeights -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def testOutput (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℝ) (h:L2) (x:Plane):ℝ:=
    ‖pointwiseT (rotateSymbol β γ lam mu θ 0 0 H) h x‖
lemma testOutput_continuous (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    Continuous (testOutput β γ lam mu H θ h):=
  (pointwiseT_continuous _ (rotate_compact β γ hlam hmu θ 0 0 H) h).norm
lemma testOutput_mem2 (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    MemLp (testOutput β γ lam mu H θ h) 2 volume:=
  ((Lp.memLp (T (rotateSymbol β γ lam mu θ 0 0 H) h)).ae_eq (pointwiseT_ae _ (rotate_compact β γ hlam hmu θ 0 0 H) h).symm).norm
lemma testOutput_nonneg (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℝ) (h:L2) (x:Plane):
    0≤testOutput β γ lam mu H θ h x:=norm_nonneg _
lemma testOutput_bounded (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℝ) (h:L2):
    ∃ B:ℝ,∀ x,testOutput β γ lam mu H θ h x≤B:=
  ⟨_,pointwiseT_bound _ (rotate_compact β γ hlam hmu θ 0 0 H) h⟩

lemma convMax_bound_each (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (h:L2) {M:ℕ} (j:Fin (M+1)) (x:Plane):
    positiveConv (kernelP lam mu (θ j)) (testOutput β γ lam mu H (θ j) h) x≤convMax β γ lam mu H θ h M x:=
  finiteMax_ge (fun k y=>∫ z,kernelP lam mu (θ k) z*‖pointwiseT (rotateSymbol β γ lam mu (θ k) 0 0 H) h (y-z)‖) (Nat.le_of_lt_succ j.isLt) x

lemma max_bound_each (β γ:Cutoff) (lam mu:ℝ) (H:Bool) (θ:ℕ→ℝ) (h:L2) {M:ℕ} (j:Fin (M+1)) (x:Plane):
    testOutput β γ lam mu H (θ j) h x≤translatedMax β γ lam mu 0 0 H θ h M x:=by
  unfold translatedMax testOutput
  have E:∀ k:ℕ,shift lam mu (θ k) 0 0=0:=by intro k;simp [shift]
  simp_rw [E,sub_zero]
  exact finiteMax_ge (fun k y=>‖pointwiseT (rotateSymbol β γ lam mu (θ k) 0 0 H) h y‖) (Nat.le_of_lt_succ j.isLt) x

lemma convMax_nonneg (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℕ→ℝ) (f:L2) (M:ℕ) (x:Plane):
    0≤convMax β γ lam mu H θ f M x:=by
  unfold convMax
  obtain ⟨j,hj,he⟩:=finiteMax_select _ M x
  rw [he]
  exact integral_nonneg fun z=>mul_nonneg (kernelP_nonneg hlam hmu (θ j) z) (norm_nonneg _)

/-- All actual kernel-weighted tests in the first line of Proposition 3.1.
The right-hand maximal profile is the actual convolution maximal function
already established by Lemma 2.1. -/
theorem kernel_weighted_sum (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (H:Bool) (θ:ℕ→ℝ) (h:L2) (M:ℕ) (X A:Fin (M+1)→Spectrum)
    {C1:ℝ} (hC1:0≤C1) (hA:∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)
    (hMax:Integrable (fun x=>convMax β γ lam mu H θ h M x^2)):
    (∑ j:Fin (M+1),∫ x,‖((X j).apply (A j).symbol).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤
      (C1^2*∫ z,weight z)*squareEnergy (fun j=>(X j).inverse)*
       Real.sqrt (∫ x,convMax β γ lam mu H θ h M x^2):=by
  let Y:=fun j:Fin (M+1)=>(X j).apply (A j).symbol
  let w:=fun j:Fin (M+1)=>testOutput β γ lam mu H (θ j) h
  let g:=fun (j:Fin (M+1)) (x:Plane)=>‖(X j).inverse x‖^2
  let P:=fun j:Fin (M+1)=>kernelP lam mu (θ j)
  let W:=convMax β γ lam mu H θ h M
  let J:=C1^2*∫ z,weight z
  have J0:0≤J:=mul_nonneg (sq_nonneg _) (integral_nonneg fun z=>(weight_positive z).le)
  have hw:∀ j,MemLp (w j) 2 volume:=fun j=>testOutput_mem2 β γ hlam hmu H (θ j) h
  have hwM:∀ j,Measurable (w j):=fun j=>(testOutput_continuous β γ hlam hmu H (θ j) h).measurable
  have hg:∀ j,MemLp (g j) 2 volume:=fun j=>mem2_normsq (X j).inverse_mem4
  have hgM:∀ j,Measurable (g j):=fun j=>(X j).inverse_continuous.norm.measurable.pow_const 2
  have hgm:∀ j x,0≤g j x:=fun _ _=>sq_nonneg _
  have hwm:∀ j x,0≤w j x:=fun _ _=>norm_nonneg _
  have hPair:∀ j,Integrable (fun x=>positiveConv (P j) (g j) x*w j x)∧
      (∫ x,positiveConv (P j) (g j) x*w j x)=∫ x,g j x*positiveConv (P j) (w j) x:=fun j=>
        actual_positive_pair (kernelP_integrable hlam hmu (θ j)) (kernelP_continuous hlam hmu (θ j)).measurable
          (kernelP_nonneg hlam hmu (θ j)) (kernelP_even lam mu (θ j)) (hg j) (hgM j) (hgm j)
          (hw j) (hwM j) (hwm j)
  have hMaxM:Measurable W:=convMax_measurable β γ hlam hmu H θ h M
  have hW0:∀ x,0≤W x:=convMax_nonneg β γ hlam hmu H θ h M
  have hW:MemLp W 2 volume:=(memLp_two_iff_integrable_sq_norm hMaxM.aestronglyMeasurable).mpr
    (by simpa [Real.norm_eq_abs,sq_abs] using hMax)
  have hWi:∀ j,Integrable (fun x=>g j x*W x):=fun j=>(hg j).integrable_mul hW
  have hYi:∀ j,Integrable (fun x=>‖(Y j).inverse x‖^2*w j x):=fun j=>(mem2_normsq (Y j).inverse_mem4).integrable_mul (hw j)
  have hPi:∀ j,Integrable (fun x=>g j x*positiveConv (P j) (w j) x):=fun j=>
    (actual_positive_pair (kernelP_integrable hlam hmu (θ j)) (kernelP_continuous hlam hmu (θ j)).measurable
      (kernelP_nonneg hlam hmu (θ j)) (kernelP_even lam mu (θ j)) (hw j) (hwM j) (hwm j) (hg j) (hgM j) (hgm j)).1.congr
      (Eventually.of_forall fun x=>mul_comm _ _)
  have Hsum:∑ j:Fin (M+1),(∫ x,‖(Y j).inverse x‖^2*w j x)≤J*(∑ j:Fin (M+1),∫ x,g j x*W x):=by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    calc
      _ ≤ ∫ x,J*(positiveConv (P j) (g j) x*w j x):=by
        apply integral_mono (hYi j) ((hPair j).1.const_mul J)
        intro x
        have H:=smooth_kernel_bound_actual hlam hmu (θ j) (A j) (X j) hC1 (hA j) x
        change ‖(Y j).inverse x‖^2≤J*positiveConv (P j) (g j) x at H
        exact (mul_le_mul_of_nonneg_right H (hwm j x)).trans_eq (mul_assoc _ _ _)
      _ = J*(∫ x,g j x*positiveConv (P j) (w j) x):=by rw [integral_const_mul,(hPair j).2]
      _ ≤ J*(∫ x,g j x*W x):=mul_le_mul_of_nonneg_left
        (integral_mono (hPi j) (hWi j) (fun x=>mul_le_mul_of_nonneg_left
          (convMax_bound_each β γ lam mu H θ h j x) (hgm j x))) J0
  refine Hsum.trans ?_
  exact (mul_le_mul_of_nonneg_left (pair_squareProfile (fun j=>(X j).inverse_mem4) hW hW0) J0).trans_eq (by unfold J W;ring)

theorem unweighted_max_sum (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (H:Bool) (θ:ℕ→ℝ) (h:L2)
    (M:ℕ) (Q:Fin (M+1)→Spectrum)
    (hMax:Integrable (fun x=>translatedMax β γ lam mu 0 0 H θ h M x^2)):
    (∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤
      squareEnergy (fun j=>(Q j).inverse)*Real.sqrt (∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2):=by
  let W:=translatedMax β γ lam mu 0 0 H θ h M
  have hWM:Measurable W:=(translatedMax_continuous β γ hlam hmu 0 0 H θ h M).measurable
  have hW:MemLp W 2 volume:=(memLp_two_iff_integrable_sq_norm hWM.aestronglyMeasurable).mpr (by simpa [Real.norm_eq_abs,sq_abs] using hMax)
  have hW0:∀ x,0≤W x:=translatedMax_nonneg β γ lam mu 0 0 H θ h M
  refine (sum_le_sum (fun j _=>integral_mono ((mem2_normsq (Q j).inverse_mem4).integrable_mul (testOutput_mem2 β γ hlam hmu H _ h))
    ((mem2_normsq (Q j).inverse_mem4).integrable_mul hW) (fun x=>mul_le_mul_of_nonneg_left (max_bound_each β γ lam mu H θ h j x) (sq_nonneg _)))).trans ?_
  exact pair_squareProfile (fun j=>(Q j).inverse_mem4) hW hW0
end
end R210.Actual

end

/-! ## R210.ActualMixedCS -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2100000

lemma weighted_sqrt_mem2 {f:Plane→ℂ} (hf:MemLp f 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    MemLp (fun x=>‖f x‖*Real.sqrt (w x)) 2 volume:=by
  have B0:0≤B:=(hB 0).1.trans (hB 0).2
  apply (hf.norm.const_mul (Real.sqrt B)).mono'
    (hf.aestronglyMeasurable.norm.mul (Real.continuous_sqrt.measurable.comp hw).aestronglyMeasurable)
  filter_upwards with x
  change ‖‖f x‖*Real.sqrt (w x)‖≤Real.sqrt B*‖f x‖
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB x).2) (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma weighted_mixed_integral {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    (∫ x,‖f x‖*‖g x‖*w x)≤
       Real.sqrt (∫ x,‖f x‖^2*w x)*Real.sqrt (∫ x,‖g x‖^2*w x):=by
  have hF:=weighted_sqrt_mem2 hf hw hB
  have hG:=weighted_sqrt_mem2 hg hw hB
  have H:=weighted_cs_real hF hG (fun _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (fun _=>mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have he:∀ x,(‖f x‖*Real.sqrt (w x))*(‖g x‖*Real.sqrt (w x))=‖f x‖*‖g x‖*w x:=by
    intro x
    calc
      _ = ‖f x‖*‖g x‖*(Real.sqrt (w x))^2:=by ring
      _ = _:=by rw [Real.sq_sqrt (hB x).1]
  simp_rw [he,mul_pow,Real.sq_sqrt (hB _).1] at H
  exact H

theorem weighted_mixed_sum {ι:Type*} [Fintype ι] (f g:ι→Plane→ℂ)
    (hf:∀ i,MemLp (f i) 2 volume) (hg:∀ i,MemLp (g i) 2 volume)
    (w:ι→Plane→ℝ) (hw:∀ i,Measurable (w i)) (hB:∀ i,∃ B:ℝ,∀ x,0≤w i x∧w i x≤B):
    (∑ i,∫ x,‖f i x‖*‖g i x‖*w i x)≤
      Real.sqrt (∑ i,∫ x,‖f i x‖^2*w i x)*Real.sqrt (∑ i,∫ x,‖g i x‖^2*w i x):=by
  classical
  let A:=fun i:ι=>∫ x,‖f i x‖^2*w i x
  let B:=fun i:ι=>∫ x,‖g i x‖^2*w i x
  have hA:∀ i,0≤A i:=fun i=>integral_nonneg fun x=>mul_nonneg (sq_nonneg _) (by obtain ⟨_,h⟩:=hB i;exact (h x).1)
  have hBB:∀ i,0≤B i:=fun i=>integral_nonneg fun x=>mul_nonneg (sq_nonneg _) (by obtain ⟨_,h⟩:=hB i;exact (h x).1)
  have hCS:=Finset.sum_mul_sq_le_sq_mul_sq (univ:Finset ι) (fun i=>Real.sqrt (A i)) (fun i=>Real.sqrt (B i))
  simp_rw [Real.sq_sqrt (hA _),Real.sq_sqrt (hBB _)] at hCS
  have hcs':∑ i,Real.sqrt (A i)*Real.sqrt (B i)≤Real.sqrt (∑ i,A i)*Real.sqrt (∑ i,B i):=by
    have H:=Real.sqrt_le_sqrt hCS
    rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul (sum_nonneg fun i _=>hA i)] at H
    exact (le_abs_self _).trans H
  refine (sum_le_sum (fun i _=>?_)).trans hcs'
  obtain ⟨_,hb⟩:=hB i
  exact weighted_mixed_integral (hf i) (hg i) (hw i) hb

lemma weighted_mixed_integrable {f g:Plane→ℂ} (hf:MemLp f 2 volume) (hg:MemLp g 2 volume)
    {w:Plane→ℝ} (hw:Measurable w) {B:ℝ} (hB:∀ x,0≤w x∧w x≤B):
    Integrable (fun x=>‖f x‖*‖g x‖*w x):=by
  have hF:=weighted_sqrt_mem2 hf hw hB
  have hG:=weighted_sqrt_mem2 hg hw hB
  have H:=hF.integrable_mul hG
  apply H.congr
  filter_upwards with x
  change (‖f x‖*Real.sqrt (w x))*(‖g x‖*Real.sqrt (w x))=_
  calc
    _ = ‖f x‖*‖g x‖*(Real.sqrt (w x))^2:=by ring
    _ = _:=by rw [Real.sq_sqrt (hB x).1]
end
end R210.Actual

end

/-! ## R210.ActualHalfspaceFinish -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def halfspaceSymbol (θ:ℝ):Symbol:=⟨fun ξ=>if coord θ ξ≤0 then 1 else 0,by
  exact Measurable.ite (measurableSet_le (coord_continuous θ).measurable measurable_const) measurable_const measurable_const,
  ⟨1,by intro x;by_cases h:coord θ x≤0 <;> simp [h]⟩⟩

lemma Spectrum.halfspace_inverse (s:Spectrum) (θ:ℝ) (x:Plane):
    (s.apply (halfspaceSymbol θ)).inverse x=(s.inverse x-Complex.I*(s.apply (hilbert θ)).inverse x)/2:=by
  have H:∀ᵐ ξ ∂(volume:Measure Plane), halfspaceSymbol θ ξ*s ξ=
      (s ξ-Complex.I*(hilbert θ ξ*s ξ))/2:=by
    filter_upwards [coord_ne_zero_ae θ] with ξ hx
    have h:=R210.half_space_demodulation hx
    have h' :halfspaceSymbol θ ξ=(1-Complex.I*hilbert θ ξ)/2:=by
      change (if coord θ ξ≤0 then (1:ℂ) else 0)=(1-Complex.I*R210.hilbertSymbol (coord θ ξ))/2
      rw [h]
      by_cases ht:coord θ ξ<0
      · simp [ht,ht.le]
      · have hpos:0<coord θ ξ:=lt_of_le_of_ne (le_of_not_gt ht) (Ne.symm hx)
        simp [ht,not_le.mpr hpos]
    rw [h'];ring
  unfold Spectrum.inverse
  simp only [Real.fourierInv_eq',smul_eq_mul]
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have HI (a:Spectrum):Integrable (fun ξ=>E ξ*a ξ):=a.int.bdd_mul (c := 1) hE.aestronglyMeasurable (Filter.Eventually.of_forall hEn)
  change (∫ ξ,E ξ*(halfspaceSymbol θ ξ*s ξ))=
    ((∫ ξ,E ξ*s ξ)-Complex.I*(∫ ξ,E ξ*(hilbert θ ξ*s ξ)))/2
  rw [←integral_const_mul,←integral_sub (f:=fun ξ=>E ξ*s ξ) (g:=fun ξ=>Complex.I*(E ξ*(hilbert θ ξ*s ξ))) (HI s) ((HI (s.apply (hilbert θ))).const_mul Complex.I),←integral_div]
  apply integral_congr_ae
  filter_upwards [H] with ξ hx
  rw [hx];ring

lemma squareProfile_halfspace {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ι→ℝ) (x:Plane):
    squareProfile (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse) x≤
      (squareProfile (fun i=>(s i).inverse) x+squareProfile (fun i=>((s i).apply (hilbert (θ i))).inverse) x)/2:=by
  unfold squareProfile
  calc
    _ ≤ ∑ i,(‖(s i).inverse x‖^2+‖((s i).apply (hilbert (θ i))).inverse x‖^2)/2:=by
      apply sum_le_sum
      intro i hi
      dsimp only
      rw [Spectrum.halfspace_inverse,norm_div,Complex.norm_ofNat]
      have H:=norm_sub_le ((s i).inverse x) (Complex.I*((s i).apply (hilbert (θ i))).inverse x)
      rw [norm_mul,Complex.norm_I,one_mul] at H
      have HS:=pow_le_pow_left₀ (norm_nonneg _) H 2
      nlinarith [norm_nonneg ((s i).inverse x),norm_nonneg (((s i).apply (hilbert (θ i))).inverse x),
        sq_nonneg (‖(s i).inverse x‖-‖((s i).apply (hilbert (θ i))).inverse x‖)]
    _ = _:=by simp only [div_eq_mul_inv,←Finset.sum_mul,Finset.sum_add_distrib]

lemma squareEnergy_halfspace {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ι→ℝ):
    squareEnergy (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse)≤
      (squareEnergy (fun i=>(s i).inverse)+squareEnergy (fun i=>((s i).apply (hilbert (θ i))).inverse))/2:=by
  let f:=fun i=>(s i).inverse
  let q:=fun i=>((s i).apply (hilbert (θ i))).inverse
  let r:=fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse
  have hF:=squareProfile_mem2 (fun i=>(s i).inverse_mem4)
  have hQ:=squareProfile_mem2 (fun i=>((s i).apply (hilbert (θ i))).inverse_mem4)
  have hR:=squareProfile_mem2 (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse_mem4)
  have H:=weighted_cs_real hF hQ (squareProfile_nonneg f) (squareProfile_nonneg q)
  have hf:=squareEnergy_integrable (fun i=>(s i).inverse_mem4)
  have hq:=squareEnergy_integrable (fun i=>((s i).apply (hilbert (θ i))).inverse_mem4)
  have hr:=squareEnergy_integrable (fun i=>((s i).apply (halfspaceSymbol (θ i))).inverse_mem4)
  have hFQ:Integrable (fun x=>squareProfile f x*squareProfile q x):=hF.integrable_mul hQ
  have H1:(∫ x,(squareProfile r x)^2)≤(squareEnergy f+squareEnergy q)^2/4:=by
    calc
      _ ≤ ∫ x,((squareProfile f x+squareProfile q x)/2)^2:=by
        apply integral_mono hr
        · have H:Integrable (fun x=>((squareProfile f x)^2+2*(squareProfile f x*squareProfile q x)+(squareProfile q x)^2)/4):=
            ((hf.add (hFQ.const_mul 2)).add hq).div_const 4
          apply H.congr;filter_upwards with x;ring
        · intro x;exact pow_le_pow_left₀ (squareProfile_nonneg r x) (squareProfile_halfspace s θ x) 2
      _ = ((∫ x,(squareProfile f x)^2)+2*(∫ x,squareProfile f x*squareProfile q x)+(∫ x,(squareProfile q x)^2))/4:=by
        simp_rw [show ∀ x:Plane,((squareProfile f x+squareProfile q x)/2)^2=((squareProfile f x)^2+
          2*(squareProfile f x*squareProfile q x)+(squareProfile q x)^2)/4 by intro x;ring]
        rw [integral_div,integral_add (f:=fun x=>squareProfile f x^2+2*(squareProfile f x*squareProfile q x)) (g:=fun x=>squareProfile q x^2) (hf.add (hFQ.const_mul 2)) hq,integral_add (f:=fun x=>squareProfile f x^2) (g:=fun x=>2*(squareProfile f x*squareProfile q x)) hf (hFQ.const_mul 2),integral_const_mul]
      _ ≤ _:=by
        rw [←squareEnergy_sq f,←squareEnergy_sq q]
        change (∫ x,squareProfile f x*squareProfile q x)≤ squareEnergy f*squareEnergy q at H
        nlinarith
  change squareEnergy r≤(squareEnergy f+squareEnergy q)/2
  rw [←squareEnergy_sq r] at H1
  have a:0≤ squareEnergy r:=Real.sqrt_nonneg _
  have b:0≤ squareEnergy f:=Real.sqrt_nonneg _
  have c:0≤ squareEnergy q:=Real.sqrt_nonneg _
  nlinarith

lemma integral_profile_test {ι:Type*} [Fintype ι] (g:ι→Spectrum) {h:Plane→ℝ} (hh:MemLp h 2 volume):
    (∫ x,squareProfile (fun i=>(g i).inverse) x*h x) =
      ∑ i,∫ x,‖(g i).inverse x‖^2*h x:=by
  unfold squareProfile
  simp_rw [sum_mul]
  rw [integral_finsetSum (f:=fun i x=>‖(g i).inverse x‖^2*h x) _ (fun i _=>(mem2_normsq (g i).inverse_mem4).integrable_mul hh)]

lemma scalar_square_bootstrap {e q w k l d:ℝ}
    (he:0≤e)(hq:0≤q)(hw:0≤w)(hk:0≤k)(hl:0≤l)(hd:0≤d)
    (hEq:q^2≤k*l*e*q+2*w)
    (hW:w^2≤k*d*l^2*e*q^3):
    q≤(2*k*l+4*k*d*l^2)*e:=by
  by_cases h:q=0
  · rw [h];positivity
  have hq':0<q:=lt_of_le_of_ne hq (Ne.symm h)
  let A:=q^2/4
  let B:=k*d*l^2*e*q
  have A0:0≤A:=by dsimp [A];positivity
  have B0:0≤B:=by dsimp [B];positivity
  have H:w^2≤(A+B)^2:=by
    have H':w^2≤4*A*B:=by dsimp [A,B];ring_nf at hW ⊢;exact hW
    exact H'.trans (by nlinarith [sq_nonneg (A-B)])
  have H':w≤A+B:=by nlinarith
  have H'':q*q≤((2*k*l+4*k*d*l^2)*e)*q:=by
    dsimp [A,B] at H'
    nlinarith
  by_contra! HH
  nlinarith [mul_pos (sub_pos.mpr HH) hq']
end
end R210.Actual

end

/-! ## R210.ActualHalfspaceProposition -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma sqrt_le_bound_of_integral {f:Plane→ℝ} {C:ℝ} (hc:0≤C) (h:(∫ x,f x^2)≤C^2):
    Real.sqrt (∫ x,f x^2)≤C:=by
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

lemma cutoff_one_exists (r:ℝ):∃ β:Cutoff,∀ a,|a|≤2*r → β a=1:=by
  let R:=max (2*r) 1
  have hR:0<R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ:ContDiffBump (0:ℝ):=⟨R,R+1,hR,by linarith⟩
  refine ⟨⟨φ,φ.contDiff,φ.hasCompactSupport⟩,?_⟩
  intro a ha
  apply φ.one_of_mem_closedBall
  change dist a 0≤R
  rw [Real.dist_eq,sub_zero]
  exact ha.trans (le_max_left _ _)

/-- Proposition 3.1 on actual spectral functions, with all geometric
assumptions exactly as in the manuscript. The L4(ℓ²) norms are squared in
the statement (squareEnergy is their square). Moduli of the kernel bound
and support radius are the only dependencies. -/
theorem actual_halfspace_square_spectral (r C1:ℝ) (hC1:0≤C1):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ (θ:ℕ→ℝ),Monotone θ→
    (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (X A:Fin (M+1)→Spectrum),
    (∀ j,(A j).on (rectangle lam mu (θ j) r))→
    (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
    squareEnergy (fun j=>(((X j).apply (A j).symbol).apply (halfspaceSymbol (θ j))).inverse)≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>(X j).inverse):=by
  obtain ⟨β,hβ⟩:=cutoff_one_exists r
  obtain ⟨γ,hγ⟩:=cutoff_one_exists r
  obtain ⟨Crot,hCrot,hRot⟩:=actual_rotating_max β γ
  obtain ⟨Cconv,hCconv,hConv⟩:=actual_rotating_convolution_max β γ
  let J:=C1^2*∫ z,weight z
  let k:=J*Cconv
  have J0:0≤J:=mul_nonneg (sq_nonneg _) (integral_nonneg fun z=>(weight_positive z).le)
  have k0:0≤k:=mul_nonneg J0 hCconv.le
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  let C:=1+3*k/(Real.log 2)+4*k*Crot
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu hlam hmu θ hm hθ M X A hAon hA
  let Y:=fun j:Fin (M+1)=>(X j).apply (A j).symbol
  let Q:=fun j:Fin (M+1)=>(Y j).apply (hilbert (θ j))
  let e:=squareEnergy (fun j=>(X j).inverse)
  let y:=squareEnergy (fun j=>(Y j).inverse)
  let q:=squareEnergy (fun j=>(Q j).inverse)
  let L:=Real.log (2+(M:ℝ))
  have hL:Real.log 2≤L:=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have L0:0≤L:=hlog.le.trans hL
  have he:0≤e:=Real.sqrt_nonneg _
  have hy:0≤y:=Real.sqrt_nonneg _
  have hq:0≤q:=Real.sqrt_nonneg _
  have hY:∀ j,(Y j).on (rectangle lam mu (θ j) r):=fun j=>Spectrum.apply_support _ _ (hAon j)
  have hYweights (H:Bool) (h:L2):
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤k*L*e*‖h‖:=by
    have H0:=hConv lam mu hlam hmu H θ hm hθ M h
    have HE:=sqrt_le_bound_of_integral (by positivity:0≤Cconv*L*‖h‖) H0.2
    have G:=kernel_weighted_sum β γ hlam hmu H θ h M X A hC1 hA H0.1
    change _≤k*L*e*‖h‖
    refine G.trans ?_
    change J*e*Real.sqrt (∫ x,convMax β γ lam mu H θ h M x^2)≤k*L*e*‖h‖
    exact (mul_le_mul_of_nonneg_left HE (mul_nonneg J0 he)).trans_eq (by unfold k;ring)
  have hQweights (H:Bool) (h:L2):
      (∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤Crot*L*q*‖h‖:=by
    have H0:=hRot lam mu 0 0 hlam hmu H θ hm hθ M h
    have H1:(∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2)≤(Crot*L*‖h‖)^2:=by
      convert H0.2 using 1 <;> norm_num [L]
    have HE:=sqrt_le_bound_of_integral (by positivity:0≤Crot*L*‖h‖) H1
    have G:=unweighted_max_sum β γ hlam hmu H θ h M Q H0.1
    change _≤Crot*L*q*‖h‖
    refine G.trans ?_
    change q*Real.sqrt (∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2)≤_
    exact (mul_le_mul_of_nonneg_left HE hq).trans_eq (by ring)
  have hYpair {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)≤k*L*e*‖realTest hh‖:=by
    refine (sum_le_sum (fun j _=>?_)).trans (hYweights false (realTest hh))
    exact actual_paired_square (Y j) hlam hmu β γ (θ j) r hβ hγ (hY j) hh hh0
  have hyBound:y≤k*L*e:=by
    let h:=squareProfile (fun j=>(Y j).inverse)
    have hh:=squareProfile_mem2 (fun j=>(Y j).inverse_mem4)
    have H:=hYpair hh (squareProfile_nonneg _)
    rw [←integral_profile_test Y hh,realTest_norm hh] at H
    change (∫ x,h x*h x)≤k*L*e*y at H
    simp_rw [←pow_two] at H
    have H':y^2≤k*L*e*y:=by rwa [squareEnergy_sq] 
    by_cases hz:y=0
    · rw [hz];positivity
    · apply le_of_mul_le_mul_right (a:=y) _ (lt_of_le_of_ne hy (Ne.symm hz))
      simpa [pow_two] using H'
  let h:=squareProfile (fun j=>(Q j).inverse)
  have hh:MemLp h 2 volume:=squareProfile_mem2 (fun j=>(Q j).inverse_mem4)
  have hh0:∀ x,0≤h x:=squareProfile_nonneg _
  have hNorm:‖realTest hh‖=q:=realTest_norm hh
  let w:=fun j:Fin (M+1)=>testOutput β γ lam mu true (θ j) (realTest hh)
  let a:=∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*w j x
  let b:=∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*w j x
  let m:=∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖*‖(Q j).inverse x‖*w j x
  have a0:0≤a:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  have b0:0≤b:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  have m0:0 ≤ m:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
  have hA':a≤k*L*e*q:=by have H:=hYweights true (realTest hh);rw [hNorm] at H;exact H
  have hB':b≤Crot*L*q*q:=by have H:=hQweights true (realTest hh);rw [hNorm] at H;exact H
  have hM : m ≤ Real.sqrt a*Real.sqrt b:=weighted_mixed_sum (fun j=>(Y j).inverse) (fun j=>(Q j).inverse)
    (fun j=>(Y j).inverse_mem2) (fun j=>(Q j).inverse_mem2) w
      (fun j=>(testOutput_continuous β γ hlam hmu true (θ j) (realTest hh)).measurable)
      (fun j=>by
        obtain ⟨B,hB⟩:=testOutput_bounded β γ hlam hmu true (θ j) (realTest hh)
        exact ⟨B,fun x=>⟨norm_nonneg _,hB x⟩⟩)
  have hM' : m^2 ≤ k*Crot*L^2*e*q^3:=by
    have H:=pow_le_pow_left₀ m0 hM 2
    rw [mul_pow,Real.sq_sqrt a0,Real.sq_sqrt b0] at H
    exact (H.trans (mul_le_mul hA' hB' b0 (by positivity))).trans_eq (by ring)
  have hCot:∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*h x≤
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)+2*m:=by
    unfold m
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun j _=>Spectrum.cotlar_paired (Y j) hlam hmu β γ (θ j) r hβ hγ (hY j) hh hh0)
  rw [←integral_profile_test Q hh] at hCot
  have H0:q^2≤(∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)+2*m:=by
    rw [squareEnergy_sq]
    simpa [h,pow_two] using hCot
  have HY:=hYpair hh hh0
  rw [hNorm] at HY
  have Hq:=scalar_square_bootstrap he hq m0 k0 L0 hCrot.le (H0.trans (add_le_add_left HY _)) hM'
  have Hqu:=squareEnergy_halfspace Y (fun j=>θ j)
  change _≤C*L^2*e
  refine Hqu.trans ?_
  change (y+q)/2≤C*L^2*e
  have Hlinear:k*L*e≤(k/(Real.log 2))*L^2*e:=by
    have H':k*Real.log 2*L*e≤k*L*L*e:=by gcongr
    convert (le_div_iff₀ hlog).mpr (show (k*L*e)*Real.log 2≤k*L^2*e by nlinarith) using 1
    ring
  let U:=k/(Real.log 2)*L^2*e
  let V:=k*Crot*L^2*e
  have U0:0≤U:=by unfold U;positivity
  have V0:0≤V:=by unfold V;positivity
  have hy':y≤U:=hyBound.trans Hlinear
  have hq':q≤2*U+4*V:=by
    calc
      _ ≤ (2*k*L+4*k*Crot*L^2)*e:=Hq
      _ = 2*(k*L*e)+4*V:=by unfold V;ring
      _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left Hlinear (by norm_num:0≤(2:ℝ))) le_rfl
  calc
    _ ≤ (U+(2*U+4*V))/2:=div_le_div_of_nonneg_right (add_le_add hy' hq') (by norm_num)
    _ ≤ L^2*e+3*U+4*V:=by linarith [mul_nonneg (sq_nonneg L) he]
    _ = _:=by unfold U V C;ring


end
end R210.Actual

end

/-! ## R210.ActualCenteredHalfspace -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def centeredHalfspace (θ:ℝ) (c:Plane):Symbol:=⟨fun ξ=>halfspaceSymbol θ (ξ-c),
  (halfspaceSymbol θ).meas.comp (by fun_prop),by
    obtain ⟨B,hB⟩:=(halfspaceSymbol θ).bounded;exact ⟨B,fun ξ=>hB (ξ-c)⟩⟩

lemma squareEnergy_translate {ι:Type*} [Fintype ι] (X:ι→Spectrum) (c:ι→Plane):
    squareEnergy (fun j=>((X j).translate (c j)).inverse)=squareEnergy (fun j=>(X j).inverse):=by
  unfold squareEnergy squareProfile
  simp_rw [Spectrum.inverse_translate_norm]

/-- Proposition 3.1 for arbitrary actual centers, via exact unit-modulus
modulation of Fourier spectra. No shared center restriction remains. -/
theorem actual_centered_halfspace_square (r C1:ℝ) (hC1:0≤C1):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ (θ:ℕ→ℝ),Monotone θ→
    (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (X A:Fin (M+1)→Spectrum),
    (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
    (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
    squareEnergy (fun j=>(((X j).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))).inverse)≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>(X j).inverse):=by
  obtain ⟨C,hC,H⟩:=actual_halfspace_square_spectral r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c X A hA hK
  let Y:=fun j=> (X j).translate (-c j)
  let B:=fun j=> (A j).translate (-c j)
  have hB:∀ j,(B j).on (rectangle lam mu (θ j) r):=by
    intro j ξ hξ
    change A j (ξ- -c j)=0
    apply hA j
    simpa using hξ
  have hB' :∀ j z,‖(B j).inverse z‖≤C1*kernelP lam mu (θ j) z:=by
    intro j z;exact (le_of_eq (Spectrum.inverse_translate_norm (A j) (-c j) z)).trans (hK j z)
  have H1:=H lam mu hlam hmu θ hm hθ M Y B hB hB'
  let G:=fun j=>((X j).apply (A j).symbol).apply (centeredHalfspace (θ j) (c j))
  have hE:∀ j, (((Y j).apply (B j).symbol).apply (halfspaceSymbol (θ j))).fn =
      ((G j).translate (-c j)).fn:=by
    intro j;funext ξ
    change halfspaceSymbol (θ j) ξ*(A j (ξ- -c j)*X j (ξ- -c j))=
      halfspaceSymbol (θ j) (ξ- -c j-c j)*(A j (ξ- -c j)*X j (ξ- -c j))
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have he:(fun j=>(((Y j).apply (B j).symbol).apply (halfspaceSymbol (θ j))).inverse)=
      (fun j=>((G j).translate (-c j)).inverse):=by
    funext j;exact Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>congrFun (hE j) ξ)
  rw [he,squareEnergy_translate] at H1
  change squareEnergy (fun j=>(G j).inverse)≤_
  exact H1.trans_eq (by unfold Y;rw [squareEnergy_translate])

end
end R210.Actual

end

/-! ## R210.ActualCommonHilbert -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma Spectrum.norm_l2_sq (s:Spectrum):‖s.l2‖^2=∫ x,‖s.inverse x‖^2:=by
  rw [l2_energy];apply integral_congr_ae
  filter_upwards [s.inverse_ae] with x hx;rw [hx]

lemma Spectrum.sum_squared_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (x:Plane):
    (sumSpectrum (fun i=>(s i).squared)).inverse x=(squareProfile (fun i=>(s i).inverse) x:ℂ):=by
  rw [sumSpectrum_inverse];simp_rw [Spectrum.squared_inverse,squareProfile,Complex.ofReal_sum]

lemma Spectrum.sum_squared_l2 {ι:Type*} [Fintype ι] (s:ι→Spectrum):
    ‖(sumSpectrum (fun i=>(s i).squared)).l2‖=squareEnergy (fun i=>(s i).inverse):=by
  have H:=Spectrum.norm_l2_sq (sumSpectrum (fun i=>(s i).squared))
  simp_rw [Spectrum.sum_squared_inverse,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (squareProfile_nonneg _ _)] at H
  have HE:=squareEnergy_sq (fun i=>(s i).inverse)
  rw [←HE] at H
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp H).elim id (fun h=>by have h1:=norm_nonneg ((sumSpectrum (fun i=>(s i).squared)).l2);have h2:0≤ squareEnergy (fun i=>(s i).inverse):=Real.sqrt_nonneg _;linarith)

lemma Spectrum.sum_apply_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (m:Symbol) (x:Plane):
    ((sumSpectrum s).apply m).inverse x=∑ i,((s i).apply m).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>by
    change m ξ*(∑ i,s i ξ)=∑ i,m ξ*s i ξ
    rw [mul_sum]))

lemma Spectrum.hilbert_square (θ:ℝ) (s:Spectrum) (x:Plane):
    ((s.apply (hilbert θ)).squared).inverse x=s.squared.inverse x+
      ((s.product ((s.apply (hilbert θ)).reflectConj)).apply (hilbert θ)).inverse x+
      ((((s.apply (hilbert θ)).product s.reflectConj)).apply (hilbert θ)).inverse x:=by
  have H:=congrFun (actual_cotlar_spectrum θ s s.reflectConj) x
  have hR:(s.apply (hilbert θ)).reflectConj.fn=(s.reflectConj.apply (hilbert θ)).fn:=Spectrum.reflect_hilbert θ s
  have hEq:(s.apply (hilbert θ)).reflectConj=(s.reflectConj.apply (hilbert θ)):=by
    generalize hh1:(s.apply (hilbert θ)).reflectConj=a at hR ⊢
    generalize hh2:(s.reflectConj.apply (hilbert θ))=b at hR ⊢
    cases a;cases b;cases hR;rfl
  rw [←hEq] at H
  simpa [Spectrum.squared,Spectrum.inverse_product] using H

lemma Spectrum.pair_sum_cotlar {ι:Type*} [Fintype ι] (Y:ι→Spectrum) (θ:ℝ):
    let Q:=fun j=>(Y j).apply (hilbert θ)
    let V:=sumSpectrum (fun j=>(Y j).squared)
    let W:=sumSpectrum (fun j=>(Q j).squared)
    let M:=sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product (Q k.1).reflectConj
        else (Q k.1).product (Y k.1).reflectConj)
    W.l2=V.l2+T (hilbert θ) M.l2:=by
  dsimp only
  rw [Spectrum.T_eq]
  apply Lp.ext
  filter_upwards [(sumSpectrum (fun j=>((Y j).apply (hilbert θ)).squared)).inverse_ae,
    (sumSpectrum (fun j=>(Y j).squared)).inverse_ae,
    ((sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product ((Y k.1).apply (hilbert θ)).reflectConj
      else ((Y k.1).apply (hilbert θ)).product (Y k.1).reflectConj)).apply (hilbert θ)).inverse_ae,
    Lp.coeFn_add (sumSpectrum (fun j=>(Y j).squared)).l2
      ((sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product ((Y k.1).apply (hilbert θ)).reflectConj
      else ((Y k.1).apply (hilbert θ)).product (Y k.1).reflectConj)).apply (hilbert θ)).l2] with x h1 h2 h3 h4
  rw [h4,Pi.add_apply,←h1,←h2,←h3,sumSpectrum_inverse,sumSpectrum_inverse,Spectrum.sum_apply_inverse,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,Spectrum.hilbert_square]
  simp only [Bool.false_eq_true,if_false,if_true,Finset.sum_add_distrib]
  ring

/-- Uniform vector-valued Hilbert transform with one common direction,
on all actual spectral inputs. This is stronger than scalar boundedness
and permits projection to arbitrary intervals by separate modulations. -/
theorem actual_common_hilbert_square {ι:Type*} [Fintype ι] (Y:ι→Spectrum) (θ:ℝ):
    squareEnergy (fun j=>((Y j).apply (hilbert θ)).inverse)≤
      6*squareEnergy (fun j=>(Y j).inverse):=by
  let Q:=fun j=>(Y j).apply (hilbert θ)
  let V:=sumSpectrum (fun j=>(Y j).squared)
  let W:=sumSpectrum (fun j=>(Q j).squared)
  let M:=sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product (Q k.1).reflectConj
        else (Q k.1).product (Y k.1).reflectConj)
  let e:=squareEnergy (fun j=>(Y j).inverse)
  let q:=squareEnergy (fun j=>(Q j).inverse)
  have he:0≤e:=Real.sqrt_nonneg _
  have hq:0≤q:=Real.sqrt_nonneg _
  have hM:∀ x,‖M.inverse x‖≤2*Real.sqrt (squareProfile (fun j=>(Y j).inverse) x)*
      Real.sqrt (squareProfile (fun j=>(Q j).inverse) x):=by
    intro x
    have hh: M.inverse x=∑ j,((Q j).inverse x*star ((Y j).inverse x)+(Y j).inverse x*star ((Q j).inverse x)):=by
      unfold M
      rw [sumSpectrum_inverse,Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp [Spectrum.inverse_product,Spectrum.inverse_reflectConj,add_comm]
    rw [hh]
    calc
      _≤∑ j,‖(Q j).inverse x*star ((Y j).inverse x)+(Y j).inverse x*star ((Q j).inverse x)‖:=norm_sum_le _ _
      _≤∑ j,2*(‖(Y j).inverse x‖*‖(Q j).inverse x‖):=by
        apply sum_le_sum;intro j hj
        refine (norm_add_le _ _).trans_eq ?_
        simp [norm_mul];ring
      _≤_:=by
        rw [←mul_sum]
        exact (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by norm_num)).trans_eq (by unfold squareProfile;ring)
  have hMix:‖M.l2‖^2≤4*e*q:=by
    rw [Spectrum.norm_l2_sq]
    have hY:=squareProfile_mem2 (fun j=>(Y j).inverse_mem4)
    have hQ:=squareProfile_mem2 (fun j=>(Q j).inverse_mem4)
    have hi:Integrable (fun x=>squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x):=hY.integrable_mul hQ
    calc
      _≤∫ x,4*(squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x):=by
        apply integral_mono ((memLp_two_iff_integrable_sq_norm M.inverse_mem2.aestronglyMeasurable).mp M.inverse_mem2) (hi.const_mul 4)
        intro x
        have H:=pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
        rw [mul_pow,mul_pow,Real.sq_sqrt (squareProfile_nonneg _ _),Real.sq_sqrt (squareProfile_nonneg _ _)] at H
        change ‖M.inverse x‖^2≤4*(squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x)
        nlinarith
      _≤_:=by
        rw [integral_const_mul]
        have H:=weighted_cs_real hY hQ (squareProfile_nonneg _) (squareProfile_nonneg _)
        exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by unfold e q squareEnergy;ring)
  have hCot:W.l2=V.l2+T (hilbert θ) M.l2:=Spectrum.pair_sum_cotlar Y θ
  have hW:‖W.l2‖=q:=Spectrum.sum_squared_l2 Q
  have hV:‖V.l2‖=e:=Spectrum.sum_squared_l2 Y
  have hT:‖T (hilbert θ) M.l2‖≤‖M.l2‖:=by
    have H:=T_norm_le (hilbert θ) (C:=1) (fun ξ=>by
      change ‖R210.hilbertSymbol (coord θ ξ)‖≤1
      unfold R210.hilbertSymbol R210.realSign
      split_ifs <;> simp) M.l2
    simpa using H
  have H:q≤e+‖M.l2‖:=by
    rw [←hW,hCot,←hV]
    exact (norm_add_le _ _).trans (add_le_add_right hT _)
  have hS:‖M.l2‖≤e+q+e:=by
    nlinarith [sq_nonneg (e-q),norm_nonneg M.l2]
  -- Sharper scalar absorption, q ≤ e + 2 sqrt(e q) ⇒ q ≤ 6e.
  have hAbs:‖M.l2‖≤2*e+q/2:=by
    nlinarith [sq_nonneg (2*e-q/2),norm_nonneg M.l2]
  change q≤6*e
  linarith

end
end R210.Actual

end

/-! ## R210.ActualIntervalProjections -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma squareEnergy_sub_bound {ι:Type*} [Fintype ι] (g h:ι→Plane→ℂ)
    (hg:∀ j,MemLp (g j) 4 volume) (hh:∀ j,MemLp (h j) 4 volume):
    squareEnergy (fun j x=>g j x-h j x)≤2*(squareEnergy g+squareEnergy h):=by
  let G:=squareProfile g
  let H:=squareProfile h
  let R:=squareProfile (fun j x=>g j x-h j x)
  have hG:=squareProfile_mem2 hg
  have hH:=squareProfile_mem2 hh
  have hR:=squareProfile_mem2 (fun j=>(hg j).sub (hh j))
  have h1:∀ x,R x≤2*(G x+H x):=by
    intro x
    unfold R G H squareProfile
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum;intro j hj
    have A:=pow_le_pow_left₀ (norm_nonneg (g j x-h j x)) (norm_sub_le _ _) 2
    nlinarith [sq_nonneg (‖g j x‖-‖h j x‖)]
  have hI:Integrable (fun x=>G x*H x):=hG.integrable_mul hH
  have hiG:=squareEnergy_integrable hg
  have hiH:=squareEnergy_integrable hh
  have hiR:=squareEnergy_integrable (fun j=>(hg j).sub (hh j))
  have hInt:Integrable (fun x=>4*(G x^2+2*(G x*H x)+H x^2)):=((hiG.add (hI.const_mul 2)).add hiH).const_mul 4
  have hE:(∫ x,R x^2)≤4*(squareEnergy g+squareEnergy h)^2:=by
    refine (integral_mono hiR hInt (fun x=>?_)).trans ?_
    · have H1:=pow_le_pow_left₀ (squareProfile_nonneg _ x) (h1 x) 2
      change R x^2≤_
      nlinarith
    · rw [integral_const_mul,integral_add (f:=fun x=>G x^2+2*(G x*H x)) (g:=fun x=>H x^2) (hiG.add (hI.const_mul 2)) hiH,
        integral_add (f:=fun x=>G x^2) (g:=fun x=>2*(G x*H x)) hiG (hI.const_mul 2),integral_const_mul]
      have CS:=weighted_cs_real hG hH (squareProfile_nonneg _) (squareProfile_nonneg _)
      change (∫ x,G x*H x)≤ squareEnergy g*squareEnergy h at CS
      change 4*((∫ x,G x^2)+2*(∫ x,G x*H x)+(∫ x,H x^2))≤_
      rw [show (∫ x,G x^2)=squareEnergy g^2 from (squareEnergy_sq g).symm,
        show (∫ x,H x^2)=squareEnergy h^2 from (squareEnergy_sq h).symm]
      nlinarith
  change squareEnergy (fun j x=>g j x-h j x)≤_
  rw [←squareEnergy_sq] at hE
  nlinarith [show 0≤ squareEnergy (fun j x=>g j x-h j x) from Real.sqrt_nonneg _,
    show 0≤ squareEnergy g from Real.sqrt_nonneg _,show 0≤ squareEnergy h from Real.sqrt_nonneg _]

lemma common_halfspace_square_centers {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ℝ) (c:ι→Plane):
    squareEnergy (fun j=>((s j).apply (centeredHalfspace θ (c j))).inverse)≤
      4*squareEnergy (fun j=>(s j).inverse):=by
  let Y:=fun j=>(s j).translate (-c j)
  let G:=fun j=>(s j).apply (centeredHalfspace θ (c j))
  have hE:∀ j, ((Y j).apply (halfspaceSymbol θ)).fn=((G j).translate (-c j)).fn:=by
    intro j;funext ξ
    change halfspaceSymbol θ ξ*s j (ξ- -c j)=halfspaceSymbol θ (ξ- -c j-c j)*s j (ξ- -c j)
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have he:(fun j=>((Y j).apply (halfspaceSymbol θ)).inverse)=(fun j=>((G j).translate (-c j)).inverse):=
    funext fun j=>Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>congrFun (hE j) ξ)
  have H:=squareEnergy_halfspace Y (fun _=>θ)
  have H':=actual_common_hilbert_square Y θ
  rw [he,squareEnergy_translate] at H
  change squareEnergy (fun j=>(G j).inverse)≤_
  have H'' :squareEnergy (fun j=>(Y j).inverse)=squareEnergy (fun j=>(s j).inverse):=squareEnergy_translate s _
  rw [H''] at H H'
  have H0:0≤ squareEnergy (fun j=>(s j).inverse):=Real.sqrt_nonneg _
  linarith

def horizontalInterval (a b:ℝ):Symbol:=⟨fun ξ=>if a<ξ 0∧ξ 0≤b then 1 else 0,
    Measurable.ite ((measurableSet_lt measurable_const (by fun_prop:Measurable (fun ξ:Plane=>ξ 0))).inter
      (measurableSet_le (by fun_prop:Measurable (fun ξ:Plane=>ξ 0)) measurable_const)) measurable_const measurable_const,
    ⟨1,fun ξ=>by change ‖if a<ξ 0∧ξ 0≤b then (1:ℂ) else 0‖≤1;split_ifs <;> simp⟩⟩

lemma horizontalHalfspace (a:ℝ) (ξ:Plane):
    centeredHalfspace 0 (!₂[a,0]) ξ=if ξ 0≤a then 1 else 0:=by
  change (if coord 0 (ξ- !₂[a,0])≤0 then (1:ℂ) else 0) =_
  unfold coord
  simp [PiLp.sub_apply,sub_nonpos]

lemma horizontalInterval_inverse (s:Spectrum) {a b:ℝ} (hab:a≤b) (x:Plane):
    (s.apply (horizontalInterval a b)).inverse x=
      (s.apply (centeredHalfspace 0 (!₂[b,0]))).inverse x-
      (s.apply (centeredHalfspace 0 (!₂[a,0]))).inverse x:=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierInv_eq',smul_eq_mul]
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hI (m:Symbol):Integrable (fun ξ=>E ξ*(m ξ*s ξ)):=(s.apply m).int.bdd_mul (c := 1)
    (by exact (show Measurable E from by unfold E;fun_prop).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ξ=>by unfold E;rw [Complex.norm_exp];simp)
  change (∫ ξ,E ξ*(horizontalInterval a b ξ*s ξ))=(∫ ξ,E ξ*(centeredHalfspace 0 (!₂[b,0]) ξ*s ξ))-(∫ ξ,E ξ*(centeredHalfspace 0 (!₂[a,0]) ξ*s ξ))
  rw [←integral_sub (hI (centeredHalfspace 0 (!₂[b,0]))) (hI (centeredHalfspace 0 (!₂[a,0])))]
  apply integral_congr_ae
  filter_upwards with ξ
  change E ξ*(horizontalInterval a b ξ*s ξ)=E ξ*(centeredHalfspace 0 (!₂[b,0]) ξ*s ξ)-E ξ*(centeredHalfspace 0 (!₂[a,0]) ξ*s ξ)
  rw [horizontalHalfspace,horizontalHalfspace]
  change E ξ*((if a<ξ 0∧ξ 0≤b then 1 else 0)*s ξ)=_
  by_cases h1:ξ 0≤a
  · have h2:=h1.trans hab
    simp [h1,h2,not_lt.mpr h1]
  · by_cases h2:ξ 0≤b <;> simp [h1,h2,lt_of_not_ge h1]

/-- Uniform sharp horizontal interval projection on arbitrary per-packet
intervals, via exact common Hilbert direction and modulations. This has
no spacing or number-of-interval factor. -/
theorem actual_interval_square {ι:Type*} [Fintype ι] (s:ι→Spectrum) (a b:ι→ℝ)
    (hab:∀ j,a j≤b j):
    squareEnergy (fun j=>((s j).apply (horizontalInterval (a j) (b j))).inverse)≤
      16*squareEnergy (fun j=>(s j).inverse):=by
  let R:=fun j=>(s j).apply (centeredHalfspace 0 (!₂[b j,0]))
  let L:=fun j=>(s j).apply (centeredHalfspace 0 (!₂[a j,0]))
  have H1:=common_halfspace_square_centers s 0 (fun j=>!₂[b j,0])
  have H2:=common_halfspace_square_centers s 0 (fun j=>!₂[a j,0])
  have H:=squareEnergy_sub_bound (fun j=>(R j).inverse) (fun j=>(L j).inverse)
    (fun j=>(R j).inverse_mem4) (fun j=>(L j).inverse_mem4)
  have he:(fun j=>((s j).apply (horizontalInterval (a j) (b j))).inverse)=
      (fun j x=>(R j).inverse x-(L j).inverse x):=funext fun j=>funext fun x=>horizontalInterval_inverse (s j) (hab j) x
  rw [he]
  exact H.trans (by change _≤_; linarith)

end
end R210.Actual

end

/-! ## R210.ActualSharpGrid -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

def gridLeft (h:ℝ) (i:ℕ):ℝ:= -1+(i:ℝ)*h
def gridRight (h:ℝ) (i:ℕ):ℝ:= -1+((i:ℝ)+1)*h
def gridCell (h:ℝ) (i:ℕ):Set ℝ:=Ioc (gridLeft h i) (gridRight h i)
def gridSymbol (h:ℝ) (i:ℕ):Symbol:=horizontalInterval (gridLeft h i) (gridRight h i)

lemma gridCell_disjoint {h:ℝ} (hh:0<h) {i j:ℕ} (hne:i≠j):
    Disjoint (gridCell h i) (gridCell h j):=by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change gridLeft h i<x∧x≤gridRight h i at hx
  change gridLeft h j<x∧x≤gridRight h j at hy
  rcases lt_or_gt_of_ne hne with h|h
  · have H : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    unfold gridLeft gridRight at hx hy
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hh.le]
  · have H : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    unfold gridLeft gridRight at hx hy
    nlinarith [mul_nonneg (sub_nonneg.mpr H) hh.le]

lemma grid_exists {h:ℝ} (hh:0<h) {x:ℝ} (hx:-1<x) {M:ℕ}
    (hM:x≤ -1+(M:ℝ)*h):
    ∃ i:Fin M,x∈gridCell h i:=by
  let y:ℝ:=(x+1)/h
  let k:ℤ:=⌈y⌉-1
  have hy:0<y:=div_pos (by linarith) hh
  have H1:=Int.le_ceil y
  have H2:=Int.ceil_lt_add_one y
  have hk:0≤k:=by
    have H:0<(⌈y⌉:ℤ):=by exact_mod_cast hy.trans_le H1
    dsimp [k];omega
  have hY:y≤M:=by apply (div_le_iff₀ hh).mpr;linarith
  have hkM:k<(M:ℤ):=by
    have H:((k:ℝ))<(M:ℝ):=by unfold k;push_cast;linarith
    exact_mod_cast H
  let i:Fin M:=⟨k.toNat,(Int.toNat_lt (by omega)).mpr hkM⟩
  have hi:(i.val:ℝ)=(k:ℝ):=by exact_mod_cast Int.toNat_of_nonneg hk
  refine ⟨i,?_⟩
  unfold gridCell gridLeft gridRight
  constructor
  · rw [hi]
    have hK:(k:ℝ)<y:=by unfold k;push_cast;linarith
    have HH:=(lt_div_iff₀ hh).mp hK
    linarith
  · rw [hi]
    have hK:y≤(k:ℝ)+1:=by unfold k;push_cast;linarith
    have HH:=(div_le_iff₀ hh).mp hK
    linarith

lemma grid_symbol_value (h:ℝ) (i:ℕ) (ξ:Plane):
    gridSymbol h i ξ=if ξ 0∈gridCell h i then 1 else 0:=by simp [gridSymbol,horizontalInterval,gridCell]

lemma grid_sum_one {h:ℝ} (hh:0<h) {M:ℕ} {ξ:Plane} (hx:-1<ξ 0)
    (hM:ξ 0≤ -1+(M:ℝ)*h):
    ∑ i:Fin M,gridSymbol h i ξ=1:=by
  obtain ⟨i,hi⟩:=grid_exists hh hx hM
  calc
    _=gridSymbol h i ξ:=sum_eq_single i (by
      intro j hj hne
      rw [grid_symbol_value,if_neg]
      intro H
      have hne':j.val≠i.val:=fun h=>hne (Fin.ext h)
      exact Set.disjoint_left.mp (gridCell_disjoint hh hne') H hi) (by simp)
    _=1:=by rw [grid_symbol_value,if_pos hi]

lemma grid_refine_cell {h:ℝ} (hh:0<h) {D k:ℕ} (hD:0<D) {x:ℝ} (hx:x∈gridCell (h/(D:ℝ)) k):
    x∈gridCell h (k/D):=by
  have hDn:0<(D:ℝ):=by exact_mod_cast hD
  have H1:(k/D)*D≤k:=Nat.div_mul_le_self _ _
  have H2:k<(k/D+1)*D:=by have A:=Nat.mod_lt k hD;have B:=Nat.mod_add_div k D;rw [Nat.add_mul,one_mul,Nat.mul_comm (k/D) D];omega
  have H1':((k/D:ℕ):ℝ)*(D:ℝ)≤k:=by exact_mod_cast H1
  have H2':(k:ℝ)+1≤((k/D:ℕ):ℝ)*D+D:=by
    rw [Nat.add_mul,one_mul] at H2
    exact_mod_cast (show k+1≤k/D*D+D by omega)
  change gridLeft (h/(D:ℝ)) k<x∧x≤gridRight (h/(D:ℝ)) k at hx
  unfold gridCell at ⊢
  change gridLeft h (k/D)<x∧x≤gridRight h (k/D)
  unfold gridLeft gridRight at hx ⊢
  have HA:((k/D:ℕ):ℝ)*h≤(k:ℝ)*(h/(D:ℝ)):=by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hDn).mpr
    nlinarith [mul_le_mul_of_nonneg_right H1' hh.le]
  have HB:((k:ℝ)+1)*(h/(D:ℝ))≤(((k/D:ℕ):ℝ)+1)*h:=by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hDn).mpr
    exact (mul_le_mul_of_nonneg_right H2' hh.le).trans_eq (by ring)
  constructor <;> linarith [hx.1,hx.2]

end
end R210.Actual

end

/-! ## R210.ActualBlockPairSum -/

@[expose] public section
namespace R210.Actual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def blockMass {ι κ:Type*} [Fintype ι] [DecidableEq κ] (q:ι→κ) (a:ι→ℝ) (k:κ):ℝ:=
  ∑ j∈univ.filter (fun j=>q j=k),a j

/-- Elementary but actual finite pair regrouping, after geometric separation
has supplied the bounded number of neighboring blocks. -/
theorem finite_block_pair_sum {ι κ:Type*} [Fintype ι] [Fintype κ]
    (q:ι→κ) (a:ι→ℝ) (ha:∀ j,0≤a j) (near:κ→κ→Prop) [DecidableRel near]
    (hSym:∀ k l,near k l↔near l k) {B:ℝ}
    (hB:∀ k,((univ.filter (near k)).card:ℝ)≤B):
    (∑ ij:ι×ι,if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0)≤
      B*∑ k,blockMass q a k^2:=by
  let A:=blockMass q a
  have hA:∀ k,0≤A k:=fun k=>sum_nonneg fun j _=>ha j
  have hE:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.1*A kl.2 else 0) =
      (∑ ij:ι×ι,if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0):=by
    let r:ι×ι→κ×κ:=fun ij=>(q ij.1,q ij.2)
    rw [←sum_fiberwise (g:=r) (s:=univ) (f:=fun ij:ι×ι=>if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0)]
    apply sum_congr rfl
    intro kl hkl
    have HF:univ.filter (fun ij:ι×ι=>r ij=kl)=(univ.filter (fun i=>q i=kl.1))×ˢ(univ.filter (fun j=>q j=kl.2)):=by
      ext ij;cases kl;simp [r,Prod.mk.injEq]
    rw [HF]
    by_cases H:near kl.1 kl.2
    · rw [if_pos H]
      unfold A blockMass
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_pos H]
    · rw [if_neg H]
      symm
      apply sum_eq_zero
      intro ij hij
      obtain ⟨hi,hj⟩:=mem_product.mp hij
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_neg H]
  rw [←hE]
  have Hquad:∀ k l,A k*A l≤(A k^2+A l^2)/2:=by intro k l;nlinarith [sq_nonneg (A k-A l)]
  have HE:(∑ kl:κ×κ,if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0)=
      ∑ k,(A k)^2*((univ.filter (near k)).card:ℝ):=by
    simp_rw [show ∀ kl:κ×κ, (if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0)=
      ((if near kl.1 kl.2 then A kl.1^2 else 0)+(if near kl.1 kl.2 then A kl.2^2 else 0))/2 by intro kl;split_ifs <;> ring,←sum_div,sum_add_distrib]
    have H1:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.1^2 else 0)=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl;intro k hk
      change (∑ l,if near k l then A k^2 else 0)=_
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have H2:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.2^2 else 0)=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl;intro l hl
      change (∑ k,if near k l then A l^2 else 0)=_
      simp_rw [hSym _ l]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rw [H1,H2];ring
  calc
    _≤∑ kl:κ×κ,if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0:=by
      apply sum_le_sum;intro kl hkl;split_ifs;exact Hquad _ _;rfl
    _=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=HE
    _≤_:=by rw [mul_sum];apply sum_le_sum;intro k hk;exact (mul_le_mul_of_nonneg_left (hB k) (sq_nonneg _)).trans_eq (mul_comm _ _)

end
end R210.Actual

end

/-! ## R210.ActualPairExpansion -/

@[expose] public section
namespace R210.Actual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Expand a product into disjoint coarse-pair classes and refine each
class by its own actual fine frequency partition. The identity uses no
orthogonality assumption and preserves complex signs exactly. -/
theorem partitioned_pair_expansion {I K M:Type*} [Fintype I] [Fintype K] [Fintype M]
    (q:M→I→K) (classify:K→K→M) (coarse:K→ℂ) (fine:M→I→ℂ)
    (hRef:∀ m k,(∑ i∈univ.filter (fun i=>q m i=k),fine m i)=coarse k):
    (∑ m,∑ ij:I×I,if classify (q m ij.1) (q m ij.2)=m then
        fine m ij.1*fine m ij.2 else 0)=(∑ k,coarse k)^2:=by
  have H:∀ m,(∑ ij:I×I,if classify (q m ij.1) (q m ij.2)=m then
        fine m ij.1*fine m ij.2 else 0)=
      ∑ kl:K×K,if classify kl.1 kl.2=m then coarse kl.1*coarse kl.2 else 0:=by
    intro m
    let r:I×I→K×K:=fun ij=>(q m ij.1,q m ij.2)
    rw [←sum_fiberwise (g:=r) (s:=univ) (f:=fun ij:I×I=>if classify (q m ij.1) (q m ij.2)=m then fine m ij.1*fine m ij.2 else 0)]
    apply sum_congr rfl
    intro kl hkl
    have HF:univ.filter (fun ij:I×I=>r ij=kl)=
        (univ.filter (fun i=>q m i=kl.1))×ˢ(univ.filter (fun j=>q m j=kl.2)):=by
      ext ij;cases kl;simp [r,Prod.mk.injEq]
    rw [HF]
    by_cases HC:classify kl.1 kl.2=m
    · rw [if_pos HC,←hRef m,←hRef m,sum_product,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_pos HC]
    · rw [if_neg HC]
      apply sum_eq_zero
      intro ij hij
      obtain ⟨hi,hj⟩:=mem_product.mp hij
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_neg HC]
  simp_rw [H]
  rw [sum_comm]
  have H1:∀ kl:K×K,(∑ m,if classify kl.1 kl.2=m then coarse kl.1*coarse kl.2 else 0)=coarse kl.1*coarse kl.2:=by
    intro kl
    simp [eq_comm]
  simp_rw [H1]
  rw [Fintype.sum_prod_type,pow_two,sum_mul]
  simp_rw [mul_sum]

end
end R210.Actual

end
