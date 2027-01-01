module
public import R587.ActualTraceNorming
@[expose] public section
noncomputable section
namespace R587
open Set Complex Filter
open scoped CStarAlgebra ComplexOrder Topology
open NormedSpace

variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

def traceMapStrip (τ:ComplexTracialState B)(Φ:A→L[ℂ]B)(U L:A)(M V:B)(z:ℂ):ℂ:=
  τ.complexTrace (Φ (U*exp (z•L))*exp ((1-z)•M)*V)

theorem traceMapStrip_diff (τ:ComplexTracialState B)(Φ:A→L[ℂ]B)(U L:A)(M V:B):
    Differentiable ℂ (traceMapStrip τ Φ U L M V):=by
  unfold traceMapStrip
  apply τ.complexTrace.differentiable.comp
  have hL:=differentiable_exp_smul_const ℂ L
  have hM: Differentiable ℂ (fun z:ℂ=>exp ((1-z)•M)):=
    (differentiable_exp_smul_const ℂ M).comp (by fun_prop : Differentiable ℂ (fun z:ℂ=>1-z))
  exact ((Φ.differentiable.comp (hL.const_mul U)).mul hM).mul_const V

theorem traceMapStrip_bdd (τ:ComplexTracialState B)(Φ:A→L[ℂ]B){U L:A}{M V:B}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M):
    BddAbove ((norm∘traceMapStrip τ Φ U L M V)''Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  let f:ℝ→ℝ:=fun t=>‖exp ((t:ℂ)•L)‖
  let g:ℝ→ℝ:=fun t=>‖exp ((t:ℂ)•M)‖
  have hf:Continuous f:=(differentiable_exp_smul_const ℂ L).continuous.comp Complex.continuous_ofReal |>.norm
  have hg:Continuous g:=(differentiable_exp_smul_const ℂ M).continuous.comp Complex.continuous_ofReal |>.norm
  obtain ⟨R,hR⟩:=((isCompact_Icc (a:=0) (b:=1)).image hf).bddAbove
  obtain ⟨S,hS⟩:=((isCompact_Icc (a:=0) (b:=1)).image hg).bddAbove
  have hR₀:0≤R:=(norm_nonneg _).trans (hR ⟨0,by simp,rfl⟩)
  have hS₀:0≤S:=(norm_nonneg _).trans (hS ⟨0,by simp,rfl⟩)
  refine ⟨‖τ.complexTrace‖*(‖Φ‖*(‖U‖*R)*S*‖V‖),?_⟩
  rintro r ⟨z,hz,rfl⟩
  have hz':z.re∈Icc (0:ℝ) 1:=hz
  have hz'':(1-z).re∈Icc (0:ℝ) 1:=by simp only [Complex.sub_re,Complex.one_re];exact ⟨by linarith [hz'.2],by linarith [hz'.1]⟩
  have hLR:‖exp (z•L)‖≤R:=(traceExp_re_norm_le hL z).trans (hR ⟨z.re,hz',rfl⟩)
  have hMS:‖exp ((1-z)•M)‖≤S:=(traceExp_re_norm_le hM (1-z)).trans (hS ⟨(1-z).re,hz'',rfl⟩)
  have hUR:‖U*exp (z•L)‖≤‖U‖*R:=(norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hLR (norm_nonneg _))
  have hΦ:‖Φ (U*exp (z•L))‖≤‖Φ‖*(‖U‖*R):=(Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hUR (norm_nonneg _))
  change ‖τ.complexTrace (Φ (U*exp (z•L))*exp ((1-z)•M)*V)‖≤_
  refine (τ.complexTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_mul_le _ _).trans (mul_le_mul hΦ hMS (norm_nonneg _) (by positivity))

theorem traceMapStrip_left (τ:ComplexTracialState B)(Φ:A→L[ℂ]B)
    (hΦ:∀X:A,‖Φ X‖≤‖X‖){U L:A}{M V:B}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hU:‖U‖≤1)(hV:‖V‖≤1)
    {z:ℂ}(hz:z.re=0):
    ‖traceMapStrip τ Φ U L M V z‖≤τ.realTrace (exp M):=by
  let l:=exp ((Complex.I*(z.im:ℂ))•L)
  let m:=exp ((Complex.I*((1-z).im:ℂ))•M)
  have hl:‖l‖≤1:=traceExp_imag_norm_le hL _
  have hm:‖m‖≤1:=traceExp_imag_norm_le hM _
  have he₁:exp (z•L)=l:=by rw [traceExp_split,hz,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  have he₂:exp ((1-z)•M)=exp M*m:=by rw [traceExp_split,Complex.sub_re,Complex.one_re,hz,sub_zero,Complex.ofReal_one,one_smul]
  have hp:‖Φ (U*l)‖≤1:=(hΦ _).trans ((norm_mul_le _ _).trans (mul_le_one₀ hU (norm_nonneg _) hl))
  have hC:‖m*V*Φ (U*l)‖≤1:=(norm_mul_le _ _).trans
    (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ hm (norm_nonneg _) hV)) (norm_nonneg _) hp)
  unfold traceMapStrip
  rw [he₁,he₂]
  rw [show Φ (U*l)*(exp M*m)*V=Φ (U*l)*(exp M*(m*V)) by noncomm_ring,τ.tracial]
  rw [show exp M*(m*V)*Φ (U*l)=exp M*(m*V*Φ (U*l)) by noncomm_ring]
  exact (tracialTrace_pos_mul_bound τ hM.exp_nonneg _).trans
    (by simpa using mul_le_mul_of_nonneg_left hC (τ.realTrace.nonneg hM.exp_nonneg))

theorem traceMapStrip_right (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))
    {U L:A}{M V:B}(hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hU:‖U‖≤1)(hV:‖V‖≤1)
    {z:ℂ}(hz:z.re=1):
    ‖traceMapStrip ρ Φ U L M V z‖≤τ.realTrace (exp L):=by
  let l:=exp ((Complex.I*(z.im:ℂ))•L)
  let m:=exp ((Complex.I*((1-z).im:ℂ))•M)
  have hl:‖l‖≤1:=traceExp_imag_norm_le hL _
  have hm:‖m‖≤1:=traceExp_imag_norm_le hM _
  have he₁:exp (z•L)=exp L*l:=by rw [traceExp_split,hz,Complex.ofReal_one,one_smul]
  have he₂:exp ((1-z)•M)=m:=by rw [traceExp_split,Complex.sub_re,Complex.one_re,hz,sub_self,Complex.ofReal_zero,zero_smul,NormedSpace.exp_zero,one_mul]
  have hp:‖Ψ (m*V)‖≤1:=(hΨ _).trans ((norm_mul_le _ _).trans (mul_le_one₀ hm (norm_nonneg _) hV))
  have hC:‖l*Ψ (m*V)*U‖≤1:=(norm_mul_le _ _).trans
    (mul_le_one₀ ((norm_mul_le _ _).trans (mul_le_one₀ hl (norm_nonneg _) hp)) (norm_nonneg _) hU)
  unfold traceMapStrip
  rw [he₁,he₂,mul_assoc,hAdj]
  rw [show U*(exp L*l)*Ψ (m*V)=U*(exp L*(l*Ψ (m*V))) by noncomm_ring,τ.tracial]
  rw [show exp L*(l*Ψ (m*V))*U=exp L*(l*Ψ (m*V)*U) by noncomm_ring]
  exact (tracialTrace_pos_mul_bound τ hL.exp_nonneg _).trans
    (by simpa using mul_le_mul_of_nonneg_left hC (τ.realTrace.nonneg hL.exp_nonneg))

theorem tracial_map_strip (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΦ:∀X:A,‖Φ X‖≤‖X‖)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))
    {U L:A}{M V:B}(hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(hU:‖U‖≤1)(hV:‖V‖≤1)
    {t:ℝ}(ht:t∈Icc 0 1):
    ‖traceMapStrip ρ Φ U L M V (t:ℂ)‖≤
      (ρ.realTrace (exp M))^(1-t)*(τ.realTrace (exp L))^t:=by
  have H:=Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=traceMapStrip ρ Φ U L M V) (z:=(t:ℂ)) (l:=0) (u:=1) (by norm_num)
    (show (t:ℂ)∈Complex.HadamardThreeLines.verticalClosedStrip 0 1 from by simpa [Complex.HadamardThreeLines.verticalClosedStrip] using ht)
    (traceMapStrip_diff ρ Φ U L M V).diffContOnCl
    (traceMapStrip_bdd ρ Φ hL hM)
    (fun z hz=>traceMapStrip_left ρ Φ hΦ hL hM hU hV hz)
    (fun z hz=>traceMapStrip_right τ ρ Φ Ψ hΨ hAdj hL hM hU hV hz)
  simpa using H

end R587
