module
public import R587.ActualTraceMapStrip
@[expose] public section
noncomputable section
namespace R587
open Set Filter
open scoped CStarAlgebra ComplexOrder Topology
open NormedSpace

variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

theorem regularized_trace_map_pair (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΦ:∀X:A,‖Φ X‖≤‖X‖)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))
    (X:A)(Y:B){ε p q:ℝ}(hε:0<ε)(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1):
    ‖ρ.complexTrace (Φ X*star Y)‖≤
      (freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)*
      (freeMoment ρ.realTrace (regularizedSquare Y ε) (q/2))^(1/q):=by
  let D:=regularizedSquare X ε
  let E:=regularizedSquare Y ε
  let L:A:=(p/2:ℝ)•CFC.log D
  let M:B:=(q/2:ℝ)•CFC.log E
  let U:=regularizedContraction X ε
  let V:=regularizedContraction Y ε
  let P:=regularizedRightFactor X ε
  let Q:=regularizedRightFactor Y ε
  have hL:IsSelfAdjoint L:=by
    change star ((p/2:ℝ)•CFC.log D)=_
    rw [star_smul,star_trivial,show star (CFC.log D)=CFC.log D from IsSelfAdjoint.log]
  have hM:IsSelfAdjoint M:=by
    change star ((q/2:ℝ)•CFC.log E)=_
    rw [star_smul,star_trivial,show star (CFC.log E)=CFC.log E from IsSelfAdjoint.log]
  have hU:‖U‖≤1:=regularizedContraction_norm X hε
  have hV:‖star V‖≤1:=by rw [norm_star];exact regularizedContraction_norm Y hε
  have ht:1/p∈Icc 0 1:=⟨by positivity,(one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) hp.le).trans (by norm_num)⟩
  have H:=tracial_map_strip τ ρ Φ Ψ hΦ hΨ hAdj hL hM hU hV ht
  have hD:=regularizedSquare_strict X hε
  have hE:=regularizedSquare_strict Y hε
  have heL:exp L=strictTracePower D (p/2):=strictTracePower_exp_log hD _
  have heM:exp M=strictTracePower E (q/2):=strictTracePower_exp_log hE _
  have heP:exp (((1/p:ℝ):ℂ)•L)=P:=by
    change exp ((1/p:ℝ)•L)=P
    dsimp [L,P,regularizedRightFactor]
    rw [smul_smul,show (1/p:ℝ)*(p/2)=1/2 by field_simp,strictTracePower_exp_log hD]
  have heQ:exp (((1-1/p:ℝ):ℂ)•M)=Q:=by
    change exp ((1-1/p:ℝ)•M)=Q
    dsimp [M,Q,regularizedRightFactor]
    rw [smul_smul,show (1-1/p:ℝ)*(q/2)=1/2 by
      have hh:1-1/p=1/q:=by linarith
      rw [hh];field_simp,strictTracePower_exp_log hE]
  unfold traceMapStrip at H
  have heSub:(1-((1/p:ℝ):ℂ))=((1-1/p:ℝ):ℂ):=by push_cast;rfl
  rw [heSub,heP,heQ,heL,heM,show (1-1/p:ℝ)=1/q by linarith] at H
  have hX:U*P=X:=regularized_factorization X hε
  have hY:Q*star V=star Y:=by
    rw [←regularized_factorization Y hε,star_mul,show star Q=Q from regularizedRightFactor_self Y hε]
  rw [mul_assoc,hX,hY,mul_comm] at H
  exact H

theorem tracial_map_pair (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΦ:∀X:A,‖Φ X‖≤‖X‖)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))
    (X:A)(Y:B){p q:ℝ}(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1):
    ‖ρ.complexTrace (Φ X*star Y)‖≤freeTracialNorm τ.realTrace X p*freeTracialNorm ρ.realTrace Y q:=by
  have hp₀:0<p:=by linarith
  have hq₀:0<q:=by linarith
  have hL:=freeMoment_shift_tendsto τ (star X*X) (star_mul_self_nonneg _) (a:=p/2) (by positivity)
  have hR:=freeMoment_shift_tendsto ρ (star Y*Y) (star_mul_self_nonneg _) (a:=q/2) (by positivity)
  have hL':Tendsto (fun ε:ℝ=>(freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm τ.realTrace X p)):=
    (Real.continuous_rpow_const (by positivity:0≤1/p)).tendsto _ |>.comp hL
  have hR':Tendsto (fun ε:ℝ=>(freeMoment ρ.realTrace (regularizedSquare Y ε) (q/2))^(1/q)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm ρ.realTrace Y q)):=
    (Real.continuous_rpow_const (by positivity:0≤1/q)).tendsto _ |>.comp hR
  apply ge_of_tendsto (hL'.mul hR')
  exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
    (fun ε hε=>regularized_trace_map_pair τ ρ Φ Ψ hΦ hΨ hAdj X Y hε hp hq hpq)

theorem actual_tracial_map_contraction (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (Φ:A→L[ℂ]B)(Ψ:B→L[ℂ]A)(hΦ:∀X:A,‖Φ X‖≤‖X‖)(hΨ:∀Y:B,‖Ψ Y‖≤‖Y‖)
    (hAdj:∀X Y,ρ.complexTrace (Φ X*Y)=τ.complexTrace (X*Ψ Y))
    (X:A){p:ℝ}(hp:1<p):
    freeTracialNorm ρ.realTrace (Φ X) p≤freeTracialNorm τ.realTrace X p:=by
  let q:=p/(p-1)
  have hq:1<q:=(lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hpq:1/p+1/q=1:=by dsimp [q]; field_simp [show p≠0 by linarith,show p-1≠0 by linarith];ring
  have hN:0≤freeTracialNorm τ.realTrace X p:=Real.rpow_nonneg (freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)) _
  apply actual_tracial_norm_dual ρ (Φ X) hp hq hpq hN
  intro Y
  have H:=tracial_map_pair τ ρ Φ Ψ hΦ hΨ hAdj X Y hp hq hpq
  have he:star (ρ.complexTrace (Φ X*star Y))=ρ.complexTrace (star (Φ X)*Y):=by
    rw [←ρ.star_eq,star_mul,star_star,ρ.tracial]
  rw [←he]
  exact (Complex.re_le_norm _).trans (by rwa [norm_star])

end R587
