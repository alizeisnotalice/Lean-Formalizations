module
public import R532.ActualWWGlobalCGamma

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact lower gamma from a single full uniform original horizontal
parent; the true K fine leaves lie within its R-interval. -/
theorem wwGlobal_reference_gamma_lower (n m K:ℕ){β Γ:ℝ}
    (hΓ:0≤Γ)(F U:Finset TubeLabel)(hF:F⊆U)(hF0:F.Nonempty)
    (hUniform:∀i∈wwGlobalParentSlopes m F,(F.filter (fun T=>(coarseLabel m T).1=i)).card=K)
    (hAbs:∀a r:ℝ,delta (n+m)≤r→((U.filter (fun T=>|gridX (delta (n+m)) T-a|≤r)).card:ℝ)≤Γ*(r/delta (n+m))^β):
    1≤Γ∧(K:ℝ)*(delta (n+m)/delta n)^β≤Γ:=by
  let d:=delta (n+m)
  let R:=delta n
  have hd:0<d:=delta_pos _
  have hR:0<R:=delta_pos _
  obtain ⟨T,hT⟩:=hF0
  have hOne:1≤Γ:=by
    have H:=hAbs (gridX d T) d le_rfl
    rw [div_self hd.ne',Real.one_rpow,mul_one] at H
    have H':T∈U.filter (fun S=>|gridX d S-gridX d T|≤d):=Finset.mem_filter.mpr ⟨hF hT,by simp [hd.le]⟩
    exact (by exact_mod_cast (Finset.card_pos.mpr ⟨T,H'⟩) : (1:ℝ)≤_).trans H
  let i:=(coarseLabel m T).1
  have hi:i∈wwGlobalParentSlopes m F:=Finset.mem_image_of_mem _ hT
  let V:=F.filter (fun T=>(coarseLabel m T).1=i)
  have hVc:V.card=K:=hUniform i hi
  have hV:V⊆U.filter (fun T=>|gridX d T-R*(i:ℝ)|≤R):=by
    intro S hS
    obtain ⟨hSF,hSi⟩:=Finset.mem_filter.mp hS
    have H:=offsets_general n m S
    have H':gridX R (coarseLabel m S)=R*(i:ℝ):=by unfold gridX;rw [hSi]
    rw [H'] at H
    exact Finset.mem_filter.mpr ⟨hF hSF,by rw [abs_of_nonneg H.1];exact H.2.1.le⟩
  have hKbound:(K:ℝ)≤Γ*(R/d)^β:=by
    rw [←hVc]
    exact (by exact_mod_cast Finset.card_le_card hV : (V.card:ℝ)≤_).trans (hAbs (R*(i:ℝ)) R (delta_add_le_left _ _))
  refine ⟨hOne,?_⟩
  have hP:0<(R/d)^β:=Real.rpow_pos_of_pos (div_pos hR hd) _
  have hInv:(d/R)^β=1/(R/d)^β:=by
    rw [Real.div_rpow hd.le hR.le,Real.div_rpow hR.le hd.le]
    field_simp [(Real.rpow_pos_of_pos hd β).ne',(Real.rpow_pos_of_pos hR β).ne']
  rw [hInv,mul_one_div]
  exact (div_le_iff₀ hP).mpr hKbound

/-- Actual high-dimensional local occupancy transfers to the physical
C density: a genuine lower b*d₁ is enough. The local suffix ratio
x=d/D is at least the fine-to-R ratio α. -/
theorem wwGlobal_caseC_density_lower {x α ε loss c K d₁ H:ℝ}
    (hα:0<α)(hαx:α≤x)(hε:0≤ε)(hc:0≤c)(hK:0≤K)(hd₁:0<d₁)
    (hMass:c*α^loss*x^(-1+ε)*K≤H*d₁):
    c*α^(loss+ε)*(K*x/d₁)*x^(-2:ℝ)≤H:=by
  have hx:0<x:=hα.trans_le hαx
  have hPow:α^ε≤x^ε:=Real.rpow_le_rpow hα.le hαx hε
  have hE:c*α^(loss+ε)*(K*x/d₁)*x^(-2:ℝ)*d₁=
      c*α^loss*α^ε*x^(-1:ℝ)*K:=by
    rw [Real.rpow_add hα,Real.rpow_neg hx.le,Real.rpow_neg hx.le,Real.rpow_one,Real.rpow_two]
    field_simp [hx.ne',hd₁.ne'] <;> ring
  apply (le_of_mul_le_mul_right ?_ hd₁)
  rw [hE]
  calc
    _≤c*α^loss*x^ε*x^(-1:ℝ)*K:=by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (Real.rpow_nonneg hx.le _)) hK
    _=c*α^loss*x^(-1+ε)*K:=by rw [Real.rpow_add hx];ring
    _≤_:=hMass

/-- Case B power gain: the genuine geometric factor x^loss is
absorbed by the improvement in the induction scale when loss≤e. -/
theorem wwGlobal_caseB_gain {d D A g e loss b:ℝ}
    (hd:0<d)(hdD:d≤D)(hA:0<A)(hg:0≤g)(he:loss≤e):
    (g/A)*d^e*(A*(d/D)^(-b))≤D^e*(g*(d/D)^(loss-b)):=by
  have hD:0<D:=hd.trans_le hdD
  let x:=d/D
  have hx:0<x:=div_pos hd hD
  have hx1:x≤1:=(div_le_one hD).mpr hdD
  have hp:x^e≤x^loss:=Real.rpow_le_rpow_of_exponent_ge hx hx1 he
  have hE:d^e=D^e*x^e:=by
    rw [show d=D*x by dsimp [x];field_simp [hD.ne'],Real.mul_rpow hD.le hx.le]
  rw [hE,Real.rpow_sub hx]
  change g/A*(D^e*x^e)*(A*x^(-b))≤D^e*(g*(x^loss/x^b))
  rw [Real.rpow_neg hx.le]
  calc
    _=D^e*g*x^e/(x^b):=by field_simp [hA.ne',(Real.rpow_pos_of_pos hx b).ne'] <;> ring
    _≤D^e*g*x^loss/(x^b):=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (Real.rpow_nonneg hx.le _)
    _=_:=by ring

/-- Case C gain at a strictly coarser scale: x=d/D≤α^ν and
ν*e≥loss imply the gain survives the actual local density loss α^loss. -/
theorem wwGlobal_caseC_gain {d D α A density g e loss ν:ℝ}
    (hd:0<d)(hD:0<D)(hα:0<α)(hα1:α≤1)(hA:0<A)(hDensity:0≤density)(hg:0≤g)
    (he:0≤e)(hScale:d/D≤α^ν)(hBudget:loss≤ν*e):
    (g/A)*d^e*(A*density*(d/D)^(-2:ℝ))≤D^e*(g*α^loss*density*(d/D)^(-2:ℝ)):=by
  let x:=d/D
  have hx:0<x:=div_pos hd hD
  have hPow:x^e≤α^loss:=(Real.rpow_le_rpow hx.le hScale he).trans (by
    rw [←Real.rpow_mul hα.le]
    exact Real.rpow_le_rpow_of_exponent_ge hα hα1 hBudget)
  have hE:d^e=D^e*x^e:=by
    rw [show d=D*x by dsimp [x];field_simp [hD.ne'],Real.mul_rpow hD.le hx.le]
  rw [hE]
  change g/A*(D^e*x^e)*(A*density*x^(-2:ℝ))≤D^e*(g*α^loss*density*x^(-2:ℝ))
  calc
    _=(D^e*g*density*x^(-2:ℝ))*x^e:=by field_simp [hA.ne'] <;> ring
    _≤(D^e*g*density*x^(-2:ℝ))*α^loss:=mul_le_mul_of_nonneg_left hPow (by positivity)
    _=_:=by ring

end
end R532.OS29
