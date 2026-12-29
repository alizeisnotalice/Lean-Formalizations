module
public import R532.ActualAnnularScaledRetain
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532.AnnularGraph
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical Topology
noncomputable section
variable {E F:Set ℝ}

def restrictGraph (G:AnnularGraph E)(h:F⊆E):AnnularGraph F where
  X:=G.X; T:=G.T; a:=G.a; b:=G.b; W:=G.W; R:=G.R
  hX:=G.hX;hT:=G.hT;hW:=G.hW;ha:=G.ha;hb:=G.hb;hR:=G.hR
  hTime:=fun x hx=>G.hTime x (h hx)
  hGraph:=fun x hx=>G.hGraph x (h hx)

theorem restrictGraph_compatible (G:AnnularGraph E)(h:F⊆E)(φ:ℝ→ℝ)
    (hc:G.phaseCompatible φ):(G.restrictGraph h).phaseCompatible φ:=hc

theorem spatial_mass_bound (G:AnnularGraph E)(X C:ℝ)(hC:1≤C)(hX:∀u∈E,|G.X u-X|≤C*G.R):
    volume E≤ENNReal.ofReal (4*G.W*C*G.R):=by
  have hCR:0≤C*G.R:=mul_nonneg (by linarith) (by linarith[G.hR])
  have HS:E⊆{w:ℝ|w∈E∧|G.X w-X|≤(2*C*G.R)/2∧|G.T w-0|≤(2*C*G.R)/2}:=by
    intro u hu
    have h:=G.hTime u hu
    have hR:0≤G.R:=by linarith[G.hR]
    exact ⟨hu,by linarith[hX u hu],by rw[sub_zero];have H:=le_mul_of_one_le_left hR hC;linarith⟩
  exact (measure_mono HS).trans ((G.closedSquare_preimage_mass X 0 (2*C*G.R) (by nlinarith[hCR])).trans_eq (by congr 1;ring))

theorem cubicScale_eventual (β C:ℝ)(hβ:0<β)(hC:0<C):
    ∃M≥1,∀m≥M,∀R≥m/C,∀r>0,r≤(m^4)^(-β)→
      let h:=cubicScale m r
      0<h∧h≤1/8∧1≤R*h^2∧4*Real.sqrt m/C≤R*h^2:=by
  have hlim₁:Tendsto (fun m:ℝ=>m^(-4*β)) atTop (𝓝 0):=by
    convert tendsto_rpow_neg_atTop (show 0<4*β by positivity) using 1 <;> ring
  have hlim₂:Tendsto (fun m:ℝ=>m^(-1/4:ℝ)) atTop (𝓝 0):=by
    rw[show (-1/4:ℝ)= -(1/4) by ring];exact tendsto_rpow_neg_atTop (by norm_num:0<(1/4:ℝ))
  have h1:=hlim₁.eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  have h2:=hlim₂.eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  have hM:∀ᶠm:ℝ in atTop, max 1 ((C/4)^2)≤m:=eventually_ge_atTop _
  obtain ⟨M,hM⟩:=eventually_atTop.mp (h1.and (h2.and hM))
  refine ⟨max 1 M,le_max_left _ _,?_⟩
  intro m hm R hR r hr hrB
  have h0:=hM m ((le_max_right _ _).trans hm)
  have hm1:1≤m:=(le_max_left _ _).trans hm
  have hm0:0<m:=by linarith
  have hR0:0≤R:=(div_nonneg hm0.le hC.le).trans hR
  let h:=cubicScale m r
  have hpos:0<h:=by unfold h cubicScale;positivity
  have hp: (m^4)^(-β)=m^(-4*β):=by rw[←Real.rpow_natCast_mul hm0.le];norm_num <;> ring
  rw[hp] at hrB
  have hsmall:h≤1/8:=by
    unfold h cubicScale
    have H:max r (m^(-1/4:ℝ))≤1/16:=max_le (hrB.trans h0.1.le) h0.2.1.le
    linarith
  have hlow:2*m^(-1/4:ℝ)≤h:=by unfold h cubicScale;exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hcoef:h^2≥4*m^(-1/2:ℝ):=by
    have H:=pow_le_pow_left₀ (show 0≤2*m^(-1/4:ℝ) by positivity) hlow 2
    rw[mul_pow,←Real.rpow_mul_natCast hm0.le] at H
    norm_num at H ⊢
    exact H
  have hbound:4*Real.sqrt m/C≤R*h^2:=by
    calc
      _=(m/C)*(4*m^(-1/2:ℝ)):=by
        rw[Real.sqrt_eq_rpow,div_eq_mul_inv,div_eq_mul_inv]
        have H:m*m^(-1/2:ℝ)=m^(1/2:ℝ):=by
          calc
            _=m^(1:ℝ)*m^(-1/2:ℝ):=by rw[Real.rpow_one]
            _=m^(1+ -1/2:ℝ):=(Real.rpow_add hm0 _ _).symm
            _=_:=by norm_num
        rw[show (1*2⁻¹:ℝ)=1/2 by norm_num,←H];ring
      _≤R*h^2:=mul_le_mul hR hcoef (by positivity) hR0
  have hMin:(C/4)^2≤m:=(le_max_right _ _).trans h0.2.2
  have hS:C/4≤Real.sqrt m:=by
    rw[←Real.sqrt_sq (show 0≤C/4 by positivity)]
    exact Real.sqrt_le_sqrt hMin
  exact ⟨hpos,hsmall,(show 1≤4*Real.sqrt m/C from (le_div_iff₀ hC).mpr (by linarith)).trans hbound,hbound⟩

end
end R532.AnnularGraph
