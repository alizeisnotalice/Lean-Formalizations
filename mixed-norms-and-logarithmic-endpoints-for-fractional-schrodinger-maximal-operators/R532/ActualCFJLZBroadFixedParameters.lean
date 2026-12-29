module
public import R532.ActualCFJLZRecordProducer

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

structure BroadFixedParameters (D₀:ℝ) where
  m:ℕ
  hm:0<m
  δ:ℝ
  hδ:δ=D₀/100
  η25:ℝ
  hη25:0<η25
  η25_small:η25<1/4
  η25_dim:η25≤(3/(2*(m:ℝ)))/3
  τ:ℝ
  hτ:0<τ
  τ_small:τ≤1
  τ_η:τ<η25^3
  ζ:ℝ
  hζ:ζ=τ/200
  ζ_pos:0<ζ
  ζ_small:ζ≤1/2
  ω:ℝ
  hω:ω=τ/200
  ω_pos:0<ω
  hGain:2*ω+ζ+2*η25+3*τ/2<δ
  step_small:3/(2*(m:ℝ))<δ/10
  b₀:ℝ
  hb₀:b₀=(ζ/10)^m
  b₀_pos:0<b₀
  b₀_small:b₀≤1
  c₀:ℝ
  hc₀:c₀=cfjlzC0 b₀ τ
  c₀_pos:0<c₀
  c₀_small:4*c₀<D₀/10
  lowdim_gap:3*c₀<b₀*D₀/3
  e:ℝ
  he:e=cfjlzE b₀ τ
  e_pos:0<e
  e_small:e≤1
  v:ℝ
  hv:0<v
  v_small:v<e/100
  end_margin:v/10+δ+c₀<D₀

theorem exists_BroadFixedParameters {D₀:ℝ}(hD₀:0<D₀)(hD₀':D₀<1/10):
    Nonempty (BroadFixedParameters D₀):=by
  let δ:=D₀/100
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨m,hm⟩:=exists_nat_gt (15/δ)
  have hm0:0<(m:ℝ):=(by positivity:0<15/δ).trans hm
  have hm':0<m:=by exact_mod_cast hm0
  let s:=3/(2*(m:ℝ))
  have hs:0<s:=by unfold s;positivity
  have hs':s<δ/10:=by
    unfold s
    apply (div_lt_iff₀ (by positivity :0<2*(m:ℝ))).mpr
    have H:15<δ*m:=by simpa [mul_comm] using (div_lt_iff₀ hδ).mp hm
    nlinarith
  let η:=min (s/100) (δ/100)
  have hη:0<η:=lt_min (by positivity) (by positivity)
  have hηs:η≤s/100:=min_le_left _ _
  have hηδ:η≤δ/100:=min_le_right _ _
  let τ:=min (η^3/100) (δ/100)
  have hτ:0<τ:=lt_min (by positivity) (by positivity)
  have hτη:τ≤η^3/100:=min_le_left _ _
  have hτδ:τ≤δ/100:=min_le_right _ _
  have hτ1:τ≤1:=by unfold δ at hτδ;linarith
  have hτη':τ<η^3:=by nlinarith [pow_pos hη 3]
  let ζ:=τ/200
  have hζ:0<ζ:=by unfold ζ;positivity
  have hζs:ζ≤1/2:=by unfold ζ;linarith
  let ω:=τ/200
  let b₀:ℝ:=(ζ/10)^m
  have hb₀:0<b₀:=by unfold b₀;positivity
  have hb₀':b₀≤1:=pow_le_one₀ (by positivity) (by linarith)
  let c₀:=cfjlzC0 b₀ τ
  have hc₀:0<c₀:=by unfold c₀ cfjlzC0;positivity
  let e:=cfjlzE b₀ τ
  have he:0<e:=by unfold e cfjlzE cfjlzC0;positivity
  have hMul:b₀*τ≤τ:=mul_le_of_le_one_left hτ.le hb₀'
  have hMul':b₀*τ≤1:=hMul.trans hτ1
  have he1:e≤1:=by unfold e cfjlzE cfjlzC0;linarith
  let v:=e/200
  have hv:0<v:=by unfold v;positivity
  refine ⟨{
    m:=m,hm:=hm',δ:=δ,hδ:=rfl,η25:=η,hη25:=hη,
    η25_small:=by unfold δ at hηδ;linarith,η25_dim:=by linarith,
    τ:=τ,hτ:=hτ,τ_small:=hτ1,τ_η:=hτη',ζ:=ζ,hζ:=rfl,ζ_pos:=hζ,ζ_small:=hζs,
    ω:=ω,hω:=rfl,ω_pos:=by unfold ω;positivity,
    hGain:=by unfold ω ζ;linarith,
    step_small:=hs',b₀:=b₀,hb₀:=rfl,b₀_pos:=hb₀,b₀_small:=hb₀',
    c₀:=c₀,hc₀:=rfl,c₀_pos:=hc₀,
    c₀_small:=by unfold c₀ cfjlzC0;unfold δ at hτδ;linarith,
    lowdim_gap:=by unfold c₀ cfjlzC0;unfold δ at hτδ; nlinarith only [mul_le_mul_of_nonneg_left hτδ hb₀.le,mul_pos hb₀ hD₀],
    e:=e,he:=rfl,e_pos:=he,e_small:=he1,v:=v,hv:=hv,v_small:=by unfold v;linarith,
    end_margin:=by unfold v e c₀ cfjlzE cfjlzC0 δ;unfold δ at hτδ;linarith
  }⟩

end R532.CFJLZSelection
