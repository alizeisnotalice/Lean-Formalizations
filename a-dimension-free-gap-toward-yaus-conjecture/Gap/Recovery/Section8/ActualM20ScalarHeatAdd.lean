module
public import Gap.Recovery.Section8.ActualM20WeakPrimitiveValue
public import Gap.Core.Rough.Physical
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint Transport Comparison Heat Rough Moving Selection
open scoped ENNReal Topology
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}
set_option maxHeartbeats 1000000 in
theorem actual_M20_round_heat_add (hn:0<n){l:ℝ}(hl:0<l){f g:Amb n→ℝ}(hf:MemLp f 2 (round n))(hg:MemLp g 2 (round n)):
    (fun x=>integrateHeat l (round n) (f+g) x)=ᵐ[round n]
      fun x=>integrateHeat l (round n) f x+integrateHeat l (round n) g x:=by
  let U:=roundH2Value (roundPrimitiveGraphMap hn hl.le (hf.toLp f))
  let V:=roundH2Value (roundPrimitiveGraphMap hn hl.le (hg.toLp g))
  have hLp:(hf.add hg).toLp (f+g)=hf.toLp f+hg.toLp g:=by
    apply Lp.ext
    filter_upwards [(hf.add hg).coeFn_toLp,hf.coeFn_toLp,hg.coeFn_toLp,Lp.coeFn_add (hf.toLp f) (hg.toLp g)] with x ha hb hc hd
    change ((hf.add hg).toLp (f+g)) x=(hf.toLp f+hg.toLp g) x
    rw [ha,hd];change f x+g x=(hf.toLp f) x+(hg.toLp g) x;rw [hb,hc]
  have h:=actual_M20_weak_primitive_value hn hl (hf.add hg)
  rw [hLp,map_add,map_add] at h
  filter_upwards [h,actual_M20_weak_primitive_value hn hl hf,actual_M20_weak_primitive_value hn hl hg,Lp.coeFn_add U V] with x hx hy hz hw
  change (U+V) x=integrateHeat l (round n) (f+g) x at hx
  rw [←hx,hw]
  exact congrArg₂ (·+·) hy hz
set_option maxHeartbeats 1300000 in
theorem actual_M20_weighted_heat_add (hn:0<n)(pair:SmoothPair ρ A){l:ℝ}(hl:0<l)
    {f g:Amb n→ℝ}(hf:MemLp (ρ*f) 2 (round n))(hg:MemLp (ρ*g) 2 (round n)):
    (fun x=>integrateHeat l (weighted ρ) (f+g) x)=ᵐ[round n]
      fun x=>integrateHeat l (weighted ρ) f x+integrateHeat l (weighted ρ) g x:=by
  have he (w:Amb n→ℝ)(x:Amb n):integrateHeat l (round n) (ρ*w) x=integrateHeat l (weighted ρ) w x:=by
    have h:=Rough.physical_at pair (fun _=>w) l 0 x
    rw [Real.exp_zero,mul_one] at h
    exact h
  have h:=actual_M20_round_heat_add hn hl hf hg
  have hE:(ρ*f+ρ*g)=ρ*(f+g):=by funext x; simp only [Pi.add_apply,Pi.mul_apply,mul_add]
  rw [hE] at h
  filter_upwards [h] with x hx
  rw [he (f+g) x,he f x,he g x] at hx
  exact hx
end YauGap.Recovery
