module
public import Gap.Recovery.Section8.M23SmallExcessLimit
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem M23_weighted_small_bound {ι:Type*}(I:Finset ι)(w q main d K:ι→ℝ≥0∞)(A D E:ℝ≥0∞)
    (h:∀i∈I,q i≤main i+A*(D*d i+E*K i)):
    (∑i∈I,w i*q i)≤(∑i∈I,w i*main i)+A*(D*(∑i∈I,w i*d i)+E*(∑i∈I,w i*K i)):=by
  classical
  calc
    _≤∑i∈I,w i*(main i+A*(D*d i+E*K i)):=Finset.sum_le_sum fun i hi=>mul_le_mul' le_rfl (h i hi)
    _=_:=by
      simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      congr 1 <;> (apply Finset.sum_congr rfl;intro i hi;ring)

theorem actual_M23_weighted_list_small_limit {ι:ℕ→Type*}(I:(k:ℕ)→Finset (ι k))
    (w q main d K:(k:ℕ)→ι k→ℝ≥0∞){C M:ℝ}{H A:ℝ≥0∞}{D:ℝ→ℝ}
    (hH:H≠⊤)(hA:A≠⊤)
    (hd:Tendsto (fun k=>∑i∈I k,w k i*d k i) atTop (𝓝 0))
    (hK:∀ᶠk in atTop,(∑i∈I k,w k i*K k i)≤H)
    (hB:∀L:ℝ,0≤L→∀ᶠk in atTop,∀i∈I k,q k i≤main k i+
      A*(ENNReal.ofReal (D L)*d k i+ENNReal.ofReal M*ENNReal.ofReal (Transport.transportConstant C*Real.exp (-(Comparison.rate*L^2)))*K k i)):
    Tendsto (fun k=>(∑i∈I k,w k i*q k i)-(∑i∈I k,w k i*main k i)) atTop (𝓝 0):=by
  apply actual_M23_small_excess_limit hH hA hd hK
  intro L hL
  filter_upwards [hB L hL] with k hk
  exact M23_weighted_small_bound (I k) (w k) (q k) (main k) (d k) (K k) A (ENNReal.ofReal (D L)) _ hk
end YauGap.Recovery
