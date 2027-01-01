module
public import Gap.Recovery.Section10.PhaseTransportAnnulusSplit
public import Gap.Angular.ShortDyadicPrimitive

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

theorem phase_dyadic_annulus_telescope {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    [CompleteSpace E](F:ℝ→E){h t:ℝ}(hh:0<h)(ht:0<t)
    (hI:∀a b,0<a→a≤b→IntervalIntegrable F volume a b)(m:ℕ):
    (∑q∈Finset.range m,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,F v)=
      ∫v in shortDyadicFraction h m*t..h*t,F v:=by
  induction m with
  | zero => simp [shortDyadicFraction]
  | succ m ihm =>
    rw [Finset.sum_range_succ,ihm,shortDyadicFraction_succ]
    let a:=shortDyadicFraction h m*t/2
    let b:=shortDyadicFraction h m*t
    let c:=h*t
    have ha:0<a:=half_pos (mul_pos (shortDyadicFraction_pos hh m) ht)
    have hab:a≤b:=by unfold a b;linarith only [mul_pos (shortDyadicFraction_pos hh m) ht]
    have hbc:b≤c:=mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le
    change (∫v in b..c,F v)+(∫v in a..b,F v)=∫v in shortDyadicFraction h m/2*t..c,F v
    rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hI a b ha hab) (hI b c (ha.trans_le hab) hbc)]
    congr 1
    unfold a
    ring

theorem phase_weak_dyadic_killing_split (hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}
    (pair:SmoothPair ρ A)(p:RoundDensityBounds ρ){g:Amb n→ℝ}{dg:Amb n→Amb n}
    (hg:VolumeHOne g dg){h t:ℝ}(hh:0<h)(ht:0<t)(m:ℕ)(x:Amb n):
    sphereBivector n x (gradS (fun y=>∫v in shortDyadicFraction h m*t..h*t,
      heatApply (kernel n) v (fun z=>ρ z*g z) y) x)=
      (∫v in shortDyadicFraction h m*t..h*t,fixedSpaceHeat n v
        (killingCurrent (weakChargeCurrent ρ A dg)) x)+
      (∑q∈Finset.range m,∫v in shortDyadicFraction h q*t/2..shortDyadicFraction h q*t,
        normalScoreVector n (weighted ρ) A g v x):=by
  have ha:0<shortDyadicFraction h m*t:=mul_pos (shortDyadicFraction_pos hh m) ht
  have hal:shortDyadicFraction h m*t≤h*t:=mul_le_mul_of_nonneg_right (shortDyadicFraction_le hh m) ht.le
  rw [phase_dyadic_annulus_telescope _ hh ht (fun a b ha hab=>
    (phase_weak_killing_annulus_split hn pair p hg ha hab x).2)]
  exact (phase_weak_killing_annulus_split hn pair p hg ha hal x).1
end YauGap.Recovery
