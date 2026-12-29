module
public import R532.ActualLorentzContinuous

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

theorem actualQuantile_of_weak {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:X→ℂ}
    {v K:ℝ}(hv:0<v)(hK:0≤K)(hF:∀t>0,μ {x|t≤‖f x‖}≠⊤)
    (hW:∀t>0,t*(μ {x|t≤‖f x‖}).toReal^v≤K){m:ℝ}(hm:0<m):
    actualQuantile μ f m*m^v≤K:=by
  have hM:0<m^v:=Real.rpow_pos_of_pos hm _
  -- Show the defining infimum is below the weak threshold by testing any
  -- strictly larger threshold.
  have hQ:actualQuantile μ f m≤K/m^v:=by
    by_contra hN
    obtain ⟨t,ht,ht'⟩:=exists_between (lt_of_not_ge hN)
    have ht0:0<t:=(div_nonneg hK hM.le).trans_lt ht
    have hMass:(μ {x|t≤‖f x‖}).toReal≤m:=by
      by_contra hM'
      have hP:=Real.rpow_lt_rpow hm.le (lt_of_not_ge hM') hv
      have H:=hW t ht0
      have H':K<t*m^v:=(div_lt_iff₀ hM).mp ht
      exact not_lt_of_ge H ((mul_lt_mul_of_pos_left hP ht0).trans' H')
    have hTail:actualTail μ f t≤ENNReal.ofReal m:=by
      refine (measure_mono (show {x|t<‖f x‖}⊆{x|t≤‖f x‖} from fun x hx=>show t≤‖f x‖ from (show t<‖f x‖ from hx).le)).trans ?_
      rw [←ENNReal.ofReal_toReal (hF t ht0)]
      exact ENNReal.ofReal_le_ofReal hMass
    exact not_lt_of_ge (actualQuantile_le ht0.le hTail) ht'
  exact (le_div_iff₀ hM).mp hQ

namespace ActualTimeFamily

theorem actual_weak_quantile (F:ActualTimeFamily)(hpq:F.v⁻¹<F.p)
    {a:ℝ}(hpa:F.p.HolderConjugate a)(I:Finset ℕ)(g:ℕ→ActualL2)
    (hg:∀j∈I,MemLp (g j:ℝ→ℂ) (ENNReal.ofReal a) volume)
    (hv:1-F.v=actualCrossingOutputInv a)(k:ℤ):
    actualLorentzOutWeight a k*ENNReal.ofReal
      (actualQuantile volume (F.finiteOutput I g:ℝ→ℂ) (actualLorentzRank k))≤
      ENNReal.ofReal (F.adjointSumConstant^F.p⁻¹*
        (∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹):=by
  have hv0:0<1-F.v:=by
    rw [hv,actualCrossingOutputInv]
    have hA:=(Real.holderConjugate_iff.mp hpa.symm).1
    have H:1/a<1:=(div_lt_one hpa.symm.pos).2 hA
    linarith
  let K:=F.adjointSumConstant^F.p⁻¹*(∑j∈I,(eLpNorm' (g j:ℝ→ℂ) a volume).toReal^a)^a⁻¹
  have hK:0≤K:=mul_nonneg (Real.rpow_nonneg F.adjointSumConstant_nonneg _) (Real.rpow_nonneg
    (Finset.sum_nonneg fun j _=>Real.rpow_nonneg ENNReal.toReal_nonneg _) _)
  have H:=actualQuantile_of_weak hv0 hK (fun t ht=>actualL2_superlevel_finite _ ht)
    (fun t ht=>F.actual_weak_output hpq hpa I g hg (by linarith) ht) (actualLorentzRank_pos k)
  unfold actualCrossingOutputInv at hv
  rw [actualLorentzOutWeight_eq,←hv,←ENNReal.ofReal_mul (Real.rpow_nonneg (actualLorentzRank_pos k).le _)]
  exact ENNReal.ofReal_le_ofReal (by rwa [mul_comm])

end ActualTimeFamily
end
end R532
