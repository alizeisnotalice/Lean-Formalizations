module
public import R532.ShortInteriorNorm

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorTest_nonzero {A:ℝ}(hA:0<A)(s γ:ℝ):shortInteriorTest s γ A hA≠0:=by
  intro h
  have H:=shortInteriorTest_fourier hA s γ (A/(2*Real.pi))
  rw [h] at H
  simp only [FourierTransform.fourier_zero,SchwartzMap.zero_apply] at H
  have hx:2*Real.pi*(A/(2*Real.pi))=A:=by field_simp
  have hB:=shortInteriorBump_one hA (η:=A/(2*Real.pi)) (by rw [hx,abs_of_pos hA];constructor <;> linarith)
  rw [hB,hx,mul_one] at H
  have H':shortInteriorWeight s γ A=0:=by exact_mod_cast H.symm
  exact (shortInteriorWeight_pos s γ A).ne' H'

theorem shortInterior_lower_general {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀A≥1,∀t T:ℝ,0<t→t≤(1/4)*A^(-α)→t≤T→
      ∃f:GlideSchwartz, f≠0 ∧
      ENNReal.ofReal (c*t*A^α*A^(1/p-1/q-s)*(actualLogLevel 1 A)^(-γ)*
        ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤shortInteriorMaxNorm α T q f:=by
  let K:=‖(𝓕⁻ (shortInteriorBump 1 (by norm_num))).toLp (ENNReal.ofReal p)‖
  let b:ℝ:=4^(-|s|)*4^(-|γ|)*2^(-α)/(16*Real.pi)
  let c:=b*(1/4:ℝ)^(1/q)/(K+1)
  have hK:0≤K:=by unfold K; rw [SchwartzMap.norm_toLp]; exact ENNReal.toReal_nonneg
  have hb:0<b:=by unfold b; positivity
  have hc:0<c:=by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro A hA t T ht htA htT
  have hA0:0<A:=by linarith
  let f:=shortInteriorTest s γ A hA0
  refine ⟨f,shortInteriorTest_nonzero hA0 s γ,?_⟩
  let L:=b*t*A^α*A^(1-s)*(actualLogLevel 1 A)^(-γ)
  have hL:0≤L:=by unfold L;positivity [actualLogLevel_pos 1 A]
  have H:=shortInteriorMaxNorm_lower hq (a:=1/(8*A)) (by positivity) hL
    (show |t|≤T by rwa [abs_of_pos ht]) f (fun x hx=>shortInteriorTest_point_lower hα hα1 hA ht.le htA (abs_le.mpr hx) s γ)
  refine (ENNReal.ofReal_le_ofReal ?_).trans H
  have hN:‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖=A^(1-1/p)*K:=shortInteriorTest_norm hA0 hp s γ
  rw [hN]
  have hPow:A^(1/p-1/q-s)*A^(1-1/p)=A^(1-s)*A^(-1/q):=by
    rw [←Real.rpow_add hA0,←Real.rpow_add hA0]
    congr 1;ring
  have hR:(2*(1/(8*A)))^(1/q)=(1/4:ℝ)^(1/q)*A^(-1/q):=by
    rw [show 2*(1/(8*A))=(1/4:ℝ)/A by field_simp <;> ring,
      Real.div_rpow (by norm_num) hA0.le,show -1/q=-(1/q) by ring,Real.rpow_neg hA0.le,div_eq_mul_inv]
  rw [hR]
  unfold c L
  calc
    _=(b*(1/4:ℝ)^(1/q)*(K/(K+1)))*t*A^α*(A^(1/p-1/q-s)*A^(1-1/p))*(actualLogLevel 1 A)^(-γ):=by ring
    _≤(b*(1/4:ℝ)^(1/q))*t*A^α*(A^(1-s)*A^(-1/q))*(actualLogLevel 1 A)^(-γ):=by
      rw [hPow]
      have hRatio:K/(K+1)≤1:=(div_le_one (by linarith:0<K+1)).mpr (by linarith)
      have hC:0≤b*(1/4:ℝ)^(1/q):=by positivity
      have hM:b*(1/4:ℝ)^(1/q)*(K/(K+1))≤b*(1/4:ℝ)^(1/q):=
        (mul_le_mul_of_nonneg_left hRatio hC).trans_eq (mul_one _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hM ht.le) (by positivity)) (by positivity)) (by positivity [actualLogLevel_pos 1 A])
    _=_:=by ring

theorem shortInterior_lower_annular {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀A≥1,∃f:GlideSchwartz,f≠0 ∧ ENNReal.ofReal (c*A^(1/p-1/q-s)*(actualLogLevel 1 A)^(-γ)*
      ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤shortInteriorMaxNorm α (A^(-α)) q f:=by
  obtain ⟨c,hc,h⟩:=shortInterior_lower_general hα hα1 hp hq s γ
  refine ⟨c/4,by positivity,?_⟩
  intro A hA
  have hA0:0<A:=by linarith
  obtain ⟨f,hf,H⟩:=h A hA ((1/4)*A^(-α)) (A^(-α)) (by positivity) le_rfl
    (by nlinarith [Real.rpow_pos_of_pos hA0 (-α)])
  refine ⟨f,hf,?_⟩
  convert H using 2
  rw [Real.rpow_neg hA0.le]
  field_simp [Real.rpow_pos_of_pos hA0 α |>.ne']
  <;> ring

theorem shortInterior_lower_linear {α p q:ℝ}(hα:0<α)(hα1:α≤1)(hp:0<p)(hq:0<q)(s γ:ℝ):
    ∃c>0,∀T∈Ioc (0:ℝ) (1/2),∃f:GlideSchwartz,f≠0 ∧ ENNReal.ofReal (c*T*
      ‖(shortWeightedInput s γ f).toLp (ENNReal.ofReal p)‖)≤shortInteriorMaxNorm α T q f:=by
  obtain ⟨c,hc,h⟩:=shortInterior_lower_general hα hα1 hp hq s γ
  refine ⟨c/2*(actualLogLevel 1 1)^(-γ),by positivity [actualLogLevel_pos 1 1],?_⟩
  intro T hT
  obtain ⟨f,hf,H⟩:=h 1 le_rfl (T/2) T (by positivity [hT.1]) (by rw [Real.one_rpow];linarith [hT.2]) (by linarith [hT.1])
  refine ⟨f,hf,?_⟩
  simp only [Real.one_rpow,mul_one] at H
  convert H using 2
  ring

end
end R532
