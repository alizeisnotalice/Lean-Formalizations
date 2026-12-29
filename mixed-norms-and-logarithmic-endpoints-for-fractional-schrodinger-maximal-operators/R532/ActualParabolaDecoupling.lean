module
public import R532.ActualParabolaBootstrap

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

/-- Unconditional subpower L6-square decoupling at every dyadic scale.
Start from the actual trivial bound and apply the finite scale-doubling
improvement repeatedly; no unproved decoupling statement is imported. -/
theorem gridBound_all_subpowers {C q₀:ℝ}(hC:0 ≤ C)(hq₀:1 < q₀):
    ∃A:ℝ,1 ≤ A ∧ GridBound C A q₀:=by
  obtain ⟨m₀,hm₀,hm₀'⟩:=exists_nat_pow_near (x:=(16:ℝ)) (by norm_num) hq₀
  let m:=m₀+2
  have hm:1 ≤ m:=by unfold m; omega
  have hp₀:16 ≤ q₀^(m-1):=by
    unfold m
    rw [show m₀+2-1=m₀+1 by omega]
    exact hm₀'.le
  let D:ℕ:=3*2^m
  have hD:1 < D:=by
    have hh:0 < (2:ℕ)^m:=by positivity
    unfold D; omega
  let v:ℝ:=q₀^((D:ℝ)⁻¹)
  have hDpos:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
  have hv:1 < v:=Real.one_lt_rpow hq₀ (inv_pos.mpr hDpos)
  have hvD:v^D=q₀:=Real.rpow_inv_natCast_pow (by linarith) (by omega)
  have hvq:v < q₀:=by
    unfold v
    have hD':1 < (D:ℝ):=by exact_mod_cast hD
    have hh:((D:ℝ)⁻¹) < 1:=(inv_lt_one₀ (by positivity)).2 hD'
    exact (Real.rpow_lt_rpow_of_exponent_lt hq₀ hh).trans_eq (Real.rpow_one q₀)
  have hv0:0 < v:=by linarith
  let q:ℕ → ℝ:=fun k=>max q₀ (2/v^k)
  have hq(k:ℕ):q₀ ≤ q k:=le_max_left _ _
  have qpos(k:ℕ):0 ≤ q k:=by linarith [hq k]
  have H:∀k:ℕ,∃A:ℝ,1 ≤ A ∧ GridBound C A (q k):=by
    intro k
    induction k with
    | zero =>
      refine ⟨1,le_rfl,?_⟩
      apply GridBound.mono (by norm_num:0 ≤ (1:ℝ)) (by norm_num:0 ≤ (2:ℝ)) (qpos 0) le_rfl _ (gridBound_trivial C)
      unfold q; simp [le_max_iff]
    | succ k ih =>
      obtain ⟨A,hA,hprev⟩:=ih
      have hqq:1 ≤ q k:=hq₀.le.trans (hq k)
      have hquot:1 < q k/v:=by
        apply (lt_div_iff₀ hv0).2
        linarith [hq k,hvq]
      have hp:16 ≤ (q k)^(m-1):=hp₀.trans (pow_le_pow_left₀ (by linarith) (hq k) _)
      have hvD':v^(3*2^m) ≤ q k:=by
        change v^D ≤ q k
        rw [hvD]
        exact hq k
      obtain ⟨A',hA',hnew⟩:=grid_bound_improve hC (by linarith) hqq hv hquot hprev hm hp hvD'
      refine ⟨A',hA',?_⟩
      apply GridBound.mono (by linarith:0 ≤ A') (by positivity:0 ≤ q k/v) (qpos (k+1)) le_rfl _ hnew
      unfold q
      rcases le_total q₀ (2/v^k) with hle|hle
      · rw [max_eq_right hle,div_div,pow_succ]
        exact le_max_right _ _
      · rw [max_eq_left hle]
        exact (div_le_self (by linarith) hv.le).trans (le_max_left _ _)
  obtain ⟨N,hN,hN'⟩:=exists_nat_pow_near (x:=(2:ℝ)) (by norm_num) hv
  have hh:2/v^(N+1) ≤ q₀:=by
    have hh':2/v^(N+1) ≤ 1:=(div_le_iff₀ (by positivity)).2 (by simpa using hN'.le)
    exact hh'.trans hq₀.le
  obtain ⟨A,hA,hB⟩:=H (N+1)
  unfold q at hB
  rw [max_eq_left hh] at hB
  exact ⟨A,hA,hB⟩

/-- Exact global L6 energy statement for arbitrary dyadic cap families
with the stated true inverse Fourier support. -/
theorem actual_parabola_dyadic_L6_inverse {C ρ:ℝ}(hC:0 ≤ C)(hρ:0 < ρ):
    ∃A:ℝ,0 < A ∧ ∀a H:ℝ,0 < H → ∀n (f:ℕ → Packet),
      gridSupport C a H n f  → 
      energy6 (∑i  ∈  Finset.range (2^n),f i)  ≤ 
        A*(2:ℝ)^(ρ*(n:ℝ))*(∑i  ∈  Finset.range (2^n),mass6 (f i))^3:=by
  let q:ℝ:=(2:ℝ)^(ρ/3)
  have hq:1 < q:=Real.one_lt_rpow (by norm_num) (by positivity)
  obtain ⟨K,hK,h⟩:=gridBound_all_subpowers hC hq
  refine ⟨K^3,by positivity,?_⟩
  intro a H hH n f hf
  have hh:=pow_le_pow_left₀ (mass6_nonneg _) (h a H hH n f hf) 3
  rw [mass6_cube,mul_pow,mul_pow] at hh
  have eq:(q^n)^3=(2:ℝ)^(ρ*(n:ℝ)):=by
    unfold q
    rw [←pow_mul,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [eq] at hh
  exact hh

/-- Doubled Fourier is literal physical reflection. Using it changes the
inverse-transform convention back to the usual Fourier convention, with
no change at all in any L6 norms or actual sums. -/
def packetReflect (f:Packet):Packet:=𝓕 (𝓕 f)

@[simp] theorem packetFreq_reflect (f:Packet):packetFreq (packetReflect f)=𝓕 f:=by
  simp [packetFreq,packetReflect]

@[simp] theorem packetReflect_apply (f:Packet)(x:Plane):packetReflect f x=f (-x):=by
  have h:=congrArg (fun g:Packet=>g (-x)) (FourierTransform.fourierInv_fourier_eq (F:=Packet) f)
  rw [SchwartzMap.fourierInv_apply_eq] at h
  simpa [packetReflect] using h

@[simp] theorem packetReflect_sum {ι:Type*}(s:Finset ι)(f:ι → Packet):
    packetReflect (∑i ∈ s,f i)=∑i ∈ s,packetReflect (f i):=by
  simp [packetReflect]

@[simp] theorem energy6_reflect (f:Packet):energy6 (packetReflect f)=energy6 f:=by
  simp only [energy6,packetReflect_apply]
  let e:=LinearIsometryEquiv.neg ℝ (E:=Plane)
  exact (LinearIsometryEquiv.measurePreserving e).integral_comp e.toHomeomorph.measurableEmbedding (fun x=>‖f x‖^6)

@[simp] theorem mass6_reflect (f:Packet):mass6 (packetReflect f)=mass6 f:=by
  have h:(mass6 (packetReflect f))^3=(mass6 f)^3:=by simp only [mass6_cube,energy6_reflect]
  exact (pow_left_inj₀ (mass6_nonneg _) (mass6_nonneg _) (by norm_num:(3:ℕ) ≠ 0)).mp h

def gridForwardSupport (C a H:ℝ)(n:ℕ)(f:ℕ → Packet):Prop:=
  ∀i < 2^n,Function.support (fun x:Plane=>𝓕 (f i) x) ⊆ tangentCap C (gridCenter a H n i) (gridWidth H n)

/-- Actual unrestricted Euclidean plane parabola L6 ell² decoupling,
with every real exponent ρ>0, for the actual (forward) Fourier support
of arbitrary Schwartz functions in an enlarged dyadic tangent cap. -/
theorem actual_parabola_dyadic_L6 {C ρ:ℝ}(hC:0 ≤ C)(hρ:0 < ρ):
    ∃A:ℝ,0 < A ∧ ∀a H:ℝ,0 < H → ∀n (f:ℕ → Packet),
      gridForwardSupport C a H n f  → 
      energy6 (∑i  ∈  Finset.range (2^n),f i)  ≤ 
        A*(2:ℝ)^(ρ*(n:ℝ))*(∑i  ∈  Finset.range (2^n),mass6 (f i))^3:=by
  obtain ⟨A,hA,h⟩:=actual_parabola_dyadic_L6_inverse hC hρ
  refine ⟨A,hA,?_⟩
  intro a H hH n f hf
  have hs:gridSupport C a H n (fun i=>packetReflect (f i)):=by
    intro i hi
    simpa [HasFreq] using hf i hi
  simpa only [←packetReflect_sum,energy6_reflect,mass6_reflect] using
    h a H hH n (fun i=>packetReflect (f i)) hs

end
end R532.Decoupling
