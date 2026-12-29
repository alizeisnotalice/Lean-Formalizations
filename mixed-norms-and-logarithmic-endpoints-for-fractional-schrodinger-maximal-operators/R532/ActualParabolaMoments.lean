module
public import R532.ActualParabolaRelativeRefinement
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def packetNorm (p:ℕ)(f:Packet):ℝ:=lpNorm (fun x=>f x) (p:ℝ≥0∞) volume

def mass6 (f:Packet):ℝ:=(packetNorm 6 f)^2

def energy6 (f:Packet):ℝ:=∫x,‖f x‖^6

def mixed24 (f g:Packet):ℝ:=∫x,‖f x‖^2*‖g x‖^4

theorem packetNorm_nonneg (p:ℕ)(f:Packet):0 ≤ packetNorm p f:=lpNorm_nonneg

theorem mass6_nonneg (f:Packet):0 ≤ mass6 f:=sq_nonneg _

theorem energy6_nonneg (f:Packet):0 ≤ energy6 f:=
  integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _

theorem mixed24_nonneg (f g:Packet):0 ≤ mixed24 f g:=
  integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) _)

theorem packetNorm_pow (p:ℕ)(hp:0 < p)(f:Packet):
    packetNorm p f ^ p = ∫x,‖f x‖^p:=by
  unfold packetNorm
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hp.ne') (by simp)
    f.continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have hn:0 ≤ ∫x,‖f x‖^p:=integral_nonneg fun x=>pow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast,← Real.rpow_mul hn, inv_mul_cancel₀ (by exact_mod_cast hp.ne'),Real.rpow_one]

theorem mass6_cube (f:Packet):mass6 f ^ 3=energy6 f:=by
  rw [mass6,← pow_mul]
  exact packetNorm_pow 6 (by norm_num) f

theorem packetNorm_sum {ι:Type*}(s:Finset ι)(f:ι→Packet){p:ℕ}(hp:1 ≤ p):
    packetNorm p (∑i ∈ s,f i) ≤ ∑i ∈ s,packetNorm p (f i):=by
  have h:∀i ∈ s,MemLp (fun x=>f i x) (p:ℝ≥0∞) volume:=
    fun i _ =>(f i).memLp (p:ℝ≥0∞) (by exact_mod_cast (show p≠0 by omega))
  have he:(fun x=>(∑i ∈ s,f i) x)=(∑i ∈ s,fun x=>f i x):=by
    funext x
    simp [SchwartzMap.sum_apply,Finset.sum_apply]
  unfold packetNorm
  rw [he]
  exact lpNorm_sum_le h (by exact_mod_cast hp)

theorem mass6_trivial {ι:Type*}(s:Finset ι)(f:ι→Packet):
    mass6 (∑i ∈ s,f i) ≤ (s.card:ℝ)*∑i ∈ s,mass6 (f i):=by
  calc
    _ ≤ (∑i ∈ s,packetNorm 6 (f i))^2:=
      pow_le_pow_left₀ (packetNorm_nonneg _ _) (packetNorm_sum s f (by norm_num)) _
    _ ≤ _:=sq_sum_le_card_mul_sum_sq

/-- Cauchy–Schwarz for the actual norms of two Schwartz plane packets. -/
theorem packet_integral_norm_mul_sq (f g:Packet):
    (∫x,‖f x‖*‖g x‖)^2 ≤ packetSquareEnergy f*packetSquareEnergy g:=by
  have hconj:(2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hf:MemLp (fun x=>‖f x‖) (ENNReal.ofReal 2) volume := by
    simpa using (f.memLp 2 (by norm_num)).norm
  have hg:MemLp (fun x=>‖g x‖) (ENNReal.ofReal 2) volume := by
    simpa using (g.memLp 2 (by norm_num)).norm
  have hh:=integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun x=>norm_nonneg (f x)) (ae_of_all _ fun x=>norm_nonneg (g x)) hf hg
  change (∫x,‖f x‖*‖g x‖) ≤ _ at hh
  simp only [Real.rpow_two] at hh
  have hs: (∫x,‖f x‖*‖g x‖) ≤ Real.sqrt (packetSquareEnergy f)*Real.sqrt (packetSquareEnergy g):=by
    simpa [packetSquareEnergy, Real.sqrt_eq_rpow] using hh
  calc
    _ ≤ (Real.sqrt (packetSquareEnergy f)*Real.sqrt (packetSquareEnergy g))^2:=
      pow_le_pow_left₀ (integral_nonneg fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs _
    _ = _:=by rw [mul_pow,Real.sq_sqrt (packetSquareEnergy_nonneg _),Real.sq_sqrt (packetSquareEnergy_nonneg _)]

/-- The even exponent (2,4) is crucial: it is the norm square of a genuine
Schwartz product, and Hölder exchanges the two powers. -/
theorem mixed24_swap (f g:Packet):
    mixed24 f g ^ 2 ≤ mixed24 g f * energy6 g:=by
  have h:=packet_integral_norm_mul_sq (packetTriple g f) (packetTriple g g)
  have h₁:(∫x,‖packetTriple g f x‖*‖packetTriple g g x‖)=mixed24 f g:=by
    unfold mixed24
    apply integral_congr_ae
    filter_upwards with x
    simp [norm_pow]
    ring
  have h₂:packetSquareEnergy (packetTriple g g)=energy6 g:=by
    rw [packetTriple_energy,energy6]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [h₁,packetTriple_energy,h₂] at h
  exact h

theorem mixed24_basic (f g:Packet):
    mixed24 f g ≤ mass6 f*mass6 g^2:=by
  have h:=mixed24_swap f g
  have h':=mixed24_swap g f
  have hm:mixed24 f g ^ 4 ≤ mixed24 f g*(energy6 f * energy6 g^2):=by
    calc
      _ = (mixed24 f g^2)^2:=by ring
      _ ≤ (mixed24 g f*energy6 g)^2:=
        pow_le_pow_left₀ (sq_nonneg _) h _
      _ = mixed24 g f^2*energy6 g^2:=by ring
      _ ≤ (mixed24 f g*energy6 f)*energy6 g^2:=
        mul_le_mul_of_nonneg_right h' (sq_nonneg _)
      _ = _:=by ring
  by_cases hz:mixed24 f g=0
  · rw [hz]; exact mul_nonneg (mass6_nonneg _) (sq_nonneg _)
  · have hpos:0 < mixed24 f g:=lt_of_le_of_ne (mixed24_nonneg _ _) (Ne.symm hz)
    have hineq:mixed24 f g^3 ≤ energy6 f*energy6 g^2:=by
      apply le_of_mul_le_mul_left _ hpos
      convert hm using 1 <;> ring
    rw [← mass6_cube,← mass6_cube] at hineq
    by_contra! hh
    have he:=pow_lt_pow_left₀ (n:=3) hh (mul_nonneg (mass6_nonneg _) (sq_nonneg _)) (by norm_num)
    rw [mul_pow] at he
    nlinarith [he,hineq]

/-- Symmetric bilinear L3 product controlled by both asymmetric moments. -/
theorem product_L3_six (f g:Packet):
    packetNorm 3 (packetMul f g)^6 ≤ mixed24 f g * mixed24 g f:=by
  have h:=packet_integral_norm_mul_sq (packetTriple f g) (packetTriple g f)
  have h₁:(∫x,‖packetTriple f g x‖*‖packetTriple g f x‖)=packetNorm 3 (packetMul f g)^3:=by
    rw [packetNorm_pow _ (by norm_num)]
    apply integral_congr_ae
    filter_upwards with x
    simp [norm_pow]
    ring
  rw [h₁,packetTriple_energy,packetTriple_energy] at h
  unfold mixed24
  convert h using 1 <;> ring

theorem product_L3_basic (f g:Packet):
    packetNorm 3 (packetMul f g) ≤ Real.sqrt (mass6 f*mass6 g):=by
  have h:=product_L3_six f g
  have hm:=mul_le_mul (mixed24_basic f g) (mixed24_basic g f)
    (mixed24_nonneg _ _) (mul_nonneg (mass6_nonneg _) (sq_nonneg _))
  have h' : packetNorm 3 (packetMul f g)^6 ≤ (mass6 f*mass6 g)^3 :=
    h.trans (hm.trans_eq (by ring))
  have hh: 0 ≤ mass6 f*mass6 g :=mul_nonneg (mass6_nonneg _) (mass6_nonneg _)
  by_contra! hn
  have high:=pow_lt_pow_left₀ (n:=6) hn (Real.sqrt_nonneg _) (by norm_num)
  rw [show Real.sqrt (mass6 f*mass6 g)^6=(mass6 f*mass6 g)^3 by
      rw [show (6:ℕ)=2*3 by norm_num, pow_mul, Real.sq_sqrt hh]] at high
  linarith

theorem square_L3_mass6 (f:Packet): packetNorm 3 (packetMul f f)=mass6 f:=by
  have h:packetNorm 3 (packetMul f f)^3=mass6 f^3:=by
    rw [mass6_cube,packetNorm_pow _ (by norm_num)]
    unfold energy6
    apply integral_congr_ae
    filter_upwards with x
    simp
    ring
  apply (pow_left_inj₀ (packetNorm_nonneg _ _) (mass6_nonneg f) (by norm_num:(3:ℕ)≠0)).mp h

end
end R532.Decoupling
