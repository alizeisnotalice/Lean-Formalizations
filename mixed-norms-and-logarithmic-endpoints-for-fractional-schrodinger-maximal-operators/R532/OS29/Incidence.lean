module
public import R532.OS29.Energy

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

/-- A single common tube confines the horizontal difference by the
vertical difference and the true incidence tolerance. -/
theorem incidence_horizontal {d C:ℝ}{p q:GridPoint}{T:TubeLabel}
    (hp:incidence d C p T)(hq:incidence d C q T)(ha:|gridX d T|≤1):
    |gridX d p-gridX d q|≤|gridY d p-gridY d q|+2*C*d:=by
  unfold incidence at hp hq
  have he:|gridX d T*(gridY d p-gridY d q)-(gridX d p-gridX d q)|≤2*C*d:=by
    calc
      _ = |(gridX d T*gridY d p+gridY d T-gridX d p) -
            (gridX d T*gridY d q+gridY d T-gridX d q)|:=by congr 1; ring
      _ ≤ _ := by
        have hh:=abs_sub_le (gridX d T*gridY d p+gridY d T-gridX d p) 0
          (gridX d T*gridY d q+gridY d T-gridX d q)
        rw [sub_zero,abs_sub_comm (0:ℝ) (gridX d T*gridY d q+gridY d T-gridX d q)] at hh
        simp only [sub_zero] at hh
        linarith
  calc
    _ ≤ |gridX d T*(gridY d p-gridY d q)|+
        |gridX d T*(gridY d p-gridY d q)-(gridX d p-gridX d q)|:=by
      have h:=abs_sub_le (gridX d p-gridX d q) (gridX d T*(gridY d p-gridY d q)) 0
      simpa [abs_sub_comm (gridX d p-gridX d q) (gridX d T*(gridY d p-gridY d q)),add_comm] using h
    _ ≤ _:=by rw [abs_mul]; nlinarith [abs_nonneg (gridY d p-gridY d q)]

theorem incidence_slope_difference {d C:ℝ}{p q:GridPoint}{T S:TubeLabel}
    (hp:incidence d C p T)(hq:incidence d C q T)
    (hp':incidence d C p S)(hq':incidence d C q S):
    |gridX d T-gridX d S| * |gridY d p-gridY d q|≤4*C*d:=by
  unfold incidence at hp hq hp' hq'
  let a:=gridX d T*gridY d p+gridY d T-gridX d p
  let b:=gridX d T*gridY d q+gridY d T-gridX d q
  let c:=gridX d S*gridY d p+gridY d S-gridX d p
  let f:=gridX d S*gridY d q+gridY d S-gridX d q
  rw [←abs_mul,show (gridX d T-gridX d S)*(gridY d p-gridY d q)=a-b-(c-f) by dsimp [a,b,c,f]; ring]
  have h₁:=abs_sub_le a 0 b
  have h₂:=abs_sub_le c 0 f
  have h₃:=abs_sub_le (a-b) 0 (c-f)
  rw [sub_zero,abs_sub_comm (0:ℝ) b] at h₁
  rw [sub_zero,abs_sub_comm (0:ℝ) f] at h₂
  rw [sub_zero,abs_sub_comm (0:ℝ) (c-f)] at h₃
  change |a|≤C*d at hp
  change |b|≤C*d at hq
  change |c|≤C*d at hp'
  change |f|≤C*d at hq'
  simp only [sub_zero] at h₁ h₂ h₃
  linarith

theorem scaled_positiveWeight {d K s x:ℝ}(hd:0<d)(hK:0≤K):
    (K*d/max d x)^s=(K*d)^s*positiveWeight d s x:=by
  unfold positiveWeight
  have hD:0<max d x:=hd.trans_le (le_max_left _ _)
  rw [Real.div_rpow (mul_nonneg hK hd.le) hD.le,Real.rpow_neg hD.le,div_eq_mul_inv]

/-- Literal A.5 pair-incidence estimate, valid on the diagonal and with
bounded nonzero tube incidence tolerance. -/
theorem incidence_pair_bound {d C s A:ℝ}(hd:0<d)(hd1:d≤1)(hC:1≤C)
    (hs:0≤s)(hA:1≤A){p q:GridPoint}(hD:gridDist d p q≤1)
    (Tp Tq:Finset TubeLabel)(hNC:slopeNC d s A Tp)
    (hp:∀T∈Tp,incidence d C p T ∧ |gridX d T|≤1)
    (hq:∀T∈Tq,incidence d C q T):
    ((Tp ∩ Tq).card:ℝ)≤A*(8*C*d)^s*positiveWeight d s (gridDist d p q)*Tp.card:=by
  let D:=max d (gridDist d p q)
  have hDp:0<D:=hd.trans_le (le_max_left _ _)
  have hD1:D≤1:=max_le hd1 hD
  have ht:0≤8*C*d:=by positivity
  rw [mul_assoc A,←scaled_positiveWeight hd (by positivity : 0≤8*C)]
  change ((Tp ∩ Tq).card:ℝ)≤A*(8*C*d/D)^s*Tp.card
  by_cases hnear:D≤8*C*d
  · have hbase:1≤8*C*d/D:=(le_div_iff₀ hDp).2 (by simpa using hnear)
    have hr:1≤(8*C*d/D)^s:=Real.one_le_rpow hbase hs
    have hcard:((Tp∩Tq).card:ℝ)≤Tp.card:=by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    calc
      _ ≤ (Tp.card:ℝ):=hcard
      _ ≤ _:=by nlinarith [show (0:ℝ)≤Tp.card by positivity, mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hr),mul_nonneg (sub_nonneg.mpr (show 1≤A*(8*C*d/D)^s by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hr)])) (show (0:ℝ)≤Tp.card by positivity)]
  · by_cases hem:(Tp∩Tq).Nonempty
    · obtain ⟨S,hS⟩:=hem
      have hpS:=hp S (Finset.mem_inter.mp hS).1
      have hqS:=hq S (Finset.mem_inter.mp hS).2
      have hv:=incidence_horizontal hpS.1 hqS hpS.2
      have hfar:8*C*d<D:=lt_of_not_ge hnear
      have hdy:D/2≤|gridY d p-gridY d q|:=by
        dsimp [D,gridDist] at *
        rcases le_total d (max |gridX d p-gridX d q| |gridY d p-gridY d q|) with h|h
        · rw [max_eq_right h] at hfar ⊢
          rcases le_total |gridX d p-gridX d q| |gridY d p-gridY d q| with h'|h'
          · rw [max_eq_right h'] at *
            linarith [abs_nonneg (gridY d p-gridY d q)]
          · rw [max_eq_left h'] at hfar ⊢
            nlinarith
        · rw [max_eq_left h] at hfar
          nlinarith
      have hr:d≤8*C*d/D:=(le_div_iff₀ hDp).2 (by nlinarith)
      have hsub:Tp∩Tq⊆Tp.filter (fun T=>|gridX d T-gridX d S|≤8*C*d/D):=by
        intro T hT
        obtain ⟨hTp,hTq⟩:=Finset.mem_inter.mp hT
        refine Finset.mem_filter.mpr ⟨hTp,?_⟩
        apply (le_div_iff₀ hDp).2
        have hh:=incidence_slope_difference (hp T hTp).1 (hq T hTq) hpS.1 hqS
        nlinarith [mul_le_mul_of_nonneg_left hdy (abs_nonneg (gridX d T-gridX d S))]
      exact (by exact_mod_cast Finset.card_le_card hsub : ((Tp∩Tq).card:ℝ)≤_).trans (hNC _ _ hr)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.card_empty,Nat.cast_zero]
      positivity

end
end R532.OS29
