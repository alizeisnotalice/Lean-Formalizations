module

public import Directional.AnnularCombineRegional

/-! ## Directional.AnnularCombine -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

theorem combine_regional_II {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hd:d≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (hreg:∀ i,2*|c| ≤ |d| * T i)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover (1+1+K) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  let W:=c*B-d*A
  let B0:=|W| /|d|
  let hi:Set I:={i|8*Δ (g i)<B0}
  let lo:Set I:={i|B0<Δ (g i)/8}
  let mid:Set I:=(hi∪lo)ᶜ
  have hd':0 < |d|:=abs_pos.mpr hd
  have hb0:0 ≤ B0:=div_nonneg (abs_nonneg _) hd'.le
  have hHigh:SimplePart (f '' hi):=by
    by_cases h:hi.Nonempty
    · obtain ⟨i,hi'⟩:=h
      have hW:W≠0:=by
        intro hh
        have H:8*Δ (g i)<B0:=hi'
        simp [B0,hh] at H
        exact (not_lt_of_ge (hΔ _).le) (by linarith)
      have hL:0 < |W| /|d|^2:=div_pos (abs_pos.mpr hW) (pow_pos hd' _)
      have htail:∀ j:hi,|e j.val| *max |c| (|d| *T j.val) ≤ |W| *T j.val/4:=by
        intro j
        have hj:8*Δ (g j.val)<B0:=j.property
        have hmax:max |c| (|d| *T j.val)=|d| *T j.val:=max_eq_right (by linarith [hreg j.val,abs_nonneg c])
        rw [hmax]
        have H:=mul_lt_mul_of_pos_right hj hd'
        have hB:B0*|d|=|W|:=by dsimp [B0];field_simp [hd'.ne']
        rw [hB] at H
        have Hb:=mul_le_mul_of_nonneg_right (he j.val).2 hd'.le
        have H':|e j.val| *|d| ≤ |W| /4:=by linarith
        have HH:=mul_le_mul_of_nonneg_right H' (ht j.val).le
        linarith
      have H:=simple_from_distances (fun i:hi=>(T i.val)⁻¹) (fun i:hi=>f i.val) (B/d)
        (|W| /|d|^2) hL (fun i=>inv_pos.mpr (ht i.val))
        (separated_inv (fun i=>ht i.val) (separated_subtype hs hi))
        (fun i=>first_order_region_II (ht i.val) hd (hreg i.val) (htail i))
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simplePart_subsingleton subsingleton_empty
  have hLow:SecondPart K (f '' lo):=by
    have hDist:∀ i:lo,(1/4)*(1/|d|)*Δ (g i.val) ≤ |f i.val-B/d| ∧
      |f i.val-B/d| ≤ (17/4)*(1/|d|)*(Δ (g i.val)/θ (g i.val)):=by
      intro i
      have hdt:|c| ≤ |d*T i.val| /2:=by rw [abs_mul,abs_of_pos (ht _)];linarith [hreg i.val]
      have hL:0 < |d| *T i.val:=mul_pos hd' (ht _)
      have hdp:0 < |d*T i.val|:=by rw [abs_mul,abs_of_pos (ht _)];exact hL
      have hden:=abs_add_bounds hdp rfl hdt
      rw [add_comm,abs_mul,abs_of_pos (ht _)] at hden
      have hn:0 < |c+d*T i.val|:=(half_pos hL).trans_le hden.1
      have hne:c+d*T i.val≠0:=abs_pos.mp hn
      have hmain:|-W/d|=B0:=by dsimp [B0];rw [abs_div,abs_neg]
      have hi':B0<Δ (g i.val)/8:=i.property
      have hf:f i.val-B/d=(-W/d+e i.val)/(c+d*T i.val):=by
        have H : T i.val*d+c≠0 := by rw [mul_comm (T i.val) d,add_comm]; exact hne
        have H' : d*T i.val+c≠0 := by rw [add_comm]; exact hne
        dsimp [f,W];field_simp [hd,hne,H,H'] <;> ring_nf <;> field_simp [H,H'] <;> ring
      rw [hf]
      have H:=low_ratio_bounds hL (hΔ _) (by rw [hmain];exact hi'.le) (he _).1 (he _).2 hden.1 hden.2
      constructor
      · refine le_trans ?_ H.1
        have hh:1/|d| ≤ 1/(|d| *T i.val):=
          one_div_le_one_div_of_le hL (by simpa using mul_le_mul_of_nonneg_left (ht1 _) hd'.le)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num)) (hΔ _).le
      · refine H.2.trans ?_
        have hh:Δ (g i.val)/T i.val ≤ Δ (g i.val)/θ (g i.val):=
          div_le_div_of_nonneg_left (hΔ _).le (hθ _).1 (hθt _)
        have heq:(17/4)*(1/(|d| *T i.val))*Δ (g i.val)=
          (17/4)*(1/|d|)*(Δ (g i.val)/T i.val):=by field_simp [hd'.ne',(ht i.val).ne'] <;> ring <;> simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hh (by positivity)
    have H:=secondPart_from_group_distance (fun i:lo=>f i.val) (fun i:lo=>g i.val)
      Δ θ (B/d) (1/|d|) (by positivity) hΔ hθ hsep K (restrict_group_cover f g hGroup lo) hDist
    rwa [range_subtype_image] at H
  have hMid:SimpleCover K (f '' mid):=by
    have hwin:∀ i:mid,Δ (g i.val)/8 ≤ B0 ∧ B0 ≤ 8*Δ (g i.val)/θ (g i.val):=by
      intro i
      have h1:B0 ≤ 8*Δ (g i.val):=le_of_not_gt (fun h=>i.property (Or.inl h))
      have h2:Δ (g i.val)/8 ≤ B0:=le_of_not_gt (fun h=>i.property (Or.inr h))
      refine ⟨h2,h1.trans ?_⟩
      exact (le_div_iff₀ (hθ _).1).mpr (by simpa using mul_le_mul_of_nonneg_left (hθ _).2 (show 0 ≤ 8*Δ (g i.val) by exact mul_nonneg (by norm_num) (hΔ _).le))
    have H:=simpleCover_intermediate (fun i:mid=>f i.val) (fun i:mid=>g i.val)
      Δ θ B0 hΔ hsep K (restrict_group_cover f g hGroup mid) hwin
    rwa [range_subtype_image] at H
  apply secondCover_mono (secondCover_union (secondCover_union
    (secondCover_one (simplePart_second hK hHigh)) (secondCover_one hLow)) (secondCover_of_simple hK hMid))
  rintro x ⟨i,rfl⟩
  by_cases h:i∈hi
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈lo
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩

/-- Exact source Lemma combining groups. For ordinary first-order
groups K=3, the resulting number of second-order pieces is 11. -/
theorem actual_combine_groups {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hcd:c≠0∨d≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover ((1+1+K)+(1+1+K)+1) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  have hI:SecondCover (1+1+K) K (f '' regionI T c d):=by
    by_cases h:(regionI T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hc:=regionI_c_ne ht hcd hi
      let U:=regionI T c d
      have H:=combine_regional_I (fun i:U=>T i.val) (fun i:U=>e i.val) (fun i:U=>g i.val)
        Δ θ A B c d hc K hK (fun i=>ht i.val) (fun i=>ht1 i.val) (separated_subtype hs U)
        hΔ hθ hsep (fun i=>hθt i.val) (fun i=>i.property) (fun i=>he i.val)
        (restrict_group_cover f g hGroup U)
      change SecondCover (1+1+K) K (range (fun i:U=>f i.val)) at H
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact secondCover_empty _ _
  have hII:SecondCover (1+1+K) K (f '' regionII T c d):=by
    by_cases h:(regionII T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hd:=regionII_d_ne ht hcd hi
      let U:=regionII T c d
      have H:=combine_regional_II (fun i:U=>T i.val) (fun i:U=>e i.val) (fun i:U=>g i.val)
        Δ θ A B c d hd K hK (fun i=>ht i.val) (fun i=>ht1 i.val) (separated_subtype hs U)
        hΔ hθ hsep (fun i=>hθt i.val) (fun i=>i.property) (fun i=>he i.val)
        (restrict_group_cover f g hGroup U)
      change SecondCover (1+1+K) K (range (fun i:U=>f i.val)) at H
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact secondCover_empty _ _
  have hIII:SecondCover 1 K (f '' regionIII T c d):=
    secondCover_one (simplePart_second hK (simplePart_subsingleton ((regionIII_subsingleton ht hs c d).image f)))
  apply secondCover_mono (secondCover_union (secondCover_union hI hII) hIII)
  rintro x ⟨i,rfl⟩
  by_cases h:i∈regionI T c d
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈regionII T c d
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩
end
end Directional

end

/-! ## Directional.ExampleComparison -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def GlobalLeaf:= Σ n:{n:ℕ//2 ≤ n},word n.val
def timeOf (i:GlobalLeaf):ℝ:=t i.2
def heightOf (i:GlobalLeaf):ℝ:=z i.2
def numberOf (i:GlobalLeaf):ℕ:=leafNumber i.2

lemma numberOf_injective:Function.Injective numberOf:=by
  rintro ⟨⟨n,hn⟩,s⟩ ⟨⟨m,hm⟩,w⟩ he
  have he0:leafNumber s=leafNumber w:=he
  have hnm:=leafNumber_same_block hn hm s w he0
  subst m
  change leafNumber s=leafNumber w at he0
  have hidx:(wordCode n s).val=(wordCode n w).val:=by
    simp only [leafNumber] at he0
    omega
  have hsw:s=w:=(wordCode n).injective (Fin.ext hidx)
  subst w
  rfl

lemma separated_of_number {I:Type*} (f:I→ℕ) (hf:Function.Injective f):
    separated (fun i=>q^(f i)):=by
  intro i j hij
  rcases lt_or_gt_of_ne (fun he=>hij (hf he)) with h|h
  · right
    have H:q^(f j) ≤ q^(f i+1):=pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
    rw [pow_succ] at H
    calc
      1000000*q^(f j) ≤ 1000000*(q^(f i)*q):=mul_le_mul_of_nonneg_left H (by norm_num)
      _=q^(f i):=by norm_num [q];ring
  · left
    have H:q^(f i) ≤ q^(f j+1):=pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
    rw [pow_succ] at H
    calc
      1000000*q^(f i) ≤ 1000000*(q^(f j)*q):=mul_le_mul_of_nonneg_left H (by norm_num)
      _=q^(f j):=by norm_num [q];ring
lemma timeOf_separated:separated timeOf:=separated_of_number numberOf numberOf_injective
lemma t_separated (n:ℕ):separated (fun s:word n=>t s):=by
  refine separated_of_number (fun s:word n=>leafNumber s) ?_
  intro s w h
  change leafNumber s=leafNumber w at h
  unfold leafNumber at h
  exact (wordCode n).injective (Fin.ext (by omega))

lemma q_scales_sep {j k:ℕ} (h:j < k):
    rho k ≤ rho j*q:=by
  unfold rho
  rw [←pow_succ]
  exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)

lemma sigma_scales_sep {j k:ℕ} (h:j < k):
    sigma k ≤ sigma j*q:=by
  unfold sigma
  rw [←pow_succ]
  exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)

lemma delta_antitone (n:ℕ):Antitone (delta n):=antitone_nat_of_succ_le
  (fun k=>(delta_succ_le n k).trans (by
    simpa using mul_le_mul_of_nonneg_left q2_lt_one.le (delta_pos n k).le))
lemma actual_delta_sep (n:ℕ):groupSeparated (delta n) (fun _=>tau n):=by
  intro j k hjk
  have h1:delta n k ≤ delta n (j+1):=delta_antitone n (by omega)
  have h2:delta n k/tau n ≤ delta n (j+1)/tau n:=div_le_div_of_nonneg_right h1 (tau_pos n).le
  have H:=h2.trans (delta_sep n j)
  refine H.trans_eq ?_
  norm_num [q];ring

lemma amplitude_antitone_shift:Antitone (fun j=>amplitude (j+2)):=antitone_nat_of_succ_le
  (fun j=>by
    rw [show j+1+2=j+2+1 by omega]
    exact (amplitude_step_le (by omega)).trans (by
      simpa using mul_le_mul_of_nonneg_left q2_lt_one.le (amplitude_pos _).le))

lemma actual_amplitude_sep:groupSeparated (fun j=>amplitude (j+2)) (fun j=>tau (j+2)):=by
  intro j k hjk
  have hk:k= k-1+1:=by omega
  have hj:j ≤ k-1:=by omega
  have ha:amplitude (k-1+2) ≤ amplitude (j+2):=amplitude_antitone_shift hj
  have H:amplitude (k+2)/tau (k+2)=q^2*amplitude (k-1+2):=by
    have he:k+2=k-1+2+1:=by omega
    rw [he,amplitude_sep (by omega)]
  rw [H]
  have hh:=mul_le_mul_of_nonneg_left ha (sq_nonneg q)
  refine hh.trans_eq ?_
  norm_num [q];ring

def exception (c d r:ℝ):Prop:=|c| *r/10< |d| ∧ |d|<10*|c| *r

lemma exceptional_unique {c d:ℝ} {r:ℕ→ℝ}
    (hr:∀ k,0<r k) (hsep:∀ j k,j < k → r k ≤ r j*q)
    {j k:ℕ} (hj:exception c d (r j)) (hk:exception c d (r k)):
    j=k:=by
  by_contra! hne
  have hc:0 < |c|:=by
    by_contra! H
    have he:|c|=0:=le_antisymm H (abs_nonneg _)
    have hh:=hj.2
    rw [he,mul_zero,zero_mul] at hh
    exact (not_lt_of_ge (abs_nonneg _)) hh
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have H:=mul_le_mul_of_nonneg_left (hsep j k hlt) hc.le
    have H':|c| *r k ≤ q*(|c| *r j):=by nlinarith
    have hh:=mul_pos hc (hr j)
    unfold exception at hj hk
    norm_num [q] at H'
    linarith [hj.1,hk.2]
  · have H:=mul_le_mul_of_nonneg_left (hsep k j hgt) hc.le
    have H':|c| *r j ≤ q*(|c| *r k):=by nlinarith
    have hh:=mul_pos hc (hr k)
    unfold exception at hj hk
    norm_num [q] at H'
    linarith [hk.1,hj.2]

lemma ordinary_difference {c d r:ℝ} (hr:0<r) (h:¬exception c d r):
    (9/10)*max (|c| *r) |d| ≤ |c*r-d| ∧ |c*r-d| ≤ (11/10)*max (|c| *r) |d|:=by
  have H1:=abs_sub_abs_le_abs_sub (c*r) d
  have H2:=abs_sub_abs_le_abs_sub d (c*r)
  have H3:=abs_sub (c*r) d
  rw [abs_mul,abs_of_pos hr] at H1 H2 H3
  rw [abs_sub_comm] at H2
  unfold exception at h
  push_neg at h
  by_cases hcd:|d| ≤ |c| *r
  · rw [max_eq_left hcd]
    have hd:|d| ≤ |c| *r/10:=by
      by_contra! HD
      have hh:=h HD
      have hp:0 ≤ |c| *r:=mul_nonneg (abs_nonneg _) hr.le
      linarith
    constructor <;> linarith
  · have hcd':|c| *r ≤ |d|:=le_of_lt (lt_of_not_ge hcd)
    rw [max_eq_right hcd']
    have hd:10*(|c| *r) ≤ |d|:=by
      by_contra! HD
      have hp:0 ≤ |c| *r:=mul_nonneg (abs_nonneg _) hr.le
      have Hlt:|c| *r/10 < |d|:=by linarith
      exact (not_le_of_gt HD) (by linarith [h Hlt])
    constructor <;> linarith

def detW {n:ℕ} (a:word n) (k:ℕ) (A B c d:ℝ):ℝ:=
  c*(B+prefixD a k)-d*(A+prefixC a k)

@[simp] lemma word_update_self {n:ℕ} (a:word n) (j:Fin n) (b:Bool) :
    Function.update a j b j=b := Function.update_self j b (a:Fin n→Bool)

lemma word_update_of_ne {n:ℕ} (a:word n) {i j:Fin n} (b:Bool) (h:j≠i) :
    Function.update a i b j=a j := Function.update_of_ne h b (a:Fin n→Bool)

lemma detW_update {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ):
    detW (Function.update a ⟨k,hk⟩ true) (k+1) A B c d-
    detW (Function.update a ⟨k,hk⟩ false) (k+1) A B c d=
    delta n k*(c*rho k-d):=by
  have hpre (b:Bool) : PrefixEq a (Function.update a ⟨k,hk⟩ b) k:=by
    intro j hj
    have hne : j≠(⟨k,hk⟩:Fin n) := by intro H; have he:=congrArg Fin.val H; change j.val=k at he; omega
    exact (word_update_of_ne a b hne).symm
  have hC (b:Bool):prefixC (Function.update a ⟨k,hk⟩ b) (k+1)=prefixC a k+bitValue b*delta n k:=by
    unfold prefixC
    rw [Finset.sum_range_succ]
    have H:∑ j∈Finset.range k,digit (Function.update a ⟨k,hk⟩ b) j*delta n j=
      ∑ j∈Finset.range k,digit a j*delta n j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [digit_eq_of_prefix (hpre b) (Finset.mem_range.mp hj)]
    rw [H,show digit (Function.update a ⟨k,hk⟩ b) k=bitValue b by simp [digit,hk,word_update_self]]
    ring
  have hD (b:Bool):prefixD (Function.update a ⟨k,hk⟩ b) (k+1)=prefixD a k+bitValue b*delta n k*rho k:=by
    unfold prefixD
    rw [Finset.sum_range_succ]
    have H:∑ j∈Finset.range k,digit (Function.update a ⟨k,hk⟩ b) j*delta n j*rho j=
      ∑ j∈Finset.range k,digit a j*delta n j*rho j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [digit_eq_of_prefix (hpre b) (Finset.mem_range.mp hj)]
    rw [H,show digit (Function.update a ⟨k,hk⟩ b) k=bitValue b by simp [digit,hk,word_update_self]]
    ring
  unfold detW
  rw [hC true,hC false,hD true,hD false]
  simp [bitValue]
  ring

theorem good_child {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ)
    (hOrd:¬exception c d (rho k)):
    ∃ b:Bool,(2/5)*delta n k*max (|c| *rho k) |d| ≤ 
      |detW (Function.update a ⟨k,hk⟩ b) (k+1) A B c d|:=by
  by_contra! H
  have hh:=detW_update a hk A B c d
  have HD:|delta n k*(c*rho k-d)| ≤ 
    |detW (Function.update a ⟨k,hk⟩ true) (k+1) A B c d|+
    |detW (Function.update a ⟨k,hk⟩ false) (k+1) A B c d|:=by
    rw [←hh];exact abs_sub _ _
  rw [abs_mul,abs_of_pos (delta_pos _ _)] at HD
  have HO:=mul_le_mul_of_nonneg_left (ordinary_difference (rho_pos k) hOrd).1 (delta_pos n k).le
  have H1:=H true
  have H0:=H false
  have hmax:0 ≤ delta n k*max (|c| *rho k) |d|:=
    mul_nonneg (delta_pos _ _).le ((abs_nonneg _).trans (le_max_right _ _))
  nlinarith

end Example
end
end Directional

end

/-! ## Directional.ExamplePaths -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example
attribute [local instance] Classical.propDecidable

lemma prefixC_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k):prefixC a k=prefixC s k:=by
  unfold prefixC
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [digit_eq_of_prefix h (Finset.mem_range.mp hj)]
lemma prefixD_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k):prefixD a k=prefixD s k:=by
  unfold prefixD
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [digit_eq_of_prefix h (Finset.mem_range.mp hj)]
lemma detW_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k) (A B c d:ℝ):
    detW a k A B c d=detW s k A B c d:=by
  unfold detW
  rw [prefixC_eq h,prefixD_eq h]

def nextBit {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ) (v:Bool):Bool:=
  if hOrd:¬exception c d (rho k) then !(Classical.choose (good_child a hk A B c d hOrd)) else v

def buildPath (n:ℕ) (A B c d:ℝ) (v:Bool):ℕ→word n
  | 0 =>fun _=>false
  | k+1 =>if hk:k<n then Function.update (buildPath n A B c d v k) ⟨k,hk⟩
      (nextBit (buildPath n A B c d v k) hk A B c d v) else buildPath n A B c d v k

lemma buildPath_step {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n):
    buildPath n A B c d v (k+1)=Function.update (buildPath n A B c d v k) ⟨k,hk⟩
      (nextBit (buildPath n A B c d v k) hk A B c d v):=by
  rw [buildPath]
  exact dite_eq_left hk

lemma buildPath_preserve (n:ℕ) (A B c d:ℝ) (v:Bool) (k:ℕ):
    PrefixEq (buildPath n A B c d v k) (buildPath n A B c d v (k+1)) k:=by
  intro j hj
  by_cases hk:k<n
  · rw [buildPath_step A B c d v hk]
    have hne : j≠(⟨k,hk⟩:Fin n) := by intro H; have he:=congrArg Fin.val H; change j.val=k at he; omega
    exact (word_update_of_ne _ _ hne).symm
  · have H:buildPath n A B c d v (k+1)=buildPath n A B c d v k := by
      rw [buildPath]
      exact dite_eq_right hk
    rw [H]

lemma buildPath_prefix (n:ℕ) (A B c d:ℝ) (v:Bool) {k m:ℕ} (hkm:k ≤ m):
    PrefixEq (buildPath n A B c d v k) (buildPath n A B c d v m) k:=by
  induction m with
  |zero=>
    have he:k=0:=by omega
    subst k
    exact fun _ _=>rfl
  |succ m ih=>
    by_cases he:k=m+1
    · subst k;exact fun _ _=>rfl
    · have hm:k ≤ m:=by omega
      intro j hj
      exact (ih hm j hj).trans (buildPath_preserve n A B c d v m j (by omega))

def finalPath (n:ℕ) (A B c d:ℝ) (v:Bool):word n:=buildPath n A B c d v n

lemma finalPath_bit {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n):
    finalPath n A B c d v ⟨k,hk⟩=nextBit (buildPath n A B c d v k) hk A B c d v:=by
  have hp:=buildPath_prefix n A B c d v (k:=k+1) (m:=n) (by omega)
  have H:=hp ⟨k,hk⟩ (by change k<k+1;omega)
  unfold finalPath
  rw [←H,buildPath_step A B c d v hk,word_update_self]

lemma path_exception_bit {n:ℕ} (A B c d:ℝ) (v:Bool) {k:Fin n}
    (he:exception c d (rho k.val)):finalPath n A B c d v k=v:=by
  have H:=finalPath_bit (n:=n) A B c d v k.isLt
  change finalPath n A B c d v k=_ at H
  rw [H,nextBit,dif_neg (not_not.mpr he)]

lemma path_sibling_good {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n)
    (s:word n) (hp:PrefixEq (finalPath n A B c d v) s k)
    (hne:s ⟨k,hk⟩≠finalPath n A B c d v ⟨k,hk⟩)
    (hOrd:¬exception c d (rho k)):
    (2/5)*delta n k*max (|c| *rho k) |d| ≤ |detW s (k+1) A B c d|:=by
  let a:=buildPath n A B c d v k
  let good:=Classical.choose (good_child a hk A B c d hOrd)
  have hs: s ⟨k,hk⟩=good:=by
    have H:=finalPath_bit A B c d v hk
    rw [nextBit,dif_pos hOrd] at H
    change finalPath n A B c d v ⟨k,hk⟩= !good at H
    rw [H] at hne
    cases hg:good <;> cases hab:s ⟨k,hk⟩ <;> simp_all
  have he:PrefixEq (Function.update a ⟨k,hk⟩ good) s (k+1):=by
    intro j hj
    by_cases h:j=⟨k,hk⟩
    · rw [h,word_update_self,hs]
    · have hval:j.val≠k:=fun H=>h (Fin.ext H)
      rw [word_update_of_ne _ _ h]
      have hj':j.val<k:=by omega
      exact (buildPath_prefix n A B c d v hk.le j hj').trans (hp j hj')
  have H:=Classical.choose_spec (good_child a hk A B c d hOrd)
  change (2/5)*delta n k*max (|c| *rho k) |d| ≤ 
    |detW (Function.update a ⟨k,hk⟩ good) (k+1) A B c d| at H
  rwa [detW_eq he A B c d] at H

def matchesException {n:ℕ} (s:word n) (c d:ℝ) (v:Bool):Prop:=
  ∀ k:Fin n,exception c d (rho k.val) → s k=v

lemma every_word_matches {n:ℕ} (s:word n) (c d:ℝ):∃ v:Bool,matchesException s c d v:=by
  by_cases h:∃ k:Fin n,exception c d (rho k.val)
  · obtain ⟨k,hk⟩:=h
    refine ⟨s k,fun j hj=>?_⟩
    have H:=exceptional_unique rho_pos (fun _ _=>q_scales_sep) hj hk
    exact congrArg s (Fin.ext H)
  · exact ⟨false,fun j hj=>False.elim (h ⟨j,hj⟩)⟩

lemma different_digit_exists {n:ℕ} {a s:word n} (h:s≠a):
    ∃ k:ℕ,∃ hk:k<n,s ⟨k,hk⟩≠a ⟨k,hk⟩:=by
  by_contra! H
  apply h
  funext j
  exact H j.val j.isLt

def firstDiff {n:ℕ} {a s:word n} (h:s≠a):ℕ:=
  Nat.find (different_digit_exists h)
lemma firstDiff_lt {n:ℕ} {a s:word n} (h:s≠a):firstDiff h<n:=
  (Nat.find_spec (different_digit_exists h)).choose
lemma firstDiff_ne {n:ℕ} {a s:word n} (h:s≠a):
    s ⟨firstDiff h,firstDiff_lt h⟩≠a ⟨firstDiff h,firstDiff_lt h⟩:=
  (Nat.find_spec (different_digit_exists h)).choose_spec
lemma firstDiff_prefix {n:ℕ} {a s:word n} (h:s≠a):PrefixEq a s (firstDiff h):=by
  intro j hj
  by_contra! H
  have he:∃ hk:j.val<n,s ⟨j.val,hk⟩≠a ⟨j.val,hk⟩:=⟨j.isLt,fun hh=>H hh.symm⟩
  exact (Nat.find_min (different_digit_exists h) hj) he

lemma firstDiff_nonexception {n:ℕ} (A B c d:ℝ) (v:Bool)
    (s:word n) (hs:matchesException s c d v)
    (hne:s≠finalPath n A B c d v):
    ¬exception c d (rho (firstDiff hne)):=by
  intro h
  let k:Fin n:=⟨firstDiff hne,firstDiff_lt hne⟩
  have H:finalPath n A B c d v k=v:=path_exception_bit A B c d v h
  exact firstDiff_ne hne ((hs k h).trans H.symm)

end Example
end
end Directional

end

/-! ## Directional.ExampleResidual -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

lemma prefix_residual {n:ℕ} {a s:word n} {k:ℕ} (hk:k ≤ n) (h:PrefixEq a s k):
    z s-prefixC a k-prefixD a k*t s=tail s k (n-k):=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+tail s k (n-k):=by
    calc
      _=tail s 0 (k+(n-k)):=by congr 1;omega
      _=_:=tail_split s _ _
  unfold z
  rw [ht]
  linarith

lemma digit_ne_abs_difference {n:ℕ} {s a:word n} {k:ℕ} (hk:k<n)
    (h:s ⟨k,hk⟩≠a ⟨k,hk⟩):|digit s k-digit a k|=1:=by
  unfold digit
  rw [dif_pos hk,dif_pos hk]
  cases hs:s ⟨k,hk⟩ <;> cases ha:a ⟨k,hk⟩ <;> simp_all [bitValue]

lemma digit_abs_difference_le {n:ℕ} (s a:word n) (k:ℕ):|digit s k-digit a k| ≤ 1:=
  abs_le.mpr ⟨by linarith [digit_nonneg s k,digit_le_one a k],
    by linarith [digit_le_one s k,digit_nonneg a k]⟩

def diffTerm {n:ℕ} (a s:word n) (k:ℕ):ℝ:=
  (digit s k-digit a k)*delta n k*(1+rho k*t s)

lemma diffTerm_abs_bound {n:ℕ} (a s:word n) (k:ℕ):|diffTerm a s k| ≤ 2*delta n k:=by
  unfold diffTerm
  have hst:0 ≤ 1+rho k*t s:=add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le)
  have hst1:1+rho k*t s ≤ 2:=by linarith [mul_le_one₀ (rho_le_one k) (t_pos s).le (t_le_one s)]
  rw [abs_mul,abs_mul,abs_of_pos (delta_pos _ _),abs_of_nonneg hst]
  calc
    _ ≤ 1*delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_abs_difference_le s a k) (delta_pos _ _).le)
      hst1 hst (mul_nonneg zero_le_one (delta_pos _ _).le)
    _=_:=by ring

lemma diff_sum_bound {n:ℕ} (a s:word n) (k m:ℕ):
    |∑ j∈Finset.range m,diffTerm a s (k+j)| ≤ 3*delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  calc
    _ ≤ ∑ j∈Finset.range m,|diffTerm a s (k+j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈Finset.range m, 2*delta n k*(q^2)^j:=Finset.sum_le_sum (fun j _=>
      (diffTerm_abs_bound a s (k+j)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring

lemma diff_residual_formula {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (hp:PrefixEq a s k):
    z s-prefixC a n-prefixD a n*t s=
      diffTerm a s k+∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j):=by
  have H:prefixC a n+prefixD a n*t s=
      amplitude n*(1+sigma n*t s)+∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s):=by
    unfold prefixC prefixD
    rw [add_mul,Finset.sum_mul]
    have H':(∑ j∈Finset.range n,digit a j*delta n j) +
        ∑ j∈Finset.range n,digit a j*delta n j*rho j*t s=
      ∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    linarith
  have Hd:tail s 0 n-(∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s))=
      ∑ j∈Finset.range n,diffTerm a s j:=by
    unfold tail
    simp only [Nat.zero_add]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold diffTerm term
    ring
  have Hz:z s-prefixC a n-prefixD a n*t s=∑ j∈Finset.range n,diffTerm a s j:=by unfold z;linarith
  have Hsplit: (∑ j∈Finset.range n,diffTerm a s j)=
      (∑ j∈Finset.range k,diffTerm a s j)+∑ j∈Finset.range (n-k),diffTerm a s (k+j):=by
    have he:k+(n-k)=n:=by omega
    rw [←Finset.sum_range_add,he]
  have Hzero: (∑ j∈Finset.range k,diffTerm a s j)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    unfold diffTerm
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj),sub_self,zero_mul,zero_mul]
  rw [Hz,Hsplit,Hzero,zero_add,show n-k=1+(n-k-1) by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]

/-- First differing digit evaluated at the actual other leaf's t,
with the exact single geometric tail (not a doubled tail estimate). -/
theorem first_difference_scale {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s k) (hne:s ⟨k,hk⟩≠a ⟨k,hk⟩):
    delta n k/2 ≤ |z s-prefixC a n-prefixD a n*t s| ∧
    |z s-prefixC a n-prefixD a n*t s| ≤ 2*delta n k:=by
  rw [diff_residual_formula hk hp]
  let E:=∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j)
  have hE:|E| ≤ 3*delta n (k+1):=diff_sum_bound a s (k+1) (n-k-1)
  have hE':|E| ≤ 3*(delta n k*q^2):=
    hE.trans (mul_le_mul_of_nonneg_left (delta_succ_le n k) (by norm_num))
  have hmain:|diffTerm a s k|=delta n k*(1+rho k*t s):=by
    unfold diffTerm
    rw [abs_mul,abs_mul,digit_ne_abs_difference hk hne,one_mul,
      abs_of_pos (delta_pos _ _),abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))]
  have hh:rho k*t s ≤ q:=by
    have h1:rho k*t s ≤ rho k*1:=mul_le_mul_of_nonneg_left (t_le_one s) (rho_pos k).le
    simpa using h1.trans (by simpa using rho_le_q k)
  have h0:0 ≤ rho k*t s:=mul_nonneg (rho_pos _).le (t_pos _).le
  have hmain0:delta n k ≤ |diffTerm a s k|:=by rw [hmain];nlinarith [delta_pos n k]
  have hmain1:|diffTerm a s k| ≤ delta n k*(1+q):=by
    rw [hmain];exact mul_le_mul_of_nonneg_left (by linarith) (delta_pos _ _).le
  have H1:=abs_add_le (diffTerm a s k) E
  have H2:=abs_sub_abs_le_abs_sub (diffTerm a s k) (-E)
  rw [abs_neg,sub_neg_eq_add] at H2
  change delta n k/2 ≤ |diffTerm a s k+E| ∧ |diffTerm a s k+E| ≤ 2*delta n k
  have hconst:3*q^2 ≤ 1/2:=by norm_num [q]
  have hconst2:1+q+3*q^2 ≤ 2:=by norm_num [q]
  have Hp:=mul_le_mul_of_nonneg_left hconst (delta_pos n k).le
  have Hp2:=mul_le_mul_of_nonneg_left hconst2 (delta_pos n k).le
  constructor <;> nlinarith

lemma tail_after_good_bound {n:ℕ} (hn:2 ≤ n) {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s (k+1)) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (hGood:(2/5)*delta n k*max (|c| *rho k) |d| ≤ |detW a (k+1) A B c d|):
    detW a (k+1) A B c d≠0 ∧
    |z s-prefixC a (k+1)-prefixD a (k+1)*t s| *max |c| (|d| *t s) ≤ 
      |detW a (k+1) A B c d| *t s/4:=by
  have hM:0 < max (|c| *rho k) |d|:=by
    rcases hcd with hc|hd
    · exact (mul_pos (abs_pos.mpr hc) (rho_pos _)).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr hd).trans_le (le_max_right _ _)
  have hW:0 < |detW a (k+1) A B c d|:=
    (mul_pos (mul_pos (by norm_num) (delta_pos _ _)) hM).trans_le hGood
  refine ⟨abs_pos.mp hW,?_⟩
  rw [prefix_residual (by omega) hp,abs_of_nonneg (tail_nonneg _ _ _)]
  have htail:tail s (k+1) (n-(k+1)) ≤ 3*delta n k*rho k*tau n*q^2:=by
    have H:=tail_bound s (k+1) (n-(k+1))
    rw [delta_succ] at H
    linarith
  have hgate:rho k*tau n*max |c| (|d| *t s) ≤ t s*max (|c| *rho k) |d|:=by
    have hτ:tau n ≤ t s:=tau_le_t hn s
    rw [mul_max_of_nonneg _ _ (mul_nonneg (rho_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · exact (show rho k*tau n*|c| ≤ t s*(|c| *rho k) by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (rho_pos k).le (abs_nonneg c))
        nlinarith).trans (le_max_left _ _)
    · exact (show rho k*tau n*(|d| *t s) ≤ t s*|d| by
        have H:=mul_le_one₀ (rho_le_one k) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith).trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right htail (le_trans (abs_nonneg c) (le_max_left |c| (|d| * t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*delta n k*q^2 by exact mul_nonneg (mul_nonneg (by norm_num) (delta_pos _ _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hGood (t_pos s).le
  have hq:3*q^2 ≤ (2/5)/4:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg (delta_pos n k).le (t_pos s).le) hM.le)
  nlinarith

end Example
end
end Directional

end

/-! ## Directional.ExampleBlockCover -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def quotient {n:ℕ} (s:word n) (A B c d:ℝ):ℝ:=(A+B*t s+z s)/(c+d*t s)

lemma firstDiff_group_prefix {n:ℕ} {a u s:word n} (hu:u≠a) (hs:s≠a)
    (h: firstDiff hu=firstDiff hs):
    PrefixEq u s (firstDiff hu+1):=by
  intro j hj
  by_cases hlt:j.val<firstDiff hu
  · have H1:=firstDiff_prefix hu j hlt
    have H2:=firstDiff_prefix hs j (by rw [←h];exact hlt)
    exact H1.symm.trans H2
  · have he:j.val=firstDiff hu:=by omega
    have H1:u j≠a j:=by
      have hj':j=⟨firstDiff hu,firstDiff_lt hu⟩:=Fin.ext he
      rw [hj']
      exact firstDiff_ne hu
    have H2:s j≠a j:=by
      have hj':j=⟨firstDiff hs,firstDiff_lt hs⟩:=Fin.ext (he.trans h)
      rw [hj']
      exact firstDiff_ne hs
    cases hA:a j <;> cases hU:u j <;> cases hS:s j <;> simp_all

/-- All leaves removed along a fixed comparison path at a fixed
ordinary level share a first-order affine receiver. -/
lemma path_group_simple_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (v:Bool) :
    let a:=finalPath n A B c d v
    let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
    ∀ k:ℕ,SimpleCover 3 ((fun s:I=>quotient s.val A B c d) '' {s:I|firstDiff s.property.2=k}):=by
  dsimp
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  intro k
  let U:Set I:={s|firstDiff s.property.2=k}
  let f:=fun s:I=>quotient s.val A B c d
  change SimpleCover 3 (f '' U)
  by_cases h:U.Nonempty
  · obtain ⟨u,hu⟩:=h
    have hk:k<n:=by
      have H:=firstDiff_lt u.property.2
      change firstDiff u.property.2=k at hu
      rw [hu] at H
      exact H
    have hpre:PrefixEq a u.val k:=by
      change firstDiff u.property.2=k at hu
      rw [←hu]
      exact firstDiff_prefix u.property.2
    have hne:u.val ⟨k,hk⟩≠a ⟨k,hk⟩:=by
      have he:(⟨k,hk⟩:Fin n)=⟨firstDiff u.property.2,firstDiff_lt u.property.2⟩:=Fin.ext hu.symm
      rw [he]
      exact firstDiff_ne u.property.2
    have hOrd:¬exception c d (rho k):=by
      have H:=firstDiff_nonexception A B c d v u.val u.property.1 u.property.2
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    have hGood:=path_sibling_good A B c d v hk u.val hpre hne hOrd
    have hSame:∀ s:U,PrefixEq u.val s.val.val (k+1):=by
      intro s
      have he:firstDiff u.property.2=firstDiff s.val.property.2:=hu.trans s.property.symm
      have H:=firstDiff_group_prefix u.property.2 s.val.property.2 he
      change firstDiff u.property.2=k at hu
      rwa [hu] at H
    let e:=fun s:U=>z s.val.val-prefixC u.val (k+1)-prefixD u.val (k+1)*t s.val.val
    let T:=fun s:U=>t s.val.val
    have hW:detW u.val (k+1) A B c d≠0:=
      (tail_after_good_bound hn hk (hSame ⟨u,hu⟩) A B c d hcd hGood).1
    have htail:∀ s:U,|e s| *max |c| (|d| *T s) ≤ 
        |c*(B+prefixD u.val (k+1))-d*(A+prefixC u.val (k+1))| *T s/4:=
      fun s=>(tail_after_good_bound hn hk (hSame s) A B c d hcd hGood).2
    have H:=actual_first_order_cover T e (fun s=>t_pos s.val.val)
      (show separated T from by
        change separated (fun s:U=>t s.val.val)
        intro i j hij
        exact t_separated n i.val.val j.val.val (fun he=>hij (Subtype.ext (Subtype.ext he))))
      (A+prefixC u.val (k+1)) (B+prefixD u.val (k+1)) c d hW htail
    have hEq:(fun s:U=>(A+prefixC u.val (k+1)+(B+prefixD u.val (k+1))*T s+e s)/(c+d*T s))=
        fun s:U=>f s.val:=by
      funext s
      dsimp [f,quotient,T,e]
      congr 1
      ring
    rw [hEq,range_subtype_image] at H
    exact H
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact simpleCover_empty 3

/-- One final comparison path contributes at most 11 second-order
parts from its siblings and one part from its terminal leaf. -/
theorem actual_path_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0) (v:Bool):
    SecondCover 12 3 ((fun s:word n=>quotient s A B c d) '' {s|matchesException s c d v}):=by
  let a:=finalPath n A B c d v
  let I:Type:={s:word n // matchesException s c d v ∧ s≠a}
  let T:=fun s:I=>t s.val
  let e:=fun s:I=>z s.val-prefixC a n-prefixD a n*t s.val
  let g:=fun s:I=>firstDiff s.property.2
  let f:=fun s:I=>quotient s.val A B c d
  have he:∀ s:I,delta n (g s)/2 ≤ |e s| ∧ |e s| ≤ 2*delta n (g s):=
    fun s=>first_difference_scale (firstDiff_lt s.property.2) (firstDiff_prefix s.property.2) (firstDiff_ne s.property.2)
  have hGroup:∀ k:ℕ,SimpleCover 3 (f '' {s:I|g s=k}):=
    path_group_simple_cover hn A B c d hcd v
  have hEq:(fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s))=f:=by
    funext s
    dsimp [f,quotient,T,e];congr 1;ring
  have HGroup:∀ j,SimpleCover 3 ((fun s:I=>(A+prefixC a n+(B+prefixD a n)*T s+e s)/(c+d*T s)) '' {s|g s=j}):=by
    rw [hEq];exact hGroup
  have H:=actual_combine_groups T e g (delta n) (fun _=>tau n)
    (A+prefixC a n) (B+prefixD a n) c d hcd 3 (by norm_num)
    (fun s=>t_pos _) (fun s=>t_le_one _) (show separated T from by
      change separated (fun s:I=>t s.val)
      intro i j hij
      exact t_separated n i.val j.val (fun he=>hij (Subtype.ext he)))
    (delta_pos n) (fun _=>⟨tau_pos _,tau_le_one _⟩) (actual_delta_sep n)
    (fun s=>tau_le_t hn s.val) he HGroup
  rw [hEq] at H
  have hA:SecondCover 1 3 ({quotient a A B c d}:Set ℝ):=
    secondCover_one (simplePart_second (by norm_num) (simplePart_subsingleton subsingleton_singleton))
  apply secondCover_mono (secondCover_union H hA)
  rintro x ⟨s,hs,rfl⟩
  by_cases h:s=a
  · subst s;exact Or.inr rfl
  · exact Or.inl ⟨⟨s,hs,h⟩,rfl⟩

/-- Exact uniform order-two within-block estimate: twenty-four parts
of second order, three simple pieces in every dyadic annulus. -/
theorem actual_block_cover {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (range (fun s:word n=>quotient s A B c d)):=by
  apply secondCover_mono (secondCover_union (actual_path_cover hn A B c d hcd false)
    (actual_path_cover hn A B c d hcd true))
  rintro x ⟨s,rfl⟩
  obtain ⟨b,hb⟩:=every_word_matches s c d
  cases b
  · exact Or.inl ⟨s,hb,rfl⟩
  · exact Or.inr ⟨s,hb,rfl⟩

end Example
end
end Directional

end

/-! ## Directional.ExampleGlobalCover -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def J (n:ℕ) (c d:ℝ):ℝ:=amplitude n*max (|c| *sigma n) |d|
def nearBlock (A B c d:ℝ) (n:ℕ):Prop:=J n c d/4 ≤ |c*B-d*A| ∧ |c*B-d*A| ≤ 4*J n c d

lemma J_pos (n:ℕ) {c d:ℝ} (hcd:c≠0∨d≠0):0 < J n c d:=by
  unfold J
  apply mul_pos (amplitude_pos _)
  rcases hcd with hc|hd
  · exact (mul_pos (abs_pos.mpr hc) (sigma_pos n)).trans_le (le_max_left _ _)
  · exact (abs_pos.mpr hd).trans_le (le_max_right _ _)

lemma J_step {n:ℕ} (hn:2 ≤ n) (c d:ℝ):J (n+1) c d ≤ J n c d*q^2:=by
  have hs:sigma (n+1) ≤ sigma n:=by
    unfold sigma
    exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
  have hm:max (|c| *sigma (n+1)) |d| ≤ max (|c| *sigma n) |d|:=
    max_le_max (mul_le_mul_of_nonneg_left hs (abs_nonneg c)) le_rfl
  unfold J
  calc
    _ ≤ (amplitude n*q^2)*max (|c| *sigma n) |d|:=
      mul_le_mul (amplitude_step_le hn) hm ((abs_nonneg d).trans (le_max_right _ _))
        (mul_nonneg (amplitude_pos _).le (sq_nonneg _))
    _=_:=by ring

lemma J_antitone (c d:ℝ):Antitone (fun n=>J (n+2) c d):=
  antitone_nat_of_succ_le (fun n=>by
    rw [show n+1+2=n+2+1 by omega]
    exact (J_step (by omega) c d).trans (by
      have h:0 ≤ J (n+2) c d:=mul_nonneg (amplitude_pos _).le ((abs_nonneg d).trans (le_max_right _ _))
      simpa using mul_le_mul_of_nonneg_left q2_lt_one.le h))

lemma J_sep {j k:ℕ} (hj:2 ≤ j) (hjk:j<k) (c d:ℝ):J k c d ≤ J j c d*q^2:=by
  have hk:j+1 ≤ k:=by omega
  have H:=J_antitone c d (show j+1-2 ≤ k-2 by omega)
  have h1:j+1-2+2=j+1:=by omega
  have h2:k-2+2=k:=by omega
  dsimp at H
  rw [h1,h2] at H
  exact H.trans (J_step hj c d)

lemma near_unique {A B c d:ℝ} (hcd:c≠0∨d≠0)
    {j k:ℕ} (hj:2 ≤ j) (hk:2 ≤ k)
    (h1:nearBlock A B c d j) (h2:nearBlock A B c d k):j=k:=by
  by_contra! Hne
  rcases lt_or_gt_of_ne Hne with H|H
  · have HJ:=J_sep hj H c d
    have hpos:=J_pos j hcd
    have HH:=mul_le_mul_of_nonneg_left (show 4*q^2<1/4 by norm_num [q]).le hpos.le
    have HH':4*J k c d<J j c d/4:=by
      have H': (J j c d)*(4*q^2)<J j c d*(1/4):=
        mul_lt_mul_of_pos_left (by norm_num [q]) hpos
      linarith
    unfold nearBlock at h1 h2
    linarith
  · have HJ:=J_sep hk H c d
    have hpos:=J_pos k hcd
    have HH':4*J j c d<J k c d/4:=by
      have H': (J k c d)*(4*q^2)<J k c d*(1/4):=
        mul_lt_mul_of_pos_left (by norm_num [q]) hpos
      linarith
    unfold nearBlock at h1 h2
    linarith

lemma ordinary_block_det {n:ℕ} (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    J n c d/2 ≤ |c*(B+amplitude n*sigma n)-d*(A+amplitude n)|:=by
  let w:=c*B-d*A
  let a:=amplitude n*(c*sigma n-d)
  have hpos:=J_pos n hcd
  have H:=ordinary_difference (sigma_pos n) h1
  have hlow:(9/10)*J n c d ≤ |a|:=by
    rw [show a=amplitude n*(c*sigma n-d) from rfl,abs_mul,abs_of_pos (amplitude_pos _)]
    unfold J
    have hh:=mul_le_mul_of_nonneg_left H.1 (amplitude_pos n).le
    linarith
  have hupp:|a| ≤ (11/10)*J n c d:=by
    rw [show a=amplitude n*(c*sigma n-d) from rfl,abs_mul,abs_of_pos (amplitude_pos _)]
    unfold J
    have hh:=mul_le_mul_of_nonneg_left H.2 (amplitude_pos n).le
    linarith
  have hf:c*(B+amplitude n*sigma n)-d*(A+amplitude n)=w+a:=by dsimp [w,a];ring
  rw [hf]
  have H1:=abs_sub_abs_le_abs_sub w (-a)
  have H2:=abs_sub_abs_le_abs_sub a (-w)
  rw [abs_neg,sub_neg_eq_add] at H1 H2
  rw [add_comm a w] at H2
  unfold nearBlock at h2
  push_neg at h2
  by_cases ht:J n c d/4 ≤ |w|
  · have H:=h2 ht
    linarith
  · have H:=lt_of_not_ge ht
    linarith

lemma ordinary_block_tail {n:ℕ} (hn:2 ≤ n) (s:word n) (A B c d:ℝ)
    (hcd:c≠0∨d≠0) (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    |tail s 0 n| *max |c| (|d| *t s) ≤ 
      |c*(B+amplitude n*sigma n)-d*(A+amplitude n)| *t s/4:=by
  rw [abs_of_nonneg (tail_nonneg _ _ _)]
  have hb:=ordinary_block_det A B c d hcd h1 h2
  have ht:tail s 0 n ≤ 3*amplitude n*sigma n*tau n*q^2:=by
    have H:=tail_bound s 0 n
    rw [delta_zero] at H
    linarith
  have hτ:=tau_le_t hn s
  have hgate:sigma n*tau n*max |c| (|d| *t s) ≤ t s*max (|c| *sigma n) |d|:=by
    rw [mul_max_of_nonneg _ _ (mul_nonneg (sigma_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · have H:sigma n*tau n*|c| ≤ t s*(|c| *sigma n):=by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (sigma_pos n).le (abs_nonneg c))
        nlinarith
      exact H.trans (le_max_left _ _)
    · have H:sigma n*tau n*(|d| *t s) ≤ t s*|d|:=by
        have H:=mul_le_one₀ (sigma_le_one n) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith
      exact H.trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right ht (le_trans (abs_nonneg c) (le_max_left |c| (|d| *t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*amplitude n*q^2 by
    exact mul_nonneg (mul_nonneg (by norm_num) (amplitude_pos _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hb (t_pos s).le
  have hq:3*q^2 ≤ 1/8:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (J_pos n hcd).le (t_pos s).le)
  unfold J at H3 H4
  nlinarith

theorem actual_ordinary_block_first {n:ℕ} (hn:2 ≤ n) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (h1:¬exception c d (sigma n)) (h2:¬nearBlock A B c d n):
    SimpleCover 3 (range (fun s:word n=>quotient s A B c d)):=by
  have hW: c*(B+amplitude n*sigma n)-d*(A+amplitude n)≠0:=
    abs_pos.mp ((half_pos (J_pos n hcd)).trans_le (ordinary_block_det A B c d hcd h1 h2))
  have H:=actual_first_order_cover (fun s:word n=>t s) (fun s=>tail s 0 n) (fun s=>t_pos s)
    (t_separated n) (A+amplitude n) (B+amplitude n*sigma n) c d hW
    (fun s=>ordinary_block_tail hn s A B c d hcd h1 h2)
  have hf:(fun s:word n=>(A+amplitude n+(B+amplitude n*sigma n)*t s+tail s 0 n)/(c+d*t s))=
    fun s:word n=>quotient s A B c d:=by
    funext s
    unfold quotient z
    congr 1
    ring
  rwa [hf] at H

def globalQ (A B c d:ℝ) (s:GlobalLeaf):ℝ:=quotient s.2 A B c d
def ordinaryLeaves (A B c d:ℝ):Set GlobalLeaf:=
  {s|¬exception c d (sigma s.1.val) ∧ ¬nearBlock A B c d s.1.val}
def exceptionalLeaves1 (c d:ℝ):Set GlobalLeaf:=
  {s|exception c d (sigma s.1.val)}
def exceptionalLeaves2 (A B c d:ℝ):Set GlobalLeaf:=
  {s|nearBlock A B c d s.1.val}

lemma leaf_block_image_subset (A B c d:ℝ) (n:ℕ) (U:Set GlobalLeaf)
    (hU:∀ s∈U,s.1.val=n):
    globalQ A B c d '' U⊆range (fun s:word n=>quotient s A B c d):=by
  rintro x ⟨⟨⟨m,hm⟩,s⟩,hu,rfl⟩
  have he:m=n:=hU _ hu
  subst m
  exact ⟨s,rfl⟩

theorem actual_ordinary_leaves_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 11 3 (globalQ A B c d '' ordinaryLeaves A B c d):=by
  let U:=ordinaryLeaves A B c d
  let F:=globalQ A B c d
  let T:=fun s:U=>timeOf s.val
  let E:=fun s:U=>heightOf s.val
  let g:=fun s:U=>s.val.1.val-2
  have hId:∀ s:U,g s+2=s.val.1.val:=fun s=>by dsimp [g];have H:=s.val.1.property;omega
  have he:∀ s:U,amplitude (g s+2)/2 ≤ |E s| ∧ |E s| ≤ 2*amplitude (g s+2):=by
    intro s
    rw [hId]
    change amplitude s.val.1.val/2 ≤ |z s.val.2| ∧ |z s.val.2| ≤ 2*amplitude s.val.1.val
    rw [abs_of_nonneg ((amplitude_pos _).le.trans (z_lower s.val.2))]
    exact ⟨(show amplitude s.val.1.val/2 ≤ amplitude s.val.1.val by linarith [amplitude_pos s.val.1.val]).trans (z_lower _),z_upper s.val.1.property _⟩
  have hGroup:∀ j:ℕ,SimpleCover 3 ((fun s:U=>F s.val) '' {s:U|g s=j}):=by
    intro j
    let V:Set U:={s|g s=j}
    by_cases h:V.Nonempty
    · obtain ⟨s,hs⟩:=h
      have hs':g s=j:=hs
      have he:s.val.1.val=j+2:=(hId s).symm.trans (by rw [hs'])
      have hE1:¬exception c d (sigma (j+2)):=by rw [←he];exact s.property.1
      have hE2:¬nearBlock A B c d (j+2):=by rw [←he];exact s.property.2
      apply simpleCover_mono (actual_ordinary_block_first (n:=j+2) (by omega) A B c d hcd hE1 hE2)
      rintro x ⟨u,hu,rfl⟩
      have hu':g u=j:=hu
      have H:u.val.1.val=j+2:=(hId u).symm.trans (by rw [hu'])
      exact leaf_block_image_subset A B c d (j+2) {u.val} (fun t ht=>by have hEq:t=u.val:=ht;rw [hEq];exact H) ⟨u.val,rfl,rfl⟩
    · change SimpleCover 3 ((fun s:U=>F s.val) '' V)
      rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simpleCover_empty 3
  have H:=actual_combine_groups T E g (fun j=>amplitude (j+2)) (fun j=>tau (j+2))
    A B c d hcd 3 (by norm_num)
    (fun i=>t_pos i.val.2) (fun i=>t_le_one i.val.2)
    (separated_subtype timeOf_separated U)
    (fun j=>amplitude_pos _) (fun j=>⟨tau_pos _,tau_le_one _⟩)
    actual_amplitude_sep (fun s=>by change tau (g s+2) ≤ t s.val.2;rw [hId];exact tau_le_t s.val.1.property s.val.2) he hGroup
  change SecondCover 11 3 (range (fun s:U=>F s.val)) at H
  rwa [range_subtype_image] at H

theorem actual_exceptional_leaves_one (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves1 c d):=by
  by_cases h:(exceptionalLeaves1 c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact exceptional_unique sigma_pos (fun _ _=>sigma_scales_sep) hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _

theorem actual_exceptional_leaves_two (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 24 3 (globalQ A B c d '' exceptionalLeaves2 A B c d):=by
  by_cases h:(exceptionalLeaves2 A B c d).Nonempty
  · obtain ⟨i,hi⟩:=h
    apply secondCover_mono (actual_block_cover i.1.property A B c d hcd)
    apply leaf_block_image_subset
    intro s hs
    exact near_unique hcd s.1.property i.1.property hs hi
  · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
    exact secondCover_empty _ _

/-- Full global 59-piece exact uniform order-two estimate before
undoing row operations, with three simple pieces in every annulus. -/
theorem actual_normalized_global_cover (A B c d:ℝ) (hcd:c≠0∨d≠0):
    SecondCover 59 3 (range (globalQ A B c d)):=by
  apply secondCover_mono (secondCover_union (secondCover_union (actual_ordinary_leaves_cover A B c d hcd)
    (actual_exceptional_leaves_one A B c d hcd)) (actual_exceptional_leaves_two A B c d hcd))
  rintro x ⟨s,rfl⟩
  by_cases h:exception c d (sigma s.1.val)
  · exact Or.inl (Or.inr ⟨s,h,rfl⟩)
  by_cases h':nearBlock A B c d s.1.val
  · exact Or.inr ⟨s,h',rfl⟩
  exact Or.inl (Or.inl ⟨s,⟨h,h'⟩,rfl⟩)

end Example
end
end Directional

end

/-! ## Directional.AnnularOrder -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Uniform finite-cardinality bottom and bounded many centered pieces
at every level, precisely the annular order convention in the source. -/
def AnnOrder : ℕ→ℕ→Set ℝ→Prop
  | 0,K,S =>S.encard ≤ (K:ℕ∞)
  | q+1,K,S =>∃ (P:Fin K→Set ℝ) (a:Fin K→ℝ),
    S⊆⋃ i,P i ∧ ∀ (i:Fin K) (j:ℤ),AnnOrder q K (P i∩annulus (a i) j)

lemma annOrder_monoSet {q K:ℕ} {S T:Set ℝ} (h:AnnOrder q K T) (hST:S⊆T):
    AnnOrder q K S:=by
  cases q with
  |zero=>exact (encard_le_encard hST).trans h
  |succ q=>obtain ⟨P,a,hT,hP⟩:=h;exact ⟨P,a,hST.trans hT,hP⟩

lemma annOrder_empty (q K:ℕ):AnnOrder q K (∅:Set ℝ):=by
  induction q with
  |zero=>simp [AnnOrder]
  |succ q ih=>
    exact ⟨fun _=>∅,fun _=>0,empty_subset _,fun i j=>by simpa using ih⟩

lemma annOrder_monoBound (q:ℕ) {K L:ℕ} {S:Set ℝ} (hKL:K ≤ L) (h:AnnOrder q K S):
    AnnOrder q L S:=by
  induction q generalizing S with
  |zero=>exact h.trans (ENat.coe_le_coe.mpr hKL)
  |succ q ih=>
    obtain ⟨P,a,hP,ha⟩:=h
    let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
    let b:Fin L→ℝ:=fun i=>if hi:i.val<K then a ⟨i.val,hi⟩ else 0
    refine ⟨Q,b,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hP hx)
      exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩
    · intro i j
      by_cases hi:i.val<K
      · simp only [Q,b,hi,dif_pos]
        exact ih (ha _ _)
      · simpa [Q,b,hi] using annOrder_empty q L

lemma annOrder_union (q:ℕ) {K L:ℕ} {S T:Set ℝ} (hS:AnnOrder q K S) (hT:AnnOrder q L T):
    AnnOrder q (K+L) (S∪T):=by
  cases q with
  |zero=>
    change (S∪T).encard ≤ ((K+L:ℕ):ℕ∞)
    rw [ENat.coe_add]
    exact (encard_union_le S T).trans (add_le_add hS hT)
  |succ q=>
    obtain ⟨P,a,hSP,hP⟩:=hS
    obtain ⟨Q,b,hTQ,hQ⟩:=hT
    let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
    let c:Fin (K+L)→ℝ:=Fin.addCases a b
    refine ⟨R,c,?_,?_⟩
    · intro x hx
      rcases hx with hs|ht
      · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
        exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
      · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
        exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩
    · intro i
      refine Fin.addCases (fun r j=>?_) (fun r j=>?_) i
      · simpa [R,c] using annOrder_monoBound q (show K ≤ K+L by omega) (hP r j)
      · simpa [R,c] using annOrder_monoBound q (show L ≤ K+L by omega) (hQ r j)

lemma annOrder_finiteUnion (q K M:ℕ) (F:Fin M→Set ℝ) (hF:∀ i,AnnOrder q K (F i)):
    AnnOrder q (M*K) (⋃ i,F i):=by
  induction M with
  |zero=>simpa using annOrder_empty q 0
  |succ M ih=>
    rw [Nat.succ_mul,add_comm]
    have h:=annOrder_union q (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ))
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he]
    exact h

lemma annOrder_promote (q:ℕ) {K:ℕ} (hK:1 ≤ K) {S:Set ℝ} (h:AnnOrder q K S):AnnOrder (q+1) K S:=by
  let P:Fin K→Set ℝ:=fun _=>S
  exact ⟨P,fun _=>0,fun _ hx=>mem_iUnion.mpr ⟨⟨0,by omega⟩,hx⟩,
    fun _ _=>annOrder_monoSet h inter_subset_left⟩

lemma annOrder_subsingleton (q:ℕ) {K:ℕ} (hK:1 ≤ K) {S:Set ℝ} (h:S.Subsingleton):AnnOrder q K S:=by
  induction q with
  |zero=>exact (encard_le_one_iff_subsingleton.mpr h).trans (ENat.coe_le_coe.mpr hK)
  |succ q ih=>exact annOrder_promote q hK ih

lemma simpleCover_annOrder {K L:ℕ} {S:Set ℝ} (hK:1 ≤ L) (hKL:K ≤ L) (h:SimpleCover K S):
    AnnOrder 1 L S:=by
  obtain ⟨P,hP,hS⟩:=simpleCover_pad h hKL
  choose a ha using hP
  exact ⟨P,a,hS,fun i j=>annOrder_subsingleton 0 hK (ha i j)⟩

lemma secondCover_annOrder {K M L:ℕ} {S:Set ℝ} (hL:1 ≤ L) (hKL:K ≤ L) (hML:M ≤ L)
    (h:SecondCover K M S):AnnOrder 2 L S:=by
  obtain ⟨P,hP,hS⟩:=h
  choose a ha using hP
  let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
  let b:Fin L→ℝ:=fun i=>if hi:i.val<K then a ⟨i.val,hi⟩ else 0
  refine ⟨Q,b,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩
  · intro i j
    by_cases hi:i.val<K
    · simp only [Q,b,hi,dif_pos]
      exact simpleCover_annOrder hL hML (ha _ _)
    · simpa [Q,b,hi] using annOrder_empty 1 L

lemma annulus_exists (a x:ℝ) (hne:x≠a):∃ j:ℤ,x∈annulus a j:=
  exists_mem_Ico_zpow (abs_pos.mpr (sub_ne_zero.mpr hne)) (show (1:ℝ)<2 by norm_num)

lemma annulus_unique {a x:ℝ} {j k:ℤ} (hj:x∈annulus a j) (hk:x∈annulus a k):j=k:=by
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have H:(2:ℝ)^(j+1) ≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) hj.2
  · have H:(2:ℝ)^(k+1) ≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hj.1)) hk.2

/-- Any positive radius interval [r,16r] lies in at most six old
dyadic annuli, independently of the radius or the center. -/
lemma annulus_band_six (a r:ℝ) (hr:0<r):
    ∃ j:Fin 6→ℤ,{x|r ≤ |x-a| ∧ |x-a| ≤ 16*r}⊆⋃ i,annulus a (j i):=by
  obtain ⟨j,hj⟩:=exists_mem_Ico_zpow hr (show (1:ℝ)<2 by norm_num)
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hx
  have hxne:x≠a:=by intro he;have H:=hx.1;rw [he,sub_self,abs_zero] at H;linarith
  obtain ⟨k,hk⟩:=annulus_exists a x hxne
  have hlow:j ≤ k:=by
    by_contra! h
    have H:(2:ℝ)^(k+1) ≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans (hj.1.trans hx.1))) hk.2
  have hu:r*16<(2:ℝ)^(j+5):=by
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)]
    norm_num
    have H:=mul_lt_mul_of_pos_right hj.2 (by norm_num:0<(16:ℝ))
    rw [zpow_add_one₀ (by norm_num:(2:ℝ)≠0)] at H
    linarith
  have hhigh:k ≤ j+5:=by
    by_contra! h
    have H:(2:ℝ)^(j+5) ≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) ((by linarith [hx.2]:|x-a| ≤ r*16).trans_lt hu)
  let i:Fin 6:=⟨Int.toNat (k-j),by omega⟩
  have he:j+(i.val:ℤ)=k:=by dsimp [i];omega
  exact mem_iUnion.mpr ⟨i,by change x∈annulus a (j+(i.val:ℤ));rw [he];exact hk⟩

lemma annOrder_countable (q K:ℕ) {S:Set ℝ} (h:AnnOrder q K S):S.Countable:=by
  induction q generalizing S with
  |zero=>exact (encard_le_coe_iff.mp h).1.countable
  |succ q ih=>
    obtain ⟨P,a,hS,hP⟩:=h
    apply (countable_iUnion (fun i=>?_)).mono hS
    have H: P i⊆{a i}∪⋃ j:ℤ,P i∩annulus (a i) j:=by
      intro x hx
      by_cases he:x=a i
      · exact Or.inl he
      · obtain ⟨j,hj⟩:=annulus_exists (a i) x he
        exact Or.inr (mem_iUnion.mpr ⟨j,hx,hj⟩)
    exact ((countable_singleton _).union (countable_iUnion (fun j=>ih (hP i j)))).mono H

end
end Directional

end

/-! ## Directional.AnnularTransport -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

/-- Uniform pullback of every new distance annulus into at most six
old annuli, on three pieces. The domain permits deletion of a pole. -/
def AnnularTransport (f:ℝ→ℝ) (D:Set ℝ):Prop:=
  ∀ a:ℝ,∃ (P:Fin 3→Set ℝ) (b:Fin 3→ℝ),D⊆⋃ i,P i ∧
    ∀ (i:Fin 3) (j:ℤ),∃ k:Fin 6→ℤ,
      {x|x∈D ∧ x∈P i ∧ f x∈annulus (b i) j}⊆⋃ r,annulus a (k r)

def transportBound :ℕ→ℕ→ℕ
  | 0,K=>K
  | q+1,K=>K*3+6*transportBound q K

/-- Generic recursively uniform annular-order transfer.
No assumptions on a transformed set's shape beyond the actual
annulus pullback containment. -/
theorem annOrder_transport (f:ℝ→ℝ) (D:Set ℝ) (hT:AnnularTransport f D)
    (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S):
    AnnOrder q (transportBound q K) (f '' (S∩D)):=by
  induction q generalizing S with
  |zero=>
    change (f '' (S∩D)).encard ≤ (K:ℕ∞)
    exact (encard_image_le f _).trans ((encard_le_encard inter_subset_left).trans hS)
  |succ q ih=>
    classical
    obtain ⟨P,a,hPS,hP⟩:=hS
    choose R b hR hPull using fun i:Fin K=>hT (a i)
    let C:Fin (K*3)≃Fin K×Fin 3:=finProdFinEquiv.symm
    let Q:Fin (K*3)→Set ℝ:=fun i=>f '' (P (C i).1∩D∩R (C i).1 (C i).2)
    let c:Fin (K*3)→ℝ:=fun i=>b (C i).1 (C i).2
    let L:=transportBound (q+1) K
    let Q':Fin L→Set ℝ:=fun i=>if hi:i.val<K*3 then Q ⟨i.val,hi⟩ else ∅
    let c':Fin L→ℝ:=fun i=>if hi:i.val<K*3 then c ⟨i.val,hi⟩ else 0
    have hL:K*3 ≤ L:=by simp [L,transportBound]
    refine ⟨Q',c',?_,?_⟩
    · rintro y ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hPS hx.1)
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hR i hx.2)
      let m:=C.symm (i,j)
      have hm:C m=(i,j):=C.apply_symm_apply _
      refine mem_iUnion.mpr ⟨⟨m.val,lt_of_lt_of_le m.isLt hL⟩,?_⟩
      simp only [Q',dif_pos m.isLt,Q,hm]
      exact ⟨x,⟨⟨hi,hx.2⟩,hj⟩,rfl⟩
    · intro m j
      by_cases hm:m.val<K*3
      · let i:=C ⟨m.val,hm⟩
        obtain ⟨k,hk⟩:=hPull i.1 i.2 j
        let F:Fin 6→Set ℝ:=fun r=>f '' ((P i.1∩annulus (a i.1) (k r))∩D)
        have hF:∀ r,AnnOrder q (transportBound q K) (F r):=fun r=>ih (hP i.1 (k r))
        have HU:=annOrder_finiteUnion q (transportBound q K) 6 F hF
        have hB:6*transportBound q K ≤ L:=by simp [L,transportBound]
        apply annOrder_monoSet (annOrder_monoBound q hB HU)
        simp only [Q',c',dif_pos hm,Q,c]
        change f '' (P i.1∩D∩R i.1 i.2)∩annulus (b i.1 i.2) j⊆⋃ r,F r
        rintro y ⟨⟨x,hx,rfl⟩,hy⟩
        obtain ⟨r,hr⟩:=mem_iUnion.mp (hk ⟨hx.1.2,hx.2,hy⟩)
        exact mem_iUnion.mpr ⟨r,⟨x,⟨⟨hx.1.1,hr⟩,hx.1.2⟩,rfl⟩⟩
      · simpa [Q',c',hm] using annOrder_empty q L

def affineMap (u v:ℝ) (x:ℝ):ℝ:=u+v*x
lemma affine_annular_transport (u v:ℝ) (hv:v≠0):
    AnnularTransport (affineMap u v) univ:=by
  intro a
  refine ⟨fun _=>univ,fun _=>affineMap u v a,fun x _=>mem_iUnion.mpr ⟨0,mem_univ x⟩,?_⟩
  intro i j
  let r:ℝ:=(2:ℝ)^j/|v|
  have hr:0<r:=div_pos (zpow_pos (by norm_num) _) (abs_pos.mpr hv)
  obtain ⟨k,hk⟩:=annulus_band_six a r hr
  refine ⟨k,fun x hx=>hk ?_⟩
  have H:|affineMap u v x-affineMap u v a|=|v| *|x-a|:=by
    unfold affineMap
    rw [show u+v*x-(u+v*a)=v*(x-a) by ring,abs_mul]
  have h1:=hx.2.2.1
  have h2:=annulus_upper hx.2.2
  rw [H] at h1 h2
  change r ≤ |x-a| ∧ |x-a| ≤ 16*r
  constructor
  · exact (div_le_iff₀ (abs_pos.mpr hv)).mpr (by linarith)
  · have HH:|x-a| ≤ 2*r:=by
      dsimp [r]
      rw [←mul_div_assoc]
      exact (le_div_iff₀ (abs_pos.mpr hv)).mpr (by linarith)

    linarith

end
end Directional

end

/-! ## Directional.AnnularReciprocal -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def reciprocalMap (p x:ℝ):ℝ:=1/(x-p)
def poleDomain (p:ℝ):Set ℝ:={x|x≠p}

lemma reciprocal_abs (p x:ℝ):|reciprocalMap p x|=1/|x-p|:=by
  unfold reciprocalMap;rw [abs_div,abs_one]

lemma reciprocal_diff_abs {p x a:ℝ} (hx:x≠p) (ha:a≠p):
    |reciprocalMap p x-reciprocalMap p a|=|x-a| /(|x-p| *|a-p|):=by
  unfold reciprocalMap
  rw [show 1/(x-p)-1/(a-p)=(a-x)/((x-p)*(a-p)) by field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr ha] <;> ring,
    abs_div,abs_mul,abs_sub_comm a x]

lemma radius_near (p a x:ℝ) (hx:|x-a| ≤ |a-p| /2):
    |a-p| /2 ≤ |x-p| ∧ |x-p| ≤ 3*|a-p| /2:=by
  have h1:=abs_sub_abs_le_abs_sub (a-p) (a-x)
  rw [show a-p-(a-x)=x-p by ring,abs_sub_comm a x] at h1
  have h2:=abs_add_le (x-a) (a-p)
  rw [show x-a+(a-p)=x-p by ring] at h2
  constructor <;> linarith

lemma radius_far (p a x:ℝ) (hx:2*|a-p| ≤ |x-a|):
    |x-a| /2 ≤ |x-p| ∧ |x-p| ≤ 3*|x-a| /2:=by
  have h1:=abs_sub_abs_le_abs_sub (x-a) (p-a)
  rw [show x-a-(p-a)=x-p by ring,abs_sub_comm p a] at h1
  have h2:=abs_add_le (x-a) (a-p)
  rw [show x-a+(a-p)=x-p by ring] at h2
  constructor <;> linarith

lemma near_radius_pull {p a x s:ℝ} (hs:0<s) (hx:x≠p) (ha:a≠p)
    (hnear:|x-a| ≤ |a-p| /2)
    (hlo:s ≤ |reciprocalMap p x-reciprocalMap p a|)
    (hhi:|reciprocalMap p x-reciprocalMap p a|<2*s):
    let r:=s*(|a-p|^2/2)
    r ≤ |x-a| ∧ |x-a| ≤ 16*r:=by
  dsimp
  have hb:0 < |a-p|:=abs_pos.mpr (sub_ne_zero.mpr ha)
  have hd:0 < |x-p|:=abs_pos.mpr (sub_ne_zero.mpr hx)
  have hdp:0 < |x-p| *|a-p|:=mul_pos hd hb
  have H:=radius_near p a x hnear
  rw [reciprocal_diff_abs hx ha] at hlo hhi
  have h1: s*(|x-p| *|a-p|) ≤ |x-a|:=(le_div_iff₀ hdp).mp hlo
  have h2: |x-a|<(2*s)*(|x-p| *|a-p|):=(div_lt_iff₀ hdp).mp hhi
  have h3:=mul_le_mul_of_nonneg_right H.1 hb.le
  have h4:=mul_le_mul_of_nonneg_right H.2 hb.le
  constructor
  · have HH:=mul_le_mul_of_nonneg_left h3 hs.le
    nlinarith
  · have HH:=mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*s by positivity)
    nlinarith [mul_nonneg hs.le (sq_nonneg |a-p|)]

lemma far_radius_pull {p a x s:ℝ} (hs:0<s) (hx:x≠p)
    (hfar:2*|a-p| ≤ |x-a|)
    (hlo:s ≤ |reciprocalMap p x-0|)
    (hhi:|reciprocalMap p x-0|<2*s):
    let r:=1/(3*s)
    r ≤ |x-a| ∧ |x-a| ≤ 16*r:=by
  dsimp
  have hd:0 < |x-p|:=abs_pos.mpr (sub_ne_zero.mpr hx)
  have H:=radius_far p a x hfar
  rw [sub_zero,reciprocal_abs] at hlo hhi
  have h1:s*|x-p| ≤ 1:=(le_div_iff₀ hd).mp hlo
  have h2:1<(2*s)*|x-p|:=(div_lt_iff₀ hd).mp hhi
  constructor
  · apply (div_le_iff₀ (by positivity:0<3*s)).mpr
    have hh:=mul_le_mul_of_nonneg_left H.2 (show 0 ≤ 2*s by positivity)
    nlinarith
  · rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity:0<3*s)).mpr
    have hh:=mul_le_mul_of_nonneg_left H.1 hs.le
    nlinarith

/-- Reciprocal map with pole removed, actual near/far/intermediate
pieces. This is the source inversion proof with uniform six-annulus
budget, even as the old center approaches the pole. -/
theorem reciprocal_annular_transport (p:ℝ):
    AnnularTransport (reciprocalMap p) (poleDomain p):=by
  intro a
  by_cases ha:a=p
  · refine ⟨fun _=>univ,fun _=>0,fun x _=>mem_iUnion.mpr ⟨0,mem_univ x⟩,?_⟩
    intro i j
    let s:ℝ:=(2:ℝ)^j
    have hs:0<s:=zpow_pos (by norm_num) _
    obtain ⟨k,hk⟩:=annulus_band_six a (1/(3*s)) (by positivity)
    refine ⟨k,fun x hx=>hk ?_⟩
    have hfar:2*|a-p| ≤ |x-a|:=by rw [ha,sub_self,abs_zero,mul_zero];exact abs_nonneg _
    exact far_radius_pull hs hx.1 hfar hx.2.2.1 (annulus_upper hx.2.2)
  · let near:Set ℝ:={x| |x-a| ≤ |a-p| /2}
    let far:Set ℝ:={x|2*|a-p| ≤ |x-a|}
    let mid:Set ℝ:=(near∪far)ᶜ
    let P:Fin 3→Set ℝ:=![near,far,mid]
    let b:Fin 3→ℝ:=![reciprocalMap p a,0,0]
    refine ⟨P,b,?_,?_⟩
    · intro x hx
      by_cases hn:x∈near
      · exact mem_iUnion.mpr ⟨0,hn⟩
      · by_cases hf:x∈far
        · exact mem_iUnion.mpr ⟨1,hf⟩
        · exact mem_iUnion.mpr ⟨2,fun H=>H.elim hn hf⟩
    · intro i j
      let s:ℝ:=(2:ℝ)^j
      have hs:0<s:=zpow_pos (by norm_num) _
      have hb:0 < |a-p|:=abs_pos.mpr (sub_ne_zero.mpr ha)
      fin_cases i
      · let r:=s*(|a-p|^2/2)
        have hr:0<r:=by dsimp [r];positivity
        obtain ⟨k,hk⟩:=annulus_band_six a r hr
        refine ⟨k,fun x hx=>hk ?_⟩
        exact near_radius_pull hs hx.1 ha hx.2.1 hx.2.2.1 (annulus_upper hx.2.2)
      · obtain ⟨k,hk⟩:=annulus_band_six a (1/(3*s)) (by positivity)
        refine ⟨k,fun x hx=>hk ?_⟩
        exact far_radius_pull hs hx.1 hx.2.1 hx.2.2.1 (annulus_upper hx.2.2)
      · obtain ⟨k,hk⟩:=annulus_band_six a (|a-p| /2) (by positivity)
        refine ⟨k,fun x hx=>hk ?_⟩
        have h1:|a-p| /2 ≤ |x-a|:=le_of_lt (lt_of_not_ge (fun H=>hx.2.1 (Or.inl H)))
        have h2:|x-a|<2*|a-p|:=lt_of_not_ge (fun H=>hx.2.1 (Or.inr H))
        exact ⟨h1,by linarith⟩

end
end Directional

end

/-! ## Directional.AnnularFractional -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1600000

lemma transportBound_ge (q K:ℕ):K ≤ transportBound q K:=by
  cases q with
  |zero=>rfl
  |succ q=>simp only [transportBound];omega

def fractionalMap (a b c d x:ℝ):ℝ:=(a+b*x)/(c+d*x)
def fractionalDomain (c d:ℝ):Set ℝ:={x|c+d*x≠0}

lemma annOrder_affine (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S) (hK:1 ≤ K)
    (a b:ℝ):AnnOrder q (transportBound q K) (affineMap a b '' S):=by
  by_cases hb:b=0
  · apply annOrder_subsingleton q (hK.trans (transportBound_ge q K))
    rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
    simp [affineMap,hb]
  · have H:=annOrder_transport (affineMap a b) univ (affine_annular_transport a b hb) q K hS
    simpa using H

theorem annOrder_fractional (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S) (hK:1 ≤ K)
    (a b c d:ℝ):
    AnnOrder q (transportBound q (transportBound q K))
      (fractionalMap a b c d '' (S∩fractionalDomain c d)):=by
  by_cases hd:d=0
  · by_cases hc:c=0
    · have he:S∩fractionalDomain c d=∅:=by ext x;simp [fractionalDomain,hc,hd]
      rw [he,image_empty]
      exact annOrder_empty _ _
    · have hf:fractionalMap a b c d=affineMap (a/c) (b/c):=by
        funext x
        unfold fractionalMap affineMap
        rw [hd,zero_mul,add_zero]
        field_simp [hc] <;> ring
      rw [hf]
      apply annOrder_monoBound q (transportBound_ge q (transportBound q K))
      exact annOrder_affine q K (annOrder_monoSet hS inter_subset_left) hK _ _
  · let p:ℝ:= -c/d
    let u:ℝ:=b/d
    let v:ℝ:=(a*d-b*c)/d^2
    have hD:fractionalDomain c d=poleDomain p:=by
      ext x
      change (c+d*x≠0)↔(x≠p)
      unfold p
      constructor
      · intro h he
        apply h
        rw [he]
        field_simp [hd] <;> ring
      · intro h he
        apply h
        apply (eq_div_iff hd).mpr
        linarith
    have hf:∀ x∈fractionalDomain c d,fractionalMap a b c d x=affineMap u v (reciprocalMap p x):=by
      intro x hx
      have hxp:x-p≠0:=sub_ne_zero.mpr ((show x∈poleDomain p by rw [←hD];exact hx))
      have hxd:c+d*x≠0:=hx
      unfold fractionalMap affineMap reciprocalMap
      dsimp [p,u,v] at *
      rw [show x-(-c/d)=(c+d*x)/d by field_simp [hd] <;> ring]
      have H : x*d+c≠0 := by rw [mul_comm x d,add_comm]; exact hxd
      have H' : d*x+c≠0 := by rw [add_comm]; exact hxd
      field_simp [hd,hxd,H,H'] <;> ring_nf <;> field_simp [H,hxd,H'] <;> ring
    have H:=annOrder_transport (reciprocalMap p) (poleDomain p) (reciprocal_annular_transport p) q K hS
    have H':=annOrder_affine q (transportBound q K) H (hK.trans (transportBound_ge q K)) u v
    apply annOrder_monoSet H'
    rintro y ⟨x,hx,rfl⟩
    exact ⟨reciprocalMap p x,⟨x,⟨hx.1,hD ▸ hx.2⟩,rfl⟩,(hf x hx.2).symm⟩

/-- Range of the normalized scalar values, restricted to the actual
nonzero denominator, then passed through any fractional linear map.
Uniform bound independent of the determinant and coefficient scales. -/
theorem annOrder_fractional_range {I:Type*} (q K:ℕ) (t:I→ℝ)
    (ht:AnnOrder q K (range t)) (hK:1 ≤ K) (a b c d:ℝ):
    AnnOrder q (transportBound q (transportBound q K))
      ((fun x=>fractionalMap a b c d (t x)) '' {x|c+d*t x≠0}):=by
  apply annOrder_monoSet (annOrder_fractional q K ht hK a b c d)
  rintro y ⟨x,hx,rfl⟩
  exact ⟨t x,⟨⟨x,rfl⟩,hx⟩,rfl⟩

end
end Directional

end

/-! ## Directional.ExampleProjective -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def largeBound:ℕ:=transportBound 2 (transportBound 2 59)
lemma largeBound_pos:1 ≤ largeBound:=by
  exact (show 1 ≤ 59 by norm_num).trans ((transportBound_ge 2 59).trans (transportBound_ge 2 _))

lemma time_annOrder:AnnOrder 2 59 (range timeOf):=by
  have H:=simple_from_distances timeOf timeOf 0 1 (by norm_num)
    (fun i=>t_pos _) timeOf_separated (fun i=>by
      have ht:0<timeOf i:=t_pos i.2
      rw [sub_zero,abs_of_pos ht]
      constructor <;> linarith [t_pos i.2])
  exact annOrder_promote 1 (by norm_num) (simpleCover_annOrder (by norm_num) (by norm_num:1 ≤ 59) (simpleCover_one H))

lemma normalized_annOrder (A B c d:ℝ) (hcd:c≠0∨d≠0):
    AnnOrder 2 59 (range (globalQ A B c d)):=
  secondCover_annOrder (by norm_num) le_rfl (by norm_num) (actual_normalized_global_cover A B c d hcd)

def rawLinear (a b c:ℝ) (i:GlobalLeaf):ℝ:=a+b*timeOf i+c*heightOf i
def rawQuot (a b c d e f:ℝ):Set ℝ:=
  (fun i:GlobalLeaf=>rawLinear a b c i/rawLinear d e f i) '' {i|rawLinear d e f i≠0}

lemma rawQuot_sub_singleton {a b c d e f w:ℝ}
    (h:∀ i:GlobalLeaf,rawLinear d e f i≠0 → rawLinear a b c i/rawLinear d e f i=w):
    rawQuot a b c d e f⊆{w}:=by
  rintro x ⟨i,hi,rfl⟩
  exact h i hi

/-- Arbitrary real quotient coefficients, including vanishing original
and normalized denominators. The uniform bound is independent of
row operations. -/
theorem actual_raw_projective_cover (a b c d e f:ℝ):
    AnnOrder 2 (largeBound+1) (rawQuot a b c d e f):=by
  by_cases hc:c=0
  · by_cases hf:f=0
    · have H:=annOrder_fractional_range 2 59 timeOf time_annOrder (by norm_num) a b d e
      have hS:rawQuot a b c d e f⊆
          (fun i:GlobalLeaf=>fractionalMap a b d e (timeOf i)) '' {i|d+e*timeOf i≠0}:=by
        rintro x ⟨i,hi,rfl⟩
        refine ⟨i,?_,?_⟩
        · simpa [rawLinear,hf] using hi
        · simp [rawLinear,hc,hf,fractionalMap]
      exact annOrder_monoBound _ (by omega:largeBound ≤ largeBound+1) (annOrder_monoSet H hS)
    · by_cases hab:a=0∧b=0
      · apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={0}) subsingleton_singleton)
        apply rawQuot_sub_singleton
        intro i hi
        simp [rawLinear,hc,hab.1,hab.2]
      · have hab':a≠0∨b≠0:=by by_contra! H;exact hab H
        let T:=globalQ (d/f) (e/f) a b
        have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hab'
        have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 1 0 0 f
        have H0:AnnOrder 2 1 ({0}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
        apply annOrder_monoSet (annOrder_union 2 H H0)
        rintro x ⟨i,hi,rfl⟩
        change rawLinear d e f i≠0 at hi
        by_cases hD:rawLinear a b c i=0
        · apply Or.inr
          change rawLinear a b c i/rawLinear d e f i=0
          rw [hD,zero_div]
        · apply Or.inl
          have hD':a+b*timeOf i≠0:=by simpa [rawLinear,hc] using hD
          have hT_eq:T i=rawLinear d e f i/(f*(a+b*timeOf i)):=by
            have h0:f*(a+b*timeOf i)≠0:=mul_ne_zero hf hD'
            change (d/f+e/f*timeOf i+heightOf i)/(a+b*timeOf i)=_
            unfold rawLinear
            field_simp [hf,hD',h0] <;> ring
          have hU:f*T i≠0:=by rw [hT_eq,mul_ne_zero_iff];exact ⟨hf,div_ne_zero hi (mul_ne_zero hf hD')⟩
          refine ⟨i,by simpa using hU,?_⟩
          change fractionalMap 1 0 0 f (T i)=rawLinear a b c i/rawLinear d e f i
          unfold fractionalMap
          rw [zero_mul,add_zero,zero_add,hT_eq]
          have hF:rawLinear d e f i≠0:=hi
          unfold rawLinear at *
          rw [hc,zero_mul,add_zero]
          field_simp [hf,hF,hD',mul_ne_zero hf hD'] <;> ring
  · let C:=d-f*(a/c)
    let D:=e-f*(b/c)
    by_cases hCD:C=0∧D=0
    · have heq:∀ i:GlobalLeaf,rawLinear d e f i=(f/c)*rawLinear a b c i:=by
        intro i
        have h1:d=f*(a/c):=sub_eq_zero.mp hCD.1
        have h2:e=f*(b/c):=sub_eq_zero.mp hCD.2
        unfold rawLinear
        rw [h1,h2]
        field_simp [hc] <;> ring
      apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={c/f}) subsingleton_singleton)
      apply rawQuot_sub_singleton
      intro i hi
      have hf:f≠0:=by intro h;apply hi;rw [heq,h,zero_div,zero_mul]
      have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,h,mul_zero]
      rw [heq]
      field_simp [hf,hc,hN] <;> ring
    · have hCD':C≠0∨D≠0:=by by_contra! H;exact hCD H
      let T:=globalQ (a/c) (b/c) C D
      have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hCD'
      have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 0 c 1 f
      have H0:AnnOrder 2 1 ({c/f}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
      apply annOrder_monoSet (annOrder_union 2 H H0)
      rintro x ⟨i,hi,rfl⟩
      change rawLinear d e f i≠0 at hi
      have heq:rawLinear d e f i=C+D*timeOf i+(f/c)*rawLinear a b c i:=by
        unfold rawLinear
        dsimp [C,D]
        field_simp [hc] <;> ring
      by_cases hD:C+D*timeOf i=0
      · apply Or.inr
        have hF:f≠0:=by intro h;apply hi;rw [heq,hD,h,zero_div,zero_mul,add_zero]
        have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,hD,h,mul_zero,add_zero]
        change rawLinear a b c i/rawLinear d e f i=c/f
        rw [heq,hD,zero_add]
        field_simp [hc,hF,hN] <;> ring
      · apply Or.inl
        have hT_eq:T i=rawLinear a b c i/(c*(C+D*timeOf i)):=by
          change (a/c+b/c*timeOf i+heightOf i)/(C+D*timeOf i)=_
          unfold rawLinear
          field_simp [hc,hD,mul_ne_zero hc hD] <;> ring
        have hden:1+f*T i=rawLinear d e f i/(C+D*timeOf i):=by
          rw [hT_eq,heq]
          field_simp [hc,hD,mul_ne_zero hc hD] <;> ring
        refine ⟨i,by change 1+f*T i≠0;rw [hden];exact div_ne_zero hi hD,?_⟩
        change fractionalMap 0 c 1 f (T i)=rawLinear a b c i/rawLinear d e f i
        unfold fractionalMap
        rw [zero_add,hden,hT_eq]
        field_simp [hc,hD,hi,mul_ne_zero hc hD] <;> ring

def quotientOfForms {D:ℕ} (hD:3 ≤ D) (L H:Form (EVec D)):Set ℝ:=
  {r|∃ u∈directions hD,H u≠0 ∧ r=L u/H u}

lemma rawVec_form {D n:ℕ} (hD:3 ≤ D) (L:Form (EVec D)) (s:word n):
    L (rawVec s)=L (firstAxis hD)+L (EuclideanSpace.single (yIndex hD) 1)*t s+
      L (EuclideanSpace.single (zIndex hD) 1)*z s:=by
  rw [rawVec_decomp hD s]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem actual_all_forms_annOrder {D:ℕ} (hD:3 ≤ D) (L H:Form (EVec D)):
    AnnOrder 2 (largeBound+1) (quotientOfForms hD L H):=by
  let a:=L (firstAxis hD)
  let b:=L (EuclideanSpace.single (yIndex hD) 1)
  let c:=L (EuclideanSpace.single (zIndex hD) 1)
  let d:=H (firstAxis hD)
  let e:=H (EuclideanSpace.single (yIndex hD) 1)
  let f:=H (EuclideanSpace.single (zIndex hD) 1)
  apply annOrder_monoSet (actual_raw_projective_cover a b c d e f)
  rintro r ⟨u,hu,hH,hr⟩
  obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hu
  let i:GlobalLeaf:=⟨n,s⟩
  have hL:rawLinear a b c i=L (rawVec s):=(rawVec_form hD L s).symm
  have hR:rawLinear d e f i=H (rawVec s):=(rawVec_form hD H s).symm
  have hraw:H (rawVec s)≠0:=by
    intro he
    apply hH
    simp [direction,tubeUnitAxis,map_smul,he]
  refine ⟨i,by change rawLinear d e f i≠0;rw [hR];exact hraw,?_⟩
  change rawLinear a b c i/rawLinear d e f i = r
  rw [hL,hR,hr]
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s),hraw]

end Example
end
end Directional

end

/-! ## Directional.CompleteGapCore -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
attribute [local instance] Classical.propDecidable

def BoundedReal (S:Set ℝ):Prop:=∃ M:ℝ,∀ x∈S,|x| ≤ M
def sideSign (side:Bool):ℝ:=if side then 1 else -1
def oneSide (a:ℝ) (side:Bool):Set ℝ:={x|0<(x-a)*sideSign side}
def geoRadius (b:ℝ) (j:ℕ):ℝ:=b*(1/2:ℝ)^j
def geoPoint (a b:ℝ) (side:Bool) (j:ℕ):ℝ:=a+sideSign side*geoRadius b j
def geoGap (a b:ℝ) (side:Bool) (j:ℕ):Set ℝ:=
  {x|x∈oneSide a side ∧ geoRadius b (j+1)< |x-a| ∧ |x-a|<geoRadius b j}
def strictSide (a b:ℝ) (side:Bool):Set ℝ:={x|x∈oneSide a side ∧ |x-a|<b}

/-- Stronger, one-sided monotone, endpoint-avoiding version of the
source complete-gap convention, with exact lacunarity ratio 1/2. -/
def GapClass :ℕ→Set ℝ→Prop
  | 0,S=>S.Subsingleton
  | q+1,S=>∃ (a b:ℝ) (side:Bool),0<b ∧ S⊆strictSide a b side ∧
    (∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j) ∧
    ∀ j:ℕ,GapClass q (S∩geoGap a b side j)

def GapCover (q K:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,GapClass q (P i)) ∧ S⊆⋃ i,P i

lemma radius_pos {b:ℝ} (hb:0<b) (j:ℕ):0<geoRadius b j:=mul_pos hb (by positivity)
lemma radius_succ (b:ℝ) (j:ℕ):geoRadius b (j+1)=geoRadius b j/2:=by
  simp [geoRadius,pow_succ];ring
lemma radius_antitone {b:ℝ} (hb:0 ≤ b):Antitone (geoRadius b):=
  fun j k h=>mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hb
lemma radius_tendsto (b:ℝ):Tendsto (geoRadius b) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>b*(1/2:ℝ)^n) atTop (𝓝 (b*0)):=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  change Tendsto (fun n:ℕ=>b*(1/2:ℝ)^n) atTop (𝓝 0)
  simpa only [mul_zero] using H
lemma geoPoint_tendsto (a b:ℝ) (side:Bool):Tendsto (geoPoint a b side) atTop (𝓝 a):=by
  have H:Tendsto (fun j=>a+sideSign side*geoRadius b j) atTop (𝓝 (a+sideSign side*0)):=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (radius_tendsto b))
  change Tendsto (fun j=>a+sideSign side*geoRadius b j) atTop (𝓝 a)
  simpa only [mul_zero,add_zero] using H
lemma geoPoint_distance {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    |geoPoint a b side j-a|=geoRadius b j:=by
  unfold geoPoint
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (radius_pos hb j)]
  cases side <;> simp [sideSign]
lemma geoPoint_lacunary {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    |geoPoint a b side (j+1)-a|=(1/2:ℝ)*|geoPoint a b side j-a|:=by
  rw [geoPoint_distance hb,geoPoint_distance hb,radius_succ];ring

lemma geoGap_Ioo {b:ℝ} (hb:0<b) (a:ℝ) (side:Bool) (j:ℕ):
    geoGap a b side j=
      (if side then Ioo (geoPoint a b side (j+1)) (geoPoint a b side j)
      else Ioo (geoPoint a b side j) (geoPoint a b side (j+1))):=by
  ext x
  cases side
  · simp only [geoGap,oneSide,sideSign,geoPoint,Bool.false_eq_true,if_false,mem_setOf_eq,
      mem_Ioo,mul_neg_one,neg_one_mul]
    constructor
    · intro h
      have hx:x-a<0:=by linarith [h.1]
      rw [abs_of_neg hx] at h
      constructor <;> linarith [h.2.1,h.2.2]
    · intro h
      have hx:x-a<0:=by linarith [h.2,radius_pos hb (j+1)]
      rw [abs_of_neg hx]
      constructor
      · linarith
      · constructor <;> linarith [h.1,h.2]
  · simp only [geoGap,oneSide,sideSign,geoPoint,if_true,mem_setOf_eq,mem_Ioo,mul_one,one_mul]
    constructor
    · intro h
      rw [abs_of_pos h.1] at h
      constructor <;> linarith [h.2.1,h.2.2]
    · intro h
      have hx:0<x-a:=by linarith [h.1,radius_pos hb (j+1)]
      rw [abs_of_pos hx]
      exact ⟨hx,by linarith [h.1],by linarith [h.2]⟩

lemma geoGap_exists {a b x:ℝ} {side:Bool} (hb:0<b) (hx:x∈strictSide a b side)
    (hn:∀ j:ℕ,|x-a|≠geoRadius b j):
    ∃ j:ℕ,x∈geoGap a b side j:=by
  have hne:x≠a:=by
    intro h
    have H:=hx.1
    change 0<(x-a)*sideSign side at H
    rw [h,sub_self,zero_mul] at H
    exact lt_irrefl _ H
  have hr:0 < |x-a|:=abs_pos.mpr (sub_ne_zero.mpr hne)
  have hEx:∃ j:ℕ,geoRadius b j< |x-a|:=
    ((radius_tendsto b).eventually (eventually_lt_nhds hr)).exists
  let m:=Nat.find hEx
  have hm:geoRadius b m< |x-a|:=Nat.find_spec hEx
  have hm0:0 < m :=by
    by_contra! h
    have he:m=0:=by omega
    rw [he,geoRadius,pow_zero,mul_one] at hm
    exact (not_lt_of_ge hx.2.le) hm
  let j:=m-1
  have he:j+1=m:=by dsimp [j];omega
  have hj:j < m :=by dsimp [j];omega
  have hh:¬geoRadius b j< |x-a|:=Nat.find_min hEx hj
  exact ⟨j,hx.1,by rw [he];exact hm,lt_of_le_of_ne (le_of_not_gt hh) (hn j)⟩

lemma geoGap_disjoint {a b x:ℝ} {side:Bool} {j k:ℕ} (hb:0<b)
    (hj:x∈geoGap a b side j) (hk:x∈geoGap a b side k):j=k:=by
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h|h
  · have H:=radius_antitone hb.le (show j+1 ≤ k by omega)
    exact (not_lt_of_ge H) (hj.2.1.trans hk.2.2)
  · have H:=radius_antitone hb.le (show k+1 ≤ j by omega)
    exact (not_lt_of_ge H) (hk.2.1.trans hj.2.2)

lemma gapClass_mono {q:ℕ} {S T:Set ℝ} (h:GapClass q T) (hST:S⊆T):
    GapClass q S:=by
  induction q generalizing S T with
  |zero=>exact fun _ hx _ hy=>h (hST hx) (hST hy)
  |succ q ih=>
    obtain ⟨a,b,side,hb,hS,hn,hG⟩:=h
    exact ⟨a,b,side,hb,hST.trans hS,fun x hx=>hn x (hST hx),fun j=>ih (hG j) (inter_subset_inter hST subset_rfl)⟩
lemma gapClass_empty (q:ℕ):GapClass q (∅:Set ℝ):=by
  induction q with
  |zero=>exact subsingleton_empty
  |succ q ih=>exact ⟨0,1,true,by norm_num,empty_subset _,fun _ h=>False.elim h,fun j=>by simpa using ih⟩

lemma gapCover_mono {q K:ℕ} {S T:Set ℝ} (h:GapCover q K T) (hST:S⊆T):GapCover q K S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩
lemma gapCover_one {q:ℕ} {S:Set ℝ} (h:GapClass q S):GapCover q 1 S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩
lemma gapCover_union {q K L:ℕ} {S T:Set ℝ} (hS:GapCover q K S) (hT:GapCover q L T):GapCover q (K+L) (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j) (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

lemma gapCover_finiteUnion (q K M:ℕ) (F:Fin M→Set ℝ) (hF:∀ i,GapCover q K (F i)):
    GapCover q (M*K) (⋃ i,F i):=by
  induction M with
  |zero=>simp only [Nat.zero_mul,iUnion_of_empty];exact ⟨fun _=>∅,fun _=>gapClass_empty _,empty_subset _⟩
  |succ M ih=>
    rw [Nat.succ_mul,add_comm]
    have h:=gapCover_union (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ))
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he];exact h

lemma gapClass_singleton (q:ℕ) (x:ℝ):GapClass q ({x}:Set ℝ):=by
  induction q with
  |zero=>exact subsingleton_singleton
  |succ q ih=>
    refine ⟨x-1,3/2,true,by norm_num,?_,?_,fun j=>gapClass_mono ih inter_subset_left⟩
    · intro y hy
      have h:y=x:=hy
      subst y
      change (0<(x-(x-1))*1) ∧ |x-(x-1)|<3/2
      rw [show x-(x-1)=1 by ring]
      norm_num
    · intro y hy j
      have h:y=x:=hy
      subst y
      rw [show x-(x-1)=1 by ring,abs_one]
      cases j with
      |zero=>norm_num [geoRadius]
      |succ j=>
        have H:geoRadius (3/2) (j+1) ≤ geoRadius (3/2) 1:=
          radius_antitone (by norm_num) (by omega)
        norm_num [geoRadius] at H
        intro he;unfold geoRadius at he;linarith

lemma choose_radius_avoiding {S:Set ℝ} (hc:S.Countable) (hS:BoundedReal S) (a:ℝ):
    ∃ b:ℝ,0<b ∧ (∀ x∈S,|x-a|<b) ∧ ∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j:=by
  obtain ⟨M,hM⟩:=hS
  let bad:Set ℝ:=⋃ j:ℕ,(fun x=>|x-a| /(1/2:ℝ)^j) '' S
  have hbad:bad.Countable:=countable_iUnion (fun _=>hc.image _)
  let C:=max (M+|a|) 0
  have he:∃ b:ℝ,C<b ∧ b∉bad:=by
    by_contra! H
    let f:=fun x:ℝ=>C+Real.exp x
    have hfi:Function.Injective f:=fun x y h=>Real.exp_injective (by dsimp [f] at h;linarith)
    have hsub:f '' (univ:Set ℝ)⊆bad:=by
      rintro y ⟨x,hx,rfl⟩
      exact H _ (by dsimp [f];linarith [Real.exp_pos x])
    exact not_countable_univ (countable_of_injective_of_countable_image hfi.injOn (hbad.mono hsub))
  obtain ⟨b,hb,hnot⟩:=he
  refine ⟨b,(le_max_right _ _).trans_lt hb,?_,?_⟩
  · intro x hx
    exact ((abs_sub x a).trans (add_le_add_left (hM x hx) _)).trans_lt ((le_max_left _ _).trans_lt hb)
  · intro x hx j hj
    apply hnot
    refine mem_iUnion.mpr ⟨j,⟨x,hx,?_⟩⟩
    change |x-a|/(1/2:ℝ)^j=b
    rw [hj,geoRadius,mul_div_cancel_right₀ _ (by positivity)]

end
end Directional

end

/-! ## Directional.CompleteGapTransfer -/

@[expose] public section
namespace Directional
open Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

lemma boundedReal_mono {S T:Set ℝ} (hT:BoundedReal T) (hST:S⊆T):BoundedReal S:=by
  obtain ⟨M,hM⟩:=hT
  exact ⟨M,fun x hx=>hM x (hST hx)⟩

lemma gapCover_zero_of_encard {S:Set ℝ} {K:ℕ} (h:S.encard ≤ (K:ℕ∞)):GapCover 0 K S:=by
  classical
  obtain ⟨hF,hK⟩:=encard_le_coe_iff_finite_ncard_le.mp h
  letI:=hF.fintype
  have hcard:Fintype.card S ≤ K:=by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hK
  let f:S↪Fin K:=(Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb hcard)
  let P:Fin K→Set ℝ:=fun i=>{x|∃ s:S,x=s.val∧f s=i}
  refine ⟨P,fun i=>?_,?_⟩
  · rintro x ⟨s,rfl,hs⟩ y ⟨t,rfl,ht⟩
    exact congrArg Subtype.val (f.injective (hs.trans ht.symm))
  · intro x hx
    exact mem_iUnion.mpr ⟨f ⟨x,hx⟩,⟨⟨x,hx⟩,rfl,rfl⟩⟩

/-- The same finite number of lower-level colors may be glued across
all actual disjoint complete gaps, including the infinite tail. -/
lemma gapCover_glue {q K:ℕ} {S:Set ℝ} {a b:ℝ} {side:Bool} (hb:0<b)
    (hs:S⊆strictSide a b side) (hn:∀ x∈S,∀ j:ℕ,|x-a|≠geoRadius b j)
    (hG:∀ j:ℕ,GapCover q K (S∩geoGap a b side j)):
    GapCover (q+1) K S:=by
  classical
  choose P hP hCover using hG
  let Q:Fin K→Set ℝ:=fun i=>⋃ j:ℕ,(P j i∩S)∩geoGap a b side j
  refine ⟨Q,?_,?_⟩
  · intro i
    have hQS:Q i⊆S:=by
      intro x hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact hj.1.2
    refine ⟨a,b,side,hb,hQS.trans hs,fun x hx=>hn x (hQS hx),fun j=>?_⟩
    apply gapClass_mono (hP j i)
    intro x hx
    obtain ⟨k,hk⟩:=mem_iUnion.mp hx.1
    have he:=geoGap_disjoint hb hx.2 hk.2
    rw [he]
    exact hk.1.1
  · intro x hx
    obtain ⟨j,hj⟩:=geoGap_exists hb (hs hx) (hn _ hx)
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hCover j ⟨hx,hj⟩)
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,⟨⟨hi,hx⟩,hj⟩⟩⟩

def gapBound:ℕ→ℕ→ℕ
  | 0,K=>K
  | q+1,K=>K*(2*gapBound q (6*K)+1)

/-- Literal annular-to-complete-gap direction (source lem:ann).
All resulting division sequences are one-sided, exact ratio 1/2,
with forbidden coincidences removed by countability. Bounds remain
uniform in sets and centers, including unbounded original families
by restricting to their arbitrary bounded subsets. -/
theorem annOrder_complete_gap (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S)
    (hB:BoundedReal S):GapCover q (gapBound q K) S:=by
  induction q generalizing K S with
  |zero=>exact gapCover_zero_of_encard hS
  |succ q ih=>
    classical
    obtain ⟨P,a,hSP,hP⟩:=hS
    let U:Fin K→Set ℝ:=fun i=>P i∩S
    have hU:S⊆⋃ i,U i:=by
      intro x hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hx)
      exact mem_iUnion.mpr ⟨i,hi,hx⟩
    have huCount:∀ i,(U i).Countable:=fun i=>(annOrder_countable (q+1) K
      (show AnnOrder (q+1) K S from ⟨P,a,hSP,hP⟩)).mono inter_subset_right
    have huB:∀ i,BoundedReal (U i):=fun _=>boundedReal_mono hB inter_subset_right
    have hG:∀ i:Fin K,GapCover (q+1) (2*gapBound q (6*K)+1) (U i):=by
      intro i
      obtain ⟨b,hb,hbR,hn⟩:=choose_radius_avoiding (huCount i) (huB i) (a i)
      let V:Bool→Set ℝ:=fun side=>U i∩oneSide (a i) side
      have hV:∀ side:Bool,GapCover (q+1) (gapBound q (6*K)) (V side):=by
        intro side
        have hVstrict:V side⊆strictSide (a i) b side:=fun _ hx=>⟨hx.2,hbR _ hx.1⟩
        apply gapCover_glue hb hVstrict (fun x hx=>hn _ hx.1)
        intro j
        let r:=geoRadius b (j+1)
        have hr:0 < r:=radius_pos hb _
        obtain ⟨k,hk⟩:=annulus_band_six (a i) r hr
        let F:Fin 6→Set ℝ:=fun l=>P i∩annulus (a i) (k l)
        have H:=annOrder_finiteUnion q K 6 F (fun l=>hP i (k l))
        apply ih (K:=6*K) (annOrder_monoSet H ?_) (boundedReal_mono (huB i) (inter_subset_left.trans inter_subset_left))
        intro x hx
        have hdist:r ≤ |x-a i| ∧ |x-a i| ≤ 16*r:=by
          refine ⟨hx.2.2.1.le,?_⟩
          have Hx:=hx.2.2.2
          dsimp [r]
          rw [radius_succ]
          have Hpos:=radius_pos hb j
          linarith
        obtain ⟨l,hl⟩:=mem_iUnion.mp (hk hdist)
        exact mem_iUnion.mpr ⟨l,hx.1.1.1,hl⟩
      have hcenter:GapCover (q+1) 1 ({a i}:Set ℝ):=gapCover_one (gapClass_singleton _ _)
      have H:=gapCover_union (gapCover_union (hV false) (hV true)) hcenter
      rw [←two_mul] at H
      apply gapCover_mono H
      intro x hx
      rcases lt_trichotomy x (a i) with h|h|h
      · exact Or.inl (Or.inl ⟨hx,by change 0<(x-a i)*(-1);linarith⟩)
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hx,by change 0<(x-a i)*1;linarith⟩)
    exact gapCover_mono (gapCover_finiteUnion (q+1) _ K U hG) hU

end
end Directional

end

/-! ## Directional.ActualTheoremA -/

@[expose] public section
namespace Directional
open Set Filter MeasureTheory Metric
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000

def quotientValues {D:ℕ} (S:Set (EVec D)) (L H:Form (EVec D)):Set ℝ:=
  {r|∃ u∈S,H u≠0∧r=L u/H u}

def FixedObservationCover {D:ℕ} (S:Set (EVec D)) (q K:ℕ):Prop:=
  ∀ L H:Form (EVec D),∀ U:Set ℝ,U⊆quotientValues S L H→BoundedReal U→GapCover q K U

/-- The paper's exact counterexample on the actual unit sphere.
The constructed countable family has exactly one accumulation point,
uniform complete-gap order ≤ 2 (stronger monotone, coincidence-free
sequences with constant 1/2), and every stage has actual finite
Kakeya witnesses with dyadic radii, log gain, and both maximal
operators fail all restricted weak estimates p≥1. -/
theorem actual_theorem_A {D:ℕ} (hD:3 ≤ D):
    ∃ (S:Set (EVec D)) (a:EVec D) (K:ℕ),S.Countable ∧
      (∀ u∈S,‖u‖=1) ∧ (∀ x:EVec D,AccPt x (𝓟 S)↔x=a) ∧
      FixedObservationCover S 2 K ∧
      (∀ n:ℕ,2 ≤ n→GeometricTubeWitness S n ((1/2:ℝ)^n)) ∧
      HasKakeyaType volume S ∧
      (∀ p C:ℝ,1 ≤ p→0 ≤ C→¬UniformWeakLine volume S p C ∧ ¬UniformWeakTube volume S p C):=by
  let S:=Example.directions hD
  let a:=Example.firstAxis hD
  let K:=gapBound 2 (Example.largeBound+1)
  refine ⟨S,a,K,Example.directions_countable hD,Example.directions_sphere hD,
    Example.actual_example_unique_accumulation hD,?_,?_,?_,?_⟩
  · intro L H U hU hB
    exact annOrder_complete_gap 2 _ (annOrder_monoSet (Example.actual_all_forms_annOrder hD L H) hU) hB
  · intro n hn
    exact Example.actual_example_geometric hD hn (by positivity)
  · exact actual_infinite_rank_hasKakeya (by omega) S (by norm_num:0<(1/10:ℝ)) (by norm_num)
      (Example.actual_example_infinite hD (by norm_num))
  · intro p C hp hC
    exact actual_infinite_rank_no_weak (by omega) S (by norm_num:0<(1/10:ℝ))
      (by norm_num) hp hC (Example.actual_example_infinite hD (by norm_num))

/-- Stronger actual statement: the explicit family uses the same
first-coordinate denominator for every depth, with quantitative
per-block tree precision rather than an arbitrary selected chart. -/
theorem actual_theorem_A_explicit {D:ℕ} (hD:3 ≤ D):
    FixedObservationCover (Example.directions hD) 2 (gapBound 2 (Example.largeBound+1)) ∧
    (∀ η:ℝ,0<η → treeWeight (Example.X hD) η (Example.directions hD)=⊤) ∧
    (∀ n:ℕ,2 ≤ n→HasTree (Example.X hD) (1/(400*(n:ℝ))) n (Example.directions hD)):=by
  refine ⟨?_,fun η hη=>Example.actual_example_fixed_denominator_infinite hD hη,
    fun _ hn=>Example.actual_example_tree hD hn⟩
  intro L H U hU hB
  exact annOrder_complete_gap 2 _ (annOrder_monoSet (Example.actual_all_forms_annOrder hD L H) hU) hB

end
end Directional

end
