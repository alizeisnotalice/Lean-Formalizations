module
public import R564R566.PhysicalIncidence
public import R564R566.FiniteRecGeneral
@[expose] public section
noncomputable section
open scoped BigOperators
open Finset
namespace PTZ.R564R566

def denormalizeLetter {B:Type*} (b0:B) :
    FreeGroup {z:B // z≠b0}→*FreeGroup B :=
  FreeGroup.lift fun z=>FreeGroup.of z.val * (FreeGroup.of b0)⁻¹

theorem denormalize_norm {B:Type*} [DecidableEq B] (b0 b:B) :
    denormalizeLetter b0 (normalizedLetter b0 b)=FreeGroup.of b*(FreeGroup.of b0)⁻¹ := by
  by_cases h:b=b0
  · subst b; simp [normalizedLetter,denormalizeLetter]
  · simp [normalizedLetter,h,denormalizeLetter]

def expandRowWord {E:Type*} (e0:E) : FreeGroup E→*FreeGroup E :=
  FreeGroup.lift fun e=>FreeGroup.of e*(FreeGroup.of e0)⁻¹

theorem expandRowWord_projection {E B:Type*} [DecidableEq B] (e0:E) (row:E→B) :
    (FreeGroup.map row).comp (expandRowWord e0)=
      (denormalizeLetter (row e0)).comp (normalizedProjection (row e0) row) := by
  apply FreeGroup.ext_hom
  intro e
  simp [expandRowWord,normalizedProjection,denormalize_norm]

theorem expandRowWord_label {E A:Type*} [Group A] (e0:E) (lab:FreeGroup E→*A)
    (h0:lab (FreeGroup.of e0)=1) :
    lab.comp (expandRowWord e0)=lab := by
  apply FreeGroup.ext_hom
  intro e
  simp [expandRowWord,h0]

theorem physical_ordinary_word {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:2≤k)
    (hL:(vandermondeL k:ZMod p)≠0)
    (hFactor:∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) :
    ∃ w:FreeGroup (PhysicalRow (2*p-2)),
      (∀ i:Fin (k+1),FreeGroup.map (physicalLetter i.val) w=1) ∧ physicalLabel p w≠1 := by
  obtain ⟨u,hu,hl⟩ := physical_normalized_word hp k hk hL hFactor
  let e0 := physicalZero (2*p-2)
  refine ⟨expandRowWord e0 u,?_,?_⟩
  · intro i
    have H := DFunLike.congr_fun (expandRowWord_projection e0 (physicalLetter i.val)) u
    change FreeGroup.map (physicalLetter i.val) (expandRowWord e0 u) =
      denormalizeLetter (physicalLetter i.val e0)
        (normalizedProjection (physicalLetter i.val e0) (physicalLetter i.val) u) at H
    rw [H,physicalLetter_zero]
    exact (congrArg (denormalizeLetter 0) (hu i)).trans (map_one _)
  · have h0 : physicalLabel p (FreeGroup.of e0)=1 := by
      change physicalLabel p (FreeGroup.of (physicalZero _))=_
      have hz : labelQ p (0:Lattice (2*p-2))=0 := by
        simpa using (direction_diag hp (0:Lattice (2*p-2)) 0).2
      simp [physicalLabel,physicalZero,physicalStep,hz]
    have H := DFunLike.congr_fun (expandRowWord_label e0 (physicalLabel p) h0) u
    exact hl ∘ H.symm.trans

theorem freeGroup_rep {E:Type*} (w:FreeGroup E) :
    ∃ N:ℕ,∃ e:Fin N→E,∃ sg:Fin N→Bool,
      w=FreeGroup.mk (List.ofFn fun j=>(e j,sg j)) := by
  refine Quot.inductionOn w fun l=>?_
  refine ⟨l.length,fun j=>(l.get j).1,fun j=>(l.get j).2,?_⟩
  change FreeGroup.mk l=FreeGroup.mk _
  congr 1
  simp [List.ofFn_get]

theorem freeGroup_map_list {E B:Type*} (f:E→B) {N:ℕ} (e:Fin N→E) (s:Fin N→Bool) :
    FreeGroup.map f (FreeGroup.mk (List.ofFn fun j=>(e j,s j)))=
      FreeGroup.mk (List.ofFn fun j=>(f (e j),s j)) := by
  rw [FreeGroup.map.mk,List.map_ofFn]
  rfl

theorem freeGroup_label_list {E:Type*} {p:ℕ} (q:E→ZMod p) {N:ℕ} (e:Fin N→E) (s:Fin N→Bool) :
    (FreeGroup.lift fun e=>Multiplicative.ofAdd (q e)) (FreeGroup.mk (List.ofFn fun j=>(e j,s j))) =
      Multiplicative.ofAdd (∑ j,if s j then q (e j) else -q (e j)) := by
  rw [FreeGroup.lift_mk,List.map_ofFn,List.prod_ofFn]
  change (∏ j, cond (s j) (Multiplicative.ofAdd (q (e j))) (Multiplicative.ofAdd (q (e j)))⁻¹).toAdd = _
  simp only [toAdd_prod]
  apply sum_congr rfl; intro j hj
  cases h:s j <;> rfl

theorem physical_signed_word {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:2≤k)
    (hL:(vandermondeL k:ZMod p)≠0)
    (hFactor:∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) :
    ∃ N:ℕ,∃ e:Fin N→PhysicalRow (2*p-2),∃ s:Fin N→Bool,
      (∀ i:Fin (k+1),FreeGroup.mk (List.ofFn fun j=>(physicalLetter i.val (e j),s j))=1) ∧
      (∑ j,if s j then labelQ p (physicalStep (e j)) else -labelQ p (physicalStep (e j)))≠0 := by
  obtain ⟨w,hw,hl⟩ := physical_ordinary_word hp k hk hL hFactor
  obtain ⟨N,e,s,rfl⟩ := freeGroup_rep w
  refine ⟨N,e,s,?_,?_⟩
  · intro i
    simpa only [freeGroup_map_list] using hw i
  · unfold physicalLabel at hl
    rw [freeGroup_label_list] at hl
    exact hl ∘ congrArg Multiplicative.ofAdd

theorem choose_good_prime (k B:ℕ) :
    ∃ p:ℕ,p.Prime ∧ 2 < p ∧ B < p ∧
      (vandermondeL k:ZMod p)≠0 ∧
      (∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) := by
  obtain ⟨p,hp,hPrime⟩ := Nat.exists_infinite_primes (max (max 3 (B+1))
      (max ((vandermondeL k).natAbs+1) (2^(k+1)+1)))
  have h2 : 2 < p := by omega
  have hB : B < p := by omega
  have hL : (vandermondeL k).natAbs < p := by omega
  have hBig : 2^(k+1) < p := by omega
  refine ⟨p,hPrime,h2,hB,?_,?_⟩
  · have hPos := vandermondeL_pos k
    have he : ((vandermondeL k).natAbs:ℤ)=vandermondeL k := Int.natAbs_of_nonneg hPos.le
    rw [←he,Int.cast_natCast]
    intro hzero
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hAbs : 0 < (vandermondeL k).natAbs := Int.natAbs_pos.mpr hPos.ne'
    exact (not_le_of_gt hL) (Nat.le_of_dvd hAbs hdiv)
  · intro n hn hnk hzero
    have hpow : 2^(n+1) < p := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) (by omega)) hBig
    have he := (ZMod.natCast_eq_natCast_iff' 2 (2^(n+1)) p).mp (sub_eq_zero.mp hzero)
    rw [Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt hpow] at he
    have hlarge : 4≤2^(n+1) := by
      change 2^2 ≤ 2^(n+1)
      exact Nat.pow_le_pow_right (by decide : 0< (2:ℕ)) (by omega)
    omega

end PTZ.R564R566
