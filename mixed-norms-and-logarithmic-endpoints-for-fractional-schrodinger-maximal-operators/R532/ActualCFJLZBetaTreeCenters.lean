module
public import R532.ActualCFJLZBetaTreeRedistribution

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal

def BetaFrequencyTree.Hnat (T:BetaFrequencyTree):ℕ:=T.branching^T.depth
def BetaFrequencyTree.freqKeys (T:BetaFrequencyTree):Finset ℕ:=Finset.range (4*T.Hnat)
def BetaFrequencyTree.freq (T:BetaFrequencyTree)(i:ℕ):ℝ := -2+(i:ℝ)/T.H
def BetaFrequencyTree.freqLeaf (i:ℕ):ℕ:=i/4

theorem BetaFrequencyTree.Hnat_cast (T:BetaFrequencyTree):(T.Hnat:ℝ)=T.H:=by
  simp [BetaFrequencyTree.Hnat,BetaFrequencyTree.H]
theorem BetaFrequencyTree.Hnat_pos (T:BetaFrequencyTree):0<T.Hnat :=by
  exact pow_pos (show 0<T.branching by have:=T.branching_ge;omega) _
theorem BetaFrequencyTree.freqLeaf_valid (T:BetaFrequencyTree){i:ℕ}(hi:i∈T.freqKeys):
    BetaFrequencyTree.freqLeaf i<T.branching^T.depth:=by
  have H:=Finset.mem_range.mp hi
  unfold BetaFrequencyTree.freqKeys BetaFrequencyTree.Hnat at hi
  have h: i<4*T.branching^T.depth:=Finset.mem_range.mp hi
  unfold BetaFrequencyTree.freqLeaf
  omega

theorem BetaFrequencyTree.freq_injective (T:BetaFrequencyTree):Function.Injective T.freq:=by
  intro i j h
  unfold BetaFrequencyTree.freq at h
  have H:T.H≠0:=T.H_pos.ne'
  have h':(i:ℝ)=(j:ℝ):=by
    field_simp [H] at h
    linarith
  exact_mod_cast h'

theorem BetaFrequencyTree.freq_mem_interval_iff (T:BetaFrequencyTree){r:ℕ}(hr:r≤T.depth)(k i:ℕ):
    T.freq i∈T.interval r k ↔ BetaFrequencyTree.freqLeaf i∈T.block r k:=by
  have hA:=T.scale_pos r
  have hH:=T.H_pos
  have hs:=T.scale_mul hr
  have hi: (T.freq i∈T.interval r k) ↔
      4*(k:ℝ)*(T.branching:ℝ)^r ≤ i ∧ (i:ℝ) < 4*(k+1:ℝ)*(T.branching:ℝ)^r := by
    simp only [BetaFrequencyTree.freq,BetaFrequencyTree.interval,BetaFrequencyTree.left,
      BetaFrequencyTree.right,Set.mem_Ico,add_le_add_iff_left,add_lt_add_iff_left]
    rw [div_le_div_iff₀ hA hH,div_lt_div_iff₀ hH hA,←hs]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨le_of_mul_le_mul_right (by convert h1 using 1 <;> ring) hA,
        lt_of_mul_lt_mul_right (by convert h2 using 1 <;> ring) hA.le⟩
    · rintro ⟨h1,h2⟩
      exact ⟨by convert mul_le_mul_of_nonneg_right h1 hA.le using 1 <;> ring,
        by convert mul_lt_mul_of_pos_right h2 hA using 1 <;> ring⟩
  rw [hi]
  change _ ↔ k*T.branching^r ≤ i/4 ∧ i/4<(k+1)*T.branching^r
  constructor
  · rintro ⟨h1,h2⟩
    have h1':4*k*T.branching^r ≤ i:=by exact_mod_cast h1
    have h2':i<4*(k+1)*T.branching^r:=by exact_mod_cast h2
    exact ⟨(Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith only [h1']),
      (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by nlinarith only [h2'])⟩
  · rintro ⟨h1,h2⟩
    have h1':4*k*T.branching^r ≤ i:=by nlinarith only [(Nat.le_div_iff_mul_le (by norm_num : 0<4)).mp h1]
    have h2':i<4*(k+1)*T.branching^r:=by nlinarith only [(Nat.div_lt_iff_lt_mul (by norm_num : 0<4)).mp h2]
    exact ⟨by exact_mod_cast h1',by exact_mod_cast h2'⟩

/-- The actual centers are exactly H⁻¹ℤ ∩ [-2,2), not merely a separated
abstract labeling. -/
theorem BetaFrequencyTree.freq_range_exact (T:BetaFrequencyTree)(ν:ℝ):
    (∃i∈T.freqKeys,T.freq i=ν) ↔
      ν∈Ico (-2:ℝ) 2 ∧ ∃j:ℤ,ν=(j:ℝ)/T.H := by
  have hH:=T.H_pos
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨?_,(i:ℤ)-2*(T.Hnat:ℤ),?_⟩
    · have HH: (i:ℝ)<4*T.H:=by rw [←T.Hnat_cast];exact_mod_cast Finset.mem_range.mp hi
      unfold BetaFrequencyTree.freq
      exact ⟨by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) i) hH.le],
        by have h: (i:ℝ)/T.H<4:=(div_lt_iff₀ hH).2 (by simpa [mul_comm] using HH);linarith⟩
    · unfold BetaFrequencyTree.freq
      push_cast
      rw [T.Hnat_cast]
      field_simp [hH.ne'];ring
  · rintro ⟨hν,j,hj⟩
    have hB: -(2:ℝ)*T.H ≤ (j:ℝ) ∧ (j:ℝ)<2*T.H :=by
      rw [hj] at hν
      exact ⟨(le_div_iff₀ hH).mp hν.1,(div_lt_iff₀ hH).mp hν.2⟩
    rw [←T.Hnat_cast] at hB
    have hJ: -(2:ℤ)*(T.Hnat:ℤ) ≤ j ∧ j<2*(T.Hnat:ℤ) :=by
      exact ⟨by exact_mod_cast hB.1,by exact_mod_cast hB.2⟩
    let q:ℤ:=j+2*(T.Hnat:ℤ)
    have hq:0≤q:=by unfold q;omega
    have hq':q<4*(T.Hnat:ℤ):=by unfold q;omega
    refine ⟨q.toNat,?_,?_⟩
    · apply Finset.mem_range.mpr
      have h:((q.toNat:ℕ):ℤ)=q:=Int.toNat_of_nonneg hq
      omega
    · unfold BetaFrequencyTree.freq
      rw [hj,←Int.cast_natCast]
      rw [Int.toNat_of_nonneg hq]
      unfold q
      push_cast
      rw [T.Hnat_cast]
      field_simp [hH.ne'];ring

theorem betaTree_physical_redistribution {X:Type*}[MeasurableSpace X]
    (T:BetaFrequencyTree)(e:ℕ→X→ℝ)(β Λ:ℝ)
    (hΛ:0≤Λ)(he:∀i∈T.freqKeys,∀z,0≤e i z)(hm:∀i∈T.freqKeys,Measurable (e i)):
    let a:=betaFinalMass T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ
    (∀i∈T.freqKeys,Measurable (a i) ∧ ∀z,0≤a i z ∧ a i z≤e i z) ∧
      (∀z,∑i∈T.freqKeys,a i z=betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ T.depth 0 z) ∧
      (∀r≤T.depth,∀k z,
        ∑i∈T.freqKeys.filter (fun i=>T.freq i∈T.interval r k),a i z ≤
          betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ r k z ∧
        betaTreeWeight T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ r k z ≤ betaTreeCap T β Λ r) := by
  dsimp
  have h:=betaTree_redistribution T T.freqKeys BetaFrequencyTree.freqLeaf e β Λ hΛ he hm
    (fun i hi=>T.freqLeaf_valid hi)
  refine ⟨h.1,h.2.1,?_⟩
  intro r hr k z
  have hEq:T.freqKeys.filter (fun i=>T.freq i∈T.interval r k)=
      treeDesc T T.freqKeys BetaFrequencyTree.freqLeaf r k :=by
    ext i
    simp only [Finset.mem_filter,treeDesc,T.freq_mem_interval_iff hr]
  rw [hEq]
  exact h.2.2 r hr k z

end R532.CFJLZSelection
