module
public import R564R566.PhysicalRows
@[expose] public section
noncomputable section
namespace PTZ.R564R566

def coordinatePrefix {d:ℕ} (z:Lattice d) (n:ℕ) : Lattice d :=
  fun j=>if j.val < n then z j else 0

theorem coordinatePrefix_zero {d:ℕ} (z:Lattice d) : coordinatePrefix z 0=0 := by
  ext j; simp [coordinatePrefix]

theorem coordinatePrefix_full {d:ℕ} (z:Lattice d) : coordinatePrefix z d=z := by
  ext j; simp [coordinatePrefix,j.isLt]

theorem coordinatePrefix_add {d:ℕ} (z:Lattice d) (j:Fin d) :
    coordinatePrefix z (j.val+1)=coordinatePrefix z j.val+z j • axis j := by
  ext l
  by_cases h:l=j
  · subst l; simp [coordinatePrefix,axis]
  · have he : (l.val < j.val+1) ↔ l.val < j.val := by
      have hne : l.val≠j.val := fun h' => h (Fin.ext h')
      omega
    simp [coordinatePrefix,axis,h,he]

theorem physical_pair_move {d k:ℕ} (i j:Fin (k+1)) (hij:i≠j)
    (x:Lattice d) (m:ℤ) (h:Fin d) :
    ∃ v:FreeGroup (PhysicalRow d),physicalProj d i.val v=
      normalizedLetter 0 (x+(vandermondeL k*m) • axis h)*
       (normalizedLetter 0 x)⁻¹ ∧ physicalProj d j.val v=1 := by
  obtain ⟨q,hq⟩ := difference_dvd_vandermonde i j hij
  let s : Lattice d := (q*m) • axis h
  let e₀ : PhysicalRow d := (x,0,0)
  let e₁ : PhysicalRow d := (x-(j.val:ℤ) • s,h.succ,q*m)
  have he₁ : physicalStep e₁=s := rfl
  have h₀ : ∀ a,physicalLetter a e₀=x := by intro a; simp [physicalLetter,e₀,physicalStep]
  have h₁j : physicalLetter j.val e₁=x := by
    rw [physicalLetter,he₁]
    change x - (j.val:ℤ) • s + j.val • s=x
    ext h'; simp [nsmul_eq_mul] <;> ring
  have h₁i : physicalLetter i.val e₁=x+(vandermondeL k*m) • axis h := by
    rw [physicalLetter,he₁]
    change x - (j.val:ℤ) • s + i.val • s = _
    ext h'; simp [s,nsmul_eq_mul,hq,mul_sub,sub_mul]; ring
  refine ⟨FreeGroup.of e₁ * (FreeGroup.of e₀)⁻¹,?_,?_⟩
  · simp [physicalProj,normalizedProjection,h₁i,h₀]
  · simp [physicalProj,normalizedProjection,h₁j,h₀]

theorem physical_pair_path {d k:ℕ} (i j:Fin (k+1)) (hij:i≠j) (z:Lattice d) :
    ∃ v:FreeGroup (PhysicalRow d),physicalProj d i.val v=normalizedLetter 0 (vandermondeL k • z)
      ∧ physicalProj d j.val v=1 := by
  have H : ∀ n≤d,∃ v:FreeGroup (PhysicalRow d),
      physicalProj d i.val v=normalizedLetter 0 (vandermondeL k • coordinatePrefix z n)
      ∧ physicalProj d j.val v=1 := by
    intro n
    induction n with
    | zero => intro hn; exact ⟨1,by simp [coordinatePrefix_zero,normalizedLetter_base],map_one _⟩
    | succ n ih =>
      intro hn
      let h : Fin d := ⟨n,by omega⟩
      obtain ⟨v,hvi,hvj⟩ := ih (by omega)
      obtain ⟨u,hui,huj⟩ := physical_pair_move i j hij (vandermondeL k • coordinatePrefix z n) (z h) h
      have he : vandermondeL k • coordinatePrefix z (n+1) =
           vandermondeL k • coordinatePrefix z n + (vandermondeL k * z h) • axis h := by
        rw [show n+1=h.val+1 by rfl,coordinatePrefix_add,smul_add,smul_smul]
      refine ⟨u*v,?_,by rw [map_mul,huj,hvj,mul_one]⟩
      rw [map_mul,hui,hvi,he]
      group
  obtain ⟨v,hvi,hvj⟩ := H d le_rfl
  exact ⟨v,by simpa [coordinatePrefix_full] using hvi,hvj⟩

theorem physical_pair_lift {d k:ℕ} (i j:Fin (k+1)) (hij:i≠j)
    (y:FreeGroup {z:Lattice d // z≠0}) (hy:y∈(normScale d (vandermondeL k)).range) :
    ∃ v:FreeGroup (PhysicalRow d),physicalProj d i.val v=y ∧ physicalProj d j.val v=1 := by
  rcases hy with ⟨w,rfl⟩
  induction w using FreeGroup.induction_on with
  | one => exact ⟨1,by simp,by simp⟩
  | of z => simpa [normScale] using physical_pair_path i j hij z.val
  | inv_of z ih =>
    obtain ⟨v,hvi,hvj⟩ := ih
    exact ⟨v⁻¹,by simp [hvi],by simp [hvj]⟩
  | mul u w hu hw =>
    obtain ⟨a,hai,haj⟩ := hu
    obtain ⟨b,hbi,hbj⟩ := hw
    exact ⟨a*b,by simp [hai,hbi],by simp [haj,hbj]⟩

-- Actual physical free-word cancellation is obtained after correcting only the
-- subgroup of normalized letters in L Z^d; incidental letters are not ignored.
theorem physical_normalized_word {p:ℕ} [Fact p.Prime] (hp:2 < p) (k:ℕ) (hk:2≤k)
    (hL:(vandermondeL k:ZMod p)≠0)
    (hFactor:∀ n,1≤n→n < k-1→(2:ZMod p)-(2^(n+1):ℕ)≠0) :
    ∃ w:FreeGroup (PhysicalRow (2*p-2)),
      (∀ i:Fin (k+1),physicalProj (2*p-2) i.val w=1) ∧ physicalLabel p w≠1 := by
  classical
  let d := 2*p-2
  obtain ⟨v,hv,hLab⟩ := deepPathWord hp k hk hL hFactor
  let w : FreeGroup (PhysicalRow d) := FreeGroup.map (physicalOfPath (d:=d) (k:=k)) v
  let G := FreeGroup {z:Lattice d // z≠0}
  let K : Subgroup G := (normScale d (vandermondeL k)).range
  have hDeep : ∀ i:Fin (k+1),physicalProj d i.val w∈K.lowerCentralSeries (Fintype.card (Fin (k+1))-2) := by
    intro i
    have he := DFunLike.congr_fun (physicalProj_path (d:=d) (k:=k) i.val) v
    change physicalProj d i.val w=(normScale d (vandermondeL k))
       (normalizedProjection 0 (signedPathLetter i.val) v) at he
    rw [he,show Fintype.card (Fin (k+1))-2=k-1 by simp <;> omega]
    have hmap : (freeLC G (k-1)).map (normScale d (vandermondeL k))=K.lowerCentralSeries (k-1) := by
      rw [freeLC,Subgroup.map_lowerCentralSeries,Subgroup.map_top]
    rw [←hmap]
    exact ⟨_,hv i,rfl⟩
  have hP : ∀ i j:Fin (k+1),j≠i→∀ y∈K,∃ v:FreeGroup (PhysicalRow d),
      physicalProj d i.val v=y ∧ physicalProj d j.val v=1 :=
    fun i j hij y hy=>physical_pair_lift i j hij.symm y hy
  obtain ⟨u,hu,hul⟩ := relative_vanish_all_columns
    (fun i:Fin (k+1)=>physicalProj d i.val) (physicalLabel p) (fun _=>K)
    (by simp <;> omega) hP w hDeep
  refine ⟨u,hu,?_⟩
  rw [hul]
  exact hLab ∘ (DFunLike.congr_fun (physicalLabel_path p k) v |>.symm.trans)

end PTZ.R564R566
