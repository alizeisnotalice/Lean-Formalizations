module
public import R532.ActualCFJLZRounding

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual Morton ordering of the dyadic grid. Digits 0,1,2,3
encode the four children of one square. -/
def cfjlzGridX : ℕ→ℕ→ℕ
  | 0,_=>0
  | k+1,i=>2*cfjlzGridX k (i/4)+(i%4)/2

def cfjlzGridY : ℕ→ℕ→ℕ
  | 0,_=>0
  | k+1,i=>2*cfjlzGridY k (i/4)+i%2

theorem cfjlzGrid_bounds (k i:ℕ):
    cfjlzGridX k i<2^k ∧ cfjlzGridY k i<2^k:=by
  induction k generalizing i with
  | zero=>simp [cfjlzGridX,cfjlzGridY]
  | succ k ih=>
    obtain ⟨hx,hy⟩:=ih (i/4)
    simp only [cfjlzGridX,cfjlzGridY,pow_succ]
    constructor <;> omega

theorem cfjlzGrid_parent (k i:ℕ):
    cfjlzGridX (k+1) i/2=cfjlzGridX k (i/4) ∧
    cfjlzGridY (k+1) i/2=cfjlzGridY k (i/4):=by
  simp only [cfjlzGridX,cfjlzGridY]
  constructor <;> omega

theorem cfjlzGrid_injective (k:ℕ){i j:ℕ}(hi:i<4^k)(hj:j<4^k)
    (hx:cfjlzGridX k i=cfjlzGridX k j)(hy:cfjlzGridY k i=cfjlzGridY k j):i=j:=by
  induction k generalizing i j with
  | zero=>simp at hi hj;omega
  | succ k ih=>
    have hDivI:i/4<4^k:=by rw [pow_succ] at hi;omega
    have hDivJ:j/4<4^k:=by rw [pow_succ] at hj;omega
    have hX:=congrArg (fun a:ℕ=>a/2) hx
    have hY:=congrArg (fun a:ℕ=>a/2) hy
    rw [(cfjlzGrid_parent k i).1,(cfjlzGrid_parent k j).1] at hX
    rw [(cfjlzGrid_parent k i).2,(cfjlzGrid_parent k j).2] at hY
    have hQ:=ih hDivI hDivJ hX hY
    simp only [cfjlzGridX,cfjlzGridY,hQ] at hx hy
    omega

theorem cfjlzGrid_surjective (k:ℕ){x y:ℕ}(hx:x<2^k)(hy:y<2^k):
    ∃i:ℕ,i<4^k∧cfjlzGridX k i=x∧cfjlzGridY k i=y:=by
  induction k generalizing x y with
  | zero=>
    simp at hx hy
    refine ⟨0,by norm_num,?_,?_⟩ <;> simp [cfjlzGridX,cfjlzGridY] <;> omega
  | succ k ih=>
    have hx':x/2<2^k:=by rw [pow_succ] at hx;omega
    have hy':y/2<2^k:=by rw [pow_succ] at hy;omega
    obtain ⟨j,hj,hjx,hjy⟩:=ih hx' hy'
    let i:=4*j+2*(x%2)+y%2
    have hdiv:i/4=j:=by dsimp[i];omega
    have hmod:i%4=2*(x%2)+y%2:=by dsimp[i];omega
    have hmod₂:i%2=y%2:=by dsimp[i];omega
    refine ⟨i,?_,?_,?_⟩
    · rw [pow_succ];dsimp[i];omega
    · rw [cfjlzGridX,hdiv,hjx,hmod];omega
    · rw [cfjlzGridY,hdiv,hjy,hmod₂];omega

theorem cfjlzGrid_ancestor (k l i:ℕ):
    cfjlzGridX (k+l) i/(2^l)=cfjlzGridX k (i/(4^l)) ∧
    cfjlzGridY (k+l) i/(2^l)=cfjlzGridY k (i/(4^l)):=by
  induction l generalizing i with
  | zero=>simp
  | succ l ih=>
    rw [Nat.add_succ,pow_succ,pow_succ,Nat.mul_comm (2^l) 2,Nat.mul_comm (4^l) 4,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
    rw [(cfjlzGrid_parent (k+l) i).1,(cfjlzGrid_parent (k+l) i).2]
    exact ih (i/4)

/-- The descendants of a node form an honest single consecutive block,
not an assumed ordering property. -/
theorem cfjlzGrid_descendants (l p:ℕ):
    {i:ℕ|i/(4^l)=p}=Set.Ico (p*4^l) ((p+1)*4^l):=by
  ext i
  have h:0<4^l:=by positivity
  change i/4^l=p ↔ p*4^l ≤ i ∧ i < (p+1)*4^l
  constructor
  · intro hi
    constructor
    · rw [←hi]; exact Nat.div_mul_le_self _ _
    · apply (Nat.div_lt_iff_lt_mul h).mp
      omega
  · rintro ⟨ha,hb⟩
    have hA:p ≤ i/4^l:=(Nat.le_div_iff_mul_le h).2 ha
    have hB:i/4^l < p+1:=(Nat.div_lt_iff_lt_mul h).2 hb
    omega

theorem cfjlzGrid_ancestor_iff {k l i p:ℕ}(hi:i<4^(k+l))(hp:p<4^k):
    (cfjlzGridX (k+l) i/(2^l)=cfjlzGridX k p ∧
     cfjlzGridY (k+l) i/(2^l)=cfjlzGridY k p) ↔
    i∈Set.Ico (p*4^l) ((p+1)*4^l):=by
  rw [(cfjlzGrid_ancestor k l i).1,(cfjlzGrid_ancestor k l i).2,←cfjlzGrid_descendants l p]
  change _ ↔ i/4^l=p
  constructor
  · rintro ⟨hx,hy⟩
    have hq:i/4^l<4^k:=by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).2
      simpa only [pow_add] using hi
    exact cfjlzGrid_injective k hq hp hx hy
  · intro h;rw [h];exact ⟨rfl,rfl⟩

end
end R532
