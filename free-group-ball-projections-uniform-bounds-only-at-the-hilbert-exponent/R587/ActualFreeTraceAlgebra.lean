module
public import R587.ActualTracialSpectralLaw
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

theorem RealTracialState.map_neg (τ:RealTracialState A)(a:A):τ (-a)=-τ a:=_root_.map_neg τ.toPositiveLinearMap a
theorem RealTracialState.scalar (τ:RealTracialState A)(c:ℝ):τ (c•(1:A))=c:=by
  rw [τ.map_smul,τ.normalized,mul_one]

theorem RealTracialState.cyclic3 (τ:RealTracialState A)(a b c:A):τ (a*b*c)=τ (b*c*a):=by
  rw [mul_assoc,τ.tracial a (b*c)]

theorem RealTracialState.cyclic4 (τ:RealTracialState A)(a b c d:A):τ (a*b*c*d)=τ (b*c*d*a):=by
  rw [show a*b*c*d=a*(b*c*d) by noncomm_ring,τ.tracial]

def traceCenter (τ:RealTracialState A)(a:A):A:=a-τ a•1

theorem traceCenter_zero (τ:RealTracialState A)(a:A):τ (traceCenter τ a)=0:=by
  rw [traceCenter,τ.map_sub,τ.scalar,sub_self]

theorem traceCenter_decompose (τ:RealTracialState A)(a:A):a=traceCenter τ a+τ a•1:=by
  unfold traceCenter;abel

/-- Centered alternating identities from genuine free factors. The
relation restricts each centered letter to a self-adjoint element, and isolates precisely the length-2, 3, and 4 alternating
words needed for the resolvent and moment computation. -/
structure CenteredPairRelations (τ:RealTracialState A)(P Q:StarSubalgebra ℂ A) : Prop where
  two:∀a∈P,∀h∈Q,IsSelfAdjoint a→IsSelfAdjoint h→τ a=0→τ h=0→τ (a*h)=0
  three:∀a∈P,∀h∈Q,IsSelfAdjoint a→IsSelfAdjoint h→τ a=0→τ h=0→τ (h*a*h)=0
  four:∀a∈P,∀b∈P,∀h∈Q,IsSelfAdjoint a→IsSelfAdjoint b→IsSelfAdjoint h→τ a=0→τ b=0→τ h=0→τ (a*h*b*h)=0

theorem traceCenter_mem (τ:RealTracialState A)(P:StarSubalgebra ℂ A)(a:A)(ha:a∈P):
    traceCenter τ a∈P:=by
  unfold traceCenter
  apply P.sub_mem ha
  change ((τ a:ℝ):ℂ)•(1:A)∈P
  exact P.smul_mem P.one_mem _

theorem traceCenter_selfadjoint (τ:RealTracialState A){a:A}(ha:IsSelfAdjoint a):
    IsSelfAdjoint (traceCenter τ a):=by
  change star (a-τ a•(1:A))=_
  rw [star_sub,show star a=a from ha,star_smul,star_trivial,star_one]
  rfl

theorem centeredPair_single (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (H:CenteredPairRelations τ P Q)(a h:A)(ha:a∈P)(hh:h∈Q)(haS:IsSelfAdjoint a)(hhS:IsSelfAdjoint h)(hh₀:τ h=0):
    τ (a*h)=0:=by
  have he:a*h=traceCenter τ a*h+(τ a)•h:=by
    unfold traceCenter
    rw [sub_mul,smul_mul_assoc,one_mul]
    abel
  rw [he,τ.map_add,τ.map_smul,H.two _ (traceCenter_mem τ P a ha) h hh (traceCenter_selfadjoint τ haS) hhS (traceCenter_zero τ a) hh₀,hh₀]
  ring

theorem centeredPair_double (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (H:CenteredPairRelations τ P Q)(a b h:A)(ha:a∈P)(hb:b∈P)(hh:h∈Q)(haS:IsSelfAdjoint a)(hbS:IsSelfAdjoint b)(hhS:IsSelfAdjoint h)(hh₀:τ h=0):
    τ (a*h*b*h)=τ (h*h)*τ a*τ b:=by
  let a₀:=traceCenter τ a
  let b₀:=traceCenter τ b
  have ha₀:a₀∈P:=traceCenter_mem τ P a ha
  have hb₀:b₀∈P:=traceCenter_mem τ P b hb
  have ha₀S:IsSelfAdjoint a₀:=traceCenter_selfadjoint τ haS
  have hb₀S:IsSelfAdjoint b₀:=traceCenter_selfadjoint τ hbS
  have hh₂S:IsSelfAdjoint (h*h):=by change star (h*h)=h*h;rw [star_mul,show star h=h from hhS]
  have hza:τ a₀=0:=traceCenter_zero τ a
  have hzb:τ b₀=0:=traceCenter_zero τ b
  have hD:a*h*b*h=a₀*h*b₀*h+(τ a)•(h*b₀*h)+(τ b)•(a₀*h*h)+(τ a*τ b)•(h*h):=by
    dsimp [a₀,b₀,traceCenter]
    simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,smul_sub,smul_smul]
    module
  have hA:τ (a₀*h*h)=0:=by
    have ht:τ (a₀*(h*h))=0:=by
      -- expand the second centered factor while its scalar contributes zero
      have hh₂:h*h=traceCenter τ (h*h)+τ (h*h)•1:=traceCenter_decompose τ _
      conv_lhs=>rw [hh₂]
      rw [mul_add,mul_smul_comm,mul_one,τ.map_add,τ.map_smul,
        H.two a₀ ha₀ _ (traceCenter_mem τ Q _ (Q.mul_mem hh hh)) ha₀S (traceCenter_selfadjoint τ hh₂S) hza (traceCenter_zero τ _),hza]
      ring
    simpa [mul_assoc] using ht
  rw [hD,τ.map_add,τ.map_add,τ.map_add,τ.map_smul,τ.map_smul,τ.map_smul,
    H.four a₀ ha₀ b₀ hb₀ h hh ha₀S hb₀S hhS hza hzb hh₀,H.three b₀ hb₀ h hh hb₀S hhS hzb hh₀,hA]
  ring

/-- The first and second moments for the true product of a positive
square D with an independent B=VV*. -/
theorem free_square_moments (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
    (H:CenteredPairRelations τ P Q)(D V:A)(hD:D∈P)(hV:V∈Q)
    (hDS:IsSelfAdjoint D)(hB:τ (V*star V)=1):
    τ (star V*D*V)=τ D ∧
      τ ((star V*D*V)^2)=τ (D^2)+τ ((V*star V-1)^2)*(τ D)^2:=by
  let B:=V*star V
  let h:=B-1
  have hBQ:B∈Q:=Q.mul_mem hV (Q.star_mem' hV)
  have hh:h∈Q:=Q.sub_mem hBQ Q.one_mem
  have hhS:IsSelfAdjoint h:=by change star (V*star V-1)=_;simp [star_mul,h,B]
  have hh₀:τ h=0:=by dsimp [h,B];rw [τ.map_sub,hB,τ.normalized,sub_self]
  have hBsum:B=1+h:=by dsimp [h];abel
  have hfirst:τ (D*B)=τ D:=by
    rw [hBsum,mul_add,mul_one,τ.map_add,centeredPair_single τ H D h hD hh hDS hhS hh₀,add_zero]
  have hsec:τ (D*B*D*B)=τ (D^2)+τ (h*h)*(τ D)^2:=by
    rw [hBsum]
    have he:D*(1+h)*D*(1+h)=D^2+D^2*h+D*h*D+D*h*D*h:=by noncomm_ring
    rw [he,τ.map_add,τ.map_add,τ.map_add,
      centeredPair_single τ H (D^2) h (P.pow_mem hD _) hh (hDS.pow 2) hhS hh₀,
      τ.tracial (D*h) D,←mul_assoc,←pow_two,
      centeredPair_single τ H (D^2) h (P.pow_mem hD _) hh (hDS.pow 2) hhS hh₀,
      centeredPair_double τ H D D h hD hD hh hDS hDS hhS hh₀]
    ring
  constructor
  · rw [τ.cyclic3 (star V) D V,mul_assoc]
    exact hfirst
  · have he:(star V*D*V)^2=star V*(D*V*star V*D*V):=by noncomm_ring
    rw [he,τ.tracial]
    change τ (D*V*star V*D*V*star V)=_
    have he':D*V*star V*D*V*star V=D*B*D*B:=by dsimp [B];noncomm_ring
    rw [he',hsec]
    dsimp [h,B]
    rw [pow_two (V*star V-1)]

end R587
