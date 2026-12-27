import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.upper_Transports_Insts_Fictionet_stackUpper_arrive

/-! # Transport dispatch in the hand-written stack and core's pair

The glue's transport callback returns only a refusal. The pair also returns
the upward answer and its own holder, which the callback interface does not
carry. Both sides below return exactly the two native transport states. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue

open StackDriven.Prepare (transportsTakes transportsLearns)

variable {T B G C O X U P D A : Type}
variable (tcp : fictionet_layer_tcp.memory.Memory T B G C O)
variable (udp : fictionet_layer_udp.memory.Memory X U P D A)

/-- The portion of a transport arrival returned by the glue callback. -/
def arrivalRefusal {Ab Rf : Type} : layer.Arrival Ab Rf → Option Rf
  | .Refused why => some why
  | .Done | .Held | .Up _ => none

/-- The glue and `Pair` dispatch by the same protocol number, with the same
refusal and complete TCP and UDP states, including unsupported protocols. -/
theorem transport_arrive_eq (s : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) (now : U64) (record : _) :
    upper.Transports.Insts.Fictionet_stackUpper.arrive tcp udp s now record =
      (do
        let (answer, pair) ← (transportsTakes tcp udp).arrive
          ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now record
        ok (arrivalRefusal answer, { tcp := pair.first, udp := pair.second })) := by
  unfold upper.Transports.Insts.Fictionet_stackUpper.arrive
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive
  rw [Std.bind_assoc]
  congr 1
  funext protocol
  split
  · rw [Std.bind_assoc]
    congr 1
    funext result
    obtain ⟨answer, next⟩ := result
    cases answer <;> simp only [Std.bind_ok, uncurry_apply_pair, arrivalRefusal]
  · split
    · rw [Std.bind_assoc]
      congr 1
      funext result
      obtain ⟨answer, next⟩ := result
      cases answer <;> simp only [Std.bind_ok, uncurry_apply_pair, arrivalRefusal]
    · simp only [Std.bind_ok, uncurry_apply_pair, arrivalRefusal]

/-- Both unblocking calls update the complete transport states in TCP-first order. -/
theorem transport_unblocked_eq (s : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) :
    upper.Transports.Insts.Fictionet_stackUpper.unblocked tcp udp s =
      (do
        let pair ← (transportsTakes tcp udp).LayerInst.unblocked
          ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
        ok { tcp := pair.first, udp := pair.second }) := by
  unfold upper.Transports.Insts.Fictionet_stackUpper.unblocked
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked
  simp only [Std.bind_assoc, Std.bind_ok]

/-- Taking a path lesson makes the same state changes and returns the same
lesson whether TCP supplies it or the call falls through to UDP. -/
theorem transport_too_big_taken_eq (s : upper.Transports T X B G C O U P D A)
    (turn holder : layer.Turn) :
    upper.Transports.Insts.Fictionet_stackUpper.too_big_taken tcp udp s =
      (do
        let (lesson, pair) ← (transportsLearns tcp udp).learned
          ⟨s.tcp, fictionet_layer_tcp.PROTOCOL, s.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩
        ok (lesson, { tcp := pair.first, udp := pair.second })) := by
  unfold upper.Transports.Insts.Fictionet_stackUpper.too_big_taken
  unfold transportsLearns
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns]
  unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned
  rw [Std.bind_assoc]
  congr 1
  funext result
  obtain ⟨lesson, next⟩ := result
  cases lesson
  · simp only [Std.bind_assoc, uncurry_apply_pair]
    congr 1
    funext result
    obtain ⟨lesson, next⟩ := result
    simp only [Std.bind_ok, uncurry_apply_pair]
  · simp only [Std.bind_ok, uncurry_apply_pair]

#print axioms transport_arrive_eq
#print axioms transport_unblocked_eq
#print axioms transport_too_big_taken_eq

end StackGlue
