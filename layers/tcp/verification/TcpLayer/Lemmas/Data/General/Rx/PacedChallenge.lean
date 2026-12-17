import TcpLayer.Lemmas.Data.General.Rx.PacedLog

/-! # A withheld reply to a processed arrival is one the host's log allows

`ChallengeArrivalOk` asks a reason for every reply the connection withheld. A
processed arrival withholds one only under the pacing of
`LocalConfig.invalidAckPaceMs`, which is one of the reasons. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32} {B E : Type}

namespace TcpLayerPacedLog

theorem challenge_process {M : Type} {cfg : EndpointConfig} {c : conn.Conn B E} {a : Agreed}
    {tr : List (Entry M)} {t : Nat} {bts : Bytes} {arv : Arrival} {ceHon : Bool} {q : List UInt32}
    {samp : Option UInt32}
    (matched : ∀ (rb : Usize) (key : Std.Array U8 32#usize),
      match invalidAckAt (tcpLocalConfigOf rb deviceMtu key) a (proj tr) with
      | none => c.incarnation.recv_cold.invalid_ack_at = seq.FAR
      | some u => c.incarnation.recv_cold.invalid_ack_at.val = u)
    (clock : c.now.val < seq.FAR.val) (time : t = c.now.val)
    (rb : Usize) (key : Std.Array U8 32#usize) :
    ChallengeArrivalOk (tcpLocalConfigOf rb deviceMtu key) cfg a tr
      (openRx c t bts arv .process ceHon q samp) := by
  refine ⟨fun suppressed => (by cases suppressed), fun withheld => Or.inr (Or.inl ?_)⟩
  have empty : zeroWindowEmptyAck (openRx c t bts arv .process ceHon q samp) = true :=
    ((Bool.and_eq_true _ _).mp withheld).1
  exact (throttled_process matched clock time rb key empty).symm.trans withheld

end TcpLayerPacedLog
