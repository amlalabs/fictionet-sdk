import TcpLayer.Lemmas.Data.Align.RecReadsPrefixProtoAlign
import TcpLayer.Top.Calls.DialledRow

/-! # The row that took the answer to its SYN, and nothing since

`Answered row irs edge`: what the row says after the `<SYN,ACK>` alone. `Answered.log` and `Answered.of_log`: this is what
the log of its connection says (`AnswerIn`), when the record received one segment. `NameAnswered.still`: the row of a
name says so as long as the record receives nothing more. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle} {nm : TcpName} {row : conn.Conn Bf Rn}
  {cs : Nat → List (Inc Msg)} {c : Inc Msg} {net : Network} {irs edge : Nat} {x : Rx}

/-- The row took a SYN at `irs` without timestamps that acknowledges its own SYN, and no octet. It offered the octets up
to `edge`. -/
structure Answered (row : conn.Conn Bf Rn) (irs edge : Nat) : Prop where
  past : TcpEffect.Synchronized row.incarnation.state
  least : (⟨irs, .Off, irs + 1, edge⟩ : TcpEffect.Received) ≤ TcpEffect.received row
  next : row.incarnation.recv.next.val = irs + 1
  acks : UInt32.ofNat row.incarnation.send.una.val = UInt32.ofNat row.incarnation.send.iss.val + 1

/-- Past the handshake a row has the pair of its connection, and it is not in SYN-SENT. -/
theorem four_of_synchronized {state : conn.State} (past : TcpEffect.Synchronized state) :
    HasFourTuple state ∧ state ≠ .SynSent := by
  obtain ⟨closed, listen, sent, received⟩ := past
  cases state <;> simp_all [HasFourTuple]

theorem Answered.log (answered : Answered row irs edge)
    (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (one : (rxs (ranIn (toHostLog (project l)) (tcpNameId nm))).length ≤ 1) :
    ∃ x, AnswerIn (ranIn (toHostLog (project l)) (tcpNameId nm)) x := by
  sorry

theorem Answered.of_log (dialled : DialledRow laws config key cookieKey deviceMtu s l nm row cs c net)
    (past : TcpEffect.Synchronized row.incarnation.state)
    (least : (⟨irs, .Off, irs + 1, edge⟩ : TcpEffect.Received) ≤ TcpEffect.received row)
    (answer : AnswerIn (ranIn (toHostLog (project l)) (tcpNameId nm)) x) {iss : UInt32}
    (selected : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).iss = some iss)
    (acks : (sndState c.agreed (ranIn (toHostLog (project l)) (tcpNameId nm))).una = iss + 1) :
    Answered row irs edge := by
  obtain ⟨four, begun⟩ := four_of_synchronized past
  have matched := dialled.active.2.2.2
  sorry

end TcpTop
