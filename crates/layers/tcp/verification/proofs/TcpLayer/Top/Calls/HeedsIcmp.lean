import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.HandshakeStays.HardIcmp
import TcpLayer.Lemmas.NothingLeft.OpenRow

/-! # A connection that is being opened does not outlast a hard ICMP error

"SHOULD abort the connection" (RFC 1122 4.2.3.9): the error for a segment in flight closes it in the call that brings the error. So
the last event of the record of one that is still being opened is no such error (`HeedsIcmp`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- The error quotes a segment of the row that is in flight. -/
def Quotes (row : conn.Conn Bf Rn) (e : IcmpError Msg) : Prop :=
  row.incarnation.send.iss.val < row.incarnation.send.max.val ∧ ∃ quoted, e.quotedSeq = some quoted ∧
    le32 (UInt32.ofNat row.incarnation.send.una.val) quoted = true ∧ lt32 quoted (UInt32.ofNat row.incarnation.send.max.val) = true

/-- The record's last event is no ICMP error that ends the connection, for a segment in flight. -/
def HeedsIcmp (log : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) : Prop :=
  ∀ t e, ((subLog nm (toHostLog log)).map Tagged.ev).getLast? = some (.entry (.icmp t e)) →
    TcpLayerHandshakeStays.Fatal e → ¬ Quotes row e

/-- The log and the row agree on what is in flight. -/
theorem inFlight_iff (rows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (active : ActiveRowInc deviceMtu mem laws s cs l i row inc) (four : HasFourTuple row.incarnation.state) (e : IcmpError Msg) :
    e.seqInFlight inc.agreed inc.proto = true ↔ Quotes row e := by
  have wf := (rows.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  unfold IcmpError.seqInFlight Quotes
  dsimp only
  by_cases went : row.send.iss.val < row.send.max.val
  · obtain ⟨iss, una, next, -⟩ := active.2.2.2.snd_sync four went
    rw [iss, una, next]
    cases e.quotedSeq <;> simp [went]
  · rw [SendStream.iss_none_of_ourSyns_nil _ (active.2.2.2.unsent_syn_no_syns four (by omega)).1]
    simp [went]

end TcpTop
