import TcpLayer.Lemmas.Late.RowReading
import TcpLayer.Top.Calls.AnswerWindow
import TcpLayer.Top.Calls.FirstText
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # The first text of a connection whose SYN was answered

`Answers.first_text`: a connection of the host that got the answer to its SYN, and sent text since, sent a segment with the
first octets that the application gave SEND, right behind its SYN. No SYN of the host has text (`OurSynsWs`), so the log of
the connection has none in any reading. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem Answers.first_text (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} (member : c ∈ cs nm)
    (live : ended c.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TcpLayerLetGo.TookScale option c.agreed c.proto) {iss : UInt32} {window : Nat}
    (answers : Answers c.agreed c.proto iss window) (some_ : sentNew c.agreed (entries c.log) ≠ 0) :
    ∃ x ∈ txs c.proto, x.seg.header.seq = iss + 1 ∧ x.seg.header.flags.syn = false ∧ x.seg.header.flags.ack = true ∧
      x.seg.header.flags.rst = false ∧ x.seg.data ≠ [] ∧ x.seg.data <+: sendStream (entries c.log) := by
  obtain ⟨selected, -, opened, -⟩ := answers.reads
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨own, reads₀, plus, -⟩ := inv.witness
  have past : phase c.agreed c.proto ≠ .start := by
    rw [phase_synchronized_of_established opened]; exact nofun
  obtain ⟨_, _, _, active, -, -, -, same, -⟩ := TcpLayerLate.row_same_events inv.toRel reads₀ plus.rows reads named member
    live (TcpLayerNothingLeft.holds_tcb live (.inl past)) first took
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 c member
  exact TcpTop.first_text trace.1 trace.events_ok trace.send_data
    ((congrArg (∀ y ∈ ourSyns ·, y.data = []) same).mp active.2.2.2.our_syns_ws.2.2.2) selected some_

#print axioms Answers.first_text

end TcpTop
