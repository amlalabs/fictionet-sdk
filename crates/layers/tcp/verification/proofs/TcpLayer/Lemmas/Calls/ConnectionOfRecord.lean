import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Top.Join.RecordEveryReading

/-! # The connection a record holds, in every reading of the log

A record holds a pair only while its connection log has not ended and is for that pair (`stateOf`). A row
past LISTEN has such a record, under every reading. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

namespace TcpLayerCalls

/-- The connection log of a pair a record holds: for that pair, not ended, and past its start or with an active OPEN. -/
theorem connection_of_pair {Message : Type} {cs : List (Inc Message)} {k : Nat}
    {awaits : Option (Lookup.Awaits Address)} {p : Lookup.Pair Address} (holds : p ∈ (stateOf cs k awaits).tcbs) :
    ∃ c log, current cs k = some (c, log) ∧ ended (proj (entries log)) = false ∧ c.pair = p ∧
      (phase c.agreed (proj (entries log)) ≠ .start ∨ activeOpen log = true) := by
  unfold stateOf at holds
  split at holds
  · cases holds
  · rename_i c log now
    refine ⟨c, log, now, ?_⟩
    split at holds
    · cases holds
    · rename_i open_
      refine ⟨Bool.eq_false_iff.mpr open_, ?_⟩
      split at holds
      · split at holds
        · split at holds <;> cases holds
        · split at holds
          · exact ⟨(List.mem_singleton.mp holds).symm, .inr ‹_›⟩
          · cases holds
      · rename_i begun
        exact ⟨(List.mem_singleton.mp holds).symm, .inl (by simpa using begun)⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List (CallsEv Msg)} {h : List LayerEv} {cs : Nat → List (Inc Msg)}

/-- The record of a row past LISTEN holds the pair of the row, in every reading. -/
theorem record_of_row (rel : TcpTopRel mem laws config key cookieKey deviceMtu s log h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog log) cs (tcpCookieTags cookieKey))
    {i : Usize} {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) (four : HasFourTuple row.state) :
    slotRecordId i row ∈ names (toHostLog log) ∧
      recordAt cs (toHostLog log) (slotRecordId i row) = ⟨[endsToPair row.ends], []⟩ := by
  obtain ⟨own, ownReads, rows, -, -⟩ := rel.witness
  obtain ⟨_, -, matched, -⟩ := slot_tcb_inc rows slot four
  exact ⟨matched.in_names, (recordAt_same_reading rel ownReads rows reads matched.in_names).trans
    (recordAt_tcb ownReads rows slot four)⟩

end TcpLayerCalls
