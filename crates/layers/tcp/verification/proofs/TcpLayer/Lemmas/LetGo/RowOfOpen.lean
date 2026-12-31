import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.LetGo.Readings
import TcpLayer.Lemmas.Timers.Finished.WakeFarFacts

/-! # A connection open in some reading of the log is the connection of a row (`row_of_open`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLetGo

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}

/-- A connection open in some reading, with an event of the protocol, is the connection of a row in the
invariant's reading `own`, with the same events up to the SYN it was opened again with. -/
theorem row_of_open {own cs : Nat → List (Inc Msg)}
    (reads₀ : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) (some_ : inc.proto ≠ []) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      inc₀ ∈ own nm ∧ Uniq.ProtoRel inc₀.proto inc.proto := by
  have given₀ := reads₀.1 nm named
  obtain ⟨inc₀, member₀, live₀, rel⟩ := open_in_clean given₀ (reads.1 nm named)
    (rows.reopen_no_syn_data nm named) (rows.listen_start_clean nm named) member live some_
  obtain ⟨at_, row, slot, open_, rfl, same⟩ : ActiveRowOwns deviceMtu mem laws s l nm inc₀ := by
    by_contra other
    have closed := (rows.closed_inc_ended nm named inc₀ member₀ other).1
    rw [live₀] at closed; cases closed
  exact ⟨at_, row, inc₀, ⟨slot, open_,
    TcpLayerTopTimersFinished.getLast?_of_not_ended given₀.2.1 member₀ live₀, same⟩, rfl, member₀, rel⟩

end TcpLayerLetGo
