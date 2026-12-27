import TcpLayer.Inv.TopInv.RowDefs.WindowWaits
import TcpLayer.Lemmas.Late.HoldInLog
import TcpLayer.Lemmas.Late.WaitingRow

/-! # What waits behind a closed window, in every reading of the log

The invariant's reading and any other show the same window, and the same data in flight, after as much of the
tail their logs share. So the window is closed with nothing in flight from the same entry on, and what waits now waits
in both (`row_of_closed_wait`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo TcpLayerRtoWhole TcpLayerEcnEcho

set_option autoImplicit false

namespace TcpLayerLate

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {own cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv}

/-- The connection has a row, whose log shows what waits, since when the window is closed, the timeout and the hold
of an ECN-Echo as `inc`'s does. -/
theorem row_of_closed_wait (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (reads₀ : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog l)) {inc : Inc Msg} (member : inc ∈ cs nm)
    (live : ended inc.proto = false) {option : List Nat → Nat} (first : ∀ v vs, option (v :: vs) = v)
    (took : TookScale option inc.agreed inc.proto) {k : Nat} {e : Entry Msg}
    (stood : StoodFrom (WaitsClosed inc.agreed) (entries inc.log) (k + 1)) (from_ : (entries inc.log)[k]? = some e) :
    ∃ at_ row inc₀, ActiveRowInc deviceMtu mem laws s own l at_ row inc₀ ∧ slotRecordId at_ row = nm ∧
      HasFourTuple row.state ∧ WaitsClosed inc₀.agreed (entries inc₀.log) ∧
      (∃ i, StoodFrom (RestedWith true inc₀.agreed) (entries inc₀.log) (i + 1) ∧ (entries inc₀.log)[i]? = some e) ∧
      (∀ p, wholeRto p inc₀.agreed (entries inc₀.log) = wholeRto p inc.agreed (entries inc.log)) ∧
      ∀ {p ends}, EchoHoldsUntil p inc₀.agreed (entries inc₀.log) ends →
        EchoHoldsUntil p inc.agreed (entries inc.log) ends := by
  obtain ⟨waits, zero⟩ := stood.now
  obtain ⟨at_, row, inc₀, active, called, four, waits₀, front₁, front₂, tail, log₁, log₂, one, along⟩ :=
    row_of_wait rel reads₀ rows reads named member live first took waits
  have whole := along tail.length
  rw [List.take_length, ← log₁, ← log₂] at whole
  obtain ⟨⟨same, view⟩, -⟩ := whole
  refine ⟨at_, row, inc₀, active, called, four, ⟨waits₀, same.zero.trans zero⟩, ?_, view.whole, fun held => ?_⟩
  · rw [log₂] at stood from_
    rw [log₁]
    refine stood_alike one (fun n waits => ?_) (fun _ shut => shut.1.1) stood from_
    obtain ⟨⟨same, -⟩, -⟩ := along n
    exact ⟨⟨same.established.trans waits.1.1, same.core.2.1.trans (waits.1.2.1.trans same.core.2.2.1.symm)⟩,
      same.zero.trans waits.2⟩
  · rw [log₁] at held
    rw [log₂]
    exact held_alike one (fun n => (along n).1) held

end TcpLayerLate
