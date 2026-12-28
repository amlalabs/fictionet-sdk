import TcpLayer.Effect.Alive.UndeliveredSince
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree

/-! # Since when a closed window leaves the probes of a row unanswered

RFC 9293 section 3.8.6.1: the user timeout of a closed window runs from the first probe that the peer left
unanswered. The row has that time in `TcpEffect.undeliveredSince`. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

variable {Bf Rn : Type} {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM} {deviceMtu : U32}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- While a segment waits no probe of a closed window has gone. -/
theorem unprobed_of_waits (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (waits : SegmentWaits row) : row.retrans.probe_ms = 0#u64 := by
  by_contra probed
  have asks := matched.window_probe_sync.asks four open_
  rcases waits with sent | put
  · exact sent.ne (congrArg UScalar.val (TcpEffect.probing_iff.mp (asks.probing (.inl probed))).2.1).symm
  · exact nomatch (asks.handoff probed).symm.trans put

theorem shut_of_windowWaits {a : Agreed} {log : List (Entry Msg)} (waits : windowWaits a log = true) : Shut a log := by
  simp only [windowWaits, Bool.and_eq_true] at waits
  exact waits.1

/-- A row that probes has the time of the first probe that is unanswered. -/
theorem first_probe (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (probing : TcpEffect.probing row = true)
    (waits : windowWaits inc.agreed (entries inc.log) = true) :
    (windowProbes inc.agreed (entries inc.log)).2.2 =
      if TcpEffect.undeliveredSince row = seq.FAR then none
      else some (TcpEffect.undeliveredSince row).val := by
  obtain ⟨closed, -, past, -⟩ := TcpEffect.probing_iff.mp probing
  rw [(matched.window_probe_sync.stall four open_ (shut_of_windowWaits waits)).first,
    show TcpEffect.undeliveredSince row = row.retrans.probe_since from ite_eq_left ⟨closed, past⟩]

end TcpLayerTopTimersTickRow
