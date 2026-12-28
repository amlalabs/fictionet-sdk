import TcpLayer.Inv.TopInv.RowDefs.WindowProbeExpired
import TcpLayer.Lemmas.Row.Reads.Shut
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Timers.Tick.Row.WaitsAgree

/-! # Which timer counts for the probes of a closed window, on the row and in the log (`ProbeTimer`) -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem RowRecovery.probe_timer (recovery : RowRecovery row inc)
    (kept : WindowProbeSync row inc.agreed (entries inc.log)) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (probing : TcpEffect.probing row = true)
    (waits : windowWaits inc.agreed (entries inc.log) = true) :
    ProbeTimer row inc.agreed (entries inc.log) := by
  obtain ⟨zero, idle, past, -⟩ := TcpEffect.probing_iff.mp probing
  have origin := recovery.handoff_sync four idle.symm
  constructor
  · intro none_
    rw [probePutOff, origin.2 none_, Option.bind_none, Option.isSome_none, Bool.and_false]
  · intro put off
    obtain ⟨o, at_, -⟩ := origin.1 put
    have probe := (recovery.deferred_origin four).idle_probe_sync four idle.symm put o at_
    rw [ite_eq_left ⟨fun same => past.ne' (congrArg UScalar.val same), zero⟩] at probe
    rw [probePutOff, waits, at_, Bool.true_and, Option.bind_some, probe] at off
    rw [windowWaits, Bool.and_eq_true] at waits
    rw [(kept.stall four open_ (by simpa [Shut] using waits.1)).first]
    split at off
    · next far => exact ite_eq_left far
    · cases off

/-- With the count of the probes begun, the retransmission timer of what the layer below put off counts. -/
theorem RowRecovery.put_off_of_begun (recovery : RowRecovery row inc)
    (kept : WindowProbeSync row inc.agreed (entries inc.log)) (waits : TcpLayerTopTimersTickRow.WaitsAgree row inc)
    (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait) (shut : Shut inc.agreed (entries inc.log))
    (put : row.retrans.first_handoff = .Deferred) (begun : row.retrans.probe_since ≠ seq.FAR) :
    probePutOff inc.agreed (entries inc.log) = true := by
  have stall := kept.stall four open_ shut
  have probing := stall.waits begun
  by_contra off
  have none_ := (recovery.probe_timer kept four open_ probing ((waits.window open_).trans probing)).put_off put
    (by simpa using off)
  rw [stall.first, ite_eq_right begun] at none_
  cases none_

/-- A row whose retransmission timer counts for the probes of a closed window probes it. -/
theorem probing_of_put_off (waits : TcpLayerTopTimersTickRow.WaitsAgree row inc) (open_ : row.state ≠ .TimeWait)
    (put : probePutOff inc.agreed (entries inc.log) = true) :
    TcpEffect.probing row = true ∧ Shut inc.agreed (entries inc.log) := by
  simp only [probePutOff, Bool.and_eq_true] at put
  refine ⟨(waits.window open_).symm.trans put.1, ?_⟩
  simp only [windowWaits, Bool.and_eq_true] at put
  exact put.1.1

variable {deviceMtu : Aeneas.Std.U32}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}

/-- The reports are on in the row just when they are on in the log. -/
theorem reportsOn_of_row (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    reportsOn tcpEndpointConfig (entries inc.log) = TcpLayerRetransmitTimeout.reportsOn row := by
  rw [matched.settings_sync.2.2.2.2.2.2.1]
  unfold TcpLayerRetransmitTimeout.reportsOn
  cases row.settings.reports <;> rfl

end TcpLayerTopRowRecovery
