import TcpLayer.Effect.Output.ProbingFinNotSent
import TcpLayer.Inv.TopInv.RowDefs.ProbePast
import TcpLayer.Lemmas.NothingLeft.RowAcked
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Lemmas.Timers.Tick.Bridges.TimerExpiryLogKept

/-! # A row whose window is closed with nothing in flight

The log says the same (`restedWith_of_row`), so while nothing waits the row's persist timer stands still, and text or a
FIN that comes to wait finds no timer that has run out (`probePast_queued`, RFC 9293 section 3.8.6.1). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

variable {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {row next : conn.Conn Bf Rn} {inc : Inc Msg}
  {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag}

theorem restedWith_of_row (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) (member : inc ∈ cs nm)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (shut : row.send.window = 0#u64) (idle : row.send.max = row.send.una)
    (acked : row.send.iss.val < row.send.una.val) : RestedWith true inc.agreed (entries inc.log) := by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm matched.in_names).2.2.2.2.2.2.2.2 inc member
  obtain ⟨-, una, nxt, synAcked, -⟩ := matched.snd_sync four (by rw [idle]; exact acked)
  have synAcked : (sndState inc.agreed inc.proto).synAcked = true := synAcked.trans (decide_eq_true acked)
  exact ⟨⟨Bool.and_eq_true_iff.mpr
      ⟨TcpLayerTopTimersTickBridges.sndState_synAcked_imp_peerSyn _ trace.events_ok synAcked, synAcked⟩,
      una.trans (nxt.trans (by rw [idle])).symm⟩,
    Bool.and_eq_true_iff.mpr ⟨synAcked, (TcpLayerTopRowEmitRecords.adoptedZero_iff_window matched four open_ acked
      (congrArg UScalar.val idle).ge).mpr shut⟩⟩

/-- What a call queues behind a closed window waits from now on: its persist timer has not run out. -/
theorem probePast_queued {at_ : U64} {held : Prop} (past : ProbePast at_ row)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog l) cs cookies) (member : inc ∈ cs nm)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (wf : HasFourTuple row.state → ConnectedRowWfWith laws held row)
    (waits : WindowWaits row inc.agreed (entries inc.log)) (state : next.state = row.state)
    (window : next.send.window = row.send.window) (max_ : next.send.max = row.send.max)
    (una : next.send.una = row.send.una) (iss : next.send.iss = row.send.iss) (retrans : next.retrans = row.retrans)
    (rto : TcpEffect.rtoMs next = TcpEffect.rtoMs row) (persist : next.timers.persist = row.timers.persist) :
    ProbePast at_ next := by
  intro four open_ on
  by_cases was : TcpEffect.probing row = true
  · exact past.frame state (fun _ => was) (congrArg (·.probe_ms) retrans) (congrArg (·.una_since) retrans) rto
      (.inl persist) four open_ on
  obtain ⟨shut, idle, acked, -⟩ := TcpEffect.probing_iff.mp on
  have shut := window.symm.trans shut
  have idle := max_.symm.trans (idle.trans una)
  have acked : row.send.iss.val < row.send.una.val := by rw [← iss, ← una]; exact acked
  have stopped : ¬ TcpLayerTopTimersWaits.Waits row :=
    fun waits => was (TcpEffect.probing_iff_waits.mpr ⟨shut, idle, acked, waits⟩)
  have before : HasFourTuple row.state := state ▸ four
  have calm := waits.calm (state ▸ open_) (restedWith_of_row reads member matched before (state ▸ open_) shut idle acked)
    (TcpLayerNothingLeft.not_dataWaits matched before (wf before) (.inl stopped))
  exact ProbePast.of_far (persist.trans calm.persist) four open_ on

end TcpLayerLate
