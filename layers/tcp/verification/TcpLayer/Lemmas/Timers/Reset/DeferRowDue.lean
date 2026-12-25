import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Recoverable.Entry

/-! # `DueInv` at a row that is put off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHostDue

set_option autoImplicit false

namespace TcpLayerTopTimersReset

/-- A row put off below owes no segment and has its mark: it is asked for again. -/
theorem changedDue_deferRow {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)} {at_ : Usize}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {retrans : conn.RetransLimits} {timers : conn.Timers} {keepAlive userTimeout : U64}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (times : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ s.clock.val)
    (due : DueInv deviceMtu mem laws s cs l) (was : ActiveRowInc deviceMtu mem laws s cs l at_ row inc)
    (clock : s.clock.val ≤ s'.clock.val) (calls : ∀ t nm, CallsEv.deferred t nm ∈ l → CallsEv.deferred t nm ∈ l')
    (put : CallsEv.deferred s'.clock.val (slotRecordId at_ row) ∈ l') (reset : row.reset = .None)
    (ack : timers.ack = row.timers.ack)
    (flight : row.send.una.val < row.send.max.val → timers.retransmit = row.timers.retransmit)
    (waits : WindowWaits { row with
      owes := false
      incarnation := { row.incarnation with
        retrans := retrans, timers := timers, keep_alive_at := keepAlive, user_timeout_at := userTimeout
        cold_mask := row.incarnation.cold_mask ||| conn.COLD_DEFERRED } } inc.agreed (entries inc.log)) :
    ChangedDue deviceMtu mem laws s' cs l' at_ { row with
      owes := false
      incarnation := { row.incarnation with
        retrans := retrans, timers := timers, keep_alive_at := keepAlive, user_timeout_at := userTimeout
        cold_mask := row.incarnation.cold_mask ||| conn.COLD_DEFERRED } } inc := by
  have mark := TcpEffect.cold_mark row.cold_mask
  refine changedDue_of_ready (.inr mark) (fun idx rx _ arrived needs unanswered => ?_)
    (fun t0 _ outstanding => (due.unacked_rto_armed at_ row inc t0 was outstanding).1) (fun _ outstanding => ?_)
    (fun _ => waits) (absurd reset)
  · obtain ⟨open_, noListen, noSyn, armed⟩ := due.ack_deadline_armed at_ row inc idx rx was arrived needs unanswered
    refine ⟨open_, noListen, noSyn, ?_⟩
    rcases armed with ⟨owed, _⟩ | ⟨owed, _, below⟩ | timer
    · refine .inr (.inl ⟨owed, mark, ?_⟩)
      obtain ⟨entry, logged, read⟩ := List.mem_filterMap.1 (List.mem_of_getElem? arrived)
      have time : entry.time = rx.t := by
        cases entry with
        | received _ _ => cases read; rfl
        | wire event => cases event <;> cases read; rfl
        | user _ call => cases call <;> cases read
        | _ => cases read
      have before := TcpLayerTopRecoverable.entries_time_le_of_hostReads reads times was.2.2.2.in_names inc
        (List.mem_of_getLast? was.2.2.1) entry logged
      exact (Nat.lt_or_ge s'.clock.val (rx.t + ackDelayMs)).imp
        (fun soon => ⟨_, put, (time ▸ before).trans clock, soon⟩) id
    · exact .inr (.inl ⟨owed, mark, below.imp (fun ⟨t, old, late⟩ => ⟨t, calls _ _ old, late⟩) (·.trans clock)⟩)
    · exact .inr (.inr (ack ▸ timer))
  · have kept := due.unacked_retransmit_armed at_ row inc was outstanding
    rw [← flight outstanding] at kept
    exact kept.imp_right (.imp_left (·.clock_mono clock))

end TcpLayerTopTimersReset
