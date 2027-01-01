import TcpLayer.Effect.Alive.PutOff
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.DeferRow

/-! # `DueInv` at a row that is put off -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrameHost TcpLayerTopFrameHostDue
open TcpLayerTopTimersChosen (deferRow)

set_option autoImplicit false

namespace TcpLayerTopTimersReset

/-- A row put off below owes no segment and has its mark: it is asked for again. -/
theorem changedDue_deferRow {deviceMtu : U32} {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)} {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row armed : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc2 : Inc Msg} {plan : output.Plan} {now : U64}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (step : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row (deferRow armed) init inc inc2)
    (reads : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs
      (tcpCookieTags cookieKey))
    (times : ∀ e ∈ toHostLog l, ∀ t, e.time = some t → t ≤ s.clock.val)
    (due : DueInv deviceMtu mem laws s cs l) (live : row.state ≠ .Closed) (reset : row.reset = .None)
    (arm : output.Conn.arm_deferred_first iR iM eR eM row plan now = ok armed)
    (put : CallsEv.deferred s'.clock.val (slotRecordId at_ row) ∈ evs) (proto : inc2.proto = inc.proto)
    (agreed : inc2.agreed = inc.agreed)
    (waits : WindowWaits (deferRow armed) inc2.agreed (entries inc2.log))
    (answered : RetransmittedOnExpiry inc.agreed (entries inc.log) → RetransmittedOnExpiry inc2.agreed (entries inc2.log)) :
    ChangedDue deviceMtu mem laws s' cs' (l ++ evs) at_ (deferRow armed) inc2 := by
  have was := active_before step live
  have mark := TcpEffect.cold_mark armed.cold_mask
  obtain ⟨state, reset', owed, ack, send, flight, progress⟩ : (deferRow armed).state = row.state ∧
      (deferRow armed).reset = row.reset ∧ (deferRow armed).ack_owed = row.ack_owed ∧
      (deferRow armed).timers.ack = row.timers.ack ∧ (deferRow armed).send = row.send ∧
      (row.send.una.val < row.send.max.val → (deferRow armed).timers.retransmit = row.timers.retransmit) ∧
      (∀ clock, RtoProgressClock row clock → RtoProgressClock (deferRow armed) clock) := by
    rcases TcpEffect.arm_deferred_first_shape _ _ _ _ arm with rfl | ⟨why, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => id⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun out => absurd (congrArg UScalar.val why.empty) out.ne', fun _ => id⟩
  refine changedDue_of_ready (.inr mark) (fun idx rx _ arrived needs unanswered => ?_) (fun t0 _ outstanding => ?_)
    (fun _ outstanding => ?_) (fun _ => waits)
    (fun _ => TcpLayerTopTimersChosen.deferRow_resendKept arm (due.resend_kept at_ row inc was) step.clk_le answered)
    (absurd (reset'.trans reset))
  · rw [proto] at arrived
    rw [agreed, proto] at needs unanswered
    obtain ⟨open_, noListen, noSyn, armed⟩ := due.ack_deadline_armed at_ row inc idx rx was arrived needs unanswered
    rw [state, owed, ack, recordId_eq step]
    refine ⟨open_, noListen, noSyn, ?_⟩
    rcases armed with ⟨owes, _⟩ | ⟨owes, _, below⟩ | timer
    · refine .inr (.inl ⟨owes, mark, ?_⟩)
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
        (fun soon => ⟨_, List.mem_append_right _ put, (time ▸ before).trans step.clk_le, soon⟩) id
    · exact .inr (.inl ⟨owes, mark,
        below.imp (fun ⟨t, old, late⟩ => ⟨t, List.mem_append_left _ old, late⟩) (·.trans step.clk_le)⟩)
    · exact .inr (.inr timer)
  · rw [agreed, proto] at outstanding
    rw [send]
    exact (due.unacked_rto_armed at_ row inc t0 was outstanding).1
  · rw [send] at outstanding
    have kept := due.unacked_retransmit_armed at_ row inc was outstanding
    rw [state, flight outstanding]
    exact kept.imp_right (.imp_left fun runs => progress _ (runs.clock_mono step.clk_le))

end TcpLayerTopTimersReset
