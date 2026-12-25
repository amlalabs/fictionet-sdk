import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Timers.Waited

/-! # What waits starts to wait after an arrival

An arrival ends with `start_wait`. `ProcRowOk.waited` carries the clauses of the row that the arrival left over
that step: it moves the persist timer to an earlier time and settles the wake time, and no other clause reads
those two. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataGeneralProcRow

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {at_ : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

theorem ProcRowOk.waited (ok : ProcRowOk mem laws config key cookieKey deviceMtu s l at_ row inc)
    (live : row.state ≠ .Closed) :
    ProcRowOk mem laws config key cookieKey deviceMtu s l at_ (TcpEffect.waitedRow row) inc := by
  by_cases listen : row.state = .Listen
  · rw [TcpEffect.waitedRow_idle (ok.slot_wf.listener_empty listen)
      (TcpEffect.finUnsent_none row (ok.pre_sync_clean.2.1 listen).1)]
    exact ok
  have four : HasFourTuple row.state := by
    cases state : row.state <;> simp [HasFourTuple, state] at live listen ⊢
  have wf := ok.slot_wf.connected four
  have wait := TimersWaited.of_waited row
  obtain ⟨persist, wake, moved⟩ : ∃ persist wake, TcpEffect.waitTimers row =
      { row.incarnation.timers with persist, wake } := ⟨_, _, wait.others⟩
  rw [TcpEffect.waitedRow, moved] at wait ⊢
  have matched := TcpLayerTopFrame.rowMatchesInc_row_frame
    (row' := { row with incarnation.timers := { row.incarnation.timers with persist, wake } })
    (fun _ part _ => by
      cases part <;> first | exact rfl | simp [TcpLayerTopFrame.Part.Same]) wf.matched.1
  have timer : QueuedOutputTimer row s.clock → QueuedOutputTimer
      { row with incarnation.timers := { row.incarnation.timers with persist, wake } } s.clock :=
    .imp_left (.imp_left wait.persist.armed)
  exact { ok with
    slot_wf := ok.slot_wf.frame rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun closed => absurd closed live) (fun listens => absurd listens listen)
      fun _ => { wf with matched := ⟨matched, wf.matched.2⟩ }
    persist_floor := wait.persist.floor le_rfl (Nat.le_trans (by decide) wf.rto_min) ok.persist_floor
    persist_at_una := wait.persist.wake wf.una_le_next wf.next_le_max fun same => by
      unfold PersistWake
      rw [same]
      exact ok.persist_at_una
    timers_wake_eq := wait.wake_eq ok.timers_wake_eq
    zwp_armed := fun edge shut some_ => (ok.zwp_armed edge shut some_).imp_left fun held una =>
      (held una).imp_right (.imp_left wait.persist.armed)
    fin_queued_progress := fun queued =>
      (ok.fin_queued_progress queued).imp_right (.imp_right timer)
    unsent_progress := fun four opened some_ settled =>
      (ok.unsent_progress four opened some_ settled).imp_right timer
    resend_owed := ⟨ok.resend_owed.synAck, fun back =>
      ok.resend_owed.front ⟨back.next, back.out, back.rxt, back.stamps, back.probe⟩⟩
    text_kept := ok.text_kept.of_frame id (persist := wait.persist.elim
      (fun same => Nat.le_of_eq (congrArg UScalar.val same)) fun sooner => Nat.le_of_lt sooner.1) }

end TcpLayerTopDataGeneralProcRow
