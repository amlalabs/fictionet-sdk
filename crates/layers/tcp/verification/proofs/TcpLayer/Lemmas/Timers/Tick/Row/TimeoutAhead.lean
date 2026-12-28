import TcpLayer.Lemmas.Timers.Tick.Row.FirstProbe
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc.Spec
import TcpLayer.Lemmas.Timers.Tick.Slot

/-! # A user timeout that `idle_due` let through has not run out

`TimeoutAhead` says that the row's user timeout is not reached. Then no wait of the row is as old as the user
timeout: neither that of a segment (`TimeoutAhead.since`) nor that of the first unanswered probe of a closed window
(`TimeoutAhead.probes`). -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersUserTimeout (ProbesInTime)

set_option autoImplicit false

namespace TcpLayerTopTimersTickRow

/-- The row's user timeout is set for its waits and not reached at `now`. -/
structure TimeoutAhead {Bf Rn : Type} (row : conn.Conn Bf Rn) (now : U64) : Prop where
  off : row.idle = .Off ↔ row.keep_alive_ms = seq.FAR ∧ row.user_timeout_ms = seq.FAR
  exact_ : row.idle = .On → row.user_timeout_at.val = userTimeoutDeadline row
  ahead : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val)
  notFar : ¬ idleUtAtFar row now
  syn : TcpEffect.halfOpenPassive row = true → row.send.una = row.send.iss

theorem TimeoutAhead.of_slot {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now clk : U64} {ro ao : Bool} {i : Usize} {row : conn.Conn Bf Rn}
    (slot : TcpLayerTopTimersTickSlot.SlotInv laws config key cookieKey deviceMtu cs l clk ro ao i row)
    (four : HasFourTuple row.state)
    (ahead : ¬ (row.user_timeout_at.val ≤ now.val ∧ row.user_timeout_at.val < seq.FAR.val))
    (notFar : ¬ idleUtAtFar row now) : TimeoutAhead row now where
  off := slot.slot_wf.idle_off_iff
  exact_ on := (slot.idle_deadlines_exact.2.2.2.1 on).2
  ahead := ahead
  notFar := notFar
  syn half := (slot.syn_una_iss_sync four).1 (.inr ((TcpEffect.halfOpenPassive_iff row).mp half).1)

variable {Bf Rn : Type} {row : conn.Conn Bf Rn} {now : U64}

/-- The user timeout of a row that waits for the peer. A listener's half-open row waits until its SYN,ACK was due
again. -/
theorem userTimeoutDeadline_of_undelivered (four : HasFourTuple row.state) (open_ : row.state ≠ .TimeWait)
    (set_ : row.user_timeout_ms ≠ seq.FAR)
    (unanswered : ¬ (row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true ∧ row.send.una ≠ row.send.iss))
    (syn : TcpEffect.halfOpenPassive row = true → row.send.una = row.send.iss)
    (waiting : TcpEffect.undelivered row = true) :
    let timeout := min ((TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val) seq.FAR.val
    userTimeoutDeadline row =
      if TcpEffect.halfOpenPassive row = true then
        if row.retrans.retransmissions = 0#u8 then seq.FAR.val
        else if TcpEffect.resendLeft row then timeout else max timeout (TcpEffect.resendUntil row).val
      else timeout := by
  rw [userTimeoutDeadline_of_hasFourTuple row four open_, ite_eq_right set_,
    ite_eq_right fun answered => unanswered ⟨answered.1, answered.2.1, by simpa using answered.2.2⟩, ite_eq_left waiting]
  by_cases half : TcpEffect.halfOpenPassive row = true
  · rw [TcpEffect.undeliveredSince_of_syn (syn half)]
  · simp only [half]; rfl

/-- The wait of a row whose user timeout is ahead is shorter than the user timeout. -/
theorem TimeoutAhead.since (timeout : TimeoutAhead row now) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) (set_ : row.user_timeout_ms ≠ seq.FAR)
    (unanswered : ¬ (row.send.window = 0#u64 ∧ TcpEffect.resendAnswered row = true))
    (waiting : TcpEffect.undelivered row = true)
    (again : ¬ (TcpEffect.halfOpenPassive row = true ∧ row.retrans.retransmissions = 0#u8))
    (until_ : TcpEffect.halfOpenPassive row = true → TcpEffect.resendLeft row = false →
      now.val < (TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val ∨
        (TcpEffect.resendUntil row).val ≤ now.val ∧ (TcpEffect.resendUntil row).val < seq.FAR.val) :
    now.val < (TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val := by
  by_contra late
  have on : row.idle = .On := by
    cases idle : row.idle with
    | On => rfl
    | Off => exact absurd (timeout.off.mp idle).2 set_
  have deadline := (timeout.exact_ on).trans (userTimeoutDeadline_of_undelivered four open_ set_
    (fun answered => unanswered ⟨answered.1, answered.2.1⟩) timeout.syn waiting)
  have ahead := timeout.ahead
  have nowLe := u64_val_le_far now
  have below : row.user_timeout_ms.val < seq.FAR.val :=
    (u64_val_le_far _).lt_of_ne fun same => set_ (UScalar.eq_of_val_eq same)
  by_cases last : now = seq.FAR
  · exact timeout.notFar ⟨last, below, four, open_, fun answered => unanswered ⟨answered.1, answered.2.1⟩, again, waiting,
      Nat.le_sub_of_add_le (by change row.user_timeout_ms.val + _ ≤ _; omega)⟩
  have notLast : now.val ≠ seq.FAR.val := fun same => last (UScalar.eq_of_val_eq same)
  by_cases half : TcpEffect.halfOpenPassive row = true
  · rw [ite_eq_left half, ite_eq_right fun none_ => again ⟨half, none_⟩] at deadline
    cases left_ : TcpEffect.resendLeft row with
    | true => rw [left_, ite_eq_left rfl] at deadline; omega
    | false =>
      have := (until_ half left_).resolve_left late
      rw [left_, ite_eq_right Bool.false_ne_true] at deadline
      omega
  · rw [ite_eq_right half] at deadline
    omega

/-- While the user timeout is ahead the probes of a closed window are in time. -/
theorem TimeoutAhead.probes {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM} {deviceMtu : U32}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} (timeout : TimeoutAhead row now)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (open_ : row.state ≠ .TimeWait) : ProbesInTime inc.agreed (entries inc.log) now.val := by
  intro waits _ ms f set_ first
  have stall := matched.window_probe_sync.stall four open_ (shut_of_windowWaits waits)
  have begun : row.retrans.probe_since ≠ seq.FAR := fun far => by
    rw [stall.first, ite_eq_left far] at first
    cases first
  have probing := stall.waits begun
  obtain ⟨-, flat, past, -⟩ := TcpEffect.probing_iff.mp probing
  have waiting : TcpEffect.undelivered row = true := undelivered_iff_waits.mpr (by
    cases put : row.retrans.first_handoff with
    | Deferred => exact .inl (.inr put)
    | None => exact .inr fun unprobed => nomatch (stall.unprobed put unprobed).symm.trans first)
  rw [first_probe matched four open_ probing waits] at first
  rw [matched.settings_sync.2.2.2.1] at set_
  split at first
  · cases first
  split at set_
  · cases set_
  next finite =>
  cases first
  cases set_
  have opened : TcpEffect.halfOpenPassive row ≠ true := fun half =>
    past.ne (congrArg UScalar.val (timeout.syn half)).symm
  exact timeout.since four open_ finite (fun answered => (TcpEffect.resendAnswered_iff.mp answered.2).2 flat)
    waiting (fun half => opened half.1) fun half => absurd half opened

end TcpLayerTopTimersTickRow
