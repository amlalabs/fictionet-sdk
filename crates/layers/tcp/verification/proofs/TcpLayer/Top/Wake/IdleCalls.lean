import TcpLayer.Effect.Stream.SendRoom
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.ResetsFirst
import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Effect.User.Close
import TcpLayer.Effect.User.ConsumeNonempty
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Wake.IdleUntil

/-! # The calls that leave an idle host idle

A call of the application gives an idle host (`IdleUntil`) work only where its answer says so: an OPEN that names
a connection, a CLOSE or an ABORT that is taken, a SEND that took octets, a read after which the row owes. With
every other answer the host has nothing to do before the wake it was idle until. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin
open TcpLayerTopCloseSpec (abort_spec resetOwes tick_time_wait_due_spec)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {s next : Tcp M Bf Rn Rw Ow} {wake now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
  {back : Option (conn.Conn Bf Rn) → Rw}

/-- The row an idle host hands out is idle. -/
theorem IdleUntil.row_mut (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back)) :
    RowIdle wake row := by
  obtain ⟨found, _, read, again⟩ := laws.read_row_mut s.rows at_
  obtain rfl : found = some row := congrArg Prod.fst (Library.ok_inj (again.symm.trans select))
  exact idle.rows at_ row (slotSome_of_read laws idle.counted read)

/-- An idle host is idle with an idle row written back. -/
theorem IdleUntil.write (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {old : conn.Conn Bf Rn}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some old, back))
    (written : next.rows = back (some row)) (quiet : RowIdle wake row)
    (length : next.owed_len = s.owed_len := by rfl) (mask : next.deferred_mask = s.deferred_mask := by rfl) :
    IdleUntil mem next wake :=
  idle.frame length mask (by rw [written]; exact (laws.write_row_mut _ _ _ _ select row).1) fun i found slot => by
    by_cases chosen : i = at_
    · subst chosen
      obtain ⟨rfl, -⟩ := (slot_write laws select written).2.1 found slot
      exact .inl quiet
    · exact .inr ⟨found, ((slot_write laws select written).1 i found chosen).mp slot, rfl, rfl, rfl⟩

/-- An idle host is idle with an empty place written back as it was. -/
theorem IdleUntil.vacant (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (none, back)) :
    IdleUntil mem { s with rows := back none } wake := by
  rw [laws.keep_vacant_row _ _ _ select]
  exact idle

/-- The clock of an idle host may step. -/
theorem IdleUntil.stepped (idle : IdleUntil mem s wake) (now : U64) :
    IdleUntil mem (TcpLayerStepClock.stepped s now) wake := by
  rw [TcpLayerStepClock.stepped_eq]
  exact idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)

/-- The MTU of the device gives no work. -/
theorem IdleUntil.set_device_mtu (idle : IdleUntil mem s wake) {mtu : U32}
    (run : Tcp.set_device_mtu mem s mtu = ok next) : IdleUntil mem next wake := by
  obtain rfl := Library.ok_inj ((TcpEffect.Tcp.set_device_mtu_eq mem s mtu).symm.trans run)
  exact idle.frame (rows := fun _ row slot => .inr ⟨row, slot, rfl, rfl, rfl⟩)

/-- The room of a send buffer, whatever the caller writes in it. -/
theorem IdleUntil.send_room (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {who : _}
    {room : Option (Slice U8 × Slice U8)} {restore : _} (run : stream.Tcp.send_room mem s who = ok (room, restore))
    (written : Option (Slice U8 × Slice U8)) : IdleUntil mem (restore written) wake := by
  cases (TcpEffect.send_room_effect mem s who room restore).mp run with
  | missing named =>
    cases (TcpEffect.named_mut_effect _ _ _ _ _).mp named with
    | missing select => exact idle.vacant laws select
    | stale select _ => exact idle.write laws select rfl (idle.row_mut laws select)
  | live named _ =>
    cases (TcpEffect.named_mut_effect _ _ _ _ _).mp named with
    | live select _ =>
      have quiet := idle.row_mut laws select
      exact idle.write laws select rfl quiet

/-- A SEND that took no octet. -/
theorem IdleUntil.write_send_at (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {data : Slice U8} {said : _}
    (run : stream.Tcp.write_send_at mem s now at_ data = ok (said, next))
    (none_ : ∀ count, said = .Ok count → ¬ count > 0#usize) :
    IdleUntil mem next wake := by
  unfold stream.Tcp.write_send_at at run
  obtain ⟨⟨_ | row, back⟩, select, run⟩ := Library.bind_ok_inv run <;>
    simp only [Std.uncurry_apply_pair] at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.vacant laws select
  have quiet := idle.row_mut laws select
  repeat' first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       first | exact idle.write laws select rfl quiet | exact absurd ‹_› (none_ _ rfl))
    | (have step := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := step; split_pairs)
    | (simp only [Std.uncurry_apply_pair] at run)
    | (split at run)

/-- A read after which the row owes nothing. -/
theorem IdleUntil.read_recv_at (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {out read : Slice U8} {said : _}
    (run : stream.Tcp.read_recv_at mem s now at_ out = ok (said, next, read))
    (owes : ∀ count, said ≠ .Ok (count, true)) :
    IdleUntil mem next wake := by
  unfold stream.Tcp.read_recv_at at run
  obtain ⟨⟨_ | row, back⟩, select, run⟩ := Library.bind_ok_inv run <;>
    simp only [Std.uncurry_apply_pair] at run
  · obtain ⟨-, same⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, -⟩ := Prod.mk.inj same
    exact idle.vacant laws select
  have quiet := idle.row_mut laws select
  repeat' first
    | (obtain ⟨rfl, same⟩ := Library.ok_pair_inj run
       obtain ⟨rfl, -⟩ := Prod.mk.inj same
       first
       | exact idle.write laws select rfl quiet
       | (obtain ⟨reset, timers⟩ := TcpEffect.consume_nonempty_keeps ‹_›
          exact idle.write laws select rfl ⟨Bool.eq_false_iff.mpr fun some_ => owes _ (by rw [some_]),
            reset.trans quiet.2.1, by rw [timers]; exact quiet.2.2⟩))
    | (rw [TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair, TcpLayerStepClock.stepped_eq] at run)
    | (have step := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := step; split_pairs)
    | (split at run)

/-- A CLOSE that is refused. -/
theorem IdleUntil.close_at (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {said : _}
    (run : stream.Tcp.close_at mem s now at_ = ok (said, next)) (refused : said ≠ some (.Ok ())) :
    IdleUntil mem next wake := by
  replace idle := idle.stepped now
  unfold stream.Tcp.close_at at run
  rw [TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at run
  obtain ⟨⟨_ | row, back⟩, select, run⟩ := Library.bind_ok_inv run <;>
    simp only [Std.uncurry_apply_pair] at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.vacant laws select
  have quiet := idle.row_mut laws select
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.write laws select rfl quiet
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, close, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases (TcpEffect.close_effect _ _ _ _ _ _).mp close with
  | refused _ =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.write laws select rfl quiet
  | closed =>
    obtain ⟨rfl, -⟩ := Library.ok_pair_inj run
    exact absurd rfl refused

/-- An ABORT that is refused. A TIME-WAIT that is over at the call ends there, and its row owes nothing. -/
theorem IdleUntil.abort_at (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {said : Option Bool}
    (run : stream.Tcp.abort_at mem s now at_ = ok (said, next)) (refused : said ≠ some true) :
    IdleUntil mem next wake := by
  replace idle := idle.stepped now
  unfold stream.Tcp.abort_at at run
  rw [TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at run
  obtain ⟨⟨_ | row, back⟩, select, run⟩ := Library.bind_ok_inv run <;>
    simp only [Std.uncurry_apply_pair] at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.vacant laws select
  have quiet := idle.row_mut laws select
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  split at run
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact idle.write laws select rfl quiet
  obtain ⟨time, later, run⟩ := Library.bind_ok_inv run
  obtain ⟨due, isDue, run⟩ := Library.bind_ok_inv run
  obtain ⟨ticked, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, abort, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, taken, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, ran, over, live⟩ := abort_spec _ _ _ _ ticked
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (abort.symm.trans ran)
  by_cases shut : ticked.state = .Closed
  · refine idle.write laws select rfl ?_
    rw [(over shut).2]
    split at tick
    · have reached : ¬ time.val < (TcpLayerStepClock.effNow s now).val := by
        split at later <;> obtain rfl := Library.ok_inj later
        · exact lt_irrefl _
        · assumption
      rename_i isTrue
      rw [tick_time_wait_due_spec _ _ _ _ _ _ (by dsimp only; rw [ite_eq_right reached, isDue, isTrue])] at tick
      obtain rfl := Library.ok_inj tick
      exact ⟨congrArg resetOwes quiet.2.1, quiet.2.1, by simp [conn.Timers.NONE_eq, seq.FAR_val]; scalar_tac⟩
    · obtain rfl := Library.ok_inj tick
      exact quiet
  · rw [(live shut).1] at taken
    cases Library.ok_inj taken
    exact absurd rfl refused

/-- An idle row owes no reset, so an OPEN flushes none. -/
private theorem IdleUntil.flush_row_reset (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake)
    (run : Tcp.flush_row_reset mem s at_ = ok next) : IdleUntil mem next wake := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ next).mp run with
  | vacant select => exact idle.vacant laws select
  | quiet select _ => exact idle.write laws select rfl (idle.row_mut laws select)
  | owed select owed _ => cases (idle.row_mut laws select).2.1.symm.trans owed

private theorem IdleUntil.flush_resets_first (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {ends : conn.Ends}
    {opens : Bool} (run : Tcp.flush_resets_first mem s at_ ends opens = ok next) : IdleUntil mem next wake :=
  TcpEffect.flush_resets_first_induct (P := (IdleUntil mem · wake)) run (fun one idle => idle.flush_row_reset laws one)
    (fun marked idle => by obtain ⟨_, rfl⟩ := TcpEffect.owed_go_first_frame marked; exact { idle with }) idle

/-- A passive OPEN that is refused. -/
theorem IdleUntil.open_passive (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {port : U16} {bound : _}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenPassive at_ port bound) = ok (answer, next))
    (refused : ∀ who, answer ≠ .Named who) : IdleUntil mem next wake := by
  replace idle := idle.stepped now
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at run
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem _ _ _ _ _ _).mp run with
  | unfilled | refused | busy => exact idle
  | gone _ _ _ _ flush _ select => exact (idle.flush_row_reset laws flush).vacant laws select
  | opened => exact absurd rfl (refused _)
  | failed _ _ _ _ flush _ select _ failed _ =>
    replace idle := idle.flush_row_reset laws flush
    cases (TcpEffect.open_passive_effect _ _ _ _ _ _ _ _ _).mp failed
    exact idle.write laws select rfl (idle.row_mut laws select)

/-- An active OPEN that is refused. -/
theorem IdleUntil.open_active (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake)
    {la ra : fictionet_core.addresses.Address} {lp rp : U16} {answer : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now (.OpenActive at_ la lp ra rp) = ok (answer, next))
    (refused : ∀ who, answer ≠ .Named who) : IdleUntil mem next wake := by
  replace idle := idle.stepped now
  rw [TcpEffect.Tcp.host_call_eq, TcpLayerStepClock.step_clock_eq, Std.bind_ok, Std.uncurry_apply_pair] at run
  dsimp only at run
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       first
       | exact idle
       | exact absurd rfl (refused _)
       | exact (idle.flush_resets_first laws ‹_›).vacant laws ‹_›
       | (have flushed := idle.flush_resets_first laws ‹_›
          cases TcpEffect.open_active_with_mtu_to_run _ _ _ _ ‹_›
          exact flushed.write laws ‹_› rfl (flushed.row_mut laws ‹_›)))
    | (have step := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := step; split_pairs)
    | (simp only [Std.uncurry_apply_pair] at run)
    | (split at run)

end TcpTop
