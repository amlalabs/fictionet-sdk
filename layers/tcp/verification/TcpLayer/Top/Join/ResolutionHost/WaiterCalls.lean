import TcpLayer.Top.Join.ResolutionHost
import TcpLayer.Effect.Arrive.HandshakeWaiter

/-! # No call of the host gives a row a waiter

What `WaiterKept` says of a call needs no count of the rows: a row that waits for a
resolution after the call stood at its place before it, in the same generation and with the
same token. `CallRows` says more of each row and asks for the count. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A row written in place of another keeps the waiters when it has the generation and the
token of that one, or waits for nothing. Whether it is released is left open. -/
theorem WaiterKept.of_token (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {old row : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (marker : row.generation = old.generation ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6 ∨
      row.incarnation.wait_v6 = 0#u64) :
    WaiterKept mem before after := by
  refine .of_but (.of_write laws select written) fun found present marked => ?_
  obtain ⟨rfl, prior⟩ := (slot_write laws select written).2.1 found present
  exact ⟨old, prior, marker.resolve_right marked⟩

/-- `WaiterKept.of_token` on the resolution log's account of the waiters. -/
theorem WaitersAccounted.of_row_write (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {waits : Nat → Option Nat} {at_ : Usize} {old row : conn.Conn Bf Rn}
    {back : Option (conn.Conn Bf Rn) → Rw}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut before.rows at_ =
      ok (some old, back))
    (written : after.rows = back (some row))
    (marker : row.generation = old.generation ∧ row.incarnation.wait_v6 = old.incarnation.wait_v6 ∨
      row.incarnation.wait_v6 = 0#u64) :
    WaitersAccounted (mem := mem) after waits :=
  accounted.of_waiterKept (.of_token laws select written marker)

/-- A SYN taken by any row leaves its generation and its token. `accept_syn_with_mtu_waiter`
also says that a send side stays shut, and asks for a listener. -/
theorem _root_.TcpEffect.accept_syn_with_mtu_keeps_waiter {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {row next : conn.Conn B E} {mss : Option U16}
    {scaling : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64} {mtu : U32}
    (run : user.Conn.accept_syn_with_mtu iR iM eR eM row mss scaling sack seg ends now mtu = ok next) :
    TcpEffect.waiter next = TcpEffect.waiter row := by
  match (TcpEffect.accept_syn_with_mtu_effect iR iM eR eM row mss scaling sack seg ends now mtu next).mp run with
  | .accepted (startSending := start) (agree := agree) (refreshColdMask := refresh) (offerSynWindow := offer) .. =>
    have started := TcpEffect.start_sending_waiter start
    have agreed := (TcpEffect.agree_waiter agree).waiter
    have refreshed := (TcpEffect.refresh_cold_mask_waiter refresh).waiter
    have offered := (TcpEffect.offer_syn_window_waiter offer).waiter
    exact offered.trans (refreshed.trans (agreed.trans started))

theorem waiterKept_named_mut (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (run : stream.Tcp.named_mut mem s slot = ok (o, restore)) (r : Option (conn.Conn Bf Rn))
    (same : ∀ row r', o = some row → r = some r' →
      r'.generation = row.generation ∧ r'.incarnation.wait_v6 = row.incarnation.wait_v6) :
    WaiterKept mem s (restore r) := by
  cases (TcpEffect.named_mut_effect mem s slot o restore).mp run with
  | missing lookup => exact .of_vacant laws lookup rfl
  | stale lookup _ => exact .of_token laws lookup rfl (.inl ⟨rfl, rfl⟩)
  | live lookup _ =>
    cases r with
    | none => exact .of_token laws lookup rfl (.inl ⟨rfl, rfl⟩)
    | some r' => exact .of_token laws lookup rfl (.inl (same _ _ rfl rfl))

theorem waiter_host_open_passive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) : WaiterKept mem s s' := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound x s').mp run with
  | vacant | refused | busy => exact .refl s
  | gone _ _ _ flush _ slot =>
    exact (waiter_flush_row_reset laws flush).trans (.of_vacant laws slot rfl)
  | opened _ _ _ flush _ slot _ opened =>
    exact (waiter_flush_row_reset laws flush).trans (.of_token laws slot rfl
      (.inr (congrArg (·.2.1) ((TcpEffect.open_passive_waiter opened).2 rfl))))
  | failed _ _ _ flush _ slot _ failed _ =>
    obtain rfl := (TcpEffect.open_passive_waiter failed).1 _ rfl
    exact (waiter_flush_row_reset laws flush).trans (.of_token laws slot rfl (.inl ⟨rfl, rfl⟩))

theorem waiter_host_open_active (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {at_ : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16} {mtu : U32}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_active mem s now at_ (la, lp) (ra, rp) mtu = ok (x, s')) :
    WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq] at run
  repeat' (first
    | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
       exact .refl _)
    | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
    | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
    | (split at run))
  all_goals
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    refine (waiter_flush_row_reset laws (by assumption)).trans ?_
    first
    | exact .of_vacant laws (by assumption) rfl
    | exact .of_token laws (by assumption) rfl (.inr (congrArg (·.2.1)
        ((TcpEffect.open_active_with_mtu_waiter (by assumption)).2 _ rfl)))
    | exact .of_token laws (by assumption) rfl (.inl (by
        have same := (TcpEffect.open_active_with_mtu_waiter (by assumption)).1 _ rfl
        subst same; exact ⟨rfl, rfl⟩))

theorem waiterKept_host_release (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_release mem s now nm = ok (x, s')) : WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_release_eq] at run
  obtain ⟨⟨o, restore⟩, named, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact waiterKept_named_mut laws named none (fun _ _ h => by cases h)
  | some row =>
    obtain ⟨closed, released, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    refine (waiterKept_named_mut laws named (some closed) fun _ _ hrow hr => ?_).trans (.of_rows rfl)
    cases hrow; cases hr
    have kept := TcpEffect.release_application_waiter released
    exact ⟨UScalar.eq_of_val_eq (congrArg (·.1) kept), congrArg (·.2.1) kept⟩

theorem host_call_waiter_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s')) : WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  refine (WaiterKept.of_rowsKept (rowsKept_step_clock clock)).trans ?_
  cases c <;> dsimp only at run
  case OpenActive => exact waiter_host_open_active laws run
  case OpenPassive => exact waiter_host_open_passive laws run
  case SendWritten => exact .of_rowsKept (rowsKept_host_send laws run)
  case ReceiveRead => exact .of_rowsKept (rowsKept_host_receive laws run)
  case Close => exact .of_rowsKept (rowsKept_host_close laws run)
  case Release => exact waiterKept_host_release laws run
  case Abort => exact .of_rowsKept (rowsKept_host_abort laws run)
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact .refl _
  case Set => exact .of_rowsKept (rowsKept_host_set laws run)

theorem in_place_call_waiter_kept (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    WaiterKept mem before after := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  cases c <;> dsimp only at call
  case SendWritten =>
    obtain ⟨⟨room, back⟩, roomRun, call⟩ := Library.bind_ok_inv call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj call
    refine WaiterKept.trans ?_ (host_call_waiter_kept laws hostRun)
    split <;> exact .of_rowsKept (rowsKept_send_room laws roomRun _)
  case ReceiveRead =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun
  all_goals
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun

#print axioms in_place_call_waiter_kept

end TcpLayerTopJoin
