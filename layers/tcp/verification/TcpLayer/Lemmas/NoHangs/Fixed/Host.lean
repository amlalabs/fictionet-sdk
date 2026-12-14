import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.NoHangs.Fixed.BufLen
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Effect.Stream.NamedMut
import TcpLayer.Effect.Stream.SendRoom
import TcpLayer.Effect.Tcp.HostCall
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive
import TcpLayer.Effect.Tcp.HostSend
import TcpLayer.Effect.Tcp.HostReceive
import TcpLayer.Effect.Tcp.HostClose
import TcpLayer.Effect.Tcp.HostAbort
import TcpLayer.Effect.Tcp.HostSet
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Effect.SendStore.Conn.ApplySetting
import TcpLayer.Effect.SendStore.Output.Tick
import TcpLayer.Effect.SendStore.User.Abort
import TcpLayer.Effect.SendStore.User.Close
import TcpLayer.Effect.SendStore.User.Consume
import TcpLayer.Effect.SendStore.User.OpenActive
import TcpLayer.Effect.SendStore.User.OpenPassive
import TcpLayer.Effect.SendStore.User.ReleaseApplication
import TcpLayer.Effect.SendStore.User.SendWrittenUrgent

/-! # The host API keeps the arena counts

Every host call steps the clock and then writes one row back where
`row_mut` (or `named_mut`) read it, its send buffer's storage as it was
(`Effect/SendStore`); an OPEN first flushes the row's owed reset
(`flush_row_reset`). SEND's octets go into the send ring through
`send_room`, whose write keeps every send buffer's length
(`send_room_write_spec`). Each keeps `Fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- `named_mut`'s write-back of nothing, of the row it handed out, or of a
row whose send buffer is as long as that row's, keeps `Fixed`. -/
theorem named_mut_fixed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (h : stream.Tcp.named_mut mem s slot = ok (o, restore)) (hq : Fixed mem s₁ s)
    (r : Option (conn.Conn Bf Rn))
    (same : ∀ row r', o = some row → r = some r' →
      bufLen mem r'.send_buffer.storage = bufLen mem row.send_buffer.storage) :
    Fixed mem s₁ (restore r) := by
  cases (TcpEffect.named_mut_effect mem s slot o restore).mp h with
  | missing lookup => exact hq.of_frame (count_none laws lookup) rfl (ticks_none laws lookup)
  | stale lookup _ => exact hq.of_frame (count_some laws lookup _) rfl (ticks_some laws lookup rfl)
  | live lookup _ =>
    cases r with
    | none => exact hq.of_frame (count_some laws lookup _) rfl (ticks_some laws lookup rfl)
    | some r' =>
      exact hq.of_frame (count_some laws lookup _) rfl
        (ticks_some_len laws lookup (same _ _ rfl rfl))

/-- Rows that hold the rows of `s` up to `SendHeld` have the rows' share of
`tcpTicks` of `s`: `SendHeld` keeps each send buffer's length. -/
theorem sumRows_of_rowsHeld (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {rows₁ : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows₁) :
    TcpLayerTopTimersBurst.sumRows mem rows₁ (capTicks mem) =
      TcpLayerTopTimersBurst.sumRows mem s.rows (capTicks mem) := by
  by_cases hc : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n
  · obtain ⟨n, hn⟩ := hc
    refine sumRows_congr mem s.rows rows₁ (capTicks mem) n hn (held.count.trans hn) ?_
    intro u _
    obtain ⟨o, _, hrow, -⟩ := laws.rows.1 s.rows u
    obtain ⟨o₁, _, hrow₁, -⟩ := laws.rows.1 rows₁ u
    refine ⟨o, o₁, hrow, hrow₁, ?_⟩
    cases o₁ with
    | some r₁ =>
      obtain ⟨r, hr, hh⟩ := held.back u r₁ hrow₁
      rw [hrow, ok.injEq] at hr
      subst hr
      simp only [Option.map_some, Option.some.injEq]
      unfold capTicks
      rw [bufLen_eq_view laws, bufLen_eq_view laws, hh.length]
    | none =>
      cases o with
      | none => rfl
      | some r =>
        obtain ⟨r₁, hr₁, -⟩ := held.fwd u r hrow
        rw [hrow₁, ok.injEq] at hr₁
        cases hr₁
  · have hc' : ¬ ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows₁ = ok n := by
      rw [held.count]; exact hc
    have z : TcpLayerTopTimersBurst.rowsCount mem s.rows = 0 := by
      unfold TcpLayerTopTimersBurst.rowsCount; exact dite_eq_right hc
    have z' : TcpLayerTopTimersBurst.rowsCount mem rows₁ = 0 := by
      unfold TcpLayerTopTimersBurst.rowsCount; exact dite_eq_right hc'
    unfold TcpLayerTopTimersBurst.sumRows
    rw [z, z']
    rfl

/-- A caller's write of `d` in the send room of `nm`, on a host whose named
row's send ring is well formed, keeps `Fixed`: the write keeps every row's
send buffer length (`send_room_write_spec`). -/
theorem room_written_fixed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {nm : fictionet_interface_streams.tcp.TcpName} {d : Slice U8}
    {room : Option (Slice U8 × Slice U8)} {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (hr : stream.Tcp.send_room mem s nm = ok (room, back))
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row =
      ok (some row) → RingWf (bufLaw laws) row.send_buffer)
    (hq : Fixed mem s₁ s) :
    Fixed mem s₁ (TcpLayerTopDataSendRoom.roomWritten back room d) := by
  obtain ⟨room', back', hr', rows₁, heq, held, -⟩ :=
    TcpLayerTopDataSendRoom.send_room_write_spec mem laws s nm d hwf
  rw [hr] at hr'
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hr'
  rw [heq]
  exact hq.of_frame held.count rfl (sumRows_of_rowsHeld laws held)

theorem host_open_active_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {mtu : U32} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_open_active mem s now row (la, lp) (ra, rp) mtu = ok (x, s'))
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_open_active_eq] at h
  simp only [TcpEffect.open_active_on_device_eq] at h
  fixed_walk_with
    (have hb := Library.bind_ok_inv h; obtain ⟨_, hb, h⟩ := hb
     have hq := flush_row_reset_fixed laws hb hq)

theorem host_open_passive_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {row : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_open_passive mem s row port bound = ok (x, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s row port bound x s').mp h with
  | vacant _ => exact hq
  | refused _ _ _ => exact hq
  | busy _ _ _ => exact hq
  | gone _ _ _ flush _ slot1 =>
    exact (flush_row_reset_fixed laws flush hq).of_frame (count_none laws slot1) rfl
      (ticks_none laws slot1)
  | opened _ _ _ flush _ slot1 _ run =>
    exact (flush_row_reset_fixed laws flush hq).of_frame (count_some laws slot1 _) rfl
      (ticks_some laws slot1 (TcpSendStore.«fictionet_layer_tcp.user.Conn.open_passive» run))
  | failed _ _ _ flush _ slot1 _ run _ =>
    exact (flush_row_reset_fixed laws flush hq).of_frame (count_some laws slot1 _) rfl
      (ticks_some laws slot1 (TcpSendStore.«fictionet_layer_tcp.user.Conn.open_passive» run))

theorem host_send_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_send mem s now nm count urgent = ok (x, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_send_eq] at h
  fixed_walk

theorem host_receive_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_receive mem s now nm count = ok (x, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_receive_eq] at h
  fixed_walk

theorem host_close_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_close mem s now nm = ok (x, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_close_eq] at h
  fixed_walk

theorem host_abort_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_abort mem s now nm = ok (x, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_abort_eq] at h
  fixed_walk

theorem host_set_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_set mem s now nm setting = ok (x, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_set_eq] at h
  fixed_walk

theorem host_release_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_release mem s now nm = ok (x, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_release_eq] at h
  obtain ⟨⟨o, restore⟩, named, h⟩ := Library.bind_ok_inv h
  have keep := named_mut_fixed laws named hq
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact keep none (fun _ _ h _ => by cases h)
  | some row =>
    obtain ⟨closed, hclosed, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    refine (keep (some closed) ?_).of_frame rfl rfl rfl
    intro row' r' hrow hr'
    cases hrow; cases hr'
    exact congrArg (bufLen mem) (by store_facts; store_close)

/-- **Every host call keeps the arena counts.** -/
theorem host_call_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now c = ok (x, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpEffect.Tcp.host_call_eq] at h
  obtain ⟨⟨now1, s1⟩, clock, h⟩ := Library.bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  have hq := step_clock_fixed clock hq
  cases c <;> (try dsimp only at h)
  case OpenActive => exact host_open_active_fixed laws h hq
  case OpenPassive => exact host_open_passive_fixed laws h hq
  case SendWritten => exact host_send_fixed laws h hq
  case ReceiveRead => exact host_receive_fixed laws h hq
  case Close => exact host_close_fixed laws h hq
  case Release => exact host_release_fixed laws h hq
  case Abort => exact host_abort_fixed laws h hq
  case Status =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq
  case Set => exact host_set_fixed laws h hq

/-- **The host API's call keeps the arena counts**: SEND writes its octets
through `send_room` first, RECEIVE reads through `readable`, then the host
call. -/
theorem in_place_call_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (h : TcpProtoSpec.HostCalls.inPlaceCall mem s now q = ok (x, s')) (hq : Fixed mem s₁ s)
    (hwf : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i =
      ok (some row) → RingWf (bufLaw laws) row.send_buffer) :
    Fixed mem s₁ s' := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at h
  cases c <;> (try dsimp only at h)
  case SendWritten =>
    obtain ⟨⟨room, back⟩, hr, h⟩ := Library.bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    refine host_call_fixed laws hc ?_
    exact room_written_fixed (d := data) laws hr (hwf _) hq
  case ReceiveRead =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact host_call_fixed laws hc hq
  all_goals
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact host_call_fixed laws hc hq

end TcpLayerNoHangs
