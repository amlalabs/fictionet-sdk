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
import TcpLayer.Effect.RowKept.Conn.ApplySetting
import TcpLayer.Effect.RowKept.Output.Tick
import TcpLayer.Effect.RowKept.User.Abort
import TcpLayer.Effect.RowKept.User.Close
import TcpLayer.Effect.RowKept.User.Consume
import TcpLayer.Effect.RowKept.User.OpenActive
import TcpLayer.Effect.RowKept.User.OpenPassive
import TcpLayer.Effect.RowKept.User.ReleaseApplication
import TcpLayer.Effect.RowKept.User.SendWrittenUrgent

/-! # The host API keeps the arena counts

Every host call steps the clock and then writes one row back where
`row_mut` (or `named_mut`) read it, its send buffer's storage as it was
(`Effect/RowKept`); an OPEN first flushes the row's owed reset
(`flush_row_reset`). SEND's octets go into the send ring through
`send_room`, whose write keeps every send buffer's length
(`send_room_write_spec`). Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerSackInv (tablePlaces tablePlaces_of_read tablePlaces_some)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {scope : Scope} {s₁ : Tcp M Bf Rn Rw Ow}

/-- `named_mut`'s write-back of nothing, of the row it handed out, or of a
row that kept it, keeps `HostKept`. -/
theorem named_mut_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {slot : fictionet_interface_streams.tcp.TcpName} {o : Option (conn.Conn Bf Rn)}
    {restore : Option (conn.Conn Bf Rn) → Tcp M Bf Rn Rw Ow}
    (h : stream.Tcp.named_mut mem s slot = ok (o, restore)) (hq : HostKept mem scope s₁ s)
    (r : Option (conn.Conn Bf Rn))
    (same : ∀ {seat} row r', o = some row → r = some r' → TcpRowKept.RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst seat r' row) :
    HostKept mem scope s₁ (restore r) := by
  cases (TcpEffect.named_mut_effect mem s slot o restore).mp h with
  | missing lookup => exact hq.of_frame (.none laws lookup)
  | stale lookup _ => exact hq.of_frame (.some laws lookup (.same rfl rfl rfl))
  | live lookup _ =>
    cases r with
    | none => exact hq.of_frame (.some laws lookup (.same rfl rfl rfl))
    | some r' =>
      exact hq.of_frame (.some laws lookup (same _ _ rfl rfl))

/-- Rows that hold the rows of `s` up to `SendHeld` have the capacities of the rows of `s`:
`SendHeld` keeps each send buffer's length. -/
theorem placeTicks_of_rowsHeld (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {rows₁ : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows₁) :
    placeTicks mem rows₁ =
      placeTicks mem s.rows := by
  refine placeTicks_congr held.count fun _ _ u _ => ?_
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
    obtain ⟨_, rfl, length, -⟩ := hh
    rw [bufLen_eq_view laws, bufLen_eq_view laws, length]
  | none =>
    cases o with
    | none => rfl
    | some r =>
      obtain ⟨r₁, hr₁, -⟩ := held.fwd u r hrow
      rw [hrow₁, ok.injEq] at hr₁
      cases hr₁

theorem TableKept.of_rowsHeld (laws : TcpStorageLaws mem) {seat : TcpRowKept.Seat} {s : Tcp M Bf Rn Rw Ow} {rows₁ : Rw}
    (held : TcpLayerTopFrameSendHeld.RowsHeld mem laws s rows₁) : TableKept mem seat s.rows rows₁ where
  count := held.count
  ticks := placeTicks_of_rowsHeld laws held
  runs := funext fun u => by
    obtain ⟨old, _, before, -⟩ := laws.rows.1 s.rows u
    obtain ⟨next, _, after, -⟩ := laws.rows.1 rows₁ u
    rw [tablePlaces_of_read after, tablePlaces_of_read before]
    cases next with
    | some row' =>
      obtain ⟨row, read, _, rfl, -⟩ := held.back u row' after
      obtain rfl := Library.ok_inj (before.symm.trans read)
      rfl
    | none =>
      cases old with
      | none => rfl
      | some row =>
        obtain ⟨_, read, -⟩ := held.fwd u row before
        cases Library.ok_inj (after.symm.trans read)
  rows i row' read := by
    obtain ⟨row, before, _, rfl, -⟩ := held.back i row' read
    exact ⟨row, before, .same rfl rfl, .same rfl, .same rfl⟩

/-- A caller's write of `d` in the send room of `nm`, on a host whose named
row's send ring is well formed, keeps `HostKept`: the write keeps every row's
send buffer length (`send_room_write_spec`). -/
theorem room_written_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {nm : fictionet_interface_streams.tcp.TcpName} {d : Slice U8}
    {room : Option (Slice U8 × Slice U8)} {back : Option (Slice U8 × Slice U8) → Tcp M Bf Rn Rw Ow}
    (hr : stream.Tcp.send_room mem s nm = ok (room, back))
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row =
      ok (some row) → TcpEffect.ownsName row nm.generation → RingWf (bufLaw laws) row.send_buffer)
    (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ (TcpLayerTopDataSendRoom.roomWritten back room d) := by
  obtain ⟨room', back', hr', rows₁, heq, held, -⟩ :=
    TcpLayerTopDataSendRoom.send_room_write_spec mem laws s nm d hwf
  rw [hr] at hr'
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hr'
  rw [heq]
  exact hq.of_frame (.of_rowsHeld laws held)

theorem host_open_active_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {now : U64} {row : Usize} {la ra : fictionet_core.addresses.Address} {lp rp : U16}
    {mtu : U32} {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_open_active mem s now row (la, lp) (ra, rp) mtu = ok (x, s')) (opens : scope.opens)
    (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_open_active_eq] at h
  simp only [TcpEffect.open_active_on_device_eq] at h
  host_walk_with
    (have hb := Library.bind_ok_inv h; obtain ⟨_, hb, h⟩ := hb
     have hq := flush_resets_first_kept laws hb hq)

theorem host_open_passive_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {row : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_open_passive mem s row port bound = ok (x, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s row port bound x s').mp h with
  | unfilled _ => exact hq
  | refused _ _ _ _ => exact hq
  | busy _ _ _ _ => exact hq
  | gone _ _ _ _ flush _ slot1 =>
    exact (flush_row_reset_kept laws flush hq).of_frame (.none laws slot1)
  | opened _ _ _ _ flush _ slot1 _ run =>
    exact (flush_row_reset_kept laws flush hq).of_frame
      (.some laws slot1 (TcpRowKept.«fictionet_layer_tcp.user.Conn.open_passive» run))
  | failed _ _ _ _ flush _ slot1 _ run _ =>
    exact (flush_row_reset_kept laws flush hq).of_frame
      (.some laws slot1 (TcpRowKept.«fictionet_layer_tcp.user.Conn.open_passive» run))

theorem host_send_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize} {urgent : Bool}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_send mem s now nm count urgent = ok (x, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_send_eq] at h
  host_walk

theorem host_receive_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {count : Usize}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_receive mem s now nm count = ok (x, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_receive_eq] at h
  host_walk

theorem host_close_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_close mem s now nm = ok (x, s')) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_close_eq] at h
  host_walk

theorem host_abort_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_abort mem s now nm = ok (x, s')) (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_abort_eq] at h
  host_walk

theorem host_set_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_set mem s now nm setting = ok (x, s')) (noEcn : setting ≠ .Ecn true) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_set_eq] at h
  host_walk

theorem host_release_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_release mem s now nm = ok (x, s')) (hq : HostKept mem scope s₁ s) :
    HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_release_eq] at h
  obtain ⟨⟨o, restore⟩, named, h⟩ := Library.bind_ok_inv h
  have keep := named_mut_kept laws named hq
  cases o with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact keep none (fun _ _ h _ => by cases h)
  | some row =>
    obtain ⟨closed, hclosed, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    refine (keep (some closed) ?_).of_frame (.refl _)
    intro _ row' r' hrow hr'
    cases hrow; cases hr'
    kept_auto

/-- Every setting keeps the arena counts. -/
theorem host_set_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {nm : fictionet_interface_streams.tcp.TcpName} {setting : fictionet_interface_streams.tcp.TcpSetting}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer} (h : Tcp.host_set mem s now nm setting = ok (x, s'))
    (p : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  have counts {t} (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows) (ticks : placeTicks mem t = placeTicks mem s.rows)
      (runs : tablePlaces mem t = tablePlaces mem s.rows) :
      Fixed mem s₁ { s with rows := t } := p.of_owed count rfl ticks runs
  rw [TcpEffect.Tcp.host_set_eq] at h
  obtain ⟨⟨row, back⟩, slot, h⟩ := Library.bind_ok_inv h
  cases row with
  | none =>
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact counts (count_none laws slot) (ticks_none laws slot) (by rw [laws.rows.2.2.2 _ _ _ slot])
  | some row =>
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
      exact counts (count_some laws slot row) (ticks_some laws slot rfl) (tablePlaces_some laws slot rfl)
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨row', applied, h⟩ := Library.bind_ok_inv h
      obtain ⟨storage, runs⟩ := TcpRowKept.apply_setting_sizes applied
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact counts (count_some laws slot _) (ticks_some laws slot storage) (tablePlaces_some laws slot runs)
      · obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
        exact counts (count_some laws slot _) (ticks_some laws slot storage) (tablePlaces_some laws slot runs)

/-- The call offers ECN on a connection. -/
def OffersEcn (call : fictionet_interface_streams.tcp.TcpHostCall) : Prop := ∃ slot, call = .Set slot (.Ecn true)

/-- The call opens a connection to a peer. -/
def Dials : fictionet_interface_streams.tcp.TcpHostCall → Prop
  | .OpenActive .. => True
  | _ => False

/-- **Every host call that does not offer ECN keeps the host.** -/
theorem host_call_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now c = ok (x, s')) (noEcn : ¬ OffersEcn c) (opens : Dials c → scope.opens)
    (hq : HostKept mem scope s₁ s) : HostKept mem scope s₁ s' := by
  rw [TcpEffect.Tcp.host_call_eq] at h
  obtain ⟨⟨now1, s1⟩, clock, h⟩ := Library.bind_ok_inv h
  try simp only [uncurry_apply_pair] at h
  have hq := step_clock_kept clock hq
  cases c <;> (try dsimp only at h)
  case OpenActive => exact host_open_active_kept laws h (opens trivial) hq
  case OpenPassive => exact host_open_passive_kept laws h hq
  case SendWritten => exact host_send_kept laws h hq
  case ReceiveRead => exact host_receive_kept laws h hq
  case Close => exact host_close_kept laws h hq
  case Release => exact host_release_kept laws h hq
  case Abort => exact host_abort_kept laws h hq
  case Status =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact hq
  case Set => exact host_set_kept laws h (fun is => noEcn ⟨_, congrArg _ is⟩) hq

/-- **The host API's call keeps the host** where it does not offer ECN: SEND writes its octets
through `send_room` first, RECEIVE reads through `readable`, then the host
call. -/
theorem in_place_call_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (h : TcpProtoSpec.HostCalls.inPlaceCall mem s now q = ok (x, s')) (noEcn : ¬ OffersEcn q.1)
    (opens : Dials q.1 → scope.opens)
    (hq : HostKept mem scope s₁ s)
    (hwf : ∀ i row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i =
      ok (some row) → row.orphaned = false → RingWf (bufLaw laws) row.send_buffer) :
    HostKept mem scope s₁ s' := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at h
  cases c <;> (try dsimp only at h)
  case SendWritten =>
    obtain ⟨⟨room, back⟩, hr, h⟩ := Library.bind_ok_inv h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    refine host_call_kept laws hc (fun ⟨_, is⟩ => nomatch is) False.elim ?_
    exact room_written_kept (d := data) laws hr (fun row read owned => hwf _ row read owned.2) hq
  case ReceiveRead =>
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact host_call_kept laws hc noEcn opens hq
  all_goals
    obtain ⟨⟨ans, s2⟩, hc, h⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj h
    exact host_call_kept laws hc noEcn opens hq

end TcpLayerNoHangs
