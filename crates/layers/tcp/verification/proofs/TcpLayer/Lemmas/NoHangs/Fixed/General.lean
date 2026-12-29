import TcpLayer.Effect.RowKept.Lib.SettleTakenSyn
import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Effect.Conn.ResetTos
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.RowKept.Lib.ArriveRowWith
import TcpLayer.Effect.RowKept.Conn.EndTimeWait
import TcpLayer.Effect.RowKept.User.AcceptSynWithMtu
import TcpLayer.Effect.RowKept.User.SeatIss

/-! # The general arrival path keeps the arena counts

`take_general` (and `take_general_looked`, with the caller's row lookup):
the row it ticks, the listener a cookie seats, the TIME-WAIT row it hands off
and the row the segment arrives on are written back where `row_mut` read
them; a reset it owes, or a cookie SYN,ACK it queues, goes through
`queue_owed`. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpRowKept
open TcpLayerTopHandshakeSynRecvArmRstItem (tos_mask_mod4 tx_tos_rst_spec)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

theorem tick_row_for_take_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) (hq : HostKept mem s₁ s) :
    HostKept mem s₁ s' := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b s').mp h with
  | vacant slot => exact hq.of_frame (.none laws slot)
  | live slot run =>
    exact hq.of_frame (.some laws slot (TcpRowKept.«TcpLayerTickRowForTake.TickRun» run))

/-- `cookie_overflow` writes the owed arena alone, through `queue_owed`. -/
theorem cookie_overflow_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {d : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu : U32} {r : Option Arrived × Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s n d sg now mtu = ok r) (hq : HostKept mem s₁ s) :
    HostKept mem s₁ r.2 := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s n d sg now mtu r).mp h with
  | queued _ _ _ _ _ _ _ queue =>
    exact queue_owed_kept laws queue (fun _ => by simp [TcpEffect.Cookie.cookieOwed, NO_RESET, PlainSend]) hq
  | full _ _ _ _ _ _ _ queue =>
    exact queue_owed_kept laws queue (fun _ => by simp [TcpEffect.Cookie.cookieOwed, NO_RESET, PlainSend]) hq
  | _ => exact hq

/-- `open_cookie_listener` writes the listening row back where it read it. -/
theorem open_cookie_listener_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {n : fictionet_proto_tcp.segment.Network}
    {d : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu : U32} (h : cookie.Tcp.confirm_cookie mem s at_ n d sg syns now mtu = ok s')
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ n d sg syns now mtu s').mp h with
  | vacant =>
    exact hq.of_frame (.none laws (by with_reducible assumption))
  | seated =>
    exact hq.of_frame (.some laws (by with_reducible assumption) (by kept_auto))
  | _ => exact hq

/-- The row's arrival in a `take_general` run keeps the arena counts. -/
theorem at_row_kept (laws : TcpStorageLaws mem) {h h' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {a : Arrived} (hq : HostKept mem s₁ h)
    (run : TcpLayerTakeGeneral.AtRow mem h at' n bytes decoded sg ce eff mtu a h') :
    HostKept mem s₁ h' := by
  cases run with
  | refused => exact hq
  | refusedSyn => exact hq
  | @taken _ _ _ h1 _ _ _ _ _ hand arrive =>
    have kept : HostKept mem s₁ h1 := by
      cases hand with
      | none => exact hq
      | vacant _ slot => exact hq.of_frame (.none laws slot)
      | live _ slot _ =>
        exact hq.of_frame (.some laws slot (by kept_auto))
    cases arrive with
    | vacant slot => exact kept.of_frame (.none laws slot)
    | @live row _ row' back _ _ _ _ _ slot _ _ fields owe =>
      have row_ : RowKept mem.coreconvertAsMutSelf_RunsSliceRunInst row' row := by kept_auto
      have hp : HostKept mem s₁ (if row'.reports.pending
          then { h1 with rows := back (some row'), reports_owed := true }
          else { h1 with rows := back (some row') }) := by
        split <;> exact kept.of_frame (.some laws slot row_)
      cases owe with
      | none => exact hp
      | reset _ _ owe =>
        refine owe_with_ts_kept laws owe (fun was => ?_) hp
        cases fields with
        | quiet _ => exact .default
        | live _ _ _ readTos _ =>
          obtain rfl := Library.ok_inj (readTos.symm.trans (tx_tos_rst_spec _ _ _ _ _))
          exact ⟨tos_mask_mod4 _, (row_.plain ((kept.plain was).slot laws slot)).lives⟩

/-- The segment on the host after its clock step: `Found` keeps the arena counts. -/
theorem found_kept (laws : TcpStorageLaws mem) {s1 s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {mtu : U32} {look : Result (Option Usize)} {a : Arrived} (hq : HostKept mem s₁ s1)
    (found : TcpLayerTakeGeneral.Found mem s1 n bytes decoded sg syns ce eff mtu look a s') :
    HostKept mem s₁ s' := by
  cases found with
  | untaken _ overflow => exact cookie_overflow_kept laws overflow hq
  | closed _ overflow _ _ _ _ owe =>
    exact owe_with_ts_kept laws owe (fun _ => .default) (cookie_overflow_kept laws overflow hq)
  | cookie _ overflow => exact cookie_overflow_kept laws overflow hq
  | row _ tick confirm atRow =>
    exact at_row_kept laws
      (open_cookie_listener_kept laws confirm (tick_row_for_take_kept laws tick hq)) atRow
  | gone _ tick _ overflow =>
    exact cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq)
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    exact owe_with_ts_kept laws owe (fun _ => .default)
      (cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq))
  | goneCookie _ tick _ overflow =>
    exact cookie_overflow_kept laws overflow (tick_row_for_take_kept laws tick hq)
  | moved _ tick _ confirm atRow =>
    exact at_row_kept laws
      (open_cookie_listener_kept laws confirm (tick_row_for_take_kept laws tick hq)) atRow

theorem take_general_with_mtu_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {a : Arrived}
    (h : Tcp.take_general_with_mtu mem s n bytes syns ce now mtu = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases TcpLayerTakeGeneral.to_run_with_mtu mem h with
  | dropped clock _ => exact step_clock_kept clock hq
  | ignored clock _ _ _ => exact step_clock_kept clock hq
  | kept clock _ _ _ found => exact found_kept laws (step_clock_kept clock hq) found

theorem take_general_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {a : Arrived}
    (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) (hq : HostKept mem s₁ s) :
    HostKept mem s₁ s' :=
  take_general_with_mtu_kept laws h hq

/-- The general path given the caller's row lookup keeps the arena counts,
whatever the lookup named. -/
theorem take_general_looked_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {looked : Lookup} {a : Arrived}
    (h : Tcp.take_general_looked mem s n bytes syns ce now mtu looked = ok (a, s'))
    (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases TcpLayerTakeGeneral.looked_to_run mem h with
  | dropped _ => exact hq
  | ignored _ _ _ => exact hq
  | kept _ _ _ found => exact found_kept laws hq found

end TcpLayerNoHangs
