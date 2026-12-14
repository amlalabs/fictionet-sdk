import TcpLayer.Lemmas.NoHangs.Fixed.Owe
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.SendStore.Lib.ArriveRowWith
import TcpLayer.Effect.SendStore.Conn.EndTimeWait
import TcpLayer.Effect.SendStore.User.AcceptSynWithMtu
import TcpLayer.Effect.SendStore.User.SeatIss

/-! # The general arrival path keeps the arena counts

`take_general` (and `take_general_looked`, with the caller's row lookup):
the row it ticks, the listener a cookie seats, the TIME-WAIT row it hands off
and the row the segment arrives on are written back where `row_mut` read
them; a reset it owes, or a cookie SYN,ACK it queues, goes through
`queue_owed`. Each keeps `Fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

theorem tick_row_for_take_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b s').mp h with
  | vacant slot => exact hq.of_frame (count_none laws slot) rfl (ticks_none laws slot)
  | live slot run =>
    exact hq.of_frame (count_some laws slot _) rfl
      (ticks_some laws slot (TcpSendStore.«TcpLayerTickRowForTake.TickRun» run))

/-- `cookie_overflow` writes the owed arena alone, through `queue_owed`. -/
theorem cookie_overflow_fixed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {d : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {now : U64} {mtu : U32} {r : Option Arrived × Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s n d sg now mtu = ok r) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ r.2 := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s n d sg now mtu r).mp h with
  | queued _ _ _ _ _ _ _ queue => exact queue_owed_fixed laws queue hq
  | full _ _ _ _ _ _ _ queue => exact queue_owed_fixed laws queue hq
  | _ => exact hq

/-- `open_cookie_listener` writes the listening row back where it read it. -/
theorem open_cookie_listener_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {n : fictionet_proto_tcp.segment.Network}
    {d : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {now : U64}
    {mtu : U32} (h : cookie.Tcp.confirm_cookie mem s at_ n d sg syns now mtu = ok s')
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ n d sg syns now mtu s').mp h with
  | vacant =>
    exact hq.of_frame (count_none laws (by with_reducible assumption)) rfl (ticks_none laws (by with_reducible assumption))
  | seated =>
    exact hq.of_frame (count_some laws (by with_reducible assumption) _) rfl
      (ticks_some laws (by with_reducible assumption) (by store_auto))
  | _ => exact hq

/-- The row's arrival in a `take_general` run keeps the arena counts. -/
theorem at_row_fixed (laws : TcpStorageLaws mem) {h h' : Tcp M Bf Rn Rw Ow} {at' : Usize}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {a : Arrived} (hq : Fixed mem s₁ h)
    (run : TcpLayerTakeGeneral.AtRow mem h at' n bytes decoded sg ce eff mtu a h') :
    Fixed mem s₁ h' := by
  cases run with
  | refused => exact hq
  | refusedSyn => exact hq
  | @taken _ _ _ h1 _ _ _ _ _ hand arrive =>
    have kept : Fixed mem s₁ h1 := by
      cases hand with
      | none => exact hq
      | vacant _ slot => exact hq.of_frame (count_none laws slot) rfl (ticks_none laws slot)
      | live _ slot _ =>
        exact hq.of_frame (count_some laws slot _) rfl
          (ticks_some laws slot (by store_auto))
    cases arrive with
    | vacant slot => exact kept.of_frame (count_none laws slot) rfl (ticks_none laws slot)
    | @live _ _ row' back _ _ _ _ _ slot _ _ _ owe =>
      have hp : Fixed mem s₁ (if row'.reports.pending
          then { h1 with rows := back (some row'), reports_owed := true }
          else { h1 with rows := back (some row') }) := by
        split <;> exact kept.of_frame (count_some laws slot _) rfl
          (ticks_some laws slot (by store_auto))
      cases owe with
      | none => exact hp
      | reset _ _ owe => exact owe_with_ts_fixed laws owe hp

/-- The segment on the host after its clock step: `Found` keeps the arena counts. -/
theorem found_fixed (laws : TcpStorageLaws mem) {s1 s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns} {ce : Bool}
    {eff : U64} {mtu : U32} {look : Result (Option Usize)} {a : Arrived} (hq : Fixed mem s₁ s1)
    (found : TcpLayerTakeGeneral.Found mem s1 n bytes decoded sg syns ce eff mtu look a s') :
    Fixed mem s₁ s' := by
  cases found with
  | untaken _ overflow => exact cookie_overflow_fixed laws overflow hq
  | closed _ overflow _ _ _ _ owe =>
    exact owe_with_ts_fixed laws owe (cookie_overflow_fixed laws overflow hq)
  | cookie _ overflow => exact cookie_overflow_fixed laws overflow hq
  | row _ tick confirm atRow =>
    exact at_row_fixed laws
      (open_cookie_listener_fixed laws confirm (tick_row_for_take_fixed laws tick hq)) atRow
  | gone _ tick _ overflow =>
    exact cookie_overflow_fixed laws overflow (tick_row_for_take_fixed laws tick hq)
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    exact owe_with_ts_fixed laws owe
      (cookie_overflow_fixed laws overflow (tick_row_for_take_fixed laws tick hq))
  | goneCookie _ tick _ overflow =>
    exact cookie_overflow_fixed laws overflow (tick_row_for_take_fixed laws tick hq)
  | moved _ tick _ confirm atRow =>
    exact at_row_fixed laws
      (open_cookie_listener_fixed laws confirm (tick_row_for_take_fixed laws tick hq)) atRow

theorem take_general_with_mtu_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {a : Arrived}
    (h : Tcp.take_general_with_mtu mem s n bytes syns ce now mtu = ok (a, s'))
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  cases TcpLayerTakeGeneral.to_run_with_mtu mem h with
  | dropped clock _ => exact step_clock_fixed clock hq
  | ignored clock _ _ _ => exact step_clock_fixed clock hq
  | kept clock _ _ _ found => exact found_fixed laws (step_clock_fixed clock hq) found

theorem take_general_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {a : Arrived}
    (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' :=
  take_general_with_mtu_fixed laws h hq

/-- The general path given the caller's row lookup keeps the arena counts,
whatever the lookup named. -/
theorem take_general_looked_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {n : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {now : U64} {mtu : U32} {looked : Lookup} {a : Arrived}
    (h : Tcp.take_general_looked mem s n bytes syns ce now mtu looked = ok (a, s'))
    (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  cases TcpLayerTakeGeneral.looked_to_run mem h with
  | dropped _ => exact hq
  | ignored _ _ _ => exact hq
  | kept _ _ _ found => exact found_fixed laws hq found

end TcpLayerNoHangs
