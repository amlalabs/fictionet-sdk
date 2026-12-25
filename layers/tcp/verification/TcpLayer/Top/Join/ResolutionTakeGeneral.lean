import TcpLayer.Top.Join.RowsKeptHost
import TcpLayer.Effect.Tcp.TakeGeneralLesson
import TcpLayer.Effect.Conn.EndTimeWait
import TcpLayer.Effect.Arrive.HandshakeWaiter

/-! In general receive, the selected row, a TIME-WAIT handoff and cookie
confirmation all use the same row storage law for resolution waiters. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {origin : Tcp M Bf Rn Rw Ow}

private theorem RowsKept.of_owe_with_ts {before after : Tcp M Bf Rn Rw Ow}
    {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {present : Bool} {value echo : U32}
    (held : RowsKept mem origin before)
    (run : Tcp.owe_with_ts mem before ends reply tos hop present value echo = ok after) :
    RowsKept mem origin after := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem run
  exact held.of_same_rows rfl

private theorem RowsKept.of_cookie_overflow {before after : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32} {out : Option Arrived}
    (held : RowsKept mem origin before)
    (run : cookie.Tcp.cookie_overflow mem before network decoded seg now mtu = ok (out, after)) :
    RowsKept mem origin after := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem before network decoded seg now mtu _).mp run with
  | queued _ _ _ _ _ _ _ queue | full _ _ _ _ _ _ _ queue =>
    cases (TcpEffect.queue_owed_effect mem _ _ _).mp queue
    all_goals exact held.of_same_rows rfl
  | _ => exact held

include laws in
private theorem RowsKept.of_confirm_cookie {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (held : RowsKept mem origin before)
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    RowsKept mem origin after := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read =>
    exact held.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | seated _ _ slot state _ _ _ _ read accept _ seat _ =>
    obtain ⟨_, _, seen, edit⟩ := laws.rows.1 before.rows i
    obtain rfl := congrArg Prod.fst (Library.ok_inj (edit.symm.trans read))
    obtain rfl := Option.some.inj (Library.ok_inj (seen.symm.trans slot))
    have accepted := TcpEffect.accept_syn_with_mtu_waiter accept state
    have seated := TcpEffect.seat_iss_waiter seat
    refine held.of_row_write laws read rfl (.of_waiter (seated.trans (.trans ?_ accepted)))
    exact TcpEffect.Keeps.of_opening rfl rfl rfl (.inr (TcpEffect.accept_syn_with_mtu_same_waiter accept).2.1)
  | _ => exact held

include laws in
private theorem RowsKept.of_handoff {before after : Tcp M Bf Rn Rw Ow}
    {i : Usize} {listener : Option Usize} {floor : Option U64}
    (held : RowsKept mem origin before)
    (run : HandOff mem before i listener after floor) : RowsKept mem origin after := by
  cases run with
  | none => exact held
  | vacant _ read => exact held.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | live _ read ended =>
    rw [TcpEffect.end_time_wait_eq] at ended
    exact held.of_row_write laws read rfl (.of_waiter (TcpEffect.close_row_of ended rfl rfl rfl))

private theorem finish_keeps_waiter {row after : conn.Conn Bf Rn} {floor : Option U64}
    (run : FinishHandoff mem floor row after) : TcpEffect.Keeps after row := by
  cases run with
  | none | other => keeps_row
  | synRecv _ _ _ refresh =>
    have kept := TcpEffect.refresh_cold_mask_waiter refresh
    exact kept

/-- The generation and the waiter observed on a row after processing a segment. -/
def ArriveRowKeepsWaiter (mem : memory.Memory M Bf Rn Rw Ow) : Prop :=
  ∀ {row next : conn.Conn Bf Rn} {key decoded text bytes network src dst ce tw now mtu reply},
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row key decoded text bytes network src dst ce tw now mtu = ok (reply, next) →
    TcpEffect.Keeps next row

include laws in
private theorem RowsKept.of_arrive_at_row
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {now : U64} {mtu : U32} {tw : Bool} {floor : Option U64}
    (held : RowsKept mem origin before)
    (run : Arrive mem before i network bytes decoded seg ce now mtu tw floor after) :
    RowsKept mem origin after := by
  cases run with
  | vacant read => exact held.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | @live row arrived final back reply tos hop value _ read take finish _ owed =>
    have kept := (finish_keeps_waiter finish).trans (takeRow take)
    have written : RowsKept mem origin
        (if final.reports.pending then {before with rows := back (some final), reports_owed := true}
          else {before with rows := back (some final)}) := by
      split <;> exact held.of_row_write laws read rfl (.of_waiter kept)
    cases owed with
    | none => exact written
    | reset _ _ owe => exact written.of_owe_with_ts owe

include laws in
private theorem RowsKept.of_at_row
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {now : U64} {mtu : U32} {out : Arrived}
    (held : RowsKept mem origin before)
    (run : AtRow mem before i network bytes decoded seg ce now mtu out after) :
    RowsKept mem origin after := by
  cases run with
  | refused | refusedSyn => exact held
  | taken _ _ _ hand take =>
    exact (held.of_handoff (laws := laws) hand).of_arrive_at_row (laws := laws) takeRow take

include laws in
/-- A take that finds a row ticks it first, and every row is held after the take as after the tick. -/
theorem RowsKept.since_tick
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {now : U64} {mtu : U32} {out : Arrived}
    (run : Found mem before network bytes decoded seg syns ce now mtu (ok (some i)) out after) :
    ∃ closed ticked, Tcp.tick_row_for_take mem before i now = ok (closed, ticked) ∧ RowsKept mem ticked after := by
  cases run with
  | untaken find | cookie find | closed find => cases Library.ok_inj find
  | row find tick confirm arrival | moved find tick _ confirm arrival =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    have confirmed := (RowsKept.refl _).of_confirm_cookie (laws := laws) confirm
    exact ⟨_, _, tick, confirmed.of_at_row (laws := laws) takeRow arrival⟩
  | gone find tick _ overflow | goneCookie find tick _ overflow =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, (RowsKept.refl _).of_cookie_overflow overflow⟩
  | goneClosed find tick _ overflow _ _ _ _ _ owe =>
    obtain rfl := Option.some.inj (Library.ok_inj find)
    exact ⟨_, _, tick, ((RowsKept.refl _).of_cookie_overflow overflow).of_owe_with_ts owe⟩

include laws in
private theorem RowsKept.of_found
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {now : U64} {mtu : U32} {look : Result (Option Usize)} {out : Arrived}
    (held : RowsKept mem origin before)
    (run : Found mem before network bytes decoded seg syns ce now mtu look out after) :
    RowsKept mem origin after := by
  have whole := run
  cases run with
  | untaken _ overflow | cookie _ overflow => exact held.of_cookie_overflow overflow
  | closed _ overflow _ _ _ _ owe => exact (held.of_cookie_overflow overflow).of_owe_with_ts owe
  | row find | moved find | gone find | goneCookie find | goneClosed find =>
    obtain ⟨_, _, tick, since⟩ := RowsKept.since_tick (laws := laws) takeRow (find ▸ whole)
    exact (held.of_tick_row laws tick).trans since

include laws in
theorem RowsKept.of_take_general_looked
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {looked : Lookup} {out : Arrived}
    (held : RowsKept mem origin before)
    (run : Tcp.take_general_looked mem before network bytes syns ce now mtu looked = ok (out, after)) :
    RowsKept mem origin after := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => exact held
  | kept _ _ _ found => exact held.of_found (laws := laws) takeRow found

#print axioms RowsKept.of_take_general_looked

end TcpLayerTopJoin
