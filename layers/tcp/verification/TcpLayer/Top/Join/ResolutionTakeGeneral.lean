import TcpLayer.Top.Join.ResolutionTrace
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
  {laws : TcpStorageLaws mem} {waits : Nat → Option Nat}

private theorem WaitersAccounted.of_owe_with_ts {before after : Tcp M Bf Rn Rw Ow}
    {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {present : Bool} {value echo : U32}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.owe_with_ts mem before ends reply tos hop present value echo = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem run
  exact accounted.of_same_rows rfl

private theorem WaitersAccounted.of_cookie_overflow {before after : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {now : U64} {mtu : U32} {out : Option Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : cookie.Tcp.cookie_overflow mem before network decoded seg now mtu = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem before network decoded seg now mtu _).mp run with
  | queued _ _ _ _ _ _ _ queue | full _ _ _ _ _ _ _ queue =>
    cases (TcpEffect.queue_owed_effect mem _ _ _).mp queue
    all_goals exact accounted.of_same_rows rfl
  | _ => exact accounted

include laws in
private theorem WaitersAccounted.of_confirm_cookie {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : cookie.Tcp.confirm_cookie mem before i network decoded seg syns now mtu = ok after) :
    WaitersAccounted (mem := mem) after waits := by
  cases (TcpEffect.open_cookie_listener_effect mem before i network decoded seg syns now mtu after).mp run with
  | vacant _ _ _ _ _ _ _ _ read =>
    exact accounted.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | seated _ _ _ _ _ _ _ _ read accept _ seat _ =>
    have accepted := TcpEffect.accept_syn_with_mtu_waiter accept
    have seated := TcpEffect.seat_iss_waiter seat
    exact accounted.of_row_write (laws := laws) read rfl (Or.inr (seated.trans accepted))
  | _ => exact accounted

include laws in
private theorem WaitersAccounted.of_handoff {before after : Tcp M Bf Rn Rw Ow}
    {i : Usize} {listener : Option Usize} {floor : Option U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : HandOff mem before i listener after floor) : WaitersAccounted (mem := mem) after waits := by
  cases run with
  | none => exact accounted
  | vacant _ read => exact accounted.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | live _ read ended =>
    rw [TcpEffect.end_time_wait_eq] at ended
    have kept := TcpEffect.close_row_waiter ended
    exact accounted.of_row_write (laws := laws) read rfl (Or.inr kept)

private theorem finish_keeps_waiter {row after : conn.Conn Bf Rn} {floor : Option U64}
    (run : FinishHandoff mem floor row after) : TcpEffect.waiter after = TcpEffect.waiter row := by
  cases run with
  | none | other => rfl
  | synRecv _ _ _ refresh =>
    have kept := TcpEffect.refresh_cold_mask_waiter refresh
    exact kept

/-- The generation and the waiter observed on a row after processing a segment. -/
def ArriveRowKeepsWaiter (mem : memory.Memory M Bf Rn Rw Ow) : Prop :=
  ∀ {row next : conn.Conn Bf Rn} {key decoded text bytes network src dst ce tw now mtu reply},
    arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row key decoded text bytes network src dst ce tw now mtu = ok (reply, next) →
    TcpEffect.waiter next = TcpEffect.waiter row

include laws in
private theorem WaitersAccounted.of_arrive_at_row
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {now : U64} {mtu : U32} {tw : Bool} {floor : Option U64}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Arrive mem before i network bytes decoded seg ce now mtu tw floor after) :
    WaitersAccounted (mem := mem) after waits := by
  cases run with
  | vacant read => exact accounted.of_same_rows (laws.keep_vacant_row before.rows i _ read)
  | @live row arrived final back reply tos hop value _ read take finish _ owed =>
    have kept := (finish_keeps_waiter finish).trans (takeRow take)
    have written : WaitersAccounted (mem := mem)
        (if final.reports.pending then {before with rows := back (some final), reports_owed := true}
          else {before with rows := back (some final)}) waits := by
      split <;> exact accounted.of_row_write (laws := laws) read rfl (Or.inr kept)
    cases owed with
    | none => exact written
    | reset _ _ owe => exact written.of_owe_with_ts owe

include laws in
private theorem WaitersAccounted.of_at_row
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {i : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg}
    {ce : Bool} {now : U64} {mtu : U32} {out : Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : AtRow mem before i network bytes decoded seg ce now mtu out after) :
    WaitersAccounted (mem := mem) after waits := by
  cases run with
  | refused | refusedSyn => exact accounted
  | taken _ _ _ hand take =>
    exact (accounted.of_handoff (laws := laws) hand).of_arrive_at_row (laws := laws) takeRow take

include laws in
private theorem WaitersAccounted.of_found
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {syns : Syns}
    {ce : Bool} {now : U64} {mtu : U32} {look : Result (Option Usize)} {out : Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Found mem before network bytes decoded seg syns ce now mtu look out after) :
    WaitersAccounted (mem := mem) after waits := by
  cases run with
  | untaken _ overflow | cookie _ overflow => exact accounted.of_cookie_overflow overflow
  | closed _ overflow _ _ _ _ owe => exact (accounted.of_cookie_overflow overflow).of_owe_with_ts owe
  | row _ tick confirm arrival | moved _ tick _ confirm arrival =>
    have ticked := accounted.of_tick_row (laws := laws) tick
    have confirmed := ticked.of_confirm_cookie (laws := laws) confirm
    exact confirmed.of_at_row (laws := laws) takeRow arrival
  | gone _ tick _ overflow | goneCookie _ tick _ overflow =>
    exact (accounted.of_tick_row (laws := laws) tick).of_cookie_overflow overflow
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    exact ((accounted.of_tick_row (laws := laws) tick).of_cookie_overflow overflow).of_owe_with_ts owe

include laws in
theorem WaitersAccounted.of_take_general_with_mtu
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {out : Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_general_with_mtu mem before network bytes syns ce now mtu = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  cases to_run_with_mtu mem run with
  | dropped clock _ | ignored clock _ _ _ => exact accounted.of_step_clock clock
  | kept clock _ _ _ found =>
    exact (accounted.of_step_clock clock).of_found (laws := laws) takeRow found

include laws in
theorem WaitersAccounted.of_take_general_looked
    (takeRow : ArriveRowKeepsWaiter mem)
    {before after : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {looked : Lookup} {out : Arrived}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (run : Tcp.take_general_looked mem before network bytes syns ce now mtu looked = ok (out, after)) :
    WaitersAccounted (mem := mem) after waits := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => exact accounted
  | kept _ _ _ found => exact accounted.of_found (laws := laws) takeRow found

#print axioms WaitersAccounted.of_take_general_looked
#print axioms WaitersAccounted.of_take_general_with_mtu

end TcpLayerTopJoin
