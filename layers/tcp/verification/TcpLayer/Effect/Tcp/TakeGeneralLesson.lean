import TcpLayer.Effect.Tcp.Aside
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.StepClock

/-! # Path lessons during general TCP delivery

The general segment path steps the clock, changes connection rows, and
may queue a reset or a cookie reply. It preserves the pending IP path lesson and the mark of text that no poll has seen
(`aside`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpEffect.PathLesson

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

private theorem queueOwed_keeps_aside {s : Tcp M Bf Rn Rw Ow} {o : Owed} {r : Bool × Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.QueueOwedRun mem s o r) : aside r.2 = aside s := by
  cases run <;> rfl

theorem owe_with_ts_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok t) :
    aside t = aside s := by
  cases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsp tsv tse t).mp h with
  | none => rfl
  | advise => rfl
  | reset _ q => exact queueOwed_keeps_aside mem q
  | resetAck _ q => exact queueOwed_keeps_aside mem q

private theorem tick_row_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) : aside t = aside s := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h <;> rfl

private theorem cookie_overflow_keeps_aside {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {now : U64} {mtu : U32}
    {x : Option Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok (x, t)) :
    aside t = aside s := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu (x, t)).mp h with
  | queued _ _ _ _ _ _ _ q => exact queueOwed_keeps_aside mem ((TcpEffect.queue_owed_effect mem _ _ _).mp q)
  | full _ _ _ _ _ _ _ q => exact queueOwed_keeps_aside mem ((TcpEffect.queue_owed_effect mem _ _ _).mp q)
  | _ => rfl

private theorem confirm_cookie_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (h : cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok t) :
    aside t = aside s := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ network decoded sg syns now mtu t).mp h <;> rfl

private theorem at_row_keeps_aside {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    aside t = aside h := by
  cases run with
  | refused => rfl
  | refusedSyn => rfl
  | taken _ _ _ hand arrive =>
    have k1 : ∀ {handed : Option Usize} {h1 : Tcp M Bf Rn Rw Ow} {pm : Option U64},
        HandOff mem h at_ handed h1 pm → aside h1 = aside h := by
      intro handed h1 pm ho; cases ho <;> rfl
    rw [← k1 hand]
    cases arrive with
    | vacant => rfl
    | live _ _ _ _ owe =>
      cases owe with
      | none => split <;> rfl
      | reset _ _ w => rw [owe_with_ts_keeps_aside mem w]; split <;> rfl

theorem step_clock_keeps_aside {s t : Tcp M Bf Rn Rw Ow} {now eff : U64}
    (run : Tcp.step_clock mem s now = ok (eff, t)) : aside t = aside s := by
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.stepped_eq] at run
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
  rfl

private theorem found_keeps_aside {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns}
    {ce : Bool} {eff : U64} {mtu : U32} {look : Result (Option Usize)} {r : Arrived}
    (found : Found mem s network bytes decoded sg syns ce eff mtu look r t) :
    aside t = aside s := by
  cases found with
  | untaken _ overflow | cookie _ overflow => exact cookie_overflow_keeps_aside mem overflow
  | closed _ overflow _ _ _ _ owe =>
    rw [owe_with_ts_keeps_aside mem owe, cookie_overflow_keeps_aside mem overflow]
  | row _ tick confirm arrival | moved _ tick _ confirm arrival =>
    rw [at_row_keeps_aside mem arrival, confirm_cookie_keeps_aside mem confirm,
      tick_row_keeps_aside mem tick]
  | gone _ tick _ overflow | goneCookie _ tick _ overflow =>
    rw [cookie_overflow_keeps_aside mem overflow, tick_row_keeps_aside mem tick]
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    rw [owe_with_ts_keeps_aside mem owe, cookie_overflow_keeps_aside mem overflow,
      tick_row_keeps_aside mem tick]

/-- The general arrival preserves the pending path lesson at any MTU. -/
theorem take_general_with_mtu_keeps_aside {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {r : Arrived}
    (run : Tcp.take_general_with_mtu mem s network bytes syns ce now mtu = ok (r, t)) :
    aside t = aside s := by
  cases to_run_with_mtu mem run with
  | dropped clock _ | ignored clock _ _ _ => exact step_clock_keeps_aside mem clock
  | kept clock _ _ _ found =>
    exact (found_keeps_aside mem found).trans (step_clock_keeps_aside mem clock)

/-- The general arrival preserves the pending path lesson with a supplied lookup. -/
theorem take_general_looked_keeps_aside {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {looked : Lookup} {r : Arrived}
    (run : Tcp.take_general_looked mem s network bytes syns ce now mtu looked = ok (r, t)) :
    aside t = aside s := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => rfl
  | kept _ _ _ found => exact found_keeps_aside mem found

/-- The step of the clock preserves the pending path lesson. -/
theorem step_clock_keeps_lesson {s t : Tcp M Bf Rn Rw Ow} {now eff : U64}
    (run : Tcp.step_clock mem s now = ok (eff, t)) : t.too_big = s.too_big :=
  congrArg Prod.fst (step_clock_keeps_aside mem run)

end TcpEffect.PathLesson
