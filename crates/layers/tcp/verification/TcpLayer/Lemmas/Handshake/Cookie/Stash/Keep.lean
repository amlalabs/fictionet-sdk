import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener

/-! # The general path keeps the cookie MTU stash

A run of the general path (`Run`, at any MTU) leaves `cookie_ack_mtu` as it
found it: only `take_cookie_ack` writes it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem queueOwedRun_keep {s : Tcp M Bf Rn Rw Ow} {o : Owed} {r : Bool × Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.QueueOwedRun mem s o r) : r.2.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases run <;> rfl

theorem owe_with_ts_keep {s t : Tcp M Bf Rn Rw Ow} {ends : conn.Ends} {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsp : Bool} {tsv tse : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsp tsv tse = ok t) :
    t.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsp tsv tse t).mp h with
  | none => rfl
  | advise => rfl
  | reset _ q => exact queueOwedRun_keep mem q
  | resetAck _ q => exact queueOwedRun_keep mem q

theorem tick_row_for_take_keep {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) : t.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h <;> rfl

theorem cookie_overflow_keep {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {now : U64} {mtu : U32}
    {x : Option Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok (x, t)) :
    t.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu (x, t)).mp h with
  | queued _ _ _ _ _ _ _ q => exact queueOwedRun_keep mem ((TcpEffect.queue_owed_effect mem _ _ _).mp q)
  | full _ _ _ _ _ _ _ q => exact queueOwedRun_keep mem ((TcpEffect.queue_owed_effect mem _ _ _).mp q)
  | _ => rfl

theorem confirm_cookie_keep {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (h : cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok t) :
    t.cookie_ack_mtu = s.cookie_ack_mtu := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ network decoded sg syns now mtu t).mp h <;> rfl

theorem atRow_keep {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) :
    t.cookie_ack_mtu = h.cookie_ack_mtu := by
  cases run with
  | refused => rfl
  | refusedSyn => rfl
  | taken _ _ _ hand arrive =>
    have k1 : ∀ {handed : Option Usize} {h1 : Tcp M Bf Rn Rw Ow} {pm : Option U64},
        HandOff mem h at_ handed h1 pm → h1.cookie_ack_mtu = h.cookie_ack_mtu := by
      intro handed h1 pm ho; cases ho <;> rfl
    rw [← k1 hand]
    cases arrive with
    | vacant => rfl
    | live _ _ _ _ owe =>
      cases owe with
      | none => split <;> rfl
      | reset _ _ w => rw [owe_with_ts_keep mem w]; split <;> rfl

/-- The general path leaves `cookie_ack_mtu` as it found it. -/
theorem run_keep {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {r : Arrived}
    {t : Tcp M Bf Rn Rw Ow} (run : Run mem s network bytes syns ce now mtu r t) :
    t.cookie_ack_mtu = s.cookie_ack_mtu := by
  have clock : ∀ {e s1}, Tcp.step_clock mem s now = ok (e, s1) → s1.cookie_ack_mtu = s.cookie_ack_mtu := by
    intro e s1 c
    rw [TcpLayerStepClock.step_clock_eq] at c
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
    unfold TcpLayerStepClock.stepped; split <;> rfl
  cases run with
  | dropped c => exact clock c
  | ignored c => exact clock c
  | kept c _ _ _ found =>
    rw [← clock c]
    cases found with
    | untaken _ o => exact cookie_overflow_keep mem o
    | closed _ o _ _ _ _ w => rw [owe_with_ts_keep mem w, cookie_overflow_keep mem o]
    | cookie _ o => exact cookie_overflow_keep mem o
    | row _ k cf a => rw [atRow_keep mem a, confirm_cookie_keep mem cf, tick_row_for_take_keep mem k]
    | gone _ k _ o => rw [cookie_overflow_keep mem o, tick_row_for_take_keep mem k]
    | goneClosed _ k _ o _ _ _ _ _ w =>
      rw [owe_with_ts_keep mem w, cookie_overflow_keep mem o, tick_row_for_take_keep mem k]
    | goneCookie _ k _ o => rw [cookie_overflow_keep mem o, tick_row_for_take_keep mem k]
    | moved _ k _ cf a => rw [atRow_keep mem a, confirm_cookie_keep mem cf, tick_row_for_take_keep mem k]

end TcpLayerCookieStash
