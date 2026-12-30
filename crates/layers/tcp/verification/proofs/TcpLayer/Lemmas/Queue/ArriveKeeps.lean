import TcpLayer.Effect.Cookie.CookieOverflow
import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.LessonWalk
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.TakePredictedStateAck
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.ArriveReady
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Lemmas.Queue.OwedKeeps

/-! # What an arriving segment keeps

A segment steps the clock, changes connection rows, and may append a reply to those the host owes. What reads only the
replies owed and what a segment leaves alone (`OwedOnly`), and stays when a reply is appended (`queue`), every path
that takes a segment keeps (`arrive_ready_transport_keeps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTakeGeneral

set_option autoImplicit false

namespace TcpLayerQueue

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {P : Tcp M Bf Rn Rw Ow → Prop}

-- The host returned has the replies of the one `held` is about.
set_option hygiene false in
local macro "returned" : tactic => `(tactic| (
  have result := Library.ok_pair_inj run
  obtain ⟨-, rfl⟩ := result
  exact ko.frame _ _ held rfl rfl rfl rfl))

variable (ko : OwedOnly mem P)
include ko

private theorem tick_row_keeps {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize} {now : U64} {b : Bool}
    (h : Tcp.tick_row_for_take mem s at_ now = ok (b, t)) (held : P s) : P t := by
  cases (TcpLayerTickRowForTake.tick_row_for_take_effect mem s at_ now b t).mp h <;>
    exact ko.frame _ _ held rfl rfl rfl rfl

private theorem confirm_cookie_keeps {s t : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sg : arrive.Seg} {syns : Syns} {now : U64} {mtu : U32}
    (h : cookie.Tcp.confirm_cookie mem s at_ network decoded sg syns now mtu = ok t) (held : P s) : P t := by
  cases (TcpEffect.open_cookie_listener_effect mem s at_ network decoded sg syns now mtu t).mp h <;>
    exact ko.frame _ _ held rfl rfl rfl rfl

private theorem at_row_keeps {h : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {ce : Bool} {eff : U64}
    {mtu : U32} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (run : AtRow mem h at_ network bytes decoded sg ce eff mtu r t) (held : P h) : P t := by
  cases run with
  | refused | refusedSyn => exact ko.frame _ _ held rfl rfl rfl rfl
  | taken _ _ _ hand arrive =>
    have handed {to_ : Option Usize} {h1 : Tcp M Bf Rn Rw Ow} {mark : Option U64} (hand : HandOff mem h at_ to_ h1 mark) :
        P h1 := by
      cases hand <;> exact ko.frame _ _ held rfl rfl rfl rfl
    replace held := handed hand
    cases arrive with
    | vacant => exact ko.frame _ _ held rfl rfl rfl rfl
    | live _ _ _ _ owe =>
      cases owe with
      | none => split <;> exact ko.frame _ _ held rfl rfl rfl rfl
      | reset _ _ wrote => refine ko.owe wrote ?_; split <;> exact ko.frame _ _ held rfl rfl rfl rfl

private theorem file_keeps {s t : Tcp M Bf Rn Rw Ow} {at_ bucket : Usize}
    (run : Tcp.file mem s at_ bucket = ok t) (held : P s) : P t := by
  rw [TcpEffect.file_flows_of_run mem s at_ bucket run]
  exact ko.frame _ _ held rfl rfl rfl rfl

private theorem predicted_state_ack_keeps {s t : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {bytes : Slice U8} {now : U64} {out : Option Arrived}
    (run : Tcp.take_predicted_state_ack mem s at_ bytes now = ok (out, t)) (held : P s) : P t := by
  cases (TcpEffect.Tcp.take_predicted_state_ack_effect mem s at_ bytes now _).mp run <;>
    first
    | exact ko.frame _ _ held rfl rfl rfl rfl
    | (unfold TcpEffect.predictedHost; split <;> exact ko.frame _ _ held rfl rfl rfl rfl)

private theorem predicted_keeps {s t : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {bytes : Slice U8} {seq ack w3 w4 : U32}
    {offset header : Usize} {flags : U8} {window : U16} {now : U64}
    {out : Option Arrived}
    (run : Tcp.take_predicted mem s at_ bytes seq ack w3 w4 offset header flags window now =
      ok (out, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.take_predicted_eq] at run
  walk_lesson (first
    | exact predicted_state_ack_keeps ko run (ko.frame _ _ held rfl rfl rfl rfl)
    | returned)

variable (queue : ∀ {s : Tcp M Bf Rn Rw Ow} {owed : Owed} {r : Bool × Tcp M Bf Rn Rw Ow},
  TcpEffect.QueueOwedRun mem s owed r → P s → P r.2)
include queue

private theorem cookie_overflow_keeps {s : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {now : U64} {mtu : U32}
    {x : Option Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : cookie.Tcp.cookie_overflow mem s network decoded sg now mtu = ok (x, t)) (held : P s) : P t := by
  cases (TcpEffect.Cookie.cookie_overflow_effect mem s network decoded sg now mtu (x, t)).mp h with
  | queued _ _ _ _ _ _ _ q => exact queue ((TcpEffect.queue_owed_effect mem _ _ _).mp q) held
  | full _ _ _ _ _ _ _ q => exact queue ((TcpEffect.queue_owed_effect mem _ _ _).mp q) held
  | _ => exact ko.frame _ _ held rfl rfl rfl rfl

private theorem found_keeps {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {syns : Syns}
    {ce : Bool} {eff : U64} {mtu : U32} {look : Result (Option Usize)} {r : Arrived}
    (found : Found mem s network bytes decoded sg syns ce eff mtu look r t) (held : P s) : P t := by
  cases found with
  | untaken _ overflow | cookie _ overflow => exact cookie_overflow_keeps ko queue overflow held
  | closed _ overflow _ _ _ _ owe => exact ko.owe owe (cookie_overflow_keeps ko queue overflow held)
  | row _ tick confirm arrival | moved _ tick _ confirm arrival =>
    exact at_row_keeps ko arrival (confirm_cookie_keeps ko confirm (tick_row_keeps ko tick held))
  | gone _ tick _ overflow | goneCookie _ tick _ overflow =>
    exact cookie_overflow_keeps ko queue overflow (tick_row_keeps ko tick held)
  | goneClosed _ tick _ overflow _ _ _ _ _ owe =>
    exact ko.owe owe (cookie_overflow_keeps ko queue overflow (tick_row_keeps ko tick held))

/-- A segment that the general path takes, at any MTU. -/
private theorem take_general_with_mtu_keeps {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {r : Arrived}
    (run : Tcp.take_general_with_mtu mem s network bytes syns ce now mtu = ok (r, t)) (held : P s) : P t := by
  cases to_run_with_mtu mem run with
  | dropped clock _ | ignored clock _ _ _ => exact step_clock_keeps ko clock held
  | kept clock _ _ _ found => exact found_keeps ko queue found (step_clock_keeps ko clock held)

/-- The same with a lookup already done. -/
private theorem take_general_looked_keeps {s t : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {ce : Bool} {now : U64} {mtu : U32} {looked : Lookup} {r : Arrived}
    (run : Tcp.take_general_looked mem s network bytes syns ce now mtu looked = ok (r, t)) (held : P s) : P t := by
  cases looked_to_run mem run with
  | dropped _ | ignored _ _ _ => exact held
  | kept _ _ _ found => exact found_keeps ko queue found held

variable {s t : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
  {bytes : Slice U8} {syns : Syns} {now : U64} {out : Arrived}

private theorem take_unfiled_keeps
    (run : Tcp.take_unfiled mem s network bytes syns now = ok (out, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.take_unfiled_eq] at run
  walk_lesson with_reducible (first
    | returned
    | exact take_general_looked_keeps ko queue run held
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       first
       | replace held := predicted_keeps ko call held
       | replace held := file_keeps ko call held))

private theorem take_keeps
    (run : Tcp.take mem s network bytes syns now = ok (out, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.take_eq] at run
  walk_lesson with_reducible (first
    | returned
    | exact take_general_looked_keeps ko queue run held
    | exact take_unfiled_keeps ko queue run held
    | (have bound := Library.bind_ok_inv run; obtain ⟨_, call, run⟩ := bound; split_pairs
       first
       | replace held := step_clock_keeps ko call held
       | replace held := predicted_keeps ko call held))

private theorem take_with_ce_keeps {ce : Bool}
    (run : Tcp.take_with_ce mem s network bytes syns ce now = ok (out, t)) (held : P s) : P t := by
  rw [TcpLayerTakeWithCe.take_with_ce_eq] at run
  split at run
  · exact take_general_with_mtu_keeps ko queue run held
  · exact take_keeps ko queue run held

private theorem take_cookie_ack_keeps {ce : Bool} {mtu : U32}
    (run : Tcp.take_cookie_ack mem s network bytes syns ce now mtu = ok (out, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.take_cookie_ack_eq] at run
  split at run
  · exact take_with_ce_keeps ko queue run held
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact take_with_ce_keeps ko queue run held
    · split at run
      · exact take_general_with_mtu_keeps ko queue run held
      · obtain ⟨⟨_, _⟩, taken, finish⟩ := Library.bind_ok_inv run
        obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
        exact ko.frame _ _ (take_keeps ko queue taken (ko.frame _ _ held rfl rfl rfl rfl)) rfl rfl rfl rfl

/-- A segment, at any MTU of the device. -/
private theorem take_with_mtu_keeps {ce : Bool} {mtu : U32}
    (run : Tcp.take_with_mtu mem s network bytes syns ce now mtu = ok (out, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.take_with_mtu_eq] at run
  split at run
  · exact take_with_ce_keeps ko queue run held
  · try dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · exact take_with_ce_keeps ko queue run held
        · exact take_cookie_ack_keeps ko queue run held
      · exact take_general_with_mtu_keeps ko queue run held
    · exact take_general_with_mtu_keeps ko queue run held

/-- **What a host keeps while it owes a reply more, it keeps when a segment is taken.** -/
theorem arrive_ready_transport_keeps {protocol : U8}
    {packet : fictionet_interface_datagrams.Datagram (Slice U8)} {answer : _}
    (run : Tcp.arrive_ready mem s now (.Upward (.Transport protocol packet)) = ok (answer, t)) (held : P s) : P t := by
  rw [TcpEffect.Tcp.arrive_ready_transport_eq] at run
  cases delivery : packet.delivery with
  | Broadcast | Multicast =>
    rw [delivery] at run
    obtain ⟨⟨_, _⟩, clock, finish⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
    exact step_clock_keeps ko clock held
  | Unicast =>
    rw [delivery] at run
    obtain ⟨group, _, run⟩ := Library.bind_ok_inv run
    cases group
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, taken, finish⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
      exact take_with_mtu_keeps ko queue taken held
    · obtain ⟨⟨_, _⟩, clock, finish⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj finish
      exact step_clock_keeps ko clock held

end TcpLayerQueue
