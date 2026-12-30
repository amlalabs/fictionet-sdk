import IpLayer.Effect.Settled.Host
import IpLayer.Lemmas.FitsPath6
import IpLayer.Lemmas.Arrive.ClockMoves
import IpLayer.Lemmas.Queue.TakeAt
import IpLayer.Lemmas.V4.Deliver.V4Deliver
import IpLayer.Lemmas.V6.Arrive.V6Deliver
import IpLayer.Effect.Ip.Wrap
import IpLayer.Top.SendKeepsRouting
import FictionetLayerIp.Groups.Host_arrive_local
import FictionetLayerIp.Groups.Host_refused_local
import FictionetLayerIp.Groups.Host_path_too_big_local
import FictionetLayerIp.Groups.Host_emit_icmp_at

/-! # The calls of a host for a packet that stays inside

`LocalCall` lists them. Each leaves the settings and what the link reported, and brings the clock to the time of the
call at most. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerFrontFitting IpLayerMoves IpLayerTop IpLayerWire Machines FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- `p` is an IPv4 packet that may have brought the Redirect in force on `h`. -/
def _root_.IpLayerTop.LearnedFrom (p : List UInt8) (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  byteAt p 0 / 16 = 4 ∧ BringsRedirect4 p h

private theorem v4_arrive_local_moves {p : Slice U8} {out} (ran : v4.arrive_local mem h now p = ok out) :
    HostMoves now h out.2 (out.1 = .Done ∧ LearnedFrom (wire p.val) out.2) := by
  walk ran out
  unfold v4.arrive_local
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => (v4_deliver_moves ran).imp fun ⟨icmp, from_, done⟩ =>
        have read := taken_header ‹_›
        ⟨done, read.well_formed.2.1, fun _ => ⟨read.protocol_eq.symm.trans ((congrArg (·.val) icmp).trans (by unfold v4.ICMP; rfl)),
            from_⟩⟩

private theorem v6_arrive_local_moves {p : Slice U8} {out} (ran : v6.arrive_local mem h now p = ok out) :
    HostMoves now h out.2 := by
  walk ran out
  unfold v6.arrive_local
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => v6_deliver_moves ran

/-- IP takes a packet of its own, and learns a Redirect only from one that brings it, which it says it is done with. -/
private theorem arrive_local_moves {p : Slice U8} {out} (ran : Host.arrive_local mem h now p = ok out) :
    HostMoves now h out.2 (out.1 = .Done ∧ LearnedFrom (wire p.val) out.2) := by
  unfold Host.arrive_local at ran
  have clocked {t : U64} {c : Bool} {b h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {learns : Prop} (moves : HostMoves t b h' learns)
      (time : fictionet_core.layer.call_time now = ok t) (ran : (if c then Host.set_now mem h t else ok h) = ok b) :
      HostMoves now h h' learns := by
    refine HostMoves.at_time (.trans ?_ moves) (by have := call_time_le time; omega)
    split at ran
    · exact host_set_now_moves ran
    · cases Library.ok_inj ran; exact .refl _
  walk ran out
  answer_steps
  all_goals first
    | exact .refl _
    | exact fun _ ran => clocked (v4_arrive_local_moves ran) (by assumption) (by assumption)
    | exact fun _ ran => clocked (v6_arrive_local_moves ran).learning (by assumption) (by assumption)

end IpLayerMoves

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- One call of the host for a packet that stays inside, at the time `now`. -/
inductive LocalCall (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  /-- The clock moves, and what has ended ends. -/
  | ticks {h'} (run : Host.set_now mem h now = ok h') : LocalCall mem now h h'
  /-- The header of a transport's packet is written. -/
  | wraps {h' send out out'} (run : Host.wrap mem h now send out = ok (h', out')) : LocalCall mem now h h'
  /-- An owed message is written. -/
  | leaves {h' place out out'} (run : Host.emit_icmp_at mem h now place out = ok (h', out')) : LocalCall mem now h h'
  /-- The host takes the packet in. -/
  | arrives {h' packet answer} (run : Host.arrive_local mem h now packet = ok (answer, h')) : LocalCall mem now h h'
  /-- The sockets refused what it handed up. -/
  | refuses {h' why} (run : Host.refused_local mem h now why = ok h') : LocalCall mem now h h'
  /-- An error told the size of a path. -/
  | learns {h' told} (run : Host.path_too_big_local mem h now told = ok h') : LocalCall mem now h h'

namespace LocalCall

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

/-- What each call keeps: what only a configuration and the setters write, what the link reported, the routes, the
wake asked for and, unless it `learned` a Redirect, all that the next hops are chosen from. -/
structure Kept (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (learned : Prop) : Prop
    extends ClockMoves now h h' where
  settled : IpEffect.SameSettled h h'
  six : h'.six = h.six
  routing : routing h' = routing h ∨ learned

/-- What each call but the write of a header keeps besides: the last route looked up for IPv6, or there is none any more. -/
structure Rests (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (learned : Prop) : Prop extends Kept now h h' learned
    where
  last6 : (h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until) ∨ h'.last6.2.2 = none

private theorem _root_.IpLayerMoves.HostMoves.rests {learned : Prop} (moves : HostMoves now h h' learned) :
    Rests now h h' learned := by
  have same := moves.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact { moves.clocked with
    settled := by simp only [IpEffect.SameSettled, IpEffect.settled, same]
    six := by simp only [same]
    routing := moves.redirect.elim (fun redirect => moves.router.imp_left fun router => by
      simp only [IpLayerTop.routing, same, redirect, router]) .inr
    last6 := moves.last6.imp_right fun reset => by rw [reset.1] }

variable {learned : Prop}

private theorem Rests.write {t : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (first : Rests now h t learned)
    (routes : hostRoutes h' = hostRoutes t) (settled : IpEffect.SameSettled t h')
        (routing : IpLayerTop.routing h' = IpLayerTop.routing t)
    (clock : h'.now = t.now) (want : h'.want_wake = t.want_wake)
    (last6 : h'.last6 = t.last6 ∧ h'.last6_until = t.last6_until) : Rests now h h' learned :=
  { first.toClockMoves.trans (.same routes clock want) with
    settled := first.settled.trans settled
    six := (congrArg (·.2.2.2.2.2.1) routing).trans first.six
    routing := first.routing.imp_left routing.trans
    last6 := by rw [last6.1, last6.2]; exact first.last6 }

private theorem owes {t : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : x = Std.bind x (fun r => ok (withOwed t (hostOwed r)))) (ran : x = ok h') : h' = withOwed t (hostOwed h') := by
  rwa [ran, Std.bind_ok, ok.injEq] at frame

private theorem paths {t : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (first : Rests now h t learned) (frame : x = Std.bind x (fun r => ok (withPaths t (hostPaths r)))) (ran : x = ok h') :
    Rests now h h' learned := by
  have settled := (IpEffect.SameFit.of_paths frame ran).settled
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame] at settled ⊢
  exact first.write rfl settled rfl rfl rfl ⟨rfl, rfl⟩

/-- An owed message that leaves teaches the host nothing. -/
theorem _root_.IpLayerTop.emit_icmp_at_rests {place : Usize} {out out' : Slice U8}
    (run : Host.emit_icmp_at mem h now place out = ok (h', out')) : Rests now h h' False := by
  unfold Host.emit_icmp_at at run
  obtain ⟨⟨_, _⟩, tick, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact (host_tick_moves tick).1.rests.write rfl rfl rfl rfl rfl ⟨rfl, rfl⟩

/-- Only a packet that brings a Redirect, and that IP is done with, teaches it one, and none takes of the errors it may send. -/
theorem _root_.IpLayerTop.arrive_local_rests {packet : Slice U8} {answer}
    (run : Host.arrive_local mem h now packet = ok (answer, h')) :
    Rests now h h' (answer = .Done ∧ LearnedFrom (wire packet.val) h') ∧ h'.limit4 = h.limit4 :=
  ⟨(arrive_local_moves run).rests, (arrive_local_moves run).limit4⟩

/-- What paths take is as before a packet of the host's own arrived. -/
theorem _root_.IpLayerTop.arrive_local_paths {packet : Slice U8} {answer}
    (run : Host.arrive_local mem h now packet = ok (answer, h')) : paths6 h' = paths6 h :=
  congrArg (fun s => (s.1, s.2.2.2.2.2.2.2.2.2.2)) (arrive_local_moves run).settings

/-- A refusal moves the clock, and writes only what the host owes. -/
private theorem refused_local_owes {why} (run : Host.refused_local mem h now why = ok h') :
    ∃ t, HostMoves now h t ∧ h' = withOwed t (hostOwed h') := by
  walk run h'
  unfold Host.refused_local
  answer_steps
  all_goals first
    | exact ⟨_, .refl h, rfl⟩
    | exact fun _ ran => ⟨_, (host_tick_moves (by assumption)).1,
        owes (v6_refused_owed (clock := host_tick_reached (by assumption)) ..) ran⟩
    | exact fun _ ran => ⟨_, (host_tick_moves (by assumption)).1,
        owes (v4_refused_owed (clock := host_tick_reached (by assumption)) ..) ran⟩

theorem _root_.IpLayerTop.refused_local_rests {why} (run : Host.refused_local mem h now why = ok h') :
    Rests now h h' False := by
  obtain ⟨_, moves, same⟩ := refused_local_owes run
  rw [same]
  exact moves.rests.write rfl rfl rfl rfl rfl ⟨rfl, rfl⟩

/-- What paths take is as before the refusal. -/
theorem _root_.IpLayerTop.refused_local_paths {why} (run : Host.refused_local mem h now why = ok h') :
    paths6 h' = paths6 h := by
  obtain ⟨_, moves, same⟩ := refused_local_owes run
  rw [same]
  exact congrArg (fun s => (s.1, s.2.2.2.2.2.2.2.2.2.2)) moves.settings

theorem _root_.IpLayerTop.path_too_big_local_rests {told} (run : Host.path_too_big_local mem h now told = ok h') :
    Rests now h h' False := by
  walk run h'
  unfold Host.path_too_big_local
  answer_steps
  all_goals first
    | exact (host_tick_moves (by assumption)).1.rests
    | exact fun _ ran => paths (host_tick_moves (by assumption)).1.rests (lower_path_paths_only ..) ran
    | exact fun _ ran => paths (host_tick_moves (by assumption)).1.rests (too_big6_paths_only ..) ran

theorem Rests.learning (rests : Rests now h h' learned) : Rests now h h' True :=
  { rests with routing := rests.routing.imp_right fun _ => trivial }

/-- Only the write of a header may look a route up. -/
theorem wraps_or_rests (call : LocalCall mem now h h') :
    (∃ send out out', Host.wrap mem h now send out = ok (h', out')) ∨ Rests now h h' True := by
  cases call with
  | ticks run => exact .inr (host_set_now_moves run).rests.learning
  | wraps run => exact .inl ⟨_, _, _, run⟩
  | leaves run => exact .inr (emit_icmp_at_rests run).learning
  | arrives run => exact .inr (arrive_local_rests run).1.learning
  | refuses run => exact .inr (refused_local_rests run).learning
  | learns run => exact .inr (path_too_big_local_rests run).learning

theorem kept (call : LocalCall mem now h h') : Kept now h h' True := by
  obtain ⟨_, _, _, run⟩ | rests := call.wraps_or_rests
  · obtain ⟨_, _, _, _, _, _, clock, _, rfl⟩ := IpEffect.host_wrap_writes run
    have most : (callNow now).val ≤ now.val := by rw [callNow_val]; omega
    exact ⟨⟨rfl, by dsimp only; omega, by dsimp only; omega, rfl⟩, rfl, rfl, .inl rfl⟩
  · exact rests.toKept

end LocalCall

/-- An owed message is written over the octets it was given. -/
theorem emit_icmp_at_length {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {place : Usize} {out out' : Slice U8}
    (run : Host.emit_icmp_at mem h now place out = ok (h', out')) : out'.length = out.length := by
  unfold Host.emit_icmp_at at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, take, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact IpLayerQueue.take_into_length take

end IpLayerTop
