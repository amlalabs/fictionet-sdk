import TcpEngineRefines.Wake

/-! # The trunk: what every event shares

Step 5 of the TCP completion plan. Every translated event runs
`before`, its core, then `finalize` (lib.rs `command_event`,
`below_event`, `poll_event`, ...). The spec's `finalize` reads the TCB as
it was before the event (`TcpSpec.finalize before ..`, RFC 6298 section 5
and RFC 9293 sections 3.8.3 and 3.8.6): its state, SND.UNA, SND.NXT,
SND.WND, the user and persist deadlines, cwnd, the head of the
retransmission queue, and the timestamp state.

`BeforeRel base text b t` says the engine's snapshot `b` (`rules::Before`) holds those
fields of the spec TCB `t`, the head of the queue read against the send
buffer's text `text` from `base`; `before_spec` proves the translated
`before` takes it from any engine whose connection state is `t` (`Body`),
with the `base` and `text` of that engine's send buffer and queue
(`RangesView`, `SentView`), so the head's text is the engine's (Fable's
round-15 finding 2).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The fields of the spec TCB `finalize` reads from before the event. -/
structure BeforeRel (base : Int) (text : List UInt8) (b : rules.Before) (t : TcpSpec.Tcb) : Prop where
  state : state b.state = t.state
  sndUna : spos b.snd_una t.sndUna
  sndNext : spos b.snd_next t.sndNext
  sndWindow : b.snd_window.val = t.sndWindow
  userDeadline : stored b.user_deadline t.userDeadline
  probeAt : stored b.probe_at t.probeAt
  cwnd : b.cwnd.val = t.congestion.cwnd
  /-- RFC 6298 section 5: the head of the retransmission queue
  (`resent`, the R1 advice, `timerFloor`). -/
  head : List.Forall₂ (SentRel base text) b.head.toList t.outstanding.head?.toList
  timestampsActive : b.timestamps_active = t.timestampsActive
  tsRecent : b.ts_recent.map (fun x => (seq x.1, x.2.val)) = t.tsRecent

theorem forall₂_head {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ R l.head?.toList l'.head?.toList
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h _ => .cons h .nil

/-- `Tcb::deadline` of a row reads the timer table's row, as stored. -/
theorem deadline_spec (tc : control.Tcb) (k : Usize) :
    ∃ r, control.Tcb.deadline tc k = ok r ∧ r.map (·.val) = row tc k.val := by
  obtain ⟨r, hr, hv⟩ := TimersProofs.deadline_spec tc.timers k
  refine ⟨r, ?_, ?_⟩
  · unfold control.Tcb.deadline
    rw [hr, bind_ok]
    cases r <;> rfl
  · rw [hv]
    rfl

/-- The translated `before` takes the snapshot `finalize` reads. -/
theorem before_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    ∃ b, rules.Tcp.before W.asRef W.asMut W.clone W.services s = ok b ∧
      ∃ base text, RangesView W s.ranges base text ∧
        SentView s.sent base text t.outstanding (liveStamps t) ∧ BeforeRel base text b t := by
  have r := body.tcb
  obtain ⟨base, text, ranges, view, -⟩ := body.send
  obtain ⟨o, ho, hov⟩ := deadline_spec s.tcb control.PROBE
  have probe := r.probe
  unfold storedRow at probe
  unfold rules.Tcp.before
  rw [ho, bind_ok, front_spec s.sent view.head, bind_ok]
  refine ⟨_, rfl, base, text, ranges, view, ⟨r.state, r.sndUna, r.sndNext, r.sndWindow,
    r.userDeadline, ?_, ?_,
    forall₂_head view.entries, r.timestampsActive, r.tsRecent⟩⟩
  · unfold stored
    rw [hov, probe]
  · have hc := congrArg TcpSpec.Congestion.cwnd r.congestion
    simpa [cong] using hc

#print axioms before_spec

end TcpEngineRefines
