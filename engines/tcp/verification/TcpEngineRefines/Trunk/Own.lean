import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Keeps
import TcpEngineRefines.TimerReads
import TcpEngineRefines.Timers.Rto
import TcpEngineRefines.Congestion
import TcpEngineRefines.ReportCount
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.SendStep

/-! # The engine's own events: poll, send and delivery (unit T4)

The Fable parallel plan of 2026-11-19, unit T4. The settle and the clock
run three events of the engine's own (lib.rs `poll_event`, `dispatch_event`,
`deliver_event`), each `before`, its core (`rules::poll`, `rules::dispatch`,
`rules::deliver`), then `finalize`, and read two values on the way
(`dispatch_count`, `dispatch_would`). This file proves each event from its
core's contract (`Contracts.lean`) and the finalizer's (`FinalizeContract`),
and `dispatch_would` (`WouldRead`); `dispatch_count` (`CountRead`) is
`count_read` in `Send/Dispatch.lean`.

The idle restart (RFC 5681 section 4.1) both reads compute before they
look at the windows is `TcpSpec.restarted` (`own_restart_spec`); the engine
restores its congestion state after, so each read leaves the engine as it was.

Every event starts from `Rel`, so its core starts from `Rel.mid` with the
spec TCB of the machine state, and `Inside` at no cycle past the margin
(`start_inside`): room for the engine's own work says the engine is not
spent (`Engine.within_of_live`), E10 carries the send-side invariant.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Spec facts -/

/-- Moving the clock to where it is changes nothing. -/
theorem advance_now (t : TcpSpec.Tcb) : TcpSpec.advance t t.now = t := by
  unfold TcpSpec.advance
  simp only [max_self]

/-- The engine's RTO is capped at `far` (`rto_spec`); an idle time below the
cap restarts exactly when the spec's does. -/
theorem idle_restart_capped (C : TcpSpec.Congestion) (ch : TcpSpec.Choice) (idle rto : Nat)
    (small : idle < far) :
    TcpSpec.idleRestart C ch idle (min rto far) = TcpSpec.idleRestart C ch idle rto := by
  unfold TcpSpec.idleRestart
  by_cases h : rto ≤ far
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    have h1 : ¬ idle > far := by omega
    have h2 : ¬ idle > rto := by omega
    simp only [h1, h2, ↓reduceIte]

/-- The idle restart changes only cwnd, so it keeps `Tcb.Carried`: of the
congestion state, `Tcb.Carried` reads the MSS, the limited-transmit
allowance and the duplicate count, which the restart keeps. -/
theorem restarted_carried {t : TcpSpec.Tcb} (ch : TcpSpec.Choice) (h : t.Carried) :
    (TcpSpec.restarted t ch).Carried := by
  have e := TcpSpec.idleRestart_allowanceWord t.congestion ch (t.now - t.lastSentAt) t.rtt.rto
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    ⟨⟨mss, peer⟩, text, high⟩, sep, ⟨allowance, amss, apeer⟩, order⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    ⟨⟨?_, peer⟩, text, high⟩, sep, ⟨?_, ?_, apeer⟩, order⟩
  · simp only [TcpSpec.restarted, e.2.2]; exact mss
  · simp only [TcpSpec.restarted, e.1, e.2.1]; exact allowance
  · simp only [TcpSpec.restarted, e.2.2]; exact amss

/-- `Inside` reads of the congestion state only what the idle restart
keeps. -/
theorem Inside.restarted {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (ch : TcpSpec.Choice) : Inside c n (TcpSpec.restarted t ch) := by
  obtain ⟨i, S, Y, D, side⟩ := h
  exact ⟨{ i with carried := restarted_carried ch i.carried }, S, Y, D, side.of_view rfl⟩

/-- An own event's spec core releases nothing and stages at most 14
effects, so its effects fit the 24 staged places. -/
theorem own_room (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (ev : TcpSpec.Event)
    (r : TcpSpec.Tcb × List TcpSpec.Effect) (core : TcpSpec.stepCore t c ev = TcpSpec.quiet r)
    (none : TcpSpec.releasedBy t c ev = []) :
    ([] : List TcpSpec.Effect).length + r.2.length ≤ 24 := by
  obtain ⟨fx, le, h⟩ := TcpSpec.core_room t c ev
  rw [core, none, List.nil_append] at h
  have e : r.2 = fx := h
  rw [e, List.length_nil, Nat.zero_add]
  omega

/-- `Inside` at an event's start, from the machine's invariant between the
parts of a step, E10, the relation's positions and clock, and room for the
engine's own work (the engine is not spent, so no cycle past the margin). -/
theorem start_inside {P : TcpSpec.SocketPair} {L : UInt64} {c : TcpSpec.Choice}
    {e : TcpSpec.Engine} (m : TcpSpec.Mid P L c e) (st : TcpSpec.EStamp e)
    (p : TcpSpec.Positions e.tcb) (clock : e.tcb.now < TcpSpec.horizon) (live : ¬ e.Spent) :
    Inside c 0 e.tcb := by
  obtain ⟨-, S, Y, side⟩ := st
  exact ⟨TcpSpec.Inner.of_mid m p clock (TcpSpec.Engine.within_of_live live) (Nat.zero_le _),
    S, Y, e.ipCapacity, side.1⟩

/-! ## The relation -/

/-- The relation in the middle of an event reads the machine state only
through its queues, frame and settle flag: a machine state whose TCB alone
moved relates the same way. -/
theorem Mid.shell {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {u t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect}
    (mid : Mid W s { a with engine := { a.engine with tcb := u } } t rel fx) :
    Mid W s a t rel fx :=
  { mid with
    outlets := ⟨mid.outlets.ip, mid.outlets.user⟩
    frame := ⟨mid.frame.pair, mid.frame.ipCapacity, mid.frame.userCapacity,
      mid.frame.batchReserve, mid.frame.choice, mid.frame.serves, mid.frame.recv,
      mid.frame.deferFits⟩ }

/-- RFC 5681 section 4.1: the idle restart the engine computes before a send
(`dispatch_count`, `dispatch_would`) is `TcpSpec.restarted`, and the engine
with it is related to the restarted TCB. -/
theorem own_restart_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx) :
    ∃ idle rto c, control.sub0 s.tcb.now s.tcb.last_sent_at = ok idle ∧
      control.Tcb.rto s.tcb = ok rto ∧
      control.idle_restart s.tcb.congestion s.choice idle rto = ok c ∧
      TcbRel { s.tcb with congestion := c } (TcpSpec.restarted t a.choice) ∧
      Mid W { s with tcb := { s.tcb with congestion := c } } a (TcpSpec.restarted t a.choice)
        rel fx := by
  have r := mid.body.tcb
  obtain ⟨idle, hi, hiv⟩ := TableProofs.ok_of_spec (sub0_spec s.tcb.now s.tcb.last_sent_at)
  obtain ⟨x, hx, hxv⟩ := rto_spec r
  obtain ⟨c, hc, hcv⟩ := TableProofs.ok_of_spec (idle_restart_spec s.tcb.congestion s.choice idle x)
  have hidle : idle.val = t.now - t.lastSentAt := by rw [hiv, r.now, r.lastSentAt]
  have small : t.now - t.lastSentAt < far := by
    have clock : @LT.lt Nat instLTNat t.now TcpSpec.horizon := mid.body.clock
    have lt : TcpSpec.horizon < far := by unfold TcpSpec.horizon far; norm_num
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_trans clock lt)
  have hcong : cong c = (TcpSpec.restarted t a.choice).congestion := by
    rw [hcv, r.congestion, mid.frame.choice, hidle, hxv]
    exact idle_restart_capped _ _ _ _ small
  have rt : TcbRel { s.tcb with congestion := c } (TcpSpec.restarted t a.choice) :=
    { r with congestion := hcong }
  have k : Keeps t (TcpSpec.restarted t a.choice) := by constructor <;> rfl
  exact ⟨idle, x, c, hi, hx, hc, rt,
    mid_tcb mid rt k (fun base text sh => SendShape.keep k rfl base text sh)⟩

/-! ## The send read -/

/-- `dispatch_would` of the engine's count is the spec's `ownWould` and
leaves the engine as it was (RFC 9293 sections 3.8.6.2.1 and 3.10.4): the
FIN is ready, or after the idle restart the state sends and `may_dispatch`
allows the count. Over `MayDispatchContract`, whose premises the settle's
E10 and room for the engine's own work give. -/
theorem would_read (W : World B S)
    (may : MayDispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    WouldRead W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a count P L rel m _ st room hcount
  obtain ⟨mid0, -⟩ := rel.mid
  have fr := fin_ready_spec W s a.engine.tcb rel.body rel.positions.sendWindow
  unfold TcpConnection.dispatch_would
  rw [fr, bind_ok]
  cases hf : TcpSpec.finReady a.engine.tcb
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hz : count = 0#u64
    · refine ⟨false, by simp only [hz, ↓reduceIte], ?_⟩
      have h0 : count.val = 0 := by rw [hz]; rfl
      simp only [TcpSpec.ownWould, hf, Bool.false_eq_true, false_or, ← hcount, h0, false_iff,
        not_and]
      exact fun _ h => absurd h (by omega)
    simp only [hz, ↓reduceIte]
    obtain ⟨idle, rto, c, hi, hr, hc, r1, mid1⟩ := own_restart_spec W mid0
    have ins := (start_inside m st rel.positions rel.body.clock room.1).restarted a.choice
    obtain ⟨b2, hb2, iff⟩ := may _ a 0 _ [] count mid1 ins
    rw [hi, bind_ok, hr, bind_ok, hc, bind_ok, sending_spec r1, bind_ok, hb2, bind_ok]
    refine ⟨_, rfl, ?_⟩
    simp only [TcpSpec.ownWould, hf, Bool.false_eq_true, false_or, Bool.and_eq_true, ← hcount,
      iff]
  · exact ⟨true, rfl, by simp only [TcpSpec.ownWould, hf, true_or]⟩

/-! ## The finalizer after an own event -/

/-- The end of an own event (`finalize`), from the finalizer's contract:
the machine's invariant after the event and E10 come from `Mid.own` and
`EStamp.queue` with room for the engine's own work. -/
theorem own_finalize (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (P : TcpSpec.SocketPair) (L : UInt64) (time : Nat) (ev : TcpSpec.Event)
    (own : ev = .poll ∨ (∃ n, ev = .dispatch n) ∨ ev = .deliver)
    (m : TcpSpec.Mid P L a.choice a.engine) (clear : a.engine.tcb.Clear)
    (st : TcpSpec.EStamp a.engine) (off : a.choice.reopenTimeWait = false)
    (room : a.engine.WorkRoom TcpSpec.engineReserve)
    (b : rules.Before) (base : Int) (text : List UInt8)
    (before : BeforeRel base text b (TcpSpec.advance a.engine.tcb time))
    (r : TcpSpec.Tcb × List TcpSpec.Effect)
    (core : TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb time) a.choice ev = (r.1, r.2, false))
    (none : TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb time) a.choice ev = [])
    (mid1 : Mid W s1 a r.1 [] r.2) (settled : Settled r.1) :
    ∃ s', rules.TcpConnection.finalize W.asRef W.asMut W.clone W.services s1 b false = ok s' ∧
      Rel W s' { a with engine := TcpSpec.enqueue a.engine (TcpSpec.step a.engine.tcb a.choice time ev) } := by
  obtain ⟨after, -⟩ := m.own off clear time ev own room st
  obtain ⟨s', hf, rel'⟩ := fin s1 a P L time ev r.2 b base text m after.after (st.queue after.fits) off
    before (by simp only [core, none, List.nil_append]) (by rw [core, none]; exact mid1)
    (by rw [core]; exact settled)
  rw [core] at hf
  exact ⟨s', hf, rel'⟩

/-! ## The three events -/

/-- A delivery to the application (RFC 9293 sections 3.10.3 and 3.10.7.4),
from the `deliver` core and the finalizer. -/
theorem deliver_event_of_core (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : DeliverContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    DeliverEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a P L rel m clear st off room _
  obtain ⟨mid0, -⟩ := rel.mid
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s a.engine.tcb rel.body
  have ins := start_inside m st rel.positions rel.body.clock room.1
  obtain ⟨s1, hd, mid1⟩ := core s a 0 a.engine.tcb [] mid0 ins
    (TcpSpec.Engine.near_of_live room.1 m.carried).fit
    (own_room a.engine.tcb a.choice .deliver (TcpSpec.deliver a.engine.tcb) rfl rfl)
  have settled : Settled (TcpSpec.deliver a.engine.tcb).1 :=
    Inside.settled (c := a.choice) (n := 0) ⟨TcpSpec.deliver_inner ins.1,
      let ⟨S, Y, D, side⟩ := ins.2; ⟨S, Y, D, (TcpSpec.SendReach.deliver_side _ side).1⟩⟩
  have core' : TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb a.engine.tcb.now) a.choice .deliver =
      ((TcpSpec.deliver a.engine.tcb).1, (TcpSpec.deliver a.engine.tcb).2, false) := by
    rw [advance_now]
    exact (TcpSpec.guardedCore_of_unblockable _ _ (e := .deliver) rfl).trans rfl
  have none : TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb a.engine.tcb.now) a.choice
      .deliver = [] :=
    (TcpSpec.guardedRelease_of_unblockable _ _ (e := .deliver) rfl).trans rfl
  obtain ⟨s', hf, rel'⟩ := own_finalize W fin s1 a P L a.engine.tcb.now .deliver
    (Or.inr (Or.inr rfl)) m clear st off room b base text (by rw [advance_now]; exact before)
    (TcpSpec.deliver a.engine.tcb) core' none (by simpa only [List.nil_append] using mid1) settled
  refine ⟨s', ?_, rel'⟩
  unfold TcpConnection.deliver_event
  rw [hb, bind_ok, hd, bind_ok]
  exact hf

/-- A send of queued text or the FIN (RFC 9293 sections 3.8.6.2.1 and
3.10.4) with the engine's count, from the `dispatch` core and the
finalizer. Out of quiet time (RFC 9293 section 3.4.3) the guarded core is
the dispatch. -/
theorem dispatch_event_of_core (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : DispatchContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    DispatchEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a count P L rel m clear st off room _ _ blocked
  obtain ⟨mid0, -⟩ := rel.mid
  obtain ⟨b, hb, base, text, -, -, before⟩ := before_spec W s a.engine.tcb rel.body
  have ins := start_inside m st rel.positions rel.body.clock room.1
  obtain ⟨s1, hd, mid1⟩ := core s a 0 a.engine.tcb [] count mid0 ins (by decide)
    (TcpSpec.Engine.near_of_live room.1 m.carried).fit
    (own_room a.engine.tcb a.choice (.dispatch count.val)
      (TcpSpec.dispatch a.engine.tcb a.choice count.val) rfl rfl)
  have settled : Settled (TcpSpec.dispatch a.engine.tcb a.choice count.val).1 :=
    Inside.settled (c := a.choice) (n := 1) ⟨TcpSpec.dispatch_inner count.val ins.1 (by decide),
      let ⟨S, Y, D, side⟩ := ins.2;
        ⟨S, Y, D, (TcpSpec.SendReach.dispatch_side _ a.choice count.val side).1⟩⟩
  have core' : TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb a.engine.tcb.now) a.choice
      (.dispatch count.val) =
      ((TcpSpec.dispatch a.engine.tcb a.choice count.val).1,
        (TcpSpec.dispatch a.engine.tcb a.choice count.val).2, false) := by
    rw [advance_now]
    exact (TcpSpec.guarded_open _ a.choice blocked).1.trans rfl
  have none : TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb a.engine.tcb.now) a.choice
      (.dispatch count.val) = [] := by
    rw [advance_now]
    exact (TcpSpec.guarded_open _ a.choice blocked).2.trans rfl
  obtain ⟨s', hf, rel'⟩ := own_finalize W fin s1 a P L a.engine.tcb.now (.dispatch count.val)
    (Or.inr (Or.inl ⟨_, rfl⟩)) m clear st off room b base text (by rw [advance_now]; exact before)
    (TcpSpec.dispatch a.engine.tcb a.choice count.val) core' none
    (by simpa only [List.nil_append] using mid1) settled
  refine ⟨s', ?_, rel'⟩
  unfold TcpConnection.dispatch_event
  rw [hb, bind_ok, hd, bind_ok]
  exact hf

/-- A poll at `target` (RFC 9293 sections 3.8.3 and 3.10.8, RFC 6298
section 5), from the `poll` core: the clock moves to the target, then the
event runs there, from the `poll` core and the finalizer. -/
theorem poll_event_of_core (W : World B S)
    (fin : FinalizeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (core : PollContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    PollEvent W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a target P L rel m clear st off room _ inside
  obtain ⟨t', ht', relA⟩ := advance_rel W s a rel target inside
  obtain ⟨mid0, -⟩ := relA.mid
  obtain ⟨b, hb, base, text, -, -, before⟩ :=
    before_spec W { s with tcb := t' } (TcpSpec.advance a.engine.tcb target.val) relA.body
  have ins : Inside a.choice 0 (TcpSpec.advance a.engine.tcb target.val) :=
    start_inside (e := { a.engine with tcb := TcpSpec.advance a.engine.tcb target.val })
      (m.advance target.val) (st.advance target.val) relA.positions relA.body.clock room.1
  obtain ⟨s1, hp, mid1⟩ := core { s with tcb := t' } a 0 (TcpSpec.advance a.engine.tcb target.val)
    (Mid.shell mid0) ins (by decide) (TcpSpec.Engine.near_of_live room.1 m.carried)
  have settled : Settled (TcpSpec.poll (TcpSpec.advance a.engine.tcb target.val) a.choice).1 :=
    Inside.settled (c := a.choice) (n := 1) ⟨TcpSpec.poll_inner ins.1 (by decide),
      let ⟨S, Y, D, side⟩ := ins.2; ⟨S, Y, D, (TcpSpec.SendReach.poll_side _ a.choice side).1⟩⟩
  have core' : TcpSpec.guardedCore (TcpSpec.advance a.engine.tcb target.val) a.choice .poll =
      ((TcpSpec.poll (TcpSpec.advance a.engine.tcb target.val) a.choice).1,
        (TcpSpec.poll (TcpSpec.advance a.engine.tcb target.val) a.choice).2, false) :=
    (TcpSpec.guardedCore_of_unblockable _ _ (e := .poll) rfl).trans rfl
  have none : TcpSpec.guardedRelease (TcpSpec.advance a.engine.tcb target.val) a.choice .poll = [] :=
    (TcpSpec.guardedRelease_of_unblockable _ _ (e := .poll) rfl).trans rfl
  obtain ⟨s', hf, rel'⟩ := own_finalize W fin s1 a P L target.val .poll (Or.inl rfl) m clear st off
    room b base text before (TcpSpec.poll (TcpSpec.advance a.engine.tcb target.val) a.choice) core'
    none mid1 settled
  refine ⟨s', ?_, rel'⟩
  unfold TcpConnection.poll_event
  rw [ht', bind_ok, hb, bind_ok, hp, bind_ok]
  exact hf

#print axioms advance_now
#print axioms idle_restart_capped
#print axioms own_restart_spec
#print axioms would_read
#print axioms own_finalize
#print axioms deliver_event_of_core
#print axioms dispatch_event_of_core
#print axioms poll_event_of_core

end TcpEngineRefines
