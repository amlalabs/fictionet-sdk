import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Events.Request
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.IllegalOptions
import TcpEngineRefines.Batch
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.Agreement
import TcpEngineRefines.Clip
import TcpEngineSpec.SynText
import TcpEngineSpec.PendingSyn
import TcpEngineSpec.InnerMid
import TcpEngineRefines.Timers.TakeSample

/-! # A segment in any state, and what IP gives (unit T14)

Each theorem here proves one contract of `Contracts.lean` with its
callees' contracts as hypotheses:

- `receive_segment_of`: `ReceiveSegmentContract` (RFC 9293 sections
  3.10.7.1 to 3.10.7.4). CLOSED answers with the reset reply; PENDING
  drops the segment; LISTEN drops a reset, answers an ACK with the reset
  reply, and takes a SYN with the ISS drawn at the clock
  (`ListenSynContract`); SYN-SENT is `receive_syn_sent`
  (`ReceiveSynSentContract`); every other state is `receive_synchronized`
  (`ReceiveSynchronizedContract`). The engine does not choose TIME-WAIT
  reuse (`choice` sets no `reopenTimeWait`).

The leaves proved here: `draw_iss_spec` (the ISS the engine draws is
`drawnIss`) and `segment_mid_services` (the services value a draw leaves keeps
the relation).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Leaves -/

/-- The services value after a draw keeps the relation. -/
theorem segment_mid_services {W : World B S}
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (st : S) (h : W.Serves st) :
    Mid W { s with services := st } a t rel fx :=
  { mid with
    body := { mid.body with }
    outlets := { mid.outlets with }
    frame := { mid.frame with serves := h } }

/-- The engine's choices never ask for TIME-WAIT reuse. -/
theorem choice_reopen (c : control.Choice) : (choice c).reopenTimeWait = false := rfl

/-- RFC 9293 section 3.4.1: `draw_iss` is the world's number at the clock,
placed at `2^32` (`drawnIss`). -/
theorem draw_iss_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (serves : W.Serves s.services) :
    ∃ iss st', rules.TcpConnection.draw_iss W.asRef W.asMut W.clone W.services s =
        ok (iss, { s with services := st' }) ∧
      (iss.val : Int) = drawnIss W t ∧ 2 ^ 32 ≤ iss.val ∧ iss.val < 2 ^ 33 ∧ W.Serves st' := by
  obtain ⟨r0, st', hiss, hseq, hst⟩ := W.iss s.services s.tcb.now serves
  have hr0 : r0.val < 2 ^ 32 := by have := r0.hBounds; simpa [UScalarTy.numBits] using this
  have hseqv : (TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now)).toNat = r0.val := by
    rw [← r.now, ← hseq]
    show (UInt32.ofNat r0.val).toNat = r0.val
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hr0]
  have hc : (UScalar.cast .U64 r0 : U64).val = r0.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by omega)
  have hcyc : control.CYCLE = ok (4294967296#u64) := by
    unfold control.CYCLE
    rfl
  obtain ⟨z, hz, hzv⟩ := add_ok 4294967296#u64 (UScalar.cast .U64 r0) (by rw [hc]; simp; omega)
  refine ⟨z, st', ?_, ?_, ?_, ?_, hst⟩
  · unfold rules.TcpConnection.draw_iss
    simp only [hiss, lift, hcyc, bind_ok]
    show (do
      let i3 ← 4294967296#u64 + UScalar.cast .U64 r0
      ok (i3, { s with services := st' })) = _
    simp [hz]
  · unfold drawnIss
    rw [hseqv, hzv, hc]
    simp
  · rw [hzv]; simp
  · rw [hzv, hc]; simp; omega

/-! ## `receive_segment` -/

/-- The states `receive_synchronized` runs in. -/
theorem synchronized_states (x : types.State)
    (h : x ≠ .Closed ∧ x ≠ .Pending ∧ x ≠ .Listen ∧ x ≠ .SynSent) :
    TcpSpec.holdsSequence (state x) = true ∧ state x ≠ .synSent := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases x <;> simp_all [state, TcpSpec.holdsSequence]

/-- The spec in a state that holds sequence space, but SYN-SENT. -/
theorem receiveSegment_synchronized (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (iss : Int) (ce : Bool) (off : c.reopenTimeWait = false)
    (holds : TcpSpec.holdsSequence t.state = true) (ne : t.state ≠ .synSent) :
    TcpSpec.receiveSegment t c p iss ce = TcpSpec.receiveSynchronized t c p ce := by
  unfold TcpSpec.receiveSegment
  simp only [off, Bool.false_eq_true, and_false, ↓reduceIte]
  cases hs : t.state <;> simp_all [TcpSpec.holdsSequence]

/-- The reset reply, staged when there is one. -/
theorem reset_reply_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (room : fx.length + (TcpSpec.resetReply (segment W.view p)).length ≤ 24) :
    ∃ s', (do
        let o ← rules.reset_reply W.asRef p
        match o with
        | none => ok (false, s)
        | some reply => do
          let s1 ← rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s reply
          ok (false, s1)) = ok (false, s') ∧
      Mid W s' a t [] (fx ++ TcpSpec.resetReply (segment W.view p)) := by
  obtain ⟨o, ho, hov⟩ := reset_reply_spec W p exact
  rw [← hov] at room ⊢
  cases o with
  | none => exact ⟨s, by simp [ho], by simpa using mid⟩
  | some g =>
    obtain ⟨s1, h1, -, m1⟩ := emit_mid W mid g (by simp at room; omega)
      (reset_reply_built W p g ho)
    exact ⟨s1, by simp [ho, h1], by simpa [effect] using m1⟩

/-- `receive_segment` is `TcpSpec.receiveSegment` with the drawn ISS
(RFC 9293 sections 3.10.7.1 to 3.10.7.4). -/
theorem receive_segment_of (W : World B S)
    (synSent : ReceiveSynSentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (sync : ReceiveSynchronizedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (listenSyn : ListenSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveSegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ce mid ins few near clip fresh room
  have off : a.choice.reopenTimeWait = false := by rw [← mid.frame.choice]; rfl
  have hst := mid.body.tcb.state
  -- Every state but LISTEN.
  cases hs : s.tcb.state
  case Closed =>
    rw [hs] at hst
    have e : TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce =
        (t, TcpSpec.resetReply (segment W.view p), false) := by
      simp [TcpSpec.receiveSegment, ← hst, state, off, TcpSpec.quiet]
    rw [e] at room ⊢
    obtain ⟨s', h', m'⟩ := reset_reply_mid W mid p clip.2 room
    exact ⟨s', by simp only [rules.TcpConnection.receive_segment, hs]; exact h', m'⟩
  case Pending =>
    rw [hs] at hst
    have e : TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce =
        (t, [], false) := by
      simp [TcpSpec.receiveSegment, ← hst, state, off]
    rw [e]
    exact ⟨s, by simp only [rules.TcpConnection.receive_segment, hs], by simpa using mid⟩
  case SynSent =>
    rw [hs] at hst
    obtain ⟨s', h', m'⟩ := synSent s a n t fx p (drawnIss W t) ce mid ins (by omega) near
      (by rw [← hst]; rfl) clip fresh room
    exact ⟨s', by simp only [rules.TcpConnection.receive_segment, hs]; exact h', m'⟩
  case Listen =>
    rw [hs] at hst
    have lst : t.state = .listen := by rw [← hst]; rfl
    have base : TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce =
        (if (segment W.view p).rst then (t, [], false)
        else if (segment W.view p).ack.isSome then TcpSpec.quiet (t, TcpSpec.resetReply (segment W.view p))
        else if (segment W.view p).syn then
          TcpSpec.quiet (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) (drawnIss W t) true)
        else (t, [], false)) := by
      simp only [TcpSpec.receiveSegment, lst, off, Bool.false_eq_true, and_false, ↓reduceIte,
        reduceCtorEq]
      rfl
    have rust : rules.TcpConnection.receive_segment W.asRef W.asMut W.clone W.services s p ce = (do
        let b ← rules.has p.flags fictionet_proto_tcp.tcp.flags.RST
        if b then ok (false, s)
        else
          let b1 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.ACK
          if b1 then do
            let o ← rules.reset_reply W.asRef p
            match o with
            | none => ok (false, s)
            | some reply => do
              let s1 ← rules.TcpConnection.emit W.asRef W.asMut W.clone W.services s reply
              ok (false, s1)
          else
            let b2 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.SYN
            if b2 then do
              let (iss, s1) ← rules.TcpConnection.draw_iss W.asRef W.asMut W.clone W.services s
              let s2 ← rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services s1 p
              let s3 ← rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s2 iss true
              ok (false, s3)
            else ok (false, s)) := by
      simp only [rules.TcpConnection.receive_segment, hs]
      try rfl
    rw [base] at room ⊢
    rw [rust, has_rst, bind_ok]
    by_cases hr : p.flags.val.testBit 2 = true
    · have sr : (segment W.view p).rst = true := by rw [segment_rst]; exact hr
      simp only [hr, sr, ↓reduceIte]
      exact ⟨s, rfl, by simpa using mid⟩
    have sr : (segment W.view p).rst = false := by rw [segment_rst]; simpa using hr
    simp only [hr, sr, Bool.false_eq_true, ↓reduceIte, has_ack, bind_ok] at room ⊢
    by_cases ha : p.flags.val.testBit 4 = true
    · have sa : (segment W.view p).ack.isSome = true := by rw [segment_ack]; exact ha
      simp only [ha, sa, ↓reduceIte, TcpSpec.quiet] at room ⊢
      exact reset_reply_mid W mid p clip.2 room
    have sa : (segment W.view p).ack.isSome = false := by rw [segment_ack]; simpa using ha
    simp only [ha, sa, Bool.false_eq_true, ↓reduceIte, has_syn, bind_ok] at room ⊢
    by_cases hy : p.flags.val.testBit 1 = true
    · have sy : (segment W.view p).syn = true := by rw [segment_syn]; exact hy
      simp only [hy, sy, ↓reduceIte, TcpSpec.quiet] at room ⊢
      obtain ⟨iss, st', hd, hv, lo, hi, hst'⟩ := draw_iss_spec W s mid.body.tcb mid.frame.serves
      have mid1 := segment_mid_services mid st' hst'
      rw [← hv] at room ⊢
      obtain ⟨s2, s3, h2, h3, m3⟩ := listenSyn _ a n t fx p iss mid1 ins (by omega) lst clip sy
        lo hi room
      refine ⟨s3, ?_, m3⟩
      simp only [hd, bind_ok]
      show (do
        let s2 ← rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services { s with services := st' } p
        let s3 ← rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s2 iss true
        ok (false, s3)) = _
      simp [h2, h3]
    · have sy : (segment W.view p).syn = false := by rw [segment_syn]; simpa using hy
      simp only [hy, sy, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, by simpa using mid⟩
  all_goals
    have both := synchronized_states s.tcb.state (by rw [hs]; simp)
    rw [hs] at both
    rw [hs] at hst
    rw [hst] at both
    rw [receiveSegment_synchronized t a.choice _ _ ce off both.1 both.2] at room ⊢
    obtain ⟨s', h', m'⟩ := sync s a n t fx p ce mid ins (by omega) near both.1 both.2 clip fresh
      room
    exact ⟨s', by simp only [rules.TcpConnection.receive_segment, hs]; exact h', m'⟩

/-! ## `segment` -/

/-- `Inside` keeps across an edit of fields it does not read: the source
route. -/
theorem inside_route {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (r : Option (List Nat)) : Inside c n { t with sourceRoute := r } := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨i.keep i.wf (TcpSpec.Kept.refl t) (TcpSpec.Tcb.Frame.refl t) i.carried, S', Y, D,
    TcpSpec.SendReach.Side.of_view sd rfl⟩

/-- `Inside` keeps across a path update (`updatePath_inner`; the send
side's view does not read the path). The bound is the path word bound
required by the carried MTU facts. -/
theorem inside_path {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (mtu : Nat) (bound : mtu < 2 ^ 32) : Inside c n (TcpSpec.updatePath t mtu) := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨TcpSpec.updatePath_inner mtu i bound, S', Y, D, TcpSpec.SendReach.Side.of_view sd rfl⟩

/-- `Inside` keeps across the keep-alive reset an arrival makes. -/
theorem inside_keep {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (x : Nat) :
    Inside c n { t with lastReceived := x, keepProbes := 0, keepAt := none } := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨i.keep i.wf (TcpSpec.Kept.refl t) (TcpSpec.Tcb.Frame.refl t) i.carried, S', Y, D,
    TcpSpec.SendReach.Side.of_view sd rfl⟩

/-- RFC 9293 section 3.10.7: the arrival's own effects and TCB fit the
contract of `receive_segment` from `Inside` at `n`; the result is `Inside`
one cycle further. -/
theorem inside_receive {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (room : n < TcpSpec.innerSlack) (p : TcpSpec.Segment) (iss : Int) (ce : Bool)
    (cycle : 2 ^ 32 ≤ iss ∧ iss < 2 ^ 33) :
    Inside c (n + 1) (TcpSpec.receiveSegment t c p iss ce).1 := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  have sd' := TcpSpec.Side.widenY sd (le_max_left Y (p.data.length + TcpSpec.Scoreboard.optionCells p))
  exact ⟨TcpSpec.receiveSegment_inner p iss ce i room cycle, S', _, D,
    (TcpSpec.SendReach.receiveSegment_side t c p iss ce sd' (le_max_right _ _)).1⟩

/-- The drawn ISS lies in the engine's cycle. -/
theorem drawnIss_cycle (W : World B S) (t : TcpSpec.Tcb) :
    2 ^ 32 ≤ drawnIss W t ∧ drawnIss W t < 2 ^ 33 := by
  unfold drawnIss
  have := UInt32.toNat_lt (TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now))
  omega

/-- The source route an arrival leaves (`stepCore`'s `.segment`). -/
theorem route_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (o : Option types.Route) :
    Mid W { s with tcb := { s.tcb with source_route := o } } a
      { t with sourceRoute := o.map route } rel fx := by
  have k : Keeps t { t with sourceRoute := o.map route } := by constructor <;> rfl
  exact mid_tcb mid { mid.body.tcb with sourceRoute := rfl } k (SendShape.keep k rfl)

/-- RFC 9293 section 3.8.4 (`stepCore`'s `.segment`): an arrival restarts the
keep-alive count and clock. -/
theorem keep_reset_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {u : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a u rel fx)
    (v : Nat) (hv : u.now = v) :
    ∃ tc, control.Tcb.set_deadline
        { s.tcb with keep_probes := 0#u64, last_received := s.tcb.now } control.KEEP none = ok tc ∧
      Mid W { s with tcb := tc } a
        { u with lastReceived := v, keepProbes := 0, keepAt := none } rel fx := by
  have r := mid.body.tcb
  let x := { s.tcb with keep_probes := 0#u64, last_received := s.tcb.now }
  let t' := { u with lastReceived := v, keepProbes := 0, keepAt := none }
  obtain ⟨tt, htt, inv, rows⟩ := set_deadline_spec x r.table
    control.KEEP (by unfold control.KEEP; decide) none
  have other (k : Nat) (hn : k ≠ control.KEEP.val) :
      row { x with timers := tt } k = row s.tcb k := by
    simp only [row, rows, hn, ↓reduceIte, x]
  have r' : TcbRel { x with timers := tt } t' :=
    { r with
      table := inv
      keepProbes := rfl
      lastReceived := r.now.trans hv
      keep := by
        unfold storedRow row
        simp only [rows, ↓reduceIte, t', Option.map_none]
      pending := by
        rw [show row { x with timers := tt } control.PENDING.val = row s.tcb control.PENDING.val from
          other _ (by unfold control.PENDING control.KEEP; decide)]
        exact r.pending
      application := by
        rw [show row { x with timers := tt } control.APPLICATION.val =
            row s.tcb control.APPLICATION.val from
          other _ (by unfold control.APPLICATION control.KEEP; decide)]
        exact r.application
      timeWait := by
        rw [show row { x with timers := tt } control.TIME_WAIT.val =
            row s.tcb control.TIME_WAIT.val from
          other _ (by unfold control.TIME_WAIT control.KEEP; decide)]
        exact r.timeWait
      retransmit := by
        rw [show row { x with timers := tt } control.RETRANSMIT.val =
            row s.tcb control.RETRANSMIT.val from
          other _ (by unfold control.RETRANSMIT control.KEEP; decide)]
        exact r.retransmit
      ackDue := by
        rw [show row { x with timers := tt } control.ACK_DUE.val = row s.tcb control.ACK_DUE.val from
          other _ (by unfold control.ACK_DUE control.KEEP; decide)]
        exact r.ackDue
      probe := by
        rw [show row { x with timers := tt } control.PROBE.val = row s.tcb control.PROBE.val from
          other _ (by unfold control.PROBE control.KEEP; decide)]
        exact r.probe
      override := by
        rw [show row { x with timers := tt } control.OVERRIDE.val =
            row s.tcb control.OVERRIDE.val from
          other _ (by unfold control.OVERRIDE control.KEEP; decide)]
        exact r.override }
  have k : Keeps u t' := by constructor <;> rfl
  exact ⟨_, htt, mid_tcb mid r' k (SendShape.keep k rfl)⟩

/-- The end of an arrival: `hold_acks(more)`, the batch's hold or release
(`TcpSpec.holdAcks`). -/
theorem hold_finish (W : World B S)
    (hold : HoldAcksMoreContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {u : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a u [] fx)
    (ins : Inside a.choice n u) (refresh more : Bool)
    (defer : (TcpSpec.holdAcks more (u, fx, refresh)).1.deferredSegments.length ≤ DEFER.val) :
    ∃ s' fx', (do
        let s4 ← rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services s more
        ok (refresh, s4)) = ok ((TcpSpec.holdAcks more (u, fx, refresh)).2.2, s') ∧
      (TcpSpec.holdAcks more (u, fx, refresh)).2.1 =
        (if more then [] else TcpSpec.released u) ++ fx' ∧
      Mid W s' a (TcpSpec.holdAcks more (u, fx, refresh)).1
        (if more then [] else TcpSpec.released u) fx' := by
  cases more with
  | true =>
    obtain ⟨s', h', m'⟩ := hold s a n u fx refresh mid ins defer
    exact ⟨s', (TcpSpec.holdAcks true (u, fx, refresh)).2.1, by simp only [h', bind_ok]; rfl,
      by simp, by simpa using m'⟩
  | false =>
    obtain ⟨s', h', m', -⟩ := hold_release_mid W mid mid.releasing_zero ins.1.wf.2.2.1.1
    exact ⟨s', fx, by simp only [h', bind_ok]; rfl, by simp [TcpSpec.holdAcks_false],
      by simpa [TcpSpec.holdAcks_false] using m'⟩

/-- The engine's test for taking the arrival's return route. -/
def routeCond (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Arrival B) : Bool :=
  (decide ¬s.tcb.route_from_user = true &&
    (core.option.Option.is_some x.return_route ||
      decide (state s.tcb.state = state types.State.Listen)))

/-- The source route the engine keeps after an arrival. -/
def routeOf (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Arrival B) : Option types.Route :=
  if routeCond s x = true then x.return_route else s.tcb.source_route

/-- `stepCore`'s `.segment`: the TCB with the arrival's route
(RFC 9293 section 3.9.2.1, MUST-61). -/
def routed (t : TcpSpec.Tcb) (a : TcpSpec.Arrival) : TcpSpec.Tcb :=
  if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
    { t with sourceRoute := a.returnRoute } else t

/-- The return route grows no word. -/
theorem routed_grows (t : TcpSpec.Tcb) (a : TcpSpec.Arrival) : t.Grows 0 (routed t a) := by
  unfold routed
  split
  · exact TcpSpec.Tcb.Grows.of_same rfl (TcpSpec.Tcb.HeadLe.same (Or.inl rfl)) rfl
  · exact TcpSpec.Tcb.Grows.of_same rfl (TcpSpec.Tcb.HeadLe.same (Or.inl rfl)) rfl

/-- `stepCore`'s `.segment`: the window-scale log. -/
def scaleLog (a : TcpSpec.Arrival) : List TcpSpec.Effect :=
  if a.segment.windowScale.any (fun n => 14 < n) then
    [TcpSpec.Effect.scaleClamped (a.segment.windowScale.getD 0)] else []

theorem routeCond_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (x : types.Arrival B) :
    routeCond s x = (!t.routeFromUser &&
      ((arrival W.view x).returnRoute.isSome || t.state == .listen)) := by
  unfold routeCond
  rw [r.routeFromUser, r.state]
  have hr : core.option.Option.is_some x.return_route =
      (arrival W.view x).returnRoute.isSome := by
    show _ = (x.return_route.map route).isSome
    cases x.return_route <;> rfl
  rw [hr]
  cases t.routeFromUser <;> cases (arrival W.view x).returnRoute.isSome <;>
    cases t.state <;> rfl

/-- An arrival with a valid envelope, as `arrivalHold` builds it. -/
theorem arrivalHold_valid (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (a : TcpSpec.Arrival) (iss : Int)
    (hv : TcpSpec.validEnvelope a = true) :
    TcpSpec.arrivalHold t c a iss =
      ({ (TcpSpec.receiveSegment (TcpSpec.updatePath (routed t a) (routed t a).pathMtu) c a.segment
            iss a.ce).1 with lastReceived := t.now, keepProbes := 0, keepAt := none },
        scaleLog a ++ (TcpSpec.receiveSegment (TcpSpec.updatePath (routed t a) (routed t a).pathMtu)
          c a.segment iss a.ce).2.1,
        (TcpSpec.receiveSegment (TcpSpec.updatePath (routed t a) (routed t a).pathMtu) c a.segment
          iss a.ce).2.2) := by
  unfold TcpSpec.arrivalHold
  simp only [hv, ↓reduceIte]
  rfl

/-- The scale notice `segment` stages (RFC 7323 section 2.3). -/
def scaleStep (W : World B S) (s1 : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (o1 : Option U8) : Result (TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :=
  match o1 with
  | none => ok s1
  | some shift =>
    if shift > 14#u8 then
      rules.TcpConnection.tell W.asRef W.asMut W.clone W.services s1 (types.Notice.ScaleClamped shift)
    else ok s1

/-- The end of `segment`: the keep-alive reset, then the batch. -/
def segTail (W : World B S) (x : types.Arrival B)
    (rs : Bool × TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    Result (Bool × TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) := do
  let tc ← control.Tcb.set_deadline
    { rs.2.tcb with keep_probes := 0#u64, last_received := rs.2.tcb.now } control.KEEP none
  let s4 ← rules.TcpConnection.hold_acks W.asRef W.asMut W.clone W.services { rs.2 with tcb := tc } x.more
  ok (rs.1, s4)

/-- `segment` past its quiet and envelope tests. -/
theorem segment_valid_eq (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (x : types.Arrival B)
    (hq : rules.TcpConnection.quiet W.asRef W.asMut W.clone W.services s = ok false)
    (hv : TcpSpec.validEnvelope (arrival W.view x) = true) :
    rules.TcpConnection.segment W.asRef W.asMut W.clone W.services s x = (do
      let s1 ← rules.TcpConnection.update_path W.asRef W.asMut W.clone W.services
        { s with tcb := { s.tcb with source_route := routeOf s x } } s.tcb.path_mtu
      let o1 ← rules.syn_scale x.segment
      let s2 ← scaleStep W s1 o1
      let rs ← rules.TcpConnection.receive_segment W.asRef W.asMut W.clone W.services s2 x.segment x.ce
      segTail W x rs) := by
  simp only [rules.TcpConnection.segment, hq, valid_envelope_spec W x, hv, bind_ok, Bool.false_eq_true,
    ↓reduceIte, state_eq_spec]
  unfold routeOf routeCond
  split <;> simp_all <;> rfl

/-- The scale log: `syn_scale` and a notice past shift 14. -/
theorem scale_mid (W : World B S)
    (scale : SynScaleContract W)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (x : types.Arrival B) :
    ∃ o1 s2, rules.syn_scale x.segment = ok o1 ∧
      scaleStep W s o1 = ok s2 ∧
      Mid W s2 a t [] (scaleLog (arrival W.view x)) := by
  obtain ⟨o1, ho, hov⟩ := scale x.segment
  refine ⟨o1, ?_⟩
  cases o1 with
  | none =>
    have hw : (segment W.view x.segment).windowScale = none := by rw [← hov]; rfl
    exact ⟨s, ho, rfl, by simpa [scaleLog, arrival, hw] using mid⟩
  | some shift =>
    have hw : (segment W.view x.segment).windowScale = some shift.val := by rw [← hov]; rfl
    by_cases hs : shift > 14#u8
    · have hs' : 14 < shift.val := hs
      obtain ⟨s2, h2, -, m2⟩ := tell_mid W mid (types.Notice.ScaleClamped shift) (by simp)
      exact ⟨s2, ho, by simp only [scaleStep, hs, ↓reduceIte]; exact h2,
        by simpa [scaleLog, arrival, hw, hs', notice] using m2⟩
    · have hs' : ¬ 14 < shift.val := hs
      exact ⟨s, ho, by simp only [scaleStep, hs, ↓reduceIte], by simpa [scaleLog, arrival, hw, hs'] using mid⟩

/-- `segment` is the guarded core of `.segment` with the drawn ISS (RFC 9293
section 3.10.7): quiet time, the envelope, the route, the path, the scale
log, the arrival in its state, the keep-alive reset, then the batch's hold
or release. -/
theorem segment_of (W : World B S)
    (scale : SynScaleContract W)
    (recv : ReceiveSegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (hold : HoldAcksMoreContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    SegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t x mid ins few near clip fresh defer
  have r := mid.body.tcb
  have hq := quiet_spec W s r mid.body.clock
  by_cases hb : t.quietUntil.any (fun d => decide (t.now < d)) = true
  · have hg : TcpSpec.guardedCore t a.choice (.segment (arrival W.view x) (drawnIss W t)) =
        (t, [], false) := by
      simp [TcpSpec.guardedCore, TcpSpec.quietBlocked, hb]
    have hr : TcpSpec.guardedRelease t a.choice (.segment (arrival W.view x) (drawnIss W t)) =
        [] := by
      simp [TcpSpec.guardedRelease, TcpSpec.quietBlocked, hb]
    rw [hg, hr]
    exact ⟨s, [], by simp [rules.TcpConnection.segment, hq, hb], rfl, mid⟩
  have hb' : t.quietUntil.any (fun d => decide (t.now < d)) = false := by simpa using hb
  have hq' : rules.TcpConnection.quiet W.asRef W.asMut W.clone W.services s = ok false := by rw [hq, hb']
  have hg : TcpSpec.guardedCore t a.choice (.segment (arrival W.view x) (drawnIss W t)) =
      TcpSpec.holdAcks x.more
        (TcpSpec.arrivalHold t a.choice (arrival W.view x) (drawnIss W t)) := by
    rw [show x.more = (arrival W.view x).more from rfl, ← TcpSpec.stepCore_segment]
    simp [TcpSpec.guardedCore, TcpSpec.quietBlocked, hb']
  have hr : TcpSpec.guardedRelease t a.choice (.segment (arrival W.view x) (drawnIss W t)) =
      (if x.more then [] else
        TcpSpec.released (TcpSpec.arrivalHold t a.choice (arrival W.view x) (drawnIss W t)).1) := by
    simp only [TcpSpec.guardedRelease, TcpSpec.quietBlocked, hb', Bool.false_eq_true, ↓reduceIte,
      TcpSpec.releasedBy]
    rfl
  rw [hg] at defer
  rw [hg, hr]
  by_cases hv : TcpSpec.validEnvelope (arrival W.view x) = true
  swap
  · have hah : TcpSpec.arrivalHold t a.choice (arrival W.view x) (drawnIss W t) = (t, [], false) := by
      simp [TcpSpec.arrivalHold, hv]
    rw [hah] at defer ⊢
    obtain ⟨s', fx', h', e', m'⟩ := hold_finish W hold mid ins false x.more defer
    refine ⟨s', fx', ?_, e', m'⟩
    have hv' : TcpSpec.validEnvelope (arrival W.view x) = false := by simpa using hv
    simp only [rules.TcpConnection.segment, hq', valid_envelope_spec W x, hv', bind_ok, Bool.false_eq_true,
      ↓reduceIte]
    exact h'
  -- The route.
  have hcond := routeCond_spec W r x
  have mid1 : Mid W { s with tcb := { s.tcb with source_route := routeOf s x } } a
      (routed t (arrival W.view x)) [] [] := by
    unfold routeOf routed
    rw [hcond]
    cases hc : (!t.routeFromUser && ((arrival W.view x).returnRoute.isSome || t.state == .listen))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have m := route_mid W mid s.tcb.source_route
      rw [r.sourceRoute] at m
      exact m
    · simp only [↓reduceIte]
      exact route_mid W mid x.return_route
  have ins1 : Inside a.choice n (routed t (arrival W.view x)) := by
    unfold routed
    split
    · exact inside_route ins _
    · exact ins
  have mtu1 : (routed t (arrival W.view x)).pathMtu = t.pathMtu := by
    unfold routed; split <;> rfl
  have now1 : (routed t (arrival W.view x)).now = t.now := by
    unfold routed; split <;> rfl
  -- The path.
  obtain ⟨s1, h1, m1⟩ := update_path_mid W mid1 s.tcb.path_mtu
  have hm : s.tcb.path_mtu.val = (routed t (arrival W.view x)).pathMtu := by rw [mtu1]; exact r.pathMtu
  rw [hm] at m1
  have ins2 := inside_path ins1 (routed t (arrival W.view x)).pathMtu ins1.1.more.2.1
  -- The scale log.
  obtain ⟨o1, s2, ho1, h2, m2⟩ := scale_mid W scale m1 x
  -- The arrival in its state.
  have hiss : drawnIss W (TcpSpec.updatePath (routed t (arrival W.view x))
      (routed t (arrival W.view x)).pathMtu) = drawnIss W t := by
    unfold drawnIss
    rw [show (TcpSpec.updatePath (routed t (arrival W.view x))
      (routed t (arrival W.view x)).pathMtu).now = (routed t (arrival W.view x)).now from rfl, now1]
  have room : (scaleLog (arrival W.view x)).length +
      (TcpSpec.receiveSegment (TcpSpec.updatePath (routed t (arrival W.view x))
        (routed t (arrival W.view x)).pathMtu) a.choice (segment W.view x.segment)
        (drawnIss W (TcpSpec.updatePath (routed t (arrival W.view x))
          (routed t (arrival W.view x)).pathMtu)) x.ce).2.1.length ≤ 24 := by
    have h11 := (TcpSpec.receiveSegment_fx (TcpSpec.updatePath (routed t (arrival W.view x))
        (routed t (arrival W.view x)).pathMtu) a.choice (segment W.view x.segment)
        (drawnIss W (TcpSpec.updatePath (routed t (arrival W.view x))
          (routed t (arrival W.view x)).pathMtu)) x.ce).length
    have h1' : (scaleLog (arrival W.view x)).length ≤ 1 := by unfold scaleLog; split <;> simp
    omega
  obtain ⟨s3, h3, m3⟩ := recv s2 a n _ _ x.segment x.ce m2 ins2 few
    (((routed_grows t (arrival W.view x)).then
      (TcpSpec.updatePath_grows _ (routed t (arrival W.view x)).pathMtu)).near near) clip
    (by unfold routed TcpSpec.updatePath; split <;> exact fresh) room
  rw [hiss] at h3 m3
  -- The keep-alive reset.
  have hnow : (TcpSpec.receiveSegment (TcpSpec.updatePath (routed t (arrival W.view x))
      (routed t (arrival W.view x)).pathMtu) a.choice (segment W.view x.segment) (drawnIss W t)
      x.ce).1.now = t.now := by
    rw [(TcpSpec.InnerFrame.receiveSegment_frame _ _ _ _ _).1]
    exact now1
  obtain ⟨tc, htc, m4⟩ := keep_reset_mid W m3 t.now hnow
  have ins4 := inside_keep (inside_receive ins2 (by omega) (segment W.view x.segment)
    (drawnIss W t) x.ce (drawnIss_cycle W t)) t.now
  -- The batch.
  rw [arrivalHold_valid _ _ _ _ hv] at defer ⊢
  obtain ⟨s', fx', h', e', m'⟩ := hold_finish W hold m4 ins4 _ x.more defer
  refine ⟨s', fx', ?_, e', m'⟩
  rw [segment_valid_eq W s x hq' hv]
  simp only [h1, ho1, h2, h3, bind_ok, segTail, htc]
  exact h'

/-! ## `below_core` -/

/-- RFC 9293 section 3.4.1: the drawn ISS is the source's number on the
wire. -/
theorem drawnIss_fresh (W : World B S) (t : TcpSpec.Tcb) :
    TcpSpec.wireSeq (drawnIss W t) = TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now) := by
  apply UInt32.toNat_inj.mp
  rw [TcpSpec.wireSeq_toNat (drawnIss W t)]
  unfold drawnIss
  have hk := UInt32.toNat_lt (TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now))
  generalize (TcpSpec.wireSeq ((W.source.forPair W.pair).at t.now)).toNat = k at hk ⊢
  omega

/-- An input from IP whose core quiet time never blocks. -/
theorem below_unblocked (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (x : types.Below B) (ev : TcpSpec.Event)
    (blk : TcpSpec.blockable ev = false)
    (core : ∃ s', rules.TcpConnection.below_core W.asRef W.asMut W.clone W.services s x =
        ok ((TcpSpec.stepCore t a.choice ev).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t a.choice ev).1 (TcpSpec.releasedBy t a.choice ev)
        (TcpSpec.stepCore t a.choice ev).2.1)
    (hr : TcpSpec.releasedBy t a.choice ev = []) :
    ∃ s' fx, rules.TcpConnection.below_core W.asRef W.asMut W.clone W.services s x =
        ok ((TcpSpec.guardedCore t a.choice ev).2.2, s') ∧
      (TcpSpec.guardedCore t a.choice ev).2.1 = TcpSpec.guardedRelease t a.choice ev ++ fx ∧
      Mid W s' a (TcpSpec.guardedCore t a.choice ev).1 (TcpSpec.guardedRelease t a.choice ev) fx := by
  obtain ⟨s', h', m'⟩ := core
  rw [TcpSpec.guardedCore_of_unblockable t a.choice blk,
    TcpSpec.guardedRelease_of_unblockable t a.choice blk, hr]
  rw [hr] at m'
  exact ⟨s', _, h', by simp, m'⟩

/-- `below_core`: what IP gives, each input against its event with the
drawn ISS (RFC 9293 sections 3.9.2 and 3.10.7). A segment is clipped first
(`payload_normalize_spec`), which keeps its view. -/
theorem below_core_all (W : World B S)
    (seg : SegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (probe : ProbePathContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Below B) :
    BelowCore W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER x := by
  intro s a t mid quiet ready inner near defer
  have ins : Inside a.choice 2 t := ⟨inner, ready.side⟩
  have rcv : t.rcvNext + 2 ^ 32 < 2 ^ 63 := by
    have w := inner.within.2
    rw [TcpSpec.horizon_margin] at w
    push_cast at w
    omega
  have fresh : ∀ y : TcpSpec.Below, (y.event (drawnIss W t)).freshIss
      (W.source.forPair a.engine.pair) t.now := by
    intro y
    cases y <;> simp only [TcpSpec.Below.event, TcpSpec.Event.freshIss]
    rw [mid.frame.pair]
    exact drawnIss_fresh W t
  have cycle : ∀ y : TcpSpec.Below, (y.event (drawnIss W t)).IssInCycle := by
    intro y
    cases y <;> simp only [TcpSpec.Below.event, TcpSpec.Event.IssInCycle]
    exact drawnIss_cycle W t
  refine ⟨drawnIss W t, fresh _, cycle _, ?_⟩
  cases x with
  | Segment arr =>
    obtain ⟨p', hp, he, f1, l1⟩ := payload_normalize_spec W arr.segment.payload
    have hseg : segment W.view { arr.segment with payload := p' } = segment W.view arr.segment := by
      unfold segment
      rw [he]
    have harr : arrival W.view { arr with segment := { arr.segment with payload := p' } } =
        arrival W.view arr := by
      unfold arrival
      rw [hseg]
    have clip' : Clipped W.view { arr.segment with payload := p' } := ⟨f1, l1⟩
    have defer' := defer (drawnIss W t)
    rw [mid.frame.ipCapacity] at defer'
    obtain ⟨s', fx, h', e', m'⟩ := seg s a 2 t { arr with segment := { arr.segment with payload := p' } }
      mid ins (by decide) near clip' ready.stale (by
        rw [harr]
        exact defer'.trans mid.frame.deferFits)
    rw [harr] at h' e' m'
    refine ⟨s', fx, ?_, e', m'⟩
    simp only [rules.TcpConnection.below_core, hp, bind_ok]
    exact h'
  | Icmp e =>
    exact below_unblocked W _ _ rfl (icmp_core W a.choice mid rcv e) rfl
  | PathMtu m =>
    exact below_unblocked W _ _ rfl (path_mtu_core W a.choice mid m) rfl
  | ProbePath m =>
    let i : U64 := UScalar.cast .U64 m
    have iv : i.val = m.val := by
      simp only [i, UScalar.cast_val_eq, UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by have := m.hBounds; simp only [UScalarTy.numBits] at this; omega)
    obtain ⟨s', h', m'⟩ := probe s a 2 t i mid ins (by decide) near
      (by rw [iv]; have := m.hBounds; simpa [UScalarTy.numBits] using this)
    rw [iv] at m'
    have hf : (TcpSpec.stepCore t a.choice (.probePath m.val)).2.2 = false := by
      simp only [TcpSpec.stepCore]
      split_ifs <;> rfl
    refine below_unblocked W (.ProbePath m) (.probePath m.val) rfl ⟨s', ?_, ?_⟩ rfl
    · simp only [rules.TcpConnection.below_core, lift, bind_ok]
      rw [show (UScalar.cast .U64 m : U64) = i from rfl, h', hf]
      simp only [bind_ok]
    · exact m'
  | IllegalOptions =>
    exact below_unblocked W _ _ rfl (illegal_options_core W a.choice mid.frame.choice mid) rfl

/-! ## SYN-SENT: the engine's edits between two callees -/

/-- RFC 9293 section 3.10.7.3: a SYN without an ACK in SYN-SENT moves to
SYN-RECEIVED, as an active open. -/
theorem syn_received_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {u : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a u rel fx)
    (sent : u.state = .synSent) :
    Mid W { s with tcb := { s.tcb with state := .SynReceived, passive := false } } a
      { u with state := .synReceived, passive := false } rel fx := by
  have r := mid.body.tcb
  have k : Keeps u { u with state := .synReceived, passive := false } := by constructor <;> rfl
  exact mid_tcb mid
    { r with
      state := rfl
      passive := rfl
      rtt := r.rtt.leave }
    k (SendShape.keep k (by rw [sent]; rfl))

/-- RFC 9293 section 3.10.7.3: an acceptable SYN,ACK in SYN-SENT. SND.UNA
and SND.WL2 move to the ACK, the queue drops what it covers (all of it:
SND.NXT is SND.UNA + 1 and the ACK reaches it), and the state is
ESTABLISHED, or FIN-WAIT-1 with a CLOSE queued. The queue's entries carry
no text (`nodata`), so the retained text stays. -/
theorem handshake_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {v : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a v [] fx)
    (sent : v.state = .synSent)
    (chain : TcpSpec.SendReach.Chain v.sndUna v.sndNext v.outstanding) (hhi : v.sndNext < 2 ^ 64)
    (sacks : v.peerSacks = []) (nodata : v.outstanding.flatMap (·.data) = [])
    (ack : U64) (lo : v.sndUna < ack.val) (ha : (ack.val : Int) = v.sndNext) :
    ∃ sr, send.SentRing.acknowledge s.sent ack = ok sr ∧
      Mid W
        { s with
          tcb :=
            { s.tcb with
              snd_una := ack
              snd_wl2 := ack
              state := (if s.tcb.close_queued then .FinWaitOne else .Established) }
          sent := sr }
        a
        { v with
          state := (if v.closeQueued then .finWaitOne else .established)
          sndUna := ack.val
          sndWl2 := ack.val
          outstanding :=
            v.outstanding.filter (fun x => decide ((ack.val : Int) < x.start + x.length)) }
        [] fx := by
  have b := mid.body
  have r := b.tcb
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b.send
  obtain ⟨q', hq', sv'⟩ := sent_acknowledge_spec s.sent base text v.outstanding (liveStamps v) sv
    chain hhi ack
  have stops := TcpSpec.SendReach.chain_stop _ _ _ chain
  have empty : v.outstanding.filter (fun x => decide ((ack.val : Int) < x.start + x.length)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := stops x hx
    simp only [decide_eq_true_eq]
    omega
  have hcut : TcpSpec.SendReach.cut (ack.val : Int) v.outstanding = [] := by
    unfold TcpSpec.SendReach.cut
    rw [empty]
    rfl
  rw [hcut] at sv'
  have hlive : (liveStamps v).filter (fun h => decide ((ack.val : Int) < h.2.2)) =
      v.tsHistory.filter (fun h => decide ((ack.val : Int) < h.2.2)) := by
    unfold liveStamps
    rw [List.filter_filter]
    apply List.filter_congr
    intro h _
    by_cases h1 : (ack.val : Int) < h.2.2
    · simp [h1, show v.sndUna < h.2.2 by omega]
    · simp [h1]
  rw [hlive] at sv'
  have hst : state (if s.tcb.close_queued then types.State.FinWaitOne else .Established) =
      (if v.closeQueued then TcpSpec.State.finWaitOne else .established) := by
    rw [r.closeQueued]
    cases v.closeQueued <;> rfl
  have holds : TcpSpec.holdsSequence v.state = true := by rw [sent]; rfl
  have bd := b.board
  refine ⟨q', hq', ?_⟩
  refine { mid with
    body := { b with tcb := ?_, send := ?_, board := ?_, window := { b.window with } }
    outlets := { mid.outlets with }
    frame := { mid.frame with } }
  · exact { r with sndUna := rfl, sndWl2 := rfl, state := hst, rtt := r.rtt.leave }
  · refine ⟨base, text, rv, ?_, hu, hu2, ?_, ?_⟩
    · rw [empty]
      exact sv'
    · rw [htext, nodata, empty]
      rfl
    · refine ⟨fun _ => shape.cursor holds, ?_, shape.fin, fun h => ?_⟩
      · rw [empty]
        trivial
      · cases hc : v.closeQueued <;> simp [hc, TcpSpec.holdsSequence] at h
  · refine ⟨bd.words, by simp only; omega, by simp only; omega, ?_, ?_, bd.count⟩
    · intro p h1 h2
      simp only at h1 h2
      omega
    · intro i hi hb
      obtain ⟨p, p1, p2, p3⟩ := bd.clear i hi hb
      have hm := (bd.marked p p1 p2).mp (by unfold boardBit; rw [p3]; exact hb)
      obtain ⟨x, hx, -⟩ := hm
      unfold TcpSpec.currentBoard at hx
      rw [sacks] at hx
      simp at hx

/-! ## SYN-SENT: the spec TCBs between two callees

`receive_syn_sent` (RFC 9293 section 3.10.7.3) edits the TCB by hand
between its callees. The lemmas below give each callee the `Inside` its
contract asks, at the event's own slack: in SYN-SENT RCV.NXT is zero
(`Tcb.PhaseWf`), so the peer's ISS plus one stays far below the margin, and
SND.NXT does not move. -/

/-- In SYN-SENT the peer's FIN has not been taken. -/
theorem synSent_peerFin {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb}
    (i : TcpSpec.Inner c n t) (sent : t.state = .synSent) : t.peerFin = false :=
  i.carried.1.noFin (by rw [sent]; rfl)

/-- In SYN-SENT no received octet is counted (RCV.NXT is zero). -/
theorem synSent_unacked {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb}
    (i : TcpSpec.Inner c n t) (sent : t.state = .synSent) : t.unackedBytes = 0 := by
  have h1 := i.carried.2.1.1
  have h2 := i.wf.2.2.2.2 sent
  omega

/-- Up to six cycles past the margin, SND.UNA is below `2^63`. -/
theorem synSent_una_high {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb}
    (i : TcpSpec.Inner c n t) : t.sndUna < 2 ^ 63 := by
  have ord : t.sndUna ≤ t.sndNext := i.wf.2.1.1
  have w := i.within.1
  rw [TcpSpec.horizon_margin] at w
  have few := i.few
  unfold TcpSpec.innerSlack at few
  have spread : (n : Int) * 2 ^ 32 ≤ 6 * 2 ^ 32 :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by norm_num)
  omega

/-- A TCB with the same SND.NXT and RCV.NXT at most `2^32` is as far
inside the margin. -/
theorem synSent_within {n : Nat} {t u : TcpSpec.Tcb} (w : t.Within n)
    (snd : u.sndNext = t.sndNext) (rcv : u.rcvNext ≤ 2 ^ 32) : u.Within n := by
  unfold TcpSpec.Tcb.Within at w ⊢
  rw [TcpSpec.horizon_margin] at w ⊢
  have : (0 : Int) ≤ (n : Int) * 2 ^ 32 := by positivity
  rw [snd]
  exact ⟨w.1, by omega⟩

/-- The peer's ISS plus one. -/
theorem seq_succ_le (P : TcpSpec.Segment) : ((P.seq.toNat : Int) + 1) ≤ 2 ^ 32 := by
  have := UInt32.toNat_lt P.seq
  omega

/-- A segment's window field is at most the largest window. -/
theorem segment_window_le (P : TcpSpec.Segment) : P.window ≤ TcpSpec.largestWindow := by
  have h1 := UInt16.toNat_lt P.header.window
  have h2 : TcpSpec.largestWindow = 65535 * 2 ^ 14 := by norm_num [TcpSpec.largestWindow]
  rw [h2]
  show P.header.window.toNat ≤ _
  omega

/-- The send side after a SYN is taken in SYN-SENT: the SYN retained. -/
theorem synTaken_side {S Y D : Nat} (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (P : TcpSpec.Segment)
    (h : TcpSpec.SendReach.Side S Y D t) :
    TcpSpec.SendReach.Side S (max Y (P.data.length + TcpSpec.Scoreboard.optionCells P)) D
      (synTaken t c P) :=
  TcpSpec.SendReach.retained_side t (synTaken t c P) P (TcpSpec.Side.widenY h (le_max_left _ _))
    (le_max_right _ _) rfl

/-- RFC 9293 section 3.10.7.3: the TCB a SYN without an ACK leaves in
SYN-SENT, before the SYN,ACK is retransmitted. -/
theorem inside_synReceived {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (sent : t.state = .synSent) (P : TcpSpec.Segment) :
    Inside c n { synTaken t c P with state := .synReceived, passive := false } := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  have pf := synSent_peerFin i sent
  have zero := synSent_unacked i sent
  have holds : TcpSpec.holdsSequence t.state = true := by rw [sent]; rfl
  have window := TcpSpec.synSentSyn_window t c P i.wf sent .synReceived (by simp)
  refine ⟨⟨⟨i.wf.1, i.wf.2.1, window.1, window.2⟩, fun d hd => i.allowed d hd,
    by show (0 : Int) ≤ (P.seq.toNat : Int) + 1; omega, i.capacity, segment_window_le P,
    synSent_within i.within rfl (seq_succ_le P), i.few, i.clock,
    ⟨fun hf => absurd (show t.peerFin = true from hf) (by rw [pf]; decide),
      ⟨by show ((t.unackedBytes : Nat) : Int) ≤ (P.seq.toNat : Int) + 1; omega, fun _ => zero⟩,
      i.carried.2.2.1, i.segments, fun _ => i.iss holds, i.sack, i.deferredMore,
      TcpSpec.negotiate_scaleWord t c P, fun _ => i.synText (Or.inl sent),
      fun e => absurd (show TcpSpec.State.synReceived = .pending from e) (by decide),
      i.carried.more.2.1, i.carried.more.2.2,
      ⟨⟨TcpSpec.SendShort.negotiate_mss t c P, i.sendFacts.1.2.1,
        fun _ => i.sendFacts.1.2.2 (Or.inl holds)⟩,
        i.sendFacts.2.1, TcpSpec.negotiate_allowanceWord t c P i.sendFacts.allowance,
        i.sendFacts.sentOrder, fun _ x hx => i.sendFacts.upQueued (by rw [sent]; rfl) x hx⟩⟩⟩, S',
    max Y (P.data.length + TcpSpec.Scoreboard.optionCells P), D, ?_⟩
  exact TcpSpec.SendReach.samestate_side (synTaken t c P)
    { synTaken t c P with state := .synReceived, passive := false } (synTaken_side t c P sd)
    (by show TcpSpec.holdsSequence .synReceived = TcpSpec.holdsSequence t.state; rw [sent]; rfl)
    (fun e => absurd (show TcpSpec.State.synReceived = .synSent from e) (by decide))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- RFC 9293 section 3.10.7.3: the TCB an acceptable SYN,ACK in SYN-SENT
hands `finish_handshake`, as `TcpSpec.receiveSegment` builds it: the SYN
taken, the timestamp sample, the state, SND.UNA and SND.WL2 at the ACK, the
SYN no longer retained, the queue without what the ACK covers. -/
def handshakeTcb (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (P : TcpSpec.Segment) (a : Int) :
    TcpSpec.Tcb :=
  { TcpSpec.takeTimestampSample (synTaken t c P) P a with
    state := if (synTaken t c P).closeQueued then .finWaitOne else .established,
    sndUna := a, sndWl2 := a, retainedSyn := none,
    outstanding := (synTaken t c P).outstanding.filter (fun s => decide (a < s.start + s.length)) }

/-- An opened state is not a handshake state. -/
theorem estab_not_syn (b : Bool) :
    ¬ ((if b = true then TcpSpec.State.finWaitOne else .established) = .synSent ∨
      (if b = true then TcpSpec.State.finWaitOne else .established) = .synReceived) := by
  cases b <;> decide

/-- An opened state is not PENDING. -/
theorem estab_not_pending (b : Bool) :
    ¬ (if b = true then TcpSpec.State.finWaitOne else .established) = .pending := by
  cases b <;> decide

/-- An opened state is past the five before ESTABLISHED. -/
theorem estab_past (b : Bool) :
    TcpSpec.beforeEstablished (if b = true then TcpSpec.State.finWaitOne else .established) =
      false := by
  cases b <;> rfl

/-- `handshakeTcb` is `Inside` at the event's own slack. -/
theorem inside_handshake {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (sent : t.state = .synSent) (P : TcpSpec.Segment) (a : Int) (lo : t.sndUna < a)
    (hi : a ≤ t.sndNext) : Inside c n (handshakeTcb t c P a) := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  have pf := synSent_peerFin i sent
  have zero := synSent_unacked i sent
  have holds : TcpSpec.holdsSequence t.state = true := by rw [sent]; rfl
  have isb := i.iss holds
  unfold handshakeTcb
  obtain ⟨rtt, timing, hs⟩ := TcpSpec.takeTimestampSample_shape (synTaken t c P) P a
  rw [hs]
  have wf : ({ { synTaken t c P with rtt, timing } with
      state := if (synTaken t c P).closeQueued then .finWaitOne else .established,
      sndUna := a, sndWl2 := a, retainedSyn := none,
      outstanding := (synTaken t c P).outstanding.filter
        (fun s => decide (a < s.start + s.length)) } : TcpSpec.Tcb).Wf := by
    have window := TcpSpec.synSentSyn_window t c P i.wf sent
      (if t.closeQueued then .finWaitOne else .established) (by split <;> simp)
    obtain ⟨⟨cap, len⟩, ⟨una, ends, live⟩, _, _⟩ := i.wf
    refine ⟨⟨cap, ?_⟩, ⟨?_, fun x mem => ?_, fun ne => ?_⟩, window.1, window.2⟩
    · dsimp only [synTaken, TcpSpec.negotiate]
      exact le_trans (List.length_filter_le _ _) len
    · dsimp only [synTaken, TcpSpec.negotiate]
      omega
    · dsimp only [synTaken, TcpSpec.negotiate] at mem ⊢
      exact ends x (List.mem_of_mem_filter mem)
    · dsimp only [synTaken, TcpSpec.negotiate] at ne ⊢
      obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ ne
      have inside := (List.mem_filter.mp mem).2
      simp only [decide_eq_true_eq] at inside
      have := ends x (List.mem_of_mem_filter mem)
      omega
  refine ⟨⟨wf, fun d hd => i.allowed d hd,
    by show (0 : Int) ≤ (P.seq.toNat : Int) + 1; omega, i.capacity, segment_window_le P,
    synSent_within i.within rfl (seq_succ_le P), i.few, i.clock,
    ⟨fun hf => absurd (show t.peerFin = true from hf) (by rw [pf]; decide),
      ⟨by show ((t.unackedBytes : Nat) : Int) ≤ (P.seq.toNat : Int) + 1; omega, fun _ => zero⟩,
      i.carried.2.2.1, i.segments,
      fun _ => ⟨isb.1, by show t.iss ≤ a; have := isb.2; omega⟩, i.sack, i.deferredMore,
      TcpSpec.negotiate_scaleWord t c P, fun e => (estab_not_syn _ e).elim, fun e => (estab_not_pending _ e).elim,
      i.carried.more.2.1, fun s hs => i.carried.more.2.2 s (List.mem_of_mem_filter hs),
      ⟨⟨TcpSpec.SendShort.negotiate_mss t c P,
        ⟨fun s hs => i.sendFacts.1.2.1.1 s (List.mem_of_mem_filter hs), i.sendFacts.1.2.1.2⟩,
        fun _ => i.sendFacts.1.2.2 (Or.inl holds)⟩,
        i.sendFacts.2.1, TcpSpec.negotiate_allowanceWord t c P i.sendFacts.allowance,
        ⟨i.sendFacts.sentOrder.1.filter _,
          fun s hs => i.sendFacts.sentOrder.2 s (List.mem_of_mem_filter hs)⟩,
        TcpSpec.Tcb.UpQueued.of_past (estab_past _)⟩⟩⟩,
    S', max Y (P.data.length + TcpSpec.Scoreboard.optionCells P), D, ?_⟩
  exact TcpSpec.SendReach.established_side (synTaken t c P) _ a (synTaken_side t c P sd) sent lo hi
    (by show (if (synTaken t c P).closeQueued then TcpSpec.State.finWaitOne else .established) =
        .established ∨ _; split <;> simp)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `takeSample` reads no retained SYN. -/
theorem takeSample_clear (u : TcpSpec.Tcb) (a : Int) :
    TcpSpec.takeSample { u with retainedSyn := none } a =
      { TcpSpec.takeSample u a with retainedSyn := none } := by
  unfold TcpSpec.takeSample
  dsimp only
  split
  · split_ifs <;> rfl
  · simp only [*]

/-- `takeTimestampSample` reads no retained SYN. -/
theorem takeTimestampSample_clear (u : TcpSpec.Tcb) (P : TcpSpec.Segment) (a : Int) :
    TcpSpec.takeTimestampSample { u with retainedSyn := none } P a =
      { TcpSpec.takeTimestampSample u P a with retainedSyn := none } := by
  unfold TcpSpec.takeTimestampSample
  dsimp only
  by_cases h1 : a ≤ u.sndUna
  · simp only [h1, ↓reduceIte]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (!u.timestampsActive) = true
  · rw [ite_eq_left h2, ite_eq_left h2]
    exact takeSample_clear u a
  rw [ite_eq_right h2, ite_eq_right h2]
  cases h3 : P.timestamps with
  | none => exact takeSample_clear u a
  | some ts =>
    dsimp only
    cases h4 : List.find? (fun h => h.1 == ts.2 && decide (h.2.1 < u.now)) u.tsHistory with
    | none => exact takeSample_clear u a
    | some x => rfl

/-- The fields `handshake_mid` reads are the ones `takeTimestampSample`
keeps. -/
theorem sample_fields (u : TcpSpec.Tcb) (P : TcpSpec.Segment) (a : Int) :
    (TcpSpec.takeTimestampSample u P a).state = u.state ∧
      (TcpSpec.takeTimestampSample u P a).sndUna = u.sndUna ∧
      (TcpSpec.takeTimestampSample u P a).sndNext = u.sndNext ∧
      (TcpSpec.takeTimestampSample u P a).outstanding = u.outstanding ∧
      (TcpSpec.takeTimestampSample u P a).peerSacks = u.peerSacks ∧
      (TcpSpec.takeTimestampSample u P a).closeQueued = u.closeQueued := by
  obtain ⟨rtt, timing, h⟩ := TcpSpec.takeTimestampSample_shape u P a
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The engine clears the retained SYN before the sample, the spec after:
the same TCB. -/
theorem handshake_eq (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (P : TcpSpec.Segment) (a : Int) :
    { TcpSpec.takeTimestampSample { synTaken t c P with retainedSyn := none } P a with
      state := if (TcpSpec.takeTimestampSample { synTaken t c P with retainedSyn := none } P a).closeQueued
        then .finWaitOne else .established
      sndUna := a
      sndWl2 := a
      outstanding :=
        (TcpSpec.takeTimestampSample { synTaken t c P with retainedSyn := none } P a).outstanding.filter
          (fun x => decide (a < x.start + x.length)) } = handshakeTcb t c P a := by
  rw [takeTimestampSample_clear]
  unfold handshakeTcb
  obtain ⟨rtt, timing, h⟩ := TcpSpec.takeTimestampSample_shape (synTaken t c P) P a
  rw [h]

/-- The SYN-SENT arm of `TcpSpec.receiveSegment`, with the TCBs named. -/
theorem receiveSegment_synSent (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (P : TcpSpec.Segment)
    (iss : Int) (ce : Bool) (off : c.reopenTimeWait = false) (sent : t.state = .synSent) :
    TcpSpec.receiveSegment t c P iss ce =
      if (P.ack.map (TcpSpec.liftSeq t.sndUna)).any (fun a => decide (a ≤ t.iss ∨ t.sndNext < a))
      then TcpSpec.quiet (t, TcpSpec.resetReply P)
      else if P.rst then
        (if (P.ack.map (TcpSpec.liftSeq t.sndUna)).isSome
          then TcpSpec.quiet (TcpSpec.flush t, [.error .reset, .reset]) else (t, [], false))
      else if P.syn then
        match P.ack.map (TcpSpec.liftSeq t.sndUna) with
        | none => TcpSpec.quiet (TcpSpec.retransmitHead
            { synTaken t c P with state := .synReceived, passive := false })
        | some a =>
          if t.sndUna < a then
            ((TcpSpec.receiveData (TcpSpec.finishHandshake (handshakeTcb t c P a) c) P).1,
              [.established] ++
                (TcpSpec.receiveData (TcpSpec.finishHandshake (handshakeTcb t c P a) c) P).2.1 ++
                [TcpSpec.acknowledgment
                  (TcpSpec.receiveData (TcpSpec.finishHandshake (handshakeTcb t c P a) c) P).1],
              false)
          else (t, [], false)
      else (t, [], false) := by
  unfold TcpSpec.receiveSegment
  simp only [off, Bool.false_eq_true, and_false, ↓reduceIte, sent]
  rfl

/-- RFC 9293 section 3.10.7.3 (`receive_syn_sent`), for a TCB whose
SYN-SENT queue carries no text (`Tcb.SynText`, TS2's fact, not yet in
`Tcb.Carried`): an unacceptable ACK is answered with a reset; a reset
whose ACK acknowledges the SYN closes; a SYN without an ACK moves to
SYN-RECEIVED and retransmits; a SYN whose ACK acknowledges ours completes
the handshake, takes the SYN's data and acknowledges it. -/
theorem receive_syn_sent_text (W : World B S)
    (takeSyn : TakeSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (retx : RetransmitHeadContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (fin : FinishHandshakeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (data : ReceiveDataContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect) (p : types.Segment B) (iss : Int)
    (ce : Bool) (text : t.SynText)
    (mid : Mid W s a t [] fx) (ins : Inside a.choice n t) (few : n + 1 ≤ TcpSpec.innerSlack)
    (near : t.WordsNear)
    (sent : t.state = .synSent) (clip : Clipped W.view p) (fresh : Fresh t)
    (room : fx.length + (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.1.length
      ≤ 24) :
    ∃ s', rules.TcpConnection.receive_syn_sent W.asRef W.asMut W.clone W.services s p =
        ok ((TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.2, s') ∧
      Mid W s' a (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).1 []
        (fx ++ (TcpSpec.receiveSegment t a.choice (segment W.view p) iss ce).2.1) := by
  have off : a.choice.reopenTimeWait = false := by rw [← mid.frame.choice]; rfl
  have r := mid.body.tcb
  obtain ⟨i, S', Y, D, sd⟩ := ins
  have pos := i.positions
  have holds : TcpSpec.holdsSequence t.state = true := by rw [sent]; rfl
  have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have hn : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have hi : (s.tcb.iss.val : Int) = t.iss := r.iss
  have low := (i.sndPositions holds).1
  have high := synSent_una_high i
  have one := (sd.synSent sent).1
  have chain := sd.chain holds
  have hhi : t.sndNext < 2 ^ 64 := by have := pos.sendEnd; omega
  rw [receiveSegment_synSent t a.choice _ iss ce off sent] at room ⊢
  obtain ⟨ack, hack, hackv⟩ := TableProofs.ok_of_spec (lift_seq_spec s.tcb.snd_una p.ack
    (by omega) (by omega))
  have hv : (ack.val : Int) = TcpSpec.liftSeq t.sndUna (seq p.ack) := by rw [hackv, hu]
  have hAck : (segment W.view p).ack =
      if p.flags.val.testBit 4 = true then some (seq p.ack) else none := by
    by_cases h : p.flags.val.testBit 4 = true <;> simp [TcpSpec.Segment.ack, segment, flags, h]
  rw [hAck] at room ⊢
  unfold rules.TcpConnection.receive_syn_sent
  simp only [has_ack, hack, bind_ok]
  by_cases hb : p.flags.val.testBit 4 = true
  swap
  · -- No ACK.
    have hb' : p.flags.val.testBit 4 = false := by simpa using hb
    simp only [hb', Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.any_none,
      Option.isSome_none, Bool.false_and] at room ⊢
    simp only [has_rst, bind_ok]
    by_cases hr : p.flags.val.testBit 2 = true
    · have sr : (segment W.view p).rst = true := by rw [segment_rst]; exact hr
      simp only [hr, sr, ↓reduceIte]
      exact ⟨s, rfl, by simpa using mid⟩
    have sr : (segment W.view p).rst = false := by rw [segment_rst]; simpa using hr
    simp only [hr, sr, Bool.false_eq_true, ↓reduceIte, has_syn, bind_ok] at room ⊢
    by_cases hy : p.flags.val.testBit 1 = true
    swap
    · have sy : (segment W.view p).syn = false := by rw [segment_syn]; simpa using hy
      simp only [hy, sy, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, by simpa using mid⟩
    have sy : (segment W.view p).syn = true := by rw [segment_syn]; exact hy
    simp only [hy, sy, ↓reduceIte, TcpSpec.quiet] at room ⊢
    obtain ⟨s1, h1, m1⟩ := takeSyn s a n t fx p mid ⟨i, S', Y, D, sd⟩ (Or.inr sent) clip
    have m2 := syn_received_mid W m1 (u := synTaken t a.choice (segment W.view p)) (by exact sent)
    obtain ⟨s2, h2, m3⟩ := retx _ a n _ fx m2
      (inside_synReceived ⟨i, S', Y, D, sd⟩ sent (segment W.view p))
      (((TcpSpec.negotiate_grows t a.choice (segment W.view p)).then
        (TcpSpec.Tcb.Grows.of_same rfl (TcpSpec.Tcb.HeadLe.same (Or.inl rfl)) rfl)).fit
        (by norm_num) near) room
    exact ⟨s2, by simp only [h1, h2, bind_ok], m3⟩
  -- An ACK.
  simp only [hb, ↓reduceIte, Option.map_some, Option.any_some, Option.isSome_some,
    Bool.true_and] at room ⊢
  rw [← hv] at room ⊢
  have c1 : (ack ≤ s.tcb.iss) = ((ack.val : Int) ≤ t.iss) := by
    rw [← hi]; apply propext; show ack.val ≤ s.tcb.iss.val ↔ _; constructor <;> intro h <;> omega
  have c2 : (s.tcb.snd_next < ack) = (t.sndNext < (ack.val : Int)) := by
    rw [← hn]; apply propext; show s.tcb.snd_next.val < ack.val ↔ _; constructor <;> intro h <;> omega
  simp only [c1, c2] at ⊢
  by_cases bad : (ack.val : Int) ≤ t.iss ∨ t.sndNext < (ack.val : Int)
  · have bad' : (decide ((ack.val : Int) ≤ t.iss) || decide (t.sndNext < (ack.val : Int))) = true := by
      simpa [Bool.or_eq_true, decide_eq_true_eq] using bad
    simp only [bad, bad', decide_true, ↓reduceIte, TcpSpec.quiet] at room ⊢
    exact reset_reply_mid W mid p clip.2 room
  have bad' : (decide ((ack.val : Int) ≤ t.iss) || decide (t.sndNext < (ack.val : Int))) = false := by
    simpa [Bool.or_eq_false_iff, decide_eq_false_iff_not] using bad
  simp only [bad, bad', decide_false, Bool.false_eq_true, ↓reduceIte, has_rst, bind_ok]
    at room ⊢
  by_cases hr : p.flags.val.testBit 2 = true
  · have sr : (segment W.view p).rst = true := by rw [segment_rst]; exact hr
    simp only [hr, sr, ↓reduceIte, TcpSpec.quiet] at room ⊢
    simp only [List.length_cons, List.length_nil] at room
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid pos.rcvHigh
    obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 .Reset (by omega)
    obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 .Reset (by simp; omega)
    exact ⟨s3, by simp only [h1, h2, h3, bind_ok], by simpa [error, notice] using m3⟩
  have sr : (segment W.view p).rst = false := by rw [segment_rst]; simpa using hr
  simp only [hr, sr, Bool.false_eq_true, ↓reduceIte, has_syn, bind_ok] at room ⊢
  by_cases hy : p.flags.val.testBit 1 = true
  swap
  · have sy : (segment W.view p).syn = false := by rw [segment_syn]; simpa using hy
    simp only [hy, sy, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s, rfl, by simpa using mid⟩
  have sy : (segment W.view p).syn = true := by rw [segment_syn]; exact hy
  simp only [hy, sy, ↓reduceIte] at room ⊢
  have c3 : (s.tcb.snd_una < ack) = (t.sndUna < (ack.val : Int)) := by
    rw [← hu]; apply propext; show s.tcb.snd_una.val < ack.val ↔ _; constructor <;> intro h <;> omega
  simp only [c3]
  by_cases adv : t.sndUna < (ack.val : Int)
  swap
  · simp only [adv, ↓reduceIte,
      not_false_eq_true, decide_true]
    exact ⟨s, rfl, by simpa using mid⟩
  simp only [adv, ↓reduceIte, not_true_eq_false, decide_false,
    Bool.false_eq_true] at room ⊢
  -- The handshake completes.
  have hle : (ack.val : Int) ≤ t.sndNext := by
    rcases not_or.mp bad with ⟨-, b2⟩
    omega
  have heq : (ack.val : Int) = t.sndNext := by omega
  obtain ⟨s1, h1, m1⟩ := takeSyn s a n t fx p mid ⟨i, S', Y, D, sd⟩ (Or.inr sent) clip
  have hret := m1.body.retained
  obtain ⟨syn, hs1⟩ : ∃ syn, s1.retained_syn = some syn := by
    cases h : s1.retained_syn with
    | none =>
      rw [h] at hret
      simp [synTaken] at hret
    | some x => exact ⟨x, rfl⟩
  rw [hs1] at hret
  have hsyn : segment W.view syn = segment W.view p := by
    simp only [synTaken, Option.map_some, Option.some.injEq] at hret
    exact hret.symm
  have clipSyn : Clipped W.view syn :=
    ⟨m1.body.retainedFormed syn hs1,
      m1.body.retainedExact syn hs1⟩
  have m1' : Mid W { s1 with retained_syn := none } a
      { synTaken t a.choice (segment W.view p) with retainedSyn := none } [] fx :=
    retain_mid m1 none (by simp) (by simp)
  have f0 := sample_fields { synTaken t a.choice (segment W.view p) with retainedSyn := none }
    (segment W.view syn) ack.val
  obtain ⟨s2, h2, m2⟩ := take_timestamp_sample_mid W m1' (lo := t.sndUna) (hi := t.sndNext)
    chain hhi fresh syn ack hle
  rw [hsyn] at m2 f0
  obtain ⟨sr, hsr, m3⟩ := handshake_mid W m2 (by rw [f0.1]; exact sent)
    (by rw [f0.2.1, f0.2.2.1, f0.2.2.2.1]; exact chain) (by rw [f0.2.2.1]; exact hhi)
    (by rw [f0.2.2.2.2.1]; exact (sd.synSent sent).2)
    (by rw [f0.2.2.2.1]; exact List.flatMap_eq_nil_iff.mpr (text (Or.inl sent)))
    ack (by rw [f0.2.1]; exact adv) (by rw [f0.2.2.1]; exact heq)
  rw [handshake_eq] at m3
  have insV := inside_handshake ⟨i, S', Y, D, sd⟩ sent (segment W.view p) ack.val adv hle
  obtain ⟨s4, h4, m4⟩ := fin _ a n _ fx m3 insV
  simp only [List.length_append, List.length_cons, List.length_nil] at room
  obtain ⟨s5, h5, -, m5⟩ := tell_mid W m4 .Established (by omega)
  obtain ⟨iV, SV, YV, DV, sdV⟩ := insV
  have insF : Inside a.choice n (TcpSpec.finishHandshake (handshakeTcb t a.choice
      (segment W.view p) ack.val) a.choice) :=
    ⟨TcpSpec.finishHandshake_inner iV, SV, YV, DV, TcpSpec.InnerSide.finishHandshake_side _ _ sdV⟩
  obtain ⟨need, s6, h6, -, m6⟩ := data s5 a n _ _ syn m5 insF few clipSyn
    (by rw [hsyn]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  rw [hsyn] at m6
  have scale := (TcpSpec.receiveData_inner (segment W.view p) insF.1 (by omega)).positions.scale
  obtain ⟨s7, h7, -, m7⟩ := emit_acknowledgment_mid W m6 scale
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  have hite : (if s2.tcb.close_queued then ok types.State.FinWaitOne else ok types.State.Established :
      Result types.State) = ok (if s2.tcb.close_queued then .FinWaitOne else .Established) := by
    split <;> rfl
  refine ⟨s7, ?_, by simpa [notice, List.append_assoc] using m7⟩
  simp only [h1, hs1, core.option.Option.take, Aeneas.Std.uncurry, bind_ok]
  simp only [h2, hite, hsr, h4, h5, h6, Aeneas.Std.uncurry, h7, bind_ok]


/-! ## `accept`

RFC 9293 section 3.10.1: an accepted request is processed as a SYN in
LISTEN. The engine takes the retained SYN out first; the spec processes it
from the PENDING TCB with LISTEN's fields. Once the SYN is taken both
retain it again (`synTaken`), so the two meet. -/

/-- The TCB `accept` hands `receive_segment`: LISTEN, passive, no PENDING
deadline, the SYN taken out. -/
def acceptTcb (t : TcpSpec.Tcb) : TcpSpec.Tcb :=
  { t with state := .listen, passive := true, pendingUntil := none, retainedSyn := none }

/-- `acceptTcb` is `Inside` at the same slack. -/
theorem inside_accept {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (pend : t.state = .pending) : Inside c n (acceptTcb t) := by
  obtain ⟨i0, S', Y, D, sd0⟩ := h
  have pf : t.peerFin = false := i0.carried.1.noFin (by rw [pend]; rfl)
  have i := TcpSpec.clearRetainedSyn_inner i0
  have sd := TcpSpec.clearRetainedSyn_side sd0
  have zero : t.unackedBytes = 0 := i0.carried.2.1.2 (by rw [pend]; rfl)
  refine ⟨⟨⟨i.wf.1, i.wf.2.1, i.wf.2.2.1,
      ⟨fun _ => i0.wf.2.2.2.1 (by rw [pend]; rfl),
        fun e => absurd (show TcpSpec.State.listen = .synSent from e) (by decide)⟩⟩,
    fun d hd => i.allowed d hd, i.base, i.capacity, i.peerWindow, i.within, i.few, i.clock,
    ⟨fun hf => absurd (show t.peerFin = true from hf) (by rw [pf]; decide),
      ⟨i.carried.2.1.1, fun _ => zero⟩, i.carried.2.2.1, i.segments,
      fun e => absurd (show TcpSpec.holdsSequence .listen = true from e) (by decide),
      i.sack, i.deferredMore, i.scaleWord,
      fun e => absurd (show TcpSpec.State.listen = .synSent ∨ TcpSpec.State.listen = .synReceived
        from e) (by decide),
      fun e => absurd (show TcpSpec.State.listen = .pending from e) (by decide),
      i.carried.more.2.1, i.carried.more.2.2,
      ⟨⟨i.sendFacts.1.1, i.sendFacts.1.2.1, fun hh => i.sendFacts.1.2.2 (hh.elim
        (fun e => absurd (show TcpSpec.holdsSequence .listen = true from e) (by decide))
        Or.inr)⟩, i.sendFacts.2.1, i.sendFacts.allowance, i.sendFacts.sentOrder,
        fun _ x hx => i.sendFacts.upQueued (by rw [pend]; rfl) x hx⟩⟩⟩, S', Y, D,
    ?_⟩
  exact TcpSpec.SendReach.samestate_side { t with retainedSyn := none } (acceptTcb t) sd
    (by show TcpSpec.holdsSequence .listen = TcpSpec.holdsSequence t.state; rw [pend]; rfl)
    (fun e => absurd (show TcpSpec.State.listen = .synSent from e) (by decide))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- The `.accept` core of a PENDING TCB whose retained SYN is a SYN with no
RST and no ACK: the LISTEN SYN arm of `TcpSpec.receiveSegment`. -/
theorem stepCore_accept (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (iss : Int) (P : TcpSpec.Segment)
    (pend : t.state = .pending) (hret : t.retainedSyn = some P) (hs : P.syn = true)
    (hr : P.rst = false) (ha : P.ack = none) :
    TcpSpec.stepCore t c (.accept iss) =
      TcpSpec.quiet (TcpSpec.startSyn (synTaken (acceptTcb t) c P) iss true) := by
  simp only [TcpSpec.stepCore]
  rw [ite_eq_left pend]
  simp only [hret]
  unfold TcpSpec.receiveSegment
  simp only [reduceCtorEq, false_and, ↓reduceIte, hr, ha, Option.isSome_none,
    Bool.false_eq_true, hs]
  rfl

/-- `accept` moves the engine to LISTEN with the SYN taken out. -/
theorem accept_listen_mid (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (mid : Mid W s a t [] []) (pend : t.state = .pending) :
    ∃ tt, control.Tcb.set_deadline { s.tcb with state := .Listen, passive := true }
        control.PENDING none = ok { s.tcb with state := .Listen, passive := true, timers := tt } ∧
      Mid W
        { s with
          tcb := { s.tcb with state := .Listen, passive := true, timers := tt }
          retained_syn := none } a (acceptTcb t) [] [] := by
  have r := mid.body.tcb
  obtain ⟨tt, h1, i1, r1⟩ := set_deadline_spec { s.tcb with state := .Listen, passive := true }
    r.table control.PENDING (by rw [pending_val]; omega) none
  have rows : ∀ n, TimersProofs.specDeadline tt n = if n = 0 then none else row s.tcb n := by
    intro n
    simp only [r1, pending_val, Option.map_none, row]
  let t1 : TcpSpec.Tcb := { t with state := .listen, passive := true, pendingUntil := none }
  have r' : TcbRel { s.tcb with state := .Listen, passive := true, timers := tt } t1 :=
    { r with
      state := rfl
      passive := rfl
      table := i1
      pending := by
        unfold storedRow row
        rw [pending_val, rows]
        simp [t1]
      application := by
        have h := r.application
        unfold storedRow row at h ⊢
        rw [application_val] at h ⊢
        rw [rows]; exact h
      timeWait := by
        have h := r.timeWait
        unfold storedRow row at h ⊢
        rw [time_wait_val] at h ⊢
        rw [rows]; exact h
      retransmit := by
        have h := r.retransmit
        unfold storedRow row at h ⊢
        rw [retransmit_val] at h ⊢
        rw [rows]; exact h
      ackDue := by
        have h := r.ackDue
        unfold storedRow row at h ⊢
        rw [ack_due_val] at h ⊢
        rw [rows]; exact h
      probe := by
        have h := r.probe
        unfold storedRow row at h ⊢
        rw [probe_val] at h ⊢
        rw [rows]; exact h
      override := by
        have h := r.override
        unfold storedRow row at h ⊢
        rw [override_val] at h ⊢
        rw [rows]; exact h
      keep := by
        have h := r.keep
        unfold storedRow row at h ⊢
        rw [keep_val] at h ⊢
        rw [rows]; exact h
      rtt := r.rtt.leave }
  have k : Keeps t t1 := by constructor <;> rfl
  have m1 := mid_tcb mid r' k (SendShape.keep k (by simp [t1, pend, TcpSpec.holdsSequence]))
  exact ⟨tt, h1, retain_mid m1 none (by simp) (by simp)⟩

/-- `receive_segment` in LISTEN on a SYN with no RST and no ACK. -/
theorem receive_segment_listen_syn (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (p : types.Segment B)
    (ce : Bool) (hs : s.tcb.state = .Listen) (hr : p.flags.val.testBit 2 = false)
    (ha : p.flags.val.testBit 4 = false) (hy : p.flags.val.testBit 1 = true) :
    rules.TcpConnection.receive_segment W.asRef W.asMut W.clone W.services s p ce = (do
      let (iss, s1) ← rules.TcpConnection.draw_iss W.asRef W.asMut W.clone W.services s
      let s2 ← rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services s1 p
      let s3 ← rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s2 iss true
      ok (false, s3)) := by
  simp only [rules.TcpConnection.receive_segment, hs, has_rst, has_ack, has_syn, hr, ha, hy, bind_ok,
    Bool.false_eq_true, ↓reduceIte]

/-- RFC 9293 section 3.10.1 (`accept`), for a TCB whose PENDING SYN is a
SYN with no RST and no ACK (`Tcb.PendingSyn`, TS2's fact, not yet in
`Tcb.Carried`): quiet time blocks it; outside PENDING it is invalid; a
PENDING connection with no SYN closes; otherwise the SYN is processed as
in LISTEN with the drawn ISS (`ListenSynContract`). -/
theorem accept_pending (W : World B S)
    (listenSyn : ListenSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (a : TcpSpec.Shell)
    (n : Nat) (t : TcpSpec.Tcb) (shape : t.PendingSyn)
    (mid : Mid W s a t [] []) (ins : Inside a.choice n t) (few : n + 4 ≤ TcpSpec.innerSlack) :
    ∃ s', rules.TcpConnection.accept W.asRef W.asMut W.clone W.services s =
        ok ((TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).2.2, s') ∧
      Mid W s' a (TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).1 []
        (TcpSpec.guardedCore t a.choice (.accept (drawnIss W t))).2.1 := by
  have r := mid.body.tcb
  have hq := quiet_spec W s r mid.body.clock
  by_cases hb : t.quietUntil.any (fun d => decide (t.now < d)) = true
  · have hg : TcpSpec.guardedCore t a.choice (.accept (drawnIss W t)) = (t, [], false) := by
      simp [TcpSpec.guardedCore, TcpSpec.quietBlocked, hb]
    rw [hg]
    exact ⟨s, by simp [rules.TcpConnection.accept, hq, hb], mid⟩
  have hb' : t.quietUntil.any (fun d => decide (t.now < d)) = false := by simpa using hb
  have hg : TcpSpec.guardedCore t a.choice (.accept (drawnIss W t)) =
      TcpSpec.stepCore t a.choice (.accept (drawnIss W t)) := by
    simp [TcpSpec.guardedCore, TcpSpec.quietBlocked, hb']
  rw [hg]
  have hne : core.cmp.PartialEq.ne.trait_default types.State.Insts.CoreCmpPartialEqState
      s.tcb.state types.State.Pending = ok (decide ¬ (t.state = .pending)) := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      state_is r.state, state]
    congr
  have rcvBound := ins.1.positions.rcvHigh
  by_cases pend : t.state = .pending
  swap
  · have e : TcpSpec.stepCore t a.choice (.accept (drawnIss W t)) =
        (t, [.error .invalid], false) := by
      simp [TcpSpec.stepCore, pend]
    rw [e]
    obtain ⟨s', hs, -, hm⟩ := fail_mid W mid .Invalid (by simp)
    have hneT : core.cmp.PartialEq.ne.trait_default types.State.Insts.CoreCmpPartialEqState
        s.tcb.state types.State.Pending = ok true := by rw [hne]; simp [pend]
    exact ⟨s', by simp [rules.TcpConnection.accept, hq, hb', hneT, hs], by simpa [error] using hm⟩
  have hneF : core.cmp.PartialEq.ne.trait_default types.State.Insts.CoreCmpPartialEqState
      s.tcb.state types.State.Pending = ok false := by rw [hne, pend]; rfl
  have hret0 := mid.body.retained
  cases hso : s.retained_syn with
  | none =>
    rw [hso] at hret0
    have e : TcpSpec.stepCore t a.choice (.accept (drawnIss W t)) =
        (TcpSpec.flush t, [.error .invalid, .reset], false) := by
      simp [TcpSpec.stepCore, pend, hret0]
    rw [e]
    have hs0 : ({ s with retained_syn := none } :
        TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) = s := by
      rw [← hso]
    obtain ⟨s1, h1, m1⟩ := flush_mid W mid rcvBound
    obtain ⟨s2, h2, -, m2⟩ := fail_mid W m1 .Invalid (by simp)
    obtain ⟨s3, h3, -, m3⟩ := tell_mid W m2 .Reset (by simp)
    refine ⟨s3, ?_, by simpa [error, notice] using m3⟩
    simp only [rules.TcpConnection.accept, hq, hb', hneF, hso, core.option.Option.take,
      Aeneas.Std.uncurry, bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [hs0]
    simp only [h1, h2, h3, bind_ok]
  | some syn =>
    rw [hso] at hret0
    have hret : t.retainedSyn = some (segment W.view syn) := by simpa using hret0
    obtain ⟨hsy, hrs, hak⟩ := shape pend _ hret
    rw [stepCore_accept t a.choice _ _ pend hret hsy hrs hak]
    simp only [TcpSpec.quiet]
    obtain ⟨tt, h1, m1⟩ := accept_listen_mid W mid pend
    have clipSyn : Clipped W.view syn :=
      ⟨mid.body.retainedFormed syn hso,
        mid.body.retainedExact syn hso⟩
    obtain ⟨iss, st', hd, hv, lo, hi, hst'⟩ := draw_iss_spec W _ m1.body.tcb m1.frame.serves
    have hiss : drawnIss W (acceptTcb t) = drawnIss W t := rfl
    rw [hiss] at hv
    have m2 := segment_mid_services m1 st' hst'
    obtain ⟨s4, s5, h4, h5, m5⟩ := listenSyn _ a n (acceptTcb t) [] syn iss m2
      (inside_accept ins pend) (by omega) rfl clipSyn hsy lo hi
      (by simp [TcpSpec.startSyn])
    rw [← hv]
    refine ⟨s5, ?_, by simpa using m5⟩
    have fr : syn.flags.val.testBit 2 = false := by rw [← segment_rst W.view syn]; exact hrs
    have fa : syn.flags.val.testBit 4 = false := by
      have := segment_ack W.view syn
      rw [hak] at this
      simpa using this.symm
    have fy : syn.flags.val.testBit 1 = true := by rw [← segment_syn W.view syn]; exact hsy
    simp only [rules.TcpConnection.accept, hq, hb', hneF, hso, core.option.Option.take,
      Aeneas.Std.uncurry, bind_ok, Bool.false_eq_true, ↓reduceIte, h1]
    rw [receive_segment_listen_syn W _ syn false rfl fr fa fy]
    simp only [hd, bind_ok]
    show (do
      let s2 ← rules.TcpConnection.take_syn W.asRef W.asMut W.clone W.services
        { { s with
              tcb := { s.tcb with state := .Listen, passive := true, timers := tt }
              retained_syn := none } with services := st' } syn
      let s3 ← rules.TcpConnection.start_syn W.asRef W.asMut W.clone W.services s2 iss true
      ok (false, s3)) = _
    simp [h4, h5]

/-! ## The contracts -/

/-- `receive_syn_sent` is the SYN-SENT arm of `TcpSpec.receiveSegment` (RFC
9293 section 3.10.7.3): `receive_syn_sent_text` with the text-free
handshake queue `Tcb.Carried` gives. -/
theorem receive_syn_sent_of (W : World B S)
    (takeSyn : TakeSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (retx : RetransmitHeadContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (fin : FinishHandshakeContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (data : ReceiveDataContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveSynSentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun s a n t fx p iss ce mid ins few near sent clip fresh room =>
    receive_syn_sent_text W takeSyn retx fin data s a n t fx p iss ce ins.1.synText mid ins few
      near sent clip fresh room

/-- `accept` is the guarded core of `.accept` with the drawn ISS (RFC 9293
section 3.10.1): `accept_pending` with the PENDING SYN `Tcb.Carried` gives. -/
theorem accept_of (W : World B S)
    (listenSyn : ListenSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    AcceptContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
  fun s a n t mid ins few _ => accept_pending W listenSyn s a n t ins.1.pendingSyn mid ins few

#print axioms syn_received_mid
#print axioms handshake_mid
#print axioms below_core_all
#print axioms draw_iss_spec
#print axioms segment_mid_services
#print axioms receive_segment_of
#print axioms segment_of
#print axioms receive_syn_sent_text
#print axioms inside_synReceived
#print axioms inside_handshake
#print axioms handshake_eq
#print axioms receiveSegment_synSent
#print axioms accept_pending
#print axioms inside_accept
#print axioms stepCore_accept
#print axioms accept_listen_mid
#print axioms receive_syn_sent_of
#print axioms accept_of

end TcpEngineRefines
