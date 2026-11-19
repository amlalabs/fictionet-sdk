import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Events.Request
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.IllegalOptions
import TcpEngineRefines.Batch
import TcpEngineSpec.InnerKeep
import TcpEngineSpec.Agreement
import TcpEngineRefines.Clip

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
`drawnIss`) and `mid_services` (the services value a draw leaves keeps
the relation).
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-! ## Leaves -/

/-- The services value after a draw keeps the relation. -/
theorem mid_services {W : World B S}
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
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
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (serves : W.Serves s.services) :
    ∃ iss st', rules.Tcp.draw_iss W.asRef W.asMut W.clone W.services s =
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
  · unfold rules.Tcp.draw_iss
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

/-! ## The LISTEN SYN (pending T0's answer of 03:12)

Draft, to be replaced by T0's contract: `take_syn` then `start_syn(iss,
true)` from LISTEN, from `Inside` of the LISTEN TCB. `StartSynContract`
alone does not apply after `take_syn` in LISTEN (`Inside` of `synTaken` can
fail, ledger 03:12). -/

section

variable (W : World B S) (SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize)

local notation "Eng" => Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER

def ListenSynContract : Prop :=
  ∀ (s : Eng) (a : TcpSpec.Shell) (n : Nat) (t : TcpSpec.Tcb) (fx : List TcpSpec.Effect)
    (p : types.Segment B) (iss : U64),
    Mid W s a t [] fx → Inside a.choice n t → n + 1 ≤ TcpSpec.innerSlack →
    t.state = .listen → Clipped W.view p → (segment W.view p).syn = true →
    2 ^ 32 ≤ iss.val → iss.val < 2 ^ 33 →
    fx.length + (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).2.length
      ≤ 24 →
    ∃ s1 s', rules.Tcp.take_syn W.asRef W.asMut W.clone W.services s p = ok s1 ∧
      rules.Tcp.start_syn W.asRef W.asMut W.clone W.services s1 iss true = ok s' ∧
      Mid W s' a (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).1 []
        (fx ++ (TcpSpec.startSyn (synTaken t a.choice (segment W.view p)) iss.val true).2)

end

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
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a t [] fx)
    (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (room : fx.length + (TcpSpec.resetReply (segment W.view p)).length ≤ 24) :
    ∃ s', (do
        let o ← rules.reset_reply W.asRef p
        match o with
        | none => ok (false, s)
        | some reply => do
          let s1 ← rules.Tcp.emit W.asRef W.asMut W.clone W.services s reply
          ok (false, s1)) = ok (false, s') ∧
      Mid W s' a t [] (fx ++ TcpSpec.resetReply (segment W.view p)) := by
  obtain ⟨o, ho, hov⟩ := reset_reply_spec W p exact
  rw [← hov] at room ⊢
  cases o with
  | none => exact ⟨s, by simp [ho], by simpa using mid⟩
  | some g =>
    obtain ⟨s1, h1, -, m1⟩ := emit_mid W mid g (by simp at room; omega)
    exact ⟨s1, by simp [ho, h1], by simpa [effect] using m1⟩

/-- `receive_segment` is `TcpSpec.receiveSegment` with the drawn ISS
(RFC 9293 sections 3.10.7.1 to 3.10.7.4). -/
theorem receive_segment_of (W : World B S)
    (synSent : ReceiveSynSentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (sync : ReceiveSynchronizedContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (listenSyn : ListenSynContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    ReceiveSegmentContract W SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER := by
  intro s a n t fx p ce mid ins few clip room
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
    obtain ⟨s', h', m'⟩ := reset_reply_mid W mid p clip.2.2 room
    exact ⟨s', by simp only [rules.Tcp.receive_segment, hs]; exact h', m'⟩
  case Pending =>
    rw [hs] at hst
    have e : TcpSpec.receiveSegment t a.choice (segment W.view p) (drawnIss W t) ce =
        (t, [], false) := by
      simp [TcpSpec.receiveSegment, ← hst, state, off]
    rw [e]
    exact ⟨s, by simp only [rules.Tcp.receive_segment, hs], by simpa using mid⟩
  case SynSent =>
    rw [hs] at hst
    obtain ⟨s', h', m'⟩ := synSent s a n t fx p (drawnIss W t) ce mid ins (by omega)
      (by rw [← hst]; rfl) clip room
    exact ⟨s', by simp only [rules.Tcp.receive_segment, hs]; exact h', m'⟩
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
    have rust : rules.Tcp.receive_segment W.asRef W.asMut W.clone W.services s p ce = (do
        let b ← rules.has p.flags fictionet_proto_tcp.tcp.flags.RST
        if b then ok (false, s)
        else
          let b1 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.ACK
          if b1 then do
            let o ← rules.reset_reply W.asRef p
            match o with
            | none => ok (false, s)
            | some reply => do
              let s1 ← rules.Tcp.emit W.asRef W.asMut W.clone W.services s reply
              ok (false, s1)
          else
            let b2 ← rules.has p.flags fictionet_proto_tcp.tcp.flags.SYN
            if b2 then do
              let (iss, s1) ← rules.Tcp.draw_iss W.asRef W.asMut W.clone W.services s
              let s2 ← rules.Tcp.take_syn W.asRef W.asMut W.clone W.services s1 p
              let s3 ← rules.Tcp.start_syn W.asRef W.asMut W.clone W.services s2 iss true
              ok (false, s3)
            else ok (false, s)) := by
      simp only [rules.Tcp.receive_segment, hs]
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
      exact reset_reply_mid W mid p clip.2.2 room
    have sa : (segment W.view p).ack.isSome = false := by rw [segment_ack]; simpa using ha
    simp only [ha, sa, Bool.false_eq_true, ↓reduceIte, has_syn, bind_ok] at room ⊢
    by_cases hy : p.flags.val.testBit 1 = true
    · have sy : (segment W.view p).syn = true := by rw [segment_syn]; exact hy
      simp only [hy, sy, ↓reduceIte, TcpSpec.quiet] at room ⊢
      obtain ⟨iss, st', hd, hv, lo, hi, hst'⟩ := draw_iss_spec W s mid.body.tcb mid.frame.serves
      have mid1 := mid_services mid st' hst'
      rw [← hv] at room ⊢
      obtain ⟨s2, s3, h2, h3, m3⟩ := listenSyn _ a n t fx p iss mid1 ins (by omega) lst clip sy
        lo hi room
      refine ⟨s3, ?_, m3⟩
      simp only [hd, bind_ok]
      show (do
        let s2 ← rules.Tcp.take_syn W.asRef W.asMut W.clone W.services { s with services := st' } p
        let s3 ← rules.Tcp.start_syn W.asRef W.asMut W.clone W.services s2 iss true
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
    obtain ⟨s', h', m'⟩ := sync s a n t fx p ce mid ins (by omega) both.1 both.2 clip room
    exact ⟨s', by simp only [rules.Tcp.receive_segment, hs]; exact h', m'⟩

/-! ## `segment` -/

/-- `Inside` keeps across an edit of fields it does not read: the source
route. -/
theorem inside_route {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (r : Option (List Nat)) : Inside c n { t with sourceRoute := r } := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨i.keep i.wf (TcpSpec.Kept.refl t) (TcpSpec.Tcb.Frame.refl t) i.carried i.segments i.iss
    i.sack, S', Y, D, TcpSpec.SendReach.Side.of_view sd rfl⟩

/-- `Inside` keeps across a path update (`updatePath_inner`; the send
side's view does not read the path). -/
theorem inside_path {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (mtu : Nat) : Inside c n (TcpSpec.updatePath t mtu) := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨TcpSpec.updatePath_inner mtu i, S', Y, D, TcpSpec.SendReach.Side.of_view sd rfl⟩

/-- `Inside` keeps across the keep-alive reset an arrival makes. -/
theorem inside_keep {c : TcpSpec.Choice} {n : Nat} {t : TcpSpec.Tcb} (h : Inside c n t)
    (x : Nat) :
    Inside c n { t with lastReceived := x, keepProbes := 0, keepAt := none } := by
  obtain ⟨i, S', Y, D, sd⟩ := h
  exact ⟨i.keep i.wf (TcpSpec.Kept.refl t) (TcpSpec.Tcb.Frame.refl t) i.carried i.segments i.iss
    i.sack, S', Y, D, TcpSpec.SendReach.Side.of_view sd rfl⟩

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
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (o : Option types.Route) :
    Mid W { s with tcb := { s.tcb with source_route := o } } a
      { t with sourceRoute := o.map route } rel fx := by
  have k : Keeps t { t with sourceRoute := o.map route } := by constructor <;> rfl
  exact mid_tcb mid { mid.body.tcb with sourceRoute := rfl } k (SendShape.keep k rfl)

/-- RFC 9293 section 3.8.4 (`stepCore`'s `.segment`): an arrival restarts the
keep-alive count and clock. -/
theorem keep_reset_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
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
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {n : Nat} {u : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a u [] fx)
    (ins : Inside a.choice n u) (refresh more : Bool)
    (defer : (TcpSpec.holdAcks more (u, fx, refresh)).1.deferredSegments.length ≤ DEFER.val) :
    ∃ s' fx', (do
        let s4 ← rules.Tcp.hold_acks W.asRef W.asMut W.clone W.services s more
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
def routeCond (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Arrival B) : Bool :=
  (decide ¬s.tcb.route_from_user = true &&
    (core.option.Option.is_some x.return_route ||
      decide (state s.tcb.state = state types.State.Listen)))

/-- The source route the engine keeps after an arrival. -/
def routeOf (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (x : types.Arrival B) : Option types.Route :=
  if routeCond s x = true then x.return_route else s.tcb.source_route

/-- `stepCore`'s `.segment`: the TCB with the arrival's route
(RFC 9293 section 3.9.2.1, MUST-61). -/
def routed (t : TcpSpec.Tcb) (a : TcpSpec.Arrival) : TcpSpec.Tcb :=
  if !t.routeFromUser && (a.returnRoute.isSome || t.state == .listen) then
    { t with sourceRoute := a.returnRoute } else t

/-- `stepCore`'s `.segment`: the window-scale log. -/
def scaleLog (a : TcpSpec.Arrival) : List TcpSpec.Effect :=
  if a.segment.windowScale.any (fun n => 14 < n) then
    [TcpSpec.Effect.scaleClamped (a.segment.windowScale.getD 0)] else []

theorem routeCond_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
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
def scaleStep (W : World B S) (s1 : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (o1 : Option U8) : Result (Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :=
  match o1 with
  | none => ok s1
  | some shift =>
    if shift > 14#u8 then
      rules.Tcp.tell W.asRef W.asMut W.clone W.services s1 (types.Notice.ScaleClamped shift)
    else ok s1

/-- The end of `segment`: the keep-alive reset, then the batch. -/
def segTail (W : World B S) (x : types.Arrival B)
    (rs : Bool × Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) :
    Result (Bool × Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) := do
  let tc ← control.Tcb.set_deadline
    { rs.2.tcb with keep_probes := 0#u64, last_received := rs.2.tcb.now } control.KEEP none
  let s4 ← rules.Tcp.hold_acks W.asRef W.asMut W.clone W.services { rs.2 with tcb := tc } x.more
  ok (rs.1, s4)

/-- `segment` past its quiet and envelope tests. -/
theorem segment_valid_eq (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (x : types.Arrival B)
    (hq : rules.Tcp.quiet W.asRef W.asMut W.clone W.services s = ok false)
    (hv : TcpSpec.validEnvelope (arrival W.view x) = true) :
    rules.Tcp.segment W.asRef W.asMut W.clone W.services s x = (do
      let s1 ← rules.Tcp.update_path W.asRef W.asMut W.clone W.services
        { s with tcb := { s.tcb with source_route := routeOf s x } } s.tcb.path_mtu
      let o1 ← rules.syn_scale x.segment
      let s2 ← scaleStep W s1 o1
      let rs ← rules.Tcp.receive_segment W.asRef W.asMut W.clone W.services s2 x.segment x.ce
      segTail W x rs) := by
  simp only [rules.Tcp.segment, hq, valid_envelope_spec W x, hv, bind_ok, Bool.false_eq_true,
    ↓reduceIte, state_eq_spec]
  unfold routeOf routeCond
  split <;> simp_all <;> rfl

/-- The scale log: `syn_scale` and a notice past shift 14. -/
theorem scale_mid (W : World B S)
    (scale : SynScaleContract W)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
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
  intro s a n t x mid ins few clip defer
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
    exact ⟨s, [], by simp [rules.Tcp.segment, hq, hb], rfl, mid⟩
  have hb' : t.quietUntil.any (fun d => decide (t.now < d)) = false := by simpa using hb
  have hq' : rules.Tcp.quiet W.asRef W.asMut W.clone W.services s = ok false := by rw [hq, hb']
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
    simp only [rules.Tcp.segment, hq', valid_envelope_spec W x, hv', bind_ok, Bool.false_eq_true,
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
  have ins2 := inside_path ins1 (routed t (arrival W.view x)).pathMtu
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
  obtain ⟨s3, h3, m3⟩ := recv s2 a n _ _ x.segment x.ce m2 ins2 few clip room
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
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} (x : types.Below B) (ev : TcpSpec.Event)
    (blk : TcpSpec.blockable ev = false)
    (core : ∃ s', rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
        ok ((TcpSpec.stepCore t a.choice ev).2.2, s') ∧
      Mid W s' a (TcpSpec.stepCore t a.choice ev).1 (TcpSpec.releasedBy t a.choice ev)
        (TcpSpec.stepCore t a.choice ev).2.1)
    (hr : TcpSpec.releasedBy t a.choice ev = []) :
    ∃ s' fx, rules.Tcp.below_core W.asRef W.asMut W.clone W.services s x =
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
  intro s a t mid quiet ready inner clipped defer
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
    obtain ⟨p', hp, he, f1, f2, l1, l2⟩ := payload_normalize_spec W arr.segment.payload
    have hseg : segment W.view { arr.segment with payload := p' } = segment W.view arr.segment := by
      unfold segment
      rw [he]
    have harr : arrival W.view { arr with segment := { arr.segment with payload := p' } } =
        arrival W.view arr := by
      unfold arrival
      rw [hseg]
    have total : (payload W.view p').length ≤ Usize.max := by
      rw [he]
      exact clipped.2.2.2.2
    have clip' : Clipped W.view { arr.segment with payload := p' } := ⟨f1, f2, l1, l2, total⟩
    have defer' := defer (drawnIss W t)
    rw [mid.frame.ipCapacity] at defer'
    obtain ⟨s', fx, h', e', m'⟩ := seg s a 2 t { arr with segment := { arr.segment with payload := p' } }
      mid ins (by decide) clip' (by
        rw [harr]
        exact defer'.trans mid.frame.deferFits)
    rw [harr] at h' e' m'
    refine ⟨s', fx, ?_, e', m'⟩
    simp only [rules.Tcp.below_core, hp, bind_ok]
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
    obtain ⟨s', h', m'⟩ := probe s a 2 t i mid ins (by decide)
      (by rw [iv]; have := m.hBounds; simpa [UScalarTy.numBits] using this)
    rw [iv] at m'
    have hf : (TcpSpec.stepCore t a.choice (.probePath m.val)).2.2 = false := by
      simp only [TcpSpec.stepCore]
      split_ifs <;> rfl
    refine below_unblocked W (.ProbePath m) (.probePath m.val) rfl ⟨s', ?_, ?_⟩ rfl
    · simp only [rules.Tcp.below_core, lift, bind_ok]
      rw [show (UScalar.cast .U64 m : U64) = i from rfl, h', hf]
      simp only [bind_ok]
    · exact m'
  | IllegalOptions =>
    exact below_unblocked W _ _ rfl (illegal_options_core W a.choice mid.frame.choice mid) rfl

/-! ## SYN-SENT: the engine's edits between two callees -/

/-- RFC 9293 section 3.10.7.3: a SYN without an ACK in SYN-SENT moves to
SYN-RECEIVED, as an active open. -/
theorem syn_received_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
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
      rtt := { r.rtt with synPending := fun h _ => r.rtt.synPending h (Or.inl sent) } }
    k (SendShape.keep k (by rw [sent]; rfl))

/-- RFC 9293 section 3.10.7.3: an acceptable SYN,ACK in SYN-SENT. SND.UNA
and SND.WL2 move to the ACK, the queue drops what it covers (all of it:
SND.NXT is SND.UNA + 1 and the ACK reaches it), and the state is
ESTABLISHED, or FIN-WAIT-1 with a CLOSE queued. The queue's entries carry
no text (`nodata`), so the retained text stays. -/
theorem handshake_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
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
  have opened : ¬ ((if v.closeQueued then TcpSpec.State.finWaitOne else .established) = .synSent ∨
      (if v.closeQueued then TcpSpec.State.finWaitOne else .established) = .synReceived) := by
    cases v.closeQueued <;> simp
  have holds : TcpSpec.holdsSequence v.state = true := by rw [sent]; rfl
  have bd := b.board
  refine ⟨q', hq', ?_⟩
  refine { mid with
    body := { b with tcb := ?_, send := ?_, board := ?_, window := { b.window with } }
    outlets := { mid.outlets with }
    frame := { mid.frame with } }
  · exact { r with sndUna := rfl, sndWl2 := rfl, state := hst, rtt := r.rtt.leave opened }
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

#print axioms syn_received_mid
#print axioms handshake_mid
#print axioms below_core_all
#print axioms draw_iss_spec
#print axioms mid_services
#print axioms receive_segment_of
#print axioms segment_of

end TcpEngineRefines
