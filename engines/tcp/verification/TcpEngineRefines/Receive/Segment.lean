import TcpEngineRefines.Contracts
import TcpEngineRefines.Events.Abort
import TcpEngineRefines.Events.Request
import TcpEngineRefines.Events.Below
import TcpEngineRefines.Events.IllegalOptions
import TcpEngineRefines.Batch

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

#print axioms draw_iss_spec
#print axioms mid_services
#print axioms receive_segment_of

end TcpEngineRefines
