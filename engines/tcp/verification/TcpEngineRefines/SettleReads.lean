import TcpEngineRefines.Settle
import TcpEngineRefines.Send.Lookup

/-! # Reads the settle makes: `sent_spare` and `fin_ready`

`sent_spare` is the spec's test for a free place in the retransmission
queue (RFC 9293 sections 3.8.1 and 3.10.7.4, `outstanding.length <
sentCapacity`), from the relation alone.

`fin_ready` is the spec's `finReady` (RFC 9293 section 3.10.4) from the
relation and one bound: SND.UNA + SND.WND fits in 64 bits, so the Rust sum
`snd_una + snd_window` returns. That bound is what `Rel` does not carry yet
(the position bounds of HANDOFF item 118); once it does, `fin_ready_spec`
gives `FinReadyRead` (Events.lean) with no premise.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- The retransmission queue holds the spec's entries, one per engine entry. -/
theorem outstanding_length (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) : t.outstanding.length = s.sent.len.val := by
  obtain ⟨base, text, -, view, -⟩ := body.send
  rw [← view.entries.length_eq, ringEntries_length s.sent view.len]

/-- RFC 9293 sections 3.8.1 and 3.10.7.4: `sent_spare` is a free place in
the retransmission queue. -/
theorem sent_spare_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) :
    rules.TcpConnection.sent_spare W.asRef W.asMut W.clone W.services s =
      ok (decide (t.outstanding.length < t.sentCapacity)) := by
  unfold rules.TcpConnection.sent_spare send.SentRing.impl.len
  simp only [bind_ok]
  rw [body.sentCapacity, outstanding_length W body]
  rfl

/-- RFC 9293 section 3.10.4: `fin_ready` is `finReady`, while SND.UNA +
SND.WND fits in 64 bits. -/
theorem fin_ready_spec (W : World B S)
    (s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) (t : TcpSpec.Tcb)
    (body : Body W s t) (fits : t.sndUna + (t.sndWindow : Int) < 2 ^ 64) :
    rules.TcpConnection.fin_ready W.asRef W.asMut W.clone W.services s = ok (TcpSpec.finReady t) := by
  have r := body.tcb
  have una : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  have nxt : (s.tcb.snd_next.val : Int) = t.sndNext := r.sndNext
  have wnd : s.tcb.snd_window.val = t.sndWindow := r.sndWindow
  obtain ⟨-, -, -, -, hlen, hun, -⟩ := body.send
  have small : s.tcb.snd_una.val + s.tcb.snd_window.val ≤ U64.max := by
    have : ((s.tcb.snd_una.val + s.tcb.snd_window.val : Nat) : Int) < 2 ^ 64 := by
      push_cast; rw [una, wnd]; exact fits
    have : s.tcb.snd_una.val + s.tcb.snd_window.val < 2 ^ 64 := by exact_mod_cast this
    scalar_tac
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (U64.add_spec small)
  unfold rules.TcpConnection.fin_ready
  rw [sent_spare_spec W s t body]
  have hst := r.state
  have hfin := r.finSeq
  have hcq := r.closeQueued
  have unsentNil : decide (s.unsent = 0#u64) = decide (t.unsent.isEmpty = true) := by
    apply decide_eq_decide.mpr
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ← hlen]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact UScalar.eq_of_val_eq h
  have finNone : core.option.Option.is_none s.tcb.fin_seq = t.finSeq.isNone := by
    cases h : t.finSeq with
    | none =>
      cases h' : s.tcb.fin_seq with
      | none => rfl
      | some x => exact absurd ((hfin _).mpr ⟨x, h', rfl⟩) (by rw [h]; simp)
    | some p =>
      obtain ⟨x, hx, -⟩ := (hfin p).mp h
      rw [hx]; rfl
  have below : decide (s.tcb.snd_next < i) = decide (t.sndNext < t.sndUna + (t.sndWindow : Int)) := by
    apply decide_eq_decide.mpr
    show s.tcb.snd_next.val < i.val ↔ _
    rw [hiv, ← nxt, ← una, ← wnd]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  simp only [hi, bind_ok, unsentNil, finNone, below]
  unfold TcpSpec.finReady
  rw [← hst, ← hcq]
  cases s.tcb.close_queued <;> cases s.tcb.state <;> cases t.unsent <;> simp [state]

#print axioms outstanding_length
#print axioms sent_spare_spec
#print axioms fin_ready_spec

end TcpEngineRefines
