import TcpEngineRefines.Send.RingFind
import TcpEngineRefines.Send.RingOps
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Decorate
import TcpEngineRefines.Lift
import TcpEngineRefines.SignedLift
import TcpEngineRefines.TcbReads
import TcpEngineRefines.Receive.Accept

/-! # What an emitted segment records (the second half of `finish_segment`)

One step of `TcpSpec.finishEffects`'s fold decorates a segment and then
records what the decorated segment announces. `TcpSpec.recordSegment` is
that second part, word for word (`finishEffects_step`):

- RFC 7323 sections 2.4 and 4.3, RFC 9293 section 3.10.7.4: an ACK that is
  not a reset sets Last.ACK.sent and raises the largest right edge
  announced;
- RFC 7323 section 4 (`TcpSpec.entryEnd`): a segment with sequence space
  stamps the queue entry it was sent from, keyed by that entry's end, and
  every record at or below SND.UNA is dropped;
- RFC 7323 section 5.4: a timestamp sent on a new clock tick restarts the
  clock's sequence coordinate (`tsClockStart`);
- RFC 2018 section 4: an ACK's SACK blocks are remembered for repetition;
- RFC 3168 section 6.1.2: a CWR sent clears `cwrPending`.

`record_segment_spec`: the translated `record_segment` (split out of
`finish_segment` after `decorate`) is `recordSegment` on the related
state, both sides: the TCB, the retransmission queue and its timestamp
records move together, and nothing else changes.
-/

namespace TcpSpec

/-- RFC 7323 sections 2.4, 4.3, 5.4, RFC 2018 section 4 and RFC 3168
section 6.1.2: what the decorated segment `p` records in `t`
(`finishEffects`'s `next`). -/
def recordSegment (t : Tcb) (p : Segment) : Tcb :=
  let ack := p.ack.map (liftSeq t.rcvNext)
  let ts := p.timestamps
  let right := ack.map (fun a => a + ((p.window * 2 ^
    (if p.syn then 0 else t.receiveScale) : Nat) : Int))
  { t with
    lastAckSent := if p.rst then t.lastAckSent else ack.getD t.lastAckSent,
    maxRcvRight := if p.rst then t.maxRcvRight else
      max t.maxRcvRight (right.getD t.maxRcvRight),
    tsHistory := if p.rst || segmentLength p = 0 then t.tsHistory else
      match entryEnd t (liftSeq t.sndNext p.seq + segmentLength p) with
      | none => t.tsHistory
      | some key =>
        (ts.toList.map (fun v => (v.1, t.now, key)) ++
          t.tsHistory.filter (fun h => h.2.2 != key)).filter
          (fun h => decide (t.sndUna < h.2.2)),
    tsLastSent := if ts.isSome then timestamp t else t.tsLastSent,
    tsClockStart := if ts.isSome && timestamp t != t.tsLastSent then
      liftSeq t.sndNext p.seq else t.tsClockStart,
    sackHistory := if !p.rst && !p.syn && p.ack.isSome then
      p.options.flatMap (fun
        | .sack blocks => blocks.map (fun b =>
          (liftSeq t.rcvNext b.left, liftSeq t.rcvNext b.right))
        | _ => []) else t.sackHistory,
    cwrPending := t.cwrPending && !p.header.flags.cwr }

/-- One step of `finishEffects`'s fold: a segment is decorated with the
timestamp state RFC 7323 section 5.2 gives it, then recorded. -/
def finishStep (before : Tcb) (acc : Tcb × List Effect) : Effect → Tcb × List Effect
  | .segment raw =>
    let wireState := if raw.rst && !holdsSequence acc.1.state then
        { acc.1 with timestampsActive := before.timestampsActive, tsRecent := before.tsRecent }
      else acc.1
    let p := decorate before wireState raw
    (recordSegment acc.1 p, acc.2 ++ [.segment p])
  | other => (acc.1, acc.2 ++ [other])

/-- The effects `finishEffects` folds over: bare ACKs give way to an ACK
piggybacked on another segment (RFC 9293 section 3.8.6.3). -/
def finishInput (effects : List Effect) : List Effect :=
  if effects.any (fun
      | .segment p => p.ack.isSome && !p.rst && !bareAck (.segment p)
      | _ => false)
  then effects.filter (fun e => !bareAck e) else effects

/-- `finishEffects` is the fold of `finishStep`. -/
theorem finishEffects_step (before t : Tcb) (effects : List Effect) :
    finishEffects before t effects = (finishInput effects).foldl (finishStep before) (t, []) := by
  unfold finishEffects finishInput
  congr 1

end TcpSpec

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

theorem half_val (x : U16) : (half x).toNat = x.val := by
  unfold half
  have := x.hBounds
  simp only [UScalarTy.numBits] at this
  rw [UInt16.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

/-- A receiving position lifted on the engine's side is the spec's, plus
`2^32` (`rpos`), for every RCV.NXT `Positions` admits. -/
theorem lift_rcv {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) (pos : Positions t)
    (s : U32) : ∃ x, control.lift_seq tc.rcv_next s = ok x ∧
      rpos x (TcpSpec.liftSeq t.rcvNext (seq s)) := by
  have hr := r.rcvNext
  unfold rpos at hr
  have low : 2 ^ 32 ≤ tc.rcv_next.val := by have := pos.base; omega
  have high : tc.rcv_next.val < 2 ^ 63 := by have := pos.rcvHigh; omega
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec (lift_seq_spec tc.rcv_next s low high)
  refine ⟨x, hx, ?_⟩
  unfold rpos
  rw [hxv, hr]
  exact liftSeq_shift t.rcvNext (seq s)

/-- RFC 7323 sections 2.4 and 4.3 (`recordSegment`'s `lastAckSent` and
`maxRcvRight`): `record_ack` sets Last.ACK.sent to the lifted ACK and
raises the right edge announced to the ACK plus the window, scaled
unless on a SYN. -/
theorem record_ack_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (pos : Positions t) (ack : U32) (w : U16) (syn : Bool) :
    ∃ x y, rules.record_ack tc ack w syn = ok { tc with max_rcv_right := y, last_ack_sent := x } ∧
      rpos x (TcpSpec.liftSeq t.rcvNext (seq ack)) ∧
      rpos y (max t.maxRcvRight (TcpSpec.liftSeq t.rcvNext (seq ack) +
        ((w.val * 2 ^ (if syn then 0 else t.receiveScale) : Nat) : Int))) := by
  obtain ⟨x, hx, hxv⟩ := lift_rcv r pos ack
  have hsc := r.receiveScale
  have scale := pos.scale
  have hm := r.maxRcvRight
  unfold rpos at hxv hm
  have hrange := (TcpSpec.liftSeq_range t.rcvNext (seq ack)).2.1
  have hhigh := pos.rcvHigh
  have hw : w.val < 2 ^ 16 := by have := w.hBounds; simpa [UScalarTy.numBits] using this
  let sh : U8 := if syn then 0#u8 else tc.receive_scale
  have hsh : sh.val = if syn then 0 else t.receiveScale := by
    simp only [sh]; split <;> simp_all
  have hshl : sh.val ≤ 14 := by rw [hsh]; split <;> omega
  have hcast : (UScalar.cast .U64 w : U64).val = w.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec
    (U64.ShiftLeft_spec (UScalar.cast .U64 w) sh (by omega))
  have hp : 2 ^ sh.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hshl
  have hzv' : z.val = w.val * 2 ^ sh.val := by
    rw [hzv, Nat.shiftLeft_eq, hcast]
    have hsz : U64.size = 18446744073709551616 := by scalar_tac
    rw [hsz]
    exact Nat.mod_eq_of_lt (by nlinarith)
  obtain ⟨y0, hy0, hy0v⟩ := add_ok x z (by rw [hzv']; nlinarith)
  obtain ⟨y, hy, hyv⟩ := TableProofs.ok_of_spec (max64_spec tc.max_rcv_right y0)
  refine ⟨x, y, ?_, by unfold rpos; exact hxv, ?_⟩
  · unfold rules.record_ack
    have e : (if syn then ok 0#u8 else ok tc.receive_scale : Result U8) = ok sh := by
      simp only [sh]; split <;> rfl
    simp only [hx, bind_ok, e, lift, hz, hy0, hy]
  · unfold rpos
    rw [hyv, hy0v, hzv', hsh]
    push_cast
    omega

/-- RFC 7323 section 5.4 (`recordSegment`'s `tsLastSent` and
`tsClockStart`): with a timestamp sent, the clock's value is recorded and,
on a new tick, the clock's sequence coordinate restarts at the segment's
sequence number, signed (`lift_signed`); the stored value stays within
half a cycle of a 64-bit position. -/
theorem record_clock_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (clock : t.now < TcpSpec.horizon) (s : U32) (stamped : Bool) :
    ∃ v c, rules.record_clock tc s stamped = ok { tc with ts_last_sent := v, ts_clock_start := c } ∧
      seq v = (if stamped then TcpSpec.timestamp t else t.tsLastSent) ∧
      c.val = (if stamped && TcpSpec.timestamp t != t.tsLastSent then
        TcpSpec.liftSeq t.sndNext (seq s) else t.tsClockStart) ∧
      -(2 ^ 31 : Int) ≤ c.val ∧ c.val < 2 ^ 64 + 2 ^ 31 := by
  have hl := r.tsLastSent
  have hc := r.tsClockStart
  have hcr := r.tsClockRange
  have hn := r.sndNext
  unfold spos at hn
  cases stamped with
  | false =>
    refine ⟨tc.ts_last_sent, tc.ts_clock_start, ?_, ?_, ?_, hcr⟩
    · unfold rules.record_clock; rfl
    · simpa using hl
    · simpa using hc
  | true =>
    obtain ⟨w, hw, hwv⟩ := timestamp_spec r clock
    by_cases same : w = tc.ts_last_sent
    · have same' : TcpSpec.timestamp t = t.tsLastSent := by rw [← hwv, ← hl, same]
      refine ⟨w, tc.ts_clock_start, ?_, by simpa using hwv, by simpa [same'] using hc, hcr⟩
      unfold rules.record_clock
      simp only [hw, bind_ok, same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · have diff : TcpSpec.timestamp t ≠ t.tsLastSent := by
        rw [← hwv, ← hl]; exact fun h => same ((seq_eq _ _).mp h)
      obtain ⟨c, hcx, hcv, hlow⟩ := TableProofs.ok_of_spec (lift_signed_spec tc.snd_next s)
      have hrange := TcpSpec.liftSeq_range (tc.snd_next.val : Int) (seq s)
      have hb : tc.snd_next.val < 2 ^ 64 := by scalar_tac
      refine ⟨w, c, ?_, by simpa using hwv, ?_, ?_, ?_⟩
      · unfold rules.record_clock
        have hne : (w != tc.ts_last_sent) = true := by simpa using same
        simp only [hw, bind_ok, hne, ↓reduceIte, hcx]
      · simp only [Bool.true_and, bne_iff_ne, ne_eq, diff, not_false_eq_true,
          ↓reduceIte]
        rw [hcv, hn]
      · omega
      · rw [hcv]; omega

instance : Inhabited types.SackBlock := ⟨⟨0#u32, 0#u32⟩⟩

/-- RFC 2018 section 4: a remembered block is the lifted reported one, on
the receiving side's positions (`rpos`). -/
def SackRel (rcvNext : Int) (x : U64 × U64) (b : types.SackBlock) : Prop :=
  rpos x.1 (TcpSpec.liftSeq rcvNext (seq b.left)) ∧ rpos x.2 (TcpSpec.liftSeq rcvNext (seq b.right))

/-- The loop of `record_sacks`: from slot `i` on, every slot below
`min count 4` gets its lifted block; nothing else of the TCB changes. -/
theorem record_sacks_loop_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (pos : Positions t) (a : Array types.SackBlock 4#usize) (count : Usize) :
    ∀ (d : Nat) (i : Usize) (h : Array (U64 × U64) 4#usize), min count.val 4 - i.val = d →
      i.val ≤ min count.val 4 →
      (∀ k, k < i.val → SackRel t.rcvNext h.val[k]! a.val[k]!) →
      ∃ h', rules.record_sacks_loop { tc with sack_history := h } a i count =
          ok { tc with sack_history := h' } ∧
        ∀ k, k < min count.val 4 → SackRel t.rcvNext h'.val[k]! a.val[k]! := by
  intro d
  induction d with
  | zero =>
    intro i h hd hle done
    refine ⟨h, ?_, fun k hk => done k (by omega)⟩
    unfold rules.record_sacks_loop
    have : ¬ ((i < count) && (i < 4#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro h1 h2
      have : i.val < count.val := h1
      have : i.val < 4 := h2
      omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
  | succ d ih =>
    intro i h hd hle done
    have hi4 : i.val < 4 := by omega
    have hic : i.val < count.val := by omega
    have go : ((i < count) && (i < 4#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hic, hi4⟩
    obtain ⟨b, hb, hbv⟩ := TableProofs.ok_of_spec
      (Array.index_usize_spec a i (by simp; omega))
    obtain ⟨x, hx, hxv⟩ := lift_rcv r pos b.left
    obtain ⟨y, hy, hyv⟩ := lift_rcv r pos b.right
    obtain ⟨h1, hh1, hh1v⟩ := TableProofs.ok_of_spec
      (Array.update_spec h i (x, y) (by simp; omega))
    obtain ⟨i1, hi1, hi1v⟩ := TableProofs.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have i1v : i1.val = i.val + 1 := by rw [hi1v]; rfl
    obtain ⟨h', hrun, hall⟩ := ih i1 h1 (by omega) (by omega) (by
      intro k hk
      rw [hh1v]
      by_cases hk' : k = i.val
      · subst hk'
        have hl : i.val < h.val.length := by simp; omega
        simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl,
          Option.getD_some]
        have e : a.val[i.val]?.getD default = b := by
          have hlen : i.val < a.val.length := by scalar_tac
          rw [hbv, List.getElem?_eq_getElem hlen, Option.getD_some]
        rw [e]
        exact ⟨hxv, hyv⟩
      · simp only [Array.set_val_eq, List.getElem!_eq_getElem?_getD,
          List.getElem?_set_ne (Ne.symm hk')]
        have := done k (by omega)
        simpa only [List.getElem!_eq_getElem?_getD] using this)
    refine ⟨h', ?_, hall⟩
    unfold rules.record_sacks_loop
    simp only [go, ↓reduceIte, hb, hx, hy, hh1, hi1, bind_ok]
    exact hrun

#print axioms record_ack_spec
#print axioms record_clock_spec
#print axioms record_sacks_loop_spec

end TcpEngineRefines
