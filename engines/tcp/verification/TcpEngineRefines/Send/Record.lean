import TcpEngineRefines.Send.RingFind
import TcpEngineRefines.Send.RingOps
import TcpEngineRefines.Send.Lookup
import TcpEngineRefines.Decorate
import TcpEngineRefines.Lift
import TcpEngineRefines.SignedLift
import TcpEngineRefines.TcbReads
import TcpEngineRefines.Receive.Accept
import TcpEngineRefines.Events.Paws
import TcpEngineRefines.DecorateFlags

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
theorem lift_rcv {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t) (rcv : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (s : U32) : ∃ x, control.lift_seq tc.rcv_next s = ok x ∧
      rpos x (TcpSpec.liftSeq t.rcvNext (seq s)) := by
  have hr := r.rcvNext
  unfold rpos at hr
  have low : 2 ^ 32 ≤ tc.rcv_next.val := by have := rcv.1; omega
  have high : tc.rcv_next.val < 2 ^ 63 := by have := rcv.2; omega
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
  obtain ⟨x, hx, hxv⟩ := lift_rcv r ⟨pos.base, pos.rcvHigh⟩ ack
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
    (rcv : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63) (a : Array types.SackBlock 4#usize) (count : Usize) :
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
    obtain ⟨x, hx, hxv⟩ := lift_rcv r rcv b.left
    obtain ⟨y, hy, hyv⟩ := lift_rcv r rcv b.right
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

/-- Every entry of a chain starts at or after its low end and has sequence
space. -/
theorem chain_entries : ∀ (lo hi : Int) (l : List TcpSpec.Sent), TcpSpec.SendReach.Chain lo hi l →
    ∀ s ∈ l, lo ≤ s.start ∧ 0 < s.length
  | _, _, [], _ => by simp
  | lo, hi, s :: rest, ⟨hs, hp, tail⟩ => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, hp⟩
    · have := chain_entries _ _ rest tail x hx
      omega

theorem forall2_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ {j : Nat} (h1 : j < l1.length) (h2 : j < l2.length), R l1[j] l2[j]
  | _, _, .nil, _, h1, _ => absurd h1 (by simp)
  | _, _, .cons r rest, j, h1, h2 => by
    cases j with
    | zero => exact r
    | succ k => exact forall2_getElem rest (by simpa using h1) (by simpa using h2)

/-- A view with the same records in another order is the same view. -/
theorem sentView_perm {q : send.SentRing SENT} {base : Int} {text : List UInt8}
    {out : List TcpSpec.Sent} {l l' : List (UInt32 × TcpSpec.Tick × Int)}
    (v : SentView q base text out l) (perm : l.Perm l') : SentView q base text out l' :=
  { v with
    stamps := fun h => by rw [← perm.mem_iff]; exact v.stamps h
    keyed := (perm.map _).nodup_iff.mp v.keyed }

/-- RFC 7323 section 4 (`recordSegment`'s `tsHistory`): `stamp_entry`
stamps the queue entry holding the segment's end with the segment's
timestamp (or clears its stamp), keyed by the entry's end, exactly as the
spec records it under `entryEnd`; nothing else changes. -/
theorem stamp_entry_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    {base : Int} {text : List UInt8} (r : TcbRel s.tcb t)
    (sv : SentView s.sent base text t.outstanding (liveStamps t))
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding) (hlo : t.sndUna ≤ lo)
    (hhi : hi < 2 ^ 64) (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (short : (segment W.view p).data.length < 2 ^ 33)
    (rst : (segment W.view p).rst = false)
    (sent : 0 < TcpSpec.segmentLength (segment W.view p) → 2 ^ 32 ≤ t.sndNext)
    (high : t.sndNext < 2 ^ 63) :
    ∃ sr, rules.TcpConnection.stamp_entry W.asRef W.asMut W.clone W.services s p = ok { s with sent := sr } ∧
      SentView sr base text t.outstanding
        (liveStamps (TcpSpec.recordSegment t (segment W.view p))) := by
  have hn := r.sndNext
  have hu := r.sndUna
  have hnow := r.now
  unfold spos at hn hu
  have live_eq : liveStamps (TcpSpec.recordSegment t (segment W.view p)) =
      (TcpSpec.recordSegment t (segment W.view p)).tsHistory.filter
        (fun h => decide (t.sndUna < h.2.2)) := rfl
  obtain ⟨n, hnx, hnv⟩ := segment_length_spec W p exact
  rw [longText_short short] at hnv
  have hlen : n.val = TcpSpec.segmentLength (segment W.view p) := by
    rw [hnv]; rfl
  -- The spec's history when the record is unchanged.
  have same : ∀ (k : (TcpSpec.recordSegment t (segment W.view p)).tsHistory = t.tsHistory),
      SentView s.sent base text t.outstanding
        (liveStamps (TcpSpec.recordSegment t (segment W.view p))) := by
    intro k
    rw [live_eq, k]
    exact sv
  by_cases zero : n.val = 0
  · refine ⟨s.sent, ?_, same (by simp [TcpSpec.recordSegment, rst, ← hlen, zero])⟩
    unfold rules.TcpConnection.stamp_entry
    have : ¬ n > 0#u64 := by intro h; have : 0 < n.val := h; omega
    simp only [hnx, bind_ok, this, ↓reduceIte]
  have pos' : 0 < TcpSpec.segmentLength (segment W.view p) := by omega
  have low := sent pos'
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (lift_seq_spec s.tcb.snd_next p.seq (by omega) (by omega))
  rw [hn] at hiv
  have hrange := TcpSpec.liftSeq_range t.sndNext (seq p.seq)
  have hnb : n.val < 2 ^ 33 + 2 := by
    rw [hlen]; unfold TcpSpec.segmentLength; split <;> split <;> omega
  obtain ⟨e, he, hev⟩ := add_ok i n (by omega)
  have hpos : n > 0#u64 := by show 0 < n.val; omega
  have endv : (e.val : Int) = TcpSpec.liftSeq t.sndNext (segment W.view p).seq +
      TcpSpec.segmentLength (segment W.view p) := by
    rw [hev]; push_cast; rw [hiv, hlen]; rfl
  have ents := chain_entries _ _ _ chain
  have hchain := (chain_contig _ _ _ chain).2
  by_cases above : s.tcb.snd_una < e
  swap
  · -- At or below SND.UNA: no entry holds the end.
    have hea : (e.val : Int) ≤ t.sndUna := by
      have : ¬ s.tcb.snd_una.val < e.val := above
      omega
    have none : TcpSpec.entryEnd t (TcpSpec.liftSeq t.sndNext (segment W.view p).seq +
        TcpSpec.segmentLength (segment W.view p)) = none := by
      unfold TcpSpec.entryEnd
      rw [Option.map_eq_none_iff, List.find?_eq_none]
      intro x hx
      have := ents x hx
      simp only [decide_eq_true_eq, not_and, not_le]
      intro hlt
      omega
    refine ⟨s.sent, ?_, same (by simp only [TcpSpec.recordSegment, rst, Bool.false_or, none, ite_self])⟩
    unfold rules.TcpConnection.stamp_entry
    simp only [hnx, bind_ok, hpos, ↓reduceIte, hi, he, above]
  obtain ⟨o, ho, hov⟩ := find_holding_spec sv chain hhi e
  have hfind := List.find?_eq_bind_findIdx?_getElem? (xs := t.outstanding)
    (p := fun x => decide (x.start < (e.val : Int) ∧ (e.val : Int) ≤ x.start + x.length))
  cases o with
  | none =>
    have none : TcpSpec.entryEnd t (TcpSpec.liftSeq t.sndNext (segment W.view p).seq +
        TcpSpec.segmentLength (segment W.view p)) = none := by
      unfold TcpSpec.entryEnd
      rw [← endv, hfind, ← hov]
      rfl
    refine ⟨s.sent, ?_, same (by simp only [TcpSpec.recordSegment, rst, Bool.false_or, none, ite_self])⟩
    unfold rules.TcpConnection.stamp_entry
    simp only [hnx, bind_ok, hpos, ↓reduceIte, hi, he, above, ho]
  | some j =>
    have hfi : t.outstanding.findIdx?
        (fun x => decide (x.start < (e.val : Int) ∧ (e.val : Int) ≤ x.start + x.length)) =
        some j.val := by rw [← hov]; rfl
    have jo : j.val < t.outstanding.length := (List.findIdx?_eq_some_iff_getElem.mp hfi).1
    have lens := sv.entries.length_eq
    have hjl : j.val < s.sent.len.val := by
      rw [← ringEntries_length s.sent sv.len, lens]; exact jo
    obtain ⟨old, -, hold⟩ := get_spec s.sent sv.head sv.len j hjl
    have hrel : SentRel base text old t.outstanding[j.val] := by
      rw [List.getElem?_eq_some_iff] at hold
      obtain ⟨hjr, hold⟩ := hold
      rw [← hold]
      exact forall2_getElem sv.entries hjr jo
    let stamp : Option (U32 × U64) := p.options.timestamps.map (fun ts => (ts.value, s.tcb.now))
    have hrel' : SentRel base text { old with ts := stamp } t.outstanding[j.val] := by
      cases hrel; constructor <;> assumption
    obtain ⟨q', hset, -, -, hview⟩ := sent_stamp_spec s.sent base text t.outstanding (liveStamps t) sv
      (ends_nodup sv chain) j old hold stamp t.outstanding[j.val] hrel'
    refine ⟨q', ?_, ?_⟩
    · unfold rules.TcpConnection.stamp_entry
      simp only [hnx, bind_ok, hpos, ↓reduceIte, hi, he, above, ho]
      split
      · rename_i heq
        simp only [stamp, heq, Option.map_none] at hset
        simp only [bind_ok, hset]
      · rename_i ts heq
        simp only [stamp, heq, Option.map_some] at hset
        simp only [bind_ok, hset]
    · rw [List.set_getElem_self] at hview
      apply sentView_perm hview
      have key : (sentEnd old : Int) = t.outstanding[j.val].start + t.outstanding[j.val].length :=
        sentEnd_rel hrel
      have found : TcpSpec.entryEnd t (TcpSpec.liftSeq t.sndNext (segment W.view p).seq +
          TcpSpec.segmentLength (segment W.view p)) = some (sentEnd old : Int) := by
        unfold TcpSpec.entryEnd
        rw [← endv, hfind, hfi, key]
        simp [List.getElem?_eq_getElem jo]
      have kpos := ents _ (List.getElem_mem jo)
      have una_key : t.sndUna < (sentEnd old : Int) := by rw [key]; omega
      have nz : ¬ ((segment W.view p).rst || decide (TcpSpec.segmentLength (segment W.view p) = 0)) =
          true := by
        simp only [rst, Bool.false_or, decide_eq_true_eq]; omega
      have htsh : (TcpSpec.recordSegment t (segment W.view p)).tsHistory =
          (((segment W.view p).timestamps.toList.map (fun v => (v.1, t.now, (sentEnd old : Int)))) ++
            t.tsHistory.filter (fun h => h.2.2 != (sentEnd old : Int))).filter
            (fun h => decide (t.sndUna < h.2.2)) := by
        show (if _ then _ else _) = _
        simp only [nz, Bool.false_eq_true, ↓reduceIte]
        rw [found]
      have hA : (((segment W.view p).timestamps.toList.map
          (fun v => (v.1, t.now, (sentEnd old : Int))))).filter
            (fun h => decide (t.sndUna < h.2.2)) = stampOf { old with ts := stamp } := by
        rw [segment_timestamps_eq]
        simp only [stampOf, stamp]
        cases p.options.timestamps with
        | none => rfl
        | some ts =>
          simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
            List.filter_cons, una_key, decide_true, ↓reduceIte, List.filter_nil, hnow]
          rfl
      have hB : (t.tsHistory.filter (fun h => h.2.2 != (sentEnd old : Int))).filter
            (fun h => decide (t.sndUna < h.2.2)) =
          (liveStamps t).filter (fun h => decide (h.2.2 ≠ (sentEnd { old with ts := stamp } : Int))) := by
        unfold liveStamps
        rw [List.filter_filter, List.filter_filter]
        congr 1
        funext h
        simp only [ne_eq]
        rw [Bool.and_comm]
        rfl
      rw [live_eq, htsh, List.filter_filter]
      simp only [Bool.and_self]
      rw [List.filter_append, hA, hB]
      exact List.perm_append_comm
/-- RFC 2018 section 4 (`recordSegment`'s `sackHistory`): `record_sacks`
remembers the first `min sack_len 4` blocks, lifted on the receiving
side's positions, and nothing else of the TCB changes. -/
theorem record_sacks_spec {tc : control.Tcb} {t : TcpSpec.Tcb} (r : TcbRel tc t)
    (rcv : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63) (o : types.Options) :
    ∃ h len, rules.record_sacks tc o = ok { tc with sack_history := h, sack_history_len := len } ∧
      len.val ≤ 4 ∧
      List.Forall₂ (fun x p => rpos x.1 p.1 ∧ rpos x.2 p.2) (h.val.take len.val)
        (((o.sack.val.take o.sack_len.val).map sackBlock).map
          (fun b => (TcpSpec.liftSeq t.rcvNext b.left, TcpSpec.liftSeq t.rcvNext b.right))) := by
  have hc : (UScalar.cast .Usize o.sack_len : Usize).val = o.sack_len.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := o.sack_len.hBounds; scalar_tac)
  obtain ⟨h, hrun, hall⟩ := record_sacks_loop_spec r rcv o.sack (UScalar.cast .Usize o.sack_len)
    _ 0#usize tc.sack_history rfl (by simp) (fun k hk => absurd hk (by simp))
  rw [hc] at hall
  have hl4 : o.sack.val.length = 4 := by scalar_tac
  have hh4 : h.val.length = 4 := by scalar_tac
  let len : Usize := if (UScalar.cast .Usize o.sack_len : Usize) < 4#usize
    then UScalar.cast .Usize o.sack_len else 4#usize
  have hlen : len.val = min o.sack_len.val 4 := by
    simp only [len]
    split
    · rename_i lt
      have : o.sack_len.val < 4 := by have : (UScalar.cast .Usize o.sack_len : Usize).val < 4 := lt; omega
      rw [hc]; omega
    · rename_i ge
      have : ¬ o.sack_len.val < 4 := by
        intro h'; apply ge; show (UScalar.cast .Usize o.sack_len : Usize).val < 4; omega
      simp; omega
  refine ⟨h, len, ?_, by rw [hlen]; omega, ?_⟩
  · unfold rules.record_sacks
    simp only [lift, bind_ok]
    rw [show ({ tc with sack_history := tc.sack_history } : control.Tcb) = tc from rfl] at hrun
    rw [hrun]
    simp only [bind_ok, len]
    split <;> rfl
  · rw [List.forall₂_iff_get]
    refine ⟨by simp [hlen, hl4, hh4], ?_⟩
    intro k h1 h2
    have hk : k < min o.sack_len.val 4 := by simpa [hh4, hlen] using h1
    have := hall k hk
    simp only [SackRel, List.getElem!_eq_getElem?_getD] at this
    simp only [List.get_eq_getElem, List.getElem_take, List.getElem_map]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    exact this

/-- RFC 2018 section 4: the history the spec records from an ACK's view is
its first `sack_len` blocks, lifted about RCV.NXT. -/
theorem recordSegment_sackHistory (view : B → Slice U8) (t : TcpSpec.Tcb) (p : types.Segment B)
    (c : (!(segment view p).rst && !(segment view p).syn && (segment view p).ack.isSome) = true) :
    (TcpSpec.recordSegment t (segment view p)).sackHistory =
      ((p.options.sack.val.take p.options.sack_len.val).map sackBlock).map
        (fun b => (TcpSpec.liftSeq t.rcvNext b.left, TcpSpec.liftSeq t.rcvNext b.right)) := by
  simp only [TcpSpec.recordSegment, c, ↓reduceIte]
  rcases p with ⟨sq, ak, fl, wn, ur, ⟨mss, ws, ts, sp, sack, len⟩, pl⟩
  simp only [segment, options]
  cases mss <;> cases ws <;> cases ts <;> cases sp <;>
    by_cases h : len.val = 0 <;> simp [h]

theorem cwr_bit : ∀ x : Fin 256, ((x.val &&& 128) != 0) = x.val.testBit 7 := by decide +kernel

/-- `has(flags, CWR)` reads the CWR bit (bit 7). -/
theorem has_cwr (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.CWR = ok (f.val.testBit 7) := by
  rw [flag_consts.2.1, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := cwr_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

/-- RFC 7323 sections 2.4, 4.3, 4.1 and 5.4, RFC 2018 section 4, RFC 3168
section 6.1.2, both sides: `record_segment` returns normally, changes only
the TCB and the retransmission queue, and the engine after it holds
`TcpSpec.recordSegment` of the decorated segment's view.

Premises beyond `Body`: `Positions` (RCV.NXT and the window shift), the
queue's chain from SND.UNA (`SendReach`), SND.NXT below `2^63` and, for a
segment with sequence space that is not a reset, at least `2^32` (where
the engine's sending positions start); the segment's text exact and below
`2^33` octets. -/
theorem record_segment_spec (W : World B S)
    {s : TcpConnection B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {t : TcpSpec.Tcb}
    (body : Body W s t) (pos : Positions t)
    {lo hi : Int} (chain : TcpSpec.SendReach.Chain lo hi t.outstanding) (hlo : t.sndUna ≤ lo)
    (hhi : hi < 2 ^ 64) (p : types.Segment B) (exact : PayloadExact W.view p.payload)
    (short : (segment W.view p).data.length < 2 ^ 33)
    (sent : (segment W.view p).rst = false → 0 < TcpSpec.segmentLength (segment W.view p) →
      2 ^ 32 ≤ t.sndNext)
    (high : t.sndNext < 2 ^ 63) :
    ∃ tc sr, rules.TcpConnection.record_segment W.asRef W.asMut W.clone W.services s p =
        ok { s with tcb := tc, sent := sr } ∧
      Body W { s with tcb := tc, sent := sr } (TcpSpec.recordSegment t (segment W.view p)) := by
  obtain ⟨base, text, rv, sv, hun, hut, htext, shape⟩ := body.send
  have r := body.tcb
  have hrs : (segment W.view p).rst = p.flags.val.testBit 2 := rfl
  have hsy : (segment W.view p).syn = p.flags.val.testBit 1 := rfl
  have hcw : (segment W.view p).header.flags.cwr = p.flags.val.testBit 7 := rfl
  have hw : (segment W.view p).window = p.window.val := half_val p.window
  -- Step 1: the ACK part.
  have step1 : ∃ tc1 : control.Tcb,
      (if (¬ p.flags.val.testBit 2) && p.flags.val.testBit 4 then
        (do let t ← rules.record_ack s.tcb p.ack p.window (p.flags.val.testBit 1)
            ok { s with tcb := t })
       else ok s) = ok { s with tcb := tc1 } ∧
      TcbRel tc1 { t with
        lastAckSent := (TcpSpec.recordSegment t (segment W.view p)).lastAckSent,
        maxRcvRight := (TcpSpec.recordSegment t (segment W.view p)).maxRcvRight } := by
    by_cases c : ((¬ p.flags.val.testBit 2) && p.flags.val.testBit 4) = true
    · obtain ⟨x, y, hxy, hx, hy⟩ := record_ack_spec r pos p.ack p.window (p.flags.val.testBit 1)
      refine ⟨{ s.tcb with max_rcv_right := y, last_ack_sent := x },
        by simp only [c, ↓reduceIte, hxy, bind_ok], ?_⟩
      have c' : p.flags.val.testBit 2 = false ∧ p.flags.val.testBit 4 = true := by
        simpa using c
      have hack : (segment W.view p).ack = some (seq p.ack) := by
        simp only [TcpSpec.Segment.ack, segment, flags, c'.2]; rfl
      have e1 : (TcpSpec.recordSegment t (segment W.view p)).lastAckSent =
          TcpSpec.liftSeq t.rcvNext (seq p.ack) := by
        simp only [TcpSpec.recordSegment, hrs, c'.1, hack, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some]
      have e2 : (TcpSpec.recordSegment t (segment W.view p)).maxRcvRight =
          max t.maxRcvRight (TcpSpec.liftSeq t.rcvNext (seq p.ack) +
            ((p.window.val * 2 ^ (if p.flags.val.testBit 1 then 0 else t.receiveScale) : Nat) : Int)) := by
        simp only [TcpSpec.recordSegment, hrs, c'.1, hack, hsy, hw, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some]
      exact { r with lastAckSent := e1 ▸ hx, maxRcvRight := e2 ▸ hy }
    · refine ⟨s.tcb, by simp only [c, Bool.false_eq_true, ↓reduceIte], ?_⟩
      have c' : p.flags.val.testBit 2 = true ∨ p.flags.val.testBit 4 = false := by
        cases h2 : p.flags.val.testBit 2
        · right; simpa [h2] using c
        · left; rfl
      have keep : (TcpSpec.recordSegment t (segment W.view p)).lastAckSent = t.lastAckSent ∧
          (TcpSpec.recordSegment t (segment W.view p)).maxRcvRight = t.maxRcvRight := by
        rcases c' with h | h
        · simp [TcpSpec.recordSegment, hrs, h]
        · have hn : (segment W.view p).ack = none := by
            simp only [TcpSpec.Segment.ack, segment, flags, h]; rfl
          simp [TcpSpec.recordSegment, hn]
      rw [keep.1, keep.2]
      exact r
  have clock := body.clock
  obtain ⟨tc1, h1, r1⟩ := step1
  -- Step 2: the entry's stamp.
  have step2 : ∃ sr, (if p.flags.val.testBit 2 then ok { s with tcb := tc1 } else
      rules.TcpConnection.stamp_entry W.asRef W.asMut W.clone W.services { s with tcb := tc1 } p) =
        ok { s with tcb := tc1, sent := sr } ∧
      SentView sr base text t.outstanding (liveStamps (TcpSpec.recordSegment t (segment W.view p))) := by
    by_cases c : p.flags.val.testBit 2 = true
    · refine ⟨s.sent, by simp only [c, ↓reduceIte], ?_⟩
      have e : (TcpSpec.recordSegment t (segment W.view p)).tsHistory = t.tsHistory := by
        simp [TcpSpec.recordSegment, hrs, c]
      unfold liveStamps
      rw [e]
      exact sv
    · have c' : (segment W.view p).rst = false := by rw [hrs]; simpa using c
      obtain ⟨sr, hsr, hv⟩ := stamp_entry_spec W (s := { s with tcb := tc1 }) r1 sv chain hlo hhi p
        exact short c' (sent c') high
      exact ⟨sr, by simp only [c, Bool.false_eq_true, ↓reduceIte]; exact hsr, hv⟩
  obtain ⟨sr, h2, sv'⟩ := step2
  -- Step 3: the timestamp clock.
  obtain ⟨v, cs, h3, hv, hcs, hcr⟩ := record_clock_spec r1 clock p.seq
    (core.option.Option.is_some p.options.timestamps)
  have hsome : core.option.Option.is_some p.options.timestamps =
      (segment W.view p).timestamps.isSome := by
    rw [segment_timestamps]; cases p.options.timestamps <;> rfl
  have e3 : (TcpSpec.recordSegment t (segment W.view p)).tsLastSent =
      (if core.option.Option.is_some p.options.timestamps then TcpSpec.timestamp t else t.tsLastSent) := by
    rw [hsome]; rfl
  have e4 : (TcpSpec.recordSegment t (segment W.view p)).tsClockStart =
      (if core.option.Option.is_some p.options.timestamps && TcpSpec.timestamp t != t.tsLastSent then
        TcpSpec.liftSeq t.sndNext (seq p.seq) else t.tsClockStart) := by
    rw [hsome]; rfl
  have r2 : TcbRel { tc1 with ts_last_sent := v, ts_clock_start := cs }
      { t with
        lastAckSent := (TcpSpec.recordSegment t (segment W.view p)).lastAckSent,
        maxRcvRight := (TcpSpec.recordSegment t (segment W.view p)).maxRcvRight,
        tsLastSent := (TcpSpec.recordSegment t (segment W.view p)).tsLastSent,
        tsClockStart := (TcpSpec.recordSegment t (segment W.view p)).tsClockStart } :=
    { r1 with tsLastSent := e3 ▸ hv, tsClockStart := e4 ▸ hcs, tsClockRange := hcr }
  -- Step 4: the SACK history.
  have step4 : ∃ tc3, (if ((¬ p.flags.val.testBit 2) && (¬ p.flags.val.testBit 1)) &&
        p.flags.val.testBit 4 then rules.record_sacks { tc1 with ts_last_sent := v, ts_clock_start := cs }
          p.options
      else ok { tc1 with ts_last_sent := v, ts_clock_start := cs }) = ok tc3 ∧
      TcbRel tc3 { t with
        lastAckSent := (TcpSpec.recordSegment t (segment W.view p)).lastAckSent,
        maxRcvRight := (TcpSpec.recordSegment t (segment W.view p)).maxRcvRight,
        tsLastSent := (TcpSpec.recordSegment t (segment W.view p)).tsLastSent,
        tsClockStart := (TcpSpec.recordSegment t (segment W.view p)).tsClockStart,
        sackHistory := (TcpSpec.recordSegment t (segment W.view p)).sackHistory } := by
    by_cases c : (((¬ p.flags.val.testBit 2) && (¬ p.flags.val.testBit 1)) && p.flags.val.testBit 4) = true
    · obtain ⟨h, len, hs, hlen, hrel⟩ := record_sacks_spec r2 ⟨pos.base, pos.rcvHigh⟩ p.options
      refine ⟨_, by simp only [c, ↓reduceIte]; exact hs, ?_⟩
      have c' : (!(segment W.view p).rst && !(segment W.view p).syn &&
          (segment W.view p).ack.isSome) = true := by
        rw [hrs, hsy, segment_ack]; simpa using c
      have e5 := recordSegment_sackHistory W.view t p c'
      exact { r2 with sackHistoryLen := hlen, sackHistory := e5 ▸ hrel }
    · refine ⟨{ tc1 with ts_last_sent := v, ts_clock_start := cs }, by simp only [c, Bool.false_eq_true, ↓reduceIte], ?_⟩
      have c' : (!(segment W.view p).rst && !(segment W.view p).syn &&
          (segment W.view p).ack.isSome) = false := by
        rw [hrs, hsy, segment_ack]; simpa using c
      have e5 : (TcpSpec.recordSegment t (segment W.view p)).sackHistory = t.sackHistory := by
        simp only [TcpSpec.recordSegment, c', Bool.false_eq_true, ↓reduceIte]
      rw [e5]
      exact r2
  obtain ⟨tc3, h4, r3⟩ := step4
  have e6 : (TcpSpec.recordSegment t (segment W.view p)).cwrPending =
      (t.cwrPending && !p.flags.val.testBit 7) := rfl
  have rF : TcbRel { tc3 with cwr_pending := tc3.cwr_pending && ¬ p.flags.val.testBit 7 }
      (TcpSpec.recordSegment t (segment W.view p)) :=
    { r3 with cwrPending := by rw [e6, r3.cwrPending]; rfl }
  refine ⟨{ tc3 with cwr_pending := tc3.cwr_pending && ¬ p.flags.val.testBit 7 }, sr, ?_, ?_⟩
  · unfold rules.TcpConnection.record_segment
    simp only [has_rst, has_syn, has_ack, has_cwr, bind_ok, h1, h2, h3, h4]
  · exact {
      tcb := rF
      window := ⟨body.window.shape, body.window.runs, body.window.next, body.window.ready,
        body.window.held⟩
      send := ⟨base, text, rv, sv', hun, hut, htext,
        ⟨shape.cursor, shape.packed, shape.fin, shape.quiet⟩⟩
      gather := body.gather
      board := ⟨body.board.words, body.board.span, body.board.una, body.board.marked,
        body.board.clear, body.board.count⟩
      deferredLen := body.deferredLen
      deferredFull := body.deferredFull
      deferred := body.deferred
      deferredExact := body.deferredExact
      retained := body.retained
      retainedExact := body.retainedExact
      retainedFormed := body.retainedFormed
      options := body.options
      sentCapacity := body.sentCapacity
      clock := body.clock
      recvFits := body.recvFits
      sackFits := body.sackFits }
#print axioms record_ack_spec
#print axioms record_clock_spec
#print axioms record_sacks_loop_spec
#print axioms record_sacks_spec
#print axioms recordSegment_sackHistory
#print axioms stamp_entry_spec
#print axioms record_segment_spec

end TcpEngineRefines
