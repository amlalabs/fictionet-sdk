import TcpEngineRefines.Send.AddFold
import TcpEngineRefines.Send.Cut
import TcpEngineRefines.Send.Shift
import TcpEngineRefines.Send.Acknowledge
import TcpEngineRefines.Send.Release
import TcpEngineRefines.Timers.TakeSample
import TcpEngineRefines.Timers.Rto
import TcpEngineRefines.Send.Record
import TcpEngineRefines.Events.Flush

/-! # The leaves of an acknowledgment (RFC 9293 section 3.10.7.4, fifth step)

The functions `ack_advance` and `receive_ack` call, each against its spec
function: `offered_window` (`offeredWindow`), `is_duplicate_ack`
(`isDuplicateAck`), `acked_text` (`ackedText`), `ack_before` (the state
before `ackAdvance`, `AckBeforeRel`), `take_ack` (`takeAck` below),
`react_ecn` (`reactEcn`), `ack_window` (`ackWindow`) and `ack_fin`
(`ackFin`). `sack_blocks` is in `Send/SackBlocks.lean`.

## `take_ack`

`take_ack` is the advancing half of `ack_advance`: the timestamp sample
(RFC 7323 section 4, RFC 6298 section 3), then SND.UNA moves to the ACK,
the scoreboard drops the acknowledged positions, the retransmission queue
drops what the ACK covers and trims the entry it covers in part, the send
buffer releases the acknowledged octets, and an urgent pointer at or below
the ACK goes. The spec does the same in `ackAdvance`'s advancing branch;
`takeAck` is that branch less the congestion state and `sackReported`,
which `ack_advance` sets after it.

- `takeTimestampSample_frame`: the sample changes only `rtt` and `timing`.
- `release_count`: on the retained text the release drops exactly the
  octets the cut drops (`cut_text`), also when the ACK covers our FIN.
- `take_ack_mid`: `take_ack`, in the middle of an event, is `takeAck`.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_tcp fictionet_core

namespace TcpEngineRefines

variable {B S : Type} {SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

/-- `takeSample` changes only the RTT estimator and the timing. -/
theorem takeSample_frame (t : TcpSpec.Tcb) (ack : Int) :
    ∃ rtt timing, TcpSpec.takeSample t ack = { t with rtt, timing } := by
  unfold TcpSpec.takeSample
  dsimp only
  split
  · split_ifs
    · exact ⟨_, _, rfl⟩
    · exact ⟨t.rtt, t.timing, rfl⟩
  · exact ⟨t.rtt, t.timing, rfl⟩

/-- `takeTimestampSample` changes only the RTT estimator and the timing. -/
theorem takeTimestampSample_frame (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int) :
    ∃ rtt timing, TcpSpec.takeTimestampSample t p ack = { t with rtt, timing } := by
  unfold TcpSpec.takeTimestampSample
  split_ifs
  · exact ⟨t.rtt, t.timing, rfl⟩
  · exact takeSample_frame t ack
  · split
    · exact takeSample_frame t ack
    · split
      · exact takeSample_frame t ack
      · exact ⟨_, _, rfl⟩

/-- RFC 9293 section 3.10.7.4 (`ackAdvance`'s advancing branch, less the
congestion state and `sackReported`). -/
def takeAck (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int) : TcpSpec.Tcb :=
  { TcpSpec.takeTimestampSample t p ack with
    sndUna := ack, peerSacks := t.peerSacks.filter (fun b => decide (ack < b.2)),
    outstanding := TcpSpec.SendReach.cut ack t.outstanding,
    sndUp := t.sndUp.filter (fun up => decide (ack < up)),
    tsHistory := t.tsHistory.filter (fun h => decide (ack < h.2.2)) }

/-- From the ACK on, the ranges `takeAck` keeps cover what the old ones did. -/
theorem covered_takeAck (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int)
    (lo : t.sndUna ≤ ack) (q : Int) (hq : ack ≤ q) :
    covered (TcpSpec.currentBoard (takeAck t p ack)) q ↔ covered (TcpSpec.currentBoard t) q := by
  obtain ⟨rtt, timing, he⟩ := takeTimestampSample_frame t p ack
  unfold covered TcpSpec.currentBoard takeAck
  rw [he]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨b, ⟨⟨hb, -⟩, h1, h2⟩, h3, h4⟩
    exact ⟨b, ⟨hb, by omega, h2⟩, h3, h4⟩
  · rintro ⟨b, ⟨hb, h1, h2⟩, h3, h4⟩
    exact ⟨b, ⟨⟨hb, by omega⟩, by omega, h2⟩, h3, h4⟩

/-- The records `takeAck` keeps above its SND.UNA are the old live ones
above the ACK. -/
theorem liveStamps_takeAck (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int)
    (lo : t.sndUna ≤ ack) :
    liveStamps (takeAck t p ack) = (liveStamps t).filter (fun h => decide (ack < h.2.2)) := by
  obtain ⟨rtt, timing, he⟩ := takeTimestampSample_frame t p ack
  unfold liveStamps takeAck
  rw [he]
  simp only [List.filter_filter]
  apply List.filter_congr
  intro h _
  simp only [Bool.and_self]
  by_cases h1 : ack < h.2.2
  · simp [h1, show t.sndUna < h.2.2 by omega]
  · simp [h1]

/-- On the retained text, `Ranges::release ack` drops the octets the cut
of the queue drops: up to the ACK, and never the unsent text (an ACK of
our FIN comes only once no unsent text is left). -/
theorem release_count {base : Int} {text : List UInt8} {t : TcpSpec.Tcb}
    (shape : SendShape base text t) (htext : text = t.outstanding.flatMap (·.data) ++ t.unsent)
    (holds : TcpSpec.holdsSequence t.state = true) (ack : Int) (hi : ack ≤ t.sndNext) :
    min text.length (ack - base).toNat =
      min (t.outstanding.flatMap (·.data)).length (ack - base).toNat := by
  have c := shape.cursor holds
  rw [htext, List.length_append] at c ⊢
  by_cases hf : t.finSeq.isSome = true
  · have e := (shape.fin hf).2
    rw [e] at c ⊢
    simp
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero] at c
    push_cast at c
    omega

/-- Dropping a prefix of `k` keeps a tail of `u` when they fit. -/
theorem drop_tail {α : Type} (l : List α) (k u : Nat) (h : k + u ≤ l.length) :
    l.drop (l.length - u) = (l.drop k).drop ((l.drop k).length - u) := by
  rw [List.drop_drop, List.length_drop]
  congr 1
  omega

/-- RFC 9293 section 3.10.7.4: `take_ack`, from SND.UNA to a new
cumulative ACK, is `takeAck`: the sample, SND.UNA, the scoreboard, the
retransmission queue, the send buffer and the urgent pointer. -/
theorem take_ack_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (chain : TcpSpec.SendReach.Chain t.sndUna t.sndNext t.outstanding)
    (holds : TcpSpec.holdsSequence t.state = true) (hnext : t.sndNext < 2 ^ 64)
    (stale : ∀ h ∈ t.tsHistory, h.2.2 ≤ t.sndUna → t.sndUna = t.sndNext)
    (p : types.Segment B) (ack : U64) (lo : t.sndUna < ack.val) (hi : (ack.val : Int) ≤ t.sndNext) :
    ∃ s', rules.Tcp.take_ack W.asRef W.asMut W.clone W.services s p s.tcb.snd_una ack = ok s' ∧
      Mid W s' a (takeAck t (segment W.view p) ack.val) rel fx := by
  have una0 : (s.tcb.snd_una.val : Int) = t.sndUna := mid.body.tcb.sndUna
  obtain ⟨s1, h1, mid1⟩ := take_timestamp_sample_mid W mid chain hnext stale p ack hi
  obtain ⟨rtt, timing, he⟩ := takeTimestampSample_frame t (segment W.view p) ack.val
  rw [he] at mid1
  have b1 := mid1.body
  have r1 := b1.tcb
  have una1 : (s1.tcb.snd_una.val : Int) = t.sndUna := r1.sndUna
  have hW : 0 < SACK_WORDS.val := by have := b1.sackFits; omega
  -- The scoreboard.
  obtain ⟨pb, hpb, bvu⟩ := boardView_remove (u := takeAck t (segment W.view p) ack.val) b1.board
    hW s.tcb.snd_una ack (by rw [una0]) (by simp [takeAck])
    (by simp [takeAck, he]) (by simp only [takeAck, he]; omega) (by simp only [takeAck, he]; omega)
    (fun q q1 q2 => by
      have := covered_takeAck t (segment W.view p) ack.val (by omega) q (by simpa [takeAck] using q1)
      unfold TcpSpec.currentBoard at this ⊢
      simpa [he] using this)
  -- The queue and the send buffer.
  obtain ⟨base, text, rv, sv, hu, hu2, htext, shape⟩ := b1.send
  have out1 : ({ t with rtt, timing } : TcpSpec.Tcb).outstanding = t.outstanding := rfl
  obtain ⟨q', hq', sv'⟩ := sent_acknowledge_spec s1.sent base text t.outstanding _ sv chain hnext ack
  obtain ⟨r', hr', rv', hg⟩ := ranges_release_spec W s1.ranges base text rv ack
  have hk := release_count shape htext holds ack.val hi
  have packed : Packed base t.outstanding := shape.packed
  obtain ⟨ctext, cpacked⟩ := cut_text ack.val base t.sndUna t.sndNext t.outstanding packed chain
    (by omega) hi
  set k := min text.length ((ack.val : Int) - base).toNat with hkdef
  have after : ∀ e ∈ ringEntries q', base + k ≤ (textStart e : Int) := by
    intro e he'
    obtain ⟨sp, hsp, rsp⟩ := forall2_mem sv'.entries he'
    have pl := packed_le _ _ cpacked sp hsp
    have st : (textStart e : Int) = sp.start + (if sp.syn then 1 else 0) := by
      unfold textStart; rw [← rsp.syn]; have := rsp.start; unfold spos at this
      cases e.syn <;> simp <;> omega
    rw [hk, st]; exact pl
  have sv'' := sentView_shift k sv' after
  have hk4 : k ≤ (t.outstanding.flatMap (·.data)).length := by
    rw [hk]; exact min_le_left _ _
  have hlen : text.length = (t.outstanding.flatMap (·.data)).length + t.unsent.length := by
    rw [htext, List.length_append]
  -- The urgent pointer.
  let up' : Option U64 := match s1.tcb.snd_up with
    | none => none
    | some up => if ack < up then some up else none
  let tc' : control.Tcb := { s1.tcb with snd_una := ack, snd_up := up' }
  let s' : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER :=
    { s1 with tcb := tc', sent := q', ranges := r', peer := pb }
  have hrun : rules.Tcp.take_ack W.asRef W.asMut W.clone W.services s p s.tcb.snd_una ack =
      ok s' := by
    unfold rules.Tcp.take_ack
    simp only [h1, hpb, hq', hr', bind_ok]
    cases hup : s1.tcb.snd_up with
    | none => simp [s', tc', up', hup]
    | some up => by_cases hlt : ack < up <;> simp [s', tc', up', hup, hlt]
  refine ⟨_, hrun, ?_⟩
  have hu' : takeAck t (segment W.view p) ack.val =
      { ({ t with rtt, timing } : TcpSpec.Tcb) with
        sndUna := ack.val, peerSacks := t.peerSacks.filter (fun b => decide ((ack.val : Int) < b.2)),
        outstanding := TcpSpec.SendReach.cut ack.val t.outstanding,
        sndUp := t.sndUp.filter (fun up => decide ((ack.val : Int) < up)),
        tsHistory := t.tsHistory.filter (fun h => decide ((ack.val : Int) < h.2.2)) } := by
    unfold takeAck; rw [he]
  have live := liveStamps_takeAck t (segment W.view p) ack.val (by omega)
  rw [hu'] at bvu live ⊢
  have tcbr : TcbRel tc'
      { ({ t with rtt, timing } : TcpSpec.Tcb) with
        sndUna := ack.val, peerSacks := t.peerSacks.filter (fun b => decide ((ack.val : Int) < b.2)),
        outstanding := TcpSpec.SendReach.cut ack.val t.outstanding,
        sndUp := t.sndUp.filter (fun up => decide ((ack.val : Int) < up)),
        tsHistory := t.tsHistory.filter (fun h => decide ((ack.val : Int) < h.2.2)) } :=
    { r1 with
      sndUna := rfl
      sndUp := fun q => by
        have e := r1.sndUp q
        show t.sndUp.filter _ = some q ↔ ∃ x, up' = some x ∧ spos x q
        rw [Option.filter_eq_some_iff, e]
        simp only [up']
        cases hup : s1.tcb.snd_up with
        | none => simp
        | some x =>
          have ex : ∀ y : U64, some x = some y ↔ x = y := fun y => Option.some.injEq x y ▸ Iff.rfl
          by_cases hlt : ack < x
          · have hlt' : ack.val < x.val := hlt
            simp only [hlt, ↓reduceIte, ex, exists_eq_left', spos, decide_eq_true_eq]
            constructor
            · rintro ⟨h, -⟩; exact h
            · intro h; exact ⟨h, by rw [← h]; exact_mod_cast hlt'⟩
          · have hlt' : ¬ ack.val < x.val := hlt
            simp only [hlt, ↓reduceIte, ex, exists_eq_left', spos, decide_eq_true_eq,
              reduceCtorEq, false_and, exists_false, iff_false, not_and]
            intro h h2
            rw [← h] at h2
            exact hlt' (by exact_mod_cast h2) }
  have w1 := b1.window
  have fr := mid1.frame
  have key : k + t.unsent.length ≤ text.length := by have := hk4; have := hlen; omega
  refine ⟨⟨tcbr, ⟨w1.shape, w1.runs, w1.next, w1.ready, w1.held⟩,
    ⟨base + k, text.drop k, rv', ?_, ?_, ?_, ?_, ?_⟩, ?_, bvu,
    b1.deferredLen, b1.deferredFull, b1.deferred, b1.deferredExact, b1.retained, b1.retainedExact,
    b1.retainedFormed, b1.options,
    b1.sentCapacity, b1.clock, b1.recvFits, b1.sackFits⟩,
    ⟨mid1.outlets.ip, mid1.outlets.user⟩, ⟨fr.pair, fr.ipCapacity, fr.userCapacity, fr.batchReserve,
      fr.choice, fr.serves, fr.recv, fr.deferFits⟩,
    mid1.staged, mid1.releasing, mid1.released, mid1.owed⟩
  · rw [live]; exact sv''
  · exact hu
  · show t.unsent = (text.drop k).drop ((text.drop k).length - s1.unsent.val)
    rw [hu2]
    exact drop_tail text k s1.unsent.val (by rw [hu]; exact key)
  · simp only
    rw [htext, List.drop_append_of_le_length hk4, ctext, ← hk]
  · refine ⟨fun hh => ?_, ?_, shape.fin, shape.quiet⟩
    · have c := shape.cursor hh
      simp only at c ⊢
      rw [List.length_drop]
      omega
    · simp only
      rw [← hk] at cpacked
      exact cpacked
  · rw [hg]; exact b1.gather

/-! ## `ackAdvance`'s advancing branch is `takeAck` -/

/-- The RTT sample reads neither the scoreboard nor `sackReported`. -/
theorem takeSample_peerSacks (t : TcpSpec.Tcb) (ack : Int) (x : List (Int × Int)) :
    TcpSpec.takeSample { t with peerSacks := x } ack =
      { TcpSpec.takeSample t ack with peerSacks := x } := by
  unfold TcpSpec.takeSample
  dsimp only
  split
  · split_ifs <;> rfl
  · rfl

/-- The timestamp sample reads neither the scoreboard nor `sackReported`. -/
theorem takeTimestampSample_peerSacks (t : TcpSpec.Tcb) (p : TcpSpec.Segment) (ack : Int)
    (x : List (Int × Int)) :
    TcpSpec.takeTimestampSample { t with peerSacks := x } p ack =
      { TcpSpec.takeTimestampSample t p ack with peerSacks := x } := by
  unfold TcpSpec.takeTimestampSample
  dsimp only
  split_ifs
  · rfl
  · exact takeSample_peerSacks t ack x
  · rcases hts : p.timestamps with _ | ts
    · simp only [takeSample_peerSacks]
    · rcases hf : t.tsHistory.find? (fun h => h.1 == ts.2 && decide (h.2.1 < t.now)) with _ | h
      · simp only [hf, takeSample_peerSacks]
      · simp only [hf]
        rfl

/-- The TCB `ackAdvance` records the reported SACK blocks in. -/
def recorded (t : TcpSpec.Tcb) (p : TcpSpec.Segment) : TcpSpec.Tcb :=
  { t with peerSacks := TcpSpec.recordSacks (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t p) }

/-- RFC 9293 section 3.10.7.4, fifth step: on an ACK that advances SND.UNA,
`ackAdvance` records the reported SACK blocks, then is `takeAck`, with the
new congestion state and `sackReported`. -/
theorem ackAdvance_advanced (t : TcpSpec.Tcb) (c : TcpSpec.Choice) (p : TcpSpec.Segment)
    (ack : Int) (adv : t.sndUna < ack ∧ ack ≤ t.sndNext) :
    TcpSpec.ackAdvance t c p ack =
      { takeAck (recorded t p) p ack with
        congestion := TcpSpec.newAck t.congestion c t.byteCounting (TcpSpec.ackedText t ack),
        sackReported := t.sackReported || TcpSpec.sackOption p } := by
  unfold TcpSpec.ackAdvance takeAck TcpSpec.SendReach.cut recorded
  simp only [adv, and_self, ↓reduceIte]
  rw [takeTimestampSample_peerSacks t p ack
    (TcpSpec.recordSacks (TcpSpec.currentBoard t) (TcpSpec.peerSackBlocks t p))]

/-! ## Reads of the arrival and of the TCB -/

theorem ece_flag_bit : ∀ x : Fin 256, ((x.val &&& 64) != 0) = x.val.testBit 6 := by decide +kernel

/-- `has(flags, ECE)` reads the ECE bit (bit 6). -/
theorem has_ece (f : U8) : rules.has f fictionet_proto_tcp.tcp.flags.ECE = ok (f.val.testBit 6) := by
  rw [flag_consts.1, has_and]
  have hf : f.val < 256 := by have := f.hBounds; simp only [UScalarTy.numBits] at this; omega
  have key := ece_flag_bit ⟨f.val, hf⟩
  simp only at key
  rw [← key]
  rfl

theorem u64_dec_eq (x y : U64) : decide (x = y) = decide (x.val = y.val) := by
  by_cases h : x = y
  · subst h; simp
  · have : x.val ≠ y.val := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]

theorem u64_dec_lt (x y : U64) : decide (x < y) = decide (x.val < y.val) := by
  by_cases h : x < y
  · have : x.val < y.val := h
    simp [h, this]
  · have : ¬ x.val < y.val := h
    simp [h, this]

theorem u64_dec_le (x y : U64) : decide (x ≤ y) = decide (x.val ≤ y.val) := by
  by_cases h : x ≤ y
  · have : x.val ≤ y.val := h
    simp [h, this]
  · have : ¬ x.val ≤ y.val := h
    simp [h, this]

/-- RFC 9293 section 3.2.1 and RFC 7323 section 2.3: `offered_window` is
`offeredWindow` with the TCB's send scale. -/
theorem offered_window_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (p : types.Segment B) :
    ∃ n, rules.Tcp.offered_window W.asRef W.asMut W.clone W.services s p = ok n ∧
      n.val = TcpSpec.offeredWindow t (segment W.view p) := by
  have hw : p.window.val < 2 ^ 16 := by
    have := p.window.hBounds; simpa [UScalarTy.numBits] using this
  have hsc := r.sendScale
  let sh : U8 := if p.flags.val.testBit 1 then 0#u8
    else if s.tcb.send_scale < 14#u8 then s.tcb.send_scale else 14#u8
  have hsh : sh.val = if p.flags.val.testBit 1 then 0 else min 14 t.sendScale := by
    simp only [sh]
    split_ifs with h1 h2
    · rfl
    · have : s.tcb.send_scale.val < 14 := h2
      omega
    · have : ¬ s.tcb.send_scale.val < 14 := h2
      have e : (14#u8 : U8).val = 14 := rfl
      rw [e]
      omega
  have hshl : sh.val ≤ 14 := by rw [hsh]; split <;> omega
  have hcast : (UScalar.cast .U64 p.window : U64).val = p.window.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
  obtain ⟨z, hz, hzv, -⟩ := TableProofs.ok_of_spec
    (U64.ShiftLeft_spec (UScalar.cast .U64 p.window) sh (by omega))
  have hp : 2 ^ sh.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hshl
  refine ⟨z, ?_, ?_⟩
  · unfold rules.Tcp.offered_window
    have e : (if p.flags.val.testBit 1 then ok 0#u8
        else if s.tcb.send_scale < 14#u8 then ok s.tcb.send_scale else ok 14#u8 : Result U8) =
        ok sh := by
      simp only [sh]; split_ifs <;> rfl
    simp only [has_syn, bind_ok, e, lift, hz]
  · rw [hzv, Nat.shiftLeft_eq, hcast]
    have hsz : U64.size = 18446744073709551616 := by scalar_tac
    rw [hsz, Nat.mod_eq_of_lt (by nlinarith)]
    have hwin : (segment W.view p).window = p.window.val := by
      simp only [TcpSpec.Segment.window, segment, half, UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt hw
    unfold TcpSpec.offeredWindow
    rw [hsh, segment_syn, hwin]

/-- `SentRing::text` counts the entries with text: it is positive exactly
when an outstanding segment carries text. -/
theorem any_text_iff {base : Int} {text : List UInt8} :
    ∀ {es : List send.Sent} {os : List TcpSpec.Sent}, List.Forall₂ (SentRel base text) es os →
      (decide (0 < (es.filter fun e => 0 < e.len.val).length) =
        os.any (fun o => !o.data.isEmpty))
  | [], [], .nil => by simp
  | e :: es, o :: os, .cons h t => by
    have ih := any_text_iff t
    have hl := h.len
    have key : (!o.data.isEmpty) = decide (0 < e.len.val) := by
      cases hd : o.data with
      | nil => simp [hd] at hl ⊢; omega
      | cons x xs => simp [hd] at hl ⊢; omega
    rw [List.any_cons, key, ← ih]
    by_cases he : 0 < e.len.val <;> simp [he]

/-- RFC 5681 section 2: `is_duplicate_ack` is `isDuplicateAck` of the TCB
before the acknowledgment. -/
theorem is_duplicate_ack_spec (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a t rel fx)
    (p : types.Segment B) (exact : PayloadExact W.view p.payload) (ack : U64) :
    rules.Tcp.is_duplicate_ack W.asRef W.asMut W.clone W.services s p ack =
      ok (TcpSpec.isDuplicateAck t (segment W.view p) ack.val) := by
  have r := mid.body.tcb
  obtain ⟨base, text, -, sv, -⟩ := mid.body.send
  obtain ⟨n, hn, hnv⟩ := payload_len_spec W p.payload exact
  obtain ⟨w, hw, hwv⟩ := offered_window_spec W s r p
  have he : types.Payload.is_empty W.asRef p.payload = ok (decide (n = 0#usize)) := by
    unfold types.Payload.is_empty; rw [hn, bind_ok]
  have ht : send.SentRing.any_text s.sent = ok (decide (s.sent.text > 0#usize)) := rfl
  unfold rules.Tcp.is_duplicate_ack
  simp only [he, has_syn, has_fin, hw, ht, bind_ok]
  congr 1
  have hA : decide (s.sent.text > 0#usize) = t.outstanding.any (fun o => !o.data.isEmpty) := by
    rw [← any_text_iff sv.entries, ← sv.texts]
    by_cases h : s.sent.text > 0#usize
    · have : 0 < s.sent.text.val := h
      simp [h, this]
    · have : ¬ 0 < s.sent.text.val := h
      simp [h, this]
  have hE : decide (n = 0#usize) = (segment W.view p).data.isEmpty := by
    have hd : (segment W.view p).data = payload W.view p.payload := rfl
    rw [hd]
    by_cases h : n = 0#usize
    · have : n.val = 0 := by rw [h]; rfl
      rw [this] at hnv
      simp [h, List.eq_nil_of_length_eq_zero hnv.symm]
    · have : n.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have hne : payload W.view p.payload ≠ [] := by
        intro e; rw [e] at hnv; exact this (by simpa using hnv)
      simp [h, hne]
  have hU : decide (s.tcb.snd_una < s.tcb.snd_next) = decide (t.sndUna < t.sndNext) := by
    rw [u64_dec_lt, ← r.sndUna, ← r.sndNext]
    simp
  have hK : decide (ack = s.tcb.snd_una) = decide ((ack.val : Int) = t.sndUna) := by
    rw [u64_dec_eq, ← r.sndUna]
    simp
  have hW : decide (w = s.tcb.snd_window) =
      decide (TcpSpec.offeredWindow t (segment W.view p) = t.sndWindow) := by
    rw [u64_dec_eq, hwv, r.sndWindow]
  rw [hA, hE, hU, hK, hW]
  unfold TcpSpec.isDuplicateAck
  rw [segment_syn, segment_fin]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
  tauto

/-- RFC 9293 section 3.10.7.4, fifth step: `acked_text` is `ackedText`, the
text octets (not SYN or FIN) an ACK newly acknowledges. -/
theorem acked_text_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) (iss : t.iss + 1 < 2 ^ 64) (ack : U64) :
    ∃ n, rules.Tcp.acked_text W.asRef W.asMut W.clone W.services s ack = ok n ∧
      n.val = TcpSpec.ackedText t ack.val := by
  have hi : (s.tcb.iss.val : Int) = t.iss := r.iss
  have hu : (s.tcb.snd_una.val : Int) = t.sndUna := r.sndUna
  obtain ⟨i, hi1, hiv⟩ := add_ok s.tcb.iss 1#u64 (by
    have e : (1#u64 : U64).val = 1 := rfl
    rw [e]; omega)
  obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.snd_una i)
  have e1 : (1#u64 : U64).val = 1 := rfl
  unfold rules.Tcp.acked_text TcpSpec.ackedText
  cases hf : s.tcb.fin_seq with
  | none =>
    have tf : t.finSeq = none := by
      cases h : t.finSeq with
      | none => rfl
      | some q =>
        obtain ⟨x, hx, -⟩ := (r.finSeq q).1 h
        rw [hf] at hx; cases hx
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec ack m)
    refine ⟨d, ?_, ?_⟩
    · simp only [bind_ok, hi1, hm, hd]
    · rw [hdv, hmv, hiv, e1, tf]
      simp only [Option.getD_none, min_self]
      omega
  | some f =>
    have tf : t.finSeq = some (f.val : Int) := (r.finSeq _).2 ⟨f, hf, rfl⟩
    obtain ⟨top, ht, htv⟩ := TableProofs.ok_of_spec (min64_spec ack f)
    obtain ⟨d, hd, hdv⟩ := TableProofs.ok_of_spec (sub0_spec top m)
    refine ⟨d, ?_, ?_⟩
    · simp only [bind_ok, ht, hi1, hm, hd]
    · rw [hdv, hmv, hiv, e1, htv, tf]
      simp only [Option.getD_some]
      omega

/-! ## The state before `ackAdvance` -/

/-- `AckBefore` is the spec TCB `t` before `ackAdvance`: the fields
`react_ecn`, `ack_window`, `ack_fin` and `receive_ack` read of it. -/
structure AckBeforeRel (b : rules.AckBefore) (t : TcpSpec.Tcb) : Prop where
  state : state b.state = t.state
  sndUna : spos b.snd_una t.sndUna
  sndNext : spos b.snd_next t.sndNext
  sndWl1 : rpos b.snd_wl1 t.sndWl1
  sndWl2 : spos b.snd_wl2 t.sndWl2
  rcvNext : rpos b.rcv_next t.rcvNext
  maxWindow : b.max_window.val = t.maxWindow
  finSeq : ∀ p, t.finSeq = some p ↔ ∃ x, b.fin_seq = some x ∧ spos x p
  ecnActive : b.ecn_active = t.ecnActive
  congestionEnd : spos b.congestion_end t.congestionEnd
  cwnd : b.cwnd.val = t.congestion.cwnd
  fastRecovery : b.fast_recovery = t.congestion.fastRecovery
  limitedAllowance : b.limited_allowance.val = t.congestion.limitedAllowance
  now : b.now.val = t.now
  /-- `Tcb::rto`: the spec's RTO, stopped at `far`. -/
  rto : b.rto.val = min t.rtt.rto far

/-- `ack_before` reads the TCB `t`. -/
theorem ack_before_spec (W : World B S)
    (s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER) {t : TcpSpec.Tcb}
    (r : TcbRel s.tcb t) :
    ∃ b, rules.Tcp.ack_before W.asRef W.asMut W.clone W.services s = ok b ∧ AckBeforeRel b t := by
  obtain ⟨x, hx, hxv⟩ := rto_spec r
  refine ⟨_, by unfold rules.Tcp.ack_before; rw [hx, bind_ok], ?_⟩
  exact
    { state := r.state, sndUna := r.sndUna, sndNext := r.sndNext, sndWl1 := r.sndWl1,
      sndWl2 := r.sndWl2, rcvNext := r.rcvNext, maxWindow := r.maxWindow, finSeq := r.finSeq,
      ecnActive := r.ecnActive, congestionEnd := r.congestionEnd,
      cwnd := by rw [← r.congestion]; rfl
      fastRecovery := by rw [← r.congestion]; rfl
      limitedAllowance := by rw [← r.congestion]; rfl
      now := r.now, rto := hxv }

/-! ## The window update -/

/-- RFC 9293 section 3.10.7.4, fifth step: `ack_window` is `ackWindow`. The
send scale is the one before the ACK (no step between changes it). -/
theorem ack_window_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t u : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a u rel fx)
    {b : rules.AckBefore} (hb : AckBeforeRel b t) (pos : 0 ≤ t.rcvNext ∧ t.rcvNext + 2 ^ 32 < 2 ^ 63)
    (scale : u.sendScale = t.sendScale) (p : types.Segment B) (ack : U64) :
    ∃ s', rules.Tcp.ack_window W.asRef W.asMut W.clone W.services s p ack b = ok s' ∧
      Mid W s' a (TcpSpec.ackWindow t (segment W.view p) ack.val u) rel fx := by
  have r := mid.body.tcb
  have hrn : (b.rcv_next.val : Int) = t.rcvNext + 2 ^ 32 := hb.rcvNext
  obtain ⟨x, hx, hxv⟩ := TableProofs.ok_of_spec
    (lift_seq_spec b.rcv_next p.seq (by omega) (by omega))
  have hL : (x.val : Int) = TcpSpec.liftSeq t.rcvNext (segment W.view p).seq + 2 ^ 32 := by
    rw [hxv, hrn, show (2 : Int) ^ 32 = 4294967296 by norm_num, liftSeq_shift]; rfl
  obtain ⟨w, hw, hwv⟩ := offered_window_spec W s r p
  have hwv' : w.val = TcpSpec.offeredWindow t (segment W.view p) := by
    rw [hwv]; unfold TcpSpec.offeredWindow; rw [scale]
  have hw1 : (b.snd_wl1.val : Int) = t.sndWl1 + 2 ^ 32 := hb.sndWl1
  have hw2 : (b.snd_wl2.val : Int) = t.sndWl2 := hb.sndWl2
  have hun : (b.snd_una.val : Int) = t.sndUna := hb.sndUna
  have hnx : (b.snd_next.val : Int) = t.sndNext := hb.sndNext
  have hfresh : (if b.snd_wl1 < x then ok true
      else ok (decide (b.snd_wl1 = x) && decide (b.snd_wl2 ≤ ack)) : Result Bool) =
      ok (decide (TcpSpec.freshWindow t (TcpSpec.liftSeq t.rcvNext (segment W.view p).seq)
        ack.val)) := by
    unfold TcpSpec.freshWindow
    by_cases h1 : b.snd_wl1 < x
    · have : b.snd_wl1.val < x.val := h1
      simp only [h1, ↓reduceIte]
      congr 1
      symm
      simp only [decide_eq_true_eq]
      left; omega
    · have : ¬ b.snd_wl1.val < x.val := h1
      simp only [h1, ↓reduceIte, u64_dec_eq, u64_dec_le]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
  unfold rules.Tcp.ack_window TcpSpec.ackWindow
  simp only [hx, bind_ok, hfresh]
  by_cases go : t.sndUna ≤ ack.val ∧ ack.val ≤ t.sndNext ∧
      TcpSpec.freshWindow t (TcpSpec.liftSeq t.rcvNext (segment W.view p).seq) ack.val
  · have c : ((decide (b.snd_una ≤ ack) && decide (ack ≤ b.snd_next)) &&
        decide (TcpSpec.freshWindow t (TcpSpec.liftSeq t.rcvNext (segment W.view p).seq)
          ack.val)) = true := by
      simp only [u64_dec_le, Bool.and_eq_true, decide_eq_true_eq]
      omega
    simp only [c, ↓reduceIte, hw, bind_ok]
    simp only [go, and_self, ↓reduceIte]
    obtain ⟨m, hm, hmv⟩ := TableProofs.ok_of_spec (max64_spec b.max_window w)
    simp only [hm, bind_ok]
    refine ⟨_, rfl, ?_⟩
    have r' : TcbRel { s.tcb with snd_window := w, snd_wl1 := x, snd_wl2 := ack, max_window := m }
        { u with
          sndWindow := TcpSpec.offeredWindow t (segment W.view p),
          maxWindow := max t.maxWindow (TcpSpec.offeredWindow t (segment W.view p)),
          sndWl1 := TcpSpec.liftSeq t.rcvNext (segment W.view p).seq, sndWl2 := ack.val } :=
      { r with
        sndWindow := hwv'
        sndWl1 := hL
        sndWl2 := rfl
        maxWindow := by rw [hmv, hb.maxWindow, hwv'] }
    have k : Keeps u { u with
          sndWindow := TcpSpec.offeredWindow t (segment W.view p),
          maxWindow := max t.maxWindow (TcpSpec.offeredWindow t (segment W.view p)),
          sndWl1 := TcpSpec.liftSeq t.rcvNext (segment W.view p).seq, sndWl2 := ack.val } := by
      constructor <;> rfl
    exact mid_tcb mid r' k (SendShape.keep k rfl)
  · have c : ((decide (b.snd_una ≤ ack) && decide (ack ≤ b.snd_next)) &&
        decide (TcpSpec.freshWindow t (TcpSpec.liftSeq t.rcvNext (segment W.view p).seq)
          ack.val)) = false := by
      simp only [u64_dec_le, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [c, Bool.false_eq_true, ↓reduceIte]
    simp only [go, ↓reduceIte]
    exact ⟨s, rfl, mid⟩

/-! ## ECN (RFC 3168 section 6.1.2) -/

theorem cong_cwnd (c : control.Congestion) (x : U64) :
    cong { c with cwnd := x } = { cong c with cwnd := x.val } := rfl

theorem cong_cwnd_ssthresh (c : control.Congestion) (x y : U64) :
    cong { c with cwnd := x, ssthresh := y } = { cong c with cwnd := x.val, ssthresh := y.val } :=
  rfl

/-- RFC 3168 section 6.1.2: `react_ecn` is `reactEcn` of the TCB `t` before
`ackAdvance` and the TCB `u` after it. `ackAdvance` keeps the ECN block
(`blocked`). -/
theorem react_ecn_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t u : TcpSpec.Tcb} {rel fx : List TcpSpec.Effect} (mid : Mid W s a u rel fx)
    {b : rules.AckBefore} (hb : AckBeforeRel b t) (blocked : u.ecnBlockedUntil = t.ecnBlockedUntil)
    (mss : u.congestion.mss < 2 ^ 62) (p : types.Segment B) :
    ∃ s', rules.Tcp.react_ecn W.asRef W.asMut W.clone W.services s p b = ok s' ∧
      Mid W s' a (TcpSpec.reactEcn t u (segment W.view p)) rel fx := by
  have r := mid.body.tcb
  have hc := r.congestion
  have hece : (segment W.view p).header.flags.ece = p.flags.val.testBit 6 := rfl
  unfold rules.Tcp.react_ecn TcpSpec.reactEcn
  rw [has_ece, bind_ok, hece, ← hb.ecnActive]
  by_cases on : b.ecn_active = true ∧ p.flags.val.testBit 6 = true
  · obtain ⟨h1, h2⟩ := on
    simp only [h1, h2, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
      not_true_eq_false, decide_false]
    have hmss : s.tcb.congestion.mss.val = u.congestion.mss := by rw [← hc]; rfl
    have hcw : s.tcb.congestion.cwnd.val = u.congestion.cwnd := by rw [← hc]; rfl
    obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec (min64_spec b.cwnd s.tcb.congestion.cwnd)
    rw [hi, bind_ok]
    have hiv' : i.val = min t.congestion.cwnd u.congestion.cwnd := by rw [hiv, hb.cwnd, hcw]
    have hun : (b.snd_una.val : Int) = t.sndUna := hb.sndUna
    have hce : (b.congestion_end.val : Int) = t.congestionEnd := hb.congestionEnd
    have hnx : (b.snd_next.val : Int) = t.sndNext := hb.sndNext
    by_cases lt : t.sndUna < t.congestionEnd
    · have lt' : b.snd_una < b.congestion_end := by
        show b.snd_una.val < b.congestion_end.val; omega
      simp only [lt', lt, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      let u' : TcpSpec.Tcb := { u with congestion := { u.congestion with
        cwnd := min t.congestion.cwnd u.congestion.cwnd } }
      have r' : TcbRel { s.tcb with congestion := { s.tcb.congestion with cwnd := i } } u' :=
        { r with congestion := by rw [cong_cwnd, hc, hiv'] }
      have k : Keeps u u' := by constructor <;> rfl
      exact mid_tcb mid r' k (SendShape.keep k rfl)
    · have lt' : ¬ b.snd_una < b.congestion_end := by
        intro h; have : b.snd_una.val < b.congestion_end.val := h; omega
      simp only [lt', lt, ↓reduceIte]
      obtain ⟨i1, h1m, h1v⟩ := TableProofs.ok_of_spec
        (U64.mul_spec (x := 2#u64) (y := s.tcb.congestion.mss) (by scalar_tac))
      obtain ⟨i2, h2s, h2v⟩ := TableProofs.ok_of_spec (sub0_spec b.snd_next b.snd_una)
      obtain ⟨i3, h3d, h3v⟩ := TableProofs.ok_of_spec
        (U64.div_spec i2 (y := 2#u64) (by simp))
      obtain ⟨th, hth, hthv⟩ := TableProofs.ok_of_spec (max64_spec i1 i3)
      obtain ⟨i4, h4d, h4v⟩ := TableProofs.ok_of_spec (U64.div_spec i (y := 2#u64) (by simp))
      obtain ⟨i5, h5m, h5v⟩ := TableProofs.ok_of_spec (max64_spec s.tcb.congestion.mss i4)
      simp only [h1m, h2s, h3d, hth, h4d, h5m, bind_ok]
      have e2 : (2#u64 : U64).val = 2 := rfl
      have hthv' : th.val = max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) := by
        rw [hthv, h1v, h3v, h2v, e2, hmss]
        congr 2
        omega
      have hi5 : i5.val = max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2) := by
        rw [h5v, h4v, hiv', hmss, e2]
      have hcong : cong { s.tcb.congestion with cwnd := i5, ssthresh := th } =
          { u.congestion with
            cwnd := max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2),
            ssthresh := max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) } := by
        rw [cong_cwnd_ssthresh, hc, hi5, hthv']
      by_cases small : min t.congestion.cwnd u.congestion.cwnd ≤ u.congestion.mss
      · have small' : i ≤ s.tcb.congestion.mss := by
          show i.val ≤ s.tcb.congestion.mss.val; omega
        simp only [small', small, ↓reduceIte]
        obtain ⟨tm, htm, htmv⟩ := later_spec b.now b.rto
        rw [htm, bind_ok]
        obtain ⟨tt, hset, inv, rows⟩ := set_deadline_spec
          { s.tcb with
            congestion := { s.tcb.congestion with cwnd := i5, ssthresh := th },
            cwr_pending := true, congestion_end := b.snd_next,
            ecn_blocked_until := some tm } r.table
          control.RETRANSMIT (by rw [retransmit_val]; omega) (some tm)
        rw [hset, bind_ok]
        refine ⟨_, rfl, ?_⟩
        have htm' : tm.val = min (t.now + t.rtt.rto) far := by
          rw [htmv, hb.now, hb.rto]
          unfold far; omega
        have rowsk : ∀ n, n ≠ 3 → TimersProofs.specDeadline tt n = TimersProofs.specDeadline s.tcb.timers n := by
          intro n hn
          rw [rows, retransmit_val]
          simp only [hn, ↓reduceIte]
        have r' : TcbRel
            { s.tcb with
              congestion := { s.tcb.congestion with cwnd := i5, ssthresh := th },
              cwr_pending := true, congestion_end := b.snd_next,
              ecn_blocked_until := some tm, timers := tt }
            { u with
              congestion := { u.congestion with
                cwnd := max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2),
                ssthresh := max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) },
              congestionEnd := t.sndNext, cwrPending := true,
              ecnBlockedUntil := some (t.now + t.rtt.rto),
              retransmitAt := some (t.now + t.rtt.rto) } :=
          { r with
            congestion := hcong
            cwrPending := rfl
            congestionEnd := hnx
            ecnBlocked := by unfold stored; simp [htm']
            table := inv
            pending := by
              have h := r.pending
              unfold storedRow row at h ⊢
              rw [pending_val] at h ⊢
              rw [rowsk 0 (by omega)]; exact h
            application := by
              have h := r.application
              unfold storedRow row at h ⊢
              rw [application_val] at h ⊢
              rw [rowsk 1 (by omega)]; exact h
            timeWait := by
              have h := r.timeWait
              unfold storedRow row at h ⊢
              rw [time_wait_val] at h ⊢
              rw [rowsk 2 (by omega)]; exact h
            retransmit := by
              unfold storedRow row
              rw [rows]
              simp [htm']
            ackDue := by
              have h := r.ackDue
              unfold storedRow row at h ⊢
              rw [ack_due_val] at h ⊢
              rw [rowsk 4 (by omega)]; exact h
            probe := by
              have h := r.probe
              unfold storedRow row at h ⊢
              rw [probe_val] at h ⊢
              rw [rowsk 5 (by omega)]; exact h
            override := by
              have h := r.override
              unfold storedRow row at h ⊢
              rw [override_val] at h ⊢
              rw [rowsk 6 (by omega)]; exact h
            keep := by
              have h := r.keep
              unfold storedRow row at h ⊢
              rw [keep_val] at h ⊢
              rw [rowsk 7 (by omega)]; exact h }
        have k : Keeps u { u with
              congestion := { u.congestion with
                cwnd := max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2),
                ssthresh := max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) },
              congestionEnd := t.sndNext, cwrPending := true,
              ecnBlockedUntil := some (t.now + t.rtt.rto),
              retransmitAt := some (t.now + t.rtt.rto) } := by
          constructor <;> rfl
        exact mid_tcb mid r' k (SendShape.keep k rfl)
      · have small' : ¬ i ≤ s.tcb.congestion.mss := by
          intro h; have : i.val ≤ s.tcb.congestion.mss.val := h; omega
        simp only [small', small, ↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        have r' : TcbRel
            { s.tcb with
              congestion := { s.tcb.congestion with cwnd := i5, ssthresh := th },
              cwr_pending := true, congestion_end := b.snd_next }
            { u with
              congestion := { u.congestion with
                cwnd := max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2),
                ssthresh := max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) },
              congestionEnd := t.sndNext, cwrPending := true,
              ecnBlockedUntil := t.ecnBlockedUntil, retransmitAt := u.retransmitAt } :=
          { r with
            congestion := hcong
            cwrPending := rfl
            congestionEnd := hnx
            ecnBlocked := by rw [← blocked]; exact r.ecnBlocked }
        have k : Keeps u { u with
              congestion := { u.congestion with
                cwnd := max u.congestion.mss (min t.congestion.cwnd u.congestion.cwnd / 2),
                ssthresh := max (2 * u.congestion.mss) ((t.sndNext - t.sndUna).toNat / 2) },
              congestionEnd := t.sndNext, cwrPending := true,
              ecnBlockedUntil := t.ecnBlockedUntil, retransmitAt := u.retransmitAt } := by
          constructor <;> rfl
        exact mid_tcb mid r' k (SendShape.keep k rfl)
  · have off : (!b.ecn_active || !p.flags.val.testBit 6) = true := by
      cases h1 : b.ecn_active <;> cases h2 : p.flags.val.testBit 6 <;> simp_all
    simp only [off, ↓reduceIte]
    exact ⟨s, by cases h1 : b.ecn_active <;> cases h2 : p.flags.val.testBit 6 <;> simp_all, mid⟩

/-! ## Our FIN acknowledged -/

/-- RFC 9293 section 3.10.7.4, fifth step: `ack_fin` is `ackFin`: once our
FIN is acknowledged, FIN-WAIT-1 goes to FIN-WAIT-2, CLOSING to TIME-WAIT
and LAST-ACK to CLOSED. The steps between keep the state (`st`). -/
theorem ack_fin_mid (W : World B S)
    {s : Tcp B S SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER} {a : TcpSpec.Shell}
    {t u : TcpSpec.Tcb} {fx : List TcpSpec.Effect} (mid : Mid W s a u [] fx)
    {b : rules.AckBefore} (hb : AckBeforeRel b t) (st : u.state = t.state)
    (rcvBound : u.rcvNext + 2 ^ 32 < 2 ^ 63) (ack : U64) :
    ∃ s', rules.Tcp.ack_fin W.asRef W.asMut W.clone W.services s ack b = ok s' ∧
      Mid W s' a (TcpSpec.ackFin t ack.val u) [] fx := by
  have r := mid.body.tcb
  have hs := hb.state
  unfold rules.Tcp.ack_fin TcpSpec.ackFin
  cases hf : b.fin_seq with
  | none =>
    have tf : t.finSeq = none := by
      cases h : t.finSeq with
      | none => rfl
      | some q =>
        obtain ⟨x, hx, -⟩ := (hb.finSeq q).1 h
        rw [hf] at hx; cases hx
    simp only [bind_ok, tf, Option.any_none, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s, rfl, mid⟩
  | some f =>
    have tf : t.finSeq = some (f.val : Int) := (hb.finSeq _).2 ⟨f, hf, rfl⟩
    simp only [bind_ok, tf, Option.any_some, u64_dec_lt]
    have e : decide ((f.val : Int) < (ack.val : Int)) = decide (f.val < ack.val) := by simp
    rw [e]
    by_cases cv : f.val < ack.val
    · simp only [cv, decide_true, ↓reduceIte]
      cases hbs : b.state <;> rw [hbs] at hs <;> simp only [state] at hs <;> rw [← hs] <;>
        simp only
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · -- FIN-WAIT-1 to FIN-WAIT-2
        refine ⟨_, rfl, ?_⟩
        have r' : TcbRel { s.tcb with state := .FinWaitTwo } { u with state := .finWaitTwo } :=
          { r with
            state := rfl
            rtt := r.rtt.leave (by simp) }
        have k : Keeps u { u with state := .finWaitTwo } := by constructor <;> rfl
        exact mid_tcb mid r' k (SendShape.keep k (by rw [st, ← hs]; rfl))
      · exact ⟨s, rfl, mid⟩
      · exact ⟨s, rfl, mid⟩
      · exact enter_time_wait_mid W mid (by rw [st, ← hs]; rfl)
      · exact flush_mid W mid rcvBound
      · exact ⟨s, rfl, mid⟩
    · simp only [cv, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s, rfl, mid⟩

#print axioms takeTimestampSample_frame
#print axioms covered_takeAck
#print axioms liveStamps_takeAck
#print axioms release_count
#print axioms take_ack_mid

#print axioms takeTimestampSample_peerSacks
#print axioms ackAdvance_advanced
#print axioms has_ece
#print axioms offered_window_spec
#print axioms any_text_iff
#print axioms is_duplicate_ack_spec
#print axioms acked_text_spec
#print axioms ack_before_spec
#print axioms ack_window_mid
#print axioms react_ecn_mid
#print axioms ack_fin_mid

end TcpEngineRefines
