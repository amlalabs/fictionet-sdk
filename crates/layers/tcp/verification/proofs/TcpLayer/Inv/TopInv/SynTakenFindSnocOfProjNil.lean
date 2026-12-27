import RfcFormTcpReading
import RfcFormTcpHeldReadings
import TcpProtoSpec.WireRoundTrip
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.HalfOpenPassive
import TcpLayer.Effect.Alive.Undelivered

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopInv

/-- The `hdtw` premise of the one-slot frames (`rel_of_slot_update_log` and the
others): `TimersPast` carried from the old row to the new one, from a premise
in scope or by `deferred_tw`. -/
macro "dtw_step" : tactic => `(tactic| first
  | assumption
  | (intro _ h _ _ _; deferred_tw h))

/-- `dtw_step` for a frame whose premise names the host's `deferred_at`. -/
macro "dtw_step_at" : tactic => `(tactic| first
  | assumption
  | (intro h _ _ _; deferred_tw h))

/-! ## Group 1 (`RowsInv`): Per-slot state, SACK scoreboard, FIN, and `HostReads` link -/

/-! ### The loss episode's recovery round (RFC 5681 section 4.3)

RFC 5681 section 4.3: "until all lost segments in the window of data in
question are repaired, the number of segments transmitted in each RTT MUST be
no more than half the number of outstanding segments when the loss was
detected". The native row counts the sends of the current round in
`ep_seg_sent` against `ep_seg_budget`, and ends a round (`ep_round_check`) at
an ACK past the round's last send (`ep_last_seq`), at
a SACK block over it, or, with SACK repair, one smoothed RTT after it. The
log reads the round per send: the round from a send ends at the first
processed ACK after it that `roundEnds` reads, and `RoundSync` bounds the
sends counted since a send whose round is still open. NewReno's partial-ACK
retransmissions (RFC 6582 section 3.2 step 3, "retransmit the first
unacknowledged segment") are not in the count: native sends them whatever
the round has counted. -/

/-- `tr[k]` is a send the native round counts: a stream send with octets
while a loss episode runs. -/
def episodeDataSend (a : Agreed) (tr : List (Entry Msg)) (k : Nat) : Bool :=
  match tr[k]? with
  | some (.sent z _) =>
      streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
        (lossEpisode a (tr.take k)).1.isSome
  | _ => false

/-- A partial-ACK retransmission (RFC 6582 section 3.2 step 3): without SACK,
a send that starts at an outstanding position after an ACK of new data in the
same loss episode. -/
def partialAckResend (a : Agreed) (tr : List (Entry Msg)) (k : Nat) : Bool :=
  match tr[k]? with
  | some (.sent z _) =>
      !sackAgreed (proj (tr.take k)) &&
        outstanding (sndState a (proj (tr.take k))) z.seg.header.seq &&
        (List.range k).any fun j =>
          match tr[j]? with
          | some (.received y _) =>
              acksNew a (proj (tr.take j)) y && (lossEpisode a (tr.take j)).1.isSome &&
                lossEpisodeStart a (tr.take j) == lossEpisodeStart a (tr.take k)
          | _ => false
  | _ => false

/-- The sends from `i` on that the round's budget counts: episode data sends
that are not partial-ACK retransmissions. -/
def roundCount (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Nat :=
  ((List.range tr.length).filter fun k =>
    decide (i ≤ k) && episodeDataSend a tr k && !partialAckResend a tr k).length

/-- The received entry `tr[j]` ends the round from `i`: a processed ACK, and
with SACK any (a SACK block can hold the round's last send, and the round
ends one smoothed RTT after it), or one of new data (the native round ends
at an ACK past its last send, and with SACK repair one smoothed RTT after
it by the estimate this ACK's own sample updates), or one a smoothed RTT
(by the estimate before it) after an episode data send of the round. -/
def roundEnds (a : Agreed) (tr : List (Entry Msg)) (i j : Nat) : Bool :=
  match tr[j]? with
  | some (.received y _) =>
      y.d.action == .process && y.seg.header.flags.ack &&
        (sackAgreed (proj (tr.take j)) || acksNew a (proj (tr.take j)) y ||
          (List.range j).any fun k =>
            decide (i ≤ k) && episodeDataSend a tr k &&
              match tr[k]? with
              | some (.sent z _) =>
                  decide (((z.t : Nat) : Rat) + roundTripOf a (tr.take j) ≤ ((y.t : Nat) : Rat))
              | _ => false)
  | _ => false

/-- No received entry after `i` ends the round from `i`. -/
def RoundOpen (a : Agreed) (tr : List (Entry Msg)) (i : Nat) : Prop :=
  ∀ j, i < j → j < tr.length → roundEnds a tr i j = false

/-- The native round's last send, starting at `seq`, is the log's latest
episode data send. -/
def RoundLast (a : Agreed) (tr : List (Entry Msg)) (seq : Nat) : Prop :=
  ∃ L z n, L < tr.length ∧ tr[L]? = some (.sent z n) ∧ episodeDataSend a tr L = true ∧
    (∀ k, L < k → k < tr.length → episodeDataSend a tr k = false) ∧
    z.seg.header.seq = UInt32.ofNat seq

section RoundAppend

variable {a : Agreed} {tr es : List (Entry Msg)}

theorem episodeDataSend_append_lt {k : Nat} (hk : k < tr.length) :
    episodeDataSend a (tr ++ es) k = episodeDataSend a tr k := by
  unfold episodeDataSend
  rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]

theorem partialAckResend_append_lt {k : Nat} (hk : k < tr.length) :
    partialAckResend a (tr ++ es) k = partialAckResend a tr k := by
  unfold partialAckResend
  rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
  cases tr[k]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    dsimp only
    congr 1
    apply any_range_congr
    intro j hjk
    rw [List.getElem?_append_left (Nat.lt_trans hjk hk),
      List.take_append_of_le_length (Nat.le_of_lt (Nat.lt_trans hjk hk))]

theorem episodeDataSend_append_ge (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {k : Nat}
    (hk : tr.length ≤ k) : episodeDataSend a (tr ++ es) k = false := by
  unfold episodeDataSend
  cases h : (tr ++ es)[k]? with
  | none => rfl
  | some e =>
    rw [List.getElem?_append_right hk] at h
    cases e with
    | sent z n => exact absurd rfl (hes _ (List.mem_of_getElem? h) z n)
    | _ => rfl

theorem roundCount_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) (i : Nat) :
    roundCount a (tr ++ es) i = roundCount a tr i := by
  unfold roundCount
  rw [List.length_append, List.range_add, List.filter_append, List.length_append]
  have hz : ((List.range es.length).map (tr.length + ·)).filter (fun k =>
      decide (i ≤ k) && episodeDataSend a (tr ++ es) k && !partialAckResend a (tr ++ es) k) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hk
    have hz := episodeDataSend_append_ge (a := a) (tr := tr) (es := es) hes (k := tr.length + j)
      (Nat.le_add_right _ _)
    simp [hz]
  rw [hz, List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro k hk
  have hk' := List.mem_range.mp hk
  rw [episodeDataSend_append_lt hk', partialAckResend_append_lt hk']

theorem roundEnds_append_lt {i j : Nat} (hj : j < tr.length) :
    roundEnds a (tr ++ es) i j = roundEnds a tr i j := by
  unfold roundEnds
  rw [List.getElem?_append_left hj, List.take_append_of_le_length (Nat.le_of_lt hj)]
  cases tr[j]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    dsimp only
    congr 2
    apply any_range_congr
    intro k hkj
    rw [episodeDataSend_append_lt (Nat.lt_trans hkj hj),
      List.getElem?_append_left (Nat.lt_trans hkj hj)]

/-- The round's last send across entries with no episode data send. -/
theorem RoundLast.append_quiet {seq : Nat}
    (hq : ∀ k, tr.length ≤ k → episodeDataSend a (tr ++ es) k = false)
    (h : RoundLast a tr seq) : RoundLast a (tr ++ es) seq := by
  obtain ⟨L, z, n, hL, hget, hdata, hlast, hseq⟩ := h
  refine ⟨L, z, n, by rw [List.length_append]; omega, by rw [List.getElem?_append_left hL]; exact hget,
    by rw [episodeDataSend_append_lt hL]; exact hdata, fun k hLk hk => ?_, hseq⟩
  by_cases hkt : k < tr.length
  · rw [episodeDataSend_append_lt hkt]; exact hlast k hLk hkt
  · exact hq k (Nat.le_of_not_lt hkt)

theorem RoundLast.append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat}
    (h : RoundLast a tr seq) : RoundLast a (tr ++ es) seq :=
  h.append_quiet fun _ hk => episodeDataSend_append_ge hes hk

theorem RoundLast.of_append (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat}
    (h : RoundLast a (tr ++ es) seq) : RoundLast a tr seq := by
  obtain ⟨L, z, n, -, hget, hdata, hlast, hseq⟩ := h
  have hLt : L < tr.length := by
    by_contra hn
    rw [List.getElem?_append_right (Nat.le_of_not_lt hn)] at hget
    exact hes _ (List.mem_of_getElem? hget) z n rfl
  rw [List.getElem?_append_left hLt] at hget
  rw [episodeDataSend_append_lt hLt] at hdata
  refine ⟨L, z, n, hLt, hget, hdata, fun k hLk hk => ?_, hseq⟩
  rw [← episodeDataSend_append_lt (es := es) hk]
  exact hlast k hLk (by rw [List.length_append]; omega)

theorem RoundLast.append_iff (hes : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) {seq : Nat} :
    RoundLast a (tr ++ es) seq ↔ RoundLast a tr seq :=
  ⟨RoundLast.of_append hes, RoundLast.append hes⟩

/-- A processed ACK of new data, or any processed ACK with SACK, appended after
the log ends the round from every earlier position. -/
theorem roundEnds_at_arrival {x : Rx} {m : RecvMore} {rest : List (Entry Msg)} (i : Nat)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hend : sackAgreed (proj tr) = true ∨ acksNew a (proj tr) x = true) :
    roundEnds a (tr ++ Entry.received x m :: rest) i tr.length = true := by
  unfold roundEnds
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
    List.take_left' rfl]
  simp only [hact, hack, beq_self_eq_true, Bool.true_and]
  rcases hend with h | h <;> simp [h]

end RoundAppend

theorem lossEpisode_snoc_step (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (h : (lossEpisode a tr).1 = none) (he : ∀ t y, e ≠ .lossDetected t y) :
    (lossEpisode a (tr ++ [e])).1 = none := by
  unfold lossEpisode at h ⊢
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ (none, none) (prefixes tr) = acc at h ⊢
  obtain ⟨a1, a2⟩ := acc
  dsimp only at h
  subst h
  cases e with
  | lossDetected t y => exact absurd rfl (he t y)
  | sent x m =>
    dsimp only
    cases a2 with
    | none => rfl
    | some w =>
      dsimp only
      split
      · split <;> rfl
      · rfl
  | received x m =>
    dsimp only
    cases a2 with
    | none => rfl
    | some w => dsimp only; split <;> rfl
  | timerExpired t => rfl
  | _ => rfl

theorem lossEpisode_none_append (a : Agreed) (L rest : List (Entry Msg))
    (h : (lossEpisode a L).1 = none) (hrest : ∀ e ∈ rest, ∀ t y, e ≠ .lossDetected t y) :
    (lossEpisode a (L ++ rest)).1 = none := by
  induction rest using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact h
  | append_singleton rs e ih =>
    rw [← List.append_assoc]
    exact lossEpisode_snoc_step a _ e (ih (fun e' he' => hrest e' (List.mem_append_left _ he')))
      (hrest e (List.mem_append_right _ (List.mem_singleton_self e)))

/-- In a log with a loss episode running, every repairing receive is followed
by a loss detection. -/
theorem lossDetected_after_repair (a : Agreed) (tr : List (Entry Msg)) (i : Nat) (x : Rx)
    (m : RecvMore) (hi : tr[i]? = some (.received x m)) (hrep : repairs a (tr.take i) x = true)
    (hep : (lossEpisode a tr).1.isSome = true) :
    ∃ k t y, i < k ∧ tr[k]? = some (.lossDetected t y) := by
  have hiL : i < tr.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
  obtain ⟨_, hti⟩ := List.getElem?_eq_some_iff.mp hi
  have hsplit : tr = (tr.take i ++ [.received x m]) ++ tr.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i tr, List.drop_eq_getElem_cons hiL, hti]
    simp
  by_contra hno
  have hrest : ∀ e ∈ tr.drop (i + 1), ∀ t y, e ≠ .lossDetected t y := by
    intro e he t y hey
    subst hey
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp he
    rw [List.getElem?_drop] at hj
    exact hno ⟨i + 1 + j, t, y, by omega, hj⟩
  have hnone := lossEpisode_none_append a _ _ (lossEpisode_after_repair a _ x m hrep) hrest
  rw [hsplit, hnone] at hep
  cases hep

section ProbeClock

variable {M : Type}

/-- The same over several entries. -/
theorem deferredRtoOrigin_append_keep (a : Agreed) (tr es : List (Entry M))
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ t y s, e ≠ .lowerDeferred t y s) ∧
      (∀ t c, e ≠ .wire (.closed t c))) :
    deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton pre e ih =>
    have he := hes e (List.mem_append_right _ List.mem_cons_self)
    rw [← List.append_assoc, deferredRtoOrigin_snoc_keep a _ e he.1 he.2.1 he.2.2]
    exact ih (fun z hz => hes z (List.mem_append_left _ hz))

/-- A received segment that is not processed and keeps the sending state keeps
the probe clock when it keeps the probe count. -/
theorem rtoProbeSince_snoc_received_np (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32) (hnp : x.d.action ≠ .process)
    (hsnd : sndState a (proj (tr ++ [.received x m])) = sndState a (proj tr))
    (hprobe : probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [.received x m]) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_snoc_received_np a tr x m hnp hsnd) hprobe

/-- After a processed ACK in the zero-window regime the probe clock is off. -/
theorem rtoProbeSince_snoc_received_zw (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (y : UInt32)
    (h : (x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime a (proj tr) || zeroWindowRegime a (proj (tr ++ [.received x m])))) = true) :
    rtoProbeSince a (tr ++ [.received x m]) y = none := by
  unfold rtoProbeSince
  dsimp only
  rw [deferredProbe_snoc_received_zw a tr x m y h, probeTransmissions_snoc_received_zw a tr x m y h]
  rfl

/-- After entries that keep the deferred origin, a probe clock that is off
stays off when the probe count is kept. -/
theorem rtoProbeSince_append_keep (a : Agreed) (tr es : List (Entry M)) (y : UInt32)
    (hes : ∀ e ∈ es, (∀ x m, e ≠ .received x m) ∧ (∀ t y s, e ≠ .lowerDeferred t y s) ∧
      (∀ t c, e ≠ .wire (.closed t c)))
    (hprobe : probeTransmissions a (tr ++ es) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ es) y = rtoProbeSince a tr y :=
  rtoProbeSince_congr (deferredRtoOrigin_append_keep a tr es hes) hprobe

/-- Two entries, neither a received segment, a lower-layer deferral nor a close,
keep the probe clock when they keep the probe count. -/
theorem rtoProbeSince_append2_keep (a : Agreed) (tr : List (Entry M)) (e1 e2 : Entry M) (y : UInt32)
    (h1 : (∀ x m, e1 ≠ .received x m) ∧ (∀ t y s, e1 ≠ .lowerDeferred t y s) ∧
      (∀ t c, e1 ≠ .wire (.closed t c)))
    (h2 : (∀ x m, e2 ≠ .received x m) ∧ (∀ t y s, e2 ≠ .lowerDeferred t y s) ∧
      (∀ t c, e2 ≠ .wire (.closed t c)))
    (hprobe : probeTransmissions a (tr ++ [e1, e2]) y = probeTransmissions a tr y) :
    rtoProbeSince a (tr ++ [e1, e2]) y = rtoProbeSince a tr y :=
  rtoProbeSince_append_keep a tr [e1, e2] y (fun e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h1
    · rcases List.mem_cons.mp he with rfl | he
      · exact h2
      · cases he) hprobe

end ProbeClock

/-- The entry at which a passive open accepts its first peer SYN (`passiveSynOffer`'s test). -/
def synTakenPe (pe : List (Entry Msg) × Entry Msg) : Bool :=
  match pe.2 with
  | .received x _ => x.seg.isInitialSyn && x.d.action == .process
  | _ => false

/-- Once found, the first accepted peer SYN stays found when entries are appended. -/
theorem synTaken_find_append {tr es : List (Entry Msg)} {pe : List (Entry Msg) × Entry Msg}
    (h : (prefixes tr).find? synTakenPe = some pe) :
    (prefixes (tr ++ es)).find? synTakenPe = some pe := by
  unfold prefixes at h ⊢
  rw [prefixesAux_append, List.find?_append, h]
  rfl

/-- With no processed arrival before it, an accepted initial SYN is the first one found. -/
theorem synTaken_find_snoc_of_noProc {tr : List (Entry Msg)} {e : Entry Msg}
    (h0 : ∀ y, Event.received y ∈ proj tr → y.d.action ≠ .process) (he : synTakenPe (tr, e) = true) :
    (prefixes (tr ++ [e])).find? synTakenPe = some (tr, e) := by
  unfold prefixes
  rw [prefixesAux_append, List.find?_append]
  have hnone : (prefixesAux [] tr).find? synTakenPe = none := by
    rw [List.find?_eq_none]
    intro pe hpe
    have hm := prefixesAux_snd_mem [] tr pe hpe
    unfold synTakenPe
    split
    · rename_i x m heq
      rw [heq] at hm
      have : Event.received x ∈ proj tr := by
        unfold proj; exact List.mem_filterMap.mpr ⟨_, hm, rfl⟩
      intro hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      exact h0 x this hb.2
    · simp
  rw [hnone]
  simp [prefixesAux, he]

/-- With no protocol events before it, an accepted initial SYN is the first one found. -/
theorem synTaken_find_snoc_of_proj_nil {tr : List (Entry Msg)} {e : Entry Msg}
    (h0 : proj tr = []) (he : synTakenPe (tr, e) = true) :
    (prefixes (tr ++ [e])).find? synTakenPe = some (tr, e) :=
  synTaken_find_snoc_of_noProc (fun y hy => by rw [h0] at hy; cases hy) he

/-- `passiveSynOffer` reads the setting before the entry `synTakenPe` finds. -/
theorem passiveSynOffer_of_find {a : Agreed} {tr : List (Entry Msg)} {r : Bool}
    {pre : List (Entry Msg)} {e : Entry Msg}
    (h : (prefixes tr).find? synTakenPe = some (pre, e)) :
    passiveSynOffer a tr r = tsOfferSetting a pre r := by
  unfold passiveSynOffer
  split
  next pre' e' hfind =>
    have h' : (prefixes tr).find? synTakenPe = some (pre', e') := by
      rw [← hfind]; congr 1; funext pe; rcases pe with ⟨q, en⟩; cases en <;> rfl
    rw [h] at h'; cases h'; rfl
  next hnone =>
    have h' : (prefixes tr).find? synTakenPe = none := by
      rw [← hnone]; congr 1; funext pe; rcases pe with ⟨q, en⟩; cases en <;> rfl
    rw [h] at h'; cases h'

/-- Every trigger of a mandatory congestion or CWR response in a connection log is followed in
the log by its closing record; the native logs each in the trigger's own reaction. With these, a
later data segment finds every response already recorded (`SentEndpointObl`'s `congRec_new_ack`,
`congRec_new_pmtu`, `ecnResp_new`, `cwndRed_new_cong`, `cwndRed_new_ece`):

* `ack`: an ACK of new data in fast recovery outside a loss episode is followed by a congestion
  record with cwnd at most the ssthresh before it (RFC 5681 section 3.2 step 6, section 4.3);
* `pmtu`: a path-MTU reduction that leaves the sender unable to send a segment of the recorded
  SMSS is followed by a congestion record (RFC 1191 section 6.4, RFC 5681 section 2);
* `ecn`: a processed ECN-Echo in ESTABLISHED, ECN on and no reduction this window, is followed
  by the halving record (RFC 3168 section 6.1.2), unless the log is now in TIME-WAIT
  (`twLive`; no data send follows in TIME-WAIT, and the native answers no ECN-Echo there);
* `cwndCong`, `cwndEce`: once ECT was sent, a cut of cwnd (not the deflation at the end of fast
  recovery), and a processed ECN-Echo at cwnd <= SMSS, are followed by `.cwndReduced`
  (RFC 3168 sections 6.1.1, 6.1.2);
* `tim`, `cwndTim`: a retransmission-timer expiry in ESTABLISHED with something outstanding
  that is not the lone zero-window probe (`onlyZeroWindowProbeOutstanding`) is followed by a
  congestion record with cwnd at most SMSS and, on a first timeout, ssthresh at most the loss
  threshold (RFC 5681 section 3.1, RFC 9293 section 3.8.6.1), and, once ECT was sent, by
  `.cwndReduced` (RFC 3168 section 6.1.2). -/
structure StreamClosed (deviceMtu : Aeneas.Std.U32) (net? : Option Network) (a : Agreed) (tr : List (Entry Msg)) : Prop where
  ack : ∀ i r m', tr[i]? = some (.received r m') →
    acksNew a (proj (tr.take i)) r = true → inRecovery a (tr.take i) = true →
    (lossEpisode a (tr.take i)).1.isNone = true →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧ c.cwnd ≤ pc.ssthresh
  pmtu : ∀ i t n, tr[i]? = some (.wire (.pathMtuReduced t n)) →
    ∀ pc, congestionNow (tr.take i) = some pc →
    ∀ net rb key, net? = some net →
    smssCap (tcpLocalConfigOf rb deviceMtu key) net a (tr.take (i + 1)) < pc.smss →
    ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c)
  ecn : ∀ i r m' pc, tr[i]? = some (.received r m') → r.d.action = .process →
    r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    twLive a (proj tr) = false →
    ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
    reducedThisWindow a (tr.take i) = false →
    ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
      c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
        else max (pc.cwnd / 2) c.smss) ∧
      c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss
  cwndCong : ∀ i t c pc, tr[i]? = some (.congestion t c) →
    congestionNow (tr.take i) = some pc → (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) →
    isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndEce : ∀ i r m' pc, tr[i]? = some (.received r m') → r.d.action = .process →
    r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
    twLive a (proj tr) = false →
    ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    congestionNow (tr.take i) = some pc →
    pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  tim : ∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → (congestionNow (tr.take i)).isSome = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.smss ∧
      (resentByTimer a (tr.take i) = false →
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
  cwndTim : ∀ i t, tr[i]? = some (.timerExpired t) →
    established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
    earliestOutstanding a (proj (tr.take i)) ≠ none →
    onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
    ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))

/-- An entry that is an ACK-bearing segment sent without SYN or RST. -/
def AckSend (e : Entry Msg) : Bool :=
  match e with
  | .sent y _ => y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst
  | _ => false

/-- Entries that send no ACK-bearing segment without SYN or RST keep `ReadSinceAck`. -/
theorem readSinceAck_append {tr es : List (Entry Msg)} (hes : ∀ e ∈ es, AckSend e = false)
    (h : ReadSinceAck tr) : ReadSinceAck (tr ++ es) := by
  intro j t n hj hjt hack hsyn hrst hlater
  have hjl : j < tr.length := by
    by_contra hge
    have hmem : (tr ++ es)[j]'hj ∈ es := by
      rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
    have hjt' : (tr ++ es)[j]'hj = .sent t n := by
      rw [List.getElem?_eq_getElem hj] at hjt; exact Option.some.inj hjt
    have := hes _ hmem
    rw [hjt'] at this
    simp [AckSend, hack, hsyn, hrst] at this
  rw [List.getElem?_append_left hjl] at hjt
  have hold := h j t n hjl hjt hack hsyn hrst (fun k hjk hk y o hy => by
    have := hlater k hjk (by simp; omega) y o (by rw [List.getElem?_append_left hk]; exact hy)
    exact this)
  rw [List.take_append_of_le_length (Nat.le_of_lt hjl), receivedStream_append', List.length_append]
  omega

/-- `UnackedRxLe` after a step that appends the events `X`: out of SYN-SENT the Agreed stays,
RCV.NXT does not move back and the right edge does not move forward (`hold`); in SYN-SENT no
old arrival is taken; each arrival of `X` still waiting for an acknowledgment is `hnew`. -/
theorem unackedRxLe_append {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p X : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed)
    (hXq : st' = .SynSent → ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false)
    (hnew : HasFourTuple st' → ∀ j rx q, p.length + j < (p ++ X).length →
      X[j]? = some (.received rx) →
      TcpProtoSpec.needsAck a' ((p ++ X).take (p.length + j)) rx = true →
      TcpProtoSpec.receiveArrival a' ((p ++ X).take (p.length + j))
        (TcpProtoSpec.receiveState a' ((p ++ X).take (p.length + j))) rx = some q →
      (∀ k t, p.length + j < k → k < (p ++ X).length → (p ++ X)[k]? = some (.sent t) →
        TcpProtoSpec.acksRx a' ((p ++ X).take (p.length + j)) rx t = false) →
      ∃ n, q.next = UInt32.ofNat n ∧ n ≤ nx' ∧ ed' < n + 2 ^ 31) :
    UnackedRxLe st' nx' ed' a' (p ++ X) := by
  intro hft'
  obtain ⟨hS, hU⟩ := h (hft0 hft')
  refine ⟨fun hs' rx hr => ?_, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact hS (hss hs') rx hr
    · exact hXq hs' rx hr
  · intro idx rx q hlt hidx hneeds hra hno
    by_cases hi : idx < p.length
    · have htake : (p ++ X).take idx = p.take idx := List.take_append_of_le_length (Nat.le_of_lt hi)
      rw [htake] at hneeds hra hno
      rw [List.getElem?_append_left hi] at hidx
      by_cases hsyn : st = .SynSent
      · exfalso
        have ht := needsAck_taken hneeds
        rw [hS hsyn rx (List.mem_of_getElem? hidx)] at ht
        cases ht
      · obtain ⟨hag, hnx, hed⟩ := hold hsyn
        subst hag
        obtain ⟨n, h1, h2, h3⟩ := hU idx rx q hi hidx hneeds hra
          (fun k t hik hk hkt => hno k t hik (by rw [List.length_append]; omega)
            (by rw [List.getElem?_append_left hk]; exact hkt))
        exact ⟨n, h1, Nat.le_trans h2 hnx, Nat.lt_of_le_of_lt hed h3⟩
    · obtain ⟨j, rfl⟩ : ∃ j, idx = p.length + j := ⟨idx - p.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hidx
      exact hnew hft' j rx q hlt hidx hneeds hra hno

/-- `UnackedRxLe` after a step that appends events with no taken arrival. -/
theorem unackedRxLe_quiet {st st' : conn.State} {nx nx' ed ed' : Nat} {a a' : Agreed}
    {p p' : List TcpProtoSpec.Event} (h : UnackedRxLe st nx ed a p)
    (hft0 : HasFourTuple st' → HasFourTuple st) (hss : st' = .SynSent → st = .SynSent)
    (hold : st ≠ .SynSent → a' = a ∧ nx ≤ nx' ∧ ed' ≤ ed) (X : List TcpProtoSpec.Event)
    (hp : p' = p ++ X) (hX : ∀ r, TcpProtoSpec.Event.received r ∈ X → r.taken = false) :
    UnackedRxLe st' nx' ed' a' p' := by
  subst hp
  exact unackedRxLe_append h hft0 hss hold (fun _ => hX) (fun _ j rx _ _ hx hn _ _ => by
    have ht := needsAck_taken hn
    rw [hX rx (List.mem_of_getElem? hx)] at ht
    cases ht)

/-- `UnackedRxLe` right after the first processed arrival of a log with none processed before,
a SYN that leaves RCV.NXT at SEG.SEQ + 1 (where the default before it puts it), in a state
other than SYN-SENT: it needs no acknowledgment of its own. -/
theorem unackedRxLe_first_syn {st : conn.State} {nx ed : Nat} {a' : Agreed} {p : List Event}
    {x : Rx} {qd : List UInt32} {fn : Option UInt32} {fd : Bool} (hnp : ∀ r ∈ TcpProtoSpec.rxs p, r.d.action ≠ .process)
    (hnone : TcpProtoSpec.receiveState a' p = none)
    (hrs : receiveState a' (p ++ [.received x]) =
      some { next := x.seg.header.seq + 1, queued := qd, fin := fn, finDone := fd })
    (hst : st ≠ .SynSent) :
    UnackedRxLe st nx ed a' (p ++ [.received x]) := by
  intro _
  refine ⟨fun h => absurd h hst, fun idx rx q hlt hidx hn _ _ => ?_⟩
  have htk := needsAck_taken hn
  have hlt' : idx < p.length + 1 := by simpa using hlt
  by_cases hi : idx < p.length
  · exfalso
    rw [List.getElem?_append_left hi] at hidx
    have hmem : rx ∈ TcpProtoSpec.rxs p :=
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hidx, rfl⟩
    have hproc : rx.d.action = .process := by
      unfold Rx.taken at htk
      simp only [Bool.and_eq_true, beq_iff_eq] at htk
      exact htk.2
    exact hnp rx hmem hproc
  · have h0 : idx = p.length := by omega
    subst h0
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hidx
    simp only [List.getElem?_cons_zero, Option.some.injEq, Event.received.injEq] at hidx
    subst rx
    rw [List.take_left] at hn
    have hs := receiveState_snoc_inv a' p (.received x)
    rw [hrs, hnone] at hs
    have hlt_self : lt32 (x.seg.header.seq + 1) (x.seg.header.seq + 1) = false := by
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
      unfold TcpProtoSpec.Before.lt32
      simp
    unfold needsAck at hn
    rw [hnone] at hn
    cases hra : receiveArrival a' p none x with
    | none => rw [hra] at hn; simp at hn
    | some q' =>
      rw [hra] at hn
      simp only [receiveStep, hra, Option.map_some, Option.some.injEq] at hs
      have hnx : q'.next = x.seg.header.seq + 1 := by
        have := congrArg ReceiveState.next hs
        simpa using this.symm
      simp only [Option.map_none, Option.getD_none, hnx, hlt_self, Bool.and_false] at hn
      cases hn

end TcpLayerTopInv

namespace TcpLayerTopInv

/-! ## Group 2 (`NotBeforeInv`): Timer lower bounds & `timers.wake` exactness -/

/-- Exact keep-alive deadline computed by `crates/layers/tcp/src/alive.rs::arm_idle`. -/
def keepAliveDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  let eligible : Bool := match row.state with
    | .Established | .CloseWait | .FinWait2 => true
    | _ => false
  let owed : Bool := match row.keep_alive_owed with
    | .Owed => true
    | .No => false
  if row.keep_alive_ms = seq.FAR ∨ eligible = false ∨ row.send.max ≠ row.send.una ∨ owed = true
  then seq.FAR.val
  else
    let byIdle := min (row.keep_alive_from.val + TcpEffect.fullMs row.keep_alive_ms.val) seq.FAR.val
    let byProbe := if 0 < row.probes_unanswered.val then
      max (min (row.last_heard.val + TcpEffect.fullMs row.keep_alive_ms.val) seq.FAR.val)
        (min (row.keep_alive_from.val + TcpEffect.fullMs (max row.settings.keep_alive_intvl_ms.val (min row.rtt.rto.val seq.FAR.val))) seq.FAR.val)
    else byIdle
    -- Never sooner than an RTO after the last keep-alive (`last_keep_alive`, `FAR` before any).
    if row.last_keep_alive = seq.FAR then byProbe
    else max byProbe (min (row.last_keep_alive.val + TcpEffect.fullMs (min row.rtt.rto.val seq.FAR.val)) seq.FAR.val)

/-- A limit reached before `FAR`: all of it has passed. -/
theorem fullMs_reached {start limit far t : Nat} (reached : min (start + TcpEffect.fullMs limit) far ≤ t)
    (early : min (start + TcpEffect.fullMs limit) far < far) : start + limit ≤ t ∧ start + limit < far := by
  unfold TcpEffect.fullMs at reached early
  omega

/-- A keep-alive deadline reached before `FAR`: its interval and an RTO after the previous
keep-alive have passed. -/
theorem KaOwedDue.at_deadline {Bf Rn : Type} {row : conn.Conn Bf Rn} {t : Nat}
    (hle : keepAliveDeadline row ≤ t) (hlt : keepAliveDeadline row < seq.FAR.val) :
    (if 0 < row.probes_unanswered.val then
      row.last_heard.val + row.keep_alive_ms.val ≤ t ∧
      row.last_heard.val + row.keep_alive_ms.val < seq.FAR.val
     else
      row.keep_alive_from.val + row.keep_alive_ms.val ≤ t ∧
      row.keep_alive_from.val + row.keep_alive_ms.val < seq.FAR.val) ∧
    (row.last_keep_alive ≠ seq.FAR → row.last_keep_alive.val + row.rtt.rto.val ≤ t) := by
  unfold keepAliveDeadline at hle hlt
  dsimp only at hle hlt ⊢
  by_cases h1 : row.keep_alive_ms = seq.FAR ∨
      (match row.state with
        | conn.State.Established => true
        | conn.State.CloseWait => true
        | conn.State.FinWait2 => true
        | _ => false) = false ∨
      row.send.max ≠ row.send.una ∨
      (match row.keep_alive_owed with
        | conn.KeepAlive.Owed => true
        | conn.KeepAlive.No => false) = true
  · simp only [h1, ↓reduceIte] at hle hlt; exact False.elim (Nat.lt_irrefl _ hlt)
  · simp only [h1, ↓reduceIte] at hle hlt
    by_cases hp : 0 < row.probes_unanswered.val <;>
      by_cases hlka : row.last_keep_alive = seq.FAR <;>
      simp only [hp, hlka, ↓reduceIte, max_le_iff, max_lt_iff] at hle hlt ⊢
    · exact ⟨fullMs_reached hle.1 hlt.1, fun hl => absurd rfl hl⟩
    · have resent := fullMs_reached hle.2 hlt.2
      exact ⟨fullMs_reached hle.1.1 hlt.1.1, fun _ => by omega⟩
    · exact ⟨fullMs_reached hle hlt, fun hl => absurd rfl hl⟩
    · have resent := fullMs_reached hle.2 hlt.2
      exact ⟨fullMs_reached hle.1 hlt.1, fun _ => by omega⟩

/-- Exact user-timeout deadline computed by `crates/layers/tcp/src/alive.rs::user_timeout_deadline`. -/
def userTimeoutDeadline {Bf Rn : Type} (row : conn.Conn Bf Rn) : Nat :=
  let inactive : Bool := match row.state with
    | .Closed | .Listen | .TimeWait => true
    | _ => false
  let synState : Bool := row.send.una == row.send.iss
  let answered : Bool := match row.probe_answered with
    | .Yes => true
    | .No => false
  if row.user_timeout_ms = seq.FAR ∨ inactive = true
  then seq.FAR.val
  else if row.send.window = 0#u64 ∧ answered = true ∧ synState = false
  then seq.FAR.val
  else if TcpEffect.undelivered row then
    if TcpEffect.halfOpenPassive row = true then
      if row.incarnation.retrans.retransmissions = 0#u8 then seq.FAR.val
      else if TcpEffect.resendLeft row then min (row.retrans.retry_since.val + row.user_timeout_ms.val) seq.FAR.val
        else max (min (row.retrans.retry_since.val + row.user_timeout_ms.val) seq.FAR.val)
          (TcpEffect.resendUntil row).val
    else
      min ((TcpEffect.undeliveredSince row).val + row.user_timeout_ms.val) seq.FAR.val
  else if row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val then
    max (min (row.incarnation.idle_timeout_from.val + row.user_timeout_ms.val) seq.FAR.val)
        (min (row.keep_alive_from.val + TcpEffect.fullMs (min row.rtt.rto.val seq.FAR.val)) seq.FAR.val)
  else seq.FAR.val

/-- Whether a row's idle timer (`keep_alive` or `user_timeout`) is validly armed,
matching `crates/layers/tcp/src/alive.rs` (`arm_idle` / `user_timeout_deadline`). -/
def IdleEligibleOrUserTimeoutActive {Bf Rn : Type} (row : conn.Conn Bf Rn) : Prop :=
  row.idle = conn.Idle.On ∧
  ((row.keep_alive_at ≠ seq.FAR ∧
      row.keep_alive_ms ≠ seq.FAR ∧
      row.keep_alive_owed = conn.KeepAlive.No ∧
      (row.state = .Established ∨ row.state = .CloseWait ∨ row.state = .FinWait2) ∧
      row.send.max = row.send.una) ∨
   (row.user_timeout_at ≠ seq.FAR ∧
      row.user_timeout_ms ≠ seq.FAR ∧
      HasFourTuple row.state ∧
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes ∧
         row.send.una ≠ row.send.iss) ∧
      (TcpEffect.undelivered row = true ∨
       (row.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ row.probes_unanswered.val))))

end TcpLayerTopInv

namespace TcpLayerTopFrame
open TcpLayerTopInv

section ProbeAt
variable {Bf Rn : Type}

/-- After SND.UNA moved up, a recorded probe no longer names it. -/
theorem probeAt_advance {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (hadv : row.send.una.val < row'.send.una.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hclear : probeLatched a' q' = false) :
    ProbeAtSync row' a' q' := by
  refine probeAt_holds (fun _ _ => ?_) (fun hl => absurd hl hst)
    (fun _ _ hl => absurd (hl.symm.trans hclear) (by decide))
  rw [hpa]
  rcases probeAt_of_live h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, -⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨fun e => ?_, fun e => ?_⟩, by omega, fun he => ?_⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · have := congrArg UScalar.val he
      omega

/-- A row whose SND.UNA and SND.MAX are kept and whose recorded probe is kept, against a log
that keeps the latch. -/
theorem probeAt_same {row row' : conn.Conn Bf Rn} {a a' : TcpProtoSpec.Agreed} {q q' : List TcpProtoSpec.Event}
    (h : ProbeAtSync row a q) (hft : HasFourTuple row.state)
    (hntw : row.state ≠ .TimeWait)
    (hpa : row'.retrans.probe_at = row.retrans.probe_at)
    (huna : row'.send.una = row.send.una) (hmax : row.send.max.val ≤ row'.send.max.val)
    (hst : row'.state ≠ .Listen)
    (hpre : row'.state = .SynSent ∨ row'.state = .SynReceived →
      row.state = .SynSent ∨ row.state = .SynReceived)
    (hlatch : probeLatched a' q' = probeLatched a q) :
    ProbeAtSync row' a' q' := by
  refine probeAt_holds (fun _ _ => ?_) (fun hl => absurd hl hst)
    (fun _ _ hl => by rw [hpa, huna]; exact probeAt_of_latched h hft hntw (hlatch.symm.trans hl))
  rw [hpa, huna]
  rcases probeAt_of_live h hft hntw with h0 | ⟨⟨s1, s2⟩, h1, h2⟩
  · exact Or.inl h0
  · refine Or.inr ⟨⟨fun e => ?_, fun e => ?_⟩, h1, fun he => ⟨by have := (h2 he).1; omega, hlatch.trans (h2 he).2⟩⟩
    · rcases hpre (Or.inl e) with e' | e'
      · exact s1 e'
      · exact s2 e'
    · rcases hpre (Or.inr e) with e' | e'
      · exact s1 e'
      · exact s2 e'

end ProbeAt
end TcpLayerTopFrame
