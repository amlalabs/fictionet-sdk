import TcpProtoSpec.Progress
import TcpProtoSpec.WireRoundTrip

/-!
# Never stuck when the closing reset is owed

`TcpProtoSpec.Progress.never_stuck` leaves out a log that owes the reset of
`RxAction.rstClose`: for a SYN in the window of a
synchronized connection without the RFC 5961 mitigation, "send a reset,
... all segment queues should be flushed, ... enter the CLOSED state"
(RFC 9293 §3.10.7.4). The
only entry allowed after such a log is a segment sent (`EventOk`).

`reset_never_stuck`: after every correct log that has not ended and owes
that reset, the reset of `RstFormOk` for the offending segment, encoded by
`WireRoundTrip.encode`, is a correct next entry, and it ends the
connection. `never_stuck_all` puts it together with `never_stuck`: every
correct log that has not ended has a correct next entry.

The reset owed is exactly that one (`owed_of_awaiting`) because the arrival
that owes it flushes the replies owed before it (`owedStep`, §3.10.7.4 "all
segment queues should be flushed").
-/

namespace TcpProtoSpec.ResetProgress

open TcpProtoSpec TcpProtoSpec.Progress TcpProtoSpec.WireRoundTrip

/-! ## Appending an entry -/

theorem ended_append (tr : List Event) (e : Event) :
    ended (tr ++ [e]) = (ended tr || match e with
      | .closed _ _ => true
      | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
      | .sent _ => awaitingRstClose tr
      | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _ | .pathProbeRequested _ _ _ | .closeRequested _ =>
        false) := by
  unfold ended
  rw [withPrefix_append, List.any_append]
  cases e <;> simp

theorem lastRxTx_append (tr : List Event) (e : Event) :
    lastRxTx (tr ++ [e]) = match e with
      | .sent _ | .received _ => some e
      | _ => lastRxTx tr := by
  unfold lastRxTx
  rw [List.filter_append]
  cases e <;> simp

theorem owedReplies_append (a : Agreed) (tr : List Event) (e : Event) :
    owedReplies a (tr ++ [e]) = owedStep a (owedReplies a tr) (tr, e) := by
  unfold owedReplies
  rw [withPrefix_append, List.foldl_append]
  rfl

/-- A log that has not ended and owes the closing reset owes exactly that
reset: the arrival that owes it flushed the replies owed before it, and
only entries that are not segments, which keep the replies owed, came
after it. -/
theorem owed_of_awaiting (a : Agreed) :
    ∀ (tr : List Event), awaitingRstClose tr = true → ended tr = false →
      ∃ r, r ∈ rxs tr ∧ r.d.action = .rstClose ∧ owedReplies a tr = [.rst r.seg] := by
  suffices h : ∀ n (tr : List Event), tr.length = n → awaitingRstClose tr = true → ended tr = false →
      ∃ r, r ∈ rxs tr ∧ r.d.action = .rstClose ∧ owedReplies a tr = [.rst r.seg] from
    fun tr => h tr.length tr rfl
  intro n
  induction n with
  | zero =>
    intro tr hl h
    rw [List.length_eq_zero_iff.mp hl] at h
    simp [awaitingRstClose, lastRxTx] at h
  | succ n ihn =>
    intro tr hl haw hend
    obtain ⟨l, e, rfl⟩ : ∃ l e, tr = l ++ [e] := by
      rcases List.eq_nil_or_concat tr with h | ⟨l, e, h⟩
      · subst h; simp at hl
      · exact ⟨l, e, by rw [h, List.concat_eq_append]⟩
    have ih := ihn l (by simp at hl; omega)
    rw [ended_append, Bool.or_eq_false_iff] at hend
    unfold awaitingRstClose at haw
    rw [lastRxTx_append] at haw
    cases e with
    | received r =>
      simp only at haw
      have hact : r.d.action = .rstClose := by simpa using haw
      refine ⟨r, by simp [rxs, Event.rx?], hact, ?_⟩
      rw [owedReplies_append]
      simp [owedStep, demandedReply, hact]
    | sent x => simp at haw
    | closed t c => simp at hend
    | cwndReduced t =>
      obtain ⟨r, hr, hact, ho⟩ := ih haw hend.1
      exact ⟨r, by simp [rxs, Event.rx?] at hr ⊢; exact hr, hact, by rw [owedReplies_append, ho]; rfl⟩
    | closeRequested t =>
      obtain ⟨r, hr, hact, ho⟩ := ih haw hend.1
      exact ⟨r, by simp [rxs, Event.rx?] at hr ⊢; exact hr, hact, by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuReduced t n =>
      obtain ⟨r, hr, hact, ho⟩ := ih haw hend.1
      exact ⟨r, by simp [rxs, Event.rx?] at hr ⊢; exact hr, hact, by rw [owedReplies_append, ho]; rfl⟩
    | pathMtuConfirmed t n =>
      obtain ⟨r, hr, hact, ho⟩ := ih haw hend.1
      exact ⟨r, by simp [rxs, Event.rx?] at hr ⊢; exact hr, hact, by rw [owedReplies_append, ho]; rfl⟩
    | pathProbeRequested t y n =>
      obtain ⟨r, hr, hact, ho⟩ := ih haw hend.1
      exact ⟨r, by simp [rxs, Event.rx?] at hr ⊢; exact hr, hact, by rw [owedReplies_append, ho]; rfl⟩

/-! ## The reset -/

/-- The reset of `RstFormOk` for the offending segment `o` (RFC 9293
§3.10.7.1, used by §3.10.7.4): if `o` has ACK, `<SEQ=SEG.ACK><CTL=RST>`,
otherwise `<SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>`; no options, no data,
a zero window. -/
def resetFor (o : Segment) : Segment :=
  { header :=
      { srcPort := o.header.dstPort, dstPort := o.header.srcPort,
        seq := if o.header.flags.ack then o.header.ack else 0,
        ack := if o.header.flags.ack then 0 else o.header.seq + UInt32.ofNat o.segLen,
        dataOffset := 5, reserved := 0,
        flags := { cwr := false, ece := false, urg := false, ack := !o.header.flags.ack, psh := false,
                   rst := true, syn := false, fin := false },
        window := 0, checksum := 0, urgent := 0 },
    options := [], data := [] }

/-- The reset as sent at time `t`: its octets from `WireRoundTrip.encode`, a
transport message of 20 octets, no IP options, nothing urgent, nothing held. -/
def resetTx (net : Network) (o : Segment) (t : Nat) : Tx :=
  { t := t, bytes := encode net (resetFor o), seg := sent net (resetFor o), ect := false,
    loc := { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } }

theorem resetTx_length (net : Network) (o : Segment) (t : Nat) : (resetTx net o t).bytes.length = 20 := by
  simp [resetTx, encode, resetFor, optionAreaOf, optionBytes]

theorem resetTx_encodes (net : Network) (o : Segment) (t : Nat) :
    Encodes net (resetTx net o t).seg (resetTx net o t).bytes :=
  encode_encodes net (resetFor o) ⟨by simp [resetFor], by simp [resetFor, optionAreaOf, optionBytes]⟩
    (by cases net <;> simp [resetFor, optionAreaOf, optionBytes, maxSegmentLen])

/-- The fields of the reset. -/
theorem resetTx_seg (net : Network) (o : Segment) (t : Nat) :
    (resetTx net o t).seg.header.flags =
      { cwr := false, ece := false, urg := false, ack := !o.header.flags.ack, psh := false,
        rst := true, syn := false, fin := false } ∧
    (resetTx net o t).seg.options = [] ∧ (resetTx net o t).seg.data = [] ∧
    (resetTx net o t).seg.header.window = 0 ∧
    (resetTx net o t).seg.header.srcPort = o.header.dstPort ∧
    (resetTx net o t).seg.header.dstPort = o.header.srcPort ∧
    (resetTx net o t).seg.header.seq = (if o.header.flags.ack then o.header.ack else 0) ∧
    (resetTx net o t).seg.header.ack =
      (if o.header.flags.ack then 0 else o.header.seq + UInt32.ofNat o.segLen) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem resetTx_form (net : Network) (o : Segment) (t : Nat) : RstFormOk o (resetTx net o t).seg := by
  obtain ⟨hf, _, _, _, hs, hd, hq, ha⟩ := resetTx_seg net o t
  unfold RstFormOk
  rw [hf, hs, hd]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases hk : o.header.flags.ack
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, true_and]
    rw [hq, ha, hk]
    simp
  · simp only [↓reduceIte, Bool.not_true, true_and]
    rw [hq, hk]
    simp

/-! ## The path limit is never below the fixed header -/

theorem withPrefixAux_mem (acc l : List Event) (e : Event) (he : e ∈ l) :
    ∃ q, (q, e) ∈ withPrefixAux acc l := by
  induction l generalizing acc with
  | nil => cases he
  | cons x r ih =>
    rcases List.mem_cons.mp he with h | h
    · subst h
      exact ⟨acc, by simp [withPrefixAux]⟩
    · obtain ⟨q, hq⟩ := ih (acc ++ [x]) h
      exact ⟨q, by simp [withPrefixAux, hq]⟩

theorem pathLimit_ge (cfg : LocalConfig) (p : List Event) (h0 : fixedHeaderLen ≤ cfg.initialPathLimit)
    (h : ∀ e ∈ p, ∀ t n, (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → fixedHeaderLen ≤ n) :
    fixedHeaderLen ≤ pathLimit cfg p := by
  unfold pathLimit
  suffices hs : ∀ (l : List Event) acc, fixedHeaderLen ≤ acc → (∀ e ∈ l, ∀ t n,
      (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) → fixedHeaderLen ≤ n) →
      fixedHeaderLen ≤ l.foldl (fun limit e => match e with
        | .pathMtuReduced _ n => min limit n
        | .pathMtuConfirmed _ n => min cfg.initialPathLimit n
        | _ => limit) acc from hs p _ h0 h
  intro l
  induction l with
  | nil => intro acc hacc _; exact hacc
  | cons e r ih =>
    intro acc hacc hl
    simp only [List.foldl_cons]
    apply ih _ _ (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
    cases e with
    | pathMtuReduced t n => exact Nat.le_min.mpr ⟨hacc, hl _ (List.mem_cons_self ..) t n (.inl rfl)⟩
    | pathMtuConfirmed t n => exact Nat.le_min.mpr ⟨h0, hl _ (List.mem_cons_self ..) t n (.inr rfl)⟩
    | _ => exact hacc

theorem pathLimit_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) : fixedHeaderLen ≤ pathLimit ((cfgOf secret).pathVersion net.version) tr := by
  apply pathLimit_ge _ _ hv.2.2.2.2.1
  intro e he t n hn
  obtain ⟨q, hq⟩ := withPrefixAux_mem [] tr e he
  have hev := hv.2.2.2.2.2.2.2.2.2.2.2 (q, e) hq
  rcases hn with rfl | rfl <;> exact hev.2.2.2.2.2.2.1

/-! ## Appending the reset keeps the log's other values -/

section
variable (net : Network) (o : Segment) (t : Nat) (tr : List Event)

theorem txs_reset : txs (tr ++ [.sent (resetTx net o t)]) = txs tr ++ [resetTx net o t] := by
  simp [txs, List.filterMap_append, Event.tx?]

theorem rxs_reset : rxs (tr ++ [.sent (resetTx net o t)]) = rxs tr := by
  simp [rxs, List.filterMap_append, Event.rx?]

theorem ourSyns_reset : ourSyns (tr ++ [.sent (resetTx net o t)]) = ourSyns tr := by
  simp [ourSyns, txs_reset, (resetTx_seg net o t).1, Segment.isSyn]

theorem peerSyn_reset : peerSyn (tr ++ [.sent (resetTx net o t)]) = peerSyn tr := by
  simp [peerSyn, rxs_reset]

theorem peerSyns_reset : peerSyns (tr ++ [.sent (resetTx net o t)]) = peerSyns tr := by
  unfold peerSyns
  rw [rxs_reset, withPrefix_append, List.findSome?_append]
  simp

theorem crossingAckSeen_reset :
    crossingAckSeen (tr ++ [.sent (resetTx net o t)]) = crossingAckSeen tr := by
  have hsyn : (resetTx net o t).seg.isSyn = false := by simp [Segment.isSyn, (resetTx_seg net o t).1]
  have hini : (resetTx net o t).seg.isInitialSyn = false := by
    simp [Segment.isInitialSyn, (resetTx_seg net o t).1]
  unfold crossingAckSeen
  rw [txs_reset, rxs_reset, List.find?_append]
  simp only [List.find?_cons, hini, List.find?_nil]
  cases hf : (txs tr).find? (·.seg.isInitialSyn) with
  | none => rfl
  | some ours => simp [List.filter_append, hsyn]

theorem agreedOk_reset (v : IpVersion) (r : Nat) (a : Agreed) :
    AgreedOk v r (tr ++ [.sent (resetTx net o t)]) a ↔ AgreedOk v r tr a := by
  unfold AgreedOk handshakeSeen crossingSyns windowScaleSeen crossingOptionsSettled
  rw [peerSyn_reset, peerSyns_reset, ourSyns_reset, crossingAckSeen_reset, rxs_reset]

theorem sndState_reset (a : Agreed) : sndState a (tr ++ [.sent (resetTx net o t)]) = sndState a tr := by
  rw [ZeroWindow.sndState_append]
  simp [sndStep, (resetTx_seg net o t).1]

theorem acksSpent_reset (a : Agreed) : acksSpent a (tr ++ [.sent (resetTx net o t)]) = acksSpent a tr := by
  unfold acksSpent
  rw [withPrefix_append, List.filter_append]
  simp [bareAck, (resetTx_seg net o t).1]

theorem bytesSent_reset : bytesSent (tr ++ [.sent (resetTx net o t)]) = bytesSent tr := by
  funext t'
  have hd : (resetTx net o t).seg.data.length = 0 := by rw [(resetTx_seg net o t).2.2.1]; rfl
  simp only [bytesSent, txs_reset, List.filter_append, List.map_append, List.sum_append]
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp [hd]

end

/-- MUST-40 after appending an entry that is not an arrival, at the time of
the last entry. -/
theorem ackDeadlinesOk_noRx {e : Event} (he : e.rx? = none) (a : Agreed) (tr : List Event)
    (h : AckDeadlinesOk a tr) (htime : e.time = lastTime tr) :
    AckDeadlinesOk a (tr ++ [e]) := by
  intro i j r hij hi hn ⟨x, hx, hlate⟩
  have hilen : i < tr.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp at this
    rcases Nat.lt_or_ge i tr.length with h' | h'
    · exact h'
    · exfalso
      have hi' : i = tr.length := by omega
      subst hi'
      simp at hi
      subst hi
      simp [Event.rx?] at he
  have hi' : tr[i]? = some (.received r) := by
    rwa [List.getElem?_append_left hilen] at hi
  have htake : (tr ++ [e]).take i = tr.take i := List.take_append_of_le_length (by omega)
  rw [htake] at hn ⊢
  rcases Nat.lt_or_ge j tr.length with hj | hj
  · rw [List.getElem?_append_left hj] at hx
    obtain ⟨k, t, hik, hkj, hk, htime', hacks⟩ := h i j r hij hi' hn ⟨x, hx, hlate⟩
    exact ⟨k, t, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hk, htime', hacks⟩
  · have hjl : j = tr.length := by
      have := (List.getElem?_eq_some_iff.1 hx).1
      simp at this
      omega
    subst hjl
    rw [List.getElem?_append_right (Nat.le_refl _)] at hx
    simp at hx
    subst hx
    obtain ⟨l, y, hly⟩ : ∃ l y, tr = l ++ [y] := by
      rcases List.eq_nil_or_concat tr with h' | ⟨l, y, h'⟩
      · subst h'; simp at hilen
      · exact ⟨l, y, by rw [h', List.concat_eq_append]⟩
    have hylast : tr.getLast? = some y := by simp [hly]
    have hyidx : tr[tr.length - 1]? = some y := by
      rw [List.getElem?_eq_getElem (by omega)]
      simp [hly]
    rw [htime] at hlate
    simp only [lastTime, hylast, Option.map_some, Option.getD_some] at hlate
    have hlt : i < tr.length - 1 := by
      rcases Nat.lt_or_ge i (tr.length - 1) with h' | h'
      · exact h'
      · have hieq : i = tr.length - 1 := by omega
        subst hieq
        rw [hyidx] at hi'
        cases hi'
        simp [Event.time, ackDelayMs] at hlate
    obtain ⟨k, t, hik, hkj, hk, htime', hacks⟩ := h i (tr.length - 1) r hlt hi' hn ⟨y, hyidx, hlate⟩
    exact ⟨k, t, hik, by omega, by rw [List.getElem?_append_left (by omega)]; exact hk, htime', hacks⟩

theorem timesOk_lastTime (tr : List Event) (e : Event) (h : e.time = lastTime tr) :
    ∀ x, tr.getLast? = some x → x.time ≤ e.time := by
  intro x hx
  simp [h, lastTime, hx]

/-- When the closing reset is owed, the last entry is no reset of this
side's own. -/
theorem pendingAbort_of_awaiting (a : Agreed) (tr : List Event) (h : awaitingRstClose tr = true) :
    pendingAbort a tr = false := by
  unfold pendingAbort
  cases hl : tr.getLast? with
  | none => rfl
  | some e =>
    cases e with
    | sent x =>
      exfalso
      obtain ⟨l, rfl⟩ : ∃ l, tr = l ++ [.sent x] := by
        rcases List.eq_nil_or_concat tr with h' | ⟨l, y, h'⟩
        · subst h'; simp at hl
        · rw [h', List.concat_eq_append] at hl ⊢
          simp at hl
          exact ⟨l, by rw [hl]⟩
      unfold awaitingRstClose at h
      rw [lastRxTx_append] at h
      simp at h
    | _ => rfl

/-! ## The reset meets the sending rules -/

theorem reset_sendRules (cfg : LocalConfig) (a : Agreed) (p : List Event) (net : Network) (o : Segment)
    (t : Nat) (hown : owedReplies a p = [.rst o]) : SendRules net cfg a p (resetTx net o t) := by
  obtain ⟨hf, hopt, hdata, hwin, -, -, -, -⟩ := resetTx_seg net o t
  have hform := resetTx_form net o t
  unfold SendRules
  rw [hown]
  simp only [ReplyOk]
  have hloc : (resetTx net o t).loc =
      { rcvWnd := 0, ipOptionSize := 0, sndUp := none, held := fun _ => false } := rfl
  have hect : (resetTx net o t).ect = false := rfl
  simp [hf, hopt, hdata, hwin, hloc, hect, Segment.mssValues, Segment.wsValues, Segment.tsValues,
    Segment.sackValues, Segment.hasSackPermitted, Segment.isSynAck, Segment.isEcnSetupSynAck,
    SendSequenceOk, DataWindowOk, OfferedEdgeOk, keepAliveForm, newData, hform]

/-- The reset meets every rule of a sent segment (`SendOk`): its encoding,
the sending rules, the path MTU, the sizes. -/
theorem reset_sendOk {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event} (o : Segment)
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hown : owedReplies a tr = [.rst o]) :
    SendOk net (cfgOf secret) a tr (resetTx net o (lastTime tr)) := by
  have hlen := resetTx_length net o (lastTime tr)
  have hpl := pathLimit_valid hv
  have hmax : 20 ≤ maxSegmentLen net := by cases net <;> simp [maxSegmentLen]
  refine ⟨resetTx_encodes net o _, reset_sendRules _ a tr net o _ hown, ?_, ?_, ?_, ?_⟩
  · intro _ _
    refine ⟨rfl, ?_⟩
    show (resetTx net o (lastTime tr)).bytes.length + 0 ≤ pathLimit ((cfgOf secret).pathVersion net.version) tr
    rw [hlen]
    exact hpl
  · show (resetTx net o (lastTime tr)).bytes.length + 0 ≤ _
    rw [hlen]
    exact hmax
  · show (resetTx net o (lastTime tr)).bytes.length + 0 ≤ pathLimit ((cfgOf secret).pathVersion net.version) tr
    rw [hlen]
    exact hpl
  · unfold SegmentSizeOk
    rw [(resetTx_seg net o _).2.2.1]
    exact Nat.zero_le _

/-! ## An arrival left unprocessed leaves the closing states as they were -/

section
variable {a : Agreed} {r : Rx} (hr : r.d.action = .rstClose) (tr : List Event)
include hr

theorem sndState_unprocessed : sndState a (tr ++ [.received r]) = sndState a tr := by
  rw [ZeroWindow.sndState_append]
  simp [sndStep, hr]

theorem peerFinSeq_unprocessed : peerFinSeq a (tr ++ [.received r]) = peerFinSeq a tr := by
  simp only [peerFinSeq, receiveState, withPrefix_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  generalize List.foldl (receiveStep a) none (withPrefix tr) = o
  have ht : r.taken = false := by simp [Rx.taken, hr]
  cases o with
  | none => simp [receiveStep, receiveArrival, ht]
  | some q =>
    simp only [receiveStep, receiveArrival, ht, Bool.not_false, ↓reduceIte, Option.map_some,
      Option.bind_some]
    cases hf : q.finDone with
    | false => simp
    | true => simp [Option.filter]; cases q.fin <;> rfl

omit hr in
theorem ourFinSeq_unprocessed : ourFinSeq (tr ++ [.received r]) = ourFinSeq tr := by
  simp [ourFinSeq, txs, List.filterMap_append, Event.tx?]

omit hr in
theorem activeClose_unprocessed : activeClose a (tr ++ [.received r]) = activeClose a tr := by
  unfold activeClose
  rw [withPrefix_append, List.find?_append]
  cases (withPrefix tr).find? _ <;> simp

theorem lastAck_unprocessed : lastAck a (tr ++ [.received r]) = lastAck a tr := by
  simp [lastAck, activeClose_unprocessed tr, ourFinSeq_unprocessed tr, peerFinSeq_unprocessed hr]

theorem ourFinAcked_unprocessed : ourFinAcked a (tr ++ [.received r]) = ourFinAcked a tr := by
  simp [ourFinAcked, ourFinSeq_unprocessed tr, sndState_unprocessed hr]

theorem timeWait_unprocessed : timeWait a (tr ++ [.received r]) = timeWait a tr := by
  simp [timeWait, activeClose_unprocessed tr, ourFinAcked_unprocessed hr, peerFinSeq_unprocessed hr]

theorem twAnchor_unprocessed : twAnchor a (tr ++ [.received r]) = twAnchor a tr := by
  unfold twAnchor
  rw [withPrefix_append, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [timeWait_unprocessed hr]
  have hrs : restartsTimeWait a tr r = false := by simp [restartsTimeWait, hr]
  by_cases h : timeWait a tr = true <;> simp [h, hrs]

end

/-- When the closing reset is owed, the connection is neither in LAST-ACK
with its FIN acknowledged nor past its time-wait timeout: the arrival that
owes the reset was allowed there, so the connection was in neither state,
and left unprocessed it changed neither. -/
theorem awaiting_not_closing {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hrst : awaitingRstClose tr = true) :
    (lastAck a tr = true → ourFinAcked a tr = false) ∧
    (timeWait a tr = true → lastTime tr < twAnchor a tr + 2 * mslMs) := by
  rcases List.eq_nil_or_concat tr with h | ⟨p, e, h⟩
  · subst h; simp [awaitingRstClose, lastRxTx] at hrst
  · rw [List.concat_eq_append] at h
    subst h
    have hev := hv.2.2.2.2.2.2.2.2.2.2.2 (p, e) (by rw [withPrefix_append]; simp)
    unfold awaitingRstClose at hrst
    rw [lastRxTx_append] at hrst
    cases e with
    | received r =>
      have hact : r.d.action = .rstClose := by simpa using hrst
      obtain ⟨_, _, _, _, hla, htw, _⟩ := hev
      rw [lastAck_unprocessed hact, ourFinAcked_unprocessed hact, timeWait_unprocessed hact,
        twAnchor_unprocessed hact]
      refine ⟨fun hl => ?_, fun ht => ?_⟩
      · cases hf : ourFinAcked a p with
        | false => rfl
        | true => obtain ⟨_, h⟩ := hla hl hf; cases h
      · have hlt : ¬twAnchor a p + 2 * mslMs ≤ r.t := fun hle => by
          obtain ⟨_, h⟩ := htw ht hle; cases h
        simp only [lastTime, List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some, Event.time]
        omega
    | sent x => simp at hrst
    | cwndReduced t =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)
    | pathMtuReduced t n =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)
    | pathMtuConfirmed t n =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)
    | pathProbeRequested t y n =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)
    | closed t c =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)
    | closeRequested t =>
      simp only at hrst
      exact absurd (hev.2.2.1 (by unfold awaitingRstClose; rw [hrst])) (by simp)

/-- **Never stuck when the closing reset is owed.** After every correct log
that has not ended and owes the reset of `rstClose` (RFC 9293 §3.10.7.4:
"send a reset, ... enter the CLOSED state"), that reset, for the offending
segment, at the time of the last entry, is a correct next entry, and it ends
the connection. -/
theorem reset_never_stuck {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hend : ended tr = false)
    (hrst : awaitingRstClose tr = true) :
    ∃ r, r ∈ rxs tr ∧ r.d.action = .rstClose ∧
      ValidTrace cfgOf secret net tolPpm a (tr ++ [.sent (resetTx net r.seg (lastTime tr))]) ∧
      ended (tr ++ [.sent (resetTx net r.seg (lastTime tr))]) = true := by
  obtain ⟨r, hr, hact, hown⟩ := owed_of_awaiting a tr hrst hend
  refine ⟨r, hr, hact, ?_, ?_⟩
  · obtain ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩ := hv
    refine ⟨?_, h1, h2, ?_, h3, h4, timesOk_append tr _ htimes (timesOk_lastTime tr _ rfl), ?_, ?_,
      ackDeadlinesOk_noRx rfl a tr hdead rfl, ?_, ?_⟩
    · -- The reset's ports are the offending segment's, reversed: those of the connection.
      unfold ConnectionPortsOk at hports ⊢
      have hrx : (r.seg.header.dstPort, r.seg.header.srcPort) ∈ tr.filterMap fun e =>
          match e with
          | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
          | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
          | _ => none := by
        simp only [rxs, List.mem_filterMap] at hr
        obtain ⟨e, he, hre⟩ := hr
        cases e <;> simp [Event.rx?] at hre
        subst hre
        exact List.mem_filterMap.mpr ⟨_, he, rfl⟩
      have hx : ((resetTx net r.seg (lastTime tr)).seg.header.srcPort,
          (resetTx net r.seg (lastTime tr)).seg.header.dstPort) =
          (r.seg.header.dstPort, r.seg.header.srcPort) := by
        rw [(resetTx_seg net r.seg _).2.2.2.2.1, (resetTx_seg net r.seg _).2.2.2.2.2.1]
      rw [List.filterMap_append]
      simp only [List.filterMap_cons, List.filterMap_nil, hx, List.mem_append, List.mem_singleton]
      rintro p (hp | rfl) q (hq | rfl)
      · exact hports p hp q hq
      · exact hports p hp _ hrx
      · exact hports _ hrx q hq
      · rfl
    · intro cap hc
      rw [sndState_reset]
      exact hcap cap hc
    · rw [txs_reset, bytesSent_reset, List.any_append]
      have : (resetTx net r.seg (lastTime tr)).seg.tsValues = [] := by
        simp [Segment.tsValues, (resetTx_seg net r.seg (lastTime tr)).2.1]
      simp only [List.any_cons, this, List.any_nil, Bool.or_false]
      exact hts
    · rw [ourSyns_reset]
      exact hisn
    · constructor
      · intro n
        rcases Nat.lt_or_ge tr.length n with hn | hn
        · rw [List.take_of_length_le (by simp; omega), acksSpent_reset, rxs_reset]
          have := hcount.1 tr.length
          rwa [List.take_length] at this
        · rw [List.take_append_of_le_length hn]
          exact hcount.1 n
      · intro pe hpe
        rw [withPrefix_append, List.mem_append] at hpe
        rcases hpe with hpe | hpe
        · exact hcount.2 pe hpe
        · simp at hpe
          subst hpe
          intro hba
          have hrstf : (resetTx net r.seg (lastTime tr)).seg.header.flags.rst = true := by
            rw [(resetTx_seg net r.seg (lastTime tr)).1]
          simp [bareAck, hrstf] at hba
    · intro pe hpe
      rw [withPrefix_append, List.mem_append] at hpe
      rcases hpe with hpe | hpe
      · exact hevs pe hpe
      · simp at hpe
        subst hpe
        obtain ⟨hla, htw⟩ := awaiting_not_closing
          ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩ hrst
        refine ⟨(agreedOk_reset net r.seg _ tr _ _ a).2 (agreedOk_of_valid
          ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩), hend,
          fun _ => ⟨_, rfl⟩, ?_, ?_, ?_, reset_sendOk r.seg
          ⟨hports, h1, h2, hcap, h3, h4, htimes, hts, hisn, hdead, hcount, hevs⟩ hown⟩
        · intro hp
          rw [pendingAbort_of_awaiting a tr hrst] at hp
          cases hp
        · intro hl hf
          rw [hla hl] at hf
          cases hf
        · intro ht hle
          have := htw ht
          simp only [Event.time, resetTx] at hle
          omega
  · rw [ended_append]
    simp [hrst]

/-- **Never stuck, every case.** After every correct log of a connection
that has not ended, some entry is a correct next entry: the closing reset
when the log owes it (`reset_never_stuck`), otherwise the deletion of
`Progress.never_stuck`. -/
theorem never_stuck_all {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List Event}
    (hv : ValidTrace cfgOf secret net tolPpm a tr) (hend : ended tr = false) :
    ∃ e, ValidTrace cfgOf secret net tolPpm a (tr ++ [e]) := by
  cases hrst : awaitingRstClose tr with
  | true =>
    obtain ⟨r, _, _, hv', _⟩ := reset_never_stuck hv hend hrst
    exact ⟨_, hv'⟩
  | false => exact ⟨_, (never_stuck hv hend hrst).1⟩

/-! ## A log that owes the closing reset -/

open TcpProtoSpec.Satisfiable in
/-- After the data exchange of `conn` (RCV.NXT 5007), the peer's <SYN> at
sequence number 5010, inside the window. Without the RFC 5961 mitigation
(`exWireConfig.rfc5961Syn = false`) the receiver resets the connection
(RFC 9293 §3.10.7.4 fourth check, "If the SYN is in the window it is an error: send
a reset"). -/
def synMid : Rx :=
  { t := 23, bytes := wire rp lp 5010 0 2 65535 [] [],
    arrival := { segment := segOf (wire rp lp 5010 0 2 65535 [] []) [] },
    d := { rcvNxt := 5007, rcvWnd := 65535, inWindow := true, tsVal := none, invalidate := false,
           verdict := .accept, action := .rstClose, ceHonored := false } }

open TcpProtoSpec.Satisfiable in
/-- The log up to that SYN. -/
def owesReset : List Event := conn.take 6 ++ [.received synMid]

open TcpProtoSpec.Satisfiable TcpProtoSpec.Decide in
/-- That log is correct, has not ended, and owes the closing reset: the
premise of `reset_never_stuck` holds. -/
theorem owesReset_valid :
    ValidTrace exWireCfgOf 0 exNet 0 agreed owesReset ∧ ended owesReset = false ∧
      awaitingRstClose owesReset = true := by
  have hev : EventOk exNet exWireConfig agreed (conn.take 6, .received synMid) := by
    event_rules []
  have hpre : withPrefix owesReset =
      [([], .sent openSyn), ([.sent openSyn], .received peerSynAck), (conn.take 2, .sent hello),
       (conn.take 3, .received helloAcked), (conn.take 4, .received world), (conn.take 5, .sent worldAck),
       (conn.take 6, .received synMid)] := rfl
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  unfold ValidTrace
  rw [exWireCfgOf_zero]
  refine ⟨by unfold ConnectionPortsOk; decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide +kernel, ?_, fun _ => ⟨isnClockOk_exact _, exWireKeyed⟩, ?_, ?_, ?_⟩
  · intro h
    exact absurd h (by decide +kernel)
  · apply ackDeadlinesOk_of_acked
    decide +kernel
  · apply ackCountOk_of_bounded
    decide +kernel
  · rw [hpre]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ev0, ev1, ev2, ev3, ev4, ev5, hev⟩

open TcpProtoSpec.Satisfiable in
/-- And the reset goes out: the log with it is correct and the connection is
over. -/
theorem owesReset_reset :
    ∃ r, r ∈ rxs owesReset ∧ r.d.action = .rstClose ∧
      ValidTrace exWireCfgOf 0 exNet 0 agreed
        (owesReset ++ [.sent (resetTx exNet r.seg (lastTime owesReset))]) ∧
      ended (owesReset ++ [.sent (resetTx exNet r.seg (lastTime owesReset))]) = true :=
  reset_never_stuck owesReset_valid.1 owesReset_valid.2.1 owesReset_valid.2.2

end TcpProtoSpec.ResetProgress
