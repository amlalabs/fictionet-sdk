import TcpLayer.Lemmas.Handshake.EstRxTrace
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Data.Rfc
/-! # Phase 1 (`Handshake`), SYN-SENT arrival: what a dropped segment leaves unchanged

Pure `rfc/tcp` facts for one `.received x` whose action is not `.process`
(RFC 9293 §3.10.7.3: the SYN-SENT checks that drop the segment). Appending it
to a connection log changes none of the derived values a SYN-SENT row is
matched against: the send variables, the peer SYN, the phase, the FIN and
state flags, the settings in force, the ECN and urgent observers, the
keep-alive and probe counters, the retransmission bookkeeping, and the bytes
sent. Each lemma unfolds only the definition it is about.
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakePreEstRxTrace
open TcpLayerTopHandshakeUserTrace (prefixes_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentDropSpec

theorem ourFinSeq_snoc_rx (x : Rx) (p : List Event) :
    ourFinSeq (p ++ [.received x]) = ourFinSeq p := by
  unfold ourFinSeq; rw [txs_snoc_rx]

theorem activeClose_snoc_rx (x : Rx) (a : Agreed) (p : List Event) :
    activeClose a (p ++ [.received x]) = activeClose a p := by
  unfold activeClose
  rw [Progress.withPrefix_append, List.find?_append]
  cases (withPrefix p).find? (fun pe => match pe.2 with
    | .closeRequested _ => true
    | .sent t => t.seg.header.flags.fin && !t.seg.header.flags.rst | _ => false) <;> simp

theorem any_drop_snoc {α : Type} (P : α → Bool) (b : α) (hb : P b = false) :
    ∀ (A : List α) (n : Nat), (List.drop n (A ++ [b])).any P = (List.drop n A).any P
  | [], 0 => by simp [hb]
  | [], _ + 1 => by simp
  | _ :: _, 0 => by simp [List.any_append, hb]
  | _ :: A, n + 1 => by
    simp only [List.cons_append, List.drop_succ_cons]
    exact any_drop_snoc P b hb A n

section
variable {x : Rx} (hne : x.d.action ≠ .process)
include hne

theorem beq_process_false : (x.d.action == .process) = false := beq_false_of_ne hne

theorem taken_false : x.taken = false := by
  unfold Rx.taken; simp [beq_process_false hne]

theorem sndStep_np (a : Agreed) (st : SndState) (p : List Event) :
    sndStep a st (p, .received x) = st := by
  simp [sndStep, beq_process_false hne]

theorem sndState_snoc_np (a : Agreed) (p : List Event) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact sndStep_np hne a _ p

theorem peerSyn_snoc_np (p : List Event) :
    peerSyn (p ++ [.received x]) = peerSyn p := by
  unfold peerSyn
  rw [rxs_snoc_rx, List.find?_append]
  cases h : (rxs p).find? (fun r => r.seg.isSyn && (r.d.action == .process)) with
  | some _ => rfl
  | none => simp [beq_process_false hne]

theorem established_snoc_np (a : Agreed) (p : List Event) :
    established a (p ++ [.received x]) = established a p := by
  unfold established
  rw [peerSyn_snoc_np hne, sndState_snoc_np hne]

theorem phase_snoc_np (a : Agreed) (p : List Event) :
    phase a (p ++ [.received x]) = phase a p := by
  unfold phase
  rw [established_snoc_np hne, peerSyn_snoc_np hne, ourFinSeq_snoc_rx, ourSyns_snoc_rx]

theorem receiveState_snoc_np (a : Agreed) (p : List Event) :
    receiveState a (p ++ [.received x]) = (receiveState a p).map fun q =>
      { q with queued := x.d.queued,
               fin := q.fin.filter (fun f => q.finDone || x.d.queued.contains f) } := by
  unfold receiveState
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [receiveStep, receiveArrival, taken_false hne, Bool.not_false, ↓reduceIte]

theorem peerFinSeq_snoc_np (a : Agreed) (p : List Event) :
    peerFinSeq a (p ++ [.received x]) = peerFinSeq a p := by
  unfold peerFinSeq
  rw [receiveState_snoc_np hne]
  cases receiveState a p with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some]
    cases hfd : q.finDone <;> cases hq : q.fin <;> simp [hfd, hq, Option.filter]

theorem state_flags_snoc_np (a : Agreed) (p : List Event) :
    timeWait a (p ++ [.received x]) = timeWait a p ∧
    closing a (p ++ [.received x]) = closing a p ∧
    lastAck a (p ++ [.received x]) = lastAck a p ∧
    ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
  have hofa : ourFinAcked a (p ++ [.received x]) = ourFinAcked a p := by
    unfold ourFinAcked; rw [ourFinSeq_snoc_rx, sndState_snoc_np hne]
  have hac := activeClose_snoc_rx x a p
  have hpf := peerFinSeq_snoc_np hne a p
  refine ⟨?_, ?_, ?_, hofa⟩
  · unfold timeWait; rw [hac, hofa, hpf]
  · unfold closing; rw [hac, hpf, hofa]
  · unfold lastAck; rw [hac, ourFinSeq_snoc_rx, hpf]

theorem crossingSyns_snoc_np (p : List Event) :
    crossingSyns (p ++ [.received x]) = crossingSyns p := by
  unfold crossingSyns
  rw [ourSyns_snoc_rx, rxs_snoc_rx, List.any_append]
  simp [beq_process_false hne]

theorem rxs_process_filter_snoc_np (p : List Event) (f : Rx → Bool) :
    (rxs (p ++ [.received x])).filter (fun r => r.d.action == .process && f r) =
      (rxs p).filter (fun r => r.d.action == .process && f r) := by
  rw [rxs_snoc_rx, List.filter_append]
  simp [beq_process_false hne]

theorem sentBefore_snoc_np (a : Agreed) (p : List Event) (y : UInt32) :
    sentBefore a (p ++ [.received x]) y = sentBefore a p y := by
  unfold sentBefore sentOctets
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [sndState_snoc_np hne a p, lt32_self_false, Bool.false_eq_true, ↓reduceIte]

theorem ackedStreamOffset_snoc_np (a : Agreed) (p : List Event) :
    ackedStreamOffset a (p ++ [.received x]) = ackedStreamOffset a p := by
  unfold ackedStreamOffset
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [sndStep_np hne a _ p, lt32_self_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem keepAlivesUnanswered_snoc_np (a : Agreed) (p : List Event) :
    keepAlivesUnanswered a (p ++ [.received x]) = keepAlivesUnanswered a p := by
  unfold keepAlivesUnanswered
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [beq_process_false hne]

theorem lastKeepAliveTime_snoc_np (a : Agreed) (p : List Event) :
    lastKeepAliveTime a (p ++ [.received x]) = lastKeepAliveTime a p := by
  unfold lastKeepAliveTime
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [beq_process_false hne]

theorem peerAckWindow_snoc_np (a : Agreed) (p : List Event) :
    peerAckWindow a (p ++ [.received x]) = peerAckWindow a p := by
  unfold peerAckWindow; rw [sndState_snoc_np hne]

theorem probesAnswered_snoc_np (a : Agreed) (p : List Event) :
    probesAnswered a (p ++ [.received x]) = probesAnswered a p := by
  unfold probesAnswered adoptedZero effectiveWindow
  rw [sndState_snoc_np hne, Progress.withPrefix_append, List.filter_append]
  simp only [List.filter_cons, List.filter_nil, Bool.false_eq_true, ↓reduceIte, List.append_nil]
  congr 1
  split
  · rfl
  · exact any_drop_snoc _ _ (by simp [beq_process_false hne]) _ _

end

theorem eceOn_snoc_rx {x : Rx} (hce : x.d.ceHonored = false) (hne : x.d.action ≠ .process)
    (p : List Event) :
    eceOn (p ++ [.received x]) = eceOn p := by
  unfold eceOn
  rw [rxs_snoc_rx, List.foldl_append]
  simp [hce, hne, beq_process_false hne]

theorem urgentEndOffset_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    urgentEndOffset (tr ++ [.received x m]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem lastSend_snoc_rx {M : Type} (p : RtoProfile) (a : Agreed) (tr : List (Entry M))
    (x : Rx) (m : RecvMore) (y : UInt32) (hno : synRtoReinit p a tr (.received x m) = false) :
    lastSend p a (tr ++ [.received x m]) y = lastSend p a tr y := by
  unfold lastSend
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hno]
  all_goals rfl

/-- `crossingSynAck` needs a processed initial SYN; before the peer's SYN there is none. -/
theorem crossingSynAck_false_of_peerSyn_none {p : List Event} (hps : peerSyn p = none) (x : Rx) :
    crossingSynAck p x = false := by
  unfold peerSyn at hps
  have hnone : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none] at hps ⊢
    intro r hr hsyn
    apply hps r hr
    simp only [Segment.isInitialSyn, Bool.and_eq_true] at hsyn
    simp [Segment.isSyn, hsyn.1.1, hsyn.2]
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  rw [hnone]
  split <;> simp_all

theorem peerSyns_snoc_np {x : Rx} (hne : x.d.action ≠ .process) {p : List Event}
    (hnc : crossingSynAck p x = false) :
    peerSyns (p ++ [.received x]) = peerSyns p := by
  unfold peerSyns
  rw [rxs_snoc_rx, Progress.withPrefix_append, List.find?_append, List.findSome?_append]
  simp only [List.find?_cons, List.find?_nil, List.findSome?_cons, List.findSome?_nil,
    beq_process_false hne, hnc, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Option.or_none]

/-! ## Entry-level observers of a dropped segment -/

section
variable {M : Type} {x : Rx} (hact : x.d.action = .dropSilent)
include hact

theorem ne_process_of_drop : x.d.action ≠ .process := by rw [hact]; decide

theorem ends_false_of_drop :
    (x.d.action == .reset || x.d.action == .toListen || x.d.action == .reopen) = false := by
  rw [hact]; rfl

theorem listening_snoc_drop (tr : List (Entry M)) (m : RecvMore) :
    listening (tr ++ [.received x m]) = listening tr := by
  unfold listening
  rw [lastCall_snoc_rx, proj_snoc_rx, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false,
    peerSyn_snoc_np (ne_process_of_drop hact), ourSyns_snoc_rx]

theorem connectionLive_snoc_drop (a : Agreed) (tr : List (Entry M)) (re : Bool) (m : RecvMore) :
    connectionLive a (tr ++ [.received x m]) re = connectionLive a tr re := by
  unfold connectionLive
  rw [proj_snoc_rx, ended_snoc_rx, ends_false_of_drop hact, Bool.or_false,
    phase_snoc_np (ne_process_of_drop hact), List.any_append]
  simp [Entry.openCall]

theorem stalledSince_snoc_drop (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    stalledSince a (tr ++ [.received x m]) y = stalledSince a tr y := by
  have hne := ne_process_of_drop hact
  unfold stalledSince
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

theorem probeTransmissions_snoc_drop (a : Agreed) (tr : List (Entry M)) (m : RecvMore) (y : UInt32)
    (hout : outstanding (sndState a (proj tr)) y = true) :
    probeTransmissions a (tr ++ [.received x m]) y = probeTransmissions a tr y := by
  have hne := ne_process_of_drop hact
  unfold probeTransmissions
  simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, proj_snoc_rx,
    sndState_snoc_np hne, hout, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    beq_process_false hne, Bool.and_false, Bool.false_and, Bool.or_false]

end

theorem listens_snoc_rx {M : Type} (l : List (Ev M)) (x : Rx) (m : RecvMore) :
    listens (l ++ [.entry (.received x m)]) = listens l := by
  unfold listens; rw [TcpLayerTopDataRfc.entries_snoc_entry, lastCall_snoc_rx]

theorem settings_snoc_rx {M : Type} (cfg : EndpointConfig) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) :
    nagleOn cfg (tr ++ [.received x m]) = nagleOn cfg tr ∧
    cubicOn (tr ++ [.received x m]) = cubicOn tr ∧
    r2Now cfg (tr ++ [.received x m]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [.received x m]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [.received x m]) = keepAliveNow cfg tr ∧
    reportsOn cfg (tr ++ [.received x m]) = reportsOn cfg tr ∧
    diffservNow cfg (tr ++ [.received x m]) = diffservNow cfg tr ∧
    ttlNow cfg (tr ++ [.received x m]) = ttlNow cfg tr ∧
    openedPassively (tr ++ [.received x m]) = openedPassively tr := by
  have readSettings (defaults : Settings) :
      Settings.read defaults (tr ++ [.received x m]) = Settings.read defaults tr :=
    TcpLayerTopHandshakeTickTrace.settings_read_snoc_nonUser defaults tr
      (.received x m) (fun _ _ h => nomatch h)
  simp [nagleOn, cubicOn, r2Now, userTimeoutNow, keepAliveNow, reportsOn, diffservNow,
    ttlNow, settingsNow, readSettings, openedPassively, lastCall_snoc_rx]

theorem ecn_snoc_np {x : Rx} (hne : x.d.action ≠ .process) {p : List Event}
    (hnc : crossingSynAck p x = false) (a : Agreed) :
    ectEver (p ++ [.received x]) = ectEver p ∧
    ecnMayMark (p ++ [.received x]) = ecnMayMark p ∧
    ecnRequired (p ++ [.received x]) = ecnRequired p ∧
    cwrPending a (p ++ [.received x]) = cwrPending a p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ectEver; rw [txs_snoc_rx]
  · unfold ecnMayMark; rw [txs_snoc_rx, peerSyns_snoc_np hne hnc]
  · unfold ecnRequired; rw [txs_snoc_rx, peerSyns_snoc_np hne hnc]
  · unfold cwrPending
    simp only [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem reducedThisWindow_snoc_np {M : Type} {x : Rx} (hne : x.d.action ≠ .process) (a : Agreed)
    (tr : List (Entry M)) (m : RecvMore) :
    reducedThisWindow a (tr ++ [.received x m]) = reducedThisWindow a tr := by
  unfold reducedThisWindow
  have hlo : lastReductionOffset a (tr ++ [.received x m]) = lastReductionOffset a tr := by
    unfold lastReductionOffset
    simp only [prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hlo, proj_snoc_rx, ackedStreamOffset_snoc_np hne, sentNew_snoc_rx]

end TcpLayerTopHandshakeSynSentDropSpec
