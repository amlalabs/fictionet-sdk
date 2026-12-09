import TcpProtoSpec.Endpoint
import RfcFormTcpHost
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Handshake.Reclaim.EndpointTraceUntimedAndNoPendingSnocReclaimOrAbort

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersSendEndpoint

/-! # Phase 4 pure-RFC `EndpointTraceUntimed` snoc for `.sent x m` (`TcpLayerTopTimersSendEndpoint`)

Proves `endpointTraceUntimed_and_noPending_snoc_sent`: appending a non-RST
transmitted segment `Entry.sent x m` preserves all 44 conjuncts of
`EndpointTraceUntimed` and all 12 conjuncts of `NoPendingEndpointObligations`,
discharging all non-`.sent` conjuncts automatically and isolating the exact
per-segment obligations in `SentEndpointObl`.
-/

/-! ## 1. Snoc helpers -/

theorem reactionEnd_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.sent x m]) j = reactionEnd tr j :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr (.sent x m) j hj rfl

theorem rtoAtReaction_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.sent x m]) j = rtoAtReaction p a tr j :=
  TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction p a tr (.sent x m) rfl hj

theorem reactionEnd_le_length_local {M : Type} (tr : List (Entry M)) {j : Nat}
    (hj : j < tr.length) : reactionEnd tr j ≤ tr.length :=
  TcpLayerTopDataRfc.reactionEnd_le_length tr j hj

theorem maxSmssInRange_snoc_lt_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi :=
  TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi

theorem range_filter_snoc_false (n : Nat) (p : Nat → Bool) (h : p n = false) :
    (List.range (n + 1)).filter p = (List.range n).filter p := by
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, h]
  simp

private theorem prefixes_snoc_local {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  have aux : ∀ acc ys, prefixesAux acc (ys ++ [e]) = prefixesAux acc ys ++ [(acc ++ ys, e)] := by
    intro acc ys; induction ys generalizing acc with
    | nil => simp [prefixesAux]
    | cons y ys ih =>
      simp only [List.cons_append, prefixesAux, List.cons_append]
      rw [ih (acc ++ [y])]; simp [List.append_assoc]
  simpa [prefixes] using aux [] xs

theorem forall_prefixes_snoc {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_local, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

theorem lt_of_getElem?_snoc_ne {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

theorem no_closed_abort_of_not_ended {M : Type} {tr : List (Entry M)}
    (hnot : ended (proj tr) = false) (i t : Nat) :
    tr[i]? ≠ some (.wire (.closed t .abort)) := by
  intro hget
  have hmem : Entry.wire (.closed t .abort) ∈ tr := List.mem_of_getElem? hget
  have hmem_p : Event.closed t .abort ∈ proj tr := by
    unfold proj; exact List.mem_filterMap.mpr ⟨.wire (.closed t .abort), hmem, rfl⟩
  have hwp : ∃ pre, (pre, Event.closed t .abort) ∈ withPrefix (proj tr) := by
    have aux : ∀ acc xs, Event.closed t .abort ∈ xs →
        ∃ pre, (pre, Event.closed t .abort) ∈ withPrefixAux acc xs := by
      intro acc xs hm; induction xs generalizing acc with
      | nil => cases hm
      | cons y ys ih =>
        simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'
        · exact ⟨acc, by simp [withPrefixAux]⟩
        · obtain ⟨pre, hp⟩ := ih (acc ++ [y]) hm'; exact ⟨pre, by simp [withPrefixAux, hp]⟩
    exact aux [] (proj tr) hmem_p
  obtain ⟨pre, hp⟩ := hwp
  have hend : ended (proj tr) = true := by
    unfold ended; exact List.any_eq_true.mpr ⟨(pre, Event.closed t .abort), hp, rfl⟩
  rw [hnot] at hend; cases hend

theorem entryTimesOk_snoc_sent {M : Type} {tr : List (Entry M)} {x : Tx} {m : SendMore}
    (ordered : EntryTimesOk tr) (before : ∀ e ∈ tr, e.time ≤ x.t) :
    EntryTimesOk (tr ++ [.sent x m]) := by
  intro i j hij u v hu hv
  have hjlt : j < tr.length + 1 := by simpa using (List.getElem?_eq_some_iff.mp hv).1
  by_cases hjeq : j = tr.length
  · subst j
    have hv' : v = Entry.sent x m := Option.some.inj (by simpa using hv.symm)
    subst v
    rw [List.getElem?_append_left (by omega)] at hu
    exact before u (List.mem_of_getElem? hu)
  · rw [List.getElem?_append_left (by omega)] at hu hv
    exact ordered i j hij u v hu hv

/-! ## 2. Per-segment obligations for `Entry.sent x m` -/

/-- Timing of a retransmission at the next send. -/
def RetxTimingAtSend {M : Type} (rto : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) : Prop :=
  let q := proj tr
  fastRetransmit a tr x = false →
  ∀ y, retransmits a q x.seg y = true →
    ((lossEpisode a tr).1.isSome = true ∧
      ((episodeRetransmitted a tr y = false ∧
        (sackIsLost a tr y = true ∨
         (x.seg.firstDataSeq = (sndState a q).una ∧
           (3 ≤ dupAcks a tr ∨
            ∃ k t z, k < tr.length ∧ tr[k]? = some (.lossDetected t z) ∧
              (lossEpisode a (tr.take k)).1.isNone = true ∧
              (∀ j, k < j → j ≤ tr.length → (lossEpisode a (tr.take j)).1.isSome = true) ∧
              sackIsLost a (tr.take k) (sndState a q).una = true ∧
              (sndState a (proj (tr.take k))).una = (sndState a q).una)))) ∨
       (x.seg.firstDataSeq = (sndState a q).una ∧
         ∃ j r m', j < tr.length ∧ tr[j]? = some (.received r m') ∧
           (lossEpisode a (tr.take j)).1.isSome = true ∧
           acksNew a (proj (tr.take j)) r = true ∧
           (sndState a (proj (tr.take (j + 1)))).una = (sndState a q).una ∧
           ∀ i s n, j < i → i < tr.length → tr[i]? = some (.sent s n) →
             retransmits a (proj (tr.take i)) s.seg y = false))) ∨
    (∃ t0 r0, lastSend rto a tr y = some (t0, r0) ∧ (t0 : Rat) + r0 ≤ x.t ∧
      (isProbe a q x.seg = false →
        ∃ k e, k < tr.length ∧ tr[k]? = some e ∧ t0 ≤ e.time ∧
          (match e with | .timerExpired _ => True | _ => False) ∧
          ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
            occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)) ∨
    (∃ j t n, tr[j]? = some (.wire (.pathMtuReduced t n)) ∧
      inResponse tr j tr.length = true ∧
      ∃ s, lastTxOf a tr y = some s ∧ n < s.bytes.length + s.loc.ipOptionSize) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ (ourSyns q).any (·.isSynAck) = false) ∨
    (x.seg.isSynAck = true ∧ (sndState a q).iss = some y ∧ Reply.synAck ∈ owedReplies a q) ∨
    (∃ k t, k < tr.length ∧ tr[k]? = some (.timerExpired t) ∧
      earliestOutstanding a (proj (tr.take k)) ≠ none ∧
      outstanding (sndState a (proj (tr.take k))) y = true ∧
      ∀ j, k < j → j < tr.length → ∀ s m', tr[j]? = some (.sent s m') →
        occupies s.seg y = false ∨ streamSend a (proj (tr.take j)) s.seg = false)

/-- Exact `.sent`-specific obligations at the new last entry `(tr, Entry.sent x m)`. -/
structure SentEndpointObl {M : Type} (net : Network) (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) (reopened : Bool) : Prop where
  retxTim_new : RetxTimingAtSend cfg.rto a tr x
  timResend_new :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      let nxt₀ := (sndState a (proj (tr.take i))).nxt
      (rxs (proj (tr.take i))).any (fun r => !r.seg.sackValues.isEmpty) = true →
      (∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
        r.d.action = .process → r.seg.sackValues = []) →
      lt32 (sndState a (proj tr)).una nxt₀ = true →
      x.seg.data ≠ [] →
      retransmits a (proj tr) x.seg x.seg.firstDataSeq = true →
      ∀ z, inRange32 (sndState a (proj tr)).una
          (x.seg.firstDataSeq - (sndState a (proj tr)).una).toNat z = true →
        ∃ k y n, i < k ∧ k < tr.length ∧ tr[k]? = some (.sent y n) ∧
          streamSend a (proj (tr.take k)) y.seg = true ∧ occupies y.seg z = true
  r1_ok : R1Ok cfg a (tr ++ [Entry.sent x m])
  r2_new :
    streamSend a (proj tr) x.seg = true →
    ∀ y, occupies x.seg y = true →
      outstanding (sndState a (proj tr)) y = true →
      ¬ (x.seg.isSynAck = true ∧ (sndState a (proj tr)).iss = some y ∧
        (ourSyns (proj tr)).any (·.isSynAck) = false) →
      ∀ r2, (thresholds cfg a tr y).2 = some r2 →
        (match r2 with
         | .count n => (effectiveTransmissions a tr y).1 < n
         | .elapsed _ | .timeouts _ | .timeoutsAndElapsed _ _ | .both _ _ => reached a tr y x.t r2 = false) ∨
        probesAnswered a (proj tr) = true
  retry_ack_threshold : RetryAckThresholdOk cfg a tr x
  keepAlive_new :
    let p := proj tr
    keepAliveForm (sndState a p) x.seg = true →
      (keepAliveNow cfg tr).1 = true ∧
      (∀ r, ((rxs p).filter (fun r => r.d.action == .process)).getLast? = some r →
        r.t + (keepAliveNow cfg tr).2 ≤ x.t) ∧
      ∀ tk, lastKeepAliveTime a p = some tk →
        (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (x.t : Rat)
  congRec_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true →
      (congestionNow (tr.take i)).isSome = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
      streamSend a (proj tr) x.seg = true → x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) ∧
        c.cwnd ≤ c.smss ∧
        (resentByTimer a (tr.take i) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss)
  congRec_new_ack :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') →
      acksNew a (proj (tr.take i)) r = true →
      inRecovery a (tr.take i) = true →
      (lossEpisode a (tr.take i)).1.isNone = true →
      ∀ pc, congestionNow (tr.take i) = some pc →
      streamSend a (proj tr) x.seg = true → x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ pc.ssthresh
  congRec_new_pmtu :
    ∀ i t limit, i < tr.length → tr[i]? = some (.wire (.pathMtuReduced t limit)) →
      ∀ pc, congestionNow (tr.take i) = some pc →
      smssCap lcfg net a (tr.take (i + 1)) < pc.smss →
      streamSend a (proj tr) x.seg = true → x.seg.data ≠ [] →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c)
  cwndBnd_new :
    let p := proj tr
    streamSend a p x.seg = true → x.seg.data ≠ [] → established a p = true →
    ∃ c, congestionNow tr = some c ∧ x.seg.data.length ≤ c.smss ∧
      (firstDataAcked a p = false → recoveryEntered a tr = false → 0 < newOctets a p x.seg →
        limitedTransmitSend a tr x.seg = false →
        let iwSegs := if synLost p then 1 else initialWindowSegments c.smss
        (((prefixes tr).filter fun q => match q.2 with
          | .sent t _ => established a (proj q.1) && streamSend a (proj q.1) t.seg &&
              0 < newOctets a (proj q.1) t.seg && !limitedTransmitSend a q.1 t.seg
          | _ => false).length) < iwSegs) ∧
      ∀ i < x.seg.data.length, CwndOctetOk a tr x.seg c i
  eceTim_new :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow a (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      0 < newOctets a (proj tr) x.seg →
      ∃ k t, i < k ∧ k < tr.length ∧ (tr[k]?.bind Entry.ecnHoldExpiry?) = some t ∧
        (r.t : Rat) + rtoAtReaction cfg.rto a tr i ≤ (t : Rat)
  ecnResp_new :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
      reducedThisWindow a (tr.take i) = false →
      streamSend a (proj tr) x.seg = true → x.seg.data ≠ [] →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss
  cwndRed_new_cong :
    ∀ i t c pc, i < tr.length → tr[i]? = some (.congestion t c) →
      congestionNow (tr.take i) = some pc → (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) →
      isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_tim :
    ∀ i t, i < tr.length → tr[i]? = some (.timerExpired t) →
      established a (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      earliestOutstanding a (proj (tr.take i)) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj (tr.take i)) = false →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  cwndRed_new_ece :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      congestionNow (tr.take i) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
      x.seg.header.flags.syn = false → newData a (proj tr) x.seg = true →
      isProbe a (proj tr) x.seg = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t'))
  sendUrg_new :
    let p := proj tr
    let st := sndState a p
    x.seg.header.flags.rst = false → x.seg.header.flags.syn = false →
    keepAliveForm st x.seg = false →
    ∀ iss, st.iss = some iss →
      match urgentEndOffset tr with
      | none => x.loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset a p x.seg.header.seq
        if ackedStreamOffset a p < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then x.loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, x.loc.sndUp = some up ∧
              lt32 x.seg.header.seq up = true ∧ 65536 ≤ (up - x.seg.header.seq).toNat
        else x.loc.sndUp = none
  winUpd_new :
    let p := proj tr
    bareAck a p x.seg = true → windowUpdate a p x.seg = true →
    (ackAllowance a p).1 = 0 →
    ∀ j t n, j < tr.length → tr[j]? = some (.sent t n) →
      t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
      t.seg.header.flags.rst = false →
      (∀ k, j < k → k < tr.length → ∀ y o, tr[k]? = some (.sent y o) →
        !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
      (receivedStream (tr.take j)).length < (receivedStream tr).length
  open_local_addr : m.localAddress = net.localAddress
  open_source_sel :
    ∀ i t b r, i < tr.length → tr[i]? = some (.user t (.openActive none b r)) →
      b = false → net.remoteInvalid = false →
      x.seg.header.flags.syn = true →
      (∀ k, i < k → k < tr.length → ∀ y n, tr[k]? = some (.sent y n) → y.seg.header.flags.syn = false) →
      ∃ k s addr, i < k ∧ k < tr.length ∧ tr[k]? = some (.sourceSelected s addr) ∧ m.localAddress = addr
  open_refused :
    ∀ i t l b r e, i < tr.length → tr[i]? = some (.refused t (.openActive l b r) e) →
      (b = true ∨ net.remoteInvalid = true) →
      x.seg.isInitialSyn = true →
      ∃ k t' l' b' r', k < tr.length ∧ tr[k]? = some (.user t' (.openActive l' b' r'))
  push_new :
    cfg.pushFlags = false →
    0 < newOctets a (proj tr) x.seg →
    queued a (tr ++ [Entry.sent x m]) = 0 →
    x.seg.header.flags.psh = true
  ipFields_new :
    m.ttl = ttlNow cfg tr ∧
    match userRoute tr with
    | some r => m.sourceRoute = some r
    | none =>
      openedPassively tr = true → returnRoutes tr ≠ [] →
        ∃ r ∈ returnRoutes tr, m.sourceRoute = some r
  recovery_round_ok : RecoveryRoundOk a (tr ++ [Entry.sent x m]) cfg.rto
  lossRec7_ok :
    ∀ i s n ep r, (tr ++ [Entry.sent x m])[i]? = some (.sent s n) →
      streamSend a (proj ((tr ++ [Entry.sent x m]).take i)) s.seg = true →
      (lossEpisode a ((tr ++ [Entry.sent x m]).take i)).1 = some ep →
      minRttSample ((tr ++ [Entry.sent x m]).take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount a (tr ++ [Entry.sent x m]) i s.t r ≤ max (ep.segments / 2) 1
  locAddr_new :
    (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) → m.localAddress = n.localAddress) ∧
    (∀ i y n, i < tr.length → tr[i]? = some (.received y n) → m.localAddress = n.localAddress)
  sendData_new :
    let p := proj tr
    streamSend a p x.seg = true →
    ∀ i < x.seg.data.length, sentBefore a p (x.seg.firstDataSeq + UInt32.ofNat i) = false →
      (sendStream tr)[sentNew a tr + newIndex a p x.seg i]? = some (x.seg.data.getD i 0)
  isn_new : reopened = false → IsnFormulaOk net lcfg a (proj tr) x
  finAfter_new :
    x.seg.header.flags.fin = true → x.seg.header.flags.rst = false →
    tr.any Entry.closeCall = true ∧
    sentNew a tr + newOctets a (proj tr) x.seg = written tr

/-- The canonical send entry adds exactly one new-segment count when its
actual payload extends the sent stream in an established connection. -/
theorem initial_count_snoc_new_text {M : Type} (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (live : established a (proj tr) = true)
    (stream : streamSend a (proj tr) x.seg = true)
    (fresh : 0 < newOctets a (proj tr) x.seg) :
    let count := fun p : List Event =>
      ((withPrefix p).filter fun q => match q.2 with
        | .sent t => established a q.1 && streamSend a q.1 t.seg && 0 < newOctets a q.1 t.seg
        | _ => false).length
    count (proj (tr ++ [Entry.sent x m])) = count (proj tr) + 1 := by
  dsimp only
  have projected : proj (tr ++ [Entry.sent x m]) = proj tr ++ [.sent x] := by
    simp only [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      Entry.event?, List.cons_append, List.nil_append]
  rw [projected, withPrefix_snoc, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil, live, stream, Bool.true_and,
    decide_eq_true fresh, ↓reduceIte, List.length_cons, List.length_nil]

#print axioms initial_count_snoc_new_text

/-- The obligations of a send on a record that is not a hand-off recipient's also hold when
the ISN formula is asked only of a record that is neither reopened nor handed off. -/
theorem SentEndpointObl.handed {M : Type} {net : Network} {lcfg : LocalConfig}
    {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry M)} {x : Tx} {m : SendMore}
    {reopened : Bool} (h : SentEndpointObl net lcfg cfg a tr x m reopened) (handedOff : Bool) :
    SentEndpointObl net lcfg cfg a tr x m (handedOff || reopened) :=
  { h with isn_new := fun both => h.isn_new (Bool.or_eq_false_iff.mp both).2 }

end TcpLayerTopTimersSendEndpoint
