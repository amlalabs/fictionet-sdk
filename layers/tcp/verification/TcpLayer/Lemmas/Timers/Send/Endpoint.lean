import TcpLayer.Lemmas.AckStay
import TcpProtoSpec.Endpoint
import TcpLayer.Lemmas.Data.Rfc
import TcpLayer.Lemmas.Handshake.Reclaim
import TcpLayer.Lemmas.Timers.UserTimeout
import TcpLayer.Lemmas.Timers.Send.Rfc
/-! # Phase 4 pure-RFC `EndpointTraceUntimed` snoc for `.sent x m` (`TcpLayerTopTimersSendEndpoint`)

Proves `endpointTraceUntimed_and_noPending_snoc_sent`: appending a non-RST
transmitted segment `Entry.sent x m` preserves all 44 conjuncts of
`EndpointTraceUntimed` and all 12 conjuncts of `NoPendingEndpointObligations`,
discharging all non-`.sent` conjuncts automatically and isolating the exact
per-segment obligations in `SentEndpointObl`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeReclaim (withPrefix_snoc)
open TcpLayerTopTimersUserTimeout (inResponse_append_of_lt)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersSendEndpoint

/-! ## 1. Snoc helpers -/

private theorem reactionEnd_snoc_sent {M : Type} (tr : List (Entry M)) (x : Tx) (m : SendMore)
    {j : Nat} (hj : j < tr.length) :
    reactionEnd (tr ++ [Entry.sent x m]) j = reactionEnd tr j :=
  TcpLayerTopDataRfc.reactionEnd_snoc_nonReaction tr (.sent x m) j hj rfl

private theorem rtoAtReaction_snoc_sent {M : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry M)) (x : Tx) (m : SendMore) {j : Nat} (hj : j < tr.length) :
    rtoAtReaction p a (tr ++ [Entry.sent x m]) j = rtoAtReaction p a tr j :=
  TcpLayerTopHandshakeReclaim.rtoAtReaction_snoc_nonReaction p a tr (.sent x m) rfl hj

private theorem reactionEnd_le_length_local {M : Type} (tr : List (Entry M)) {j : Nat}
    (hj : j < tr.length) : reactionEnd tr j ≤ tr.length :=
  TcpLayerTopDataRfc.reactionEnd_le_length tr j hj

private theorem maxSmssInRange_snoc_lt_local {M : Type} (tr : List (Entry M)) (e : Entry M)
    {lo hi : Nat} (hhi : hi < tr.length) :
    maxSmssInRange (tr ++ [e]) lo hi = maxSmssInRange tr lo hi :=
  TcpLayerTopHandshakeReclaim.maxSmssInRange_snoc_lt tr e hhi

private theorem range_filter_snoc_false (n : Nat) (p : Nat → Bool) (h : p n = false) :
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

private theorem forall_prefixes_snoc {M : Type} {P : List (Entry M) × Entry M → Prop}
    {tr : List (Entry M)} {e : Entry M}
    (h1 : ∀ pe ∈ prefixes tr, P pe) (h2 : P (tr, e)) :
    ∀ pe ∈ prefixes (tr ++ [e]), P pe := by
  intro pe hpe
  rw [prefixes_snoc_local, List.mem_append, List.mem_singleton] at hpe
  rcases hpe with h | rfl
  · exact h1 pe h
  · exact h2

private theorem lt_of_getElem?_snoc_ne {α : Type} {xs : List α} {e a : α} {k : Nat}
    (h : (xs ++ [e])[k]? = some a) (hne : e ≠ a) : k < xs.length := by
  have hlen : k < xs.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp h).1; simpa using this
  by_contra hge
  have hkeq : k = xs.length := by omega
  subst hkeq; simp at h; exact hne h

private theorem no_closed_abort_of_not_ended {M : Type} {tr : List (Entry M)}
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

/-! ## 3. Main preservation theorem -/

/-- Preservation of `EndpointTraceUntimed` and `NoPendingEndpointObligations` when
appending an `Entry.sent x m` (either non-RST, or an owed-reply RST) to a live
(`ended = false`, `abortCall = false`) trace. -/
theorem endpointTraceUntimed_and_noPending_snoc_sent
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Tx) (m : SendMore)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (ht : ∀ y ∈ tr, y.time ≤ x.t)
    (hrst_owed : x.seg.header.flags.rst = true → owedReplies a (proj tr) ≠ [])
    (hne : ended (proj tr) = false)
    (hno_abort : tr.any Entry.abortCall = false)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [Entry.sent x m])))
    (hobl : SentEndpointObl net (cfgOf secret) cfg a tr x m reopened)
    (timestamp : x.seg.isSynAck = true → !(ourSyns (proj tr)).any (·.isInitialSyn) = true →
      ∀ syn, peerInitialSyn (proj tr) = some syn →
        (!x.seg.tsValues.isEmpty) =
          (match (txs (proj tr)).find? (fun tx => tx.seg.isSynAck) with
          | some first => !first.seg.tsValues.isEmpty
          | none => passiveSynOffer a tr reopened && !syn.tsValues.isEmpty))
    (hopened : x.seg.isInitialSyn = true → openedActively tr = true) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [Entry.sent x m]) reopened ∧
    NoPendingEndpointObligations cfg a (tr ++ [Entry.sent x m]) reopened := by
  let e : Entry M := Entry.sent x m
  let tr' : List (Entry M) := tr ++ [e]
  have hne_recv : ∀ y n, e ≠ .received y n := fun _ _ h => by simp [e] at h
  have hne_user : ∀ t0 c, e ≠ .user t0 c := fun _ _ h => by simp [e] at h
  have hne_ref : ∀ t0 c er, e ≠ .refused t0 c er := fun _ _ _ h => by simp [e] at h
  have hne_tim : ∀ t0, e ≠ .timerExpired t0 := fun _ h => by simp [e] at h
  have hne_rtt : ∀ t0 r, e ≠ .rtt t0 r := fun _ _ h => by simp [e] at h
  have hne_cong : ∀ t0 c, e ≠ .congestion t0 c := fun _ _ h => by simp [e] at h
  have hne_cwnd : ∀ t0, e ≠ .wire (.cwndReduced t0) := fun _ h => by simp [e] at h
  have hne_rep : ∀ t0 r, e ≠ .report t0 r := fun _ _ h => by simp [e] at h
  have hne_icmp : ∀ t0 ie, e ≠ .icmp t0 ie := fun _ _ h => by simp [e] at h
  have hne_loss : ∀ t0 y, e ≠ .lossDetected t0 y := fun _ _ h => by simp [e] at h
  have hne_cl : ∀ t0 c, e ≠ .wire (.closed t0 c) := fun _ _ h => by simp [e] at h
  rcases htr with
    ⟨hShape, hTimes, hCfgV, hTsEq, _,
     hRttClear, hRetxTim, hTimResend, hRttSamp, hRttPerRtt,
     hR1, hR2, hTimClose, hKeepAlive, hCongRec,
     hCaPerRtt, hCwndBnd, hEceTim, hEcnResp, hCwndRed,
     hCloseRep, hUrgRep, hSendUrg, hWinUpd, hUserState,
     hOpen, hPush, hIcmp, hIpFields, hLossRec,
     hLocAddr, hRetRoute, hSendData, hSendAfter, hFinAfter,
     hAbortCall, hRecvData, hAbortClose, hRefused, hCloseCall,
     hLossDet, hSynReq, hUserTim, hRepSound, hTsOffer, hChallenge, hIsn⟩
  rcases hno with
    ⟨hNoReset, hNoClosed, hNoUrg, hNoIcmp, hNoClose, hNoR2,
     hNoLoss1, hNoRepairs, hNoLoss2, hNoRtt, hNoUtExp, hNoUtClose⟩
  constructor
  -- Part 1: EndpointTraceUntimed
  · refine ⟨?_, ?_, hCfgV, hTsEq, hvalid',
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- ShapeOk
    · intro y hy
      rw [List.mem_append, List.mem_singleton] at hy
      rcases hy with h | rfl
      · exact hShape y h
      · trivial
    · exact entryTimesOk_snoc_sent hTimes ht
    -- RttClearOk
    · exact forall_prefixes_snoc hRttClear trivial
    -- RetransmitTimingOk
    · exact forall_prefixes_snoc hRetxTim hobl.retxTim_new
    -- TimeoutResendOk
    · intro i j t0 hij hi hne_o
      dsimp only
      intro y n hj hsack hmid hlt hdata hretx z hz
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hne_o hsack
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          List.take_append_of_le_length (by omega)] at hlt
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hretx hz
        have hmid' : ∀ k, i < k → k < tr.length → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] :=
          fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
        obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
          hobl.timResend_new i t0 hilt hi hne_o hsack hmid' hlt hdata hretx z hz
        exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], hocc⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hlt
        rw [List.take_append_of_le_length (by omega)] at hretx hz
        have hmid' : ∀ k, i < k → k < j → ∀ r m', tr[k]? = some (.received r m') →
            r.d.action = .process → r.seg.sackValues = [] :=
          fun k hik hkj r m' hk => hmid k hik hkj r m' (by rwa [List.getElem?_append_left (by omega)])
        obtain ⟨k, w, o, hik, hkj, hk, hss, hocc⟩ :=
          hTimResend i j t0 hij hi hne_o y n hj hsack hmid' hlt hdata hretx z hz
        exact ⟨k, w, o, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], hocc⟩
    -- RttSamplesOk
    · intro k tk r hk
      have hklt := lt_of_getElem?_snoc_ne hk (hne_rtt tk r)
      rw [List.getElem?_append_left hklt] at hk
      obtain ⟨j, y, n, hjk, htrig, hnrtt, hacks, hdisj⟩ := hRttSamp k tk r hk
      refine ⟨j, y, n, hjk, by rwa [List.take_append_of_le_length (by omega)],
        by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], ?_⟩
      rcases hdisj with ⟨i, s, o, hij, hi, hss, hout, hr, honce⟩ | ⟨hts, hticks⟩
      · exact Or.inl ⟨i, s, o, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)], hr,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · exact Or.inr ⟨by rwa [List.take_append_of_le_length (by omega)], hticks⟩
    -- RttPerRttOk
    · intro i j s n r m' hij _ hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_sent tr x m hjlt], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    -- R1Ok
    · exact hobl.r1_ok
    -- R2Ok
    · refine ⟨fun j z n hj hss y hocc hout hsa r2 hr2 => ?_, fun i ti hi _ y heo r2 hr2 hreach hpa => ?_⟩
      · have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss hout hsa hr2 ⊢
          exact hobl.r2_new hss y hocc hout hsa r2 hr2
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss hout hsa hr2 ⊢
          exact hR2.1 j z n hj hss y hocc hout hsa r2 hr2
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
        have hi1 : i + 1 < tr.length := hNoR2 i ti hi y heo r2 hr2 hreach hpa
        obtain ⟨k, tk, hir, hk⟩ := hR2.2 i ti hi hi1 y heo r2 hr2 hreach hpa
        rcases hk with hk | ⟨hp, hpo, hk⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt],
            Or.inl (by rwa [List.getElem?_append_left hklt])⟩
        · have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          refine ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], Or.inr ⟨?_, ?_, ?_⟩⟩
          · rw [List.take_append_of_le_length (by omega)]; exact hp
          · rw [List.take_append_of_le_length (by omega)]; exact hpo
          · rwa [List.getElem?_append_left hklt]
    -- TimeoutCloseOk
    · intro i ti c hc hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti c)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)]
      rcases hTimClose i ti c hc hi with ⟨j, te, y, r2, hir, hj, hrest⟩ | h2 | h3
      · have hjlt : j < i := lt_of_inResponse hir
        left
        refine ⟨j, te, y, r2, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], ?_⟩
        rw [List.take_append_of_le_length (by omega)]
        exact hrest
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    -- KeepAliveOk
    · exact forall_prefixes_snoc hKeepAlive hobl.keepAlive_new
    -- CongestionRecordsOk
    · refine ⟨forall_prefixes_snoc hCongRec.1 trivial,
        fun i ti hi hest hcs heo hprobe j y n hij hj hss hdata => ?_,
        fun i r m' hi hacks hrec hlep pc hpc j s n hij hj hss hdata => ?_,
        fun i ti lim hi pc hpc hcap j s n hij hj hss hdata => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hcs heo hprobe
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hobl.congRec_new_tim i ti hilt hi hest hcs heo hprobe hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
            fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hcwnd, hss2⟩ :=
            hCongRec.2.1 i ti hi hest hcs heo hprobe j y n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hcwnd,
            fun hnr0 => by rw [List.take_append_of_le_length (by omega)] at hnr0 ⊢; exact hss2 hnr0⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hacks hrec hlep hpc
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hobl.congRec_new_ack i r m' hilt hi hacks hrec hlep pc hpc hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hss
          obtain ⟨k, tk, cv, hik, hkj, hk, hle⟩ :=
            hCongRec.2.2.1 i r m' hi hacks hrec hlep pc hpc j s n hij hj hss hdata
          exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (by simp [e])
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hpc
        rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        obtain ⟨k, tk, cv, hik, hkj, hk⟩ :
            ∃ k tk cv, i < k ∧ k < j ∧ tr[k]? = some (.congestion tk cv) := by
          by_cases hjeq : j = tr.length
          · subst j
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
            exact hobl.congRec_new_pmtu i ti lim hilt hi pc hpc hcap hss hdata
          · rw [List.getElem?_append_left (by omega)] at hj
            rw [List.take_append_of_le_length (by omega)] at hss
            exact hCongRec.2.2.2 i ti lim hi pc hpc hcap j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- CaPerRttOk
    · intro i j s n r m' hij hi hj hss hout
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss
      rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
      have hre_eq := reactionEnd_snoc_sent tr x m hjlt
      have hre_le := reactionEnd_le_length_local tr hjlt
      have hhi_lt : reactionEnd tr j - 1 < tr.length := by
        have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
        omega
      dsimp only
      rw [hre_eq, maxSmssInRange_snoc_lt_local tr e hhi_lt]
      simp only [tr', List.length_append, List.length_singleton]
      rw [range_filter_snoc_false tr.length _ (by simp; omega)]
      refine le_trans (le_of_eq (congrArg List.sum ?_)) (hCaPerRtt i j s n r m' hij hi hj hss hout)
      apply List.map_congr_left
      intro k hk
      have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
      rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
    -- CwndBoundOk
    · exact forall_prefixes_snoc hCwndBnd hobl.cwndBnd_new
    -- EceTimerOk
    · refine ⟨fun i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew => ?_,
        fun i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hobl.eceTim_new i r m' hilt hi hact hece hmay hred cv hcv hcwnd hnew
          exact ⟨k, tk, hik, hkj, by rw [List.getElem?_append_left hkj]; exact hk,
            by rwa [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnew
          obtain ⟨k, tk, hik, hkj, hk, hle⟩ :=
            hEceTim.1 i r m' hi hact hece hmay hred cv hcv hcwnd j s n hij hj hnew
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
            by rwa [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]⟩
      · have hklt := ecnHoldExpiry_snoc_lt hk rfl
        have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hmay hred hcv
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (e'.ecnHoldExpiry? = none) :=
          fun j hij hjk e' hj => hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
        rw [rtoAtReaction_snoc_sent cfg.rto a tr x m hilt]
        exact hEceTim.2 i r m' hi hact hece hmay hred cv hcv hcwnd k tk hik hk hmid'
    -- EcnResponseOk
    · intro i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hmay hcv hred
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hobl.ecnResp_new i r m' pc hilt hi hact hece hest hmay hcv hred hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hss
        obtain ⟨k, tk, cv, hik, hkj, hk, h1, h2⟩ :=
          hEcnResp i r m' pc hi hact hece hest hmay hcv hred j s n hij hj hss hdata
        exact ⟨k, tk, cv, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
    -- CwndReducedOk
    · refine ⟨fun i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi hest hect heo hprobe j y n hij hj hnsyn hnd hnp => ?_,
        fun i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp => ?_,
        fun i ti hi => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cong ti cv)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hcv hrec hect
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_cong i ti cv pc hilt hi hcv hlt hrec hect hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.1 i ti cv pc hi hcv hlt hrec hect j y n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hect heo hprobe
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_tim i ti hilt hi hest hect heo hprobe hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.1 i ti hi hest hect heo hprobe j y n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hest hmay hect hcv hred
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hobl.cwndRed_new_ece i r m' pc hilt hi hact hece hest hmay hect hcv hcwnd hred hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          rw [List.take_append_of_le_length (by omega)] at hnd hnp
          obtain ⟨k, tk, hik, hkj, hk⟩ :=
            hCwndRed.2.2.1 i r m' pc hi hact hece hest hmay hect hcv hcwnd hred j s n hij hj hnsyn hnd hnp
          exact ⟨k, tk, hik, hkj, by rwa [List.getElem?_append_left (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cwnd ti)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, hji, hmid, hdisj⟩ := hCwndRed.2.2.2 i ti hi
        refine ⟨j, hji, fun k hjk hki tk => by rw [List.getElem?_append_left (by omega)]; exact hmid k hjk hki tk, ?_⟩
        rcases hdisj with ⟨t', cv, pc, hj, hcv, hlt, hrec⟩ | ⟨t', hj⟩ | ⟨t', y, hj⟩ | ⟨r, m', hj, h1, h2, h3, h4⟩
        · exact Or.inl ⟨t', cv, pc, by rwa [List.getElem?_append_left (by omega)],
            by rwa [List.take_append_of_le_length (by omega)], hlt, by rwa [List.take_append_of_le_length (by omega)]⟩
        · exact Or.inr (Or.inl ⟨t', by rwa [List.getElem?_append_left (by omega)]⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨t', y, by rwa [List.getElem?_append_left (by omega)]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨r, m', by rwa [List.getElem?_append_left (by omega)], h1, h2,
            by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩))
    -- CloseReportOk
    · intro i _
      refine ⟨fun r m' hi hact => ?_, fun ti cl hi hfin => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoReset i r m' hi hact
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).1 r m' hi hact
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]; exact hk⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
        rw [List.getElem?_append_left hilt] at hi
        have hi1 : i + 1 < tr.length := hNoClosed i ti cl hi hfin
        obtain ⟨k, tk, hir, hk⟩ := (hCloseRep i hi1).2 ti cl hi hfin
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- UrgentReportOk
    · intro i r m' hi _ hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hn⟩
    -- SendUrgentOk
    · exact forall_prefixes_snoc hSendUrg hobl.sendUrg_new
    -- WindowUpdateBackedOk
    · intro i y n hi
      dsimp only
      intro hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid
      have hi_le : i < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simpa [tr'] using this
      have hjlt : j < tr.length := by omega
      rw [List.getElem?_append_left hjlt] at hj
      have hmid' : ∀ k, j < k → k < i → ∀ w p0, tr[k]? = some (.sent w p0) →
          !(w.seg.header.flags.ack && !w.seg.header.flags.syn && !w.seg.header.flags.rst) :=
        fun k hjk hki w p0 hk => hmid k hjk hki w p0 (by rwa [List.getElem?_append_left (by omega)])
      by_cases hieq : i = tr.length
      · subst hieq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hba hwu hall ⊢
        rw [List.take_append_of_le_length (by omega)]
        exact hobl.winUpd_new hba hwu hall j tj o hjlt hj hack hnsyn hnrst_t hmid'
      · have hilt : i < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hba hwu hall ⊢
        rw [List.take_append_of_le_length (by omega)]
        exact hWinUpd i y n hi hba hwu hall j tj o hji hj hack hnsyn hnrst_t hmid'
    -- UserCallsStateOk
    · exact forall_prefixes_snoc hUserState trivial
    -- OpenOk
    · refine ⟨fun i ti ci hi => ?_, fun i ti ci er hi l b r hci hbad j y n hij hj hsyn => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti ci)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨h1, h2, h3⟩ := hOpen.1 i ti ci hi
        refine ⟨(fun l hl => ?_), (fun b r hci hb hval j y n hij hj hsyn hmid => ?_), h3⟩
        · obtain ⟨hla, hs, hr⟩ := h1 l hl
          refine ⟨hla, fun y n hy => ?_, fun y n hy => ?_⟩
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hs y n h
            · obtain ⟨rfl, rfl⟩ := Entry.sent.inj h
              rw [hobl.open_local_addr]; exact hla
          · rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with h | h
            · exact hr y n h
            · exact absurd h.symm (hne_recv y n)
        · have hj_le : j < tr.length + 1 := by
            have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
          have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
              w.seg.header.flags.syn = false :=
            fun k hik hkj w o hk => hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          by_cases hjeq : j = tr.length
          · subst hjeq
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            subst hci
            obtain ⟨k, sk, addr, hik, hkl, hk, hma⟩ :=
              hobl.open_source_sel i ti b r hilt hi hb hval hsyn hmid'
            refine ⟨k, sk, addr, hik, hkl, by rwa [List.getElem?_append_left (by omega)], fun o hjo => ?_⟩
            simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hjo
            rw [← hjo.2]; exact hma
          · have hjlt : j < tr.length := by omega
            rw [List.getElem?_append_left hjlt] at hj
            obtain ⟨k, sk, addr, hik, hkj, hk, haddr⟩ := h2 b r hci hb hval j y n hij hj hsyn hmid'
            exact ⟨k, sk, addr, hik, hkj, by rwa [List.getElem?_append_left (by omega)],
              fun o hjn => haddr o (by rwa [List.getElem?_append_left hjlt] at hjn)⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_ref ti ci er)
        rw [List.getElem?_append_left hilt] at hi
        have hj_le : j < tr.length + 1 := by
          have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
        by_cases hjeq : j = tr.length
        · subst hjeq
          simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          subst hci
          obtain ⟨k, tk, l', b', r', hkl, hk⟩ := hobl.open_refused i ti l b r er hilt hi hbad hsyn
          exact ⟨k, tk, l', b', r', hkl, by rwa [List.getElem?_append_left hkl]⟩
        · have hjlt : j < tr.length := by omega
          rw [List.getElem?_append_left hjlt] at hj
          obtain ⟨k, tk, l', b', r', hkj, hk⟩ := hOpen.2 i ti ci er hi l b r hci hbad j y n hij hj hsyn
          exact ⟨k, tk, l', b', r', hkj, by rwa [List.getElem?_append_left (by omega)]⟩
    -- PushOk
    · intro hnf; exact forall_prefixes_snoc (hPush hnf) (hobl.push_new hnf)
    -- IcmpOk
    · refine ⟨⟨fun i ti ci hi => ?_, fun i ti ie hi _ => ?_⟩, ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti _)
        rw [List.getElem?_append_left hilt] at hi
        exact hIcmp.1.1 i ti ci hi
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
        rw [List.getElem?_append_left hilt] at hi
        refine ⟨fun hsoft hinf hron => ?_, fun hsoft k hik hrep => ?_⟩
        · rw [List.take_append_of_le_length (by omega)] at hinf hron
          have hi1 : i + 1 < tr.length := hNoIcmp i ti ie hi hsoft hinf hron
          obtain ⟨t', ht'⟩ := (hIcmp.1.2 i ti ie hi hi1).1 hsoft hinf hron
          exact ⟨t', by rwa [List.getElem?_append_left hi1]⟩
        · refine ⟨fun y n hk hrst => ?_, fun tk hk => ?_⟩
          · have hk_le : k < tr.length + 1 := by
              have := (List.getElem?_eq_some_iff.mp hk).1; simpa [tr'] using this
            by_cases hkeq : k = tr.length
            · subst hkeq
              simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hk
              obtain ⟨rfl, rfl⟩ := hk
              rw [show tr'.take tr.length = tr from List.take_left]
              exact hrst_owed hrst
            · have hklt : k < tr.length := by omega
              have hi1 : i + 1 < tr.length := by omega
              rw [List.getElem?_append_left hklt] at hk
              rw [List.take_append_of_le_length (by omega)]
              have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
                fun j hij hjk => by
                  obtain ⟨t', r, hj⟩ := hrep j hij hjk
                  exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
              exact ((hIcmp.1.2 i ti ie hi hi1).2 hsoft k hik hrep').1 y n hk hrst
          · have hklt := lt_of_getElem?_snoc_ne hk (hne_cl tk .abort)
            have hi1 : i + 1 < tr.length := by omega
            rw [List.getElem?_append_left hklt] at hk
            have hrep' : ∀ j, i < j → j < k → ∃ t' r, tr[j]? = some (.report t' r) :=
              fun j hij hjk => by
                obtain ⟨t', r, hj⟩ := hrep j hij hjk
                exact ⟨t', r, by rwa [List.getElem?_append_left (by omega)] at hj⟩
            exact ((hIcmp.1.2 i ti ie hi hi1).2 hsoft k hik hrep').2 tk hk
      · apply hIcmp.2.append_neutral [e]
        · intro k t0 ic
          cases k <;> simp [e]
        · intro k t0 n
          cases k <;> simp [e]
    -- IpFieldsOk
    · exact forall_prefixes_snoc hIpFields hobl.ipFields_new
    -- LossRecoveryOk
    · refine ⟨fun i ti y hi _ hep => ?_, hobl.recovery_round_ok,
        fun i r m' hi hrep _ => ?_, fun i r m' hi hrep k tk cv hrek hk hcub hmid pc hpc => ?_,
        fun i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid => ?_,
        fun i ti y hi _ => ?_, hobl.lossRec7_ok⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hep ⊢
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hrep
        obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hle⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        have hklt := lt_of_getElem?_snoc_ne hk (hne_cong tk cv)
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hklt] at hk
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hcub hpc
        have hre_i := reactionEnd_snoc_sent tr x m hilt
        rw [hre_i] at hrek hmid
        have hmid' : ∀ j, i < j → j < k → ∀ e', tr[j]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ j → ∀ pc', congestionNow (tr.take j) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro j hij hjk e' hj
          have h0 := hmid j hij hjk e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        exact hLossRec.2.2.2.1 i r m' hi hrep k tk cv hrek hk hcub hmid' pc hpc
      · have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r' m'')
        have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
        have hi'lt : i' < tr.length := by omega
        rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hi'lt] at hi'
        rw [List.getElem?_append_left hjlt] at hj
        rw [List.take_append_of_le_length (by omega)] at hrep
        rw [List.take_append_of_le_length (by omega)] at hss
        rw [TcpLayerAckStay.ackStay_append (by omega)] at hout
        have hre_i := reactionEnd_snoc_sent tr x m hilt
        have hre_eq := reactionEnd_snoc_sent tr x m hjlt
        have hre_le := reactionEnd_le_length_local tr hjlt
        have hhi_lt : reactionEnd tr j - 1 < tr.length := by
          have : j + 1 ≤ reactionEnd tr j := by unfold reactionEnd; dsimp only; omega
          omega
        rw [hre_eq, hre_i] at hmid
        rw [hre_eq]
        rw [maxSmssInRange_snoc_lt_local tr e hhi_lt]
        simp only [tr', List.length_append, List.length_singleton]
        rw [range_filter_snoc_false tr.length _ (by simp; omega)]
        have hmid' : ∀ k, i < k → k ≤ reactionEnd tr j - 1 → ∀ e', tr[k]? = some e' →
            (match e' with
             | .lossDetected _ _ | .timerExpired _ | .idleRestart _ _ => False
             | .congestion _ c' => reactionEnd tr i ≤ k → ∀ pc', congestionNow (tr.take k) = some pc' → pc'.cwnd ≤ c'.cwnd
             | _ => True) := by
          intro k hik hkh e' hk
          have h0 := hmid k hik hkh e' (by rwa [List.getElem?_append_left (by omega)])
          cases e' with
          | congestion _ c' =>
            intro hle pc' hpc'
            exact h0 hle pc' (by rwa [List.take_append_of_le_length (by omega)])
          | _ => exact h0
        refine le_trans (le_of_eq (congrArg List.sum ?_))
          (hLossRec.2.2.2.2.1 i j s n r m' hi hrep i' hii' hi'j hi' hss r' m'' hj hout hmid')
        apply List.map_congr_left
        intro k hk
        have hklt : k < tr.length := List.mem_range.mp (List.mem_filter.mp hk).1
        rw [List.getElem?_append_left hklt, List.take_append_of_le_length (by omega)]
      · dsimp only
        intro hdisj
        have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
        obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
          by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    -- LocalAddressOk
    · intro i j y n hij hj
      have hj_le : j < tr.length + 1 := by
        have := (List.getElem?_eq_some_iff.mp hj).1; simpa [tr'] using this
      have hilt : i < tr.length := by omega
      by_cases hjeq : j = tr.length
      · subst hjeq
        simp only [tr', e, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        exact ⟨fun w o hi => hobl.locAddr_new.1 i w o hilt (by rwa [List.getElem?_append_left hilt] at hi),
          fun w o hi => hobl.locAddr_new.2 i w o hilt (by rwa [List.getElem?_append_left hilt] at hi)⟩
      · have hjlt : j < tr.length := by omega
        rw [List.getElem?_append_left hjlt] at hj
        obtain ⟨h1, h2⟩ := hLocAddr i j y n hij hj
        exact ⟨fun w o hi => h1 w o (by rwa [List.getElem?_append_left hilt] at hi),
          fun w o hi => h2 w o (by rwa [List.getElem?_append_left hilt] at hi)⟩
    -- ReturnRouteFromOptionOk
    · intro r m' hr
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with h | h
      · exact hRetRoute r m' h
      · exact absurd h.symm (hne_recv r m')
    -- SendDataOk, SendAfterCloseOk, FinAfterCloseOk, AbortCallOk, ReceiveDataOk
    · exact forall_prefixes_snoc hSendData hobl.sendData_new
    · exact forall_prefixes_snoc hSendAfter trivial
    · exact forall_prefixes_snoc hFinAfter hobl.finAfter_new
    · exact forall_prefixes_snoc hAbortCall (fun hab => by rw [hno_abort] at hab; cases hab)
    · exact forall_prefixes_snoc hRecvData trivial
    -- AbortCloseOk (vacuous since ended = false)
    · intro i ti hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .abort)
      rw [List.getElem?_append_left hilt] at hi
      exact absurd hi (no_closed_abort_of_not_ended hne i ti)
    -- RefusedOk
    · exact forall_prefixes_snoc hRefused trivial
    -- CloseCallOk
    · refine ⟨fun i ti hi => ?_, fun i ti hi hlv hph => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .userClose)
        rw [List.getElem?_append_left hilt] at hi
        obtain ⟨j, tj, hij, hj, hlv⟩ := hCloseCall.1 i ti hi
        exact ⟨j, tj, hij, by rwa [List.getElem?_append_left (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
        obtain ⟨hi1, hi2⟩ := hNoClose i ti hi hlv hph
        refine ⟨fun _ => ?_, fun hq _ => ?_⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).1 hi1
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hCloseCall.2 i ti hi hlv hph).2 hq (hi2 hq)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
    -- LossDetectedOk, SynRequiresOpenOk
    · exact forall_prefixes_snoc hLossDet trivial
    · exact forall_prefixes_snoc hSynReq hopened
    -- UserTimeoutOk
    · refine ⟨fun i ti hi hexp => ?_, fun i ti hi hexp _ => ?_⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        have hi2 : i + 2 < tr.length := hNoUtExp i ti hi hexp
        refine ⟨fun _ => ?_, fun _ => ?_⟩
        · obtain ⟨k, tk, hir, hk, hns⟩ := (hUserTim.1 i ti hi hexp).1 (by omega)
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt],
            fun j hij hjk y n => by rw [List.getElem?_append_left (by omega)]; exact hns j hij hjk y n⟩
        · obtain ⟨k, tk, hir, hk⟩ := (hUserTim.1 i ti hi hexp).2 hi2
          have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
          exact ⟨k, tk, by rwa [inResponse_append_of_lt tr [e] hklt], by rwa [List.getElem?_append_left hklt]⟩
      · have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
        rw [List.getElem?_append_left hilt] at hi
        rw [List.take_append_of_le_length (by omega)] at hexp
        obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
        have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
        refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
        rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
        · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
        · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
            by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩
    -- ReportSoundOk
    · intro i ti r hi
      have hilt := lt_of_getElem?_snoc_ne hi (hne_rep ti r)
      rw [List.getElem?_append_left hilt] at hi
      have hrs := hRepSound i ti r hi
      cases r with
      | closedNormally =>
        obtain ⟨j, tc, cl, hir, hj, hfin⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tc, cl, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hfin⟩
      | aborted =>
        rcases hrs with ⟨j, y, n, hir, hj, hact⟩ | ⟨j, tc, hir, hj⟩ | ⟨j, tc, hir, hj⟩ |
          ⟨j, tu, hir, hj⟩ | ⟨j, trc, hir, hj⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, y, n, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], hact⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inl ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
        · have hji := lt_of_inResponse hir
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, trc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)]⟩)))
      | refused =>
        obtain ⟨j, x, m, hir, hj, hact, hph⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hact,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | closing =>
        obtain ⟨j, tu, hir, hj, hph, hq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, tu, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | urgent n =>
        obtain ⟨j, y, o, hji, hire, hj, hact, hest, hfin, uOff, huo, hcu, hup, hn⟩ := hrs
        exact ⟨j, y, o, hji, by rwa [reactionEnd_snoc_sent tr x m (by omega)],
          by rwa [List.getElem?_append_left (by omega)], hact,
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          uOff, by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | icmp ipv6 typ code =>
        obtain ⟨j, t0, ie, hir, hj, h1, h2, h3, h4, h5⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, t0, ie, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], h1, h2, h3, h4,
          by rwa [List.take_append_of_le_length (by omega)]⟩
      | excessiveRetransmission =>
        rw [List.take_append_of_le_length (by omega)]; exact hrs
      | userTimeout =>
        rcases hrs with ⟨j, te, hir, hj, hexp⟩ | ⟨j, tc, hir, hj, hexp⟩
        · have hji := lt_of_inResponse hir
          exact Or.inl ⟨j, te, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
        · have hji := lt_of_inResponse hir
          exact Or.inr ⟨j, tc, by rwa [inResponse_append_of_lt tr [e] hilt],
            by rwa [List.getElem?_append_left (by omega)], by rwa [List.take_append_of_le_length (by omega)]⟩
      | abandoned n =>
        obtain ⟨j, x, m, hir, hj, hact, hrstq, hposq, hleq⟩ := hrs
        have hji := lt_of_inResponse hir
        exact ⟨j, x, m, by rwa [inResponse_append_of_lt tr [e] hilt],
          by rwa [List.getElem?_append_left (by omega)], hact, hrstq,
          by rwa [List.take_append_of_le_length (by omega)],
          by rwa [List.take_append_of_le_length (by omega)]⟩
    · refine ⟨?_, ?_⟩
      · intro j sent more entry synAck passive syn initial
        by_cases before : j < tr.length
        · rw [List.getElem?_append_left before] at entry
          rw [List.take_append_of_le_length (Nat.le_of_lt before)] at passive initial ⊢
          exact hTsOffer.1 j sent more entry synAck passive syn initial
        · have atEnd : j = tr.length := by
            have bound := (List.getElem?_eq_some_iff.mp entry).1
            simp only [List.length_append, List.length_singleton] at bound
            omega
          subst j
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at entry
          obtain ⟨rfl, rfl⟩ := entry
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at passive initial ⊢
          exact timestamp synAck passive syn initial
      · intro i received more entry waiting
        have before := lt_of_getElem?_snoc_ne entry (hne_recv received more)
        rw [List.getElem?_append_left before] at entry
        rw [List.take_append_of_le_length (Nat.le_of_lt before)] at waiting ⊢
        exact hTsOffer.2 i received more entry waiting
    · exact hChallenge.snoc_nonReceive hne_recv
    · intro fresh
      exact forall_prefixes_snoc (hIsn fresh) (hobl.isn_new fresh)
  -- Part 2: NoPendingEndpointObligations
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r m' hi hact
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      have := hNoReset i r m' hi hact; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti cl hi hfin
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti cl)
      rw [List.getElem?_append_left hilt] at hi
      have := hNoClosed i ti cl hi hfin; simp only [List.length_append, List.length_singleton]; omega
    · intro i r m' hi hact
      dsimp only
      intro hest hfin uOff huo hcu hup
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hest hfin huo hcu hup ⊢
      obtain ⟨k, tk, n, hik, hkre, hk, hn⟩ := hNoUrg i r m' hi hact hest hfin uOff huo hcu hup
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, n, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hn⟩
    · intro i ti ie hi hsoft hinf hron
      have hilt := lt_of_getElem?_snoc_ne hi (hne_icmp ti ie)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hinf hron
      have := hNoIcmp i ti ie hi hsoft hinf hron; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hlv hph
      have hilt := lt_of_getElem?_snoc_ne hi (hne_user ti .close)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hlv hph ⊢
      obtain ⟨h1, h2⟩ := hNoClose i ti hi hlv hph
      simp only [List.length_append, List.length_singleton]
      exact ⟨by omega, fun hq => by have := h2 hq; omega⟩
    · intro i ti hi y heo r2 hr2 hreach hpa
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at heo hr2 hreach hpa
      have := hNoR2 i ti hi y heo r2 hr2 hreach hpa; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti y hi hep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hep ⊢
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoLoss1 i ti y hi hep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i r m' hi hrep
      have hilt := lt_of_getElem?_snoc_ne hi (hne_recv r m')
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hrep
      obtain ⟨k, tk, cv, hik, hkre, hk, hle⟩ := hNoRepairs i r m' hi hrep
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hle⟩
    · intro i ti y hi
      dsimp only
      intro hdisj
      have hilt := lt_of_getElem?_snoc_ne hi (hne_loss ti y)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hdisj ⊢
      obtain ⟨k, tk, cv, pc, hik, hkre, hk, hpc, h1, h2, h3, h4⟩ := hNoLoss2 i ti y hi hdisj
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, tk, cv, pc, hik, by rwa [reactionEnd_snoc_sent tr x m hilt],
        by rwa [List.getElem?_append_left hklt], hpc, h1, h2, h3, h4⟩
    · intro i j s n r m' hij hi hj hss honce hout hsampling
      have hjlt := lt_of_getElem?_snoc_ne hj (hne_recv r m')
      have hilt : i < tr.length := by omega
      rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
      rw [List.take_append_of_le_length (by omega)] at hss honce
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)] at hout
      have hsamp := (rttSamplingPossible_append a tr [e] i j hjlt).mp hsampling
      obtain ⟨k, hik, hkre, tk, rv, hk⟩ := hNoRtt i j s n r m' hij hi hj hss honce hout hsamp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      exact ⟨k, hik, by rwa [reactionEnd_snoc_sent tr x m hjlt], tk, rv, by rwa [List.getElem?_append_left hklt]⟩
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_tim ti)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      have := hNoUtExp i ti hi hexp; simp only [List.length_append, List.length_singleton]; omega
    · intro i ti hi hexp
      have hilt := lt_of_getElem?_snoc_ne hi (hne_cl ti .timeout)
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (by omega)] at hexp
      obtain ⟨k, tk, hk, hdisj⟩ := hNoUtClose i ti hi hexp
      have hklt : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
      refine ⟨k, tk, by rwa [List.getElem?_append_left hklt], ?_⟩
      rcases hdisj with hir | ⟨j, te, hji, hj, hir1, hir2⟩
      · exact Or.inl (by rwa [inResponse_append_of_lt tr [e] hklt])
      · exact Or.inr ⟨j, te, hji, by rwa [List.getElem?_append_left (by omega)],
          by rwa [inResponse_append_of_lt tr [e] hilt], by rwa [inResponse_append_of_lt tr [e] hklt]⟩

#print axioms endpointTraceUntimed_and_noPending_snoc_sent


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

end TcpLayerTopTimersSendEndpoint
