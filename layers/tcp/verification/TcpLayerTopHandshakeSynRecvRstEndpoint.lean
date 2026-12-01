import TcpLayerTopTimersSendEndpoint
import TcpLayerTopHandshakeSynRecvRstRfc

/-! # The endpoint obligations of the reset a bad ACK owes

`TcpLayerTopTimersSendEndpoint.SentEndpointObl` lists what a `.sent x m`
entry must meet beyond its protocol event (`EndpointTraceUntimed`'s
per-segment rules). For the reset `replyRstTx` (`<SEQ=SEG.ACK><CTL=RST>`,
`TcpLayerTopHandshakeSynRecvRstRfc`) every rule about stream data, SYNs, FINs,
keep-alives, window updates and urgent data is vacuous: an `<RST>` is no
`streamSend`, carries no data, no SYN, no FIN and no ACK. What is left:

* `R1Ok` and the seventh `LossRecoveryOk` rule across the appended reset,
  from the log's own (the reset adds no transmission of the stream);
* the IP fields, the local address and the OPEN's local address, which the
  caller states for the `SendMore` it logs.

`sentEndpointObl_replyRst` gives the whole structure.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynRecvRstRfc

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvRstEndpoint

section facts

variable (net : Network) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool)

theorem streamSend_replyRst (a : Agreed) (p : List Event) :
    streamSend a p (replyRstTx net sIn t stamp held).seg = false := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  simp [streamSend, hrst]

theorem newOctets_replyRst (a : Agreed) (p : List Event) :
    newOctets a p (replyRstTx net sIn t stamp held).seg = 0 := by
  unfold newOctets
  rw [streamSend_replyRst]
  rfl

theorem newData_replyRst (a : Agreed) (p : List Event) :
    newData a p (replyRstTx net sIn t stamp held).seg = false := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  simp [newData, hrst]

theorem keepAliveForm_replyRst (st : SndState) :
    keepAliveForm st (replyRstTx net sIn t stamp held).seg = false := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  simp [keepAliveForm, hrst]

theorem bareAck_replyRst (a : Agreed) (p : List Event) :
    bareAck a p (replyRstTx net sIn t stamp held).seg = false := by
  have hrst := (replyRstTx_flags net sIn t stamp held).1
  simp [bareAck, hrst]

theorem retransmits_replyRst (a : Agreed) (p : List Event) (y : UInt32) :
    retransmits a p (replyRstTx net sIn t stamp held).seg y = false := by
  unfold retransmits
  rw [streamSend_replyRst]
  rfl

theorem streamSend_rstTx (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    streamSend a p (rstTx net sIn t stamp held (tsval := tsval)).seg = false := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  simp [streamSend, hrst]

theorem newOctets_rstTx (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    newOctets a p (rstTx net sIn t stamp held (tsval := tsval)).seg = 0 := by
  unfold newOctets
  rw [streamSend_rstTx (tsval := tsval)]
  rfl

theorem newData_rstTx (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    newData a p (rstTx net sIn t stamp held (tsval := tsval)).seg = false := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  simp [newData, hrst]

theorem keepAliveForm_rstTx (st : SndState) (tsval : UInt32 := 0) :
    keepAliveForm st (rstTx net sIn t stamp held (tsval := tsval)).seg = false := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  simp [keepAliveForm, hrst]

theorem bareAck_rstTx (a : Agreed) (p : List Event) (tsval : UInt32 := 0) :
    bareAck a p (rstTx net sIn t stamp held (tsval := tsval)).seg = false := by
  have hrst := (rstTx_flags net sIn t stamp held (tsval := tsval)).1
  simp [bareAck, hrst]

theorem retransmits_rstTx (a : Agreed) (p : List Event) (y : UInt32) (tsval : UInt32 := 0) :
    retransmits a p (rstTx net sIn t stamp held (tsval := tsval)).seg y = false := by
  unfold retransmits
  rw [streamSend_rstTx (tsval := tsval)]
  rfl

end facts

/-! ## `R1Ok` and the seventh `LossRecoveryOk` rule across an entry that is no stream send -/

section snoc

variable {M : Type}

/-- `R1Ok` survives appending a `.sent` entry that is no stream send. -/
theorem r1Ok_snoc_nonStream (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (x : Tx) (m : SendMore) (hns : streamSend a (proj tr) x.seg = false)
    (hR1 : R1Ok cfg a tr) :
    R1Ok cfg a (tr ++ [Entry.sent x m]) := by
  intro i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid
  have hjle : j < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  by_cases hjeq : j = tr.length
  · subst hjeq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hj
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hns] at hss2
    cases hss2
  · have hjlt : j < tr.length := by omega
    have hilt : i < tr.length := by omega
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (by omega)] at hss1
    rw [List.take_append_of_le_length (by omega)] at hss2 hreach hpa
    have hmid' : ∀ k, i < k → k < j → ∀ w o, tr[k]? = some (.sent w o) →
        streamSend a (proj (tr.take k)) w.seg = true → occupies w.seg y = false :=
      fun k hik hkj w o hk hsw =>
        hmid k hik hkj w o (by rwa [List.getElem?_append_left (by omega)])
          (by rwa [List.take_append_of_le_length (by omega)])
    obtain ⟨⟨k1, t1, h1a, h1b, hk1⟩, hrep⟩ :=
      hR1 i j s ms z n y hij hi hj hss1 hocc1 hss2 hocc2 hreach hpa hmid'
    refine ⟨⟨k1, t1, h1a, h1b, by rwa [List.getElem?_append_left (by omega)]⟩, fun hron => ?_⟩
    rw [List.take_append_of_le_length (by omega)] at hron
    obtain ⟨k2, t2, hsame, hreach2, hk2⟩ := hrep hron
    have hk2lt : k2 < tr.length := Nat.lt_trans (hsame.elim (·.1) (·.1)) hjlt
    let appended := tr ++ [Entry.sent x m]
    have takeJ : tr.take j = appended.take j :=
      (List.take_append_of_le_length (l₁ := tr) (l₂ := [Entry.sent x m])
        (Nat.le_of_lt hjlt)).symm
    have stall : sameR1Stall a appended y k2 j :=
      sameR1Stall_of_take_eq a tr appended y k2 j takeJ hsame
    have hit : reached a (appended.take k2) y t2
        (thresholds cfg a (appended.take k2) y).1 = true := by
      have takeK : appended.take k2 = tr.take k2 :=
        List.take_append_of_le_length (Nat.le_of_lt hk2lt)
      rwa [takeK]
    have report : appended[k2]? = some (.report t2 .excessiveRetransmission) :=
      (List.getElem?_append_left hk2lt).trans hk2
    exact ⟨k2, t2, stall, hit, report⟩

/-- The seventh `LossRecoveryOk` rule (RFC 6675 / RFC 9293 rate of repairs
per round trip) survives appending a `.sent` entry that is no stream send. -/
theorem lossRec7_snoc_nonStream (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hns : streamSend a (proj tr) x.seg = false)
    (h7 : ∀ i s n e r, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
      minRttSample (tr.take i) = some r →
      (((List.range tr.length).filter fun k => decide (i ≤ k) &&
        (match tr[k]? with
         | some (.sent z _) => decide (z.t < s.t + r) &&
             streamSend a (proj (tr.take k)) z.seg && decide (0 < z.seg.segLen) &&
             (lossEpisode a (tr.take k)).1.isSome
         | _ => false)).length) ≤ max (e.segments / 2) 1) :
    ∀ i s n ep r, (tr ++ [Entry.sent x m])[i]? = some (.sent s n) →
      streamSend a (proj ((tr ++ [Entry.sent x m]).take i)) s.seg = true →
      (lossEpisode a ((tr ++ [Entry.sent x m]).take i)).1 = some ep →
      minRttSample ((tr ++ [Entry.sent x m]).take i) = some r →
      (((List.range (tr ++ [Entry.sent x m]).length).filter fun k =>
        decide (i ≤ k) &&
        match (tr ++ [Entry.sent x m])[k]? with
        | some (Entry.sent w _) =>
            decide (w.t < s.t + r) &&
            streamSend a (proj ((tr ++ [Entry.sent x m]).take k)) w.seg &&
              decide (0 < w.seg.segLen) &&
              (lossEpisode a ((tr ++ [Entry.sent x m]).take k)).1.isSome
        | _ => false).length ≤ max (ep.segments / 2) 1) := by
  intro i s n ep r hi hss hep hmin
  have hile : i < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
  by_cases hieq : i = tr.length
  · subst hieq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hi
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length, hns] at hss
    cases hss
  · have hilt : i < tr.length := by omega
    rw [List.getElem?_append_left hilt] at hi
    rw [List.take_append_of_le_length (by omega)] at hss hep hmin
    have hold := h7 i s n ep r hi hss hep hmin
    have hlen : (tr ++ [Entry.sent x m]).length = tr.length + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append, List.length_append]
    have hget : (tr ++ [Entry.sent x m])[tr.length]? = some (Entry.sent x m) := by simp
    have htk : (tr ++ [Entry.sent x m]).take tr.length = tr := by simp
    simp only [List.filter_cons, List.filter_nil, hget, htk, hns, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
    refine Nat.le_trans (Nat.le_of_eq ?_) hold
    congr 1
    apply List.filter_congr
    intro k hk
    have hklt : k < tr.length := List.mem_range.mp hk
    have h1 : (tr ++ [Entry.sent x m])[k]? = tr[k]? := List.getElem?_append_left hklt
    have h2 : (tr ++ [Entry.sent x m]).take k = tr.take k := List.take_append_of_le_length (Nat.le_of_lt hklt)
    simp only [h1, h2]


end snoc

/-! ## `SentEndpointObl` for the reset -/

/-- Every per-segment endpoint obligation of the reset `replyRstTx`. The
caller supplies the facts about the `SendMore` it logs (`hloc`, `hipf`,
`hlocAddr`) and the log's own `R1Ok` and seventh `LossRecoveryOk` rule. -/
theorem sentEndpointObl_replyRst {M : Type} {reopened : Bool} (net : Network) (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (m : SendMore)
    (hR1 : R1Ok cfg a tr)
    (hLR : LossRecoveryOk a tr cfg.rto)
    (hloc : m.localAddress = net.localAddress)
    (hipf : m.ttl = ttlNow cfg tr ∧
      match userRoute tr with
      | some r => m.sourceRoute = some r
      | none =>
        openedPassively tr = true → returnRoutes tr ≠ [] →
          ∃ r ∈ returnRoutes tr, m.sourceRoute = some r)
    (hlocAddr : (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) →
        m.localAddress = n.localAddress) ∧
      (∀ i y n, i < tr.length → tr[i]? = some (.received y n) →
        m.localAddress = n.localAddress)) :
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net lcfg cfg a tr (replyRstTx net sIn t stamp held) m reopened := by
  have hss := streamSend_replyRst net sIn t stamp held a
  have hno := newOctets_replyRst net sIn t stamp held a
  have hnd := newData_replyRst net sIn t stamp held a
  have hka := keepAliveForm_replyRst net sIn t stamp held
  have hba := bareAck_replyRst net sIn t stamp held a
  have hret := retransmits_replyRst net sIn t stamp held a
  obtain ⟨hrst, hsyn, hackf, hfin, -, -, -, -⟩ := replyRstTx_flags net sIn t stamp held
  have hdata : (replyRstTx net sIn t stamp held).seg.data = [] :=
    (replyRstTx_fields net sIn t stamp held).2.2.2.2.2.2.2.2
  have hinit : (replyRstTx net sIn t stamp held).seg.isInitialSyn = false := by
    simp [Segment.isInitialSyn, hsyn]
  refine
    { retxTim_new := ?_
      timResend_new := ?_
      r1_ok := r1Ok_snoc_nonStream cfg a tr _ m (hss _) hR1
      r2_new := ?_
      keepAlive_new := ?_
      congRec_new_tim := ?_
      congRec_new_ack := ?_
      congRec_new_pmtu := ?_
      cwndBnd_new := ?_
      eceTim_new := ?_
      ecnResp_new := ?_
      cwndRed_new_cong := ?_
      cwndRed_new_tim := ?_
      cwndRed_new_ece := ?_
      sendUrg_new := ?_
      winUpd_new := ?_
      open_local_addr := hloc
      open_source_sel := ?_
      open_refused := ?_
      push_new := ?_
      ipFields_new := hipf
      recovery_round_ok := recoveryRoundOk_snoc_noStreamSend hLR.2.1 (fun y n h => by
        obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
        exact hss _)
      lossRec7_ok := lossRec7_snoc_nonStream a tr _ m (hss _) hLR.2.2.2.2.2.2
      locAddr_new := hlocAddr
      sendData_new := ?_
      isn_new := fun _ syn => by simp [hsyn] at syn
      finAfter_new := ?_ }
  all_goals clear hR1 hLR hipf hlocAddr hloc
  all_goals intros
  all_goals simp_all only [hss, hno, hnd, hka, hba, hret, hrst, hsyn, hfin, hinit, hdata,
    Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, Nat.lt_irrefl,
    Bool.and_false, Bool.false_and]

/-- Every per-segment endpoint obligation of the reset `rstTx`, either form. The
caller supplies the facts about the `SendMore` it logs (`hloc`, `hipf`,
`hlocAddr`) and the log's own `R1Ok` and seventh `LossRecoveryOk` rule. -/
theorem sentEndpointObl_rstTx {M : Type} {reopened : Bool} (net : Network) (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (sIn : Segment) (t : Nat) (stamp : Option UInt32) (held : UInt32 → Bool) (m : SendMore)
    (tsval : UInt32 := 0)
    (hR1 : R1Ok cfg a tr)
    (hLR : LossRecoveryOk a tr cfg.rto)
    (hloc : m.localAddress = net.localAddress)
    (hipf : m.ttl = ttlNow cfg tr ∧
      match userRoute tr with
      | some r => m.sourceRoute = some r
      | none =>
        openedPassively tr = true → returnRoutes tr ≠ [] →
          ∃ r ∈ returnRoutes tr, m.sourceRoute = some r)
    (hlocAddr : (∀ i y n, i < tr.length → tr[i]? = some (.sent y n) →
        m.localAddress = n.localAddress) ∧
      (∀ i y n, i < tr.length → tr[i]? = some (.received y n) →
        m.localAddress = n.localAddress)) :
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net lcfg cfg a tr (rstTx net sIn t stamp held (tsval := tsval)) m reopened := by
  have hss := streamSend_rstTx net sIn t stamp held (tsval := tsval) a
  have hno := newOctets_rstTx net sIn t stamp held (tsval := tsval) a
  have hnd := newData_rstTx net sIn t stamp held (tsval := tsval) a
  have hka := keepAliveForm_rstTx net sIn t stamp held (tsval := tsval)
  have hba := bareAck_rstTx net sIn t stamp held (tsval := tsval) a
  have hret := retransmits_rstTx net sIn t stamp held (tsval := tsval) a
  obtain ⟨hrst, hsyn, hackf, hfin, -, -, -, -⟩ := rstTx_flags net sIn t stamp held (tsval := tsval)
  have hdata : (rstTx net sIn t stamp held (tsval := tsval)).seg.data = [] :=
    (rstTx_fields net sIn t stamp held (tsval := tsval)).2.2.2.2.2
  have hinit : (rstTx net sIn t stamp held (tsval := tsval)).seg.isInitialSyn = false := by
    simp [Segment.isInitialSyn, hsyn]
  refine
    { retxTim_new := ?_
      timResend_new := ?_
      r1_ok := r1Ok_snoc_nonStream cfg a tr _ m (hss _) hR1
      r2_new := ?_
      keepAlive_new := ?_
      congRec_new_tim := ?_
      congRec_new_ack := ?_
      congRec_new_pmtu := ?_
      cwndBnd_new := ?_
      eceTim_new := ?_
      ecnResp_new := ?_
      cwndRed_new_cong := ?_
      cwndRed_new_tim := ?_
      cwndRed_new_ece := ?_
      sendUrg_new := ?_
      winUpd_new := ?_
      open_local_addr := hloc
      open_source_sel := ?_
      open_refused := ?_
      push_new := ?_
      ipFields_new := hipf
      recovery_round_ok := recoveryRoundOk_snoc_noStreamSend hLR.2.1 (fun y n h => by
        obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
        exact hss _)
      lossRec7_ok := lossRec7_snoc_nonStream a tr _ m (hss _) hLR.2.2.2.2.2.2
      locAddr_new := hlocAddr
      sendData_new := ?_
      isn_new := fun _ syn => by simp [hsyn] at syn
      finAfter_new := ?_ }
  all_goals clear hR1 hLR hipf hlocAddr hloc
  all_goals intros
  all_goals simp_all only [hss, hno, hnd, hka, hba, hret, hrst, hsyn, hfin, hinit, hdata,
    Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, Nat.lt_irrefl,
    Bool.and_false, Bool.false_and]


end TcpLayerTopHandshakeSynRecvRstEndpoint
