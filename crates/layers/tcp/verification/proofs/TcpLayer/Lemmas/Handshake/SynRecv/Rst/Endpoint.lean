import TcpProtoSpec.HandshakeDebt
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.SynRecv.Rst.Rfc.ValidTraceUntimedSnocReplyRst
import TcpLayer.Lemmas.Timers.Send.Endpoint.SentEndpointObl
import TcpLayer.Lemmas.Stream.R1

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

/-- `R1Ok` survives appending a `.sent` entry that is no stream send, given the probe
instance of the appended send (`R1ProbeAtSend`): a send that is no stream send may still be
the probe of a closed window. -/
theorem r1Ok_snoc_nonStream (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (x : Tx) (m : SendMore) (hns : streamSend a (proj tr) x.seg = false)
    (hR1 : R1Ok cfg a tr) (hprobe : TcpLayerTopStreamR1.R1ProbeAtSend cfg a tr x) :
    R1Ok cfg a (tr ++ [Entry.sent x m]) :=
  TcpLayerTopStreamR1.r1Ok_snoc_sent cfg a tr x m hR1
    (fun _ _ _ _ _ _ _ hss2 => by rw [hns] at hss2; cases hss2) hprobe

/-- The probe instance of `R1Ok` holds for an appended send that is no window probe. -/
theorem r1ProbeAtSend_of_not_probe (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M))
    (x : Tx) (hnp : isWindowProbe a tr x.seg = false) :
    TcpLayerTopStreamR1.R1ProbeAtSend cfg a tr x :=
  fun _ _ _ _ _ hp2 => by rw [hnp] at hp2; cases hp2

/-- The seventh `LossRecoveryOk` rule (RFC 6675 / RFC 9293 rate of repairs
per round trip) survives appending a `.sent` entry that is no stream send. -/
theorem lossRec7_snoc_nonStream (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hns : streamSend a (proj tr) x.seg = false)
    (h7 : ∀ i s n e r, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → (lossEpisode a (tr.take i)).1 = some e →
      minRttSample (tr.take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount a tr i s.t r ≤ max (e.segments / 2) 1) :
    ∀ i s n ep r, (tr ++ [Entry.sent x m])[i]? = some (.sent s n) →
      streamSend a (proj ((tr ++ [Entry.sent x m]).take i)) s.seg = true →
      (lossEpisode a ((tr ++ [Entry.sent x m]).take i)).1 = some ep →
      minRttSample ((tr ++ [Entry.sent x m]).take i) = some r → 0 < s.seg.segLen →
      minRttWindowCount a (tr ++ [Entry.sent x m]) i s.t r ≤ max (ep.segments / 2) 1 := by
  intro i s n ep r hi hss hep hmin hlen7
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
    rw [minRttWindowCount_snoc_noStreamSend hilt (fun s' n' h => by
      cases h; exact hns)]
    exact h7 i s n ep r hi hss hep hmin hlen7

/-! ## `SentEndpointObl` of a send that is no stream send -/

/-- **Builder of `SentEndpointObl` for a send that is no stream send** (a reset, a bare ACK, a
keep-alive, a window probe). Every rule about stream data, SYNs and FINs is vacuous; the caller
states the rules such a send can still meet or break: the probe instances of `R1Ok` and `R2Ok`
(`R1ProbeAtSend`, `R2ProbeAtSend`; for a send that is no window probe,
`r1ProbeAtSend_of_not_probe` and `r2ProbeAtSend_of_not_probe`), the keep-alive, window-update
and urgent rules, and the facts about the `SendMore` it logs. -/
theorem sentEndpointObl_nonStream {reopened : Bool} (net : Network) (lcfg : LocalConfig)
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry M)) (x : Tx) (m : SendMore)
    (hns : streamSend a (proj tr) x.seg = false)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hnd : newData a (proj tr) x.seg = false)
    (hR1 : R1Ok cfg a tr) (hprobe : TcpLayerTopStreamR1.R1ProbeAtSend cfg a tr x)
    (hr2probe : TcpLayerTopTimersSendEndpoint.R2ProbeAtSend cfg a tr x)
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
        m.localAddress = n.localAddress))
    (hka : let p := proj tr
      keepAliveForm (sndState a p) x.seg = true → isWindowProbe a tr x.seg = false →
        (keepAliveNow cfg tr).1 = true ∧
        (∀ r, ((rxs p).filter (fun r => r.d.action == .process)).getLast? = some r →
          r.t + (keepAliveNow cfg tr).2 ≤ x.t) ∧
        ∀ tk, lastKeepAliveTime a tr = some tk →
          (tk : Rat) + (rtoAfter cfg.rto a tr).rto ≤ (x.t : Rat))
    (hwu : let p := proj tr
      bareAck a p x.seg = true → windowUpdate a p x.seg = true →
      (ackAllowance a p).1 = 0 →
      ∀ j t n, j < tr.length → tr[j]? = some (.sent t n) →
        t.seg.header.flags.ack = true → t.seg.header.flags.syn = false →
        t.seg.header.flags.rst = false →
        (∀ k, j < k → k < tr.length → ∀ y o, tr[k]? = some (.sent y o) →
          !(y.seg.header.flags.ack && !y.seg.header.flags.syn && !y.seg.header.flags.rst)) →
        (receivedStream (tr.take j)).length < (receivedStream tr).length)
    (hurg : let p := proj tr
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
          else x.loc.sndUp = none) :
    TcpLayerTopTimersSendEndpoint.SentEndpointObl net lcfg cfg a tr x m reopened := by
  have hno : newOctets a (proj tr) x.seg = 0 := by
    unfold newOctets
    rw [hns]
    rfl
  have hret : ∀ y, retransmits a (proj tr) x.seg y = false := by
    intro y
    unfold retransmits
    rw [hns]
    rfl
  have hinit : x.seg.isInitialSyn = false := by
    simp [Segment.isInitialSyn, hsyn]
  exact
    { retxTim_new := fun _ y hr => by rw [hret y] at hr; cases hr
      timResend_new := fun _ _ _ _ _ _ _ _ _ hr => by rw [hret _] at hr; cases hr
      r1_ok := r1Ok_snoc_nonStream cfg a tr x m hns hR1 hprobe
      r2_new := fun hs => by rw [hns] at hs; cases hs
      r2Probe_new := hr2probe
      retry_ack_threshold := Replies.retryAckThreshold_of_nonStream hns
      keepAlive_new := hka
      congRec_new_tim := fun _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      congRec_new_ack := fun _ _ _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      congRec_new_pmtu := fun _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      cwndBnd_new := fun hs => by rw [hns] at hs; cases hs
      eceTim_new := fun _ _ _ _ _ _ _ _ _ _ _ _ hpos => by rw [hno] at hpos; omega
      ecnResp_new := fun _ _ _ _ _ _ _ _ _ _ _ _ hs => by rw [hns] at hs; cases hs
      cwndRed_new_cong := fun _ _ _ _ _ _ _ _ _ _ _ hn => by rw [hnd] at hn; cases hn
      cwndRed_new_tim := fun _ _ _ _ _ _ _ _ hn => by rw [hnd] at hn; cases hn
      cwndRed_new_ece := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hn => by rw [hnd] at hn; cases hn
      sendUrg_new := hurg
      winUpd_new := hwu
      open_local_addr := hloc
      open_source_sel := fun _ _ _ _ _ _ _ _ hs => by rw [hsyn] at hs; cases hs
      open_refused := fun _ _ _ _ _ _ _ _ _ hi => by rw [hinit] at hi; cases hi
      push_new := fun _ hpos => by rw [hno] at hpos; omega
      ipFields_new := hipf
      recovery_round_ok := recoveryRoundOk_snoc_noStreamSend hLR.2.1 (fun y n h => by
        obtain ⟨rfl, _⟩ := Entry.sent.inj h.symm
        exact hns)
      lossRec7_ok := lossRec7_snoc_nonStream a tr x m hns hLR.2.2.2.2.2.2
      locAddr_new := hlocAddr
      sendData_new := fun hs => by rw [hns] at hs; cases hs
      isn_new := fun _ syn => by rw [hsyn] at syn; cases syn
      finAfter_new := fun hf => by rw [hfin] at hf; cases hf }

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
  have hnd := newData_replyRst net sIn t stamp held a
  have hka := keepAliveForm_replyRst net sIn t stamp held
  have hba := bareAck_replyRst net sIn t stamp held a
  obtain ⟨hrst, hsyn, -, hfin, -, -, -, -⟩ := replyRstTx_flags net sIn t stamp held
  have notProbe : isWindowProbe a tr (replyRstTx net sIn t stamp held).seg = false := by
    unfold isWindowProbe; rw [hka _, Bool.and_false, Bool.false_and]
  exact sentEndpointObl_nonStream net lcfg cfg a tr _ m (hss _) hsyn hfin (hnd _) hR1
    (r1ProbeAtSend_of_not_probe cfg a tr _ notProbe)
    (TcpLayerTopTimersSendEndpoint.r2ProbeAtSend_of_not_probe cfg a tr _ notProbe)
    hLR hloc hipf hlocAddr
    (fun keep => by rw [hka _] at keep; cases keep)
    (fun bare => by rw [hba _] at bare; cases bare)
    (fun norst => by rw [hrst] at norst; cases norst)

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
  have hnd := newData_rstTx net sIn t stamp held (tsval := tsval) a
  have hka := keepAliveForm_rstTx net sIn t stamp held (tsval := tsval)
  have hba := bareAck_rstTx net sIn t stamp held (tsval := tsval) a
  obtain ⟨hrst, hsyn, -, hfin, -, -, -, -⟩ := rstTx_flags net sIn t stamp held (tsval := tsval)
  have notProbe : isWindowProbe a tr (rstTx net sIn t stamp held (tsval := tsval)).seg = false := by
    unfold isWindowProbe; rw [hka _, Bool.and_false, Bool.false_and]
  exact sentEndpointObl_nonStream net lcfg cfg a tr _ m (hss _) hsyn hfin (hnd _) hR1
    (r1ProbeAtSend_of_not_probe cfg a tr _ notProbe)
    (TcpLayerTopTimersSendEndpoint.r2ProbeAtSend_of_not_probe cfg a tr _ notProbe)
    hLR hloc hipf hlocAddr
    (fun keep => by rw [hka _] at keep; cases keep)
    (fun bare => by rw [hba _] at bare; cases bare)
    (fun norst => by rw [hrst] at norst; cases norst)

end TcpLayerTopHandshakeSynRecvRstEndpoint
