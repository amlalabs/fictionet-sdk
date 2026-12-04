import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.SentAcks.SentAcksSnocReceived
import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.State
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser

/-! # TcpLayerTopCloseArriveTwRfc: ValidTraceUntimed and agreedOk after a TIME-WAIT arrival -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopCloseArriveRfc
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTwRfc

/-! ## Section 3: `ValidTraceUntimed`, `EndpointTraceUntimed`, and `NoPendingEndpointObligations` -/

private theorem acksSpent_snoc_received_tw (a : Agreed) (p : List Event) (r : Rx) :
    acksSpent a (p ++ [.received r]) = acksSpent a p := by
  unfold acksSpent; rw [withPrefix_snoc_tw, List.filter_append]; simp

private theorem txs_snoc_received_tw (p : List Event) (r : Rx) :
    txs (p ++ [.received r]) = txs p := by
  unfold txs; rw [List.filterMap_append]; simp [Event.tx?]

private theorem bytesSent_snoc_received_tw (p : List Event) (r : Rx) (t : Nat) :
    bytesSent (p ++ [.received r]) t = bytesSent p t := by
  unfold bytesSent; rw [txs_snoc_received_tw]

private theorem timesOk_snoc_tw (p : List Event) (e : Event)
    (hT : TimesOk p) (ht : ∀ ev ∈ p, ev.time ≤ e.time) :
    TimesOk (p ++ [e]) := by
  induction p with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨ht a (List.mem_cons_self ..), trivial⟩
    | cons b tl =>
      exact ⟨hT.1, ih hT.2 (fun ev hev => ht ev (List.mem_cons_of_mem _ hev))⟩

theorem agreedOk_snoc_nonProcess {v : IpVersion} {rShift : Nat} {p : List Event} {x : Rx} {a : Agreed}
    (hnp : x.d.action ≠ .process) (hncsa : crossingSynAck p x = false)
    (hAg : AgreedOk v rShift p a) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hns : x.seg.isSyn = false ∨ x.d.action ≠ .process := Or.inr hnp
  have hps := peerSyn_snoc_tw (p := p) hns
  have hpss := peerSyns_snoc_tw (p := p) hns hncsa
  have hos := ourSyns_snoc_received_tw p x
  have hcs := crossingSyns_snoc_tw (p := p) hns
  have hrxs : rxs (p ++ [.received x]) = rxs p ++ [x] := by
    simp [rxs, List.filterMap_append, Event.rx?]
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  have hcas : crossingAckSeen (p ++ [.received x]) = crossingAckSeen p :=
    TcpProtoSpec.Progress.crossingAckSeen_snoc_np p x hnp
  have hco : crossingOptionsSettled (p ++ [.received x]) = crossingOptionsSettled p := by
    unfold crossingOptionsSettled; rw [hcas, hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws, hco]
  exact hAg

theorem agreedOk_snoc_tw_nonSyn {v : IpVersion} {rShift : Nat} {p : List Event} {x : Rx} {a : Agreed}
    (hns : x.seg.isSyn = false)
    (hAg : AgreedOk v rShift p a)
    (hset : crossingSyns p = true → crossingOptionsSettled p = false → crossingAckSeen (p ++ [.received x]) = true →
      (windowScaleSeen p = false → a.rcvShift = 0 ∧ a.sndShift = 0) ∧
      ((!((peerSyns p).any (fun o => !o.tsValues.isEmpty) && (ourSyns p).any (fun o => !o.tsValues.isEmpty))) = true →
        a.tsOk = false)) :
    AgreedOk v rShift (p ++ [.received x]) a := by
  have hncsa : crossingSynAck p x = false := by
    have hns0 : x.seg.header.flags.syn = false := hns
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests Segment.isSynAck
    cases (txs p).find? (·.seg.isInitialSyn) <;>
      cases (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) <;> simp [hns0]
  have hps := peerSyn_snoc_tw (p := p) (Or.inl hns)
  have hpss := peerSyns_snoc_tw (p := p) (Or.inl hns) hncsa
  have hos := ourSyns_snoc_received_tw p x
  have hcs := crossingSyns_snoc_tw (p := p) (Or.inl hns)
  have hhs : handshakeSeen (p ++ [.received x]) = handshakeSeen p := by
    unfold handshakeSeen; rw [hps, hos]
  have hws : windowScaleSeen (p ++ [.received x]) = windowScaleSeen p := by
    unfold windowScaleSeen; rw [hpss, hos]
  unfold AgreedOk at hAg ⊢
  rw [hps, hhs, hpss, hos, hcs, hws]
  refine ⟨hAg.1, fun hseen => ?_⟩
  obtain ⟨hws_ag, hts_ag⟩ := hAg.2 hseen
  by_cases hcr : crossingSyns p = true
  · simp only [hcr, ↓reduceIte] at hws_ag hts_ag ⊢
    by_cases hco0 : crossingOptionsSettled p = true
    · have hco' : crossingOptionsSettled (p ++ [.received x]) = true := by
        unfold crossingOptionsSettled at hco0 ⊢
        rw [hos, hpss]
        simp only [Bool.or_eq_true] at hco0 ⊢
        rcases hco0 with hcas0 | hboth
        · left
          exact TcpProtoSpec.Progress.crossingAckSeen_mono_snoc p _ hcas0
        · exact Or.inr hboth
      simp only [hco0, hco', ↓reduceIte] at hws_ag hts_ag ⊢
      exact ⟨hws_ag, hts_ag⟩
    · have hco0f : crossingOptionsSettled p = false := by cases h0 : crossingOptionsSettled p <;> simp_all
      by_cases hco' : crossingOptionsSettled (p ++ [.received x]) = true
      · have hcas' : crossingAckSeen (p ++ [.received x]) = true := by
          unfold crossingOptionsSettled at hco0f hco'
          rw [hos, hpss] at hco'
          simp only [Bool.or_eq_false_iff] at hco0f
          simp only [hco0f.2, Bool.or_false] at hco'
          exact hco'
        obtain ⟨hw0, ht0⟩ := hset hcr hco0f hcas'
        simp only [hco', ↓reduceIte]
        constructor
        · by_cases hw : windowScaleSeen p = true
          · simp only [hw, ↓reduceIte] at hws_ag ⊢; exact hws_ag
          · have hwf : windowScaleSeen p = false := by cases h0 : windowScaleSeen p <;> simp_all
            simp only [hwf, Bool.false_eq_true, ↓reduceIte]; exact hw0 hwf
        · by_cases ht : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
              (ourSyns p).any (fun o => !o.tsValues.isEmpty)) = true
          · simp only [ht, ↓reduceIte] at hts_ag ⊢; exact hts_ag
          · have htf : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns p).any (fun o => !o.tsValues.isEmpty)) = false := by
              cases h0 : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
                (ourSyns p).any (fun o => !o.tsValues.isEmpty)) <;> simp_all
            simp only [htf, Bool.false_eq_true, ↓reduceIte]; exact ht0 (by simp [htf])
      · have hco'f : crossingOptionsSettled (p ++ [.received x]) = false := by
          cases h0 : crossingOptionsSettled (p ++ [.received x]) <;> simp_all
        simp only [hco0f, hco'f, Bool.false_eq_true, ↓reduceIte] at hws_ag hts_ag ⊢
        exact ⟨hws_ag, hts_ag⟩
  · have hcrf : crossingSyns p = false := by cases h0 : crossingSyns p <;> simp_all
    simp only [hcrf, Bool.false_eq_true, ↓reduceIte] at hws_ag hts_ag ⊢
    exact ⟨hws_ag, hts_ag⟩

theorem validTraceUntimed_snoc_tw {Secret : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (tolPpm : Nat)
    (a : Agreed) (p : List Event) (x : Rx)
    (hvu : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hports : ∀ y ∈ p.filterMap (fun e => match e with
      | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
      | .received r => some (r.seg.header.dstPort, r.seg.header.srcPort)
      | _ => none), y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (ht : ∀ ev ∈ p, ev.time ≤ x.t)
    (hne : ended p = false)
    (hnrst : awaitingRstClose p = false)
    (hnpab : pendingAbort a p = false)
    (hnla : lastAck a p = false)
    (htw_lt : x.t < twAnchor a p + 2 * mslMs)
    (hCap' : ∀ cap, (cfgOf secret).maxSndWndCap = some cap → (sndState a (p ++ [.received x])).maxWnd ≤ cap)
    (hAg' : AgreedOk net.version (cfgOf secret).rcvShiftWanted (p ++ [.received x]) a)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  rcases hvu with ⟨hPorts, hMms1, hMms2, hCap0, hPl1, hPl2, hTimes, hTsClk, hIsn, hAckCnt, hEvs⟩
  refine ⟨?_, hMms1, hMms2, fun cap hc => ⟨hCap' cap hc, (hCap0 cap hc).2⟩, hPl1, hPl2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ConnectionPortsOk at hPorts ⊢
    dsimp only at hPorts ⊢
    rw [List.filterMap_append]
    intro u hu v hv
    simp only [List.filterMap_cons, List.filterMap_nil, List.mem_append, List.mem_singleton] at hu hv
    rcases hu with hu | rfl <;> rcases hv with hv | rfl
    · exact hPorts u hu v hv
    · exact hports u hu
    · exact (hports v hv).symm
    · rfl
  · exact timesOk_snoc_tw p (.received x) hTimes ht
  · intro hag hany
    rw [txs_snoc_received_tw] at hany
    have h1 := hTsClk hag hany
    have hfn : bytesSent (p ++ [.received x]) = bytesSent p := by
      funext t0; exact bytesSent_snoc_received_tw p x t0
    rw [hfn]; exact h1
  · intro hne_syn
    rw [ourSyns_snoc_received_tw] at hne_syn
    exact hIsn hne_syn
  · refine ⟨?_, ?_⟩
    · intro n
      by_cases hn : n ≤ p.length
      · rw [TcpLayerTopDataRfc.take_snoc_of_le hn]; exact hAckCnt.1 n
      · have htk : (p ++ [Event.received x]).take n = p ++ [Event.received x] :=
          List.take_of_length_le (by simp; omega)
        rw [htk, acksSpent_snoc_received_tw]
        have hrxs : (rxs (p ++ [.received x])).length = (rxs p).length + 1 := by
          simp [rxs, List.filterMap_append, Event.rx?]
        rw [hrxs]
        have h0 := hAckCnt.1 p.length
        rw [List.take_length] at h0; omega
    · intro pe hpe
      rw [withPrefix_snoc_tw, List.mem_append, List.mem_singleton] at hpe
      rcases hpe with h1 | rfl
      · exact hAckCnt.2 pe h1
      · trivial
  · intro pe hpe
    rw [withPrefix_snoc_tw, List.mem_append, List.mem_singleton] at hpe
    rcases hpe with h1 | rfl
    · exact hEvs pe h1
    · refine ⟨hAg', hne,
        fun h => absurd h (by simp [hnrst]),
        fun h => absurd h (by simp [hnpab]),
        fun h _ => absurd h (by simp [hnla]),
        fun _ hge => absurd hge (Nat.not_le.mpr htw_lt),
        hrecv⟩

end TcpLayerTopCloseArriveTwRfc
