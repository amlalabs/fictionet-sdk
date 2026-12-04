import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.SynRecv.Crossing.Agreed.RecvOkCrossing
import TcpLayer.Lemmas.PeerWsOffered
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # TcpLayerTopTimersRowEmitResidual: the agreement after an emitted segment

`agreedOk_after_emit_synAck`: a `<SYN,ACK>` keeps `AgreedOk` (RFC 7323 sections 2.2, 2.3,
3.2) when it carries Window Scale exactly while scaling is on, Timestamps exactly while they are
on, and the agreement's shifts and Snd.TS.OK are the ones the peer's SYNs fix: the shifts the
wanted receive shift and the clamped offer when scaling is on, zero when off; Timestamps only
after a SYN of the peer carried them. With crossed SYNs the only prior fact used is the old
agreement's Timestamps clause, when this `<SYN,ACK>` adds no Timestamps option. -/

open TcpProtoSpec
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

/-- `receive_shift_sync` outside SYN-SENT: the wanted shift with scaling on, zero with it off. -/
theorem rshift_on_off {st : fictionet_layer_tcp.conn.State} {sc : fictionet_layer_tcp.conn.Scaling}
    {v w : Nat}
    (h : v = (match st, sc with
       | .SynSent, _ => w
       | _, .On => w
       | _, .Off => 0))
    (hss : st ≠ .SynSent) :
    (sc = .On → v = w) ∧ (sc = .Off → v = 0) := by
  cases st <;> cases sc <;> simp_all

theorem agreedOk_after_emit_synAck {v : IpVersion} {r : Nat} {p : List Event} {a : Agreed} {tx : Tx}
    (scOn stOn : Bool)
    (hag : AgreedOk v r p a) (hsa : tx.seg.isSynAck = true)
    (hws_tx : tx.seg.wsValues.isEmpty = !scOn) (hts_tx : tx.seg.tsValues.isEmpty = !stOn)
    (hscale : scOn = TcpLayerTopInv.peerWsOffered (peerSyns p))
    (hon : scOn = true → a.rcvShift = r ∧
      ∃ ps ∈ peerSyns p, ∃ sc ∈ ps.wsValues, a.sndShift = effectiveShift sc)
    (hoff : scOn = false → a.rcvShift = 0 ∧ a.sndShift = 0)
    (htsok : a.tsOk = stOn)
    (hpeer_ts : stOn = true → (peerSyns p).any (fun s => !s.tsValues.isEmpty) = true) :
    AgreedOk v r (p ++ [.sent tx]) a := by
  by_cases hc : crossingSyns p = true
  · have hsyn : tx.seg.isSyn = true := by
      unfold Segment.isSynAck at hsa; exact (Bool.and_eq_true _ _ |>.mp hsa).1
    have hps : peerSyn (p ++ [.sent tx]) = peerSyn p := TcpLayerTopTimersSendRfc.peerSyn_snoc_sent p tx
    have hpss : peerSyns (p ++ [.sent tx]) = peerSyns p :=
      TcpLayerTopTimersSendRfc.peerSyns_snoc_sent p tx
    have hos : ourSyns (p ++ [.sent tx]) = ourSyns p ++ [tx.seg] := by
      rw [TcpLayerTopTimersSendRfc.ourSyns_snoc_sent, hsyn]; simp
    have hcs' : crossingSyns (p ++ [.sent tx]) = true := by
      unfold crossingSyns at hc ⊢
      rw [TcpLayerTopTimersSendRfc.rxs_snoc_sent, hos, List.any_append]
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hc ⊢
      exact ⟨Or.inl hc.1, hc.2⟩
    obtain ⟨hmss, hhs⟩ := hag
    obtain ⟨-, hts0⟩ := hhs (TcpLayerTopHandshakeSynRecvCrossingAgreed.handshakeSeen_of_crossingSyns hc)
    simp only [hc, ↓reduceIte] at hts0
    refine ⟨by rw [hps]; exact hmss, fun _ => ?_⟩
    simp only [hcs', ↓reduceIte]
    constructor
    · unfold windowScaleSeen
      rw [hpss, hos]
      obtain ⟨s0, hs0⟩ := TcpLayerTopPeerWsOffered.peerInitialSyn_of_crossing hc
      have hini : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = scOn := by
        rw [TcpLayerTopPeerWsOffered.initialWs_of_peerInitialSyn hs0, hscale,
          TcpLayerTopPeerWsOffered.peerWsOffered_of_peerInitialSyn hs0]
      by_cases hw : ((ourSyns p ++ [tx.seg]).any (fun s => !s.wsValues.isEmpty) &&
          (peerSyns p).any (fun s => !s.wsValues.isEmpty)) = true
      · simp only [hw, ↓reduceIte]
        rw [hini]
        cases h : scOn
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hoff h
        · simp only [↓reduceIte]
          exact hon h
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        have hsc : scOn = false := by
          cases h : scOn
          · rfl
          · exfalso; apply hw
            have hth : (peerSyns p).any (fun s => !s.wsValues.isEmpty) = true :=
              TcpLayerTopInv.any_of_peerWsOffered (hscale.symm.trans h)
            rw [h] at hws_tx
            simp [List.any_append, hth, hws_tx]
        split
        · exact hoff hsc
        · trivial
    · rw [hpss, hos]
      by_cases hb : ((peerSyns p).any (fun o => !o.tsValues.isEmpty) &&
          (ourSyns p ++ [tx.seg]).any (fun o => !o.tsValues.isEmpty)) = true
      · simp only [hb, ↓reduceIte]
        intro hinit
        cases hst : stOn
        · rw [hst] at hts_tx
          have hb' := hb
          simp [List.any_append, hts_tx] at hb'
          split at hts0
          · exact hts0 hinit
          · rename_i hneg
            exfalso; apply hneg
            simpa using hb'
        · rw [htsok, hst]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        split
        · rw [htsok]
          cases hst : stOn
          · rfl
          · exfalso; apply hb
            rw [hst] at hts_tx
            simp [List.any_append, hpeer_ts hst, hts_tx]
        · trivial
  · have hnc : crossingSyns p = false := by simpa using hc
    refine TcpLayerTopTimersRowEmitActive.agreedOk_after_emit_synAck_nonCrossing hag hsa hnc ?_ ?_
    · cases h : scOn
      · rw [h] at hws_tx
        exact Or.inl ⟨(hoff h).1, (hoff h).2, hws_tx⟩
      · rw [h] at hws_tx
        obtain ⟨h1, h2⟩ := hon h
        exact Or.inr ⟨h1, h2, by simp [hws_tx]⟩
    · cases h : stOn
      · rw [h] at hts_tx htsok
        exact Or.inl ⟨htsok, hts_tx⟩
      · rw [h] at hts_tx htsok
        exact Or.inr ⟨htsok, hpeer_ts h, by simp [hts_tx]⟩

end TcpLayerTopTimersRowEmitResidual
