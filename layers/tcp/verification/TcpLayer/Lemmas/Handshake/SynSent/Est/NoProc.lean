import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Recv

/-! # SYN-SENT: no acknowledgment sent before a processed arrival

Before the peer's SYN is processed this side has no RCV.NXT to acknowledge:
every segment it sends is an initial `<SYN>` or a reset (`SendRules`: a
segment without SYN or RST needs a synchronized connection, a SYN carrying
ACK needs the peer's SYN; RFC 9293 section 3.10.7.3).

`sentAcks_nil_of_noProc`: on such a log `sentAcks` is empty, under every
`Agreed` (the `hsa0` input of
`TcpLayerTopHandshakeSynSentEstFields.synAck_rcv_sync`).
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstNoProc

/-- Before a segment is processed, no ACK this side sent is on the log. -/
theorem sentAcks_nil_of_noProc (net : Network) (cfg : LocalConfig) (a : Agreed) :
    ∀ (p : List Event), (∀ pe ∈ withPrefix p, EventOk net cfg a pe) → NoProc p →
      ∀ b, sentAcks b p = [] := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _ b; rfl
  | append_singleton q e ih =>
    intro hev hnp b
    rw [TcpProtoSpec.Progress.withPrefix_append] at hev
    have hnpq : NoProc q := noProc_append_left hnp
    have hq := ih (fun pe hpe => hev pe (List.mem_append_left _ hpe)) hnpq b
    unfold sentAcks at hq ⊢
    rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, hq]
    cases e with
    | sent tx =>
      have hok := hev (q, .sent tx) (List.mem_append_right _ (List.mem_singleton_self _))
      have hsend : SendOk net cfg a q tx := hok.2.2.2.2.2.2
      have hps := peerSyn_none_of_noProc hnpq
      have hsy := TcpLayerTopHandshakeSynSentRecv.synced_false_of_peerSyn_none (a := a) hps
      have hcond : (tx.seg.header.flags.ack && !tx.seg.header.flags.rst) = false := by
        cases hr : tx.seg.header.flags.rst
        · cases hs : tx.seg.header.flags.syn
          · have h7 := (hsend.2.1.2.2.2.2.2.2.1 hs hr).1
            rw [hsy] at h7
            cases h7
          · cases ha : tx.seg.header.flags.ack
            · rfl
            · have h6 := (hsend.2.1.2.2.2.2.2.1 hs ha).1
              rw [hps] at h6
              cases h6
        · simp
      simp only [List.foldl_cons, List.foldl_nil]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    | _ => simp

#print axioms sentAcks_nil_of_noProc

end TcpLayerTopHandshakeSynSentEstNoProc
