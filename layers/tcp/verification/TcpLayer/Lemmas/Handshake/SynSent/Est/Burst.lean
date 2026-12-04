import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynShiftOn
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Ok
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.SynAckOfferedRowFacts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Fields.SynAckRxUrgentFloor
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: what the arrival agrees and moves

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN (SND.UNA = ISS, SND.NXT = ISS + 1, SEG.ACK = ISS + 1)
on a log with no processed arrival.

* `synAck_agreedOk`: `AgreedOk` of the `Agreed` the `<SYN,ACK>` fixes
  (`synAckSpecAgreed`; RFC 9293 section 3.7.1, RFC 7323 sections 2.2, 2.3,
  3.2), by `agreedOk_snoc_peerSyn`.
* `synAck_established`: the log after it is ESTABLISHED (the peer's SYN
  processed, our SYN acknowledged).
* `synAck_acksNew`: it acknowledges new data (our SYN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc sndState_agreed_noProc)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstBurst

private theorem any_eq_of_forall {α : Type} {l : List α} {f : α → Bool} {c : Bool}
    (hne : l ≠ []) (h : ∀ a ∈ l, f a = c) : l.any f = c := by
  cases c
  · rw [List.any_eq_false]; intro a ha hfa; rw [h a ha] at hfa; cases hfa
  · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨a, ha, h a ha⟩

private theorem ite14_val (sh : U8) : (if sh > 14#u8 then 14#u8 else sh).val = min sh.val 14 := by
  split <;> rename_i hc <;> scalar_tac

/-- `AgreedOk` of the `Agreed` a SYN-SENT `<SYN,ACK>` fixes: our SYNs are
initial `<SYN>`s offering the shift `r` and the row's Timestamps offer; the
MSS is the option's or the network's default, the shifts the Window Scale
outcome, Timestamps on exactly when both sides carry them. -/
theorem synAck_agreedOk {B E : Type} {p : List Event} {x : Rx} (v : IpVersion) (r : Nat)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8) (shift : U8) (seg : arrive.Seg)
    (hnp : NoProc p) (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hne : ourSyns p ≠ [])
    (hours : ∀ s ∈ ourSyns p, s.isInitialSyn = true ∧ s.wsValues = [r] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer c)
    (hmss : OptionChoice x.seg.mssValues (mss.map (·.val)))
    (hdef : TcpLayerTier1.peerSendMss c.incarnation.ends.network none = defaultSendMss v)
    (hwsH : ws.map (·.val) = x.seg.wsValues.head?)
    (hshift : shift.val = r)
    (hstamps : seg.stamps.isSome = !x.seg.tsValues.isEmpty) :
    AgreedOk v r (p ++ [.received x])
      (TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed c mss ws shift seg) := by
  have offerAny : (ourSyns p).any (fun o => !o.tsValues.isEmpty) =
      TcpLayerUser.connSynTimestampOffer c :=
    any_eq_of_forall hne (fun o ho => (hours o ho).2.2)
  refine TcpLayerTopHandshakeSynSentAgreedOk.agreedOk_snoc_peerSyn v r _ hnp hact hsyn hne
    (fun o ho => ⟨(hours o ho).1, (hours o ho).2.1, by rw [offerAny]; exact (hours o ho).2.2⟩)
    ?_ ?_ ?_
  · have h0 := TcpLayerTopHandshakeListenSynTrace.sendMss_of_decode v x.seg mss hsyn hmss
    unfold TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed
    revert h0 hmss
    cases mss with
    | none => intro _ h0; dsimp only; rw [hdef]; exact h0
    | some m => intro _ h0; exact h0
  · unfold TcpLayerTopHandshakeSynSentEstFields.synAckSpecAgreed
      TcpLayerTopHandshakeSynSentEstFacts.agreeWs
    cases hw : ws with
    | none =>
      rw [hw] at hwsH
      left
      exact ⟨List.head?_eq_none_iff.mp hwsH.symm, rfl, rfl⟩
    | some sh =>
      rw [hw] at hwsH
      right
      refine ⟨hshift, sh.val, List.mem_of_mem_head? (by rw [← hwsH]; rfl), ?_⟩
      show (if sh > 14#u8 then 14#u8 else sh).val = min sh.val maxShift
      rw [ite14_val]
      rfl
  · show (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) = _
    rw [offerAny, hstamps]

/-- After a `<SYN,ACK>` whose ACK acknowledges exactly our SYN, the log is
ESTABLISHED: the peer's SYN is processed and our SYN acknowledged. -/
theorem synAck_established {p : List Event} {x : Rx} (a a' : Agreed) (hnp : NoProc p)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true)
    (hackf : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1) :
    established a' (p ++ [.received x]) = true := by
  have hsa := (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a p hnp).2
  unfold established
  rw [TcpLayerTopHandshakeSynSentAgreedOk.peerSyn_snoc_syn hnp hact hsyn,
    TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a' := a') hnp hact hackf hiss hsa hnxt hak]
  rfl

/-- Such a `<SYN,ACK>` acknowledges new data: SND.UNA moves past our SYN. -/
theorem synAck_acksNew {p : List Event} {x : Rx} (a a' : Agreed) (hnp : NoProc p)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hiss : (sndState a p).iss = some (sndState a p).una)
    (hnxt : (sndState a p).nxt = (sndState a p).una + 1)
    (hak : x.seg.header.ack = (sndState a p).una + 1) :
    acksNew a' p x = true := by
  have hsa := (TcpLayerTopHandshakeSynSentEstFields.wnd_synAcked_noProc a p hnp).2
  unfold acksNew
  rw [TcpLayerTopHandshakeSynSentEstLog.sndState_synAck (a' := a') hnp hact hackf hiss hsa hnxt hak,
    ← sndState_agreed_noProc a a' p hnp]
  exact TcpLayerTopHandshakeSynSentEstKept.lt32_succ _

/-- After a processed `<SYN,ACK>` on a log with no processed arrival whose
SYNs are all initial `<SYN>`s, a lost SYN (`synLost`, RFC 5681 section 3.1)
means our initial SYN was sent more than once. -/
theorem synLost_synAck {p : List Event} {x : Rx} (hnp : NoProc p)
    (hinit : ∀ s ∈ ourSyns p, s.isInitialSyn = true)
    (hl : synLost (p ++ [.received x]) = true) :
    1 < ((ourSyns p).filter (·.isInitialSyn)).length := by
  have hsa : (ourSyns p).filter (·.isSynAck) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro s hs h
    have hi := hinit s hs
    simp only [Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
    simp only [Segment.isSynAck, hi.2, Bool.and_false, Bool.false_eq_true] at h
  have hn1 : (rxs p).filter (fun r => r.d.action == .process && r.seg.isInitialSyn) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.1
  have hn2 : (rxs p).filter (fun r => r.d.action == .process && r.seg.isSynAck) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hnp r hr h.1
  have hone : ∀ f : Rx → Bool, ([x].filter f).length ≤ 1 := by
    intro f
    simp only [List.filter_cons, List.filter_nil]
    split <;> simp
  unfold synLost at hl
  rw [TcpLayerTopHandshakePreEstRxTrace.ourSyns_snoc_rx, TcpLayerTopHandshakePreEstRxTrace.rxs_snoc_rx,
    List.filter_append, List.filter_append, hsa, hn1, hn2] at hl
  simp only [List.nil_append, List.length_nil, Bool.or_eq_true, decide_eq_true_eq] at hl
  rcases hl with ((h | h) | h) | h
  · exact h
  · omega
  · have := hone (fun r => r.d.action == .process && r.seg.isInitialSyn); omega
  · have := hone (fun r => r.d.action == .process && r.seg.isSynAck); omega

end TcpLayerTopHandshakeSynSentEstBurst

#print axioms TcpLayerTopHandshakeSynSentEstBurst.synAck_agreedOk
#print axioms TcpLayerTopHandshakeSynSentEstBurst.synAck_established
#print axioms TcpLayerTopHandshakeSynSentEstBurst.synAck_acksNew
#print axioms TcpLayerTopHandshakeSynSentEstBurst.synLost_synAck
