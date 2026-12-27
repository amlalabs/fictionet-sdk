import TcpProtoSpec.Progress
import RfcFormTcpReading
import TcpProtoSpec.SendStream
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # SYN-SENT: the Agreed values a processed peer SYN fixes (`AgreedOk`)

A SYN-SENT connection has sent only initial `<SYN>` segments and processed no
segment (`NoProc p`). When the peer's `<SYN,ACK>` or crossing `<SYN>` is
processed (RFC 9293 section 3.10.7.3), the log's `AgreedOk` at that event
reads only that segment and our SYNs:

* SendMSS is the peer SYN's MSS option, or the default (RFC 9293 section 3.7.1);
* the shifts are the peer's Window Scale and ours when the peer offered one,
  else zero (RFC 7323 section 2.2; we always offer one in SYN-SENT);
* timestamps are on exactly when both SYNs carried them (RFC 7323 section 3.2).

`agreedOk_snoc_peerSyn` states this for any `Agreed` with those values. The
log facts it rests on: `peerSyn_snoc_syn`, `peerSyns_snoc_syn`,
`crossingSyns_snoc_syn`, `windowScaleSeen_snoc_syn`,
`crossingOptionsSettled_snoc_initialSyn`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakePreEstRxTrace (txs_snoc_rx rxs_snoc_rx ourSyns_snoc_rx)

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedOk

/-- No received segment of `p` is processed, so `find?` of a processed one is `none`. -/
private theorem find_process_none {p : List Event} (hp : NoProc p) (f : Rx → Bool) :
    (rxs p).find? (fun r => f r && r.d.action == .process) = none := by
  rw [List.find?_eq_none]
  intro r hr h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact hp r hr h.2

theorem peerSyn_snoc_syn {p : List Event} {x : Rx} (hp : NoProc p)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true) :
    peerSyn (p ++ [.received x]) = some x := by
  unfold peerSyn
  rw [rxs_snoc_rx, List.find?_append, find_process_none hp (fun r => r.seg.isSyn)]
  simp [hsyn, hact]

/-- Before any processed segment, no received segment is a crossed SYNACK. -/
private theorem crossingSynAck_noProc {p : List Event} (hp : NoProc p) (r : Rx) :
    crossingSynAck p r = false := by
  apply crossingSynAck_false_of_tests
  unfold crossingSynAckTests
  rw [find_process_none hp (fun r => r.seg.isInitialSyn)]
  cases (txs p).find? (·.seg.isInitialSyn) <;> rfl

theorem peerSyns_snoc_syn {p : List Event} {x : Rx} (hp : NoProc p)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true) :
    peerSyns (p ++ [.received x]) = [x.seg] := by
  have hnone : ∀ (f : List Event × Event → Option Segment),
      (∀ pe ∈ withPrefix p, f pe = none) → (withPrefix p).findSome? f = none :=
    fun f hf => List.findSome?_eq_none_iff.mpr hf
  unfold peerSyns
  dsimp only
  rw [Progress.withPrefix_append, List.findSome?_append, hnone _ ?side, rxs_snoc_rx, List.find?_append,
    find_process_none hp (fun r => r.seg.isInitialSyn)]
  · cases hi : x.seg.isInitialSyn with
    | true =>
      have hsa' : x.seg.isSynAck = false := by
        unfold Segment.isInitialSyn at hi; unfold Segment.isSynAck
        cases hf : x.seg.header.flags.ack <;> simp_all
      simp [hi, hact, hsa']
    | false =>
      have hsa' : x.seg.isSynAck = true := by
        unfold Segment.isInitialSyn at hi; unfold Segment.isSynAck; unfold Segment.isSyn at hsyn
        cases hf : x.seg.header.flags.ack <;> simp_all
      simp [hi, hsa', hact]
  case side =>
    intro pe hpe
    have hnp := noProc_of_mem_withPrefix hp hpe
    have hnp1 := noProc_fst_of_mem_withPrefix hp hpe
    cases he : pe.2 with
    | received r =>
      have hr : r.d.action ≠ .process := by
        rw [he] at hnp; exact noProc_snoc_received hnp
      simp [hr, crossingSynAck_noProc hnp1 r]
    | _ => rfl

theorem crossingSyns_snoc_syn {p : List Event} {x : Rx} (hp : NoProc p)
    (hact : x.d.action = .process) (hours : (ourSyns p).any (·.isInitialSyn) = true) :
    crossingSyns (p ++ [.received x]) = x.seg.isInitialSyn := by
  unfold crossingSyns
  rw [ourSyns_snoc_rx, hours, rxs_snoc_rx, List.any_append]
  have hno : (rxs p).any (fun r => r.seg.isInitialSyn && r.d.action == .process) = false := by
    rw [List.any_eq_false]
    intro r hr h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact hp r hr h.2
  simp [hno, hact]

theorem windowScaleSeen_snoc_syn {p : List Event} {x : Rx} (hp : NoProc p)
    (hact : x.d.action = .process) (hsyn : x.seg.isSyn = true) :
    windowScaleSeen (p ++ [.received x]) =
      ((ourSyns p).any (fun s => !s.wsValues.isEmpty) && !x.seg.wsValues.isEmpty) := by
  unfold windowScaleSeen
  rw [ourSyns_snoc_rx, peerSyns_snoc_syn hp hact hsyn]
  simp

theorem crossingOptionsSettled_snoc_initialSyn {p : List Event} {x : Rx} (hp : NoProc p)
    (hinit : x.seg.isInitialSyn = true)
    (hours : ∀ s ∈ ourSyns p, s.isInitialSyn = true) :
    crossingOptionsSettled (p ++ [.received x]) = false := by
  have hack : x.seg.header.flags.ack = false := by
    unfold Segment.isInitialSyn at hinit
    cases hf : x.seg.header.flags.ack <;> simp_all
  have hno_sa : (ourSyns p).any (·.isSynAck) = false := by
    rw [List.any_eq_false]
    intro s hs hsa
    have hi := hours s hs
    unfold Segment.isInitialSyn at hi; unfold Segment.isSynAck at hsa
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi hsa
    rw [hi.2] at hsa; cases hsa.2
  have hcas : crossingAckSeen (p ++ [.received x]) = false :=
    TcpProtoSpec.Progress.crossingAckSeen_false_of _ (fun r hr hpr => by
      rw [rxs_snoc_rx] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact absurd hpr (hp r hr)
      · rw [List.mem_singleton] at hr; subst hr; exact hack)
  unfold crossingOptionsSettled
  rw [hcas, ourSyns_snoc_rx, hno_sa]
  rfl


/-- The `Agreed` a processed peer SYN fixes satisfies `AgreedOk` at that event,
given our SYNs (all initial `<SYN>`s offering Window Scale `r`, timestamps on
all of them or none). -/
theorem agreedOk_snoc_peerSyn (v : IpVersion) (r : Nat) (a : Agreed)
    {p : List Event} {x : Rx} (hp : NoProc p) (hact : x.d.action = .process)
    (hsyn : x.seg.isSyn = true)
    (hne : ourSyns p ≠ [])
    (hours : ∀ s ∈ ourSyns p, s.isInitialSyn = true ∧ s.wsValues = [r] ∧
      (!s.tsValues.isEmpty) = (ourSyns p).any (fun o => !o.tsValues.isEmpty))
    (hmss : SendMss v x.seg a.sendMss)
    (hws : (x.seg.wsValues = [] ∧ a.rcvShift = 0 ∧ a.sndShift = 0) ∨
      (a.rcvShift = r ∧ ∃ sc ∈ x.seg.wsValues, a.sndShift = effectiveShift sc))
    (hts : a.tsOk = ((ourSyns p).any (fun o => !o.tsValues.isEmpty) && !x.seg.tsValues.isEmpty)) :
    AgreedOk v r (p ++ [.received x]) a := by
  have hours_init : (ourSyns p).any (·.isInitialSyn) = true := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨s, hs, (hours s hs).1⟩
  have hours_ws : (ourSyns p).any (fun s => !s.wsValues.isEmpty) = true := by
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact List.any_eq_true.mpr ⟨s, hs, by rw [(hours s hs).2.1]; rfl⟩
  have hours_ws_e : (ourSyns p).any (·.wsValues.isEmpty) = false := by
    rw [List.any_eq_false]; intro s hs h; rw [(hours s hs).2.1] at h; cases h
  have hours_ts_e : (ourSyns p).any (·.tsValues.isEmpty) =
      !(ourSyns p).any (fun o => !o.tsValues.isEmpty) := by
    cases hT : (ourSyns p).any (fun o => !o.tsValues.isEmpty) with
    | true =>
      rw [Bool.not_true, List.any_eq_false]; intro s hs h
      have := (hours s hs).2.2; rw [hT, h] at this; cases this
    | false =>
      rw [Bool.not_false]
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
      have := (hours s hs).2.2; rw [hT] at this
      exact List.any_eq_true.mpr ⟨s, hs, by simpa using this⟩
  refine ⟨fun ps hps => ?_, fun _ => ?_⟩
  · rw [peerSyn_snoc_syn hp hact hsyn] at hps
    obtain rfl := Option.some.inj hps
    exact hmss
  · dsimp only
    rw [peerSyns_snoc_syn hp hact hsyn, ourSyns_snoc_rx, crossingSyns_snoc_syn hp hact hours_init,
      windowScaleSeen_snoc_syn hp hact hsyn, hours_ws]
    cases hi : x.seg.isInitialSyn with
    | true =>
      have hset := crossingOptionsSettled_snoc_initialSyn hp hi (fun s hs => (hours s hs).1)
      simp only [↓reduceIte, hset, Bool.true_and, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_eq_true]
      refine ⟨?_, ?_⟩
      · split
        · rename_i hw
          rcases hws with ⟨he, -, -⟩ | ⟨h1, sc, hsc, h2⟩
          · rw [he] at hw; cases hw
          · have hc : (x.seg.isInitialSyn && !x.seg.wsValues.isEmpty) = true := by
              rw [hi, Bool.true_and]
              cases hx : x.seg.wsValues with
              | nil => simp [hx] at hsc
              | cons _ _ => rfl
            simp only [hc, ↓reduceIte]
            refine ⟨h1, ?_⟩
            exact ⟨x.seg, List.mem_singleton_self _, sc, hsc, h2⟩
        · trivial
      · split
        · rename_i hb
          intro _
          rw [hts]; simpa [Bool.and_comm] using hb
        · trivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false]
      refine ⟨?_, ?_⟩
      · rcases hws with ⟨he, h1, h2⟩ | ⟨h1, sc, hsc, h2⟩
        · exact Or.inl ⟨⟨h1, h2⟩, Or.inl (by simp [he])⟩
        · refine Or.inr ⟨h1, ?_, trivial⟩
          exact ⟨x.seg, List.mem_singleton_self _, sc, hsc, h2⟩
      · rw [hours_ts_e]
        cases hT : (ourSyns p).any (fun o => !o.tsValues.isEmpty) <;>
          cases hX : x.seg.tsValues.isEmpty <;> simp_all

end TcpLayerTopHandshakeSynSentAgreedOk
