import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

/-! # SYN-SENT: the option offers after a crossing `<SYN>`

RFC 7323 sections 2.2 and 3.2: in a simultaneous open, both SYNs offer the
options; window scaling is in effect only when both offered it, and
timestamps only when both offered them.

`crossingOffers_snoc_crossingSyn`: after a SYN-SENT row processes a crossing
initial `<SYN>` (the log gains `.received x`), the row it becomes meets
`TcpLayerTopDataGeneralEnvTrace.CrossingOffers`: every SYN we sent offered
window scaling (the SYN-SENT row's `syn_sent_syns`), and with timestamps on,
our SYN offered them and so did the peer's `<SYN>` (`x`, the first processed
peer SYN). This is the `crossing_offers` row clause for the row the crossing
creates.
-/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentCrossingOffers

open fictionet_layer_tcp

/-- The peer's SYNs after the first processed initial `<SYN>`: it is the
first one. -/
theorem peerSyns_snoc_initialSyn {p : List Event} {x : Rx} (hps : peerSyn p = none)
    (hinit : x.seg.isInitialSyn = true) (hproc : x.d.action = .process) :
    x.seg ∈ peerSyns (p ++ [.received x]) := by
  have none : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) = none := by
    rw [List.find?_eq_none]
    intro r member
    have quiet := List.find?_eq_none.mp hps r member
    unfold Segment.isInitialSyn
    cases syn : r.seg.header.flags.syn
    · simp
    · simp only [Segment.isSyn, syn, Bool.true_and] at quiet
      simp only [quiet, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  have first : (rxs (p ++ [.received x])).find?
      (fun r => r.seg.isInitialSyn && r.d.action == .process) = some x := by
    unfold rxs
    rw [List.filterMap_append, List.find?_append]
    unfold rxs at none
    rw [none]
    simp [Event.rx?, hinit, hproc]
  unfold peerSyns
  simp only [first, Option.map_some, List.filterMap_cons, List.filterMap_nil, id]
  cases (withPrefix (p ++ [.received x])).findSome? _ <;> simp

/-- The `crossing_offers` clause for the row a crossing `<SYN>` creates from a
SYN-SENT row (`row`, whose SYNs are `ourSyns p`). -/
theorem crossingOffers_snoc_crossingSyn {B E : Type} (row after : conn.Conn B E)
    (a : Agreed) (p : List Event) (x : Rx)
    (hsyns : ∀ s ∈ ourSyns p, s.wsValues = [row.agreed.receive_shift.val] ∧
      (!s.tsValues.isEmpty) = TcpLayerUser.connSynTimestampOffer row)
    (hps : peerSyn p = none)
    (hinit : x.seg.isInitialSyn = true) (hproc : x.d.action = .process)
    (hstamps : after.agreed.stamps = .On →
      TcpLayerUser.connSynTimestampOffer row = true ∧ (!x.seg.tsValues.isEmpty) = true) :
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers after a (p ++ [.received x]) := by
  intro _ crossing _
  unfold crossingSyns at crossing
  rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received] at crossing ⊢
  obtain ⟨s, member, -⟩ := List.any_eq_true.mp (Bool.and_eq_true _ _ |>.mp crossing).1
  obtain ⟨ws, ts⟩ := hsyns s member
  refine ⟨List.any_eq_true.mpr ⟨s, member, by simp [ws]⟩, fun on => ?_⟩
  obtain ⟨offered, peerTs⟩ := hstamps on
  exact ⟨List.any_eq_true.mpr ⟨x.seg, peerSyns_snoc_initialSyn hps hinit hproc, peerTs⟩,
    List.any_eq_true.mpr ⟨s, member, ts.trans offered⟩⟩

end TcpLayerTopHandshakeSynSentCrossingOffers
