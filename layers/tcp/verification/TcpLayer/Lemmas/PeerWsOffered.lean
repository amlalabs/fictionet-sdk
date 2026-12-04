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
import TcpLayer.Inv.TopInv.TaggedList

/-! # The peer's Window Scale offer read from its initial SYN (`TcpLayerTopPeerWsOffered`)

`peerSyns` holds at most one initial SYN of the peer, the first processed one
(`peerInitialSyn`); its other segment is a `<SYN,ACK>`. So the offer `peerWsOffered` reads is
the initial SYN's when there is one, and a Window Scale option on an initial SYN of
`peerSyns` is that SYN's (RFC 7323 section 2.2; the crossed `<SYN,ACK>`'s option is not
taken, rfc/tcp/DEVIATIONS.md). -/

open TcpProtoSpec
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopPeerWsOffered

/-- An initial SYN among the peer's SYN segments is its first processed initial SYN. -/
theorem peerInitialSyn_of_mem {p : List Event} {o : Segment} (ho : o ∈ peerSyns p)
    (hi : o.isInitialSyn = true) : peerInitialSyn p = some o := by
  unfold peerSyns at ho
  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false, id_eq] at ho
  obtain ⟨a, ha, hao⟩ := ho
  rcases ha with rfl | rfl
  · exact hao
  · -- the other segment is a `<SYN,ACK>`
    exfalso
    obtain ⟨pe, -, hpe⟩ := List.exists_of_findSome?_eq_some hao
    have hsa : o.isSynAck = true := by
      split at hpe
      · split at hpe
        · cases hpe; simp_all
        · cases hpe
      · cases hpe
    simp only [Segment.isSynAck, Segment.isInitialSyn, Bool.and_eq_true, Bool.not_eq_true'] at hsa hi
    exact absurd (hsa.2.symm.trans hi.2) (by decide)

/-- `peerWsOffered` of the peer's SYN segments reads the peer's initial SYN when there is
one. -/
theorem peerWsOffered_peerSyns (p : List Event) :
    peerWsOffered (peerSyns p) =
      match peerInitialSyn p with
      | some ps => !ps.wsValues.isEmpty
      | none => (peerSyns p).any (fun s => !s.wsValues.isEmpty) := by
  unfold peerWsOffered
  rw [← peerInitialSyn_eq_find]
  cases peerInitialSyn p <;> rfl

/-- A Window Scale option on an initial SYN of the peer is the offer `peerWsOffered` reads. -/
theorem peerWsOffered_of_initial {p : List Event}
    (h : (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = true) :
    peerWsOffered (peerSyns p) = true := by
  obtain ⟨o, ho, hq⟩ := List.any_eq_true.mp h
  obtain ⟨hi, hw⟩ := (Bool.and_eq_true _ _).mp hq
  rw [peerWsOffered_peerSyns, peerInitialSyn_of_mem ho hi]
  exact hw

/-- With a processed initial SYN of the peer, `peerWsOffered` is that SYN's offer. -/
theorem peerWsOffered_of_peerInitialSyn {p : List Event} {ps : Segment}
    (h : peerInitialSyn p = some ps) :
    peerWsOffered (peerSyns p) = !ps.wsValues.isEmpty := by
  rw [peerWsOffered_peerSyns, h]

/-- One peer SYN segment: its own offer. -/
theorem peerWsOffered_singleton (s : Segment) : peerWsOffered [s] = !s.wsValues.isEmpty := by
  unfold peerWsOffered
  cases h : s.isInitialSyn <;> simp [List.find?, h]

/-- With crossing SYNs the peer has a processed initial SYN. -/
theorem peerInitialSyn_of_crossing {p : List Event} (hc : crossingSyns p = true) :
    ∃ s0, peerInitialSyn p = some s0 := by
  unfold crossingSyns at hc
  obtain ⟨r, hr, hrp⟩ := List.any_eq_true.mp ((Bool.and_eq_true _ _).mp hc).2
  unfold peerInitialSyn
  cases hf : (rxs p).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
  | some r0 => exact ⟨r0.seg, rfl⟩
  | none => exact absurd hrp (List.find?_eq_none.mp hf r hr)

/-- A Window Scale option on an initial SYN of the peer's SYN segments is on its first processed
initial SYN. -/
theorem initialWs_of_peerInitialSyn {p : List Event} {s0 : Segment}
    (h : peerInitialSyn p = some s0) :
    (peerSyns p).any (fun o => o.isInitialSyn && !o.wsValues.isEmpty) = !s0.wsValues.isEmpty := by
  have hf : (peerSyns p).find? (·.isInitialSyn) = some s0 := by
    rw [← peerInitialSyn_eq_find]; exact h
  have hmem : s0 ∈ peerSyns p := List.mem_of_find?_eq_some hf
  have hi : s0.isInitialSyn = true := List.find?_some hf
  cases hw : s0.wsValues.isEmpty with
  | false => exact List.any_eq_true.mpr ⟨s0, hmem, by simp [hi, hw]⟩
  | true =>
    show _ = false
    apply List.any_eq_false.mpr
    intro o ho hq
    obtain ⟨hio, hwo⟩ := (Bool.and_eq_true _ _).mp hq
    have hs := peerInitialSyn_of_mem ho hio
    rw [h] at hs
    obtain rfl := Option.some.inj hs
    rw [hw] at hwo
    cases hwo

end TcpLayerTopPeerWsOffered
