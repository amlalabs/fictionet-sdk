import TcpLayer.Lemmas.Close.Arrive.Tw.Rfc.ValidTrace
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.Rfc.HandshakeKept
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Rfc
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.PeerSyns
import TcpLayer.Lemmas.TsSynAckPrefix

/-! # What the peer's first SYN,ACK leaves of a passive handshake

An old SYN with a good ACK becomes the peer's first SYN,ACK (`peerSyns_snoc_first`). The options
stay as the peer's SYN settled them (`agreedOk_snoc_first`: RFC 7323 sections 2.2 and 3.2 ask what
some SYN segment of the peer carries), and so does what the endpoint reads of the handshake
(`handshakeKept_first`). `agreedOk_process` and `handshakeKept_process` say it of any segment
processed in SYN-RECEIVED. -/

open TcpProtoSpec
open TcpLayerTopDataRfcRx (rxs_snoc_received ourSyns_snoc_received)

set_option autoImplicit false

namespace TcpLayerOldSyn

variable {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx}

/-- The peer's first SYN,ACK leaves the agreement as it is. -/
theorem agreedOk_snoc_first (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) (noOwn : ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (taken : x.d.action = .process) (synAck : x.seg.isSynAck = true)
    {v : IpVersion} {r : Nat} (agreed : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.received x]) a := by
  have hasAck : x.seg.header.flags.ack = true := by
    simp only [Segment.isSynAck, Bool.and_eq_true] at synAck; exact synAck.2
  have known : (peerSyn p).isSome = true := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p waiting
  have first := peerSyn_snoc known x
  obtain ⟨crossing, ours, -⟩ := syns_snoc_ack (p := p) hasAck
  have uncrossed : crossingSyns p = false := by
    unfold crossingSyns
    rw [List.any_eq_false.mpr fun s member => by rw [noOwn s member]; decide, Bool.false_and]
  have theirs := peerSyns_snoc_first valid waiting noOwn taken synAck
  obtain ⟨mss, options⟩ := agreed
  refine ⟨by rw [first]; exact mss, fun seen => ?_⟩
  have options := options (by unfold handshakeSeen at seen ⊢; rw [← first, ← ours]; exact seen)
  dsimp only at options ⊢
  rw [crossing, ours, theirs]
  simp only [uncrossed, Bool.false_eq_true, ↓reduceIte, List.any_append, Bool.or_eq_true,
    List.mem_append] at options ⊢
  obtain ⟨scale, stamps⟩ := options
  refine ⟨?_, ?_⟩
  · rcases scale with ⟨off, theirs' | ours'⟩ | ⟨shift, ⟨ps, member, sc, inPs, eq⟩, ours'⟩
    · exact .inl ⟨off, .inl (.inl theirs')⟩
    · exact .inl ⟨off, .inr ours'⟩
    · exact .inr ⟨shift, ⟨ps, .inl member, sc, inPs, eq⟩, ours'⟩
  · rcases stamps with ⟨off, theirs' | ours'⟩ | ⟨on, theirs', ours'⟩
    · exact .inl ⟨off, .inl (.inl theirs')⟩
    · exact .inl ⟨off, .inr ours'⟩
    · exact .inr ⟨on, .inl theirs', ours'⟩

/-- The peer's first SYN,ACK leaves what the endpoint reads of the handshake as it is. -/
theorem handshakeKept_first (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived) (noOwn : ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (taken : x.d.action = .process) (synAck : x.seg.isSynAck = true)
    {v : IpVersion} {r : Nat} (agreed : AgreedOk v r p a) : HandshakeKept a p x := by
  have hasAck : x.seg.header.flags.ack = true := by
    simp only [Segment.isSynAck, Bool.and_eq_true] at synAck; exact synAck.2
  have known : (peerSyn p).isSome = true := TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr a p waiting
  have first := peerSyn_snoc known x
  obtain ⟨crossing, ours, -⟩ := syns_snoc_ack (p := p) hasAck
  have theirs := peerSyns_snoc_first valid waiting noOwn taken synAck
  refine ⟨first, crossing, ?_, ?_⟩
  · unfold tsOkNow handshakeSeen
    rw [first, ours, theirs, List.any_append]
    cases seen : (peerSyn p).isSome && !(ourSyns p).isEmpty
    · simp only [Bool.false_and]
    cases on : a.tsOk
    · simp only [Bool.and_false, Bool.false_and]
    have uncrossed : crossingSyns p = false := by
      unfold crossingSyns
      rw [List.any_eq_false.mpr fun s member => by rw [noOwn s member]; decide, Bool.false_and]
    have stamps := (agreed.2 seen).2
    simp only [uncrossed, Bool.false_eq_true, ↓reduceIte, on, Bool.true_eq_false, false_and,
      false_or, true_and] at stamps
    rw [stamps.1, Bool.true_or]
  · have none : (rxs p).filter (fun r => r.d.action == .process && r.seg.isSynAck) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r member
      obtain ⟨e, inLog, isRx⟩ := List.mem_filterMap.mp member
      cases e with
      | received r' =>
        obtain rfl := Option.some.inj isRx
        obtain ⟨before, after, split⟩ := List.append_of_mem inLog
        intro counted
        simp only [Bool.and_eq_true, beq_iff_eq] at counted
        have noAck := no_ack_processed valid waiting (q := before)
          (by rw [split]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid before after _) counted.1
        simp [Segment.isSynAck, noAck] at counted
      | _ => cases isRx
    unfold synLost
    rw [ours, rxs_snoc_received, List.filter_append, List.filter_append, none]
    have later : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hasAck]
    simp only [List.filter_cons, List.filter_nil, later, taken, synAck, Bool.and_false,
      beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      List.nil_append]
    rfl

/-- A segment with an ACK, processed in SYN-RECEIVED, leaves what the endpoint reads of the
handshake: without SYN as any later segment, with SYN as the peer's first SYN,ACK. -/
theorem handshakeKept_process (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived)
    (noOwn : x.seg.header.flags.syn = true → ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (hasAck : x.seg.header.flags.ack = true) (taken : x.d.action = .process)
    {v : IpVersion} {r : Nat} (agreed : AgreedOk v r p a) : HandshakeKept a p x := by
  cases syn : x.seg.header.flags.syn with
  | false => exact .of_no_syn syn
  | true =>
    exact handshakeKept_first valid waiting (noOwn syn) taken
      (by simp [Segment.isSynAck, syn, hasAck]) agreed

/-- Such a segment leaves the agreement as it is too. -/
theorem agreedOk_process (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (waiting : phase a p = .synReceived)
    (noOwn : x.seg.header.flags.syn = true → ∀ s ∈ ourSyns p, s.isInitialSyn = false)
    (hasAck : x.seg.header.flags.ack = true) (taken : x.d.action = .process)
    (settles : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible a p x)
    {v : IpVersion} {r : Nat} (agreed : AgreedOk v r p a) :
    AgreedOk v r (p ++ [.received x]) a := by
  cases syn : x.seg.header.flags.syn with
  | false => exact TcpLayerTopCloseArriveTwRfc.agreedOk_snoc_tw_nonSyn syn agreed settles
  | true =>
    exact agreedOk_snoc_first valid waiting (noOwn syn) taken
      (by simp [Segment.isSynAck, syn, hasAck]) agreed

/-- A connection that took the peer's SYN has no broadcast or multicast local address: such a SYN is
dropped (RFC 9293 section 3.9.2.3, `RecvOk`). -/
theorem not_group_of_peerSyn (valid : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (known : (peerSyn p).isSome = true) : net.localGroup = false := by
  obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp known
  obtain ⟨member, syn, taken⟩ := Handshake.peerSyn_mem found
  obtain ⟨e, inLog, isRx⟩ := List.mem_filterMap.mp member
  cases e with
  | received y' =>
    obtain rfl := Option.some.inj isRx
    obtain ⟨before, after, split⟩ := List.append_of_mem inLog
    have action := (EventOk.recv_ok (valid (before, .received y')
      (by rw [split]; exact TcpLayerTopTsSynAckPrefix.mem_withPrefix_mid before after _))).action
    cases group : net.localGroup
    · rfl
    · rw [syn, group, Bool.and_self, Bool.or_true, ite_eq_left rfl, taken] at action
      cases action
  | _ => cases isRx

end TcpLayerOldSyn
