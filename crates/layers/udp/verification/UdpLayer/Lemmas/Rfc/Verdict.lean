import UdpLayer.Lemmas.Rfc.Checksum
import UdpLayer.Record.Clause.Proto

/-! # What IP hands up, in `rfc/udp`'s terms

`FromIp` and `arrival_ctx` read a datagram IP hands up as `rfc/udp`'s
arrival; `verdict`: a datagram whose header the receive rules find, with no
acceptable reading, is one they discard for some reason; `no_tunnel`: the
layer enables no zero-checksum tunnel port. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

/-- The arrival's IP header addresses are the translated ones. -/
def FromIp (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival) : Prop :=
  match src, dst with
  | .V4 s, .V4 d => a.source = octs s.val ∧ a.destination = octs d.val
  | .V6 s, .V6 d => a.source = octs s.val ∧ a.destination = octs d.val
  | _, _ => False

theorem arrival_ctx (src dst : fictionet_core.addresses.Address) (a : Udp.Host.Arrival)
    (h : FromIp src dst a) :
    ∃ A, SameIp src dst A ∧ a.ctx {} = some (a.ctxAt {} A) := by
  unfold Udp.Host.Arrival.ctx Udp.Host.Arrival.addrs Udp.Host.ipAddrsOf
  match src, dst, h with
  | .V4 s, .V4 d, ⟨hs, hd⟩ =>
    have l1 : a.source.length = 4 := by rw [hs]; simp
    have l2 : a.destination.length = 4 := by rw [hd]; simp
    refine ⟨.v4 a.source a.destination l1 l2, ⟨hs.symm, hd.symm⟩, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true ⟨l1, l2⟩)]
    rfl
  | .V6 s, .V6 d, ⟨hs, hd⟩ =>
    have l1 : a.source.length = 16 := by rw [hs]; simp
    have l2 : a.destination.length = 16 := by rw [hd]; simp
    refine ⟨.v6 a.source a.destination l1 l2, ⟨hs.symm, hd.symm⟩, ?_⟩
    rw [dite_eq_right_of_eq_false (eq_false (by omega)), dite_eq_left_of_eq_true (eq_true ⟨l1, l2⟩)]
    rfl

set_option quotPrecheck false in
/-- The spec's header for a translated header: its four fields read big-endian. -/
scoped notation:max "spec " h:max =>
  Udp.Header.mk (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.source h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.destination h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.length h)).val
    (core.num.U16.from_be_bytes (fictionet_proto_udp.udp.Header.checksum h)).val

theorem no_tunnel (port : Nat) : ¬ Udp.TunnelEnabled Udp.noTunnelPorts port := by
  simp [Udp.TunnelEnabled, Udp.TunnelPorts.modeAt, Udp.noTunnelPorts]

/-- What `datagram.read` found reading `octets` (whose octets `b` is), when
it found a header: its datagram `d` lies inside `octets`, the header and its
Length are the ones the receive rules read in `b`, `d`'s octets are the
datagram's, and `checksum_ok` on them decides between a discard and every
acceptable delivery. -/
structure ReadOk (ctx : Udp.RecvCtx) (src dst : fictionet_core.addresses.Address)
    (b : List UInt8) (octets : Slice U8) (d : fictionet_proto_udp.datagram.Datagram) : Prop where
  /-- The datagram lies inside the octets read. -/
  within : d.octets.length ≤ octets.length
  /-- The receive rules find its header. -/
  header : Udp.parseHeader b = some (spec d.header)
  /-- Its Length is consistent. -/
  length_ok : Udp.LengthOk b (spec d.header)
  /-- Its octets are the datagram's. -/
  bytes : octs d.octets.val = Udp.datagramBytes b (spec d.header)
  /-- `checksum_ok` on its octets: false, a discard the rules allow and no
  acceptance; true with a valid source, no discard and every acceptance of
  its meaning. -/
  checked : ∀ o : Slice U8, o.val = d.octets.val → ∃ c, checksum_ok src dst o = ok c ∧
    (c = false → (∀ D, ¬ Udp.Receive ctx b (.accept D)) ∧ ∃ e, Udp.RejectAllowed ctx b e) ∧
    (c = true → ctx.sourceInvalid = false →
      (∀ e, ¬ Udp.RejectAllowed ctx b e) ∧
      ∀ D : Udp.Delivered, D.srcPort = Udp.replyPort (spec d.header).srcPort →
        D.dstPort = (spec d.header).dstPort →
        D.data = Udp.datagramData b (spec d.header) →
        D.addrs = ctx.addrs →
        D.checksummed = (if (spec d.header).checksum = 0 then false else true) →
        D.specificDestination = ctx.specificDestination →
        Udp.SpecificDestinationValid ctx →
        Udp.Receive ctx b (.accept D))

/-- A datagram whose header the receive rules find, with no acceptable
reading, is one the rules discard for some reason. -/
theorem verdict (ctx : Udp.RecvCtx) (src dst : fictionet_core.addresses.Address)
    (hA : SameIp src dst ctx.addrs)
    (hr : ctx.refuseNoChecksum = false) (ht : ctx.tunnelPorts = Udp.noTunnelPorts) (octets : Slice U8) :
    ∃ r, fictionet_proto_udp.datagram.read octets = ok r ∧
      match r with
      | .Err _ => (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
          ∃ e, Udp.RejectAllowed ctx (octs octets.val) e
      | .Ok d => ReadOk ctx src dst (octs octets.val) octets d := by
  obtain ⟨r, hr', hm⟩ := UdpDatagram.read_rfc octets
  refine ⟨r, hr', ?_⟩
  rcases r with d | e
  · obtain ⟨hp, hlo, hoc, hdc⟩ := hm
    set H := spec d.header with hHdef
    have hlen : (octs d.octets.val).length = H.length := by
      rw [hoc, Udp.datagramBytes, List.length_take]
      exact Nat.min_eq_left hlo.2
    have hdlen : d.octets.length ≤ octets.length := by
      have := hlo.2
      rw [octs_length] at hlen this
      show d.octets.val.length ≤ octets.val.length
      omega
    refine {
      within := hdlen, header := hp, length_ok := hlo, bytes := hoc,
      checked := fun o ho => ?_ }
    have h8 : Udp.headerLen ≤ o.length := by
      have := hlo.1
      rw [octs_length] at hlen
      show Udp.headerLen ≤ o.val.length
      rw [ho]
      omega
    have hph : Udp.parseHeader (octs o.val) = some H := by
      rw [ho, hoc, Udp.datagramBytes, UdpDatagram.parseHeader_take _ _ hlo.1, hp]
    obtain ⟨c, hc, hiff⟩ := checksum_ok_spec src dst ctx.addrs hA o h8 H hph
    have hbytes : octs o.val = Udp.datagramBytes (octs octets.val) H := by rw [ho, hoc]
    have perm : ∀ port, Udp.ZeroChecksumPermitted ctx port ↔ ctx.addrs.isV6 = false := by
      intro port
      unfold Udp.ZeroChecksumPermitted
      rw [ht]
      simp only [no_tunnel, or_false]
    refine ⟨c, hc, fun hcf => ?_, fun hct hs => ?_⟩
    · have hnot : ¬ ((H.checksum ≠ Udp.noChecksum ∧
          H.checksum = Udp.transmittedChecksum (Udp.computedChecksum ctx.addrs (octs o.val))) ∨
          (H.checksum = Udp.noChecksum ∧ ctx.addrs.isV6 = false)) := by
        rw [← hiff, hcf]; simp
      refine ⟨?_, ?_⟩
      · intro D hD
        obtain ⟨h', hD⟩ := UdpClause.receive_accept_iff.mp hD
        have hp' := hD.header
        rw [hp] at hp'
        cases hp'
        apply hnot
        rcases hD.checksum with ⟨hz, hm', -⟩ | hz0
        · exact Or.inl ⟨hz, by rw [hbytes]; exact hm'⟩
        · exact Or.inr ⟨hz0.no_checksum, (perm _).1 hz0.permitted⟩
      · by_cases hz : H.checksum = Udp.noChecksum
        · refine ⟨.zeroChecksumIPv6, UdpClause.zeroChecksumIPv6_iff.2 ⟨H,
            { header := hp, no_checksum := hz,
              not_permitted := fun hpm => hnot (Or.inr ⟨hz, (perm _).1 hpm⟩) }⟩⟩
        · refine ⟨.checksumMismatch, UdpClause.checksumMismatch_iff.mpr ⟨H,
            { header := hp, length_ok := hlo, has_checksum := hz,
              mismatch := fun hm' => hnot (Or.inl ⟨hz, ?_⟩) }⟩⟩
          rw [hbytes]; exact hm'
    · have hyes := hiff.1 hct
      rw [hbytes] at hyes
      refine ⟨?_, ?_⟩
      · intro e he
        cases e with
        | truncatedHeader =>
          have : Udp.parseHeader (octs octets.val) = none := he
          rw [hp] at this; cases this
        | lengthBelowMinimum =>
          obtain ⟨h', hp', hl'⟩ := he
          rw [hp] at hp'; cases hp'; have := hlo.1; omega
        | lengthExceedsPayload =>
          obtain ⟨h', hp', hl'⟩ := he
          rw [hp] at hp'; cases hp'; have := hlo.2; omega
        | checksumMismatch =>
          obtain ⟨h', he⟩ := UdpClause.checksumMismatch_iff.mp he
          have hp' := he.header
          have hz := he.has_checksum
          have hm' := he.mismatch
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨-, e⟩ | ⟨e, -⟩
          · exact hm' e
          · exact hz e
        | zeroChecksumIPv6 =>
          obtain ⟨h', hp', hz, hpm⟩ := he
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨hz', -⟩ | ⟨-, h6⟩
          · exact hz' hz
          · exact hpm ((perm _).2 h6)
        | zeroChecksumAddresses =>
          obtain ⟨h', he⟩ := UdpClause.zeroChecksumAddresses_iff.mp he
          have hp' := he.header
          have hz := he.no_checksum
          have hav := he.addresses_invalid
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨hz', -⟩ | ⟨-, h6⟩
          · exact hz' hz
          · exact hav (Or.inl h6)
        | noChecksumRefused =>
          obtain ⟨h', he⟩ := UdpClause.noChecksumRefused_iff.mp he
          have hrf := he.refuses
          simp [Udp.RefusesNoChecksum, hr] at hrf
        | invalidSource =>
          have : ctx.sourceInvalid = true := he
          rw [hs] at this; cases this
      · intro D h1 h2 h3 h4 h5 h6 h7
        refine UdpClause.receive_accept_iff.mpr ⟨H,
          { header := hp, length_ok := hlo, source_valid := hs, checksum := ?_, src_port := h1,
            dst_port := h2, data := h3, addrs := h4, specific_destination := h6,
            specific_valid := h7 }⟩
        rcases hyes with ⟨hz, hm'⟩ | ⟨hz, h6'⟩
        · refine Or.inl ⟨hz, hm', ?_⟩
          rw [h5]
          exact ite_eq_right_iff.mpr (fun h => absurd h hz)
        · refine Or.inr
            { no_checksum := hz, permitted := (perm _).2 h6', addresses_valid := Or.inl h6',
              not_refused := ?_, unchecked := ?_ }
          · simp [Udp.RefusesNoChecksum, hr]
          · rw [h5]
            exact ite_eq_left_iff.mpr (fun h => absurd hz h)
  · obtain ⟨hno, hrej⟩ := hm
    refine ⟨?_, _, hrej ctx⟩
    intro D hD
    obtain ⟨h', hD⟩ := UdpClause.receive_accept_iff.mp hD
    exact hno ⟨h', hD.header, hD.length_ok⟩

end UdpLayerRfc
