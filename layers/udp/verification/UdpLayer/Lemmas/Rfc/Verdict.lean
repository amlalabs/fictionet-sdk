import UdpLayer.Lemmas.Rfc.Checksum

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

/-- A datagram whose header the receive rules find, with no acceptable
reading, is one the rules discard for some reason. -/
theorem verdict (ctx : Udp.RecvCtx) (src dst : fictionet_core.addresses.Address)
    (hA : SameIp src dst ctx.addrs)
    (hr : ctx.refuseNoChecksum = false) (ht : ctx.tunnelPorts = Udp.noTunnelPorts) (octets : Slice U8) :
    ∃ r, fictionet_proto_udp.datagram.read octets = ok r ∧
      match r with
      | .Err _ => (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
          ∃ e, Udp.RejectAllowed ctx (octs octets.val) e
      | .Ok d => d.octets.length ≤ octets.length ∧
          Udp.parseHeader (octs octets.val) = some (spec d.header) ∧
          Udp.LengthOk (octs octets.val) (spec d.header) ∧
          octs d.octets.val = Udp.datagramBytes (octs octets.val) (spec d.header) ∧
          ∀ o : Slice U8, o.val = d.octets.val → ∃ c, checksum_ok src dst o = ok c ∧
            (c = false → (∀ D, ¬ Udp.Receive ctx (octs octets.val) (.accept D)) ∧
              ∃ e, Udp.RejectAllowed ctx (octs octets.val) e) ∧
            (c = true → ctx.sourceInvalid = false →
              (∀ e, ¬ Udp.RejectAllowed ctx (octs octets.val) e) ∧
              ∀ D : Udp.Delivered, D.srcPort = Udp.replyPort (spec d.header).srcPort →
                D.dstPort = (spec d.header).dstPort →
                D.data = Udp.datagramData (octs octets.val) (spec d.header) →
                D.addrs = ctx.addrs →
                D.checksummed = (if (spec d.header).checksum = 0 then false else true) →
                D.specificDestination = ctx.specificDestination →
                Udp.SpecificDestinationValid ctx →
                Udp.Receive ctx (octs octets.val) (.accept D)) := by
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
    refine ⟨hdlen, hp, hlo, hoc, fun o ho => ?_⟩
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
      · rintro D ⟨h', hp', hl', -, hck, -⟩
        rw [hp] at hp'
        cases hp'
        apply hnot
        rcases hck with ⟨hz, hm', -⟩ | ⟨hz, hpm, -, -, -⟩
        · exact Or.inl ⟨hz, by rw [hbytes]; exact hm'⟩
        · exact Or.inr ⟨hz, (perm _).1 hpm⟩
      · by_cases hz : H.checksum = Udp.noChecksum
        · refine ⟨.zeroChecksumIPv6, H, hp, hz, fun hpm => hnot (Or.inr ⟨hz, (perm _).1 hpm⟩)⟩
        · refine ⟨.checksumMismatch, H, hp, hlo, hz, fun hm' => hnot (Or.inl ⟨hz, ?_⟩)⟩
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
          obtain ⟨h', hp', -, hz, hm'⟩ := he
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
          obtain ⟨h', hp', hz, -, hav⟩ := he
          rw [hp] at hp'; cases hp'
          rcases hyes with ⟨hz', -⟩ | ⟨-, h6⟩
          · exact hz' hz
          · exact hav (Or.inl h6)
        | noChecksumRefused =>
          obtain ⟨-, -, -, -, hrf⟩ := he
          simp [Udp.RefusesNoChecksum, hr] at hrf
        | invalidSource =>
          have : ctx.sourceInvalid = true := he
          rw [hs] at this; cases this
      · intro D h1 h2 h3 h4 h5 h6 h7
        refine ⟨H, hp, hlo, hs, ?_, h1, h2, h3, h4, h6, h7⟩
        rcases hyes with ⟨hz, hm'⟩ | ⟨hz, h6'⟩
        · refine Or.inl ⟨hz, hm', ?_⟩
          rw [h5]
          exact ite_eq_right_iff.mpr (fun h => absurd h hz)
        · refine Or.inr ⟨hz, (perm _).2 h6', Or.inl h6', ?_, ?_⟩
          · simp [Udp.RefusesNoChecksum, hr]
          · rw [h5]
            exact ite_eq_left_iff.mpr (fun h => absurd hz h)
  · obtain ⟨hno, hrej⟩ := hm
    refine ⟨?_, _, hrej ctx⟩
    rintro D ⟨h', hp', hl', -⟩
    exact hno ⟨h', hp', hl'⟩

end UdpLayerRfc
