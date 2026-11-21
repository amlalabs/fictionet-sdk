import UdpEngineSpec

/-! # The engine spec's datagrams on the wire

Spec-only facts; this file imports no translation. `datagramFor_encodes`:
the datagram the engine spec's `send` builds (`UdpSpec.datagramFor`) is an
allowed encoding under the UDP protocol spec (`Udp.Encodes`, RFC 768 and
RFC 8200 8.1): its header and data, its Length, and its checksum, which is
the transmitted form of the protocol spec's `computedChecksum`, or zero
when the send turned checksums off over IPv4; `send_encodes` for every send
`sendResult` accepts. Receiving: `checksum_matches` (the protocol spec's
checksum test is the engine spec's `sumChecks`), `validate_accepts` (a datagram
`validate` accepts is `AcceptAllowed` with the meaning the engine spec
delivers) and `validate_rejects` (one it discards may be discarded). -/

namespace UdpBridge

open UdpSpec (toU toU_toNat)

theorem be16_toU (x y : UdpSpec.Octet) : Udp.be16 (toU x) (toU y) = UdpSpec.word x y := rfl

/-- The IP addresses of a datagram from `s` to `d`, as the protocol spec's
pseudo-header takes them; none when the families differ. -/
def addrsOf : UdpSpec.Address → UdpSpec.Address → Option Udp.IpAddrs
  | .v4 s hs, .v4 d hd => some (.v4 (s.map toU) (d.map toU) (by simp [hs]) (by simp [hd]))
  | .v6 s hs, .v6 d hd => some (.v6 (s.map toU) (d.map toU) (by simp [hs]) (by simp [hd]))
  | _, _ => none

/-- The plain sum of the 16-bit words of octets on the wire, padded with a
zero octet (RFC 768): the sum `Wire.internetChecksum` folds. -/
def ws (b : Udp.Bytes) : Nat := (Wire.words16 (Udp.toWire b)).sum

/-- The protocol spec's checksum is the one's complement of the folded
plain sum. -/
theorem computed_eq (addrs : Udp.IpAddrs) (dg : Udp.Bytes) :
    Udp.computedChecksum addrs dg =
      65535 - Wire.foldCarries (ws (Udp.pseudoHeader addrs dg.length ++ Udp.zeroChecksumField dg)) :=
  rfl

theorem ws_append (a b : Udp.Bytes) (h : a.length % 2 = 0) : ws (a ++ b) = ws a + ws b := by
  simp only [ws, Udp.toWire, List.map_append]
  exact Wire.words16_sum_append _ _ (by simpa using h)

theorem ws_cons2 (p q : UInt8) (r : Udp.Bytes) : ws (p :: q :: r) = Udp.be16 p q + ws r := by
  show p.toNat * 256 + q.toNat + ws r = (0 * 256 + p.toNat) * 256 + q.toNat + ws r
  omega

/-- The words of octets on the wire add up to the engine spec's `words`. -/
theorem words_sum : ∀ l : List UdpSpec.Octet, ws (l.map toU) = UdpSpec.words l
  | [] => rfl
  | [a] => by
    have := toU_toNat a
    show (toU a).toNat * 256 + 0 = 256 * a.val
    omega
  | a :: b :: rest => by
    rw [List.map_cons, List.map_cons, ws_cons2, be16_toU, words_sum rest]
    rfl

theorem u16be_sum (n : Nat) (h : n < 65536) : ws (Udp.beBytes 2 n) = n := by
  simp only [ws, Udp.toWire, Udp.beBytes, Wire.beBytes, List.map_cons, List.map_nil, Wire.words16,
    List.sum_cons, List.sum_nil]
  show (Wire.byte (n / 256 ^ 1)).val * 256 + (Wire.byte (n / 256 ^ 0)).val + 0 = n
  rw [Wire.byte_val, Wire.byte_val]
  omega

/-- The pseudo-header adds the engine spec's `pseudoSum` (RFC 768,
RFC 8200 8.1): both families add the address words, 17 and the length. -/
theorem pseudo_sum (s d : UdpSpec.Address) (addrs : Udp.IpAddrs) (h : addrsOf s d = some addrs)
    (len : Nat) (hlen : len < 65536) :
    ws (Udp.pseudoHeader addrs len) = UdpSpec.pseudoSum s d len := by
  rcases s with ⟨so, hs⟩ | ⟨so, hs⟩ <;> rcases d with ⟨do', hd⟩ | ⟨do', hd⟩ <;>
    simp only [addrsOf, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · simp only [Udp.pseudoHeader, UdpSpec.pseudoSum, UdpSpec.Address.octets, List.append_assoc]
    rw [ws_append _ _ (by simp [hs]), ws_append _ _ (by simp [hd]),
      ws_append _ _ (by rfl), words_sum, words_sum, u16be_sum len hlen]
    have : ws [0, Udp.protocolNumber] = 17 := by decide
    omega
  · simp only [Udp.pseudoHeader, UdpSpec.pseudoSum, UdpSpec.Address.octets, List.append_assoc]
    rw [ws_append _ _ (by simp [hs]), ws_append _ _ (by simp [hd]),
      ws_append _ _ (by simp [Udp.beBytes]), words_sum, words_sum]
    have h4 : ws (Udp.beBytes 4 len) = len := by
      simp only [ws, Udp.toWire, Udp.beBytes, Wire.beBytes, List.map_cons, List.map_nil,
        Wire.words16, List.sum_cons, List.sum_nil]
      show (Wire.byte (len / 256 ^ 3)).val * 256 + (Wire.byte (len / 256 ^ 2)).val +
        ((Wire.byte (len / 256 ^ 1)).val * 256 + (Wire.byte (len / 256 ^ 0)).val + 0) = len
      rw [Wire.byte_val, Wire.byte_val, Wire.byte_val, Wire.byte_val]
      omega
    have : ws [0, 0, 0, Udp.protocolNumber] = 17 := by decide
    omega

/-- The datagram `send` builds is an allowed encoding of its ports and
data under the protocol spec, from its source to its destination, with
checksums on, or off over IPv4. -/
theorem datagramFor_encodes (c : UdpSpec.Send) (src : UdpSpec.Address) (addrs : Udp.IpAddrs)
    (haddrs : addrsOf src c.destination = some addrs) (hlen : c.payload.length + 8 ≤ 65535)
    (homit : c.checksum = true ∨ addrs.isV6 = false) :
    Udp.Encodes { addrs, checksumOff := !c.checksum }
      ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩
      ((UdpSpec.datagramFor c src).map toU) := by
  have hoct : ∀ (n : Nat) (h : n < 65536), (UdpSpec.octets ⟨n, h⟩).map toU = Udp.beBytes 2 n := by
    intro n h
    simp only [UdpSpec.octets, Udp.beBytes, Wire.beBytes, List.map_cons, List.map_nil,
      List.cons.injEq, and_true]
    constructor <;> apply UInt8.toNat_inj.mp <;> rw [toU_toNat] <;>
      exact ((Wire.byte_val _).trans (by dsimp only; omega)).symm
  obtain ⟨S, hS⟩ : ∃ S, S = UdpSpec.pseudoSum src c.destination (c.payload.length + 8) +
      c.binding.port.val + c.destinationPort.val + (c.payload.length + 8) +
      UdpSpec.words c.payload := ⟨_, rfl⟩
  refine ⟨c.binding.port.isLt, c.destinationPort.isLt, by simp [Udp.headerLen, Udp.maxLength]; omega,
    (if c.checksum then 65535 - S % 65535 else 0), ?_, ?_⟩
  · simp only [UdpSpec.datagramFor, List.map_append, Udp.layout, Udp.headerLen, List.length_map]
    rw [hoct, hoct, hoct, hoct]
    simp only [← hS]
    congr 3
    · rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · rw [Nat.mod_eq_of_lt (by split <;> omega)]
  · cases hc : c.checksum
    · right
      refine ⟨by simp [Udp.noChecksum], ?_⟩
      simp only [hc, Bool.false_eq_true, false_or] at homit
      exact ⟨rfl, Or.inl ⟨homit, by simp⟩⟩
    · left
      simp only [↓reduceIte]
      have hz : Udp.zeroChecksumField (Udp.layout ⟨c.binding.port.val, c.destinationPort.val,
          c.payload.map toU⟩ 0) = Udp.layout ⟨c.binding.port.val, c.destinationPort.val,
          c.payload.map toU⟩ 0 := by
        simp [Udp.zeroChecksumField, Udp.layout, Udp.beBytes, Wire.beBytes]; rfl
      have hl : (Udp.layout ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩ 0).length =
          c.payload.length + 8 := by
        simp [Udp.layout, Udp.beBytes, Udp.headerLen]; omega
      have hsum : ws (Udp.pseudoHeader addrs (c.payload.length + 8) ++
          Udp.layout ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩ 0) = S := by
        have hpe : (Udp.pseudoHeader addrs (c.payload.length + 8)).length % 2 = 0 := by
          cases addrs <;> simp_all [Udp.pseudoHeader, Udp.beBytes]
        rw [ws_append _ _ hpe, pseudo_sum src c.destination addrs haddrs _ (by omega)]
        simp only [Udp.layout, Udp.headerLen, List.append_assoc, List.length_map]
        rw [ws_append _ _ (by simp [Udp.beBytes]), ws_append _ _ (by simp [Udp.beBytes]),
          ws_append _ _ (by simp [Udp.beBytes]), ws_append _ _ (by simp [Udp.beBytes]),
          u16be_sum _ c.binding.port.isLt, u16be_sum _ c.destinationPort.isLt,
          u16be_sum _ (show 8 + c.payload.length < 65536 by omega), u16be_sum 0 (by decide),
          words_sum, hS]
        omega
      have hr : Udp.routingAddrs addrs [] = addrs := by cases addrs <;> rfl
      simp only [computed_eq, Udp.SendCtx.checksumAddrs, hr, hz, hl]
      rw [hsum, Wire.foldCarries_eq]
      simp only [Udp.transmittedChecksum]
      split <;> split <;> omega

/-- A send the spec's `sendResult` accepts fits the 16-bit Length field. -/
theorem accepted_fits (a : UdpSpec.State) (c : UdpSpec.Send) (x : UdpSpec.Address)
    (h : UdpSpec.sendResult a c = .ok x) : c.payload.length + 8 ≤ 65535 := by
  unfold UdpSpec.sendResult at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hf
          simp only [UdpSpec.fits, Bool.and_eq_true, decide_eq_true_eq] at hf
          have hll : UdpSpec.lengthLimit c.destination.isV4 c.options.length ≤ 65535 := by
            unfold UdpSpec.lengthLimit; split <;> omega
          omega
        · cases h

/-- An accepted send goes from an address of its destination's family:
a named source is checked (RFC 1122 4.1.3.6), and IP's GET_SRCADDR answers
one of the remote's family (`SourceSound`). -/
theorem accepted_family (a : UdpSpec.State) (hs : UdpSpec.SourceSound a.ip a.addresses)
    (c : UdpSpec.Send) (x : UdpSpec.Address) (h : UdpSpec.sendResult a c = .ok x) :
    UdpSpec.sameFamily x c.destination = true := by
  unfold UdpSpec.sendResult at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i y hy
        split at h
        · cases h
          unfold UdpSpec.chooseSource at hy
          split at hy
          · cases hy
          · split at hy
            · cases hy
            · split at hy
              · cases hy
              · rename_i hfam _
                cases hy
                simpa using hfam
          · split at hy
            · rename_i z hz
              cases hy
              exact (hs _ _ _ hz).2
            · cases hy
        · cases h

/-- The protocol-spec addresses exist for same-family endpoints, and are
IPv6 exactly when the destination is. -/
theorem addrsOf_some (s d : UdpSpec.Address) (h : UdpSpec.sameFamily s d = true) :
    ∃ addrs, addrsOf s d = some addrs ∧ addrs.isV6 = !d.isV4 := by
  rcases s with ⟨so, hs⟩ | ⟨so, hs⟩ <;> rcases d with ⟨do', hd⟩ | ⟨do', hd⟩ <;>
    simp_all [UdpSpec.sameFamily, UdpSpec.Address.isV4, addrsOf, Udp.IpAddrs.isV6]

/-- Every datagram the engine spec sends is an allowed encoding under the
protocol spec (RFC 768, RFC 8200 8.1), with the checksum the send asked for:
the ports and data of the send, from the source `sendResult` chose to its
destination. -/
theorem send_encodes (a : UdpSpec.State) (hs : UdpSpec.SourceSound a.ip a.addresses)
    (c : UdpSpec.Send) (x : UdpSpec.Address) (h : UdpSpec.sendResult a c = .ok x) :
    ∃ addrs, addrsOf x c.destination = some addrs ∧
      Udp.Encodes { addrs, checksumOff := !c.checksum }
        ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩
        ((UdpSpec.outgoing c x).bytes.map toU) := by
  obtain ⟨addrs, ha, hv6⟩ := addrsOf_some x c.destination (accepted_family a hs c x h)
  refine ⟨addrs, ha, datagramFor_encodes c x addrs ha (accepted_fits a c x h) ?_⟩
  cases hc : c.checksum
  · right
    have hv4 : c.destination.isV4 = true := by
      unfold UdpSpec.sendResult at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hcr
          simp only [hc, true_and, Bool.not_eq_false] at hcr
          simpa using hcr
    rw [hv6, hv4]; rfl
  · left; rfl

/-- RFC 8085 5.1: "A UDP sender SHOULD NOT use a source port value of zero."
Every datagram the engine spec sends from an endpoint whose port is not zero
is the recommended encoding; no bind gives port zero
(`UdpSpec.bind_port_nonzero`), and every send goes out from a bound endpoint
(`UdpSpec.send_from_binding`). -/
theorem send_encodes_recommended (a : UdpSpec.State)
    (hs : UdpSpec.SourceSound a.ip a.addresses) (c : UdpSpec.Send) (x : UdpSpec.Address)
    (h : UdpSpec.sendResult a c = .ok x) (port : c.binding.port.val ≠ 0) :
    ∃ addrs, addrsOf x c.destination = some addrs ∧
      Udp.EncodesRecommended { addrs, checksumOff := !c.checksum }
        ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩
        ((UdpSpec.outgoing c x).bytes.map toU) := by
  obtain ⟨addrs, ha, he⟩ := send_encodes a hs c x h
  exact ⟨addrs, ha, he, port⟩

/-- The protocol-spec addresses exist only for same-family endpoints, and
are IPv6 exactly when the source is. -/
theorem addrsOf_family {s d : UdpSpec.Address} {addrs : Udp.IpAddrs}
    (h : addrsOf s d = some addrs) :
    UdpSpec.sameFamily s d = true ∧ addrs.isV6 = !s.isV4 := by
  cases s <;> cases d <;> simp only [addrsOf, reduceCtorEq, Option.some.injEq] at h <;>
    subst h <;> exact ⟨rfl, rfl⟩

/-! ## Receiving -/


/-- The receiver's checksum test: the protocol spec's `ChecksumMatches`
(the field is the transmitted checksum of the datagram with its field
zeroed) is the engine spec's `sumChecks` (the sum with the field in place
is a multiple of 65535) for a nonzero field (RFC 768, RFC 1122 4.1.3.4:
"zero and 65535 are equivalent in 1's complement arithmetic"). -/
theorem checksum_matches (ctx : Udp.RecvCtx) (s d : UdpSpec.Address)
    (hctx : addrsOf s d = some ctx.addrs) (l : List UdpSpec.Octet) (h : UdpSpec.Header)
    (hh : UdpSpec.header l = some h) (h8 : 8 ≤ h.length) (hl : h.length ≤ l.length)
    (hc : h.checksum ≠ 0) :
    Udp.ChecksumMatches ctx (l.map toU) h ↔ UdpSpec.sumChecks s d (l.take h.length) h.length := by
  match l, hh with
  | a :: b :: c :: e :: f :: g :: x :: y :: rest, hh =>
    simp only [UdpSpec.header_eight, Option.some.injEq] at hh
    subst hh
    obtain ⟨k, hk⟩ : ∃ k, UdpSpec.word f g = k + 8 := ⟨UdpSpec.word f g - 8, by simp at h8; omega⟩
    simp only at hl hc
    have hkr : k ≤ rest.length := by simp at hl; omega
    have hlen16 : k + 8 < 65536 := by
      have := f.isLt; have := g.isLt; simp only [UdpSpec.word_val] at hk; omega
    have hw : UdpSpec.word x y < 65536 := by
      have := x.isLt; have := y.isLt; simp only [UdpSpec.word_val]; omega
    have hD : Udp.datagramBytes ((a :: b :: c :: e :: f :: g :: x :: y :: rest).map toU)
        (⟨UdpSpec.word a b, UdpSpec.word c e, UdpSpec.word f g, UdpSpec.word x y⟩ : Udp.Header) =
        toU a :: toU b :: toU c :: toU e :: toU f :: toU g :: toU x :: toU y ::
          (rest.take k).map toU := by
      simp [Udp.datagramBytes, hk, List.map_take]
    have hT : (a :: b :: c :: e :: f :: g :: x :: y :: rest).take (UdpSpec.word f g) =
        a :: b :: c :: e :: f :: g :: x :: y :: rest.take k := by
      rw [hk]; simp
    have hZ : Udp.zeroChecksumField (toU a :: toU b :: toU c :: toU e :: toU f :: toU g :: toU x ::
        toU y :: (rest.take k).map toU) =
        toU a :: toU b :: toU c :: toU e :: toU f :: toU g :: 0 :: 0 :: (rest.take k).map toU := by
      simp [Udp.zeroChecksumField]
    have hDl : (toU a :: toU b :: toU c :: toU e :: toU f :: toU g :: toU x :: toU y ::
        (rest.take k).map toU).length = k + 8 := by
      simp; omega
    have hpe : (Udp.pseudoHeader ctx.addrs (k + 8)).length % 2 = 0 := by
      cases ha : ctx.addrs <;> simp_all [Udp.pseudoHeader, Udp.beBytes]
    have hz0 : Udp.be16 0 0 = 0 := rfl
    unfold Udp.ChecksumMatches UdpSpec.sumChecks
    rw [computed_eq, hD, hDl, hZ, hT, hk, ws_append _ _ hpe, pseudo_sum s d ctx.addrs hctx _ hlen16,
      Wire.foldCarries_eq]
    simp only [ws_cons2, be16_toU, hz0, UdpSpec.words, words_sum]
    simp only [Udp.transmittedChecksum]
    split <;> split <;> omega

/-- What IP tells UDP about a datagram, as the protocol spec's receive
context: its addresses, whether its source is invalid, whether the receiver
refuses datagrams without a checksum, its specific destination, the
receiving host's addresses (`addresses`) and IP's directed-broadcast
verdict. The source is invalid (RFC 1122 4.1.3.6, 3.2.1.3) when UDP
recognizes it as such from the address alone (`UdpSpec.invalidSource`) or
IP's classification does (`invalid`, the one `UdpSpec.FromIp` takes). -/
def recvCtx (p : UdpSpec.Datagram) (refuse : Bool) (addrs : Udp.IpAddrs)
    (addresses : List UdpSpec.Address := []) (invalid : UdpSpec.Address → Bool := fun _ => false) :
    Udp.RecvCtx :=
  { addrs, sourceInvalid := UdpSpec.invalidSource p.source || invalid p.source,
    refuseNoChecksum := refuse,
    specificDestination := p.specificDestination.octets.map toU,
    interfaceAddresses := addresses.map (fun a => a.octets.map toU),
    destinationIsBroadcast := p.directedBroadcast }

/-- What the engine spec delivers for a datagram with header `h`, as the
protocol spec's `Delivered`. -/
def delivered (p : UdpSpec.Datagram) (h : UdpSpec.Header) (addrs : Udp.IpAddrs) : Udp.Delivered :=
  { srcPort := Udp.replyPort h.srcPort, dstPort := h.dstPort,
    data := (UdpSpec.received p h).payload.map toU, addrs,
    checksummed := decide (h.checksum ≠ 0),
    specificDestination := p.specificDestination.octets.map toU }

/-- Every datagram the engine spec's `validate` accepts, the protocol spec
allows accepting, with the meaning the engine spec delivers (RFC 768,
RFC 8200 8.1, RFC 1122 4.1.3.4 to 4.1.3.6). `hip`: IP does not find the
source invalid (`UdpSpec.FromIp`), so with UDP's own test the source is
valid under the whole of RFC 1122 4.1.3.6. `SpecificDestinationValid` is
IP's fact about the specific destination it passes up. -/
theorem validate_accepts (refuse : Bool) (p : UdpSpec.Datagram) (h : UdpSpec.Header)
    (hv : UdpSpec.validate refuse p = .ok h) (addrs : Udp.IpAddrs)
    {addresses : List UdpSpec.Address} {invalid : UdpSpec.Address → Bool}
    (ha : addrsOf p.source p.destination = some addrs)
    (hip : invalid p.source = false)
    (hsd : Udp.SpecificDestinationValid (recvCtx p refuse addrs addresses invalid)) :
    Udp.AcceptAllowed (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU)
      (delivered p h addrs) := by
  have hlen := UdpSpec.validated_length _ _ _ hv
  have hck := UdpSpec.validated_checksum _ _ _ hv
  obtain ⟨-, h6⟩ := addrsOf_family ha
  unfold UdpSpec.validate at hv
  split at hv
  · cases hv
  split at hv
  · cases hv
  split at hv
  · cases hv
  rename_i hinv
  split at hv
  · cases hv
  rename_i h0 hh0
  split at hv
  · cases hv
  have hsrc : (recvCtx p refuse addrs addresses invalid).sourceInvalid = false := by
    simp only [recvCtx, Bool.or_eq_false_iff]
    exact ⟨by simpa using hinv, hip⟩
  have common : ∀ (hc : (h0.checksum ≠ 0 ∧ Udp.ChecksumMatches (recvCtx p refuse addrs addresses invalid)
        (p.bytes.map toU) h0 ∧ decide (h0.checksum ≠ 0) = true) ∨
      (h0.checksum = 0 ∧ Udp.ZeroChecksumPermitted (recvCtx p refuse addrs addresses invalid) h0.dstPort ∧
        Udp.ZeroChecksumAddressesValid (recvCtx p refuse addrs addresses invalid) h0.dstPort ∧
        Udp.RefusesNoChecksum (recvCtx p refuse addrs addresses invalid) = false ∧
        decide (h0.checksum ≠ 0) = false)),
      h = h0 →
      Udp.AcceptAllowed (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU)
        (delivered p h addrs) := by
    intro hc he
    subst he
    refine ⟨h, hh0, ⟨by simp [Udp.headerLen]; omega,
      by simp; omega⟩, hsrc, ?_, rfl, rfl, ?_, rfl, rfl, hsd⟩
    · simpa [Udp.noChecksum, delivered] using hc
    · simp [delivered, UdpSpec.received, Udp.datagramData, Udp.datagramBytes,
        Udp.headerLen, List.map_take, List.map_drop]
  have hv4fam : p.source.isV4 = true → addrs.isV6 = false := by
    intro h4
    rw [h6, h4]; rfl
  split at hv
  · rename_i hz
    split at hv
    · cases hv
    rename_i hr
    cases hv
    have h4' : p.source.isV4 = true := by
      rcases hck with hne | h4
      · exact absurd hz hne
      · exact h4
    exact common (Or.inr ⟨hz, Or.inl (hv4fam h4'), Or.inl (hv4fam h4'),
      by simp [Udp.RefusesNoChecksum, recvCtx, hr], by simp [hz]⟩) rfl
  · rename_i hz
    split at hv
    · rename_i hs
      cases hv
      have hl8 := hlen
      have hm := (checksum_matches (recvCtx p refuse addrs addresses invalid) p.source p.destination
        ha p.bytes h hh0 hl8.1 hl8.2 hz).mpr hs
      exact common (Or.inl ⟨hz, hm, by simp [hz]⟩) rfl
    · cases hv

/-- The standard log of a discard: every discard is counted under its
reason, and the zero-checksum ones under their own count, apart from the
rest (RFC 6936 section 4 item 9). -/
def logged (e : UdpSpec.DropReason) : Bool := decide (e ≠ .ipv6ZeroChecksum)

/-- The zero-checksum log of a discard (RFC 8200 8.1 "should log the error"):
the count `ipv6ZeroChecksum`. -/
def zeroLogged (e : UdpSpec.DropReason) : Bool := decide (e = .ipv6ZeroChecksum)

/-- Every datagram the engine spec's `validate` discards, the protocol spec
allows discarding (RFC 768, RFC 8200 8.1, RFC 1122 4.1.3.4 and 4.1.3.6), and
the discard is the recommended one: an IPv6 zero checksum is logged, under
its own count, whatever reason the protocol spec's rules give the discard
(`Udp.ReceiveRecommended`; RFC 8200 8.1, RFC 6936 section 4 items 8 and 9). -/
theorem validate_rejects (refuse : Bool) (p : UdpSpec.Datagram) (e : UdpSpec.DropReason)
    (hv : UdpSpec.validate refuse p = .error e) (addrs : Udp.IpAddrs)
    {addresses : List UdpSpec.Address} {invalid : UdpSpec.Address → Bool}
    (ha : addrsOf p.source p.destination = some addrs) :
    ∃ re, Udp.ReceiveRecommended (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU)
      (.reject re (logged e) (zeroLogged e)) := by
  obtain ⟨hfam, h6⟩ := addrsOf_family ha
  have counted := UdpSpec.validate_ipv6_zero_iff refuse p hfam
  have zeroErr : Udp.ZeroChecksumError (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU) ↔
      (p.source.isV4 = false ∧ UdpSpec.zeroChecksumField p.bytes = true) := by
    rw [UdpSpec.zeroChecksumField_iff]
    constructor
    · rintro ⟨h, hp, hz, hv6, -⟩
      have h6' : addrs.isV6 = true := hv6
      rw [h6] at h6'
      exact ⟨by simpa using h6', h, hp, hz⟩
    · rintro ⟨h4, h, hp, hz⟩
      refine ⟨h, hp, hz, ?_, fun ht => Bool.false_ne_true ht⟩
      show addrs.isV6 = true
      rw [h6, h4]; rfl
  have reason : ∃ re, Udp.RejectAllowed (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU) re ∧
      (re = .zeroChecksumIPv6 → e = .ipv6ZeroChecksum) := by
    have rej : ∀ re, Udp.RejectAllowed (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU) re →
        (re = .zeroChecksumIPv6 → e = .ipv6ZeroChecksum) →
        ∃ re, Udp.RejectAllowed (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU) re ∧
          (re = .zeroChecksumIPv6 → e = .ipv6ZeroChecksum) :=
      fun re h i => ⟨re, h, i⟩
    unfold UdpSpec.validate at hv
    split at hv
    · rename_i hf
      exact absurd hfam hf
    split at hv
    · rename_i hc
      cases hv
      obtain ⟨h, hp, hz⟩ := (UdpSpec.zeroChecksumField_iff _).mp hc.2
      refine rej .zeroChecksumIPv6 ⟨h, hp, hz, ?_⟩ (fun _ => rfl)
      rintro (h4 | ht)
      · have h4' : addrs.isV6 = false := h4
        rw [h6, hc.1] at h4'
        cases h4'
      · exact Bool.false_ne_true ht
    rename_i hnz
    split at hv
    · rename_i hinv
      refine rej .invalidSource ?_ (fun h => by cases h)
      show (recvCtx p refuse addrs addresses invalid).sourceInvalid = true
      simp [recvCtx, hinv]
    split at hv
    · rename_i hn
      exact rej .truncatedHeader hn (fun h => by cases h)
    rename_i h0 hh0
    have hp := hh0
    split at hv
    · rename_i hl
      rcases hl with hl | hl
      · exact rej .lengthBelowMinimum ⟨h0, hp, by simp [Udp.headerLen]; omega⟩ (fun h => by cases h)
      · exact rej .lengthExceedsPayload ⟨h0, hp, by simp; omega⟩ (fun h => by cases h)
    rename_i hl
    change ¬ (h0.length < 8 ∨ p.bytes.length < h0.length) at hl
    split at hv
    · rename_i hz
      have h4 : p.source.isV4 = true := by
        cases h4 : p.source.isV4
        · exact absurd ⟨h4, (UdpSpec.zeroChecksumField_iff _).mpr ⟨h0, hh0, hz⟩⟩ hnz
        · rfl
      have hv4 : addrs.isV6 = false := by rw [h6, h4]; rfl
      split at hv
      · rename_i hr
        exact rej .noChecksumRefused ⟨h0, hp, by simp [Udp.noChecksum, hz],
          Or.inl (by simpa [recvCtx] using hv4), by simp [Udp.RefusesNoChecksum, recvCtx, hv4, hr]⟩
          (fun h => by cases h)
      · cases hv
    · rename_i hz
      split at hv
      · cases hv
      · rename_i hs
        have hl' : 8 ≤ h0.length ∧ h0.length ≤ p.bytes.length := by omega
        refine rej .checksumMismatch ⟨h0, hp, ⟨by simp [Udp.headerLen]; omega,
          by simp; omega⟩, by simpa [Udp.noChecksum] using hz, fun hm => hs ?_⟩ (fun h => by cases h)
        exact (checksum_matches (recvCtx p refuse addrs addresses invalid) p.source p.destination ha
          p.bytes h0 hh0 hl'.1 hl'.2 hz).mp hm
  obtain ⟨re, hra, hre⟩ := reason
  refine ⟨re, ⟨hra, ?_⟩, ?_⟩
  · by_cases he : e = .ipv6ZeroChecksum
    · right
      subst he
      exact zeroErr.mpr (counted.mp hv)
    · left
      simp [zeroLogged, he]
  · intro hz e' l z ho
    have he : e = .ipv6ZeroChecksum := by
      have this := counted.mpr (zeroErr.mp hz)
      rw [hv] at this
      injection this
    cases ho
    exact ⟨by simp [zeroLogged, he], fun _ => by simp [logged, he]⟩

/-- RFC 6936 section 4 item 10: an ICMP error the engine spec passes to an
application has met the check that the reported packet came from this node.
Its original source is one of the host's addresses (`UdpSpec.IcmpFromIp`,
what IP hands up) and its original source port is that of a bound endpoint,
the one the report is queued at (`UdpSpec.receiveIcmp_queues`): every send
goes out from a bound endpoint. -/
theorem icmp_report_originated (s : UdpSpec.State) (e : UdpSpec.IcmpError) (b : UdpSpec.Binding)
    (localPort remotePort : Nat) (zeroChecksum : Bool)
    (handed : UdpSpec.IcmpFromIp s.addresses e)
    (found : UdpSpec.lookup s e.localAddress localPort = some b)
    (addrs : Udp.IpAddrs) (ha : addrsOf e.localAddress e.remote = some addrs) :
    Udp.IcmpActAllowed ⟨addrs, localPort, remotePort⟩ zeroChecksum
      (s.addresses.map (fun a => a.octets.map toU))
      (fun n => ∃ k ∈ s.bound, k.port.val = n) true := by
  intro _ _ _
  have src : addrs.src = e.localAddress.octets.map toU := by
    revert ha
    cases e.localAddress <;> cases e.remote <;> intro ha <;>
      simp only [addrsOf, reduceCtorEq, Option.some.injEq] at ha <;> subst ha <;> rfl
  refine ⟨?_, ?_⟩
  · show addrs.src ∈ _
    rw [src]
    exact List.mem_map_of_mem handed.1
  · show ∃ k ∈ s.bound, k.port.val = localPort
    unfold UdpSpec.lookup at found
    split at found
    · rename_i k hk
      have hp := List.find?_some hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨k, List.mem_of_find?_eq_some hk, hp.2⟩
    · have hp := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨b, List.mem_of_find?_eq_some found, hp.2⟩

/-! ## The interface on the wire

What IP hands up with a datagram (`UdpSpec.FromIp`) is the protocol spec's
`SpecificDestinationValid` for the receiving host (`fromIp_valid`). So every
datagram the engine spec queues for an application (`UdpSpec.Accepts`,
`UdpSpec.receive_queues`) is an acceptance `Udp.Receive` allows, with the
meaning delivered (`accepts_allowed`). -/

theorem validate_family (refuse : Bool) (p : UdpSpec.Datagram) (h : UdpSpec.Header)
    (hv : UdpSpec.validate refuse p = .ok h) : UdpSpec.sameFamily p.source p.destination = true := by
  unfold UdpSpec.validate at hv
  split at hv
  · cases hv
  · rename_i hf
    simpa using hf

theorem toU_eq_255 (o : UdpSpec.Octet) : toU o = 255 ↔ o.val = 255 := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    rwa [toU_toNat] at this
  · intro h
    apply UInt8.toNat_inj.mp
    rw [toU_toNat, h]
    rfl

/-- An IPv4 group destination in the engine spec's terms is a limited
broadcast or Class D address in the protocol spec's (RFC 1122 3.2.1.3). -/
theorem group_v4 (d : List UdpSpec.Octet) (hd : d.length = 4) :
    UdpSpec.groupDestination (.v4 d hd) = true ↔
      (d.map toU = [255, 255, 255, 255] ∨
        (224 ≤ ((d.map toU).headD 0).toNat ∧ ((d.map toU).headD 0).toNat < 240)) := by
  match d, hd with
  | [a, b, c, e], _ =>
    simp only [UdpSpec.groupDestination_eq, List.head?, List.all_cons, List.all_nil, List.map_cons,
      List.map_nil, List.headD_cons, toU_toNat, List.cons.injEq, toU_eq_255, and_true,
      Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    constructor <;> intro h <;> omega

/-- IP's facts about a datagram for a host with these addresses, as the
interface states them (`UdpSpec.FromIp`), are the protocol spec's
`SpecificDestinationValid` (RFC 1122 3.2.1.3, 4.1.3.5). -/
theorem fromIp_valid (addresses : List UdpSpec.Address) (invalid : UdpSpec.Address → Bool)
    (p : UdpSpec.Datagram) (refuse : Bool)
    (addrs : Udp.IpAddrs) (ha : addrsOf p.source p.destination = some addrs)
    (hf : UdpSpec.FromIp addresses invalid p) :
    Udp.SpecificDestinationValid (recvCtx p refuse addrs addresses invalid) := by
  obtain ⟨src, dst, sd, bytes, opts, tos, ra, db⟩ := p
  unfold UdpSpec.FromIp at hf
  obtain ⟨-, hf⟩ := hf
  cases src <;> cases dst <;> simp only [addrsOf, reduceCtorEq, Option.some.injEq] at ha <;>
    subst ha
  case v4.v4 so hso d hdl =>
    simp only [Udp.SpecificDestinationValid, recvCtx]
    by_cases hg : UdpSpec.groupDestination (.v4 d hdl) = true ∨ db = true
    · have hc : (UdpSpec.Address.isV4 (.v4 d hdl) &&
          (UdpSpec.groupDestination (.v4 d hdl) || db)) = true := by
        rcases hg with hg | hg <;> simp [UdpSpec.Address.isV4, hg]
      simp only [hc, ↓reduceIte] at hf
      obtain ⟨hmem, hv4⟩ := hf
      have hcond : db = true ∨ d.map toU = [255, 255, 255, 255] ∨
          (224 ≤ ((d.map toU).headD 0).toNat ∧ ((d.map toU).headD 0).toNat < 240) := by
        rcases hg with hg | hg
        · exact Or.inr ((group_v4 d hdl).mp hg)
        · exact Or.inl hg
      simp only [hcond, ↓reduceIte]
      refine ⟨?_, List.mem_map_of_mem hmem⟩
      cases sd with
      | v4 o ho => simp [UdpSpec.Address.octets, ho]
      | v6 o ho => simp [UdpSpec.Address.isV4] at hv4
    · have hc : (UdpSpec.Address.isV4 (.v4 d hdl) &&
          (UdpSpec.groupDestination (.v4 d hdl) || db)) = false := by
        simp only [not_or, Bool.not_eq_true] at hg
        simp [hg.1, hg.2]
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at hf
      have hcond : ¬ (db = true ∨ d.map toU = [255, 255, 255, 255] ∨
          (224 ≤ ((d.map toU).headD 0).toNat ∧ ((d.map toU).headD 0).toNat < 240)) := by
        rintro (h | h)
        · exact hg (Or.inr h)
        · exact hg (Or.inl ((group_v4 d hdl).mpr h))
      simp only [hcond, ↓reduceIte, hf, UdpSpec.Address.octets]
  case v6.v6 so hso d hdl =>
    simp only [UdpSpec.Address.isV4, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hf
    simp only [Udp.SpecificDestinationValid, recvCtx, hf, UdpSpec.Address.octets]

/-- What the engine spec delivers for a datagram, as the protocol spec's
`Delivered` (RFC 768 User Interface, RFC 1122 4.1.3.5). -/
def deliveredOf (r : UdpSpec.Received) (addrs : Udp.IpAddrs) : Udp.Delivered :=
  { srcPort := Udp.replyPort r.sourcePort, dstPort := r.destinationPort,
    data := r.payload.map toU, addrs, checksummed := r.checksummed,
    specificDestination := r.specificDestination.octets.map toU }

/-- The interface's guarantee above, on the wire: what the engine spec
delivers for a datagram IP handed up as `UdpSpec.FromIp` says is an
acceptance the protocol spec allows, with that meaning (RFC 768, RFC 8200
8.1, RFC 1122 4.1.3.4 to 4.1.3.6). The receive context's source verdict is
the whole of RFC 1122 4.1.3.6: UDP's own test and IP's (`invalid`). -/
theorem accepts_allowed (addresses : List UdpSpec.Address) (invalid : UdpSpec.Address → Bool)
    (refuse : Bool) (p : UdpSpec.Datagram)
    (r : UdpSpec.Received) (hacc : UdpSpec.Accepts refuse p r)
    (hf : UdpSpec.FromIp addresses invalid p) :
    ∃ addrs, addrsOf p.source p.destination = some addrs ∧
      Udp.ReceiveRecommended (recvCtx p refuse addrs addresses invalid) (p.bytes.map toU)
        (.accept (deliveredOf r addrs)) := by
  obtain ⟨h, hv, rfl⟩ := hacc
  obtain ⟨addrs, ha, -⟩ := addrsOf_some _ _ (validate_family refuse p h hv)
  exact ⟨addrs, ha, Udp.acceptRecommended (validate_accepts refuse p h hv addrs ha hf.1
    (fromIp_valid addresses invalid p refuse addrs ha hf))⟩

#print axioms fromIp_valid
#print axioms accepts_allowed
#print axioms datagramFor_encodes
#print axioms send_encodes
#print axioms checksum_matches
#print axioms validate_accepts
#print axioms validate_rejects
#print axioms send_encodes_recommended
#print axioms icmp_report_originated

end UdpBridge
