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

/-- An engine-spec octet on the wire. -/
def toU (o : UdpSpec.Octet) : UInt8 := UInt8.ofNat o.val

theorem toU_toNat (o : UdpSpec.Octet) : (toU o).toNat = o.val := by
  simp only [toU, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt o.isLt

/-- The IP addresses of a datagram from `s` to `d`, as the protocol spec's
pseudo-header takes them; none when the families differ. -/
def addrsOf : UdpSpec.Address → UdpSpec.Address → Option Udp.IpAddrs
  | .v4 s hs, .v4 d hd => some (.v4 (s.map toU) (d.map toU) (by simp [hs]) (by simp [hd]))
  | .v6 s hs, .v6 d hd => some (.v6 (s.map toU) (d.map toU) (by simp [hs]) (by simp [hd]))
  | _, _ => none

/-- The one's complement sum of a plain sum `n`: zero for zero, and
otherwise the number in 1 through 65535 equal to `n` modulo 65535. -/
def fold (n : Nat) : Nat := if n = 0 then 0 else (n - 1) % 65535 + 1

/-- Adding 16-bit words one at a time with end-around carry (RFC 768) is
the one's complement sum of their plain sum. -/
theorem onesSum_eq (ws : List Nat) (h : ∀ w ∈ ws, w < 65536) :
    Udp.onesSum ws = fold ws.sum := by
  have key : ∀ (acc : Nat) (ws : List Nat), (∀ w ∈ ws, w < 65536) → ∀ S, acc = fold S →
      ws.foldl Udp.onesAdd acc = fold (S + ws.sum) := by
    intro acc ws
    induction ws generalizing acc with
    | nil => intro _ S hS; simpa using hS
    | cons w ws ih =>
      intro hw S hS
      simp only [List.foldl_cons, List.sum_cons]
      rw [show S + (w + ws.sum) = (S + w) + ws.sum by omega]
      apply ih _ (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have hw' := hw w (List.mem_cons_self ..)
      subst hS
      simp only [Udp.onesAdd, fold]
      split <;> split <;> split <;> omega
  simpa [Udp.onesSum] using key 0 ws h 0 (by simp [fold])

theorem words_bound : ∀ l : Udp.Bytes, ∀ w ∈ Udp.words l, w < 65536
  | [] => by simp [Udp.words]
  | [a] => by
    intro w hw
    simp only [Udp.words, List.mem_singleton] at hw
    subst hw
    have := a.toNat_lt
    simp [Udp.be16]; omega
  | a :: b :: rest => by
    intro w hw
    simp only [Udp.words, List.mem_cons] at hw
    rcases hw with hw | hw
    · subst hw; have := a.toNat_lt; have := b.toNat_lt; simp [Udp.be16]; omega
    · exact words_bound rest w hw

/-- The words of octets on the wire add up to the engine spec's `words`. -/
theorem words_sum : ∀ l : List UdpSpec.Octet, (Udp.words (l.map toU)).sum = UdpSpec.words l
  | [] => rfl
  | [a] => by simp [Udp.words, UdpSpec.words, Udp.be16, toU_toNat]; omega
  | a :: b :: rest => by
    simp only [List.map_cons, Udp.words, List.sum_cons, UdpSpec.words, UdpSpec.word,
      words_sum rest, Udp.be16, toU_toNat]
    omega

/-- The words of an even number of octets followed by more octets. -/
theorem words_append : ∀ (a b : Udp.Bytes), a.length % 2 = 0 →
    Udp.words (a ++ b) = Udp.words a ++ Udp.words b
  | [], _, _ => rfl
  | [_], _, h => by simp at h
  | x :: y :: rest, b, h => by
    simp only [List.cons_append, Udp.words, List.cons.injEq, true_and]
    exact words_append rest b (by simp at h; omega)

theorem u16be_sum (n : Nat) (h : n < 65536) : (Udp.words (Udp.u16be n)).sum = n := by
  simp only [Udp.u16be, Udp.words, List.sum_cons, List.sum_nil, Udp.be16, UInt8.toNat_ofNat']
  omega

theorem u16be_length (n : Nat) : (Udp.u16be n).length = 2 := rfl

/-- The pseudo-header adds the engine spec's `pseudoSum` (RFC 768,
RFC 8200 8.1): both families add the address words, 17 and the length. -/
theorem pseudo_sum (s d : UdpSpec.Address) (addrs : Udp.IpAddrs) (h : addrsOf s d = some addrs)
    (len : Nat) (hlen : len < 65536) :
    (Udp.words (Udp.pseudoHeader addrs len)).sum = UdpSpec.pseudoSum s d len := by
  rcases s with ⟨so, hs⟩ | ⟨so, hs⟩ <;> rcases d with ⟨do', hd⟩ | ⟨do', hd⟩ <;>
    simp only [addrsOf, reduceCtorEq, Option.some.injEq] at h <;> subst h
  · simp only [Udp.pseudoHeader, UdpSpec.pseudoSum, UdpSpec.Address.octets, List.append_assoc]
    rw [words_append _ _ (by simp [hs]), words_append _ _ (by simp [hd]),
      words_append _ _ (by rfl)]
    simp only [List.sum_append, words_sum, u16be_sum len hlen]
    simp [Udp.words, Udp.be16, Udp.protocolNumber]
    omega
  · simp only [Udp.pseudoHeader, UdpSpec.pseudoSum, UdpSpec.Address.octets, List.append_assoc]
    rw [words_append _ _ (by simp [hs]), words_append _ _ (by simp [hd]),
      words_append _ _ (by simp [Udp.u32be])]
    simp only [List.sum_append, words_sum]
    simp [Udp.words, Udp.be16, Udp.protocolNumber, Udp.u32be, UInt8.toNat_ofNat']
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
  have hoct : ∀ (n : Nat) (h : n < 65536), (UdpSpec.octets ⟨n, h⟩).map toU = Udp.u16be n := by
    intro n h
    simp [UdpSpec.octets, Udp.u16be, toU]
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
        simp [Udp.zeroChecksumField, Udp.layout, Udp.u16be]
      have hl : (Udp.layout ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩ 0).length =
          c.payload.length + 8 := by
        simp [Udp.layout, Udp.u16be, Udp.headerLen]
      have hsum : (Udp.words (Udp.pseudoHeader addrs (c.payload.length + 8) ++
          Udp.layout ⟨c.binding.port.val, c.destinationPort.val, c.payload.map toU⟩ 0)).sum = S := by
        have hpe : (Udp.pseudoHeader addrs (c.payload.length + 8)).length % 2 = 0 := by
          cases addrs <;> simp_all [Udp.pseudoHeader, Udp.u16be, Udp.u32be]
        rw [words_append _ _ hpe, List.sum_append,
          pseudo_sum src c.destination addrs haddrs _ (by omega)]
        simp only [Udp.layout, Udp.headerLen, List.append_assoc, List.length_map]
        rw [words_append _ _ (by simp [Udp.u16be]), words_append _ _ (by simp [Udp.u16be]),
          words_append _ _ (by simp [Udp.u16be]),
          words_append _ _ (by simp [Udp.u16be])]
        simp only [List.sum_append, u16be_sum _ c.binding.port.isLt,
          u16be_sum _ c.destinationPort.isLt, u16be_sum _ (show 8 + c.payload.length < 65536 by omega),
          u16be_sum 0 (by decide), words_sum, hS]
        omega
      have hr : Udp.routingAddrs addrs [] = addrs := by cases addrs <;> rfl
      simp only [Udp.computedChecksum, Udp.SendCtx.checksumAddrs, hr, hz, hl]
      rw [onesSum_eq _ (words_bound _), hsum]
      simp only [Udp.transmittedChecksum, Udp.onesComplement, fold]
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

/-! ## Receiving -/

/-- A header read by the engine spec, as the protocol spec's. -/
def toHdr (h : UdpSpec.Header) : Udp.Header :=
  ⟨h.sourcePort, h.destinationPort, h.length, h.checksum⟩

theorem be16_toU (x y : UdpSpec.Octet) : Udp.be16 (toU x) (toU y) = UdpSpec.word x y := by
  simp [Udp.be16, UdpSpec.word, toU_toNat]; omega

/-- Both specs read the same header. -/
theorem parse_header (l : List UdpSpec.Octet) (h : UdpSpec.Header) (hh : UdpSpec.header l = some h) :
    Udp.parseHeader (l.map toU) = some (toHdr h) := by
  match l, hh with
  | a :: b :: c :: d :: e :: f :: g :: k :: rest, hh =>
    simp only [UdpSpec.header, Option.some.injEq] at hh
    subst hh
    simp [Udp.parseHeader, toHdr, be16_toU]

/-- The receiver's checksum test: the protocol spec's `ChecksumMatches`
(the field is the transmitted checksum of the datagram with its field
zeroed) is the engine spec's `sumChecks` (the sum with the field in place
is a multiple of 65535) for a nonzero field (RFC 768, RFC 1122 4.1.3.4:
"zero and 65535 are equivalent in 1's complement arithmetic"). -/
theorem checksum_matches (ctx : Udp.RecvCtx) (s d : UdpSpec.Address)
    (hctx : addrsOf s d = some ctx.addrs) (l : List UdpSpec.Octet) (h : UdpSpec.Header)
    (hh : UdpSpec.header l = some h) (h8 : 8 ≤ h.length) (hl : h.length ≤ l.length)
    (hc : h.checksum ≠ 0) :
    Udp.ChecksumMatches ctx (l.map toU) (toHdr h) ↔ UdpSpec.sumChecks s d (l.take h.length) h.length := by
  match l, hh with
  | a :: b :: c :: e :: f :: g :: x :: y :: rest, hh =>
    simp only [UdpSpec.header, Option.some.injEq] at hh
    subst hh
    obtain ⟨k, hk⟩ : ∃ k, UdpSpec.word f g = k + 8 := ⟨UdpSpec.word f g - 8, by simp at h8; omega⟩
    simp only at hl hc
    have hkr : k ≤ rest.length := by simp at hl; omega
    have hlen16 : k + 8 < 65536 := by
      have := f.isLt; have := g.isLt; simp only [UdpSpec.word] at hk; omega
    have hw : UdpSpec.word x y < 65536 := by
      have := x.isLt; have := y.isLt; simp only [UdpSpec.word]; omega
    have hD : Udp.datagramBytes ((a :: b :: c :: e :: f :: g :: x :: y :: rest).map toU)
        (toHdr ⟨UdpSpec.word a b, UdpSpec.word c e, UdpSpec.word f g, UdpSpec.word x y⟩) =
        toU a :: toU b :: toU c :: toU e :: toU f :: toU g :: toU x :: toU y ::
          (rest.take k).map toU := by
      simp [Udp.datagramBytes, toHdr, hk, List.map_take]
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
      cases ha : ctx.addrs <;> simp_all [Udp.pseudoHeader, Udp.u16be, Udp.u32be]
    have hz0 : Udp.be16 0 0 = 0 := rfl
    unfold Udp.ChecksumMatches Udp.computedChecksum UdpSpec.sumChecks
    rw [hD, hDl, hZ, hT, hk, onesSum_eq _ (words_bound _), words_append _ _ hpe, List.sum_append,
      pseudo_sum s d ctx.addrs hctx _ hlen16]
    simp only [toHdr, Udp.words, List.sum_cons, be16_toU, hz0, UdpSpec.words, words_sum]
    simp only [Udp.transmittedChecksum, Udp.onesComplement, fold]
    split <;> split <;> omega

/-- What IP tells UDP about a datagram, as the protocol spec's receive
context: its addresses, whether its source is invalid, whether the receiver
refuses datagrams without a checksum, and its specific destination. -/
def recvCtx (p : UdpSpec.Datagram) (refuse : Bool) (addrs : Udp.IpAddrs) : Udp.RecvCtx :=
  { addrs, sourceInvalid := UdpSpec.invalidSource p.source, refuseNoChecksum := refuse,
    specificDestination := p.specificDestination.octets.map toU }

/-- What the engine spec delivers for a datagram with header `h`, as the
protocol spec's `Delivered`. -/
def delivered (p : UdpSpec.Datagram) (h : UdpSpec.Header) (addrs : Udp.IpAddrs) : Udp.Delivered :=
  { srcPort := Udp.replyPort h.sourcePort, dstPort := h.destinationPort,
    data := (UdpSpec.received p h).payload.map toU, addrs,
    checksummed := decide (h.checksum ≠ 0),
    specificDestination := p.specificDestination.octets.map toU }

/-- Every datagram the engine spec's `validate` accepts, the protocol spec
allows accepting, with the meaning the engine spec delivers (RFC 768,
RFC 8200 8.1, RFC 1122 4.1.3.4 to 4.1.3.6). `SpecificDestinationValid` is
IP's fact about the specific destination it passes up. -/
theorem validate_accepts (refuse : Bool) (p : UdpSpec.Datagram) (h : UdpSpec.Header)
    (hv : UdpSpec.validate refuse p = .ok h) (addrs : Udp.IpAddrs)
    (ha : addrsOf p.source p.destination = some addrs)
    (hsd : Udp.SpecificDestinationValid (recvCtx p refuse addrs)) :
    Udp.AcceptAllowed (recvCtx p refuse addrs) (p.bytes.map toU) (delivered p h addrs) := by
  have hlen := UdpSpec.validated_length _ _ _ hv
  unfold UdpSpec.validate at hv
  split at hv
  · cases hv
  rename_i hfam
  split at hv
  · cases hv
  rename_i hinv
  split at hv
  · cases hv
  rename_i h0 hh0
  split at hv
  · cases hv
  have common : ∀ (hc : (h0.checksum ≠ 0 ∧ Udp.ChecksumMatches (recvCtx p refuse addrs)
        (p.bytes.map toU) (toHdr h0) ∧ decide (h0.checksum ≠ 0) = true) ∨
      (h0.checksum = 0 ∧ Udp.ZeroChecksumPermitted (recvCtx p refuse addrs) h0.destinationPort ∧
        Udp.RefusesNoChecksum (recvCtx p refuse addrs) = false ∧ decide (h0.checksum ≠ 0) = false)),
      h = h0 →
      Udp.AcceptAllowed (recvCtx p refuse addrs) (p.bytes.map toU) (delivered p h addrs) := by
    intro hc he
    subst he
    refine ⟨toHdr h, parse_header _ _ hh0, ⟨by simp [toHdr, Udp.headerLen]; omega,
      by simp [toHdr]; omega⟩, by simpa [recvCtx] using hinv, ?_, rfl, rfl, ?_, rfl, rfl, hsd⟩
    · simpa [toHdr, Udp.noChecksum, delivered] using hc
    · simp [delivered, UdpSpec.received, Udp.datagramData, Udp.datagramBytes, toHdr,
        Udp.headerLen, List.map_take, List.map_drop]
  have hv4fam : p.source.isV4 = true → addrs.isV6 = false := by
    intro h4
    obtain ⟨a', ha', h6⟩ := addrsOf_some p.source p.destination (by simpa using hfam)
    rw [ha] at ha'; cases ha'
    simp only [UdpSpec.sameFamily, beq_iff_eq, Decidable.not_not] at hfam
    rw [h6, ← hfam, h4]; rfl
  split at hv
  · rename_i hz
    split at hv
    · cases hv
    rename_i h4
    split at hv
    · cases hv
    rename_i hr
    cases hv
    have h4' : p.source.isV4 = true := by simpa using h4
    exact common (Or.inr ⟨hz, Or.inl (hv4fam h4'), by simp [Udp.RefusesNoChecksum, recvCtx, hr],
      by simp [hz]⟩) rfl
  · rename_i hz
    split at hv
    · rename_i hs
      cases hv
      have hl8 := hlen
      have hm := (checksum_matches (recvCtx p refuse addrs) p.source p.destination ha p.bytes h hh0
        hl8.1 hl8.2 hz).mpr hs
      exact common (Or.inl ⟨hz, hm, by simp [hz]⟩) rfl
    · cases hv

/-- Every datagram the engine spec's `validate` discards, the protocol spec
allows discarding (RFC 768, RFC 8200 8.1, RFC 1122 4.1.3.4 and 4.1.3.6). -/
theorem validate_rejects (refuse : Bool) (p : UdpSpec.Datagram) (e : UdpSpec.DropReason)
    (hv : UdpSpec.validate refuse p = .error e) (addrs : Udp.IpAddrs)
    (ha : addrsOf p.source p.destination = some addrs) :
    ∃ re, Udp.Receive (recvCtx p refuse addrs) (p.bytes.map toU) (.reject re false false) := by
  have rej : ∀ re, Udp.RejectAllowed (recvCtx p refuse addrs) (p.bytes.map toU) re →
      ∃ re, Udp.Receive (recvCtx p refuse addrs) (p.bytes.map toU) (.reject re false false) :=
    fun re h => ⟨re, Udp.rejectWithoutLogs h⟩
  unfold UdpSpec.validate at hv
  split at hv
  · rename_i hfam
    exfalso
    rcases hs : p.source with ⟨so, hso⟩ | ⟨so, hso⟩ <;>
      rcases hd : p.destination with ⟨do', hdo⟩ | ⟨do', hdo⟩ <;>
      simp_all [addrsOf, UdpSpec.sameFamily, UdpSpec.Address.isV4]
  rename_i hfam
  split at hv
  · rename_i hinv
    exact rej .invalidSource (by simpa [Udp.RejectAllowed, recvCtx] using hinv)
  split at hv
  · rename_i hn
    refine rej .truncatedHeader ?_
    show Udp.parseHeader (p.bytes.map toU) = none
    match hb : p.bytes, hn with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], _ => rfl
    | [_, _, _], _ => rfl
    | [_, _, _, _], _ => rfl
    | [_, _, _, _, _], _ => rfl
    | [_, _, _, _, _, _], _ => rfl
    | [_, _, _, _, _, _, _], _ => rfl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, hn => simp [UdpSpec.header] at hn
  rename_i h0 hh0
  have hp := parse_header _ _ hh0
  split at hv
  · rename_i hl
    rcases hl with hl | hl
    · exact rej .lengthBelowMinimum ⟨toHdr h0, hp, by simp [toHdr, Udp.headerLen]; omega⟩
    · exact rej .lengthExceedsPayload ⟨toHdr h0, hp, by simp [toHdr]; omega⟩
  rename_i hl
  have hv6 : ∀ v4 : Bool, p.source.isV4 = v4 → addrs.isV6 = !v4 := by
    intro v4 h4
    obtain ⟨a', ha', h6⟩ := addrsOf_some p.source p.destination (by simpa using hfam)
    rw [ha] at ha'; cases ha'
    simp only [UdpSpec.sameFamily, beq_iff_eq, Decidable.not_not] at hfam
    rw [h6, ← hfam, h4]
  split at hv
  · rename_i hz
    split at hv
    · rename_i h4
      have h6 := hv6 false (by simpa using h4)
      refine rej .zeroChecksumIPv6 ⟨toHdr h0, hp, by simp [toHdr, Udp.noChecksum, hz], ?_⟩
      simp [Udp.ZeroChecksumPermitted, recvCtx, h6, Udp.TunnelEnabled, Udp.noTunnelPorts]
    split at hv
    · rename_i h4 hr
      have h6 := hv6 true (by simpa using h4)
      exact rej .noChecksumRefused ⟨toHdr h0, hp, by simp [toHdr, Udp.noChecksum, hz],
        Or.inl (by simpa [recvCtx] using h6), by simp [Udp.RefusesNoChecksum, recvCtx, h6, hr]⟩
    · cases hv
  · rename_i hz
    split at hv
    · cases hv
    · rename_i hs
      have hl' : 8 ≤ h0.length ∧ h0.length ≤ p.bytes.length := by omega
      refine rej .checksumMismatch ⟨toHdr h0, hp, ⟨by simp [toHdr, Udp.headerLen]; omega,
        by simp [toHdr]; omega⟩, by simpa [toHdr, Udp.noChecksum] using hz, fun hm => hs ?_⟩
      exact (checksum_matches (recvCtx p refuse addrs) p.source p.destination ha p.bytes h0 hh0
        hl'.1 hl'.2 hz).mp hm

#print axioms datagramFor_encodes
#print axioms send_encodes
#print axioms checksum_matches
#print axioms validate_accepts
#print axioms validate_rejects

end UdpBridge
