import UdpEngineSpec

/-! # The engine spec's datagrams on the wire

Spec-only facts; this file imports no translation. `datagramFor_encodes`:
the datagram the engine spec's `send` builds (`UdpSpec.datagramFor`) is an
allowed encoding under the UDP protocol spec (`Udp.Encodes`, RFC 768 and
RFC 8200 8.1): its header and data, its Length, and its checksum, which is
the transmitted form of the protocol spec's `computedChecksum`, or zero
when the send turned checksums off over IPv4. -/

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

#print axioms datagramFor_encodes
#print axioms send_encodes

end UdpBridge
