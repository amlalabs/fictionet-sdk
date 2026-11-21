import QuicPacketWire

/-!
# A 1-RTT packet a sender protects is the packet a receiver decodes

`ProtectedPacketSendOk` (RFC 9000 12, 17; RFC 9001 5.3, 5.4) relates the
frames a sender chose to the bytes it puts on the wire; `Decoded` relates the
bytes a receiver gets to the packet and plaintext it recovers. This file
proves that the two agree for a short header packet, for any header
protection primitives and any packet protection function, and that the
receiver's reading is the only one:

* `oneRtt_decoded`: a receiver that uses the sender's connection ID length
  and version, holds the key generation the sender used and reconstructs the
  sender's packet number decodes the sender's packet and plaintext;
* `short_decoded_unique`: the bytes of a short header packet have one
  reading as a packet, packet type, full packet number and, for a key
  generation, plaintext.
-/

namespace QuicSpec.PacketRoundTrip

open QuicSpec QuicSpec.HeaderProtection QuicSpec.PacketWire

/-- The image of a 1-RTT packet starts with Header Form 0 (17.3.1). -/
theorem oneRtt_image_short {cidLen : Nat} {spin kp : Bool} {r : Nat} {dcid : Bytes} {pnLen pn : Nat}
    {payload bs : Bytes} {o : Nat} (h : PacketImage cidLen (.oneRtt spin r kp dcid pnLen pn payload) bs o) :
    ¬ IsLong bs ∧ o = 1 + cidLen := by
  obtain ⟨hr, h1, h4, -, hd, -, -, ho, rfl⟩ := h
  have := shortByte0_lt (spin := spin) (kp := kp) hr h1 h4
  refine ⟨?_, by rw [ho, hd]⟩
  unfold IsLong byte0
  change ¬ ((UInt8.ofNat (shortByte0 spin r kp pnLen)).toNat / 128 = 1)
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- Every image that is not of a 1-RTT packet is a long header (17.2): its
first byte has the Header Form bit set. -/
theorem long_of_not_oneRtt {cidLen : Nat} {p : Packet} {bs : Bytes} {o : Nat}
    (h : PacketImage cidLen p bs o)
    (np : ¬ ∃ spin r kp dcid pnLen pn payload, p = .oneRtt spin r kp dcid pnLen pn payload) :
    IsLong bs := by
  obtain ⟨b, head, -⟩ := image_head h
  have lt : ¬ byte0Of p < 128 := fun l => np ((image_class h).1.mpr l)
  cases bs with
  | nil => simp at head
  | cons x rest =>
    simp only [List.head?_cons, Option.some.injEq] at head
    unfold IsLong byte0
    simp only [List.headD_cons, head]
    rw [toNat_ofNat_lt b]
    omega

/-- RFC 9001 5.4.2: for a short header the Packet Number offset is
`1 + len(connection_id)`, read before header protection is removed. -/
theorem pnOffset_short {cidLen : Nat} {wire : Bytes} {o : Nat} (short : ¬ IsLong wire)
    (h : PnOffsetOf cidLen wire o) : o = 1 + cidLen := by
  rcases h with ⟨-, rfl⟩ | ⟨_, _, _, _, _, _, _, _, long, _⟩
  · rfl
  · exact absurd long short

/-- RFC 9000 12.3, 17.3.1, RFC 9001 5.3, 5.4: a 1-RTT packet a sender
protects is decoded by a receiver with the same connection ID length, the
same version and the key generation the sender used, whose packet number
reconstruction gives the sender's full packet number: the receiver gets the
sender's packet and the plaintext the sender authenticated, and that
plaintext is the encoding of the frames the sender checked. -/
theorem oneRtt_decoded {c : PacketSendCtx} {fc : SendCtx} {ss : SendState} {P : HpPrims}
    {hpKey : HpKeys} {aead : AeadOpen} {p : Packet} {full gen : Nat} {frames : List Frame}
    {wire : Bytes} {rc : RecvConn}
    (send : ProtectedPacketSendOk c fc ss P hpKey aead p full gen frames wire)
    (one : fc.pt = .oneRtt) (cid : rc.cidLen = p.dcid.length)
    (ver : rc.negotiatedVersion = c.negotiatedVersion)
    (keys : KeyGenAllowed rc p .oneRtt gen)
    (pn : PnDecode (rc.expected .appData) p.pnLen p.truncPn full) :
    ∃ plain, PayloadSendOk fc ss frames plain ∧
      Decoded rc P c.suite hpKey aead wire p .oneRtt full gen (some plain) := by
  obtain ⟨-, ptype, -, -, -, psend, -, -, -, -, plain, image, pnOff, payloadOk, img, opens, prot⟩ := send
  rw [one] at ptype opens prot
  have hlt : full < 2 ^ 62 := by
    have := (psend.2.2.1 .oneRtt ptype).1
    simp only [pnMax] at this
    omega
  -- The packet is a 1-RTT packet.
  cases p with
  | oneRtt spin r kp dcid pnLen pnv payload =>
    obtain ⟨short, ho⟩ := oneRtt_image_short img
    have pos : 0 < pnOff := by omega
    obtain ⟨klen, sample, rfl⟩ := prot
    refine ⟨plain, payloadOk, ?_⟩
    have unprot := hpUnprotect_of_protected (P := P) (pt := .oneRtt) (suite := c.suite) ⟨klen, sample, rfl⟩ pos
    have kv : Packet.keyVersion rc.negotiatedVersion (.oneRtt spin r kp dcid pnLen pnv payload) =
        Packet.keyVersion c.negotiatedVersion (.oneRtt spin r kp dcid pnLen pnv payload) := by
      simp [Packet.keyVersion, ver]
    refine ⟨by rw [kv]; exact klen, pnOff, ?_, ?_, ?_, rfl, pn, hlt, keys, ?_⟩
    · left
      refine ⟨fun l => short ((isLong_hpApply _ _ _ pos).mp l), ?_⟩
      rw [ho, cid]
    · unfold SampleComplete
      rw [length_hpApply]
      exact sample
    · rw [kv, unprot, cid]
      exact img
    · rw [kv, unprot]
      exact opens
  | _ => simp [Packet.packetType?] at ptype

/-- RFC 9369 4.1: 1-RTT packets use the negotiated version's keys. -/
theorem keyVersion_oneRtt {q : Packet} (h : q.packetType? = some .oneRtt) (v : Version) :
    q.keyVersion v = v := by
  cases q <;> simp [Packet.packetType?, Packet.keyVersion] at h ⊢

/-- The bytes of a short header packet have one reading: one packet, one
packet type (1-RTT), one full packet number and, for each key generation, one
result of removing packet protection (RFC 9000 17.3.1, RFC 9001 5.4). -/
theorem short_decoded_unique {rc : RecvConn} {P : HpPrims} {suite : Aead} {hpKey : HpKeys}
    {aead : AeadOpen} {wire : Bytes} {p p' : Packet} {pt pt' : PacketType} {full full' gen gen' : Nat}
    {o o' : Option Bytes} (short : ¬ IsLong wire)
    (d : Decoded rc P suite hpKey aead wire p pt full gen o)
    (d' : Decoded rc P suite hpKey aead wire p' pt' full' gen' o') :
    p = p' ∧ pt = pt' ∧ full = full' ∧ (gen = gen' → o = o') := by
  obtain ⟨-, off, hoff, -, img, ptype, pnd, -, -, opens⟩ := d
  obtain ⟨-, off', hoff', -, img', ptype', pnd', -, -, opens'⟩ := d'
  have e1 := pnOffset_short short hoff
  have e2 := pnOffset_short short hoff'
  subst e1 e2
  have pos : 0 < 1 + rc.cidLen := by omega
  -- Both readings are 1-RTT packets: the unprotected image keeps the Header
  -- Form bit of the wire, which is 0.
  have isOne : ∀ {q : Packet} {qt : PacketType}, q.packetType? = some qt →
      PacketImage rc.cidLen q (hpUnprotect P (hpCipherFor qt suite) (hpKey qt (q.keyVersion rc.negotiatedVersion))
        (1 + rc.cidLen) wire) (1 + rc.cidLen) → qt = .oneRtt := by
    intro q qt qtype qimg
    by_contra ne
    have np : ¬ ∃ spin r kp dcid pnLen pn payload, q = .oneRtt spin r kp dcid pnLen pn payload := by
      rintro ⟨_, _, _, _, _, _, _, rfl⟩
      simp [Packet.packetType?] at qtype
      exact ne qtype.symm
    have long := long_of_not_oneRtt qimg np
    unfold hpUnprotect at long
    exact short ((isLong_hpRemove _ _ _ pos).mp long)
  have t1 := isOne ptype img
  have t2 := isOne ptype' img'
  subst t1 t2
  rw [keyVersion_oneRtt ptype] at img opens
  rw [keyVersion_oneRtt ptype'] at img' opens'
  obtain ⟨rfl, -⟩ := packetImage_unique img img'
  have ef : full = full' := pnd.trans pnd'.symm
  subst ef
  refine ⟨rfl, rfl, rfl, ?_⟩
  rintro rfl
  exact opens.symm.trans opens'

#print axioms oneRtt_decoded
#print axioms short_decoded_unique

end QuicSpec.PacketRoundTrip
