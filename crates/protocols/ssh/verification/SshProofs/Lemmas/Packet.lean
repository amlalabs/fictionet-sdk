import SshProofs.Effect.Packet.Open

/-! # The binary packet protocol: codec obligations

The fields `frameSound`, `framePadding`, `frameComplete`, `openSound`,
`openComplete`, and `received_len_complete`, proved from the effect lemmas in
`SshProofs.Effect.Packet.*`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

namespace SshPacket

open Ssh SshPacketFacts

/-- The payload `seal` frames: `L` bytes at offset 5. -/
def payloadOf (bytes : Slice U8) (L : Usize) : Bytes := octs ((bytes.val.drop 5).take L.val)

/-- The padding pool `seal` draws from: the bytes after the payload. -/
def poolOf (bytes : Slice U8) (L : Usize) : Bytes := octs (bytes.val.drop (5 + L.val))

/-- `frameSound` and `framePadding`: a sealed packet is one `SendPacket`
allows, and its padding is the start of the pool. -/
theorem frame_sound {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8) :
    packet.seal I fr m pm seq bytes L tag ⦃ r => ∀ t, r.1 = some t →
      SendPacket (specFraming fr mac) pm.val seq.val (payloadOf bytes L)
        (octs (r.2.1.val.take t.val)) (octs r.2.2.val) ∧
      ∃ n, octs (r.2.1.val.take t.val) =
        unencryptedPacket (payloadOf bytes L) ((poolOf bytes L).take n) ⦄ := by
  apply WP.spec_mono (seal_spec I m mac fr law pm seq bytes L tag)
  rintro ⟨_ | t', bytes', tag'⟩ hs t ht
  · cases ht
  · cases ht
    have hroom := hs.room
    have h4 := hs.fits.pad_min
    have hlen : bytes.val.length = bytes.length := rfl
    have hL : (payloadOf bytes L).length = L.val := by
      simp only [payloadOf, octs_length, List.length_take, List.length_drop]; omega
    have hP : (octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5))).length =
        t'.val - L.val - 5 := by
      simp only [octs_length, List.length_take, List.length_drop]; omega
    refine ⟨?_, t'.val - L.val - 5, by rw [hs.unenc_eq, poolOf, payloadOf, ← octs_take]⟩
    rw [sendPacket_iff]
    exact ⟨octs ((bytes.val.drop (5 + L.val)).take (t'.val - L.val - 5)), {
      fits := by rw [hL, hP]; exact hs.fits
      unenc_eq := hs.unenc_eq
      mac_eq := hs.tag_eq
      mac_len := by simp only [octs_length, specFraming]; exact hs.tag_len
    }⟩

/-- `frameComplete`: a payload some packet carries is sealed, given a pool
of at least 255 bytes and a tag buffer of the MAC length. -/
theorem frame_complete {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (pm : Usize) (seq : U32)
    (bytes : Slice U8) (L : Usize) (tag : Slice U8)
    (hpool : 5 + L.val + 255 ≤ bytes.length) (htag : tag.length = fr.mac_len.val)
    (hsome : ∃ u w, SendPacket (specFraming fr mac) pm.val seq.val (payloadOf bytes L) u w) :
    packet.seal I fr m pm seq bytes L tag ⦃ r => r.1.isSome = true ⦄ := by
  have hL : (payloadOf bytes L).length = L.val := by
    simp only [payloadOf, octs_length, List.length_take, List.length_drop]
    have : bytes.val.length = bytes.length := rfl
    omega
  have hfits : ∃ p, Fits fr.block.val fr.mac_len.val pm.val L.val p := by
    obtain ⟨u, w, hp⟩ := hsome
    obtain ⟨padding, sf⟩ := (sendPacket_iff _ _ _ _ _ _).mp hp
    have hf := sf.fits
    rw [hL] at hf
    exact ⟨padding.length, hf⟩
  have hleast := (fits_iff_least _ _ _ _).mp hfits
  obtain ⟨-, hlow, -⟩ := leastTotal_spec fr.block.val L.val
  apply WP.spec_mono (seal_spec I m mac fr law pm seq bytes L tag)
  rintro ⟨_ | t, bytes', tag'⟩ hs
  · obtain ⟨-, -, hno | hshort | hne⟩ := hs
    · exact absurd hfits hno
    · omega
    · exact absurd htag hne
  · rfl

/-- `openSound`: an opened packet is one `RecvPacketForm` accepts, with the
payload between the header and the padding. -/
theorem open_sound {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8) :
    packet.open I fr m lim seq bytes tag ⦃ r => ∀ sp, r = some sp →
      RecvPacketForm (specFraming fr mac) lim.val seq.val
        (octs ((bytes.val.drop sp.start.val).take (sp.end.val - sp.start.val)))
        (octs bytes.val) (octs tag.val) ⦄ := by
  apply WP.spec_mono (open_spec I m mac fr law lim seq bytes tag)
  rintro (_ | sp') hs sp hsp
  · cases hsp
  · cases hsp
    obtain ⟨h5, -, -, hr⟩ := hs
    rw [h5]
    exact hr

/-- `openComplete`: a packet `RecvPacketForm` accepts is opened. -/
theorem open_complete {M : Type} (I : packet.PacketMac M) (m : M) (mac : Nat → Bytes → Bytes)
    (fr : packet.Framing) (law : MacLaw I m mac fr.mac_len.val) (lim : Usize) (seq : U32)
    (bytes tag : Slice U8)
    (hsome : ∃ payload, RecvPacketForm (specFraming fr mac) lim.val seq.val payload
      (octs bytes.val) (octs tag.val)) :
    packet.open I fr m lim seq bytes tag ⦃ r => r.isSome = true ⦄ := by
  apply WP.spec_mono (open_spec I m mac fr law lim seq bytes tag)
  rintro (_ | sp) hs
  · exact absurd hsome hs
  · rfl

/-- A packet admitted by the protocol cannot be rejected by the early
allocation gate when its decrypted length field names its actual size. -/
theorem received_len_complete (fr : packet.Framing) (limit : Usize) (length : U32)
    (mac : Nat → Bytes → Bytes) (sequence : Nat) (payload unenc tag : Bytes)
    (accepted : RecvPacketForm (specFraming fr mac) limit.val sequence payload unenc tag)
    (header : length.val + 4 = unenc.length) :
    packet.received_len fr limit length ⦃ result =>
      ∃ total, result = some total ∧ total.val = unenc.length ⦄ := by
  have fits : IncomingFits fr limit length := by
    obtain ⟨padding, rf⟩ := (recvPacketForm_iff _ _ _ _ _ _).mp accepted
    have total : unenc.length = 5 + payload.length + padding.length := by
      rw [rf.unenc_eq, SshPacketFacts.unencryptedPacket_length]
    change 5 ≤ length.val + 4 ∧ (length.val + 4) % max fr.block.val 8 = 0 ∧
      length.val + 4 + fr.mac_len.val ≤ limit.val
    refine ⟨by omega, ?_, ?_⟩
    · simpa only [header, total, specFraming, Framing.align] using rf.aligned
    · have hl := rf.within_limit
      simp only [specFraming] at hl
      omega
  apply WP.spec_mono (received_len_spec fr limit length)
  rintro (_ | total) checked
  · exact False.elim (checked fits)
  · exact ⟨total, rfl, checked.1.trans header⟩

#print axioms received_len_complete

end SshPacket
