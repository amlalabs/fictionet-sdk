import FictionetProtoDnsPz
import PzBe
import PzVar
import DnsProtoSpec

/-! # TCP framing and EDNS options: the translated readers against the spec

On a stream, each DNS message follows a two-octet length that excludes
itself (RFC 1035 section 4.2.2, RFC 7766 section 8). The Rust reader is
`dns_framing::StreamMessage::parse`, whose length is `StreamLength`. The
spec's single-frame read is `Dns.Interface.readFrame`, the first step of
the protocol deframer (`Dns.Interface.readFrame_deframe`).
The length is a `fictionet-pz` struct read with `read_from_prefix`, and
the message is cut after it with `fictionet_pz::take`.
`parse_readFrame`: on every input, the translated `parse` returns, and what
it returns, as octets, is `readFrame` of the input.

An EDNS option is a two-octet code, a two-octet length, and that many
octets of data (RFC 6891 section 6.1.2). The Rust reader is
`dns_options::EdnsOption`'s `fictionet_pz::Read` impl: `split` takes the
code, and `take_prefixed` the length and the data it counts. The spec reads
an option in `Dns.decodeOptions` with `be16` and `slice`.
`read_option`: on every input, the translated `read` returns; when the
four octets and the data are there it gives the spec's code, data and the
octets after them, and otherwise `Length`. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsFraming

/-- A wire octet as the spec's `UInt8`. -/
def ofW (x : U8) : UInt8 := ⟨x.bv⟩

theorem ofW_toNat (x : U8) : (ofW x).toNat = x.val := rfl

/-- The spec's two-octet number at octet `k`. -/
theorem be16_at (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    Dns.be16 (l.map ofW) k = l[k]!.val * 256 + l[k + 1]!.val := by
  induction k generalizing l with
  | zero =>
    match l, h with
    | a :: b :: rest, _ => simp [Dns.be16, Dns.slice, Dns.beNat, ofW_toNat]
    | [], h => simp at h
    | [_], h => simp at h
  | succ k ih =>
    match l, h with
    | a :: rest, h =>
      have := ih rest (by simp at h; omega)
      simpa [Dns.be16, Dns.slice] using this
    | [], h => simp at h

/-- The number in a two-octet field read from octets `k` and `k + 1`. -/
theorem field_val (l : List U8) (k : Nat) :
    (core.num.U16.from_be_bytes (Std.Array.make 2#usize [l[k]!, l[k + 1]!])).val =
      l[k]!.val * 256 + l[k + 1]!.val :=
  Pz.be16_val _ _

/-- The length the derive's `StreamLength` read gives, as a number. -/
theorem length_val (s : Slice U8) (h : ¬ s.length < (2#usize).val) :
    (core.num.U16.from_be_bytes
      (dns_framing.StreamLength.ofBytes (Pz.headOf 2#usize s h)).length).val =
        s.val[0]!.val * 256 + s.val[1]!.val := by
  simp only [dns_framing.StreamLength.ofBytes, Pz.headOf_val]
  rw [Pz.be16_val]
  simp

/-- `StreamMessage::parse` returns on every input, and its frame and rest
are the spec's `readFrame`. -/
theorem parse_readFrame (s : Slice U8) :
    dns_framing.StreamMessage.parse s ⦃ o =>
      o.map (fun p => (p.1.message.val.map ofW, p.2.val.map ofW)) =
        Dns.Interface.readFrame (s.val.map ofW) ⦄ := by
  unfold dns_framing.StreamMessage.parse
  rw [dns_framing.StreamLength.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h : s.length < (2#usize).val
  · have h2 : ¬ 2 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_left h]
    simp [Dns.Interface.readFrame, h2]
  · have h2 : 2 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, s.val[0]!.val * 256 + s.val[1]!.val = a := ⟨_, rfl⟩
    have hb := (be16_at s.val 0 h2).trans ha
    have hl : ∀ h', (core.num.U16.from_be_bytes
        (dns_framing.StreamLength.ofBytes (Pz.headOf 2#usize s h')).length).val = a :=
      fun h' => (length_val s h').trans ha
    unfold Dns.Interface.readFrame fictionet_pz.take
    simp only [List.length_map, hb, h2, true_and]
    by_cases hs : s.val.length - 2 < a
    · have hno : ¬ 2 + a ≤ s.val.length := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hl, hs, hno]
    · have hyes : 2 + a ≤ s.val.length := by omega
      have hle : a ≤ s.val.length - 2 := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hl, hs, hyes, hle,
        core.slice.Slice.split_at, List.splitAt_eq, Dns.slice]

theorem split4 (l : List U8) (h : 4 ≤ l.length) :
    ∃ a0 a1 a2 a3 tl, l = a0 :: a1 :: a2 :: a3 :: tl := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: tl, _ => exact ⟨_, _, _, _, _, rfl⟩

/-- `EdnsOption`'s `read` returns on every input. With the four octets of
code and length and the data they count, it gives the spec's code and data
and the octets after them; else `Length`. -/
theorem read_option (s : Slice U8) :
    dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read s ⦃ r =>
      if 4 ≤ s.val.length ∧ 4 + Dns.be16 (s.val.map ofW) 2 ≤ s.val.length then
        ∃ o rest, r = .Ok (o, rest) ∧ o.code.val = Dns.be16 (s.val.map ofW) 0 ∧
          o.data.val.map ofW = Dns.slice (s.val.map ofW) 4 (Dns.be16 (s.val.map ofW) 2) ∧
          rest.val.map ofW = (s.val.map ofW).drop (4 + Dns.be16 (s.val.map ofW) 2)
      else r = .Err .Length ⦄ := by
  unfold dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read
  rw [Pz.split_eq]
  by_cases h2 : s.length < (2#usize).val
  · have h4 : ¬ 4 ≤ s.val.length := by simp [Slice.length] at h2; omega
    rw [dite_eq_left h2]
    simp [h4]
  · rw [dite_eq_right h2]
    simp only [Pz.drop_after, Pz.take_prefixed_eq _ _ Pz.u16_counts]
    by_cases h4 : s.val.length < 4
    · have h3 : s.val.length ≤ 3 := by omega
      have h4' : ¬ 4 ≤ s.val.length := by omega
      simp [Slice.length, h3, h4']
    · obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 s.val (by omega)
      have hhead : Pz.headOf 2#usize s h2 = Std.Array.make 2#usize [a0, a1] :=
        Std.Array.ext _ _ (by simp [Pz.headOf_val, hs])
      have hlen : s.val.length = tl.length + 4 := by simp [hs]
      have hb0 : Dns.be16 (s.val.map ofW) 0 = a0.val * 256 + a1.val := by
        rw [be16_at s.val 0 (by omega), hs]; simp
      have hb2 : Dns.be16 (s.val.map ofW) 2 = a2.val * 256 + a3.val := by
        rw [be16_at s.val 2 (by omega), hs]; simp
      rw [hb0, hb2, hlen]
      simp only [hhead, Pz.u16_get]
      simp only [bind_ok]
      by_cases h5 : tl.length < a2.val * 256 + a3.val
      · have hc : tl.length + 1 + 1 < 2 + (a2.val * 256 + a3.val) := by omega
        have hno : ¬ (4 ≤ tl.length + 4 ∧ 4 + (a2.val * 256 + a3.val) ≤ tl.length + 4) := by
          omega
        simp only [hno, ↓reduceIte]
        simp [hs, hc]
      · have hc : ¬ tl.length + 1 + 1 < 2 + (a2.val * 256 + a3.val) := by omega
        have hyes : 4 ≤ tl.length + 4 ∧ 4 + (a2.val * 256 + a3.val) ≤ tl.length + 4 := by
          omega
        simp only [hyes]
        simp [hs, hc, Pz.be16_val, Dns.slice]

end DnsFraming

#print axioms DnsFraming.parse_readFrame
#print axioms DnsFraming.read_option
