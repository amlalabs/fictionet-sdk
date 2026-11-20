import FictionetProtoDnsPz
import PzBe
import DnsProtoSpec

/-! # TCP framing and EDNS options: the translated readers against the spec

Both readers are a `fictionet-pz` struct read with `read_from_prefix`, then
a part counted by a length in it, cut with `fictionet_pz::take`.

On a stream, each DNS message follows a two-octet length that excludes
itself (RFC 1035 section 4.2.2, RFC 7766 section 8). The Rust reader is
`dns_framing::StreamMessage::parse`, whose length is `StreamLength`. The
spec's single-frame read is `Dns.Interface.readFrame`, the first step of
the protocol deframer (`Dns.Interface.readFrame_deframe`).
`parse_readFrame`: on every input, the translated `parse` returns, and what
it returns, as octets, is `readFrame` of the input.

An EDNS option is a two-octet code, a two-octet length, and that many
octets of data (RFC 6891 section 6.1.2). The Rust reader is
`dns_options::EdnsOption::parse`, whose code and length are `OptionHead`.
The spec reads an option in `Dns.decodeOptions` with `be16` and `slice`.
`parse_option`: on every input, the translated `parse` returns; when the
four octets and the data are there it gives the spec's code, data and the
octets after them, and otherwise `Shape(Cut)`. -/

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

/-- The code and the length the derive's `OptionHead` read gives. -/
theorem head_val (s : Slice U8) (h : ¬ s.length < (4#usize).val) :
    (core.num.U16.from_be_bytes
        (dns_options.OptionHead.ofBytes (Pz.headOf 4#usize s h)).code).val =
          s.val[0]!.val * 256 + s.val[1]!.val ∧
      (core.num.U16.from_be_bytes
        (dns_options.OptionHead.ofBytes (Pz.headOf 4#usize s h)).length).val =
          s.val[2]!.val * 256 + s.val[3]!.val := by
  simp only [dns_options.OptionHead.ofBytes, Pz.headOf_val]
  rw [Pz.be16_val, Pz.be16_val]
  simp

/-- `EdnsOption::parse` returns on every input. With the four octets of
code and length and the data they count, it gives the spec's code and data
and the octets after them; else `Shape(Cut)`. -/
theorem parse_option (s : Slice U8) :
    dns_options.EdnsOption.parse s ⦃ r =>
      if 4 ≤ s.val.length ∧ 4 + Dns.be16 (s.val.map ofW) 2 ≤ s.val.length then
        ∃ o rest, r = .Ok (o, rest) ∧ o.code.val = Dns.be16 (s.val.map ofW) 0 ∧
          o.data.val.map ofW = Dns.slice (s.val.map ofW) 4 (Dns.be16 (s.val.map ofW) 2) ∧
          rest.val.map ofW = (s.val.map ofW).drop (4 + Dns.be16 (s.val.map ofW) 2)
      else r = .Err (.Shape .Cut) ⦄ := by
  unfold dns_options.EdnsOption.parse
  rw [dns_options.OptionHead.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h : s.length < (4#usize).val
  · have h4 : ¬ 4 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_left h]
    simp [h4]
  · have h4 : 4 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_right h]
    obtain ⟨c, hc⟩ : ∃ c, s.val[0]!.val * 256 + s.val[1]!.val = c := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, s.val[2]!.val * 256 + s.val[3]!.val = a := ⟨_, rfl⟩
    have hbc := (be16_at s.val 0 (by omega)).trans hc
    have hba := (be16_at s.val 2 (by omega)).trans ha
    have hcode : ∀ h', (core.num.U16.from_be_bytes
        (dns_options.OptionHead.ofBytes (Pz.headOf 4#usize s h')).code).val = c :=
      fun h' => (head_val s h').1.trans hc
    have hlen : ∀ h', (core.num.U16.from_be_bytes
        (dns_options.OptionHead.ofBytes (Pz.headOf 4#usize s h')).length).val = a :=
      fun h' => (head_val s h').2.trans ha
    unfold fictionet_pz.take
    simp only [hbc, hba, h4, true_and]
    by_cases hs : s.val.length - 4 < a
    · have hno : ¬ 4 + a ≤ s.val.length := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hlen, hs, hno]
    · have hyes : 4 + a ≤ s.val.length := by omega
      have hle : a ≤ s.val.length - 4 := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hlen, hcode, hs, hyes,
        hle, core.slice.Slice.split_at, List.splitAt_eq, Dns.slice]

end DnsFraming

#print axioms DnsFraming.parse_readFrame
#print axioms DnsFraming.parse_option
