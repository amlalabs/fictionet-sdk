import FictionetProtoDnsPz
import PzBe
import PzVar
import Library
import Dns.Witnesses.Fixtures

/-! # TCP framing, EDNS options and the header: the translated codec against the RFC spec

Every statement here is about the Aeneas translation of
`crates/protocols/dns/src/dns/framing.rs`, `options.rs` and the header of
`message.rs`, and names only the RFC spec (`DnsProtoSpec`, `rfc/dns`). A
translated octet is read as the spec's octet by
`List.map (fun b => UInt8.ofBitVec b.bv)`, written `wire(..)` below.

On a stream each DNS message follows a two-octet length that excludes
itself (RFC 1035 section 4.2.2, RFC 7766 section 8). The spec splits a
received stream with `Dns.deframe` and frames a message with
`Dns.tcpFrame`.

* `parse_deframe`: on every input, `StreamMessage::parse` returns; what it
  returns is `Dns.readFrame` of the input, and the frame and the rest are
  the first step of `Dns.deframe`, so reading frames one after another
  until `parse` gives `None` is `Dns.deframe` of the stream.
* `write_tcpFrame`: `StreamMessage::write_to_prefix` writes exactly
  `Dns.tcpFrame` of the message to the front of `out`, leaving the rest of
  `out`, when the message fits the 16-bit length and `out` has room; it
  refuses a message of 65536 octets or more (`Flaw::Size`) and a short
  `out` (`Flaw::Cut`), leaving `out` unchanged.
* `write_parse`: what `write_to_prefix` wrote, followed by any octets, is
  read back by `parse` as the message, and by `Dns.deframe` as the message
  and the frames of the octets after it.

An EDNS option is a two-octet code, a two-octet length, and that many octets
of data (RFC 6891 section 6.1.2); the spec reads the options filling OPT's
RDATA with `Dns.decodeOptions`.

* `options_step`: wherever the RDATA sits in a message, one step of
  `dns_options::options(rdata)` (the `fictionet_pz::Items` list over
  `EdnsOption`'s `read`) is `Dns.decodeOptions` of what is left: `None`
  when nothing is left, which the spec decodes as no options; the spec's
  first option and then the options of the rest; or, when the next option
  runs past the RDATA, the spec's `optionPastEnd`.
* `options_start`: `options(rdata)` starts with all of `rdata` left.
* `option_header_decodes`: the four octets `EdnsOption::header` gives,
  then the data, are decoded by `Dns.decodeOptions` as that option, before
  the options that follow; data of more than 65535 octets is refused.

The header (RFC 1035 section 4.1.1):

* `header_read`: `Header::read_from_prefix` refuses fewer than twelve
  octets; otherwise the header it reads gives the spec's
  `Dns.decodeHeader` of the message from its ID and flags, and its four
  counts are the spec's QDCOUNT, ANCOUNT, NSCOUNT and ARCOUNT
  (`Dns.be16` at octets 4, 6, 8 and 10, which `Dns.decodeWith` reads). -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsFraming

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-! ## Octets and numbers -/

theorem ofW_toNat (x : U8) : (UInt8.ofBitVec x.bv).toNat = x.val := rfl

/-- The spec's two-octet number at octet `k`. -/
theorem be16_at (l : List U8) (k : Nat) (h : k + 2 ≤ l.length) :
    Dns.be16 wire(l) k = l[k]!.val * 256 + l[k + 1]!.val := by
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

/-- A translated octet is the spec's octet of its value. -/
theorem ofW_eq (x : U8) : UInt8.ofBitVec x.bv = x.val.toUInt8 := by
  apply UInt8.toNat_inj.mp
  rw [ofW_toNat]
  simp only [Nat.toUInt8, UInt8.toNat_ofNat']
  have : x.val < 256 := by scalar_tac
  omega

/-- Two octets are the spec's two-octet encoding of their number. -/
theorem beBytes_two (a b : U8) : wire([a, b]) = Dns.beBytes 2 (a.val * 256 + b.val) := by
  have ha : a.val < 256 := by scalar_tac
  have hb : b.val < 256 := by scalar_tac
  simp only [Dns.beBytes, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    ofW_eq]
  have h2 : (a.val * 256 + b.val) / 256 % 256 = a.val := by omega
  have h3 : (a.val * 256 + b.val) % 256 = b.val := by omega
  rw [h2, h3]

@[simp] theorem beBytes_length (k n : Nat) : (Dns.beBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Dns.beBytes, ih]

/-! ## The TCP frame: reading -/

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
      o.map (fun p => (wire(p.1.message.val), wire(p.2.val))) =
        Dns.readFrame wire(s.val) ⦄ := by
  unfold dns_framing.StreamMessage.parse
  rw [dns_framing.StreamLength.read_from_prefix_eq]
  unfold Pz.readOf
  by_cases h : s.length < (2#usize).val
  · have h2 : ¬ 2 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_left h]
    simp [Dns.readFrame, h2]
  · have h2 : 2 ≤ s.val.length := by simp [Slice.length] at h; omega
    rw [dite_eq_right h]
    obtain ⟨a, ha⟩ : ∃ a, s.val[0]!.val * 256 + s.val[1]!.val = a := ⟨_, rfl⟩
    have hb := (be16_at s.val 0 h2).trans ha
    have hl : ∀ h', (core.num.U16.from_be_bytes
        (dns_framing.StreamLength.ofBytes (Pz.headOf 2#usize s h')).length).val = a :=
      fun h' => (length_val s h').trans ha
    unfold Dns.readFrame fictionet_pz.take
    simp only [List.length_map, hb, h2, true_and]
    by_cases hs : s.val.length - 2 < a
    · have hno : ¬ 2 + a ≤ s.val.length := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hl, hs, hno]
    · have hyes : 2 + a ≤ s.val.length := by omega
      have hle : a ≤ s.val.length - 2 := by omega
      simp [Pz.u16_get, lift, Slice.len, Slice.drop, UScalar.lt_equiv, hl, hs, hyes, hle,
        core.slice.Slice.split_at, List.splitAt_eq, Dns.slice]

/-- **`StreamMessage::parse` is one step of the spec's deframer** (RFC 1035
4.2.2, RFC 7766 8). On every input `parse` returns. What it returns is
`Dns.readFrame` of the input. When it gives `None`, the spec's `deframe`
finds no complete message and keeps the whole input awaiting more; when it
gives a frame and the rest, `deframe` gives that frame first and then what
it gives for the rest. -/
theorem parse_deframe (s : Slice U8) :
    ∃ r, dns_framing.StreamMessage.parse s = ok r ∧
      r.map (fun p => (wire(p.1.message.val), wire(p.2.val))) = Dns.readFrame wire(s.val) ∧
      Dns.deframe wire(s.val) = (match r with
        | none => ([], wire(s.val))
        | some (m, rest) =>
          (wire(m.message.val) :: (Dns.deframe wire(rest.val)).1,
            (Dns.deframe wire(rest.val)).2)) := by
  obtain ⟨r, hr, hv⟩ := Library.ok_of_spec (parse_readFrame s)
  refine ⟨r, hr, hv, ?_⟩
  rw [Dns.readFrame_deframe, ← hv]
  rcases r with _ | ⟨m, rest⟩ <;> rfl

/-! ## The TCP frame: writing -/

theorem u16_max_val : (core.convert.num.FromUsizeU16.from core.num.U16.MAX).val = 65535 := by
  rw [core.convert.num.FromUsizeU16.from_val_eq]; rfl

/-- The two octets `to_be_bytes` gives for a 16-bit number. -/
theorem be_octets (x : Std.U16) :
    ∃ a b : U8, (core.num.U16.to_be_bytes x).val = [a, b] ∧ a.val * 256 + b.val = x.val := by
  have hv := (core.num.U16.to_be_bytes x).property
  match hl : (core.num.U16.to_be_bytes x).val, hv with
  | [a, b], _ =>
    refine ⟨a, b, rfl, ?_⟩
    have hback := Pz.be16_from_to x
    have hmk : core.num.U16.to_be_bytes x = Std.Array.make 2#usize [a, b] :=
      Std.Array.ext _ _ (by simp [hl])
    rw [hmk] at hback
    have hval := Pz.be16_val a b
    rw [hback] at hval
    omega

/-- The two octets `write_to_prefix` puts before a message of `n` octets. -/
theorem length_octets (n : Usize) (h : n.val ≤ 65535) :
    ∃ a b : U8, (core.num.U16.to_be_bytes (UScalar.cast .U16 n)).val = [a, b] ∧
      a.val * 256 + b.val = n.val := by
  obtain ⟨a, b, hab, hv⟩ := be_octets (UScalar.cast .U16 n)
  refine ⟨a, b, hab, ?_⟩
  rw [hv, UScalar.cast_val_eq]
  simp only [UScalarTy.U16_numBits_eq]
  omega

theorem copy_ok (s0 s1 : Slice U8) (h : s0.length = s1.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 s1 = ok s1 := by
  obtain ⟨v, hv, hv'⟩ := Library.ok_of_spec
    (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s0 s1 h)
  rw [hv, hv']

/-- **`StreamMessage::write_to_prefix` writes the spec's TCP frame**
(RFC 1035 4.2.2, RFC 7766 8: a two-octet length that excludes itself, then
the message). When the message fits the 16-bit length and `out` has room
for the frame, it writes `Dns.tcpFrame` of the message to the front of
`out`, returns the frame's length, and leaves the rest of `out` as it was.
A message of 65536 octets or more is refused with `Flaw::Size`, and a frame
longer than `out` with `Flaw::Cut`; then `out` is unchanged. -/
theorem write_tcpFrame (m : dns_framing.StreamMessage) (out : Slice U8) :
    ∃ r out', dns_framing.StreamMessage.write_to_prefix m out = ok (r, out') ∧
      (m.message.length < 2 ^ 16 → m.message.length + 2 ≤ out.length →
        ∃ n : Usize, r = .Ok n ∧ n.val = (Dns.tcpFrame wire(m.message.val)).length ∧
          wire(out'.val.take n.val) = Dns.tcpFrame wire(m.message.val) ∧
          out'.val.drop n.val = out.val.drop n.val) ∧
      (2 ^ 16 ≤ m.message.length → r = .Err .Size ∧ out' = out) ∧
      (m.message.length < 2 ^ 16 → out.length < m.message.length + 2 →
        r = .Err .Cut ∧ out' = out) := by
  unfold dns_framing.StreamMessage.write_to_prefix dns_framing.StreamMessage.length
  have hmax := u16_max_val
  by_cases hbig : 2 ^ 16 ≤ m.message.length
  · have hgt : Slice.len m.message > core.convert.num.FromUsizeU16.from core.num.U16.MAX := by
      simp only [GT.gt, UScalar.lt_equiv, Slice.len_val, hmax]; omega
    simp only [lift, bind_ok, hgt, ↓reduceIte, Library.result_branch_err,
      Library.result_residual_same]
    refine ⟨_, _, rfl, fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩,
      fun h => absurd h (by omega)⟩
  · have hle : ¬ Slice.len m.message > core.convert.num.FromUsizeU16.from core.num.U16.MAX := by
      simp only [GT.gt, UScalar.lt_equiv, Slice.len_val, hmax]; omega
    have hlen : (Slice.len m.message).val ≤ 65535 := by simp only [Slice.len_val]; omega
    obtain ⟨a, b, hab, habv⟩ := length_octets (Slice.len m.message) hlen
    have hsize : (core.num.Usize.saturating_add (Slice.len m.message) 2#usize).val =
        m.message.length + 2 := by
      rw [Library.usize_sat_add_val]
      have : m.message.length + 2 ≤ Usize.max := by scalar_tac
      simp only [Slice.len_val, show (2#usize).val = 2 from rfl]
      exact Nat.min_eq_right this
    simp only [lift, bind_ok, hle, ↓reduceIte, Library.result_branch_ok, Pz.u16_new,
      dns_framing.StreamLength.pz_write_eq]
    by_cases hroom : out.length < m.message.length + 2
    · have hlt : Slice.len out < core.num.Usize.saturating_add (Slice.len m.message) 2#usize := by
        simp only [UScalar.lt_equiv, Slice.len_val, hsize]; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨_, _, rfl, fun _ h => absurd h (by omega), fun h => absurd h hbig,
        fun _ _ => ⟨rfl, rfl⟩⟩
    · have hnlt : ¬ Slice.len out < core.num.Usize.saturating_add (Slice.len m.message) 2#usize := by
        simp only [UScalar.lt_equiv, Slice.len_val, hsize]; omega
      simp only [hnlt, ↓reduceIte]
      have hsz : core.num.Usize.saturating_add (Slice.len m.message) 2#usize ≤ out.length := by
        rw [hsize]; omega
      have hsz' : ¬ out.length < m.message.length + 2 := hroom
      have h2 : (2#usize).val ≤ (List.take (core.num.Usize.saturating_add (Slice.len m.message)
          2#usize).val out.val).length := by
        rw [List.length_take, hsize]; simp [Slice.length] at hsz' ⊢; omega
      have hml : m.message.val.length < 65536 := by simp [Slice.length] at hbig; omega
      have hol : m.message.val.length + 2 ≤ out.val.length := by simp [Slice.length] at hsz'; omega
      simp [core.slice.Slice.split_at_mut, hsz, List.splitAt_eq, Slice.length, h2, hsize,
        copy_ok, Array.length_to_slice, Array.val_to_slice, dns_framing.StreamLength.toBytes_val,
        dns_framing.StreamLength.bytes, hab, hml, hol, Nat.min_eq_left]
      refine ⟨by simp [Dns.tcpFrame, Dns.beBytes], ?_⟩
      have h := beBytes_two a b
      rw [habv, Slice.len_val] at h
      have h' : [UInt8.ofBitVec a.bv, UInt8.ofBitVec b.bv] =
          Dns.beBytes 2 m.message.val.length := h
      rw [Dns.tcpFrame, List.length_map, ← h']
      rfl

/-- **`write_to_prefix` writes the spec's `frameOf`** (RFC 1035 4.2.2,
RFC 7766 8): when the spec frames the message (it fits the two-octet
length), a frame written into an `out` with room is that frame; when the
spec has no frame for it, `write_to_prefix` refuses it with `Flaw::Size`
and leaves `out` as it was. -/
theorem write_frameOf (m : dns_framing.StreamMessage) (out : Slice U8) :
    ∃ r out', dns_framing.StreamMessage.write_to_prefix m out = ok (r, out') ∧
      match Dns.frameOf wire(m.message.val) with
      | some f => (f.length ≤ out.length → ∃ n : Usize, r = .Ok n ∧ n.val = f.length ∧
          wire(out'.val.take n.val) = f ∧ out'.val.drop n.val = out.val.drop n.val) ∧
        (out.length < f.length → r = .Err .Cut ∧ out' = out)
      | none => r = .Err .Size ∧ out' = out := by
  obtain ⟨r, out', hw, hok, hbig, hcut⟩ := write_tcpFrame m out
  refine ⟨r, out', hw, ?_⟩
  have hfl : (Dns.tcpFrame wire(m.message.val)).length = m.message.length + 2 := by
    simp [Dns.tcpFrame, Slice.length]; omega
  unfold Dns.frameOf
  by_cases h : m.message.length < 2 ^ 16
  · have h' : (wire(m.message.val)).length < 2 ^ 16 := by simpa [Slice.length] using h
    simp only [h', ↓reduceIte]
    refine ⟨fun hr => hok h (by rw [hfl] at hr; exact hr), fun hr => hcut h (by
      rw [hfl] at hr; exact hr)⟩
  · have h' : ¬ (wire(m.message.val)).length < 2 ^ 16 := by simpa [Slice.length] using h
    simp only [h', ↓reduceIte]
    exact hbig (by omega)

/-- **What `write_to_prefix` wrote is read back.** A frame written for a
message that fits the 16-bit length, followed by any octets, is read by
`StreamMessage::parse` as the message and those octets, and by the spec's
`Dns.deframe` as the message and the frames of what follows (RFC 1035
4.2.2, RFC 7766 6.2.1.1 and 8). -/
theorem write_parse (m : dns_framing.StreamMessage) (out : Slice U8)
    (hlen : m.message.length < 2 ^ 16) (hroom : m.message.length + 2 ≤ out.length) :
    ∃ n out', dns_framing.StreamMessage.write_to_prefix m out = ok (.Ok n, out') ∧
      ∀ (s : Slice U8) (more : List U8), s.val = out'.val.take n.val ++ more →
        ∃ r, dns_framing.StreamMessage.parse s = ok r ∧
          r.map (fun p => (wire(p.1.message.val), wire(p.2.val))) =
            some (wire(m.message.val), wire(more)) ∧
          Dns.deframe wire(s.val) =
            (wire(m.message.val) :: (Dns.deframe wire(more)).1, (Dns.deframe wire(more)).2) := by
  obtain ⟨r, out', hw, hok, -, -⟩ := write_tcpFrame m out
  obtain ⟨n, rfl, -, hframe, -⟩ := hok hlen hroom
  refine ⟨n, out', hw, fun s more hs => ?_⟩
  obtain ⟨r, hr, hv, -⟩ := parse_deframe s
  have hml : (wire(m.message.val)).length < 2 ^ 16 := by
    simp only [List.length_map]; exact hlen
  have hs' : wire(s.val) = Dns.tcpFrame wire(m.message.val) ++ wire(more) := by
    rw [hs, List.map_append, hframe]
  refine ⟨r, hr, ?_, ?_⟩
  · rw [hv, hs', Dns.readFrame]
    have hbe : Dns.be16 (Dns.tcpFrame wire(m.message.val) ++ wire(more)) 0 =
        (wire(m.message.val)).length := by
      simpa [Dns.tcpFrame, List.append_assoc] using
        Dns.be16_beBytes_two hml (wire(m.message.val) ++ wire(more))
    have h2 : (Dns.beBytes 2 (wire(m.message.val)).length).length = 2 := by simp [Dns.beBytes]
    rw [hbe]
    simp [Dns.tcpFrame, h2, Dns.slice, List.append_assoc, List.drop_append]
  · rw [hs']
    exact Dns.deframe_tcpFrame hml _

/-! ## EDNS options -/

/-- Octets after `pre` are read at `pre.length + i` as they are on their own. -/
theorem drop_pre {α : Type} (pre y : List α) (i : Nat) :
    (pre ++ y).drop (pre.length + i) = y.drop i := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    rw [List.length_cons, Nat.add_right_comm, List.cons_append, List.drop_succ_cons, ih]

theorem slice_shift (pre x post : Dns.Bytes) (i n : Nat) (h : i + n ≤ x.length) :
    Dns.slice (pre ++ x ++ post) (pre.length + i) n = Dns.slice x i n := by
  simp only [Dns.slice, List.append_assoc]
  rw [drop_pre, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]

/-- `be16` after `pre`. -/
theorem be16_shift (pre x post : Dns.Bytes) (i : Nat) (h : i + 2 ≤ x.length) :
    Dns.be16 (pre ++ x ++ post) (pre.length + i) = Dns.be16 x i := by
  simp only [Dns.be16, slice_shift pre x post i 2 h]

/-- The options filling `[pre.length + q, pre.length + x.length)` of a
message are those filling `[q, x.length)` of `x` alone: `decodeOptions`
reads nothing outside its range. -/
theorem decodeOptions_shift (pre x post : Dns.Bytes) :
    ∀ q, Dns.decodeOptions (pre ++ x ++ post) (pre.length + x.length) (pre.length + q) =
      Dns.decodeOptions x x.length q := by
  intro q
  induction h : x.length - q using Nat.strong_induction_on generalizing q with
  | _ k ih =>
    conv_lhs => rw [Dns.decodeOptions]
    conv_rhs => rw [Dns.decodeOptions]
    by_cases hq : q < x.length
    · have hq' : pre.length + q < pre.length + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]
      by_cases h4 : q + 4 ≤ x.length
      · have e2 : Dns.be16 (pre ++ x ++ post) (pre.length + q + 2) = Dns.be16 x (q + 2) := by
          rw [Nat.add_assoc]; exact be16_shift pre x post (q + 2) (by omega)
        rw [e2]
        by_cases hfit : q + 4 + Dns.be16 x (q + 2) ≤ x.length
        · have hfit' : pre.length + q + 4 + Dns.be16 x (q + 2) ≤ pre.length + x.length := by
            omega
          simp only [hfit, hfit', ↓reduceIte]
          have e0 : Dns.be16 (pre ++ x ++ post) (pre.length + q) = Dns.be16 x q :=
            be16_shift pre x post q (by omega)
          have e4 : Dns.slice (pre ++ x ++ post) (pre.length + q + 4) (Dns.be16 x (q + 2)) =
              Dns.slice x (q + 4) (Dns.be16 x (q + 2)) := by
            rw [Nat.add_assoc]; exact slice_shift pre x post (q + 4) _ (by omega)
          have hrec := ih (x.length - (q + 4 + Dns.be16 x (q + 2))) (by omega)
            (q + 4 + Dns.be16 x (q + 2)) rfl
          rw [show pre.length + q + 4 + Dns.be16 x (q + 2) =
            pre.length + (q + 4 + Dns.be16 x (q + 2)) by omega, hrec, e0, e4]
        · have hfit' : ¬ pre.length + q + 4 + Dns.be16 x (q + 2) ≤ pre.length + x.length := by
            omega
          simp only [hfit, hfit', ↓reduceIte]
      · have n1 : ¬ pre.length + q + 4 + Dns.be16 (pre ++ x ++ post) (pre.length + q + 2) ≤
            pre.length + x.length := by omega
        have n2 : ¬ q + 4 + Dns.be16 x (q + 2) ≤ x.length := by omega
        simp only [n1, n2, ↓reduceIte]
    · have hq' : ¬ pre.length + q < pre.length + x.length := by omega
      simp only [hq, hq', ↓reduceDIte]

theorem split4 (l : List U8) (h : 4 ≤ l.length) :
    ∃ a0 a1 a2 a3 tl, l = a0 :: a1 :: a2 :: a3 :: tl := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: tl, _ => exact ⟨_, _, _, _, _, rfl⟩

/-- `EdnsOption`'s `read` returns on every input. With the four octets of
code and length and the data they count, it gives the spec's code and data
and the octets after them; else `Length`. -/
theorem read_option (s : Slice U8) :
    dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read s ⦃ r =>
      if 4 ≤ s.val.length ∧ 4 + Dns.be16 wire(s.val) 2 ≤ s.val.length then
        ∃ o rest, r = .Ok (o, rest) ∧ o.code.val = Dns.be16 wire(s.val) 0 ∧
          wire(o.data.val) = Dns.slice wire(s.val) 4 (Dns.be16 wire(s.val) 2) ∧
          rest.val = s.val.drop (4 + Dns.be16 wire(s.val) 2)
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
      have hb0 : Dns.be16 wire(s.val) 0 = a0.val * 256 + a1.val := by
        rw [be16_at s.val 0 (by omega), hs]; simp
      have hb2 : Dns.be16 wire(s.val) 2 = a2.val * 256 + a3.val := by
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

/-- `dns_options::options(rdata)` starts with all of `rdata` left. -/
theorem options_start (rdata : Slice U8) :
    ∃ it, dns_options.options rdata = ok it ∧ it.rest = rdata := by
  exact ⟨{ rest := rdata, item := () },
    by simp [dns_options.options, fictionet_pz.Items.new, bind_ok], rfl⟩

/-- One step of `dns_options::options` is the spec's `decodeOptions`
(RFC 6891 6.1.2), wherever OPT's RDATA sits in the message (`pre` before
it, `post` after it). On every list `next` returns. `None` when nothing is
left, which the spec decodes as no more options; the spec's first option of
what is left (its code and its data) and then the options of the octets
after it; or, when the next option's code, length or data runs past the
RDATA, the spec's `optionPastEnd`. -/
theorem options_next (pre post : Dns.Bytes) (it : fictionet_pz.Items dns_options.EdnsOption) :
    ∃ r it', fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next
        { read := dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read } it = ok (r, it') ∧
      Dns.decodeOptions (pre ++ wire(it.rest.val) ++ post) (pre.length + it.rest.val.length)
          pre.length =
        match r with
        | none => .ok []
        | some (.Ok o) =>
          (fun t => ({ code := Dns.bits 16 o.code.val, data := wire(o.data.val) } :
            Dns.EdnsOption) :: t) <$>
            Dns.decodeOptions (pre ++ wire(it'.rest.val) ++ post)
              (pre.length + it'.rest.val.length) pre.length
        | some (.Err _) => .error .optionPastEnd := by
  have hsh := fun (x : Dns.Bytes) =>
    (decodeOptions_shift pre x post 0)
  simp only [Nat.add_zero] at hsh
  unfold fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next
  by_cases h0 : it.rest.val.length = 0
  · have hnil : it.rest.val = [] := List.eq_nil_of_length_eq_zero h0
    simp only [core.slice.Slice.is_empty, Slice.length, h0, decide_true, bind_ok, ↓reduceIte]
    refine ⟨_, _, rfl, ?_⟩
    rw [hnil, Dns.decodeOptions]
    simp
  · have hne : ¬ it.rest.length = 0 := h0
    simp only [core.slice.Slice.is_empty, hne, decide_false, bind_ok, Bool.false_eq_true,
      ↓reduceIte]
    obtain ⟨r, hr, hv⟩ := Library.ok_of_spec (read_option it.rest)
    simp only [hr, bind_ok]
    have hl : (wire(it.rest.val)).length = it.rest.val.length := by simp
    rw [← hl, hsh]
    by_cases hfit : 4 ≤ it.rest.val.length ∧ 4 + Dns.be16 wire(it.rest.val) 2 ≤ it.rest.val.length
    · simp only [hfit, and_self, ↓reduceIte] at hv
      obtain ⟨o, rest, rfl, hcode, hdata, hrest⟩ := hv
      refine ⟨_, _, rfl, ?_⟩
      simp only
      have hl' : (wire(rest.val)).length = rest.val.length := by simp
      rw [← hl', hsh, hrest]
      rw [Dns.decodeOptions]
      have hpos : 0 < (wire(it.rest.val)).length := by simp; omega
      have hfit' : 0 + 4 + Dns.be16 wire(it.rest.val) (0 + 2) ≤ (wire(it.rest.val)).length := by
        simp; omega
      simp only [hpos, hfit', ↓reduceDIte, ↓reduceIte]
      have hpre := decodeOptions_shift
        ((wire(it.rest.val)).take (4 + Dns.be16 wire(it.rest.val) 2))
        ((wire(it.rest.val)).drop (4 + Dns.be16 wire(it.rest.val) 2)) [] 0
      simp only [List.take_append_drop, List.append_nil, Nat.add_zero,
        List.length_take, List.length_drop, List.length_map] at hpre
      have hmin : min (4 + Dns.be16 wire(it.rest.val) 2) it.rest.val.length +
          (it.rest.val.length - (4 + Dns.be16 wire(it.rest.val) 2)) = it.rest.val.length := by
        omega
      rw [hmin] at hpre
      simp only [Nat.zero_add, List.length_map]
      rw [show min (4 + Dns.be16 wire(it.rest.val) 2) it.rest.val.length =
        4 + Dns.be16 wire(it.rest.val) 2 by omega] at hpre
      rw [hpre, List.map_drop]
      simp only [List.length_drop]
      cases Dns.decodeOptions (wire(it.rest.val).drop (4 + Dns.be16 wire(it.rest.val) 2))
          (it.rest.val.length - (4 + Dns.be16 wire(it.rest.val) 2)) 0 with
      | error e => rfl
      | ok t =>
        simp only [Functor.map, Except.map, Except.ok.injEq, List.cons.injEq,
          Dns.EdnsOption.mk.injEq, and_true]
        rw [← hcode]
        exact ⟨rfl, hdata.symm⟩
    · simp only [hfit, ↓reduceIte] at hv
      subst hv
      simp only [Slice.len, bind_ok]
      have hsp := core.slice.Slice.split_at.spec it.rest (Slice.len it.rest) (by simp [Slice.len])
      obtain ⟨⟨s0, s1⟩, hs, -⟩ := Library.ok_of_spec hsp
      simp only [Slice.len] at hs
      rw [hs]
      simp only [bind_ok]
      refine ⟨_, _, rfl, ?_⟩
      rw [Dns.decodeOptions]
      have hpos : 0 < (wire(it.rest.val)).length := by simp; omega
      have hno : ¬ 0 + 4 + Dns.be16 wire(it.rest.val) (0 + 2) ≤ (wire(it.rest.val)).length := by
        simp only [List.length_map, Nat.zero_add]; omega
      simp only [hpos, hno, ↓reduceDIte, ↓reduceIte]

/-- **`dns_options::options` reads the spec's `decodeOptions`** (RFC 6891
6.1.2). The list `options(rdata)` starts with all of `rdata` left, and
wherever OPT's RDATA sits in the message (`pre` before it, `post` after it),
each step of the list returns and is `Dns.decodeOptions` of what is left:
`None` when nothing is left, which the spec decodes as no more options; the
spec's first option of what is left (its code and its data) and then the
options of the octets after it; or, when the next option's code, length or
data runs past the RDATA, the spec's `optionPastEnd`. Reading the list
until `None` or an error is therefore `decodeOptions` of the whole RDATA. -/
theorem options_step :
    (∀ rdata : Slice U8, ∃ it, dns_options.options rdata = ok it ∧ it.rest = rdata) ∧
    ∀ (pre post : Dns.Bytes) (it : fictionet_pz.Items dns_options.EdnsOption),
    ∃ r it', fictionet_pz.Items.Insts.CoreIterTraitsIteratorIteratorResult.next
        { read := dns_options.EdnsOption.Insts.Fictionet_pzReadAError.read } it = ok (r, it') ∧
      Dns.decodeOptions (pre ++ wire(it.rest.val) ++ post) (pre.length + it.rest.val.length)
          pre.length =
        match r with
        | none => .ok []
        | some (.Ok o) =>
          (fun t => ({ code := Dns.bits 16 o.code.val, data := wire(o.data.val) } :
            Dns.EdnsOption) :: t) <$>
            Dns.decodeOptions (pre ++ wire(it'.rest.val) ++ post)
              (pre.length + it'.rest.val.length) pre.length
        | some (.Err _) => .error .optionPastEnd :=
  ⟨options_start, options_next⟩

/-- **The header `EdnsOption::header` writes, then the data, is decoded by
the spec as that option** (RFC 6891 6.1.2: a two-octet OPTION-CODE, a
two-octet OPTION-LENGTH, then OPTION-DATA), before the options that follow
(`rest`) in the RDATA, wherever it sits (`pre`, `post`). Data of more than
65535 octets, which OPTION-LENGTH cannot count, is refused. -/
theorem option_header_decodes (o : dns_options.EdnsOption) (pre rest post : Dns.Bytes) :
    ∃ r, dns_options.EdnsOption.header o = ok r ∧
      (o.data.length ≤ 65535 → ∃ h : Std.Array U8 4#usize, r = .Ok h ∧
        Dns.decodeOptions (pre ++ (wire(h.val) ++ wire(o.data.val) ++ rest) ++ post)
            (pre.length + (4 + o.data.length + rest.length)) pre.length =
          (fun t => ({ code := Dns.bits 16 o.code.val, data := wire(o.data.val) } :
            Dns.EdnsOption) :: t) <$>
            Dns.decodeOptions (pre ++ rest ++ post) (pre.length + rest.length) pre.length) ∧
      (65535 < o.data.length → r = .Err .Length) := by
  unfold dns_options.EdnsOption.header
  by_cases hbig : 65535 < o.data.length
  · have hgt : Slice.len o.data > 65535#usize := by
      simp only [GT.gt, UScalar.lt_equiv, Slice.len_val]; simpa using hbig
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, fun h => absurd h (by omega), fun _ => rfl⟩
  · have hle : ¬ Slice.len o.data > 65535#usize := by
      simp only [GT.gt, UScalar.lt_equiv, Slice.len_val]; simpa using hbig
    obtain ⟨c0, c1, hc, hcv⟩ := be_octets o.code
    obtain ⟨l0, l1, hl, hlv⟩ := length_octets (Slice.len o.data) (by simp only [Slice.len_val]; omega)
    have i0 : ∀ (v : Std.Array U8 2#usize) (a b : U8), v.val = [a, b] →
        Array.index_usize v 0#usize = ok a := by
      intro v a b hv
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec v 0#usize (by simp [hv]))
      rw [hx, hxv]; simp [hv]
    have i1 : ∀ (v : Std.Array U8 2#usize) (a b : U8), v.val = [a, b] →
        Array.index_usize v 1#usize = ok b := by
      intro v a b hv
      obtain ⟨x, hx, hxv⟩ := Library.ok_of_spec (Array.index_usize_spec v 1#usize (by simp [hv]))
      rw [hx, hxv]; simp [hv]
    simp only [hle, ↓reduceIte, Pz.u16_new, lift, bind_ok, i0 _ _ _ hc, i1 _ _ _ hc,
      i0 _ _ _ hl, i1 _ _ _ hl]
    refine ⟨_, rfl, fun _ => ⟨_, rfl, ?_⟩, fun h => absurd h hbig⟩
    have hsh := decodeOptions_shift pre (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest)
      post 0
    have hsh2 := decodeOptions_shift pre rest post 0
    simp only [Nat.add_zero] at hsh hsh2
    have hlen : (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest).length =
        4 + o.data.length + rest.length := by simp [Slice.length]; omega
    simp only [Array.make_val]
    rw [← hlen, hsh, hsh2, Dns.decodeOptions]
    have hx : wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest =
        wire([c0, c1, l0, l1] ++ o.data.val) ++ rest := by simp
    have hb2 : Dns.be16 (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest) 2 =
        o.data.length := by
      rw [hx]
      have := be16_shift [] (wire([c0, c1, l0, l1] ++ o.data.val)) rest 2 (by simp)
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
      rw [this, be16_at _ 2 (by simp)]
      simp only [List.cons_append, List.getElem!_cons_succ, List.getElem!_cons_zero, hlv,
        Slice.len_val]
    have hb0 : Dns.be16 (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest) 0 = o.code.val := by
      rw [hx]
      have := be16_shift [] (wire([c0, c1, l0, l1] ++ o.data.val)) rest 0 (by simp)
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at this
      rw [this, be16_at _ 0 (by simp)]
      simp only [List.cons_append, List.getElem!_cons_succ, List.getElem!_cons_zero, hcv]
    have hd : Dns.slice (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest) 4 o.data.length =
        wire(o.data.val) := by
      have := slice_shift (wire([c0, c1, l0, l1])) (wire(o.data.val)) rest 0 o.data.length
        (by simp [Slice.length])
      simp only [List.length_map, List.length_cons, List.length_nil, Nat.add_zero] at this
      rw [this]
      simp [Dns.slice, Slice.length]
    have hpos : 0 < (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest).length := by
      rw [hlen]; omega
    have hfit : 0 + 4 + Dns.be16 (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest) (0 + 2) ≤
        (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest).length := by
      rw [Nat.zero_add, hb2, hlen]; omega
    simp only [hpos, hfit, ↓reduceDIte, ↓reduceIte]
    rw [Nat.zero_add, hb2, hb0, hd]
    have hrec := decodeOptions_shift (wire([c0, c1, l0, l1]) ++ wire(o.data.val)) rest [] 0
    simp only [List.append_nil, Nat.add_zero, List.length_append, List.length_map,
      List.length_cons, List.length_nil] at hrec
    rw [show (wire([c0, c1, l0, l1]) ++ wire(o.data.val) ++ rest).length =
      0 + 1 + 1 + 1 + 1 + o.data.val.length + rest.length by simp [List.length_append]; omega,
      show 4 + o.data.length = 0 + 1 + 1 + 1 + 1 + o.data.val.length by simp [Slice.length],
      hrec]
    cases Dns.decodeOptions rest rest.length 0 <;> rfl




/-! ## The header -/

/-- The spec's header reads only the first four octets. -/
theorem decodeHeader_take (m : Dns.Bytes) : Dns.decodeHeader m = Dns.decodeHeader (m.take 4) := by
  have ho : ∀ i, i < 4 → Dns.octet (m.take 4) i = Dns.octet m i := by
    intro i hi
    simp only [Dns.octet, List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  have hb : Dns.be16 (m.take 4) 0 = Dns.be16 m 0 := by
    simp [Dns.be16, Dns.slice, List.take_take]
  simp only [Dns.decodeHeader, ho 2 (by omega), ho 3 (by omega), hb]

/-- **`Header::read_from_prefix` reads the spec's header** (RFC 1035
4.1.1). Fewer than twelve octets are refused. Otherwise the header it reads
and the octets after the twelve are what follows: its ID and flags give the
spec's `decodeHeader` of the message, its ID is the spec's ID, and its four
counts are the spec's QDCOUNT, ANCOUNT, NSCOUNT and ARCOUNT, the two-octet
numbers at octets 4, 6, 8 and 10 that `Dns.decodeWith` reads. -/
theorem header_read (s : Slice U8) :
    ∃ r, dns_message.Header.Insts.Fictionet_pzFromBytes.read_from_prefix s = ok r ∧
      (s.length < 12 → r = .Err ()) ∧
      (12 ≤ s.length → ∃ h rest, r = .Ok (h, rest) ∧ rest.val = s.val.drop 12 ∧
        Dns.decodeHeader wire(s.val) = Dns.decodeHeader wire(h.id.val ++ h.flags.val) ∧
        (core.num.U16.from_be_bytes h.id).val = (Dns.decodeHeader wire(s.val)).id.val ∧
        (core.num.U16.from_be_bytes h.questions).val = Dns.be16 wire(s.val) 4 ∧
        (core.num.U16.from_be_bytes h.answers).val = Dns.be16 wire(s.val) 6 ∧
        (core.num.U16.from_be_bytes h.authorities).val = Dns.be16 wire(s.val) 8 ∧
        (core.num.U16.from_be_bytes h.additionals).val = Dns.be16 wire(s.val) 10) := by
  rw [dns_message.Header.read_from_prefix_eq]
  refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
  · simp [Pz.readOf, h]
  · have hn : ¬ s.length < (12#usize).val := by simp; omega
    have hl : 12 ≤ s.val.length := h
    simp only [Pz.readOf, hn, ↓reduceDIte]
    refine ⟨_, _, rfl, by simp [Pz.drop_after], ?_⟩
    have hg : ∀ i, i < 12 → (Pz.headOf 12#usize s hn).val[i]! = s.val[i]! := by
      intro i hi
      rw [Pz.headOf_val]
      exact Pz.take_get _ _ _ (by simpa using hi)
    simp only [dns_message.Header.ofBytes, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega),
      hg 3 (by omega), hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega),
      hg 8 (by omega), hg 9 (by omega), hg 10 (by omega), hg 11 (by omega), Pz.be16_val]
    obtain ⟨a0, a1, a2, a3, tl, hs⟩ := split4 s.val (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [decodeHeader_take, decodeHeader_take wire(_ ++ _)]
      simp [hs]
    · simp only [Dns.decodeHeader, Dns.bits]
      rw [be16_at s.val 0 (by omega)]
      have : s.val[0]!.val * 256 + s.val[1]!.val < 65536 := by
        have : s.val[0]!.val < 256 := by scalar_tac
        have : s.val[1]!.val < 256 := by scalar_tac
        omega
      simp only [Nat.zero_add]
      omega
    · rw [be16_at s.val 4 (by omega)]
    · rw [be16_at s.val 6 (by omega)]
    · rw [be16_at s.val 8 (by omega)]
    · rw [be16_at s.val 10 (by omega)]

end DnsFraming
