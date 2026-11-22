import FictionetProtoIp
import IpProtoSpec
import Ipv4HeaderRfc

/-! # A whole IPv4 datagram against RFC 791 3.1 and RFC 1122 3.2.1

`ip::read_ipv4` reads the octets the link delivered: the header through
`ip::ReadIpv4` (`Ipv4HeaderRfc.ipv4_header_decode`), then Total Length
against the octets there are. `ipv4_datagram_decode` states it against the
receive rules of `rfc/ip` (`Ipv4HasError`, `Ipv4MustReject`, `Ipv4Valid`)
and the datagram's meaning (`ipv4Meaning`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

namespace Ipv4Datagram

local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- The reader's `byte`. -/
abbrev byte := ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte

/-! ## The loop that feeds the reader -/

/-- When the reader is full: it has finished or holds an output. -/
def full (s : ip.ReadIpv4) : Bool := s.done || s.out.isSome

theorem full_spec (s : ip.ReadIpv4) :
    ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full s = ok (full s) := by
  unfold ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.full full
  cases s.done <;> simp [core.option.Option.is_some]

/-- A full reader takes no byte. -/
theorem byte_full (s : ip.ReadIpv4) (h : full s = true) (x : U8) : byte s x = ok s := by
  unfold byte ip.ReadIpv4.Insts.Fictionet_codecParseBytewise.byte
  rw [full_spec]
  simp [h]

/-- A full reader takes none of a list of bytes. -/
theorem fold_full (s : ip.ReadIpv4) (h : full s = true) (l : List U8) :
    l.foldlM byte s = ok s := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa [List.foldlM_cons, byte_full s h x] using ih

/-- `feed_ipv4`'s loop from position `at` gives the reader every byte from
`at` on, one at a time: once it is full, the bytes left change nothing. -/
theorem feed_loop : ∀ (k : Nat) (s : ip.ReadIpv4) (bytes : Slice U8) (pos : Usize),
    bytes.val.length - pos.val = k →
    ip.feed_ipv4_loop s bytes pos = (bytes.val.drop pos.val).foldlM byte s := by
  intro k
  induction k with
  | zero =>
    intro s bytes pos hk
    rw [ip.feed_ipv4_loop]
    have hd : bytes.val.drop pos.val = [] := List.drop_eq_nil_of_le (by omega)
    have hl : ¬ (pos < Slice.len bytes) := by
      simp only [Slice.len, UScalar.lt_equiv]; scalar_tac
    simp [hl, hd]
    rfl
  | succ k ih =>
    intro s bytes pos hk
    rw [ip.feed_ipv4_loop]
    have hlt : pos.val < bytes.val.length := by omega
    have hl : pos < Slice.len bytes := by
      simp only [Slice.len, UScalar.lt_equiv]; scalar_tac
    have hd : bytes.val.drop pos.val = bytes.val[pos.val] :: bytes.val.drop (pos.val + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hd, List.foldlM_cons]
    simp only [hl, ↓reduceIte, full_spec]
    cases hf : full s
    · have hidx : Slice.index_usize bytes pos = ok bytes.val[pos.val] := by
        simp [Slice.index_usize, hlt]
        rfl
      obtain ⟨p1, hp1, hp1v⟩ : ∃ p1, pos + 1#usize = ok p1 ∧ p1.val = pos.val + 1 := by
        have hs := Usize.add_spec (x := pos) (y := 1#usize) (by scalar_tac)
        cases he : pos + 1#usize <;> simp_all
      have hrest : bytes.val.drop p1.val = bytes.val.drop (pos.val + 1) := by rw [hp1v]
      have ih' : ∀ t, ip.feed_ipv4_loop t bytes p1 =
          (bytes.val.drop (pos.val + 1)).foldlM byte t := fun t => by
        rw [ih t bytes p1 (by omega), hrest]
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hidx, hp1, ih']
      rfl
    · simp [byte_full s hf, fold_full s hf]

/-! ## The whole datagram -/

/-- Framed options that break no rule of their definitions interpret. -/
theorem interpret_ok : ∀ (items : List (Nat × RawOption)),
    (∀ p o, (p, o) ∈ items → ipv4OptionErrors p o = []) →
    ∃ l, interpretAll items = .ok l
  | [], _ => ⟨[], rfl⟩
  | (p, o) :: rest, h => by
    obtain ⟨l, hl⟩ := interpret_ok rest fun p' o' m => h p' o' (List.mem_cons_of_mem _ m)
    refine ⟨(p, decodeIpv4Option o) :: l, ?_⟩
    simp only [interpretAll, interpretIpv4Option, h p o List.mem_cons_self, hl]
    rfl


theorem header_len_le (b : Bytes) : v4HeaderLen b ≤ 60 := by
  unfold v4HeaderLen v4Ihl
  omega

/-- RFC 791 3.1 and 3.2, RFC 1122 3.2.1.1 and 3.2.1.2, receiving a datagram:
`ip::read_ipv4`, given the octets the link delivered, refuses every
datagram a rule says must be rejected (`Ipv4MustReject`), accepts every
datagram that breaks no rule (`Ipv4Valid`), and refuses only for a rule the
octets really break (`Ipv4HasError`), each Rust error for the spec errors it
can come from: `Cut` for a datagram shorter than its header or than Total
Length (`.truncated`), `Version` for `.badVersion`, `Checksum` for
`.badChecksum`, `Option` for an option error. What it accepts breaks only
rules on the sender that a receiver may accept (RFC 791 3.2: "accept any
datagram that it can interpret"), has its meaning (`ipv4Meaning`) with the
data the header's payload length names, and gives every field the spec
reads from the octets, with the options as octets 20 to the header length. -/
theorem ipv4_datagram_decode (bytes : Slice U8) :
    ip.read_ipv4 bytes ⦃ r =>
      (Ipv4MustReject (wire bytes.val) → ∃ e, r = .Err e) ∧
      (Ipv4Valid (wire bytes.val) → ∃ h, r = .Ok h) ∧
      match r with
      | .Ok h =>
        (∀ e, Ipv4HasError (wire bytes.val) e → e.mandatory = false) ∧
        (∃ d, ipv4Meaning (wire bytes.val) = some d ∧ d.payload.length = h.payload_length.val) ∧
        h.traffic_class.val = v4Tos (wire bytes.val) ∧
        h.payload_length.val = v4TotalLength (wire bytes.val) - v4HeaderLen (wire bytes.val) ∧
        h.identification.val = v4Identification (wire bytes.val) ∧
        h.dont_fragment = v4DF (wire bytes.val) ∧ h.more_fragments = v4MF (wire bytes.val) ∧
        h.fragment_offset.val = v4FragmentOffset (wire bytes.val) ∧
        h.ttl.val = v4Ttl (wire bytes.val) ∧ h.protocol.val = v4Protocol (wire bytes.val) ∧
        beNat (wire h.source.val) 0 4 = v4Src (wire bytes.val) ∧
        beNat (wire h.destination.val) 0 4 = v4Dst (wire bytes.val) ∧
        h.options.start.val = 20 ∧ h.options.end.val = v4HeaderLen (wire bytes.val)
      | .Err e =>
        (∃ E, Ipv4HasError (wire bytes.val) E) ∧
        (match e with
         | .Cut => Ipv4HasError (wire bytes.val) .truncated
         | .Version => Ipv4HasError (wire bytes.val) .badVersion
         | .Length =>
           Ipv4HasError (wire bytes.val) .badIhl ∨ Ipv4HasError (wire bytes.val) .badTotalLength ∨
             Ipv4HasError (wire bytes.val) .truncated ∨ Ipv4HasError (wire bytes.val) .badChecksum
         | .Reserved =>
           Ipv4HasError (wire bytes.val) .reservedFlag ∨ Ipv4HasError (wire bytes.val) .truncated ∨
             Ipv4HasError (wire bytes.val) .badChecksum
         | .Checksum => Ipv4HasError (wire bytes.val) .badChecksum
         | .Option =>
           Ipv4HasError (wire bytes.val) .truncated ∨ Ipv4HasError (wire bytes.val) .badChecksum ∨
             ∃ p, Ipv4HasError (wire bytes.val) (.optionNoLength p) ∨
               Ipv4HasError (wire bytes.val) (.optionBadLength p) ∨
               Ipv4HasError (wire bytes.val) (.nonzeroPadding p) ∨
               Ipv4HasError (wire bytes.val) (.optionBadPointer p) ∨
               Ipv4HasError (wire bytes.val) (.optionBadFlag p) ∨
               Ipv4HasError (wire bytes.val) (.optionNoRoom p)
         | _ => False) ⦄ := by
  have old := Ipv4HeaderRfc.ipv4_header_decode bytes.val
  obtain ⟨N, hN⟩ : ∃ N, ip.ReadIpv4.new = ok N := ⟨_, rfl⟩
  rw [hN, bind_ok] at old
  unfold ip.read_ipv4 ip.feed_ipv4
  rw [hN, bind_ok, feed_loop _ N bytes 0#usize rfl]
  rw [show ((0#usize : Usize).val) = 0 from rfl, List.drop_zero]
  apply WP.spec_bind old
  intro s hs
  rcases ho : s.out with _ | ⟨_ | e⟩
  · rw [Ipv4HeaderRfc.next_none s ho, WP.spec_ok, WP.uncurry'_pair] at hs
    simp only [WP.spec_ok]
    exact ⟨fun _ => ⟨_, rfl⟩, fun hv => absurd hs (hv _), ⟨_, hs⟩, hs⟩
  · obtain ⟨H, hH⟩ : ∃ H, ip.ReadIpv4.impl.header { s with out := none } = ok H :=
      ⟨_, Ipv4HeaderRfc.header_eq _⟩
    rw [Ipv4HeaderRfc.next_ok s ho, hH, bind_ok, WP.spec_ok, WP.uncurry'_pair] at hs
    have hH' : ip.ReadIpv4.impl.header { s with out := some (.Ok ()) } = ok H := by
      rw [← hH, Ipv4HeaderRfc.header_eq, Ipv4HeaderRfc.header_eq]
    simp only [hH', bind_ok]
    obtain ⟨tr, hle, -, hframe, -, hitems, -, herrs, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11,
      f12⟩ := hs
    have hl60 := header_len_le (wire bytes.val)
    have hpl := H.payload_length.hBounds
    unfold ip.whole_ipv4
    obtain ⟨t, ht, htv⟩ : ∃ t : Usize,
        (core.convert.num.FromUsizeU16.from H.payload_length : Usize) + H.options.end = ok t ∧
          t.val = v4TotalLength (wire bytes.val) := by
      have hs := Usize.add_spec (x := core.convert.num.FromUsizeU16.from H.payload_length)
        (y := H.options.end) (by simp only [core.convert.num.FromUsizeU16.from_val_eq]; scalar_tac)
      cases he : (core.convert.num.FromUsizeU16.from H.payload_length : Usize) + H.options.end <;>
        simp_all [core.convert.num.FromUsizeU16.from_val_eq]
    simp only [lift, bind_ok, ht]
    have hlen : (Slice.len bytes).val = (wire bytes.val).length := by simp [Slice.len]
    by_cases hgt : t > Slice.len bytes
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hcut : Ipv4HasError (wire bytes.val) .truncated := by
        have : (Slice.len bytes).val < t.val := hgt
        exact Or.inr (Or.inr ⟨tr.1, by omega⟩)
      exact ⟨fun _ => ⟨_, rfl⟩, fun hv => absurd hcut (hv _), ⟨_, hcut⟩, hcut⟩
    · simp only [hgt, ↓reduceIte, WP.spec_ok]
      have hfit : v4TotalLength (wire bytes.val) ≤ (wire bytes.val).length := by
        have : ¬ (Slice.len bytes).val < t.val := hgt
        omega
      have hmay : ∀ e, Ipv4HasError (wire bytes.val) e → e.mandatory = false := by
        intro e he
        rcases herrs e he with ⟨hs, -⟩ | rfl | ⟨p, rfl | rfl⟩
        · omega
        all_goals rfl
      obtain ⟨l, hl⟩ := interpret_ok _ hitems
      have hmean : ∃ d, ipv4Meaning (wire bytes.val) = some d ∧
          d.payload.length = H.payload_length.val := by
        unfold ipv4Meaning
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨tr.1, tr.2.2.1, hle, hfit, hframe⟩)]
        simp only [hl]
        refine ⟨_, rfl, ?_⟩
        simp only [slice, List.length_take, List.length_drop, f2]
        omega
      exact ⟨fun ⟨e, he, hm⟩ => absurd (hmay e he) (by simp [hm]), fun _ => ⟨_, rfl⟩, hmay,
        hmean, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩
  · rw [Ipv4HeaderRfc.next_err s e ho, WP.spec_ok, WP.uncurry'_pair] at hs
    simp only [WP.spec_ok]
    refine ⟨fun _ => ⟨_, rfl⟩, fun hv => absurd hs.1 (fun ⟨E, hE⟩ => hv E hE), hs.1, ?_⟩
    have h2 := hs.2
    cases e <;> first | exact h2 | exact h2.elim

#print axioms ipv4_datagram_decode

end Ipv4Datagram
