import CodecMeaning.Gathered
import CodecMeaning.Emit
import CodecMeaning.Fixed
import FictionetProtoUdp
import UdpProtoSpec

/-! # The UDP header

The header is a `layout_fixed!` struct (`protocols/udp/src/udp.rs`). Its decode,
rule and encode are proved here from their translation; what the parser,
`Layout::read` and the emitter do follows from the theorems the codec proves once
for every fixed-size struct (`gathered_reads`, `fixed_read_sound`). The rest joins
that to the wire spec (RFC 768, Format and Fields). -/

open Aeneas Aeneas.Std Result fictionet_codec fictionet_proto_udp CodecInputProofs Wire CodecMeaning

namespace UdpHeader

/-- The big-endian 16-bit field at octet `k`. -/
def field16 (l : Bytes) (k : Nat) : U16 := uintOf .U16 (beNat ((l.drop k).take 2))

/-- The header in the first 8 octets: four big-endian 16-bit fields. -/
def headerValue (l : Bytes) : udp.Header :=
  { source := field16 l 0, destination := field16 l 2, length := field16 l 4,
    checksum := field16 l 6 }

/-- After 6 octets a Length below 8 is refused; else 8 octets are the header. On fewer it
wants more, and ending there refuses with `Cut` unless no octet came. -/
def headerReads (l : Bytes) : Verdict udp.Header udp.Error :=
  if 6 ≤ l.length ∧ beNat ((l.drop 4).take 2) < 8 then .refuse .Length 6
  else if 8 ≤ l.length then .last (headerValue l) 8
  else .short (if l = [] then .nothing else .refuse (.Shape .Cut))

theorem field16_val (l : Bytes) (k : Nat) (h : k + 2 ≤ l.length) :
    (field16 l k).val = beNat ((l.drop k).take 2) := by
  have hn := beNat_lt ((l.drop k).take 2)
  rw [show ((l.drop k).take 2).length = 2 by simp; omega] at hn
  rw [field16, uintOf_val]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

local notation "HeaderLayout" =>
  udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error

theorem width16 : layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.WIDTH = 2#usize := by
  unfold layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.WIDTH; rfl

/-- The header's 8 octets. -/
theorem header_size : udp.Header.CODEC.SIZE = ok 8#usize := by
  unfold udp.Header.CODEC.SIZE
  simp only [width16, usize_add_eq 0#usize 2#usize 2#usize (by simp), usize_add_eq 2#usize 2#usize 4#usize (by simp),
    usize_add_eq 4#usize 2#usize 6#usize (by simp), usize_add_eq 6#usize 2#usize 8#usize (by simp), bind_ok]

/-- `layout_fixed!`'s decode: the four fields at octets 0, 2, 4 and 6. -/
theorem header_decode (s : Slice U8) (h : 8 ≤ s.val.length) :
    udp.Header.Insts.Fictionet_codecFixedFixedError.decode s = ok (headerValue s.val) := by
  have w := width16
  have hsize := header_size
  obtain ⟨p, hp, hpv⟩ := slice_prefix s 8#usize (by simpa using h)
  have g : ∀ k : Usize, k.val + 2 ≤ 8 → layout.IntU16Be.Insts.Fictionet_codecFixedFixedWireU16.get p k =
      ok (field16 s.val k.val) := fun k hk => by
    rw [u16be_get p k (by rw [hpv]; simp; omega), hpv, field16, List.drop_take]
    congr 3; simp [List.take_take]; omega
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.decode
  simp only [hsize, bind_ok, hp, w, usize_add_eq 0#usize 2#usize 2#usize (by simp),
    usize_add_eq 2#usize 2#usize 4#usize (by simp), usize_add_eq 4#usize 2#usize 6#usize (by simp),
    g 0#usize (by simp), g 2#usize (by simp), g 4#usize (by simp), g 6#usize (by simp)]
  rfl

/-- `layout_fixed!`'s rule, with all 8 octets there: Length at least 8, else
`Error::Length` where Length ends. -/
theorem header_rule (v : udp.Header) :
    udp.Header.Insts.Fictionet_codecFixedFixedError.rule v 8#usize =
      ok (if v.length >= 8#u16 then .Ok () else .Err (.Length, 6#usize)) := by
  have w := width16
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.rule
  simp only [w, usize_add_eq 0#usize 2#usize 2#usize (by simp), usize_add_eq 2#usize 2#usize 4#usize (by simp),
    usize_add_eq 4#usize 2#usize 6#usize (by simp), bind_ok]
  split_ifs <;> simp_all

/-- `Layout::read` for the header gives only what its spec reads: from the
generic `fixed_read_sound` and the header's decode and rule. -/
theorem header_read_sound : ReadSound (HeaderLayout).read headerReads := by
  refine fixed_read_sound _ 8#usize headerReads ?_ fun s hs => ⟨_, _, header_decode s (by simpa using hs),
    header_rule _, fun hr => ?_⟩
  · exact (show udp.Header.Insts.Fictionet_codecFixedFixedError.SIZE = _ by
      unfold udp.Header.Insts.Fictionet_codecFixedFixedError.SIZE; exact header_size)
  · have h8 : 8 ≤ s.val.length := by simpa using hs
    have hl : 8 ≤ (headerValue s.val).length.val := by
      by_contra hc
      have : ¬ (headerValue s.val).length >= 8#u16 := by scalar_tac
      simp [this] at hr
    have hv := field16_val s.val 4 (by omega)
    simp only [headerValue] at hl
    simp [headerReads, h8, show ¬ beNat ((s.val.drop 4).take 2) < 8 by omega]

/-! ## The parser -/

/-- The rule the first octets of a header break: Length below 8, once its two
octets (4 and 5) are there. -/
def headerCheck (q : Bytes) : Option (udp.Error × Usize) :=
  if 6 ≤ q.length ∧ beNat ((q.drop 4).take 2) < 8 then some (.Length, 6#usize) else none

/-- `layout_fixed!`'s rule with the first `k` octets there: Length at least 8
once its octets are, else `Error::Length` where Length ends. -/
theorem header_rule_at (v : udp.Header) (k : Usize) :
    udp.Header.Insts.Fictionet_codecFixedFixedError.rule v k =
      ok (if 6 ≤ k.val ∧ ¬ v.length >= 8#u16 then .Err (.Length, 6#usize) else .Ok ()) := by
  have w := width16
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.rule
  simp only [w, usize_add_eq 0#usize 2#usize 2#usize (by simp),
    usize_add_eq 2#usize 2#usize 4#usize (by simp), usize_add_eq 4#usize 2#usize 6#usize (by simp),
    bind_ok]
  by_cases hk : 6 ≤ k.val
  · have hk' : k >= 6#usize := by scalar_tac
    by_cases hl : v.length >= 8#u16
    · simp [hk', hl]
    · simp [hk', hl, hk]
  · have hk' : ¬ k >= 6#usize := by scalar_tac
    simp [hk', hk]

/-- Octets 4 and 5 of a prefix of at least 6 octets are those of the whole. -/
theorem length_octets (q : Bytes) (n : Nat) (h : 6 ≤ n) :
    ((q.take n).drop 4).take 2 = (q.drop 4).take 2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem field16_take (l : Bytes) (k n : Nat) (h : k + 2 ≤ n) :
    field16 (l.take n) k = field16 l k := by
  unfold field16
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem headerValue_take (l : Bytes) : headerValue (l.take 8) = headerValue l := by
  simp only [headerValue, field16_take l 0 8 (by omega), field16_take l 2 8 (by omega),
    field16_take l 4 8 (by omega), field16_take l 6 8 (by omega)]

/-- What the header's decode and rule give the parser, and the laws of its
rule. -/
theorem header_meaning :
    FixedMeaning udp.Header.Insts.Fictionet_codecFixedFixedError 8#usize headerValue headerCheck
      (.Shape .Cut) where
  pos := by simp
  settle := fun h k hl hk _ => by
    refine ⟨headerValue h.val, header_decode h (by simp at hl; omega), ?_, fun _ => rfl⟩
    refine (header_rule_at _ _).trans ?_
    congr 1
    replace hl : h.val.length = 8 := by simpa using hl
    replace hk : k.val ≤ 8 := by simpa using hk
    have hlen : (h.val.take k.val).length = k.val := by simp; omega
    unfold headerCheck ruleResult
    by_cases h6 : 6 ≤ k.val
    · have hv := field16_val h.val 4 (by omega)
      have hb : beNat (((h.val.take k.val).drop 4).take 2) = (headerValue h.val).length.val := by
        rw [length_octets _ _ h6]
        exact hv.symm
      by_cases hl8 : (headerValue h.val).length >= 8#u16
      · have : ¬ beNat (((h.val.take k.val).drop 4).take 2) < 8 := by rw [hb]; scalar_tac
        simp [h6, hl8, this]
      · have : beNat (((h.val.take k.val).drop 4).take 2) < 8 := by rw [hb]; scalar_tac
        simp [h6, hl8, this, hlen]
    · simp [h6, hlen]
  nil := by simp [headerCheck]
  first := fun q e j _ hq => by
    unfold headerCheck at hq ⊢
    split at hq
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      have h6 : (6#usize).val = 6 := by simp
      rw [h6]
      refine ⟨hc.1, ?_, fun i hi => ?_⟩
      · have : 6 ≤ (q.take 6).length := by simp; omega
        simp [length_octets q 6 le_rfl, hc.2, hc.1]
      · simp only [List.length_take]
        simp; intro h; omega
    · cases hq
  closed := fun q _ hq i => by
    unfold headerCheck at hq ⊢
    split at hq
    · cases hq
    · rename_i hc
      by_cases h6 : 6 ≤ (q.take i).length
      · have hi : 6 ≤ i := by simp at h6; omega
        have : ¬ beNat (((q.take i).drop 4).take 2) < 8 := by
          rw [length_octets q i hi]
          intro hb
          exact hc ⟨by simp at h6; omega, hb⟩
        simp [this]
      · simp at h6 ⊢
        intro a b
        omega
  cut := rfl

/-- The parser's verdict is `headerReads`. -/
theorem header_verdict (l : Bytes) :
    gatheredReads 8#usize headerValue headerCheck (.Shape .Cut) l = headerReads l := by
  have h8 : (8#usize).val = 8 := by simp
  unfold gatheredReads headerReads
  rw [h8]
  by_cases h6 : 6 ≤ l.length ∧ beNat ((l.drop 4).take 2) < 8
  · have : headerCheck (l.take 8) = some (.Length, 6#usize) := by
      unfold headerCheck
      have hx : 6 ≤ (l.take 8).length ∧ beNat (((l.take 8).drop 4).take 2) < 8 :=
        ⟨by simp; omega, by rw [length_octets l 8 (by omega)]; exact h6.2⟩
      simp only [hx, and_self, ↓reduceIte]
    simp only [this, h6, and_self, ↓reduceIte]
    rfl
  · have : headerCheck (l.take 8) = none := by
      unfold headerCheck
      simp only [ite_eq_right_iff, reduceCtorEq, imp_false]
      rintro ⟨a, b⟩
      apply h6
      have a' : 6 ≤ l.length := by simp at a; omega
      exact ⟨a', by rwa [length_octets l 8 (by omega)] at b⟩
    simp only [this, h6, ↓reduceIte, headerValue_take]

/-- The header parser from its start reads `headerReads`: one parser for
every fixed-size struct (`gathered_reads`), with the header's decode and rule. -/
theorem header_reads (s : fixed.Gathered udp.Header udp.Error 8#usize)
    (hs : (HeaderLayout).parser = ok s) :
    (layoutParser HeaderLayout).ReadsFrom s headerReads := by
  have h := gathered_reads header_meaning s hs
  rw [funext header_verdict] at h
  exact h

/-- The header has a parser. -/
theorem header_new_total : ∃ s, (HeaderLayout).parser = ok s := ⟨_, rfl⟩

/-! ## What the header writes -/

/-- `layout_fixed!`'s encode into eight zero octets: the four fields
big-endian, two octets each, in order. -/
theorem header_encode (v : udp.Header) (out : Slice U8) (hout : out.val = List.replicate 8 0#u8) :
    ∃ o, udp.Header.Insts.Fictionet_codecFixedFixedError.encode v out = ok o ∧
      o.val = beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
        (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val)) := by
  have w := width16
  have hlen : out.val.length = 8 := by rw [hout]; simp
  unfold udp.Header.Insts.Fictionet_codecFixedFixedError.encode
  have hsize := header_size
  obtain ⟨⟨o0, back⟩, hidx, ho0v, -, hback⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ({ «end» := 8#usize } : core.ops.range.RangeTo Usize) out (by simp [Slice.length, hlen]))
  have ho0 : o0.val = List.replicate 8 0#u8 := by
    rw [ho0v, hout]; simp [List.slice]
  obtain ⟨o1, h1, h1v⟩ := u16be_put v.source o0 0#usize (by rw [ho0]; simp)
  obtain ⟨o2, h2, h2v⟩ := u16be_put v.destination o1 2#usize (by rw [h1v]; simp [ho0])
  obtain ⟨o3, h3, h3v⟩ := u16be_put v.length o2 4#usize (by rw [h2v, h1v]; simp [ho0])
  obtain ⟨o4, h4, h4v⟩ := u16be_put v.checksum o3 6#usize (by rw [h3v, h2v, h1v]; simp [ho0])
  refine ⟨back o4, ?_, ?_⟩
  · simp only [hsize, bind_ok, core.slice.index.Slice.index_mut]
    simp [hidx, h1, w, usize_add_eq 0#usize 2#usize 2#usize (by simp), h2,
      usize_add_eq 2#usize 2#usize 4#usize (by simp), h3,
      usize_add_eq 4#usize 2#usize 6#usize (by simp), h4]
  · have ho4 : o4.val.length = 8 := by rw [h4v, h3v, h2v, h1v, ho0]; simp
    rw [hback, hout, show List.replicate 8 0#u8 = List.replicate 8 0#u8 from rfl]
    have hset : (List.replicate 8 0#u8).setSlice! 0 o4.val = o4.val := by
      simp only [List.setSlice!, List.take_zero, List.nil_append, List.length_replicate, ho4,
        Nat.sub_zero, Nat.min_self, Nat.zero_add, List.take_of_length_le (le_of_eq ho4)]
      simp
    rw [hset, h4v, h3v, h2v, h1v, ho0]
    simp [beBytes]

/-- What `Layout::emitter` gives for a header: when Length is at least 8, an
emitter that writes the four fields big-endian, two octets each, in order;
otherwise the refusal `Error::Length` (RFC 768 Fields). -/
theorem header_emitter (v : udp.Header) (bytes : Slice U8) :
    EmitsAs (HeaderLayout).emitEmitInst ((HeaderLayout).emitter v bytes)
      (if 8 ≤ v.length.val then
        .Ok (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
          (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val)))
      else .Err .Length) := by
  have h8 : (8#usize).val = 8 := by simp
  by_cases hl : 8 ≤ v.length.val
  · have hge : v.length >= 8#u16 := by scalar_tac
    obtain ⟨o, ho, hov⟩ := header_encode v (Array.to_slice (Array.repeat 8#usize 0#u8))
      (by simp [Array.val_to_slice, Array.repeat_val])
    simp only [hl, ↓reduceIte, EmitsAs]
    refine ⟨⟨Array.from_slice (Array.repeat 8#usize 0#u8) o, 0#usize⟩, ?_, ?_⟩
    · show udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error.emitter v bytes = _
      simp [udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error.emitter,
        fixed.fixed_bytes, header_rule_at, hge, lift,
        Array.to_slice_mut, ho, emit.PutArray.new]
    · have hw := putArray_writes (Array.from_slice (Array.repeat 8#usize 0#u8) o) _ rfl
      rwa [Array.from_slice_val _ _ (by rw [hov]; simp [beBytes]), hov] at hw
  · have hlt : ¬ v.length >= 8#u16 := by scalar_tac
    simp only [hl, ↓reduceIte, EmitsAs]
    show udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error.emitter v bytes = _
    simp [udp.Header.Insts.Fictionet_codecLayoutLayoutAHeaderErrorGatheredHeaderError8PutArray8Error.emitter,
      fixed.fixed_bytes, header_rule_at, hlt]

/-- The spec's octet for a translated byte. -/
def oct (b : U8) : UInt8 := ⟨b.bv⟩
theorem beNat_two (x y : U8) : beNat [x, y] = Udp.be16 (oct x) (oct y) := rfl

/-- The header's fields as the spec's `Udp.Header` (RFC 768, Format). -/
def specHeader (h : udp.Header) : Udp.Header :=
  { srcPort := h.source.val, dstPort := h.destination.val, length := h.length.val, checksum := h.checksum.val }

/-- With 8 octets, `parseHeader`'s header when its Length is at least 8, else the spec's
`lengthBelowMinimum`; with fewer, its `truncatedHeader`, and no header. -/
theorem header_parse_spec (l : Bytes) :
    (8 ≤ l.length → ∃ h, Udp.parseHeader (l.map oct) = some h ∧
      ((Udp.headerLen ≤ h.length ∧ ∃ v, headerReads l = .last v 8 ∧ specHeader v = h) ∨
       (h.length < Udp.headerLen ∧ headerReads l = .refuse .Length 6 ∧
        ∀ ctx, Udp.RejectAllowed ctx (l.map oct) .lengthBelowMinimum))) ∧
    (l.length < 8 → Udp.parseHeader (l.map oct) = none ∧
      (∀ ctx, Udp.RejectAllowed ctx (l.map oct) .truncatedHeader) ∧
      ∀ v n, headerReads l ≠ .last v n) := by
  refine ⟨fun h8 => ?_, fun h8 => ?_⟩
  · match l, h8 with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, _ =>
      have v := fun k (h : k + 2 ≤ 8) => field16_val (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) k (by simp; omega)
      refine ⟨_, rfl, ?_⟩
      by_cases hr : Udp.be16 (oct b4) (oct b5) < 8
      · exact .inr ⟨by simpa [Udp.headerLen] using hr, by simp [headerReads, beNat_two, hr],
          fun _ => ⟨_, rfl, by simpa [Udp.headerLen] using hr⟩⟩
      · refine .inl ⟨by simp [Udp.headerLen]; omega, headerValue (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest),
          by simp [headerReads, beNat_two, hr], ?_⟩
        simp only [specHeader, headerValue, v 0 (by omega), v 2 (by omega), v 4 (by omega), v 6 (by omega)]
        simp [beNat_two]
  · have hp : Udp.parseHeader (l.map oct) = none := by
      match l, h8 with
      | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _
      | [_, _, _, _, _, _], _ | [_, _, _, _, _, _, _], _ => rfl
    refine ⟨hp, fun _ => hp, fun v n he => ?_⟩
    unfold headerReads at he; split_ifs at he; omega

/-- The header's bytes and the data are the spec's `layout` (RFC 768 Format). -/
theorem header_layout (v : udp.Header) (d : Udp.Datagram) (x : Nat)
    (hs : v.source.val = d.srcPort) (hd : v.destination.val = d.dstPort)
    (hl : v.length.val = Udp.headerLen + d.data.length) (hx : v.checksum.val = x) :
    (beBytes 2 v.source.val ++ (beBytes 2 v.destination.val ++
      (beBytes 2 v.length.val ++ beBytes 2 v.checksum.val))).map oct ++ d.data =
      Udp.layout d x := by
  simp only [List.map_append, Udp.layout, Udp.beBytes, List.append_assoc]
  rw [hs, hd, hl, hx]; rfl

end UdpHeader
