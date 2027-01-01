import FictionetLayerIp.Groups.options4_take_in
import Ipv4PutEmit
import IpLayer.Effect.Options4.HeaderOf
import IpLayer.Lemmas.Options4.Built
import IpLayer.Lemmas.Options4.OfBuilt

/-! # `options4::take_in`, the one place proofs read it

Behind a header without options stand the octets that a transport hands IP. When the first `count` of them are options
as a header holds them, `take_in` writes the header anew, with what this host sends for them, or with zeros when no
datagram may carry them; else it leaves the packet as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_proto_ip FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerWire IpLayerOptions Ipv4Encode

set_option autoImplicit false

namespace IpEffect

/-- The octets of a header without options, as `ipv4.write` leaves them, by their places. -/
structure PlainHeader where
  (tos t1 t0 i1 i0 f1 f0 ttl protocol c0 c1 s0 s1 s2 s3 d0 d1 d2 d3 : U8)

namespace PlainHeader

def octets (h : PlainHeader) : List U8 :=
  hdrList 69#u8 h.tos h.t1 h.t0 h.i1 h.i0 h.f1 h.f0 h.ttl h.protocol h.c0 h.c1 [h.s0, h.s1, h.s2, h.s3]
    [h.d0, h.d1, h.d2, h.d3] []

@[simp] theorem octets_length (h : PlainHeader) : h.octets.length = 20 := rfl

/-- What `take_in` asks of `PutIpv4`. -/
def anew (h : PlainHeader) (payload : U16) (stop : Usize) : ip.Ipv4 where
  traffic_class := h.tos
  payload_length := payload
  identification := core.num.U16.from_be_bytes (Array.make 2#usize [h.i1, h.i0])
  dont_fragment := h.f1 &&& 64#u8 != 0#u8
  more_fragments := false
  fragment_offset := 0#u16
  ttl := h.ttl
  protocol := h.protocol
  source := Array.make 4#usize [h.s0, h.s1, h.s2, h.s3]
  destination := Array.make 4#usize [h.d0, h.d1, h.d2, h.d3]
  options := { start := v4.HEADER, «end» := stop }

end PlainHeader

private theorem header_eq : v4.HEADER.val = 20 := by simp [v4.HEADER, fictionet_proto_ip.ipv4.HEADER_MIN]

/-- What `take_in` writes for the options: what `header_of` answers, or zeros when it refuses. -/
private def sent : core.result.Result (Std.Array U8 60#usize) options4.OptionsError → Std.Array U8 60#usize
  | .Ok held => held
  | .Err _ => Array.repeat 60#usize 0#u8

/-- The packet with `count` octets behind the header: `header_of` reads them, and `PutIpv4` writes the header with
its answer, or with zeros. -/
private theorem take_in_eq {out : Slice U8} {h : PlainHeader} {unit : List U8} {count : Usize} (now : U64)
    (is : out.val = h.octets ++ unit) (inside : count.val ≤ unit.length) (whole : out.val.length ≤ 65535) :
    ∃ (front : Slice U8) (payload : U16) (stop : Usize), front.val = unit.take count.val ∧
      payload.val = unit.length - count.val ∧ stop.val = 20 + count.val ∧
      options4.take_in out count now = (do
        let r ← options4.header_of front (Array.make 4#usize [h.s0, h.s1, h.s2, h.s3]) now
        let new ← ip.PutIpv4.new (h.anew payload stop) (Array.to_slice (sent r))
        match new with
        | .Ok put => do
          let (_, _, out) ← ip.PutIpv4.Insts.Fictionet_codecEmitEmit.emit put out
          ok out
        | .Err _ => ok out) := by
  have size : out.val.length = 20 + unit.length := by rw [is]; simp
  obtain ⟨stop, ran, at_⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := count) (by rw [header_eq]; scalar_tac))
  rw [header_eq] at at_
  have get (i : Usize) (x : U8) (here : h.octets[i.val]? = some x) : Slice.index_usize out i = ok x := by
    have lt : i.val < 20 := (List.getElem?_eq_some_iff.mp here).1
    rw [Slice.index_usize, Slice.getElem?_Usize_eq, is, List.getElem?_append_left (by simpa using lt), here]
  have long : ¬ Slice.len out < stop := by scalar_tac
  obtain ⟨front, cut, view⟩ : ∃ front : Slice U8, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice U8) out { start := v4.HEADER, «end» := stop } = ok front ∧
      front.val = unit.take count.val := by
    refine ⟨Slice.from (List.slice v4.HEADER.val stop.val out.val) (by simp [List.slice]; scalar_tac), ?_, ?_⟩
    · simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index]
      exact ite_eq_left (by have := header_eq; scalar_tac)
    · simp [List.slice, header_eq, is, at_, List.drop_left' h.octets_length]
  obtain ⟨rest, less, left⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len out) (y := stop) (by scalar_tac))
  refine ⟨front, UScalar.cast .U16 rest, stop, view, ?_, at_, ?_⟩
  · rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt] <;> simp [UScalarTy.numBits] at * <;> omega
  unfold options4.take_in
  simp only [ran, bind_ok, long, ↓reduceIte, get 0#usize 69#u8 rfl, bne_self_eq_false, Bool.false_eq_true,
    get 12#usize h.s0 rfl, get 13#usize h.s1 rfl, get 14#usize h.s2 rfl, get 15#usize h.s3 rfl, cut,
    get 1#usize h.tos rfl, less, lift, get 4#usize h.i1 rfl, get 5#usize h.i0 rfl, get 6#usize h.f1 rfl,
    get 8#usize h.ttl rfl, get 9#usize h.protocol rfl, get 16#usize h.d0 rfl, get 17#usize h.d1 rfl,
    get 18#usize h.d2 rfl, get 19#usize h.d3 rfl]
  refine congrArg (Std.bind _) (funext fun r => ?_)
  cases r <;> simp only [bind_ok, sent] <;> rfl

private theorem span_laid {held : Std.Array U8 60#usize} {start stop : Usize} (sent : List U8) (is : held.val = laid sent)
    (from20 : start.val = 20) (upto : stop.val = 20 + sent.length) :
    (Wire.Span.mk start.val stop.val).of (Array.to_slice held).val = sent := by
  simp [Wire.Span.of, Wire.Span.len, Array.to_slice, is, laid, from20, upto]

/-- The packet stays as long as it is, and behind the options it stays as it is. -/
theorem take_in_behind {out out' : Slice U8} {count : Usize} {now : U64}
    (run : options4.take_in out count now = ok out') :
    out'.length = out.length ∧ out'.val.drop (20 + count.val) = out.val.drop (20 + count.val) := by
  unfold options4.take_in at run
  obtain ⟨stop, added, run⟩ := Library.bind_ok_inv run
  have at_ := Library.add_val added
  rw [header_eq] at at_
  dsimp only at run
  split at run
  · cases Library.ok_inj run; exact ⟨rfl, rfl⟩
  next fits =>
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact ⟨rfl, rfl⟩
  iterate 22 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨answer, new, run⟩ := Library.bind_ok_inv run
  cases answer with
  | Err _ => cases Library.ok_inj run; exact ⟨rfl, rfl⟩
  | Ok put =>
    obtain ⟨⟨_, _, put'⟩, emitted, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    obtain ⟨r, ran, built, -⟩ := ok_of_spec (new_spec _ _)
    cases Library.ok_inj (new.symm.trans ran)
    obtain ⟨_, _, _, _, _, _, _, _, _, options, is, start, length, _, short, -⟩ := built put rfl
    have upto : options.length ≤ stop.val - 20 := by
      rw [is]; simp [Wire.Span.of, Wire.Span.len, header_eq]
    have fits : stop.val ≤ out.val.length := Nat.le_of_not_lt fits
    obtain ⟨_, wrote, is'⟩ := ok_of_spec (Ipv4PutEmit.emit_spec (out := out) start (by omega) (by omega))
    cases Library.ok_inj (wrote.symm.trans emitted)
    have whole := congrArg List.length is'
    refine ⟨by simp at whole ⊢; omega, ?_⟩
    rw [is', List.drop_append, List.drop_drop, List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
    congr 1
    simp
    omega

/-- What stands behind the header is no area of options: it stays, and so does the header. -/
theorem take_in_left {out : Slice U8} {h : PlainHeader} {unit : List U8} {count : Usize} (now : U64)
    (is : out.val = h.octets ++ unit) (whole : out.val.length ≤ 65535) (few : count.val ≤ 255)
    (bad : ¬ (count.val % 4 = 0 ∧ count.val ≤ 40 ∧ count.val ≤ unit.length)) :
    options4.take_in out count now = ok out := by
  by_cases inside : count.val ≤ unit.length
  · obtain ⟨front, payload, stop, view, -, at_, run⟩ := take_in_eq now is inside whole
    obtain ⟨r, ran, -⟩ := ok_of_spec (header_of_spec front (Array.make 4#usize [h.s0, h.s1, h.s2, h.s3]) now
      (by rw [view]; simp; scalar_tac))
    rw [run, ran, bind_ok]
    generalize sent r = held
    obtain ⟨why, refused⟩ : ∃ why, ip.PutIpv4.new (h.anew payload stop) (Array.to_slice held) = ok (.Err why) := by
      by_cases short : count.val ≤ 40
      · obtain ⟨r, ran, built, -⟩ := ok_of_spec (new_spec (h.anew payload stop) (Array.to_slice held))
        match r with
        | .Err why => exact ⟨why, ran⟩
        | .Ok put =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, words, _⟩ := built put rfl
          refine absurd ⟨?_, short, inside⟩ bad
          simpa [Wire.Span.of, Wire.Span.len, Array.to_slice, PlainHeader.anew, header_eq, at_,
            show min count.val 40 = count.val by omega] using words
      · exact new_outside (by simp [Array.to_slice, PlainHeader.anew, at_]; omega)
    rw [refused, bind_ok]
  · obtain ⟨stop, ran, at_⟩ := ok_of_spec (Usize.add_spec (x := v4.HEADER) (y := count)
      (by rw [header_eq]; scalar_tac))
    rw [header_eq] at at_
    have size : out.val.length = 20 + unit.length := by rw [is]; simp
    unfold options4.take_in
    rw [ran, bind_ok]
    exact ite_eq_left (by scalar_tac)

/-- The options are taken into the header of the datagram `d`, whose payload stands behind them: the packet is then `d`
with the options that IP takes. When IP builds `d` for a request, it builds this one for the request with these options. -/
theorem take_in_spec {d : Ipv4Datagram} {out : Slice U8} {h : PlainHeader} {unit : List U8} {count : Usize} (now : U64)
    (is : out.val = h.octets ++ unit) (whole : out.val.length ≤ 65535)
    (fields : ∀ payload stop, payload.val = unit.length - count.val → FieldsOf (h.anew payload stop) d)
    (one : d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0) (words : count.val % 4 = 0) (short : count.val ≤ 40) (inside : count.val ≤ unit.length)
    (behind : d.payload = wire (unit.drop count.val)) :
    options4.take_in out count now ⦃ out' => out'.val.length = out.val.length ∧
      out'.val.drop (20 + count.val) = unit.drop count.val ∧
      ∃ d', Ipv4Encodes d' (wire out'.val) ∧ (∃ h, FieldsOf h d ∧ FieldsOf h d') ∧
        ∀ {cfg : HostConfig} {clockMs : Nat} {req : Send} {floorHeld : Bool}, Ipv4Built cfg clockMs req d floorHeld →
          Ipv4Built cfg clockMs { req with options := optionsTaken false (wire (unit.take count.val)) } d' floorHeld ⦄ := by
  obtain ⟨front, payload, stop, view, size, at_, run⟩ := take_in_eq now is inside whole
  have fields := fields payload stop size
  have length : out.val.length = 20 + unit.length := by rw [is]; simp
  have me : (core.num.U32.from_be_bytes (Array.make 4#usize [h.s0, h.s1, h.s2, h.s3])).bv = d.header.src := by
    refine BitVec.eq_of_toNat_eq ?_
    show (core.num.U32.from_be_bytes _).val = _
    rw [u32_from_be_bytes_val]
    exact fields.src
  obtain ⟨r, ran, answer⟩ := ok_of_spec (header_of_spec front (Array.make 4#usize [h.s0, h.s1, h.s2, h.s3]) now
    (by rw [view]; simp; scalar_tac))
  rw [me] at answer
  have counted : front.val.length = count.val := by rw [view]; simp [inside]
  rw [run, ran, bind_ok, ← view]
  -- What is sent, and the options that IP takes for it.
  obtain ⟨area, sent, whole_, long, held, ok_, origin, taken⟩ : ∃ (area : Bytes) (sent : List U8),
      area.length = count.val ∧ sent.length = count.val ∧ (IpEffect.sent r).val = laid sent ∧
      AreaOk area ∧ Originated d.header.src area (wire sent) ∧
      (OptionsSendable area → optionsTaken false (wire front.val) = area) := by
    match r, answer with
    | .Ok held, ⟨_, ok_, sent, long, is, origin⟩ =>
      exact ⟨_, sent, by simp [counted], long.trans counted, is, ok_, origin, fun sendable => by simp [optionsTaken, sendable]⟩
    | .Err why, answer =>
      have not : ¬ OptionsSendable (wire front.val) := fun sendable => by
        obtain ⟨-, good, room⟩ := of_sendable sendable
        cases why
        · exact absurd short (by simpa [counted] using answer)
        · exact answer.2 good
        · exact room answer.2.2
      refine ⟨_, List.replicate count.val 0#u8, by simp, by simp, ?_, .zeros count.val, ?_, fun _ => ?_⟩
      · simp only [laid, List.length_replicate, List.replicate_append_replicate]
        rw [show 20 + (count.val + (40 - count.val)) = 60 by omega]
        rfl
      · rw [show wire (List.replicate count.val 0#u8) = List.replicate count.val 0 by simp [wire_eq]]
        exact .zeros _ _
      · simp [optionsTaken, not, counted]
  generalize IpEffect.sent r = held' at held
  have behind' : d.payload.length = unit.length - count.val := by rw [behind]; simp
  obtain ⟨_, ran, put, d', rfl, start, stop', encodes, same, built⟩ := ok_of_spec (put_with_options fields one
    (backing := Array.to_slice held') (by simp [PlainHeader.anew, header_eq, at_, Array.to_slice]; omega)
    (span_laid sent held header_eq (at_.trans (by rw [long]))) ok_ origin (by omega) (by omega) (whole_.trans long.symm) (by omega))
  rw [ran, bind_ok]
  apply WP.spec_bind (Ipv4PutEmit.emit_spec start (by omega) (by omega))
  rintro ⟨_, _, out'⟩ is'
  replace is' : out'.val = put.bytes.val.take put.length.val ++ unit.drop count.val := by
    rw [show out'.val = _ from is', is, stop', long, List.drop_append]
    simp
  have header : (put.bytes.val.take put.length.val).length = 20 + count.val := by simp; omega
  simp only [uncurry_apply_pair, WP.spec_ok]
  refine ⟨by rw [is', List.length_append, header]; simp; omega, by rw [is', List.drop_left' header], d', ?_, ⟨_, fields, same⟩, fun plain => ?_⟩
  · rw [is', wire_append, ← behind]; exact encodes
  · rw [taken (sendable_of_built (built plain))]; exact built plain

end IpEffect
