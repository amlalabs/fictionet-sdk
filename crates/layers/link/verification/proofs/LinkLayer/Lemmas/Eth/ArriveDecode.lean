import LinkLayer.Effect.Arrive
import LinkLayer.Lemmas.Eth.Arrive
import LinkLayer.Effect.Constants

/-! # Ethernet receive through the decoder, IPv4 fast path, and short frames -/

open Aeneas Aeneas.Std Result fictionet_layer_link LinkLayerState
open LinkLayerEthArrive

set_option autoImplicit false

namespace LinkLayerNdBridge

private theorem slice_index_eq (sl : Slice U8) (i : Usize) (hi : i.val < sl.val.length) :
    Slice.index_usize sl i = ok sl.val[i.val]! := by
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl i hi)
  simpa only [getElem!_pos sl.val i.val hi] using read

private theorem array_index_eq (a : Std.Array U8 6#usize) (i : Usize) (hi : i.val < 6) :
    Array.index_usize a i = ok a.val[i.val]! := by
  have bound : i.val < a.val.length := by rw [a.property]; exact hi
  obtain ⟨byte, read, rfl⟩ := LinkStationSend.ok_of_spec (Array.index_usize_spec a i (by simpa [Array.length] using hi))
  simpa only [getElem!_pos a.val i.val bound] using read

theorem unicast4_here_spec (s : ArrayLink) (b : Slice U8) :
    Link.unicast4_here Mem s b = ok (decide
      (60 ≤ b.val.length ∧ b.val.length ≤ 1996 ∧
        b.val[12]! = 8#u8 ∧ b.val[13]! = 0#u8 ∧
        b.val[0]! &&& 1#u8 = 0#u8 ∧
        b.val[0]! = s.address.val[0]! ∧ b.val[1]! = s.address.val[1]! ∧
        b.val[2]! = s.address.val[2]! ∧ b.val[3]! = s.address.val[3]! ∧
        b.val[4]! = s.address.val[4]! ∧ b.val[5]! = s.address.val[5]!)) := by
  unfold Link.unicast4_here
  by_cases length : 60 ≤ b.val.length
  · have min : Slice.len b ≥ MIN_FRAME := by simpa [LinkEffect.min_frame_eq] using length
    by_cases envelope : b.val.length ≤ 1996
    · have max : Slice.len b ≤ ENVELOPE := by simpa [LinkEffect.envelope_eq] using envelope
      rw [ite_eq_left min, ite_eq_left max]
      have index (i : Usize) (di : i.val < 14) := slice_index_eq b i (by omega)
      simp (disch := decide) only [index, array_index_eq, Std.bind_ok, lift, length, envelope,
        true_and, ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
      rfl
    · have max : ¬ Slice.len b ≤ ENVELOPE := by simpa [LinkEffect.envelope_eq] using envelope
      simp [min, max, length, envelope]
  · have min : ¬ Slice.len b ≥ MIN_FRAME := by simpa [LinkEffect.min_frame_eq] using length
    simp [min, length]

private theorem unicast4_here_decode (s : ArrayLink) (b : Slice U8) (limit : Usize)
    (wide : 1996 ≤ limit.val) (fast : Link.unicast4_here Mem s b = ok true) :
    60 ≤ b.val.length ∧
      (cast_of s.address = ok .Unicast) ∧
      fictionet_proto_link.ethernet.decode_up_to b limit =
        ok (.Ok ⟨s.address, (LinkEthRead.headerValue b.val).source, none,
          .Typed IPV4 ⟨HEADER, Slice.len b⟩⟩) := by
  rw [unicast4_here_spec, ok.injEq, decide_eq_true_eq] at fast
  obtain ⟨lo, hi, h12, h13, unicast, h0, h1, h2, h3, h4, h5⟩ := fast
  have dst : (LinkEthRead.headerValue b.val).destination = s.address := by
    apply Std.Array.ext
    apply List.ext_getElem (by rw [s.address.property]; rfl)
    intro i left right
    have hi : i < 6 := by rw [s.address.property] at right; exact right
    have hr := getElem!_pos s.address.val i right
    interval_cases i
    · exact h0.trans hr
    · exact h1.trans hr
    · exact h2.trans hr
    · exact h3.trans hr
    · exact h4.trans hr
    · exact h5.trans hr
  have kind : LinkPz.num16 (LinkEthRead.headerValue b.val).length_type = IPV4 := by
    simp only [LinkEthRead.headerValue, h12, h13]
    apply UScalar.eq_of_val_eq
    rw [LinkPz.num16_val]
    simp [LinkEffect.ipv4_eq, Wire.beNat, Std.Array.make]
  have hshort : ¬ Slice.len b < 60#usize := by
    exact Nat.not_lt.mpr lo
  have hlong : ¬ Slice.len b > limit := by
    have : b.val.length ≤ limit.val := hi.trans wide
    exact Nat.not_lt.mpr this
  obtain ⟨cast, hcast⟩ := cast_of_spec s.address
  have castEq : cast = .Unicast := by
    apply hcast.unicast_iff.mpr
    have a0 : 0 < s.address.val.length := by rw [s.address.property]; decide
    have haddr := (LinkStationSend.getD_eq s.address.val 0 0#u8 a0).trans
      ((getElem!_pos s.address.val 0 a0).symm.trans h0.symm)
    have bit := congrArg UScalar.val unicast
    rw [UScalar.val_and] at bit
    change b.val[0]!.val &&& 1 = 0 at bit
    rw [Nat.and_one_is_mod] at bit
    rw [isGroup_macOf, haddr, bit]
    decide
  refine ⟨lo, castEq ▸ hcast.run, ?_⟩
  simp only [fictionet_proto_link.ethernet.decode_up_to, hshort, hlong, ↓reduceIte,
    LinkEthRead.header_spec b (by omega), Std.bind_ok, Pz.u16_get,
    core.result.Result.Insts.CoreOpsTry.branch, kind, dst]
  simp [fictionet_proto_link.ethernet.payload, hshort, LinkEffect.ipv4_eq, LinkEffect.header_eq]

private theorem short_be16_shift (hi lo : U8) :
    ∃ sh : U16, (UScalar.cast .U16 hi) <<< 8#i32 = ok sh ∧
      (sh ||| UScalar.cast .U16 lo).val = hi.val * 256 + lo.val := by
  obtain ⟨sh, hsh, _, hsh_bv⟩ := LinkStationSend.ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 hi) 8#i32 (by scalar_tac) (by scalar_tac))
  refine ⟨sh, hsh, ?_⟩
  have hi_lt : hi.val < 256 := by scalar_tac
  have lo_lt : lo.val < 256 := by scalar_tac
  have hi_cast : (UScalar.cast .U16 hi).val = hi.val := by scalar_tac
  have lo_cast : (UScalar.cast .U16 lo).val = lo.val := by scalar_tac
  have sh_val : sh.val = hi.val <<< 8 := by
    have hbv : sh.bv = (UScalar.cast .U16 hi).bv <<< (8 : Nat) := by simpa using hsh_bv
    change sh.bv.toNat = hi.val <<< 8
    rw [hbv, BitVec.toNat_shiftLeft, show (UScalar.cast .U16 hi).bv.toNat = hi.val from hi_cast]
    have bound : hi.val <<< 8 < 2 ^ UScalarTy.U16.numBits := by
      rw [Nat.shiftLeft_eq]
      change hi.val * 256 < 65536
      omega
    exact Nat.mod_eq_of_lt bound
  rw [UScalar.val_or, sh_val, lo_cast, ← Nat.shiftLeft_add_eq_or_of_lt lo_lt, Nat.shiftLeft_eq]

private theorem short_be16_read (b : Slice U8) (i : Usize) (j : Usize)
    (hi : i.val < b.val.length) (hj : j.val < b.val.length) :
    (do
      let a ← Slice.index_usize b i
      let high ← (UScalar.cast .U16 a) <<< 8#i32
      let z ← Slice.index_usize b j
      ok (high ||| UScalar.cast .U16 z)) =
      ok (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[i.val]!, b.val[j.val]!])) := by
  obtain ⟨high, shifted, read⟩ := short_be16_shift b.val[i.val]! b.val[j.val]!
  rw [slice_index_eq b i hi, Std.bind_ok, shifted, Std.bind_ok, slice_index_eq b j hj, Std.bind_ok,
    ok.injEq]
  apply UScalar.eq_of_val_eq
  rw [read, Pz.be16_val]

local macro "solve_short_payload" b:ident "," start:term "," small:term "," kind:term "," r1:term "," r2:term "," r3:term : tactic => `(tactic| (
  have small : ($start).val ≤ 18 := $small
  have sum (n : Usize) (bound : n.val ≤ 40) :=
    LinkStationSend.ok_of_spec (Usize.add_spec (x := $start) (y := n) (by scalar_tac))
  have byteSize (x : U8) : (UScalar.cast .Usize x).val < 256 := by scalar_tac
  have wordSize (x : U16) : (UScalar.cast .Usize x).val < 65536 := by scalar_tac
  by_cases arp : $kind = ARP
  · obtain ⟨base, hbase, bval⟩ := sum 8#usize (by decide)
    simp only [arp, ↓reduceIte, hbase, Std.bind_ok]
    by_cases inFrame : Slice.len $b < base
    · exact ⟨false, by simp only [inFrame, ↓reduceIte], by simp⟩
    · obtain ⟨p4, hp4, p4v⟩ := sum 4#usize (by decide)
      obtain ⟨p5, hp5, p5v⟩ := sum 5#usize (by decide)
      let h := UScalar.cast .Usize ($b).val[p4.val]!
      let p := UScalar.cast .Usize ($b).val[p5.val]!
      have hB : h.val < 256 := byteSize _
      have pB : p.val < 256 := byteSize _
      obtain ⟨hlen, hh, hhv⟩ := LinkStationSend.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := h) (by scalar_tac))
      obtain ⟨hdr, hhdr, hhdrv⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := base) (y := hlen) (by scalar_tac))
      obtain ⟨plen, hp, hpv⟩ := LinkStationSend.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := p) (by scalar_tac))
      obtain ⟨total, ht, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := hdr) (y := plen) (by scalar_tac))
      have read4 := slice_index_eq $b p4 (by scalar_tac)
      have read5 := slice_index_eq $b p5 (by scalar_tac)
      rw [ite_eq_right inFrame, hp4, Std.bind_ok, read4, Std.bind_ok]
      simp only [lift, Std.bind_ok, hp5, read5, ← show h = UScalar.cast .Usize ($b).val[p4.val]! from rfl,
        ← show p = UScalar.cast .Usize ($b).val[p5.val]! from rfl, hh, hhdr, hp, ht]
      exact ⟨_, rfl, $r1⟩
  · simp only [arp, ↓reduceIte]
    by_cases ip4 : $kind = IPV4
    · obtain ⟨base, hbase, bval⟩ := sum 20#usize (by decide)
      simp only [ip4, ↓reduceIte, hbase, Std.bind_ok]
      by_cases inFrame : Slice.len $b < base
      · exact ⟨false, by simp only [inFrame, ↓reduceIte], by simp⟩
      · obtain ⟨p2, hp2, p2v⟩ := sum 2#usize (by decide)
        obtain ⟨p3, hp3, p3v⟩ := sum 3#usize (by decide)
        obtain ⟨high, hhigh, _⟩ := short_be16_shift ($b).val[p2.val]! ($b).val[p3.val]!
        let word := UScalar.cast .Usize (high ||| UScalar.cast .U16 ($b).val[p3.val]!)
        have wordB : word.val < 65536 := wordSize _
        obtain ⟨total, ht, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := $start) (y := word) (by scalar_tac))
        have read2 := slice_index_eq $b p2 (by scalar_tac)
        have read3 := slice_index_eq $b p3 (by scalar_tac)
        simp only [inFrame, ↓reduceIte, hp2, Std.bind_ok, read2, lift, hhigh, hp3, read3,
          ← show word = UScalar.cast .Usize (high ||| UScalar.cast .U16 ($b).val[p3.val]!) from rfl, ht]
        exact ⟨_, rfl, $r2⟩
    · simp only [ip4, ↓reduceIte]
      by_cases ip6 : $kind = IPV6
      · obtain ⟨base, hbase, bval⟩ := sum 40#usize (by decide)
        simp only [ip6, ↓reduceIte, hbase, Std.bind_ok]
        by_cases inFrame : Slice.len $b < base
        · exact ⟨false, by simp only [inFrame, ↓reduceIte], by simp⟩
        · obtain ⟨p4, hp4, p4v⟩ := sum 4#usize (by decide)
          obtain ⟨p5, hp5, p5v⟩ := sum 5#usize (by decide)
          obtain ⟨p6, hp6, p6v⟩ := sum 6#usize (by decide)
          obtain ⟨high, hhigh, _⟩ := short_be16_shift ($b).val[p4.val]! ($b).val[p5.val]!
          let word := UScalar.cast .Usize (high ||| UScalar.cast .U16 ($b).val[p5.val]!)
          have wordB : word.val < 65536 := wordSize _
          obtain ⟨total, ht, _⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := base) (y := word) (by scalar_tac))
          have read4 := slice_index_eq $b p4 (by scalar_tac)
          have read5 := slice_index_eq $b p5 (by scalar_tac)
          have read6 := slice_index_eq $b p6 (by scalar_tac)
          simp only [inFrame, ↓reduceIte, hp4, Std.bind_ok, read4, lift, hhigh, hp5, read5, hp6, read6,
            ← show word = UScalar.cast .Usize (high ||| UScalar.cast .U16 ($b).val[p5.val]!) from rfl, ht]
          exact ⟨_, rfl, $r3⟩
      · exact ⟨false, by simp only [ip6, ↓reduceIte], by simp⟩))

private theorem complete_short_total (b : Slice U8) :
    let kind := core.num.U16.from_be_bytes (LinkEthRead.headerValue b.val).length_type
    let inner := core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[16]!, b.val[17]!])
    ∃ accepted, complete_short b = ok accepted ∧
      (accepted = true → 14 ≤ b.val.length ∧
        ((kind = 33024#u16 ∧ 18 ≤ b.val.length ∧ (inner = ARP ∨ inner = IPV4 ∨ inner = IPV6)) ∨
          kind = ARP ∨ kind = IPV4 ∨ kind = IPV6)) := by
  intro kind inner
  by_cases fit : ((Slice.len b < HEADER) || (Slice.len b >= MIN_FRAME)) = true
  · exact ⟨false, by simp only [complete_short, fit, ↓reduceIte], by simp⟩
  have room : 14 ≤ b.val.length := by
    by_contra! short
    have h : Slice.len b < HEADER := by simpa [LinkEffect.header_eq] using short
    exact fit (by simp [h])
  have h12 : Slice.index_usize b 12#usize = ok b.val[12]! :=
        slice_index_eq b 12#usize (show 12 < b.val.length by omega)
  have h13 : Slice.index_usize b 13#usize = ok b.val[13]! :=
        slice_index_eq b 13#usize (show 13 < b.val.length by omega)
  obtain ⟨high, hhigh, hkind⟩ := short_be16_shift b.val[12]! b.val[13]!
  have outer : high ||| UScalar.cast .U16 b.val[13]! = kind := by
    apply UScalar.eq_of_val_eq
    rw [hkind]
    change _ = (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[12]!, b.val[13]!])).val
    rw [Pz.be16_val]
  simp only [complete_short, fit, Bool.false_eq_true, ↓reduceIte, h12, h13, Std.bind_ok, lift, hhigh, outer]
  by_cases tag : kind = 33024#u16
  · simp only [tag, ↓reduceIte]
    by_cases hasTag : Slice.len b < 18#usize
    · exact ⟨false, by simp only [hasTag, ↓reduceIte], by simp⟩
    · have tagRoom : 18 ≤ b.val.length := by scalar_tac
      have h16 : Slice.index_usize b 16#usize = ok b.val[16]! :=
        slice_index_eq b 16#usize (show 16 < b.val.length by omega)
      have h17 : Slice.index_usize b 17#usize = ok b.val[17]! :=
        slice_index_eq b 17#usize (show 17 < b.val.length by omega)
      obtain ⟨highTag, shiftTag, innerKind⟩ := short_be16_shift b.val[16]! b.val[17]!
      have innerRead : highTag ||| UScalar.cast .U16 b.val[17]! = inner := by
        apply UScalar.eq_of_val_eq
        rw [innerKind, Pz.be16_val]
      simp only [hasTag, ↓reduceIte, h16, h17, Std.bind_ok, shiftTag, innerRead]
      solve_short_payload b, 18#usize, (by decide), inner,
        (fun _ => ⟨room, Or.inl ⟨trivial, tagRoom, Or.inl trivial⟩⟩),
        (fun _ => ⟨room, Or.inl ⟨trivial, tagRoom, Or.inr (Or.inl trivial)⟩⟩),
        (fun _ => ⟨room, Or.inl ⟨trivial, tagRoom, Or.inr (Or.inr trivial)⟩⟩)
  · simp only [tag, ↓reduceIte]
    solve_short_payload b, HEADER, (by simp [LinkEffect.header_eq]), kind,
      (fun _ => ⟨room, Or.inr (Or.inl trivial)⟩), (fun _ => ⟨room, Or.inr (Or.inr (Or.inl trivial))⟩),
      (fun _ => ⟨room, Or.inr (Or.inr (Or.inr trivial))⟩)

/-- What `Link::arrive` and `Link::arrive_short` answer for a frame decoded as `out`: a frame that does not decode, a frame of a VLAN, a unicast frame for another station and an LLC frame are done; a typed frame goes to `Link::client` with its span. -/
inductive Dispatched (s : ArrayLink) (b : Slice U8) :
    core.result.Result fictionet_proto_link.ethernet.Frame fictionet_proto_link.ethernet.Error →
    Result (fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device × ArrayLink) → Prop
  | bad (e) : Dispatched s b (.Err e) (ok (.Done, s))
  | tagged {f} (tag : LinkEthDecode.onVlan f.tag = true) : Dispatched s b (.Ok f) (ok (.Done, s))
  | other {f} (untagged : LinkEthDecode.onVlan f.tag = false) (unicast : cast_of f.destination = ok .Unicast)
      (away : f.destination ≠ s.address) : Dispatched s b (.Ok f) (ok (.Done, s))
  | llc {f cast sp} (untagged : LinkEthDecode.onVlan f.tag = false) (casting : cast_of f.destination = ok cast)
      (mine : cast = .Unicast → f.destination = s.address) (llc : f.payload = .Llc sp) :
      Dispatched s b (.Ok f) (ok (.Done, s))
  | typed {f cast kind span} (untagged : LinkEthDecode.onVlan f.tag = false) (casting : cast_of f.destination = ok cast)
      (mine : cast = .Unicast → f.destination = s.address) (typed : f.payload = .Typed kind span) :
      Dispatched s b (.Ok f)
        (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b
          { start := span.start, «end» := span.end } >>= Link.client Mem s f.source kind cast)

/-- Closes `Dispatched s b (.Ok f) r` for an `f` on no VLAN, where `r` is the generated dispatch after
the tag test: the cast, the address test, then the payload. -/
local macro "dispatch_untagged" f:term "," s:term "," u:term : tactic => `(tactic| (
  obtain ⟨cast, castSpec⟩ := cast_of_spec ($f).destination
  rw [castSpec.run, Std.bind_ok]
  cases cast
  · by_cases same : ($f).destination = ($s).address
    · simp only [Std.bind_ok, LinkStationSend.array_ne, same, ne_eq, not_true_eq_false, decide_false,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      first
        | exact .typed $u castSpec.run (fun _ => same) rfl
        | (rcases payload : ($f).payload with ⟨kind, span⟩ | sp
           · exact .typed $u castSpec.run (fun _ => same) payload
           · exact .llc $u castSpec.run (fun _ => same) payload)
    · have differ : ($f).destination.val ≠ ($s).address.val := fun h => same (Std.Array.ext _ _ h)
      simp only [Std.bind_ok, LinkStationSend.array_ne, differ, ne_eq, not_false_eq_true, decide_true,
        Bool.and_true, ↓reduceIte]
      exact .other $u castSpec.run same
  all_goals
    simp only [Std.bind_ok, LinkStationSend.array_ne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    first
      | exact .typed $u castSpec.run (fun h => by cases h) rfl
      | (rcases payload : ($f).payload with ⟨kind, span⟩ | sp
         · exact .typed $u castSpec.run (fun h => by cases h) payload
         · exact .llc $u castSpec.run (fun h => by cases h) payload)))

/-- The octets from `start` on. -/
theorem rangeToEnd (b : Slice U8) (start : Usize) (valid : start.val ≤ b.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) b { start := start } =
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        b { start := start, «end» := Slice.len b } := by
  obtain ⟨slice, range, value⟩ := eth_slice_range_spec b start (Slice.len b) valid (by rfl)
  rw [range]
  have within : start ≤ b.length := valid
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    within, ↓reduceIte, ok.injEq]
  apply Slice.ext
  rw [value]
  have equalLength : (Slice.len b).val = b.val.length := rfl
  rw [equalLength, ← List.length_drop, List.take_length]
  simp [Slice.drop]

theorem short_arrive_decoded (s : ArrayLink) (b : Slice U8) (short : b.val.length < 60) :
    ∃ out, Dispatched s b out (Link.arrive_short Mem s b) ∧
      _root_.Link.Eth.Receives (b.val.map _root_.Link.ofWire) (LinkEthDecode.resultOf b.val out) ∧
      (∀ f kind span, out = .Ok f → f.payload = .Typed kind span →
        span.start.val ≤ span.end.val ∧ span.end.val ≤ b.val.length) := by
  let hdr := LinkEthRead.headerValue b.val
  let kind := core.num.U16.from_be_bytes hdr.length_type
  obtain ⟨accepted, check, acceptedSpec⟩ := complete_short_total b
  have rejected : _root_.Link.Eth.Receives (b.val.map _root_.Link.ofWire) (.error .tooShort) := by
    exact ⟨.envelope, true, Or.inl (by simp [_root_.Link.Eth.decodeFor, _root_.Link.Eth.decodeLeast,
      _root_.Link.Eth.minFrameNoFcs, short])⟩
  unfold Link.arrive_short
  rw [check, Std.bind_ok]
  cases accepted
  · exact ⟨.Err .TooShort, by simp only [Bool.false_eq_true, ↓reduceIte]; exact .bad _, rejected,
      fun _ _ _ impossible _ => by cases impossible⟩
  · obtain ⟨room, validType⟩ := acceptedSpec rfl
    have h12 : Slice.index_usize b 12#usize = ok b.val[12]! :=
      slice_index_eq b 12#usize (show 12 < b.val.length by omega)
    have h13 : Slice.index_usize b 13#usize = ok b.val[13]! :=
      slice_index_eq b 13#usize (show 13 < b.val.length by omega)
    obtain ⟨high, hhigh, hkind⟩ := short_be16_shift b.val[12]! b.val[13]!
    have outer : high ||| UScalar.cast .U16 b.val[13]! = kind := by
      apply UScalar.eq_of_val_eq
      rw [hkind]
      change _ = (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[12]!, b.val[13]!])).val
      rw [Pz.be16_val]
    have sh : (core.convert.num.FromU16U8.from b.val[12]!) <<< 8#i32 = ok high := hhigh
    have outType : high ||| core.convert.num.FromU16U8.from b.val[13]! = kind := outer
    simp only [↓reduceIte, h12, h13, Std.bind_ok, lift, sh, outType]
    have rd (i : Usize) (n : Nat) (number : i.val = n) (bound : n < 14) :
        Slice.index_usize b i = ok b.val[n]! := by
      rw [slice_index_eq b i (by omega), number]
    by_cases tag : kind = 33024#u16
    · obtain ⟨tagRoom, innerType⟩ : 18 ≤ b.val.length ∧
          (core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[16]!, b.val[17]!]) = ARP ∨
            core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[16]!, b.val[17]!]) = IPV4 ∨
            core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[16]!, b.val[17]!]) = IPV6) := by
        change ((kind = _ ∧ _ ∧ _) ∨ kind = ARP ∨ kind = IPV4 ∨ kind = IPV6) at validType
        rw [tag] at validType
        rcases validType with ⟨_, long, inner⟩ | arp | ip4 | ip6
        · exact ⟨long, inner⟩
        · simp [LinkEffect.arp_eq] at arp
        · simp [LinkEffect.ipv4_eq] at ip4
        · simp [LinkEffect.ipv6_eq] at ip6
      let control := core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[14]!, b.val[15]!])
      let inner := core.num.U16.from_be_bytes (Std.Array.make 2#usize [b.val[16]!, b.val[17]!])
      have innerMax : 1536 ≤ inner.val := by
        change inner = ARP ∨ inner = IPV4 ∨ inner = IPV6 at innerType
        rcases innerType with arp | ip4 | ip6
        · simp [arp, LinkEffect.arp_eq]
        · simp [ip4, LinkEffect.ipv4_eq]
        · simp [ip6, LinkEffect.ipv6_eq]
      have h14 : Slice.index_usize b 14#usize = ok b.val[14]! :=
        slice_index_eq b 14#usize (show 14 < b.val.length by omega)
      have h15 : Slice.index_usize b 15#usize = ok b.val[15]! :=
        slice_index_eq b 15#usize (show 15 < b.val.length by omega)
      have h16 : Slice.index_usize b 16#usize = ok b.val[16]! :=
        slice_index_eq b 16#usize (show 16 < b.val.length by omega)
      have h17 : Slice.index_usize b 17#usize = ok b.val[17]! :=
        slice_index_eq b 17#usize (show 17 < b.val.length by omega)
      obtain ⟨highC, shiftC, readC⟩ := short_be16_shift b.val[14]! b.val[15]!
      obtain ⟨highT, shiftT, readT⟩ := short_be16_shift b.val[16]! b.val[17]!
      have shC : (core.convert.num.FromU16U8.from b.val[14]!) <<< 8#i32 = ok highC := shiftC
      have shT : (core.convert.num.FromU16U8.from b.val[16]!) <<< 8#i32 = ok highT := shiftT
      have controlRead : highC ||| core.convert.num.FromU16U8.from b.val[15]! = control := by
        apply UScalar.eq_of_val_eq
        exact readC.trans (Pz.be16_val _ _).symm
      have innerRead : highT ||| core.convert.num.FromU16U8.from b.val[17]! = inner := by
        apply UScalar.eq_of_val_eq
        exact readT.trans (Pz.be16_val _ _).symm
      simp only [tag, ↓reduceIte, h14, h15, Std.bind_ok, shC, controlRead, LinkEffect.on_a_vlan_run]
      cases vlan : LinkEthDecode.onVlan (some control)
      · let frame : fictionet_proto_link.ethernet.Frame :=
          ⟨hdr.destination, hdr.source, some control, .Typed inner ⟨18#usize, Slice.len b⟩⟩
        have offVlan : LinkEthDecode.onVlan frame.tag = false := vlan
        refine ⟨.Ok frame, ?_, ?_, ?_⟩
        · simp (disch := decide) only [Bool.false_eq_true, ↓reduceIte, h16, h17, shT, innerRead,
            rd 0#usize 0 rfl, rd 1#usize 1 rfl, rd 2#usize 2 rfl,
            rd 3#usize 3 rfl, rd 4#usize 4 rfl, rd 5#usize 5 rfl, rd 6#usize 6 rfl,
            rd 7#usize 7 rfl, rd 8#usize 8 rfl, rd 9#usize 9 rfl, rd 10#usize 10 rfl,
            rd 11#usize 11 rfl, Std.bind_ok, rangeToEnd b 18#usize (by simpa using tagRoom)]
          rw [show Std.Array.make 6#usize [b.val[0]!, b.val[1]!, b.val[2]!, b.val[3]!, b.val[4]!, b.val[5]!]
              (by simp) = frame.destination from rfl,
            show Std.Array.make 6#usize [b.val[6]!, b.val[7]!, b.val[8]!, b.val[9]!, b.val[10]!, b.val[11]!]
              (by simp) = frame.source from rfl]
          dispatch_untagged frame, s, offVlan
        · obtain ⟨dst, src, readKind⟩ := LinkEthDecode.header_meaning b.val
          change kind.val = _ at readKind
          have outerTag : _root_.Link.be16At (b.val.map _root_.Link.ofWire) 12 = _root_.Link.Eth.tpidCTag := by
            rw [← readKind, tag]; rfl
          obtain ⟨readControl, readInner⟩ := LinkEthDecode.tag_meaning b.val
          have controlTag : LinkPz.num16 (LinkEthTag.tagValue (b.val.drop 14)).control = control := by
            simp [LinkEthTag.tagValue, LinkPz.num16, control]
          have innerTag : LinkPz.num16 (LinkEthTag.tagValue (b.val.drop 14)).length_type = inner := by
            simp [LinkEthTag.tagValue, LinkPz.num16, inner]
          rw [controlTag] at readControl
          rw [innerTag] at readInner
          have notReserved : ¬ (LinkEthDecode.tci control).vid.val = _root_.Link.Eth.reservedVid := by
            have number := LinkEthDecode.noVlan_iff (dst := LinkEthDecode.mac hdr.destination)
              (src := LinkEthDecode.mac hdr.source) (payload := .llc []) |>.mpr offVlan
            rw [number _ rfl]
            decide
          have h1 : ¬ b.val.length < 18 := by omega
          have h2 : ¬ inner.val ≤ _root_.Link.Eth.maxClientData := by
            unfold _root_.Link.Eth.maxClientData
            omega
          have h3 : ¬ inner.val < _root_.Link.Eth.minType := by
            unfold _root_.Link.Eth.minType
            omega
          refine ⟨.envelope, false, Or.inr ?_⟩
          simp only [_root_.Link.Eth.headerSize, outerTag, ↓reduceIte, _root_.Link.Eth.decodeLeast, List.length_map,
            h1, Bool.false_eq_true, false_and, Option.map_some, ← readControl, Option.some.injEq, notReserved,
            show 18 - 2 = 16 from rfl, ← readInner, h2, h3, LinkEthDecode.resultOf,
            LinkEthDecode.frameOf, frame, hdr, dst, src, LinkEthDecode.payloadOf, LinkEthDecode.span]
          rw [← List.map_drop]
          have endVal : (Slice.len b).val = b.val.length := rfl
          rw [endVal, show (18#usize).val = 18 from rfl, ← List.length_drop, List.take_length]
        · intro f k span equal payload
          cases equal
          have same : (⟨18#usize, Slice.len b⟩ : fictionet_codec.parse.Span) = span :=
            (fictionet_proto_link.ethernet.Payload.Typed.inj payload).2
          subst span
          exact ⟨by simpa using tagRoom, le_refl _⟩
      · exact ⟨.Err .TooShort, by simp only [↓reduceIte]; exact .bad _, rejected,
          fun _ _ _ impossible _ => by cases impossible⟩
    · have kindMax : 1536 ≤ kind.val := by
        change ((kind = _ ∧ _) ∨ kind = ARP ∨ kind = IPV4 ∨ kind = IPV6) at validType
        rcases validType with ⟨bad, _⟩ | arp | ip4 | ip6
        · exact absurd bad tag
        · simp [arp, LinkEffect.arp_eq]
        · simp [ip4, LinkEffect.ipv4_eq]
        · simp [ip6, LinkEffect.ipv6_eq]
      let frame : fictionet_proto_link.ethernet.Frame :=
        ⟨hdr.destination, hdr.source, none, .Typed kind ⟨HEADER, Slice.len b⟩⟩
      refine ⟨.Ok frame, ?_, ?_, ?_⟩
      · simp only [tag, ↓reduceIte]
        simp (disch := decide) only [rd 0#usize 0 rfl, rd 1#usize 1 rfl, rd 2#usize 2 rfl,
          rd 3#usize 3 rfl, rd 4#usize 4 rfl, rd 5#usize 5 rfl, rd 6#usize 6 rfl,
          rd 7#usize 7 rfl, rd 8#usize 8 rfl, rd 9#usize 9 rfl, rd 10#usize 10 rfl,
          rd 11#usize 11 rfl, Std.bind_ok, rangeToEnd b HEADER (by simpa [LinkEffect.header_eq] using room)]
        rw [show Std.Array.make 6#usize [b.val[0]!, b.val[1]!, b.val[2]!, b.val[3]!, b.val[4]!, b.val[5]!]
            (by simp) = frame.destination from rfl,
          show Std.Array.make 6#usize [b.val[6]!, b.val[7]!, b.val[8]!, b.val[9]!, b.val[10]!, b.val[11]!]
            (by simp) = frame.source from rfl]
        dispatch_untagged frame, s, rfl
      · obtain ⟨dst, src, readKind⟩ := LinkEthDecode.header_meaning b.val
        change kind.val = _ at readKind
        have notTag : _root_.Link.be16At (b.val.map _root_.Link.ofWire) 12 ≠ _root_.Link.Eth.tpidCTag := by
          intro outerTag
          apply tag
          apply UScalar.eq_of_val_eq
          exact readKind.trans outerTag
        have kindNotTag : kind.val ≠ _root_.Link.Eth.tpidCTag := readKind ▸ notTag
        have h1 : ¬ b.val.length < 14 := by omega
        have h2 : ¬ kind.val ≤ _root_.Link.Eth.maxClientData := by
          unfold _root_.Link.Eth.maxClientData
          omega
        have h3 : ¬ kind.val < _root_.Link.Eth.minType := by
          unfold _root_.Link.Eth.minType
          omega
        refine ⟨.envelope, false, Or.inr ?_⟩
        simp only [_root_.Link.Eth.headerSize, ↓reduceIte, _root_.Link.Eth.decodeLeast, List.length_map,
          h1, Bool.false_eq_true, false_and, Option.map_none,
          reduceCtorEq, show 14 - 2 = 12 from rfl, ← readKind, kindNotTag, h2, h3, LinkEthDecode.resultOf,
          LinkEthDecode.frameOf, frame, hdr, dst, src, LinkEthDecode.payloadOf, LinkEthDecode.span, LinkEffect.header_eq]
        rw [← List.map_drop]
        have endVal : (Slice.len b).val = b.val.length := rfl
        rw [endVal, show (14#usize).val = 14 from rfl, ← List.length_drop, List.take_length]
      · intro f k span equal payload
        cases equal
        have same : (⟨HEADER, Slice.len b⟩ : fictionet_codec.parse.Span) = span :=
          (fictionet_proto_link.ethernet.Payload.Typed.inj payload).2
        subst span
        exact ⟨by simpa [LinkEffect.header_eq] using room, le_refl _⟩

theorem arrive_decoded
    (s s1 : ArrayLink) (now now1 : U64) (below : fictionet_interface_frames.Wire (Slice U8))
    (htime : fictionet_core.layer.call_time now = ok now1)
    (hmed : s.medium = .Ethernet)
    (hadv : Link.advance Mem { s with medium := .Ethernet } now1 = ok s1)
    (hfits : ¬ Slice.len below.bytes > s.receive_limit) {limit : Usize}
    (hlong : Link.longest_frame Mem s1 = ok limit) (wide : 1996 ≤ limit.val) :
    ∃ out, Dispatched s1 below.bytes out (linkTakes.arrive s now below) ∧
      _root_.Link.Eth.Receives (below.bytes.val.map _root_.Link.ofWire)
        (LinkEthDecode.resultOf below.bytes.val out) ∧
      (∀ f kind span, out = .Ok f → f.payload = .Typed kind span →
        span.start.val ≤ span.end.val ∧ span.end.val ≤ below.bytes.val.length) := by
  let b := below.bytes
  let longest := if Slice.len b > ENVELOPE then limit else ENVELOPE
  have longestWide : 1996 ≤ longest.val := by
    unfold longest
    split
    · exact wide
    · simp [LinkEffect.envelope_eq]
  obtain ⟨out, decoded, received⟩ := LinkEthDecode.ethDecodeUpTo b longest longestWide
  have bounds : ∀ f kind span, out = .Ok f → f.payload = .Typed kind span →
      span.start.val ≤ span.end.val ∧ span.end.val ≤ b.val.length := by
    intro f kind span eq payload
    exact eth_decode_up_to_typed_bounds b longest (eq ▸ decoded) payload
  obtain ⟨fast, hfast⟩ : ∃ fast, Link.unicast4_here Mem s1 b = ok fast :=
    ⟨_, unicast4_here_spec s1 b⟩
  change ∃ out, Dispatched s1 b out
    (Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
      Mem s now below) ∧ _
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
  rw [htime, Std.bind_ok, hmed]
  dsimp only
  simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  rw [hadv, Std.bind_ok, ite_eq_right hfits, hfast, Std.bind_ok]
  cases fast
  · rw [ite_eq_right Bool.false_ne_true]
    by_cases short : Slice.len b < MIN_FRAME
    · rw [ite_eq_left short]
      exact short_arrive_decoded s1 b (by simpa [LinkEffect.min_frame_eq] using short)
    · rw [ite_eq_right short]
      have readMax : (if Slice.len below.bytes > ENVELOPE then Link.longest_frame Mem s1 else ok ENVELOPE) =
          ok longest := by
        unfold longest
        split
        · exact hlong
        · rfl
      refine ⟨out, ?_, received, bounds⟩
      rw [readMax, Std.bind_ok, decoded, Std.bind_ok]
      rcases out with f | e
      · refine Eq.mpr (congrArg (Dispatched s1 b (.Ok f))
          ((congrArg (Std.bind · _) (LinkEffect.onVlan_run f.tag)).trans (Std.bind_ok ..))) ?_
        cases vlan : LinkEthDecode.onVlan f.tag
        · simp only [Bool.false_eq_true, ↓reduceIte]
          dispatch_untagged f, s1, vlan
        · exact .tagged vlan
      · exact .bad e
  · have ⟨length, cast, fastDecode⟩ := unicast4_here_decode s1 b longest longestWide hfast
    rw [fastDecode, ok.injEq] at decoded
    subst out
    refine ⟨_, ?_, received, bounds⟩
    rw [ite_eq_left rfl]
    have client : ∀ sub, Link.client Mem s1 (LinkEthRead.headerValue b.val).source IPV4 .Unicast sub =
        ok (.Up (.Packet (.Ipv4 sub .Unicast)), s1) := by
      intro sub
      simp [Link.client, Link.sent_here, input_of, LinkEffect.ipv4_eq, LinkEffect.ipv6_eq]
    rw [rangeToEnd b HEADER (by simp [LinkEffect.header_eq]; omega)]
    simp only [← client]
    refine Dispatched.typed (span := ⟨HEADER, Slice.len b⟩) ?_ cast (fun _ => rfl) ?_ <;> rfl

end LinkLayerNdBridge
