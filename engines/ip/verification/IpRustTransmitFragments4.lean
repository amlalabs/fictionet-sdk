import IpRustSendFragments4
import IpRustTransmit4
import IpReroute
import IpFragmentCharge4
import IpFragmentPacket4
import IpCopiedOptions4

/-! # `transmit_fragments` meets its contract

`transmit_fragments4_spec` discharges `IpRust.TransmitFragments4`: the
contract of `send.Ip.transmit_fragments`, stated once for any ICMP header
and any storage freed in the same step (`IpRustSendFragments4.lean`).
`send4_within` (`IpRustSend4Within.lean`) is then every IPv4 send over it.

The pieces, in order:

* `fragmentHead`: a fragment's header, the header `write_head` wrote with Total
  Length, Identification, flags and Fragment Offset set and the checksum a
  sender writes (RFC 791 3.1, 3.2); `place_fragment_spec` is the Rust that
  writes it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (overwrite natBytes withChecksum byteAt be16 slice)

set_option linter.unusedSimpArgs false

namespace IpRust

section Head

/-- A write inside the first `n` octets commutes with taking them. -/
theorem take_overwrite (z v : List UInt8) (j n : Nat) (hj : j + v.length ≤ n)
    (hz : n ≤ z.length) : (overwrite z j v).take n = overwrite (z.take n) j v := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, getElem?_overwrite _ _ _ _ (by omega),
    getElem?_overwrite _ _ _ _ (by simp; omega)]
  by_cases a : i < n
  · simp only [a, ↓reduceIte, List.getElem?_take]
  · simp only [a, ↓reduceIte, show ¬ i < j by omega, show ¬ i < j + v.length by omega,
      List.getElem?_take]

/-- A write inside the first `n` octets leaves the rest. -/
theorem drop_overwrite (z v : List UInt8) (j n : Nat) (hj : j + v.length ≤ n)
    (hz : n ≤ z.length) : (overwrite z j v).drop n = z.drop n := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop, List.getElem?_drop, getElem?_overwrite _ _ _ _ (by omega)]
  simp only [show ¬ n + i < j by omega, show ¬ n + i < j + v.length by omega, ↓reduceIte]

theorem or_flags (more : Bool) (x : U16) (small : x.val < 8192) :
    ((if more then 8192#u16 else 0#u16) ||| x).val = (if more then 8192 else 0) + x.val := by
  cases more
  · simp
  · simp only [↓reduceIte, UScalar.val_or]
    have := Nat.two_pow_add_eq_or_of_lt (i := 13) (b := x.val) (by omega) 1
    simp at this ⊢
    omega

/-- `place_fragment` on a header ending at `e`: the octets before `e` are
`fragmentHead`'s writes after the Identification (the Identification is already
in place), and the octets after `e` are as they were. -/
theorem place_fragment_spec (out : Array U8 72#usize) (e : Usize) (data : U64) (more : Bool)
    (offset : U64) (e20 : 20 ≤ e.val) (e72 : e.val ≤ 72) (tot : e.val + data.val < 65536)
    (off : offset.val / 8 < 8192) :
    ∃ out', send.place_fragment out e data more offset = ok out' ∧
      (octets out'.val).take e.val = withChecksum (overwrite (overwrite
        ((octets out.val).take e.val) 2 (natBytes 2 (e.val + data.val))) 6
        (natBytes 2 (fragmentWord more offset.val))) 10 ∧
      (octets out'.val).drop e.val = (octets out.val).drop e.val := by
  have ol : (octets out.val).length = 72 := by simp [octets]
  have ce : (UScalar.cast .U64 e).val = e.val := cast_u64_usize e
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.add_spec (x := UScalar.cast .U64 e) (y := data)
    (by rw [ce]; scalar_tac))
  have i1v : i1.val = e.val + data.val := by rw [hi1v, ce]
  let tl := UScalar.cast .U16 i1
  have tlv : tl.val = e.val + data.val := by
    simp only [tl, UScalar.cast_val_eq, i1v]; exact Nat.mod_eq_of_lt (by simpa using tot)
  obtain ⟨o1, ho1, po1⟩ := put16_spec out 2#usize tl (by simp)
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.div_spec (x := offset) (y := 8#u64) (by simp))
  have i3v : i3.val = offset.val / 8 := by simpa using hi3v
  let i4 := UScalar.cast .U16 i3
  have i4v : i4.val = offset.val / 8 := by
    simp only [i4, UScalar.cast_val_eq, i3v]; exact Nat.mod_eq_of_lt (by simp; omega)
  let w := (if more then 8192#u16 else 0#u16) ||| i4
  have wv : w.val = fragmentWord more offset.val := by
    simp only [w, fragmentWord]; rw [or_flags more i4 (by omega), i4v]
  obtain ⟨o2, ho2, po2⟩ := put16_spec o1 6#usize w (by simp)
  let o4 := (o2.set 10#usize 0#u8).set 11#usize 0#u8
  obtain ⟨sl, hsl, slv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e }
      o4.to_slice (by simp; omega))
  obtain ⟨sum, hsum, sumv⟩ := ok_of_spec (CodecMeaning.internet_spec sl)
  obtain ⟨o5, ho5, po5⟩ := put16_spec o4 10#usize sum (by simp)
  -- The octets after each write.
  have b1 : octets o1.val = overwrite (octets out.val) 2 (natBytes 2 (e.val + data.val)) := by
    rw [put_octets po1 (by simp), ← tlv]; simp [overwrite, natBytes_length]
  have b2 : octets o2.val = overwrite (octets o1.val) 6 (natBytes 2 (fragmentWord more offset.val)) := by
    rw [put_octets po2 (by simp), ← wv]; simp [overwrite, natBytes_length]
  have l1 : (octets o1.val).length = 72 := by simp [octets]
  have l2 : (octets o2.val).length = 72 := by simp [octets]
  have b4 : octets o4.val = overwrite (octets o2.val) 10 [0, 0] := by
    simp only [o4, Array.set_val_eq, octets_set]
    rw [overwrite_cons _ _ _ _ (by rw [l2]; simp), overwrite_single _ _ _ (by simp [l2])]
    rfl
  have l4 : (octets o4.val).length = 72 := by simp [octets]
  have b5 : octets o5.val = overwrite (octets o4.val) 10 (natBytes 2 sum.val) := by
    rw [put_octets po5 (by simp)]; simp [overwrite, natBytes_length]
  have slb : octets sl.val = (octets o4.val).take e.val := by
    rw [slv.1, Array.val_to_slice]; simp [List.slice, octets, List.map_take]
  have sumval : sum.val = Wire.internetChecksum (FictionetSpec.Ip.toWire
      ((octets o4.val).take e.val)) := by
    rw [sumv, ← slb, toWire_octets]
  have n2 : ∀ x, (natBytes 2 x).length = 2 := fun x => natBytes_length 2 x
  have t1 : (octets o1.val).take e.val =
      overwrite ((octets out.val).take e.val) 2 (natBytes 2 (e.val + data.val)) := by
    rw [b1]; exact take_overwrite _ _ 2 e.val (by rw [n2]; omega) (by rw [ol]; omega)
  have t2 : (octets o2.val).take e.val =
      overwrite ((octets o1.val).take e.val) 6 (natBytes 2 (fragmentWord more offset.val)) := by
    rw [b2]; exact take_overwrite _ _ 6 e.val (by rw [n2]; omega) (by rw [l1]; omega)
  have t4 : (octets o4.val).take e.val = overwrite ((octets o2.val).take e.val) 10 [0, 0] := by
    rw [b4]; exact take_overwrite _ _ 10 e.val (by simp; omega) (by rw [l2]; omega)
  have t5 : (octets o5.val).take e.val =
      overwrite ((octets o4.val).take e.val) 10 (natBytes 2 sum.val) := by
    rw [b5]; exact take_overwrite _ _ 10 e.val (by rw [n2]; omega) (by rw [l4]; omega)
  have d5 : (octets o5.val).drop e.val = (octets out.val).drop e.val := by
    rw [b5, drop_overwrite _ _ 10 e.val (by rw [n2]; omega) (by rw [l4]; omega), b4,
      drop_overwrite _ _ 10 e.val (by simp; omega) (by rw [l2]; omega), b2,
      drop_overwrite _ _ 6 e.val (by rw [n2]; omega) (by rw [l1]; omega), b1,
      drop_overwrite _ _ 2 e.val (by rw [n2]; omega) (by rw [ol]; omega)]
  have pick : (if more = true then ok 8192#u16 else ok 0#u16 : Result U16) =
      ok (if more = true then 8192#u16 else 0#u16) := by
    cases more <;> rfl
  refine ⟨o5, ?_, ?_, d5⟩
  · unfold send.place_fragment
    simp (disch := simp) [lift, hi1, ho1, hi3, ho2, hsl, hsum, ho5, update_ok,
      Array.index_SliceIndexRangeToUsizeSlice, tl, i4, w, o4, pick]
  · rw [t5, sumval, t4, t2, t1]
    rfl

end Head

section Frame

variable {B : Type} (bytes : B → List U8)

/-- The eight octets leading the data: the ICMP header, if any. -/
def leadOf (icmp : Option (Array U8 8#usize)) : List UInt8 :=
  (icmp.map (fun a => octets a.val)).getD []

theorem leadOf_length (icmp : Option (Array U8 8#usize)) :
    (leadOf icmp).length = if icmp.isSome then 8 else 0 := by
  cases icmp <;> simp [leadOf, octets]

/-- The loop that copies the ICMP header after the IP header. -/
theorem fragment_frame_loop_spec (bs : Array U8 8#usize) (header : Usize)
    (h64 : header.val + 8 ≤ 72) :
    ∀ n (i : Usize) (head : Array U8 72#usize), 8 - i.val = n → i.val ≤ 8 →
      ∃ head', send.Ip.fragment_frame_loop head header bs i = ok head' ∧
        octets head'.val = overwrite (octets head.val) (header.val + i.val)
          (octets (bs.val.drop i.val))
  | n, i, head, hn, hi => by
    rw [send.Ip.fragment_frame_loop]
    by_cases lt : i < 8#usize
    · have lt' : i.val < 8 := by simpa using (UScalar.lt_equiv _ _).mp lt
      have bl : bs.val.length = 8 := by simp
      obtain ⟨x, hx, hxv⟩ := index_ok bs i (by simpa using lt')
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := header) (y := i) (by scalar_tac))
      have jv : j.val = header.val + i.val := by simpa using hjv
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have i2v : i2.val = i.val + 1 := by simpa using hi2v
      obtain ⟨head', h', hv'⟩ := fragment_frame_loop_spec bs header h64 (n - 1) i2
        (head.set j x) (by omega) (by omega)
      refine ⟨head', ?_, ?_⟩
      · have hu := update_ok head j x (show j.val < (72#usize).val by simp; omega)
        simp [lt, hx, hj, hu, hi2, h']
      · rw [hv', i2v, Array.set_val_eq, octets_set, jv]
        have drop_i : octets (bs.val.drop i.val) = octet x :: octets (bs.val.drop (i.val + 1)) := by
          rw [List.drop_eq_getElem_cons (by omega)]
          simp only [octets, List.map_cons]
          congr 2
          have := hxv
          rw [List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this
        rw [drop_i, overwrite_cons _ _ _ _ (by simp [octets_length]; omega), Nat.add_assoc]
    · have ge : i.val = 8 := by
        have : ¬ i.val < 8 := fun e => lt ((UScalar.lt_equiv _ _).mpr (by simpa using e))
        omega
      refine ⟨head, by simp only [lt, ↓reduceIte], ?_⟩
      rw [ge, List.drop_eq_nil_of_le (by simp)]
      simp [overwrite, octets]

/-- A part of a held span, `from` to `to` within it. -/
theorem held_part (buf : B) (h : types.Held B) (same : bytes buf = bytes h.buf)
    (a b : Usize) (fr upto : Nat) (ha : a.val = h.span.start.val + fr)
    (hb : b.val = h.span.start.val + upto) (le : fr ≤ upto)
    (inside : upto ≤ h.span.end.val - h.span.start.val) :
    held bytes { buf := buf, span := { start := a, «end» := b } } =
      slice (held bytes h) fr (upto - fr) := by
  simp only [held, same, ha, hb, slice, octets, List.map_take, List.map_drop]
  rw [List.drop_take, List.drop_drop]
  rw [List.take_take]
  congr 1
  omega

/-- The saturating difference `fragment_frame` takes. -/
theorem sat_sub_spec (x y : U64) :
    ∃ z : U64, (if x > y then x - y else ok 0#u64) = ok z ∧ z.val = x.val - y.val := by
  by_cases g : x > y
  · have g' : y.val ≤ x.val := by have := (UScalar.lt_equiv _ _).mp g; omega
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (U64.sub_spec (x := x) (y := y) g')
    exact ⟨z, by simp [g, hz], hzv.1⟩
  · have g' : x.val ≤ y.val := by
      have : ¬ y.val < x.val := fun e => g ((UScalar.lt_equiv _ _).mpr e)
      omega
    exact ⟨0#u64, by simp [g], by simp; omega⟩

/-- The part of a body a frame carries, from `fr` to `upto` octets into it. -/
theorem body_part {Draft : Type} {draft : Draft → List U8} (inst : buffer.Buffer B Draft)
    (laws : BufferLaws bytes inst draft) (body : types.Held B) (hb : HeldIn bytes body)
    (x y : U64) (le : x.val ≤ y.val) (inside : y.val ≤ (held bytes body).length)
    (small : y.val < 2 ^ 32) :
    ∃ t i4 i6, inst.corecloneCloneInst.clone body.buf = ok t ∧
      body.span.start + UScalar.cast .Usize x = ok i4 ∧
      body.span.start + UScalar.cast .Usize y = ok i6 ∧
      HeldIn bytes { buf := t, span := { start := i4, «end» := i6 } } ∧
      held bytes { buf := t, span := { start := i4, «end» := i6 } } =
        slice (held bytes body) x.val (y.val - x.val) := by
  obtain ⟨t, ht, htv⟩ := laws.clone body.buf
  have hl : (held bytes body).length = body.span.end.val - body.span.start.val := by
    simp only [held, octets, List.length_map, List.length_take, List.length_drop]
    obtain ⟨h1, h2⟩ := hb; omega
  have cx : (UScalar.cast .Usize x).val = x.val := cast_usize_small x (by omega)
  have cy : (UScalar.cast .Usize y).val = y.val := cast_usize_small y small
  obtain ⟨h1, h2⟩ := hb
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (Usize.add_spec (x := body.span.start)
    (y := UScalar.cast .Usize x) (by have := body.span.end.hBounds; rw [cx]; scalar_tac))
  obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (Usize.add_spec (x := body.span.start)
    (y := UScalar.cast .Usize y) (by have := body.span.end.hBounds; rw [cy]; scalar_tac))
  have i4v : i4.val = body.span.start.val + x.val := by rw [hi4v, cx]
  have i6v : i6.val = body.span.start.val + y.val := by rw [hi6v, cy]
  refine ⟨t, i4, i6, ht, hi4, hi6, ?_, ?_⟩
  · show i4.val ≤ i6.val ∧ i6.val ≤ (bytes t).length
    rw [htv]; omega
  · exact held_part bytes t body htv i4 i6 x.val y.val i4v i6v le (by omega)

/-- Frame `k` of a plan (`fragment_frame`): the header of its kind (the
first or a later one) with Total Length, More Fragments and Fragment
Offset set and its checksum (`place_fragment`), then the data from `a` to
`b` of the ICMP header (if any) followed by the body. -/
theorem fragment_frame_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (next : fictionet_core.net.header.Address) (first later : Array U8 72#usize)
    (fe le : Usize) (icmp : Option (Array U8 8#usize)) (body : types.Held B)
    (hb : HeldIn bytes body) (plan : send.Plan) (k a b : U64)
    (hst : send.Plan.start plan k = ok a) (hen : send.Plan.end plan k = ok b)
    (hk : k.val + 1 < 2 ^ 64)
    (fe20 : 20 ≤ fe.val) (fe60 : fe.val ≤ 60) (le20 : 20 ≤ le.val) (le60 : le.val ≤ 60)
    (ab : a.val ≤ b.val) (bL : b.val ≤ (leadOf icmp).length + (held bytes body).length)
    (zero : k.val = 0 → a.val = 0) (lead : k.val ≠ 0 → (leadOf icmp).length ≤ a.val)
    (first8 : k.val = 0 → (leadOf icmp).length ≤ b.val)
    (tot : (if k.val = 0 then fe.val else le.val) + (b.val - a.val) < 65536)
    (off : a.val / 8 < 8192) (small : b.val < 2 ^ 32) :
    ∃ fr, send.Ip.fragment_frame inst s next first fe later le icmp body plan k = ok fr ∧
      FrameIn bytes fr ∧ fr.next_hop = next ∧
      frameBytes bytes fr =
        withChecksum (overwrite (overwrite
          ((octets (if k.val = 0 then first else later).val).take
            (if k.val = 0 then fe.val else le.val)) 2
          (natBytes 2 ((if k.val = 0 then fe.val else le.val) + (b.val - a.val)))) 6
          (natBytes 2 (fragmentWord (decide (k.val + 1 < plan.count.val)) a.val))) 10 ++
        slice (leadOf icmp ++ held bytes body) a.val (b.val - a.val) := by
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64) (by have := hk; scalar_tac))
  have iv : i.val = k.val + 1 := by simpa using hiv
  have more : decide (i < plan.count) = decide (k.val + 1 < plan.count.val) := by
    rw [← iv]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact UScalar.lt_equiv _ _)
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := b) (y := a) ab)
  have i1v : i1.val = b.val - a.val := hi1v.1
  have kz : (k = 0#u64) ↔ k.val = 0 := by
    constructor
    · intro e; rw [e]; rfl
    · intro e; exact UScalar.eq_of_val_eq (by simpa using e)
  -- The frame's kind: the first, or a later one.
  obtain ⟨e, Hd, he, hH, eEq, e20, e60, hdEq⟩ : ∃ (e : Usize) (Hd : Array U8 72#usize),
      (if k = 0#u64 then ok fe else ok le : Result Usize) = ok e ∧
      (if k = 0#u64 then ok first else ok later : Result (Array U8 72#usize)) = ok Hd ∧
      (e.val = if k.val = 0 then fe.val else le.val) ∧ 20 ≤ e.val ∧ e.val ≤ 60 ∧
      Hd = if k.val = 0 then first else later := by
    by_cases k0 : k.val = 0
    · exact ⟨fe, first, by simp [kz.mpr k0], by simp [kz.mpr k0], by simp [k0], fe20, fe60,
        by simp [k0]⟩
    · have kn : ¬ k = 0#u64 := fun h => k0 (kz.mp h)
      exact ⟨le, later, by simp [kn], by simp [kn], by simp [k0], le20, le60, by simp [k0]⟩
  obtain ⟨head1, hp, ht1, -⟩ := place_fragment_spec Hd e i1 (decide (i < plan.count)) a e20
    (by omega) (by rw [i1v, eEq]; exact tot) off
  have headBytes : octets (head1.val.take e.val) = withChecksum (overwrite (overwrite
      ((octets Hd.val).take e.val) 2 (natBytes 2 (e.val + (b.val - a.val)))) 6
      (natBytes 2 (fragmentWord (decide (k.val + 1 < plan.count.val)) a.val))) 10 := by
    rw [← more, ← i1v, ← ht1]; simp [octets, List.map_take]
  have h8 : (UScalar.cast .U8 e).val = e.val := cast_u8_small e (by omega)
  rw [← eEq, ← hdEq]
  unfold send.Ip.fragment_frame
  simp only [hst, hen, hi, hH, he, hi1, hp, bind_ok]
  cases icmp with
  | none =>
    rw [show (leadOf none).length = 0 from rfl] at bL
    obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 0#u64
    obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 0#u64
    simp only [show (0#u64 : U64).val = 0 from rfl, Nat.sub_zero] at fr0v to0v
    obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
      (by omega) (by omega) (by omega)
    refine ⟨engine.Frame.mk next head1 (UScalar.cast .U8 e)
      { buf := t, span := { start := i4, «end» := i6 } }, ?_,
      ⟨by show (UScalar.cast .U8 e).val ≤ 72; omega, hin⟩, rfl, ?_⟩
    · simp only [ht, lift, bind_ok, hfr0, hto0, hi4, hi6]
    · show octets (head1.val.take (UScalar.cast .U8 e).val) ++ held bytes _ = _
      rw [h8, headBytes, hheld, fr0v, to0v]
      simp [leadOf]
  | some bs =>
    have l8 : (leadOf (some bs)).length = 8 := by simp [leadOf, octets]
    rw [l8] at bL lead first8
    have lb : (octets bs.val).length = 8 := by simp [octets]
    have hl : (held bytes body).length = body.span.end.val - body.span.start.val := by
      simp only [held, octets, List.length_map, List.length_take, List.length_drop]
      obtain ⟨h1, h2⟩ := hb; omega
    by_cases k0 : k.val = 0
    · have kk : k = 0#u64 := kz.mpr k0
      have a0 := zero k0
      have b8 := first8 k0
      obtain ⟨head2, hl2, hv2⟩ := fragment_frame_loop_spec bs e (by omega) 8 0#usize head1
        (by simp) (by simp)
      obtain ⟨hl8, hhl8, hl8v⟩ := ok_of_spec (Usize.add_spec (x := e) (y := 8#usize)
        (by scalar_tac))
      have hl8v' : hl8.val = e.val + 8 := by simpa using hl8v
      obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 8#u64
      obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 8#u64
      simp only [show (8#u64 : U64).val = 8 from rfl] at fr0v to0v
      obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
        (by omega) (by omega) (by omega)
      have c8 : (UScalar.cast .U8 hl8).val = e.val + 8 := by
        rw [cast_u8_small _ (by omega), hl8v']
      refine ⟨engine.Frame.mk next head2 (UScalar.cast .U8 hl8)
        { buf := t, span := { start := i4, «end» := i6 } }, ?_,
        ⟨by show (UScalar.cast .U8 hl8).val ≤ 72; omega, hin⟩, rfl, ?_⟩
      · simp only [kk, ↓reduceIte, hl2, hhl8, ht, lift, bind_ok, hfr0, hto0, hi4, hi6]
      · show octets (head2.val.take (UScalar.cast .U8 hl8).val) ++ held bytes _ = _
        have l1 : (octets head1.val).length = 72 := by simp [octets]
        have ht2 : octets (head2.val.take (e.val + 8)) =
            octets (head1.val.take e.val) ++ octets bs.val := by
          have tk : octets (head2.val.take (e.val + 8)) = (octets head2.val).take (e.val + 8) := by
            simp [octets, List.map_take]
          rw [tk, hv2]
          simp only [show (0#usize : Usize).val = 0 from rfl, Nat.add_zero, List.drop_zero,
            overwrite, lb]
          rw [List.take_left' (by simp [l1]; omega)]
          simp [octets, List.map_take]
        rw [c8, ht2, headBytes, hheld, fr0v, to0v, a0]
        simp only [Nat.zero_sub]
        simp only [leadOf, Option.map_some, Option.getD_some, slice, List.drop_zero,
          Nat.sub_zero, List.append_assoc]
        congr 1
        rw [List.take_append,
          List.take_of_length_le (show (octets bs.val).length ≤ b.val by rw [lb]; omega), lb]
    · have kn : ¬ k = 0#u64 := fun h => k0 (kz.mp h)
      have a8 := lead k0
      obtain ⟨fr0, hfr0, fr0v⟩ := sat_sub_spec a 8#u64
      obtain ⟨to0, hto0, to0v⟩ := sat_sub_spec b 8#u64
      simp only [show (8#u64 : U64).val = 8 from rfl] at fr0v to0v
      obtain ⟨t, i4, i6, ht, hi4, hi6, hin, hheld⟩ := body_part bytes inst laws body hb fr0 to0
        (by omega) (by omega) (by omega)
      refine ⟨engine.Frame.mk next head1 (UScalar.cast .U8 e)
        { buf := t, span := { start := i4, «end» := i6 } }, ?_,
        ⟨by show (UScalar.cast .U8 e).val ≤ 72; omega, hin⟩, rfl, ?_⟩
      · simp only [kn, ↓reduceIte, ht, lift, bind_ok, hfr0, hto0, hi4, hi6]
      · show octets (head1.val.take (UScalar.cast .U8 e).val) ++ held bytes _ = _
        rw [h8, headBytes, hheld, fr0v, to0v]
        simp only [leadOf, Option.map_some, Option.getD_some, slice]
        rw [show b.val - 8 - (a.val - 8) = b.val - a.val by omega]
        congr 1
        rw [List.drop_append,
          List.drop_eq_nil_of_le (show (octets bs.val).length ≤ a.val by rw [lb]; omega), lb,
          List.nil_append]
end Frame

section Commit

variable {B : Type} (bytes : B → List U8)

/-- The commit loop of `transmit_fragments` from fragment `k`: each
fragment's frame goes on the transmit queue and, from the first the
history keeps (`history` and at least `new`), its prefix into the sent
history, the oldest going when it is full. Nothing else changes. -/
theorem transmit_fragments_loop1_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (body : types.Held B) (icmp : Option (Array U8 8#usize)) (a : fictionet_core.net.header.Address)
    (first later : Array U8 72#usize) (fe le : Usize) (L Fs T c : U64) (history : Bool)
    (new : U64) (frs : Nat → engine.Frame B)
    (hfr : ∀ (j : U64) (s' : engine.Ip B Q S F H), j.val < c.val →
      send.Ip.fragment_frame inst s' a first fe later le icmp body
        { length := L, first := Fs, later := T, count := c } j = ok (frs j.val))
    (fin : ∀ j, j < c.val → FrameIn bytes (frs j)) :
    ∀ n (k : U64) (s : engine.Ip B Q S F H) (txs : List (engine.Frame B))
      (ys : List (engine.Sent B)), c.val - k.val = n → k.val ≤ c.val →
      QueueProofs.Holds s.transmitted txs → txs.length + (c.val - k.val) ≤ Q.val →
      DequeProofs.Holds s.sent ys →
      ∃ q D ps, send.Ip.transmit_fragments_loop1 inst s body icmp a first fe later le L Fs T c
          history new k = ok { s with transmitted := q, sent := D } ∧
        QueueProofs.Holds q (txs ++ (List.range' k.val (c.val - k.val)).map frs) ∧
        DequeProofs.Holds D (IpSpec.keepNewest H.val (ys ++ ps)) ∧
        (∀ p ∈ ps, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = false) ∧
        ps.map (sentBytes bytes) = ((List.range' k.val (c.val - k.val)).filter
          (fun j => history && decide (new.val ≤ j))).map
            (fun j => (frameBytes bytes (frs j)).take (IpSpec.quoteRoom false))
  | n, k, s, txs, ys, hn, hk, htx, room, hys => by
    rw [send.Ip.transmit_fragments_loop1]
    by_cases lt : k < c
    · have lt' : k.val < c.val := (UScalar.lt_equiv _ _).mp lt
      have hf := hfr k s lt'
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (U64.add_spec (x := k) (y := 1#u64)
        (by have := c.hBounds; scalar_tac))
      have k1v : k1.val = k.val + 1 := by simpa using hk1v
      have ge : (k >= new) ↔ new.val ≤ k.val := UScalar.le_equiv _ _
      have range : List.range' k.val (c.val - k.val) =
          k.val :: List.range' k1.val (c.val - k1.val) := by
        rw [k1v, show c.val - k.val = (c.val - (k.val + 1)) + 1 by omega, List.range'_succ]
      -- The history, kept or not: the state the push sees, its rows and what it added.
      obtain ⟨snt, hs1, ys1, hys1, p1, hp1, inp1, bp1⟩ :
          ∃ snt : fictionet_core.deque.Deque (engine.Sent B) H,
          (if (history && decide (k >= new)) = true then
            send.Ip.keep_sent inst s (frs k.val) false else ok s) = ok { s with sent := snt } ∧
          ∃ ys1,
          DequeProofs.Holds snt ys1 ∧
          ∃ p1 : List (engine.Sent B), ys1 = IpSpec.keepNewest H.val (ys ++ p1) ∧
            (∀ p ∈ p1, SentIn bytes p ∧ p.at = s.now ∧ p.ipv6 = false) ∧
            p1.map (sentBytes bytes) = (if (history && decide (new.val ≤ k.val)) = true then
              [(frameBytes bytes (frs k.val)).take (IpSpec.quoteRoom false)] else []) := by
        by_cases kept : (history && decide (new.val ≤ k.val)) = true
        · obtain ⟨snt, p, hk', hd, pin, pat, pv6, pb⟩ := keep_sent_spec bytes inst laws s ys hys
            (frs k.val) (fin _ lt') false
          have kk : (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at kept ⊢
            exact ⟨kept.1, ge.mpr kept.2⟩
          refine ⟨snt, by simp only [kk, ↓reduceIte, hk'], _, hd,
            [p], by simp [IpSpec.keepNewest], ?_, ?_⟩
          · intro q hq; rw [List.mem_singleton.mp hq]; exact ⟨pin, pat, pv6⟩
          · simp only [kept, ↓reduceIte, List.map_cons, List.map_nil, pb]
        · have kk : ¬ (history && decide (k >= new)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at kept ⊢
            exact fun h g => kept h (ge.mp g)
          refine ⟨s.sent, by simp only [show (history && decide (k >= new)) = false from
              by simpa using kk,
              Bool.false_eq_true, ↓reduceIte], ys, hys, [],
            ?_, by simp, by simp only [kept, Bool.false_eq_true, ↓reduceIte, List.map_nil]⟩
          simp only [List.append_nil, IpSpec.keepNewest]
          rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]
      -- The push.
      have htx1 : QueueProofs.Holds { s with sent := snt }.transmitted txs := htx
      obtain ⟨r0, q0, hpush, cases⟩ := QueueProofs.push_spec { s with sent := snt }.transmitted
        txs htx1 (frs k.val)
      rcases cases with ⟨_, rfl, hq0⟩ | ⟨full, -, -⟩
      swap; · omega
      -- The rest.
      obtain ⟨q, D, ps, hrec, hq, hD, inps, bps⟩ := transmit_fragments_loop1_spec inst laws body
        icmp a first later fe le L Fs T c history new frs hfr fin (n - 1) k1
        { { s with sent := snt } with transmitted := q0 } (txs ++ [frs k.val]) ys1 (by omega)
        (by omega) hq0
        (by simp only [List.length_append, List.length_singleton]; omega) hys1
      refine ⟨q, D, p1 ++ ps, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [lt, ↓reduceIte, hf, bind_ok, hs1, hpush, hk1]
        exact hrec
      · rw [range, List.map_cons]
        simpa using hq
      · rw [hp1, IpSpec.keepNewest_append, List.append_assoc] at hD; exact hD
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact inp1 p hp
        · simpa using inps p hp
      · rw [List.map_append, bp1, bps, range, List.filter_cons]
        by_cases kept : (history && decide (new.val ≤ k.val)) = true <;> simp [kept]
    · have ge : k.val = c.val := by
        have : ¬ k.val < c.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨s.transmitted, s.sent, [], ?_, ?_, ?_, by simp, by simp [ge]⟩
      · simp only [lt, ↓reduceIte]
      · rw [ge, Nat.sub_self]; simpa using htx
      · simp only [List.append_nil, IpSpec.keepNewest]
        rw [Nat.sub_eq_zero_of_le hys.2.1, List.drop_zero]; exact hys

/-- `fits_after` on any engine whose storage less `freed` is within its
budget. -/
theorem fits_after_any {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (added freed : U64) (le : freed.val ≤ t.storage.val)
    (under : t.storage.val - freed.val ≤ t.config.state_budget.val) :
    reassembly.Ip.fits_after inst t added freed =
      ok (decide (t.storage.val - freed.val + added.val ≤ t.config.state_budget.val)) := by
  unfold reassembly.Ip.fits_after
  have ge : t.storage ≥ freed := (UScalar.le_equiv _ _).mpr le
  simp only [ge, ↓reduceIte]
  obtain ⟨after, ha, hav⟩ := ok_of_spec (UScalar.sub_spec (x := t.storage) (y := freed) le)
  simp only [ha, bind_ok]
  have hav' : after.val = t.storage.val - freed.val := hav.1
  have notOver : ¬ after > t.config.state_budget := by
    intro h
    have := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [notOver, ↓reduceIte]
  obtain ⟨left, hl, hlv⟩ := ok_of_spec
    (UScalar.sub_spec (x := t.config.state_budget) (y := after) (by omega))
  simp only [hl, bind_ok]
  congr 1
  have hlv' : left.val = t.config.state_budget.val - after.val := hlv.1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := (UScalar.le_equiv _ _).mp h
    omega
  · intro h
    exact (UScalar.le_equiv _ _).mpr (by omega)

/-- `room_for` on any engine whose tables hold the given rows and whose
storage less `released` is within its budget (`room_for_spec` without
`Rel`: `transmit_fragments` runs it on the engine before the ICMP message
it sends is popped). -/
theorem room_for_any {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (t : engine.Ip B Q S F H) (txs : List (engine.Frame B)) (rxs : List engine.Recent)
    (xs : List engine.Route) (htx : QueueProofs.Holds t.transmitted txs)
    (hrx : DequeProofs.Holds t.recent rxs) (hxs : RowsHolds t.routes xs)
    (charge released frames : U64) (takes adds : Bool) (le : released.val ≤ t.storage.val)
    (under : t.storage.val - released.val ≤ t.config.state_budget.val) :
    send.Ip.room_for inst t charge released frames takes adds =
      ok (decide (t.storage.val - released.val + charge.val ≤ t.config.state_budget.val ∧
        txs.length + frames.val ≤ Q.val ∧
        (takes = true → rxs.length < min H.val 65536) ∧
        (adds = true → xs.length < H.val))) := by
  obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec t.transmitted txs htx
  have nQ : n.val ≤ Q.val := by rw [hnv]; exact htx.2.1
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := Q) (y := n) nQ)
  have dv : (UScalar.cast .U64 d).val = Q.val - txs.length := by
    rw [cast_u64_usize, hdv.1, hnv]
  have lro : xs.length = t.routes.len.val := hxs.1.symm
  have isFull : t.routes.is_full = ok (decide (t.routes.len ≥ H)) := rfl
  have fullv : (t.routes.len ≥ H) ↔ H.val ≤ t.routes.len.val := UScalar.le_equiv _ _
  have gt : (frames > UScalar.cast .U64 d) ↔ Q.val - txs.length < frames.val := by
    rw [gt_iff_lt, UScalar.lt_equiv, dv]
  unfold send.Ip.room_for
  rw [fits_after_any inst t charge released le under]
  simp only [hn, bind_ok, hd, lift, recent_full_spec inst t rxs hrx, isFull]
  by_cases fit : t.storage.val - released.val + charge.val ≤ t.config.state_budget.val
  · simp only [fit, true_and]
    by_cases q : Q.val - txs.length < frames.val
    · have : ¬ txs.length + frames.val ≤ Q.val := by omega
      simp [gt.mpr q, this]
    · have q' : txs.length + frames.val ≤ Q.val := by omega
      have ng : ¬ frames > UScalar.cast .U64 d := fun g => q (gt.mp g)
      simp only [ng, ↓reduceIte, q', true_and]
      cases takes <;> cases adds <;> simp [lro, fullv]
      all_goals (split <;> simp <;> try omega)
      all_goals simp only [show rxs.length < H.val by omega, show rxs.length < 65536 by omega,
        decide_true, Bool.true_and]
  · simp [fit]

end Commit

end IpRust

namespace IpSpec

/-- The storage of `sentFragments4`: the frames, the history, the recent
Identifications and the route cache as they become. -/
theorem sentFragments4_storage_sum (cfg : Config) (s : Machine) (req : Send) (id : Nat)
    (packets : List (List UInt8)) (hop : List UInt8) (rs : List Route) :
    (s.sentFragments4 cfg req id packets hop rs).storage +
        storageList (fun p => p.bytes.length) s.sent +
        storageList (fun r => r.destination.length + r.gateway.length) s.routes =
      s.storage + storageList (fun p => hop.length + p.length) packets +
        storageList (fun p => p.bytes.length) (s.record cfg false packets) +
        (1 + (Key.v4 req.source req.destination req.protocol id).storage) +
        storageList (fun r => r.destination.length + r.gateway.length) rs := by
  have tx : storageList (fun f => f.nextHop.length + f.bytes.length)
      (packets.map (fun p => (⟨hop, p⟩ : Frame))) =
      storageList (fun p => hop.length + p.length) packets := by
    simp [storageList, Admission.charge, Function.comp_def]
  simp only [Machine.storage, Machine.sentFragments4, storageList_append, tx, storageList_cons,
    storageList_nil,
    storageList_append_one]
  omega

/-- The newest rows of a history with sends of the same row sizes cost
alike and number alike. -/
theorem keepNewest_cost_same {α : Type} (f : α → Nat) (n : Nat) (xs ys zs : List α)
    (same : ys.map f = zs.map f) :
    storageList f (keepNewest n (xs ++ ys)) = storageList f (keepNewest n (xs ++ zs)) ∧
      (keepNewest n (xs ++ ys)).length = (keepNewest n (xs ++ zs)).length := by
  have len : ys.length = zs.length := by
    have := congrArg List.length same; simpa using this
  have m : (keepNewest n (xs ++ ys)).map f = (keepNewest n (xs ++ zs)).map f := by
    simp only [keepNewest, List.length_append, len, List.map_drop, List.map_append, same]
  refine ⟨?_, ?_⟩
  · simp only [storageList, Admission.charge]
    have := congrArg (fun l => (l.map (fun x => 1 + x)).sum) m
    simpa [Function.comp_def] using this
  · have := congrArg List.length m; simpa using this

/-- A planned fragment is as long as its header and its piece. -/
theorem planned_length {cfg : Config} {s : Machine} {req : Send} {id : Nat}
    {packets : List (List UInt8)} (frag : Fragments4 cfg s req id packets) {p : List UInt8}
    (mem : p ∈ packets) :
    p.length = FictionetSpec.Ip.v4Ihl p * 4 + ((piece4 p).finish - (piece4 p).start) := by
  obtain ⟨_, _, _, each, _⟩ := frag
  obtain ⟨wf, total, -⟩ := each p mem
  obtain ⟨-, -, -, hl, tl, -⟩ := wf
  simp only [Fragment.finish, piece4, payload4, FictionetSpec.Ip.slice, List.length_take,
    List.length_drop]
  omega

/-- Every two choices of a send in fragments on one plan fit alike: their
packets have the plan's lengths, their next hops one length and their
route caches one length and cost, and an Identification costs the same
whatever its value. -/
theorem sentFragments4_fits_iff {cfg : Config} {s : Machine} {req : Send}
    (d4 : req.destination.length = 4)
    (fam : ∀ r ∈ s.routes, r.gateway.length = if r.ipv6 then 16 else 4)
    (defaults : ∀ g ∈ gateways cfg false, g.length = 4)
    {id1 id2 : Nat} {P1 P2 : List (List UInt8)} {h1 h2 : List UInt8} {r1 r2 : List Route}
    (f1 : Fragments4 cfg s req id1 P1) (f2 : Fragments4 cfg s req id2 P2)
    (p1 : P1.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start, (piece4 p).finish)) =
      fragmentPlan4 cfg s req req.payload.length)
    (p2 : P2.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4, (piece4 p).start, (piece4 p).finish)) =
      fragmentPlan4 cfg s req req.payload.length)
    (n1 : NextHop cfg s false req.source req.destination req.tos h1 r1)
    (n2 : NextHop cfg s false req.source req.destination req.tos h2 r2) :
    (s.sentFragments4 cfg req id1 P1 h1 r1).Fits cfg ↔
      (s.sentFragments4 cfg req id2 P2 h2 r2).Fits cfg := by
  obtain ⟨l1, l2, rows, cost⟩ := nextHop4_same d4 fam defaults n1 n2
  have lens : P1.map List.length = P2.map List.length := by
    have e := p1.trans p2.symm
    have m1 : P1.map List.length = (P1.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4,
        (piece4 p).start, (piece4 p).finish))).map (fun e => e.1 + (e.2.2 - e.2.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p mem
      exact planned_length f1 mem
    have m2 : P2.map List.length = (P2.map (fun p => (FictionetSpec.Ip.v4Ihl p * 4,
        (piece4 p).start, (piece4 p).finish))).map (fun e => e.1 + (e.2.2 - e.2.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p mem
      exact planned_length f2 mem
    rw [m1, m2, e]
  have count : P1.length = P2.length := by
    have := congrArg List.length lens; simpa using this
  have txCost : storageList (fun p => h1.length + p.length) P1 =
      storageList (fun p => h2.length + p.length) P2 := by
    rw [l1, l2]
    have : P1.map (fun p => 4 + p.length) = P2.map (fun p => 4 + p.length) := by
      have := congrArg (List.map (fun n => 4 + n)) lens
      simpa [List.map_map, Function.comp_def] using this
    simp only [storageList, Admission.charge]
    have := congrArg (fun l => (l.map (fun x => 1 + x)).sum) this
    simpa [Function.comp_def] using this
  have rowsSame : (P1.map (fun p => (⟨false, p.take (quoteRoom false), s.now + 2 * cfg.mdl⟩ :
      SentPacket))).map (fun x => x.bytes.length) =
      (P2.map (fun p => (⟨false, p.take (quoteRoom false), s.now + 2 * cfg.mdl⟩ :
      SentPacket))).map (fun x => x.bytes.length) := by
    have := congrArg (List.map (fun n => min n (quoteRoom false))) lens
    simpa [List.map_map, Function.comp_def, Nat.min_comm] using this
  obtain ⟨recCost, recLen⟩ : storageList (fun p => p.bytes.length) (s.record cfg false P1) =
        storageList (fun p => p.bytes.length) (s.record cfg false P2) ∧
      (s.record cfg false P1).length = (s.record cfg false P2).length := by
    unfold Machine.record
    by_cases d : cfg.discover4 = true
    · simp only [Bool.false_eq_true, ↓reduceIte, d]
      exact keepNewest_cost_same _ _ _ _ _ rowsSame
    · simp [d]
  have st : (s.sentFragments4 cfg req id1 P1 h1 r1).storage =
      (s.sentFragments4 cfg req id2 P2 h2 r2).storage := by
    have a1 := sentFragments4_storage_sum cfg s req id1 P1 h1 r1
    have a2 := sentFragments4_storage_sum cfg s req id2 P2 h2 r2
    simp only [Key.storage] at a1 a2
    omega
  unfold Machine.Fits
  rw [st]
  simp only [Machine.sentFragments4, List.length_append, List.length_map, List.length_singleton,
    count, recLen, rows]

end IpSpec

namespace IpRust

section Successor

variable {B : Type} (bytes : B → List U8)

/-- The engine after a send of several frames is related to the spec
state of `sentFragments4`: the frames queued, the history recorded, the
Identification taken and the route cache as given. -/
theorem sentFragments4_rel {Q S F H : Usize} (s : engine.Ip B Q S F H) (m : IpSpec.Machine)
    (rel : Rel bytes s m) (req : IpSpec.Send) (id : Nat) (packets : List (List UInt8))
    (hop : List UInt8) (rs : List IpSpec.Route) (rts : types.Rows engine.Route H)
    (rc : fictionet_core.deque.Deque engine.Recent H) (u : engine.IdStamps H)
    (ids : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (snt : fictionet_core.deque.Deque (engine.Sent B) H)
    (tx : fictionet_core.queue.Queue (engine.Frame B) Q) (v : U64)
    (hr : ∃ xs, RowsHolds rts xs ∧ rs = xs.map route)
    (oneRoute : (rs.map (fun r => (r.ipv6, r.destination, r.tos))).Nodup)
    (routeFamily : ∀ r ∈ rs, r.gateway.length = if r.ipv6 then 16 else 4)
    (hrec : ∃ xs, (DequeProofs.Holds rc xs ∧ IdsStamped u xs) ∧
      m.recent ++ [(IpSpec.Key.v4 req.source req.destination req.protocol id,
        m.now + (conf s.config Q S F H).mdl)] = xs.map (recentRow (conf s.config Q S F H).mdl) ∧
      xs.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ ∀ e ∈ xs, e.at.val ≤ s.now.val)
    (hids : EntropyProofs.Inv EntropySpec.Generator.chacha20 () ids ∧
      (EntropyProofs.view ids).seed = EntropyProofs.seedOf s.config.id_seed)
    (hsent : ∃ ys, DequeProofs.Holds snt ys ∧
      m.record (conf s.config Q S F H) false packets =
        ys.map (sentRow bytes (2 * (conf s.config Q S F H).mdl)) ∧
      ys.Pairwise (fun a b => a.at.val ≤ b.at.val) ∧ (∀ p ∈ ys, SentIn bytes p) ∧
      ∀ p ∈ ys, p.at.val ≤ s.now.val)
    (ht : ∃ xs, QueueProofs.Holds tx xs ∧
      m.transmitted ++ packets.map (fun p => ⟨hop, p⟩) = xs.map (frame bytes) ∧
      ∀ f ∈ xs, FrameIn bytes f)
    (hv : (m.sentFragments4 (conf s.config Q S F H) req id packets hop rs).storage = v.val)
    (fit : (m.sentFragments4 (conf s.config Q S F H) req id packets hop rs).Fits
      (conf s.config Q S F H)) :
    Rel bytes
      { s with routes := rts, recent := rc, id_stamps := u, ids := ids, sent := snt, transmitted := tx,
               storage := v }
      (m.sentFragments4 (conf s.config Q S F H) req id packets hop rs) :=
  { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
    errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
    sizes := rel.sizes, received := rel.received, transmitted := ht
    icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots
    recent := hrec, sent := hsent, paths := rel.paths, routes := hr
    failed := rel.failed, controls := rel.controls, errors := rel.errors
    storage := hv, fits := fit, distinct := rel.distinct
    oneRoute := oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily
    routeFamily := routeFamily, oneFailed := rel.oneFailed, freshSlots := rel.freshSlots
    zeroHeaders := rel.zeroHeaders, valid := rel.valid, issued := rel.issued, ids := hids }

end Successor

end IpRust

#print axioms IpRust.place_fragment_spec
#print axioms IpRust.fragment_frame_loop_spec
#print axioms IpRust.held_part
#print axioms IpRust.fragment_frame_spec
#print axioms IpRust.transmit_fragments_loop1_spec
#print axioms IpRust.fits_after_any
#print axioms IpRust.room_for_any
#print axioms IpSpec.sentFragments4_storage_sum
#print axioms IpSpec.keepNewest_cost_same
#print axioms IpSpec.planned_length
#print axioms IpSpec.sentFragments4_fits_iff
#print axioms IpRust.sentFragments4_rel
