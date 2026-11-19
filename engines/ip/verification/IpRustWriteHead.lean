import IpRustSendable4

/-! # The IPv4 header a send writes

`write_head4_spec`: `send.write_head` on an IPv4 head whose options meet the
sender rules and whose Total Length fits 16 bits writes the header `Emits4`
asks for (RFC 791 3.1): IHL, TOS, Total Length, DF as asked with MF and the
offset zero, TTL, protocol, addresses, the padded options stamped at the
clock (`wireOptions4`), and the header checksum a sender writes, which also
verifies (`withChecksum`, `ChecksumVerifies`). The Identification is the
head's. `checksum_middle`: a checksum word written at an even offset makes
the sum all ones. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (natBytes byteAt)

namespace IpRust

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem wire_octet_val (x : UInt8) : (⟨x.toBitVec⟩ : U8).val = x.toNat := by rfl

theorem put_octets {a b : Array U8 72#usize} {at_ n v : Nat}
    (h : Put a.val b.val at_ n v) (fits : at_ + n ≤ 72) :
    octets b.val = (octets a.val).take at_ ++ natBytes n v ++
      (octets a.val).drop (at_ + n) := by
  apply List.ext_getElem?
  intro i
  rw [octets_getElem?, h]
  have al : a.val.length = 72 := by simp
  simp only [List.getElem?_append, List.length_append, List.length_take,
    octets_length, al, List.getElem?_take, List.getElem?_drop,
    natBytes_length, natBytes_getElem?]
  have lo : min at_ 72 = at_ := by omega
  rw [lo]
  by_cases hi : i < at_
  · simp [hi, show i < at_ + n by omega,
      show ¬ at_ ≤ i by omega, octets_getElem?]
  · by_cases hn : i < at_ + n
    · simp [hi, hn, show at_ ≤ i by omega, show i - at_ < n by omega,
        show n - 1 - (i - at_) = at_ + n - 1 - i by omega]
    · simp only [hn, ↓reduceIte]
      rw [octets_getElem?]
      rw [show at_ + n + (i - (at_ + n)) = i by omega]
      simp

theorem checksum_middle (A B : List UInt8) (hA : A.length = 10) :
    let k := Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B))
    FictionetSpec.Ip.ChecksumVerifies (A ++ natBytes 2 k ++ B) ∧
      A ++ natBytes 2 k ++ B =
        FictionetSpec.Ip.withChecksum (A ++ natBytes 2 k ++ B) 10 := by
  let n := (Wire.words16 (FictionetSpec.Ip.toWire A)).sum +
    (Wire.words16 (FictionetSpec.Ip.toWire B)).sum
  have even : (FictionetSpec.Ip.toWire A).length % 2 = 0 := by
    simp [FictionetSpec.Ip.toWire, hA]
  have zsum : Wire.onesSum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B)) =
      Wire.foldCarries n := by
    rw [toWire_append, toWire_append, List.append_assoc, Wire.onesSum,
      Wire.words16_sum_append _ _ even]
    simp [FictionetSpec.Ip.toWire, Wire.words16, n, UScalar.val]
  let k := Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B))
  have ks : k = 65535 - Wire.foldCarries n := by
    simp only [k, Wire.internetChecksum, zsum]
  have kb : k < 65536 := by omega
  have word : (Wire.words16 (FictionetSpec.Ip.toWire (natBytes 2 k) ++
      FictionetSpec.Ip.toWire B)).sum = k + (Wire.words16 (FictionetSpec.Ip.toWire B)).sum := by
    simp [natBytes, List.range_succ, FictionetSpec.Ip.toWire, Wire.words16, wire_octet_val]
    omega
  constructor
  · unfold FictionetSpec.Ip.ChecksumVerifies
    rw [toWire_append, toWire_append, List.append_assoc, Wire.onesSum,
      Wire.words16_sum_append _ _ even, word]
    rw [show (Wire.words16 (FictionetSpec.Ip.toWire A)).sum +
      (k + (Wire.words16 (FictionetSpec.Ip.toWire B)).sum) = n + k by dsimp [n]; omega]
    rw [← Wire.foldCarries_add_left, ks]
    have bound := Wire.foldCarries_lt n
    rw [Nat.add_sub_of_le (by omega : Wire.foldCarries n ≤ 65535)]
    exact Wire.foldCarries_of_lt (by omega)
  · have middle : ∀ X Y : List UInt8, X.length = 2 → Y.length = 2 →
        FictionetSpec.Ip.overwrite (A ++ X ++ B) 10 Y = A ++ Y ++ B := by
      intro X Y hX hY
      simp [FictionetSpec.Ip.overwrite, List.drop_append, hA, hX, hY]
    change A ++ natBytes 2 k ++ B = FictionetSpec.Ip.withChecksum (A ++ natBytes 2 k ++ B) 10
    unfold FictionetSpec.Ip.withChecksum
    rw [middle _ _ (natBytes_length 2 k) (by simp)]
    exact (middle _ _ (by simp) (natBytes_length 2 k)).symm

theorem set_get_val (a : Array U8 72#usize) (j : Usize) (x : U8) (i : Nat)
    (hj : j.val < 72) :
    ((a.set j x).val[i]?).map UScalar.val =
      if j.val = i then some x.val else (a.val[i]?).map UScalar.val := by
  have al : a.val.length = 72 := by simp
  by_cases h : j.val = i
  · have hi : i < 72 := by omega
    simp [Array.set_val_eq, h, hi, al]
  · simp [Array.set_val_eq, h]

theorem head_zero_octets (o a b c d : Array U8 72#usize)
    (first tos flags ttl proto : U8) (size id : U16) (src dst : U32)
    (pa : Put ((o.set 0#usize first).set 1#usize tos).val a.val 2 2 size.val)
    (pb : Put a.val b.val 4 2 id.val)
    (pc : Put ((((((b.set 6#usize flags).set 7#usize 0#u8).set 8#usize ttl).set
      9#usize proto).set 10#usize 0#u8).set 11#usize 0#u8).val c.val 12 4 src.val)
    (pd : Put c.val d.val 16 4 dst.val) :
    octets d.val = [octet first, octet tos] ++ natBytes 2 size.val ++ natBytes 2 id.val ++
      [octet flags, 0, octet ttl, octet proto, 0, 0] ++ a4 src ++ a4 dst ++
      (octets o.val).drop 20 := by
  apply List.ext_getElem?
  intro i
  have fields := pd i
  rw [pc i] at fields
  rw [set_get_val _ 11#usize _ i (by simp), set_get_val _ 10#usize _ i (by simp),
    set_get_val _ 9#usize _ i (by simp), set_get_val _ 8#usize _ i (by simp),
    set_get_val _ 7#usize _ i (by simp), set_get_val _ 6#usize _ i (by simp), pb i, pa i,
    set_get_val _ 1#usize _ i (by simp), set_get_val _ 0#usize _ i (by simp)] at fields
  rw [octets_getElem?, fields]
  by_cases hi : i < 20
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
        i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨
        i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19)
      with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;>
      subst i <;>
      simp [a4, natBytes, List.range_succ, octet_eq]
  · have ge : 20 ≤ i := by omega
    rw [ite_no (by omega), ite_no (by omega)]
    simp only [show (11#usize).val ≠ i by simp; omega,
      show (10#usize).val ≠ i by simp; omega,
      show (9#usize).val ≠ i by simp; omega,
      show (8#usize).val ≠ i by simp; omega,
      show (7#usize).val ≠ i by simp; omega,
      show (6#usize).val ≠ i by simp; omega, ↓reduceIte]
    rw [ite_no (by omega), ite_no (by omega)]
    simp only [show (1#usize).val ≠ i by simp; omega,
      show (0#usize).val ≠ i by simp; omega, ↓reduceIte]
    rw [← octets_getElem?]
    rw [List.getElem?_append_right (by simp [a4, natBytes_length]; omega)]
    simp only [List.getElem?_drop, List.length_append, List.length_cons, List.length_nil,
      a4, natBytes_length]
    congr 1
    omega

theorem write_head4_spec (out : Array U8 72#usize) (h : send.Head) (body : Usize) (now : U64)
    (src dst : U32) (hs : h.source = .V4 src) (hd : h.destination = .V4 dst)
    (len40 : h.options_len.val ≤ 40)
    (m : IpSpec.Machine) (req : IpSpec.Send) (hnow : m.now = now.val)
    (rs : req.source = a4 src) (rd : req.destination = a4 dst)
    (rtos : req.tos = h.tos.val) (rproto : req.protocol = h.protocol.val)
    (rdf : req.dontFragment = h.dont_fragment)
    (rttl : req.hopLimit.getD m.ttl = h.hop_limit.val)
    (ropt : req.options = octets (h.options.val.take h.options_len.val))
    (sender : ∀ e, ¬ FictionetSpec.Ip.Ipv4OptionsError (IpSpec.paddedOptions4 req) e true)
    (hbody : req.payload.length = body.val)
    (total : 20 + 4 * ((req.options.length + 3) / 4) + body.val ≤ 65535) :
    ∃ e out', send.write_head out h body now = ok (e, out') ∧
      e.val = 20 + 4 * ((req.options.length + 3) / 4) ∧
      IpSpec.Emits4 m req ((octets out'.val).take e.val ++ req.payload) ∧
      FictionetSpec.Ip.v4Identification ((octets out'.val).take e.val ++ req.payload) = h.id.val := by
  obtain ⟨asked, hasked, hav⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      { «end» := h.options_len } h.options.to_slice (by simpa using len40))
  have askedval : asked.val = h.options.val.take h.options_len.val := by
    simpa [List.slice] using hav.1
  have av : octets asked.val = req.options := by rw [askedval, ← ropt]
  have al : asked.length = h.options_len.val := hav.2
  have pl : padArea (octets asked.val) = IpSpec.paddedOptions4 req := by
    rw [av]; rfl
  obtain ⟨framed, clear, -, -⟩ := IpSpec.Interface.sender_options_facts _ sender
  obtain ⟨e, o, ho, ev, ov⟩ := put_options4_spec out asked now src (by omega)
    (by rw [pl]; exact framed) (by rw [pl]; exact clear)
  have avlen : asked.length = req.options.length := by rw [← av, octets_length]
  rw [avlen] at ev
  have e20 : 20 ≤ e.val := by omega
  have e60 : e.val ≤ 60 := by rw [ev, ← avlen, al]; omega
  let W := IpSpec.wireOptions4 m req
  have ov' : octets o.val = (octets out.val).take 20 ++ W ++
      (octets out.val).drop e.val := by
    rw [ov, pl]
    simp only [W, IpSpec.wireOptions4, IpSpec.originOptions4, hnow, rs]
  have wl : W.length = e.val - 20 := by
    have lengths := congrArg List.length ov'
    have ol : (octets out.val).length = 72 := by simp [octets]
    have oL : (octets o.val).length = 72 := by simp [octets]
    simp only [List.length_append, List.length_take, List.length_drop, ol, oL] at lengths
    omega
  obtain ⟨q, hq, qv⟩ := ok_of_spec (Usize.div_spec (x := e) (y := 4#usize) (by simp))
  have qval : q.val = e.val / 4 := by simpa using qv
  let first := 64#u8 ||| UScalar.cast .U8 q
  let flags : U8 := if h.dont_fragment then 64#u8 else 0#u8
  let o3 := (o.set 0#usize first).set 1#usize h.tos
  have addbound : e.val + body.val ≤ Usize.max := by
    have : 65535 ≤ Usize.max := by
      clear * -
      scalar_tac
    omega
  obtain ⟨sz, hsz, szv⟩ := ok_of_spec (Usize.add_spec (x := e) (y := body) addbound)
  have szval : sz.val = e.val + body.val := by simpa using szv
  let size := UScalar.cast .U16 sz
  have sizeval : size.val = e.val + body.val := by
    simp only [size, cast16_val, szval]
    apply Nat.mod_eq_of_lt
    omega
  obtain ⟨a, ha, pa⟩ := put16_spec o3 2#usize size (by simp)
  obtain ⟨b, hb, pb⟩ := put16_spec a 4#usize h.id (by simp)
  let o11 := ((((((b.set 6#usize flags).set 7#usize 0#u8).set 8#usize h.hop_limit).set
    9#usize h.protocol).set 10#usize 0#u8).set 11#usize 0#u8)
  obtain ⟨c, hc, pc⟩ := put32_spec o11 12#usize src (by simp)
  obtain ⟨d, hd', pd⟩ := put32_spec c 16#usize dst (by simp)
  have dv := head_zero_octets o a b c d first h.tos flags h.hop_limit h.protocol size h.id
    src dst pa pb pc pd
  let A := [octet first, octet h.tos] ++ natBytes 2 size.val ++ natBytes 2 h.id.val ++
    [octet flags, 0, octet h.hop_limit, octet h.protocol]
  let B := a4 src ++ a4 dst ++ W
  let T := (octets out.val).drop e.val
  have AL : A.length = 10 := by simp [A, natBytes_length]
  have BL : B.length = 8 + W.length := by simp [B, a4, natBytes_length]; omega
  have full : octets d.val = A ++ [0, 0] ++ B ++ T := by
    rw [dv, ov']
    have pref : ((octets out.val).take 20).length = 20 := by simp [octets]
    simp only [List.append_assoc, List.drop_append, pref, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by omega : ((octets out.val).take 20).length ≤ 20),
      List.nil_append]
    simp [A, B, T, List.append_assoc]
  have ZL : (A ++ [0, 0] ++ B).length = e.val := by
    simp only [List.length_append, AL, BL, List.length_cons, List.length_nil]
    omega
  have taken : (octets d.val).take e.val = A ++ [0, 0] ++ B := by
    rw [full, ← ZL, List.take_append_length]
  obtain ⟨sl, hsl, slv⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := e }
      d.to_slice (by simp; omega))
  have slbytes : octets sl.val = A ++ [0, 0] ++ B := by
    rw [slv.1, Array.val_to_slice]
    simpa [List.slice, octets, List.map_take] using taken
  obtain ⟨sum, hsum, sumv⟩ := ok_of_spec (CodecMeaning.internet_spec sl)
  have sumval : sum.val = Wire.internetChecksum (FictionetSpec.Ip.toWire (A ++ [0, 0] ++ B)) := by
    rw [sumv, ← slbytes, toWire_octets]
  obtain ⟨out', hout', pout'⟩ := put16_spec d 10#usize sum (by simp)
  have finalfull : octets out'.val = A ++ natBytes 2 sum.val ++ B ++ T := by
    rw [put_octets pout' (by simp), full]
    simp [List.drop_append, AL, List.append_assoc]
  have FL : (A ++ natBytes 2 sum.val ++ B).length = e.val := by
    simp only [List.length_append, AL, BL, natBytes_length]
    omega
  have finaltake : (octets out'.val).take e.val = A ++ natBytes 2 sum.val ++ B := by
    rw [finalfull, ← FL, List.take_append_length]
  have checksum := checksum_middle A B AL
  rw [← sumval] at checksum
  let H := A ++ natBytes 2 sum.val ++ B
  let P := H ++ req.payload
  have plen : P.length = e.val + req.payload.length := by
    change (H ++ req.payload).length = _
    rw [List.length_append, show H.length = e.val from FL]
  have takeP : P.take e.val = H := List.take_left' FL
  have dropP : P.drop e.val = req.payload := List.drop_left' FL
  have qsmall : q.val < 64 := by omega
  have firstval : first.val = 64 + 5 + (req.options.length + 3) / 4 := by
    simp only [first, UScalar.val_or, cast8_val]
    change 64 ||| (q.val % 256) = _
    rw [Nat.mod_eq_of_lt (by omega : q.val < 256)]
    calc
      64 ||| q.val = 64 + q.val := shift_or 1 q.val 6 (by omega)
      _ = _ := by omega
  have f0 : byteAt P 0 = first.val := octet_toNat first
  have f1 : byteAt P 1 = h.tos.val := octet_toNat h.tos
  have f6 : byteAt P 6 = flags.val := octet_toNat flags
  have f7 : byteAt P 7 = 0 := rfl
  have f8 : byteAt P 8 = h.hop_limit.val := octet_toNat h.hop_limit
  have f9 : byteAt P 9 = h.protocol.val := octet_toNat h.protocol
  have frag : byteAt P 6 / 128 = 0 ∧ FictionetSpec.Ip.v4DF P = req.dontFragment ∧
      FictionetSpec.Ip.v4MF P = false ∧ FictionetSpec.Ip.v4FragmentOffset P = 0 := by
    cases df : h.dont_fragment <;>
      simp [FictionetSpec.Ip.v4DF, FictionetSpec.Ip.v4MF, FictionetSpec.Ip.v4FragmentOffset,
        IpSpec.Interface.be16_eq, f6, f7, rdf, flags, df]
  have sizeField : FictionetSpec.Ip.v4TotalLength P = size.val := by
    have bound : size.val < 65536 := by have := size.hBounds; simpa using this
    simp [FictionetSpec.Ip.v4TotalLength, IpSpec.Interface.be16_eq, byteAt, P, H, A,
      natBytes, List.range_succ, UInt8.toNat_ofNat']; omega
  have idField : FictionetSpec.Ip.v4Identification P = h.id.val := by
    have bound : h.id.val < 65536 := by have := h.id.hBounds; simpa using this
    simp [FictionetSpec.Ip.v4Identification, IpSpec.Interface.be16_eq, byteAt, P, H, A,
      natBytes, List.range_succ, UInt8.toNat_ofNat']; omega
  have area : FictionetSpec.Ip.slice P 20 (e.val - 20) = W := by
    change (W ++ req.payload).take (e.val - 20) = W
    exact List.take_left' wl
  refine ⟨e, out', ?_, ev, ?_, ?_⟩
  · have pick : (if h.dont_fragment then ok 64#u8 else ok 0#u8) = ok flags := by
      cases flag : h.dont_fragment <;> simp [flag, flags]
    unfold send.write_head
    simp (disch := simp) [hs, hd, Array.index_SliceIndexRangeToUsizeSlice, hasked, ho,
      hq, lift, hsz, ha, hb, hc, hd', hsl, hsum, hout', update_ok, o3, o11, first, size, pick]
  · rw [finaltake]
    change IpSpec.Emits4 m req P
    unfold IpSpec.Emits4
    dsimp only
    rw [← ev]
    refine ⟨plen, f0.trans firstval, f1.trans rtos.symm, ?_, frag.1, frag.2.1, frag.2.2.1,
      frag.2.2.2, f8.trans rttl.symm, f9.trans rproto.symm, ?_, ?_, area, ?_, ?_, dropP⟩
    · rw [sizeField, plen, hbody, sizeval]
    · exact (show IpSpec.source4 P = a4 src by rfl).trans rs.symm
    · exact (show IpSpec.destination4 P = a4 dst by rfl).trans rd.symm
    · rw [takeP]; exact checksum.1
    · rw [takeP]; exact checksum.2
  · rw [finaltake]
    exact idField

end IpRust

#print axioms IpRust.put_octets
#print axioms IpRust.wire_octet_val
#print axioms IpRust.checksum_middle
#print axioms IpRust.head_zero_octets
#print axioms IpRust.set_get_val
#print axioms IpRust.write_head4_spec
