import IpRustWriteHead
import IpSend4Whole

namespace IpRust
open FictionetSpec.Ip (overwrite natBytes withChecksum byteAt)

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- A fragment's header: `G`, a header `write_head` wrote, with Identification
`id`, Total Length `total` and the flags and Fragment Offset word `fo` set,
then the checksum a sender writes (RFC 791 3.1), in the order
`transmit_fragments` writes them. -/
def fragmentHead (G : List UInt8) (id total fo : Nat) : List UInt8 :=
  withChecksum (overwrite (overwrite (overwrite G 4 (natBytes 2 id)) 2 (natBytes 2 total)) 6
    (natBytes 2 fo)) 10

/-- The flags and Fragment Offset word of a fragment at data offset `offset`
(RFC 791 3.1): More Fragments, and the offset in eight-octet units. -/
def fragmentWord (more : Bool) (offset : Nat) : Nat := (if more then 8192 else 0) + offset / 8

private theorem checksum_header (G : List UInt8) (long : 12 ≤ G.length) :
    FictionetSpec.Ip.ChecksumVerifies (withChecksum G 10) ∧
      withChecksum G 10 = withChecksum (withChecksum G 10) 10 := by
  have takeLen : (G.take 10).length = 10 := by simp; omega
  have form : withChecksum G 10 = G.take 10 ++
      natBytes 2 (Wire.internetChecksum (FictionetSpec.Ip.toWire
        (G.take 10 ++ [0, 0] ++ G.drop 12))) ++ G.drop 12 := by
    simp [withChecksum, overwrite, List.drop_append, takeLen, natBytes_length]
  rw [form]
  exact checksum_middle (G.take 10) (G.drop 12) takeLen

private theorem fragmentHead_length (G : List UInt8) (id total fo : Nat)
    (long : 20 ≤ G.length) : (fragmentHead G id total fo).length = G.length := by
  unfold fragmentHead withChecksum
  repeat rw [length_overwrite _ _ _ (by simp [overwrite, natBytes_length]; omega)]

private theorem byteAt_overwrite_away (G V : List UInt8) (off i : Nat)
    (room : off + V.length ≤ G.length) (away : i < off ∨ off + V.length ≤ i) :
    byteAt (overwrite G off V) i = byteAt G i := by
  unfold byteAt
  rw [getElem?_overwrite _ _ _ _ room]
  rcases away with h | h
  · rw [ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem be16_overwrite_away (G V : List UInt8) (off i : Nat)
    (room : off + V.length ≤ G.length) (away : i + 2 ≤ off ∨ off + V.length ≤ i) :
    FictionetSpec.Ip.be16 (overwrite G off V) i = FictionetSpec.Ip.be16 G i := by
  rw [IpSpec.Interface.be16_eq, IpSpec.Interface.be16_eq]
  rw [byteAt_overwrite_away _ _ _ _ room (by omega),
    byteAt_overwrite_away _ _ _ _ room (by omega)]

private theorem fragmentHead_byte (G : List UInt8) (id total fo i : Nat)
    (long : 20 ≤ G.length) (away : i < 2 ∨ (8 ≤ i ∧ i < 10) ∨ 12 ≤ i) :
    byteAt (fragmentHead G id total fo) i = byteAt G i := by
  unfold fragmentHead withChecksum
  repeat rw [byteAt_overwrite_away _ _ _ _
    (by simp [overwrite, natBytes_length]; omega) (by simp [natBytes_length]; omega)]

private theorem fragmentHead_fields (G : List UInt8) (id total fo : Nat)
    (long : 20 ≤ G.length) (hi : id < 65536) (ht : total < 65536) (hf : fo < 65536) :
    FictionetSpec.Ip.be16 (fragmentHead G id total fo) 2 = total ∧
    FictionetSpec.Ip.be16 (fragmentHead G id total fo) 4 = id ∧
    FictionetSpec.Ip.be16 (fragmentHead G id total fo) 6 = fo := by
  unfold fragmentHead withChecksum
  constructor
  · rw [be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp)]
    exact IpSpec.Interface.be16_overwrite _ _ _
      (by simp [overwrite, natBytes_length]; omega) ht
  constructor
  · rw [be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp [natBytes_length])]
    exact IpSpec.Interface.be16_overwrite _ _ _ (by omega) hi
  · rw [be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp),
      be16_overwrite_away _ _ _ _
        (by simp [overwrite, natBytes_length]; omega) (by simp)]
    exact IpSpec.Interface.be16_overwrite _ _ _
      (by simp [overwrite, natBytes_length]; omega) hf

/-- A fragment: a header `write_head` wrote for a request with no data
(`Emits4`), with Identification `id`, Total Length, More Fragments and
Fragment Offset set and its checksum, then its data `D` (RFC 791 3.1, 3.2). -/
theorem fragment_packet (m : IpSpec.Machine) (req : IpSpec.Send) (G D : List UInt8)
    (id off : Nat) (more : Bool) (emits : IpSpec.Emits4 m req G) (empty : req.payload = [])
    (opts : req.options.length ≤ 40) (hid : id < 65536) (htot : G.length + D.length < 65536)
    (hoff : off / 8 < 8192) :
    let p := fragmentHead G id (G.length + D.length) (fragmentWord more off) ++ D
    IpSpec.WellFormed4 p ∧ p.length = FictionetSpec.Ip.v4TotalLength p ∧
    IpSpec.header4 p = fragmentHead G id (G.length + D.length) (fragmentWord more off) ∧
    IpSpec.header4 p = withChecksum (IpSpec.header4 p) 10 ∧
    FictionetSpec.Ip.v4Ihl p * 4 = G.length ∧
    IpSpec.source4 p = req.source ∧ IpSpec.destination4 p = req.destination ∧
    FictionetSpec.Ip.v4Protocol p = req.protocol ∧ byteAt p 1 = req.tos ∧
    FictionetSpec.Ip.v4Ttl p = req.hopLimit.getD m.ttl ∧
    FictionetSpec.Ip.v4Identification p = id ∧ FictionetSpec.Ip.v4DF p = false ∧
    byteAt p 6 / 128 = 0 ∧
    (IpSpec.header4 p).drop 20 = IpSpec.wireOptions4 m req ∧
    IpSpec.piece4 p = { start := 8 * (off / 8), bytes := D, more := more, ecn := byteAt G 1 % 4 } ∧
    p.length = G.length + D.length := by
  obtain ⟨gl, g0, g1, _, _, _, _, _, gttl, gproto, gsrc, gdst, gopts, _, _, _⟩ := emits
  have lengthG : G.length = 20 + 4 * ((req.options.length + 3) / 4) := by
    simpa only [empty, List.length_nil, Nat.add_zero] using gl
  have long : 20 ≤ G.length := by omega
  have wordSmall : fragmentWord more off < 16384 := by cases more <;> simp [fragmentWord] <;> omega
  let H := fragmentHead G id (G.length + D.length) (fragmentWord more off)
  let p := H ++ D
  have hl : H.length = G.length := fragmentHead_length _ _ _ _ long
  have pl : p.length = G.length + D.length := by simp only [p, List.length_append, hl]
  have same (i : Nat) (away : i < 2 ∨ (8 ≤ i ∧ i < 10) ∨ 12 ≤ i) (hi : i < G.length) :
      byteAt p i = byteAt G i := by
    rw [IpSpec.Interface.byteAt_append_left H D i (by omega)]
    exact fragmentHead_byte _ _ _ _ _ long away
  have first : byteAt p 0 = 64 + 5 + (req.options.length + 3) / 4 :=
    (same 0 (by omega) (by omega)).trans g0
  have ihl : FictionetSpec.Ip.v4Ihl p * 4 = G.length := by
    simp only [FictionetSpec.Ip.v4Ihl, first]
    omega
  have head : IpSpec.header4 p = H := by
    rw [IpSpec.header4, ihl, ← hl, List.take_append_length]
  have appendField (i : Nat) (hi : i + 2 ≤ G.length) :
      FictionetSpec.Ip.be16 p i = FictionetSpec.Ip.be16 H i := by
    rw [IpSpec.Interface.be16_eq, IpSpec.Interface.be16_eq,
      IpSpec.Interface.byteAt_append_left H D i (by omega),
      IpSpec.Interface.byteAt_append_left H D (i + 1) (by omega)]
  obtain ⟨total, ident, frag⟩ := fragmentHead_fields G id (G.length + D.length)
    (fragmentWord more off) long hid htot (by omega)
  have totalP : FictionetSpec.Ip.v4TotalLength p = G.length + D.length := by
    rw [FictionetSpec.Ip.v4TotalLength, appendField 2 (by omega)]
    exact total
  have identP : FictionetSpec.Ip.v4Identification p = id := by
    rw [FictionetSpec.Ip.v4Identification, appendField 4 (by omega)]
    exact ident
  have fragP : FictionetSpec.Ip.be16 p 6 = fragmentWord more off := by
    rw [appendField 6 (by omega)]; exact frag
  have hiByte : byteAt p 6 = fragmentWord more off / 256 := by
    have low : byteAt p 7 < 256 := by
      unfold byteAt
      cases h : p[7]? with
      | none => simp
      | some x => simpa using x.toNat_lt
    have equation := fragP
    simp only [IpSpec.Interface.be16_eq, show 6 + 1 = 7 from rfl] at equation
    omega
  have flags : FictionetSpec.Ip.v4DF p = false ∧ byteAt p 6 / 128 = 0 ∧
      FictionetSpec.Ip.v4MF p = more ∧ FictionetSpec.Ip.v4FragmentOffset p = off / 8 := by
    simp only [FictionetSpec.Ip.v4DF, FictionetSpec.Ip.v4MF,
      FictionetSpec.Ip.v4FragmentOffset, hiByte, fragP]
    cases more <;> simp only [fragmentWord, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      decide_eq_false_iff_not, decide_eq_true_eq]
    all_goals omega
  have sliceSame (i n : Nat) (hi : 12 ≤ i) (hn : i + n ≤ G.length) :
      FictionetSpec.Ip.slice p i n = FictionetSpec.Ip.slice G i n := by
    apply List.ext_getElem?
    intro j
    simp only [FictionetSpec.Ip.slice, List.getElem?_take, List.getElem?_drop]
    split
    · have eq := same (i + j) (by omega) (by omega)
      have pin : i + j < p.length := by omega
      have gin : i + j < G.length := by omega
      simp only [byteAt, List.getElem?_eq_getElem pin,
        List.getElem?_eq_getElem gin] at eq
      simp only [List.getElem?_eq_getElem pin, List.getElem?_eq_getElem gin]
      exact congrArg some (UInt8.toNat_inj.mp eq)
    · rfl
  have options : H.drop 20 = IpSpec.wireOptions4 m req := by
    have eq : H.drop 20 = G.drop 20 := by
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_drop]
      unfold H fragmentHead withChecksum
      repeat rw [getElem?_overwrite _ _ _ _ (by simp [overwrite, natBytes_length]; omega)]
      simp only [natBytes_length, List.length_cons, List.length_nil]
      split_ifs <;> first | rfl | omega
    rw [eq]
    rw [FictionetSpec.Ip.slice, ← lengthG, List.take_of_length_le (by simp)] at gopts
    exact gopts
  have checksum : FictionetSpec.Ip.ChecksumVerifies H ∧ H = withChecksum H 10 := by
    apply checksum_header
    simp [overwrite, natBytes_length]; omega
  have data : IpSpec.payload4 p = D := by
    rw [IpSpec.payload4, ihl, totalP, FictionetSpec.Ip.slice,
      Nat.add_sub_cancel_left, ← hl, List.drop_append_length, List.take_length]
  refine ⟨?_, pl.trans totalP.symm, head, ?_, ihl, ?_, ?_, ?_, ?_, ?_, identP,
    flags.1, flags.2.1, ?_, ?_, pl⟩
  · change IpSpec.WellFormed4 p
    refine ⟨by omega, ?_, ?_, by omega, by omega, ?_⟩
    · rw [first]; omega
    · simp only [FictionetSpec.Ip.v4Ihl, first]; omega
    · rw [head]; exact checksum.1
  · rw [head]; exact checksum.2
  · exact (sliceSame 12 4 (by omega) (by omega)).trans gsrc
  · exact (sliceSame 16 4 (by omega) (by omega)).trans gdst
  · exact (same 9 (by omega) (by omega)).trans gproto
  · exact (same 1 (by omega) (by omega)).trans g1
  · exact (same 8 (by omega) (by omega)).trans gttl
  · rw [head]; exact options
  · change IpSpec.piece4 p = _
    simp only [IpSpec.piece4, flags.2.2.2, data, flags.2.2.1,
      same 1 (by omega) (by omega)]

end IpRust

#print axioms IpRust.checksum_header
#print axioms IpRust.fragmentHead_length
#print axioms IpRust.byteAt_overwrite_away
#print axioms IpRust.be16_overwrite_away
#print axioms IpRust.fragmentHead_byte
#print axioms IpRust.fragmentHead_fields
#print axioms IpRust.fragment_packet
