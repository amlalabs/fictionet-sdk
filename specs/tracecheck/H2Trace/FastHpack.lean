import Http2EngineSpec.Framing

/-!
# The RFC 7541 decoder, in a form the kernel runs quickly

The trace theorems are proved by the kernel evaluating `check`, and the
cost of that evaluation is Huffman decoding. The reference decoder
(`Fictionet.Spec.Huffman.segment`) tries to match the pending bits after
every bit by scanning all 257 symbols, and finds each symbol's code by
walking the code table from its start (`code`): tens of thousands of kernel
steps per bit, so a few hundred octets of Huffman-coded fields took the
kernel most of an hour and more than 10 GB.

`fastHpackDecoder` is the same decoder with two changes: the codes are
grouped by length (`codesOfLength`), and the value of the pending bits is
kept as a number instead of recomputed. Every function from the Huffman
segmentation up to the whole decoder is proved equal to its reference
counterpart, ending in `fastHpackDecoder_eq : fastHpackDecoder =
rfcHpackDecoder`. The checker runs `fastHpackDecoder`; the relation, and so
every theorem about a trace, still names `rfcHpackDecoder`.
-/

namespace H2Trace
open Http2 Fictionet.Spec.Huffman

/-! ## Huffman codes by length -/

/-- RFC 7541 Appendix B grouped by code length: entry `L` lists, in symbol
order, `(value, symbol)` for each code of `L` bits. `codesOfLength_eq`
proves it is the grouping of `codeTable` itself. -/
def codesOfLength : List (List (Nat × Sym)) := [
  [],
  [],
  [],
  [],
  [],
  [(0, 48), (1, 49), (2, 50), (3, 97), (4, 99), (5, 101), (6, 105), (7, 111), (8, 115), (9, 116)],
  [(20, 32), (21, 37), (22, 45), (23, 46), (24, 47), (25, 51), (26, 52), (27, 53), (28, 54), (29, 55), (30, 56), (31, 57), (32, 61), (33, 65), (34, 95), (35, 98), (36, 100), (37, 102), (38, 103), (39, 104), (40, 108), (41, 109), (42, 110), (43, 112), (44, 114), (45, 117)],
  [(92, 58), (93, 66), (94, 67), (95, 68), (96, 69), (97, 70), (98, 71), (99, 72), (100, 73), (101, 74), (102, 75), (103, 76), (104, 77), (105, 78), (106, 79), (107, 80), (108, 81), (109, 82), (110, 83), (111, 84), (112, 85), (113, 86), (114, 87), (115, 89), (116, 106), (117, 107), (118, 113), (119, 118), (120, 119), (121, 120), (122, 121), (123, 122)],
  [(248, 38), (249, 42), (250, 44), (251, 59), (252, 88), (253, 90)],
  [],
  [(1016, 33), (1017, 34), (1018, 40), (1019, 41), (1020, 63)],
  [(2042, 39), (2043, 43), (2044, 124)],
  [(4090, 35), (4091, 62)],
  [(8184, 0), (8185, 36), (8186, 64), (8187, 91), (8188, 93), (8189, 126)],
  [(16380, 94), (16381, 125)],
  [(32764, 60), (32765, 96), (32766, 123)],
  [],
  [],
  [],
  [(524272, 92), (524273, 195), (524274, 208)],
  [(1048550, 128), (1048551, 130), (1048552, 131), (1048553, 162), (1048554, 184), (1048555, 194), (1048556, 224), (1048557, 226)],
  [(2097116, 153), (2097117, 161), (2097118, 167), (2097119, 172), (2097120, 176), (2097121, 177), (2097122, 179), (2097123, 209), (2097124, 216), (2097125, 217), (2097126, 227), (2097127, 229), (2097128, 230)],
  [(4194258, 129), (4194259, 132), (4194260, 133), (4194261, 134), (4194262, 136), (4194263, 146), (4194264, 154), (4194265, 156), (4194266, 160), (4194267, 163), (4194268, 164), (4194269, 169), (4194270, 170), (4194271, 173), (4194272, 178), (4194273, 181), (4194274, 185), (4194275, 186), (4194276, 187), (4194277, 189), (4194278, 190), (4194279, 196), (4194280, 198), (4194281, 228), (4194282, 232), (4194283, 233)],
  [(8388568, 1), (8388569, 135), (8388570, 137), (8388571, 138), (8388572, 139), (8388573, 140), (8388574, 141), (8388575, 143), (8388576, 147), (8388577, 149), (8388578, 150), (8388579, 151), (8388580, 152), (8388581, 155), (8388582, 157), (8388583, 158), (8388584, 165), (8388585, 166), (8388586, 168), (8388587, 174), (8388588, 175), (8388589, 180), (8388590, 182), (8388591, 183), (8388592, 188), (8388593, 191), (8388594, 197), (8388595, 231), (8388596, 239)],
  [(16777194, 9), (16777195, 142), (16777196, 144), (16777197, 145), (16777198, 148), (16777199, 159), (16777200, 171), (16777201, 206), (16777202, 215), (16777203, 225), (16777204, 236), (16777205, 237)],
  [(33554412, 199), (33554413, 207), (33554414, 234), (33554415, 235)],
  [(67108832, 192), (67108833, 193), (67108834, 200), (67108835, 201), (67108836, 202), (67108837, 205), (67108838, 210), (67108839, 213), (67108840, 218), (67108841, 219), (67108842, 238), (67108843, 240), (67108844, 242), (67108845, 243), (67108846, 255)],
  [(134217694, 203), (134217695, 204), (134217696, 211), (134217697, 212), (134217698, 214), (134217699, 221), (134217700, 222), (134217701, 223), (134217702, 241), (134217703, 244), (134217704, 245), (134217705, 246), (134217706, 247), (134217707, 248), (134217708, 250), (134217709, 251), (134217710, 252), (134217711, 253), (134217712, 254)],
  [(268435426, 2), (268435427, 3), (268435428, 4), (268435429, 5), (268435430, 6), (268435431, 7), (268435432, 8), (268435433, 11), (268435434, 12), (268435435, 14), (268435436, 15), (268435437, 16), (268435438, 17), (268435439, 18), (268435440, 19), (268435441, 20), (268435442, 21), (268435443, 23), (268435444, 24), (268435445, 25), (268435446, 26), (268435447, 27), (268435448, 28), (268435449, 29), (268435450, 30), (268435451, 31), (268435452, 127), (268435453, 220), (268435454, 249)],
  [],
  [(1073741820, 10), (1073741821, 13), (1073741822, 22), (1073741823, 256)]
]

theorem codesOfLength_eq : ∀ L, L < 31 →
    codesOfLength.getD L [] =
      ((List.finRange 257).filter (fun s => (code s).2 == L)).map (fun s => ((code s).1, s)) := by
  decide +kernel

theorem code_length_le : ∀ s ∈ List.finRange 257, (code s).2 ≤ 30 := by decide +kernel

theorem find?_filter_and {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).find? q = l.find? (fun a => p a && q a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih]

/-- The symbol whose code is the `L` bits of value `v`. -/
def matchCodeOf (v L : Nat) : Option Sym :=
  ((codesOfLength.getD L []).find? (fun p => p.1 == v)).map Prod.snd

theorem matchCodeOf_spec (v L : Nat) :
    matchCodeOf v L = (List.finRange 257).find? (fun s => code s == (v, L)) := by
  have hp : (fun s : Sym => code s == (v, L)) =
      (fun s => (code s).2 == L && (code s).1 == v) := by
    funext s
    generalize code s = c
    obtain ⟨a, b⟩ := c
    show (a == v && b == L) = (b == L && a == v)
    rw [Bool.and_comm]
  rw [hp, ← find?_filter_and]
  by_cases hL : L < 31
  · rw [matchCodeOf, codesOfLength_eq L hL, List.find?_map, Option.map_map]
    simp [Function.comp_def]
  · have h1 : codesOfLength.getD L [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [codesOfLength]; omega)]
      rfl
    have h2 : (List.finRange 257).filter (fun s => (code s).2 == L) = [] := by
      rw [List.filter_eq_nil_iff]
      intro s hs
      have := code_length_le s hs
      simp only [beq_iff_eq]
      omega
    rw [matchCodeOf, h1, h2]
    rfl

theorem matchCodeOf_eq (acc : Bits) : matchCodeOf (bitsVal acc) acc.length = matchCode acc :=
  matchCodeOf_spec _ _

/-! ## Huffman decoding -/

/-- `segment.go`, carrying the value `v` and length `L` of the pending bits. -/
def segmentFrom (acc : Bits) (v L : Nat) : Bits → List Sym → List Sym × Bits
  | [], out => (out.reverse, acc)
  | b :: bs, out =>
    let v' := 2 * v + (if b then 1 else 0)
    match matchCodeOf v' (L + 1) with
    | some s => segmentFrom [] 0 0 bs (s :: out)
    | none => segmentFrom (acc ++ [b]) v' (L + 1) bs out

theorem bitsVal_snoc (acc : Bits) (b : Bool) :
    bitsVal (acc ++ [b]) = 2 * bitsVal acc + (if b then 1 else 0) := by
  simp [bitsVal, List.foldl_append]

theorem segmentFrom_eq : ∀ (bits acc : Bits) (out : List Sym),
    segmentFrom acc (bitsVal acc) acc.length bits out = segment.go acc bits out
  | [], acc, out => by simp [segmentFrom, segment.go]
  | b :: bs, acc, out => by
    have hm : matchCodeOf (2 * bitsVal acc + (if b then 1 else 0)) (acc.length + 1) =
        matchCode (acc ++ [b]) := by
      rw [← matchCodeOf_eq, bitsVal_snoc, List.length_append, List.length_singleton]
    simp only [segmentFrom, segment.go, hm]
    cases matchCode (acc ++ [b]) with
    | some s => exact segmentFrom_eq bs [] _
    | none =>
      have := segmentFrom_eq bs (acc ++ [b]) out
      rwa [bitsVal_snoc, List.length_append, List.length_singleton] at this

/-- `decodeHuffman`, segmenting with `segmentFrom`. -/
def decodeHuffmanFast (data : List UInt8) : Except HuffmanError (List UInt8) :=
  let (ss, pad) := segmentFrom [] 0 0 (octetsBits data) []
  if ss.contains eos then .error .eosSymbol
  else if 7 < pad.length then .error .paddingTooLong
  else if !pad.isPrefixOf (symBits eos) then .error .paddingNotEos
  else .ok (ss.map (fun s => UInt8.ofNat s.val))

theorem decodeHuffmanFast_eq : decodeHuffmanFast = decodeHuffman := by
  funext data
  have h := segmentFrom_eq (octetsBits data) [] []
  simp only [bitsVal, List.foldl_nil, List.length_nil] at h
  simp only [decodeHuffmanFast, decodeHuffman, segment, h]
  rfl

/-! ## String literals and HPACK, with the faster Huffman decoder -/

/-- `decodeString` with `decodeHuffmanFast`. -/
def decodeStringFast (lim : IntLimits) (bytes : List UInt8) :
    Except StringError (List UInt8 × List UInt8) :=
  match bytes with
  | [] => .error (.length .incomplete)
  | first :: _ =>
      match decodeInt lim 7 bytes with
      | .error e => .error (.length e)
      | .ok (n, rest) =>
          if rest.length < n then .error .incomplete
          else
            let data := rest.take n
            if hFlag first then
              match decodeHuffmanFast data with
              | .ok v => .ok (v, rest.drop n)
              | .error e => .error (.huffman e)
            else .ok (data, rest.drop n)

theorem decodeStringFast_eq : decodeStringFast = decodeString := by
  funext lim bytes
  simp only [decodeStringFast, decodeString, decodeHuffmanFast_eq]
  rfl

/-- `hpackString` with `decodeStringFast`. -/
def hpackStringFast (encoded : Bytes) : Option (Bytes × Bytes) :=
  (decodeStringFast (hpackIntLimits 7 encoded) encoded).toOption

theorem hpackStringFast_eq : hpackStringFast = hpackString := by
  funext encoded
  simp only [hpackStringFast, hpackString, decodeStringFast_eq]

/-- `hpackLiteral` with `hpackStringFast`. -/
def hpackLiteralFast (context : HpackContext) (prefixBits : Nat) (encoded : Bytes) :
    Option ((Bytes × Bytes) × Bytes) := do
  let (index, rest) ← hpackInt prefixBits encoded
  let («name», afterName) ←
    if index == 0 then hpackStringFast rest
    else do
      let entry ← context.lookup index
      pure (entry.1, rest)
  let (value, afterValue) ← hpackStringFast afterName
  pure ((«name», value), afterValue)

theorem hpackLiteralFast_eq : hpackLiteralFast = hpackLiteral := by
  funext context prefixBits encoded
  simp only [hpackLiteralFast, hpackLiteral, hpackStringFast_eq]

/-- `hpackFields` with `hpackLiteralFast`. -/
def hpackFieldsFast : Nat → HpackContext → Bool → Bytes →
    Option (HpackContext × List HpackField)
  | _, context, _, [] => some (context, [])
  | 0, _, _, _ :: _ => none
  | fuel + 1, context, leading, encoded@(first :: _) => do
    if first.toNat ≥ 128 then
      let (index, rest) ← hpackInt 7 encoded
      let entry ← context.lookup index
      let (next, fields) ← hpackFieldsFast fuel context false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, false⟩ :: fields)
    else if first.toNat ≥ 64 then
      let (entry, rest) ← hpackLiteralFast context 6 encoded
      let (next, fields) ← hpackFieldsFast fuel (context.insert entry) false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, false⟩ :: fields)
    else if first.toNat ≥ 32 then
      if !leading then none else
        let (capacity, rest) ← hpackInt 5 encoded
        if capacity > context.maximum then none else
          hpackFieldsFast fuel
            { context with capacity := capacity, entries := hpackRetain capacity context.entries }
            true rest
    else
      let (entry, rest) ← hpackLiteralFast context 4 encoded
      let (next, fields) ← hpackFieldsFast fuel context false rest
      pure (next, ⟨⟨entry.1, entry.2⟩, bit first.toNat 4⟩ :: fields)

theorem hpackFieldsFast_eq (fuel : Nat) : hpackFieldsFast fuel = hpackFields fuel := by
  induction fuel with
  | zero =>
    funext context leading encoded
    cases encoded <;> rfl
  | succ fuel ih =>
    funext context leading encoded
    cases encoded with
    | nil => rfl
    | cons first rest => simp only [hpackFieldsFast, hpackFields, ih, hpackLiteralFast_eq]

/-- `hpackBlock` with `hpackFieldsFast`. -/
def hpackBlockFast (context : HpackContext) (block : Bytes) :
    Option (HpackContext × List HpackField) :=
  let reductionSatisfied :=
    match context.reducedMaximum with
    | none => true
    | some maximum => startsWithSizeUpdateAtMost block maximum
  if reductionSatisfied then
    hpackFieldsFast (block.length + 1) { context with reducedMaximum := none } true block
  else none

theorem hpackBlockFast_eq : hpackBlockFast = hpackBlock := by
  funext context block
  simp only [hpackBlockFast, hpackBlock, hpackFieldsFast_eq]
  rfl

/-- `hpackHistory` with `hpackBlockFast`. -/
def hpackHistoryFast (context : HpackContext) : List HpackEvent → Option HpackContext
  | [] => some context
  | .maxSize maximum :: rest =>
    if maximum ≥ 2 ^ 32 then none else
      hpackHistoryFast
        { context with
          maximum := maximum
          reducedMaximum :=
            if maximum < context.capacity then some (minOpt context.reducedMaximum maximum)
            else context.reducedMaximum }
        rest
  | .block block :: rest => do
    let (next, _) ← hpackBlockFast context block
    hpackHistoryFast next rest

theorem hpackHistoryFast_eq : ∀ (context : HpackContext) (history : List HpackEvent),
    hpackHistoryFast context history = hpackHistory context history
  | _, [] => rfl
  | context, .maxSize maximum :: rest => by
    simp only [hpackHistoryFast, hpackHistory, hpackHistoryFast_eq _ rest]
  | context, .block block :: rest => by
    simp only [hpackHistoryFast, hpackHistory, hpackHistoryFast_eq _ rest, hpackBlockFast_eq]

/-- `rfcHpackDecoder` with `hpackHistoryFast` and `hpackBlockFast`. -/
def fastHpackDecoder (history : List HpackEvent) (block : Bytes) : Bool :=
  match hpackHistoryFast {} history with
  | none => false
  | some context => (hpackBlockFast context block).isSome

theorem fastHpackDecoder_eq : fastHpackDecoder = rfcHpackDecoder := by
  funext history block
  simp only [fastHpackDecoder, rfcHpackDecoder, hpackHistoryFast_eq, hpackBlockFast_eq]
  rfl

end H2Trace
