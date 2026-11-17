import QpackProtoSpec

/-! Work of the executable QPACK wire decoder, measured in list-cell
visits and scalar operations. Fixed-width byte operations and arithmetic are
one scalar operation; this is not a claim about the bit complexity of Lean
`Nat` or about translated Rust instructions. The Huffman table is fixed by
RFC 7541 Appendix B. Its linear searches and every generated code bit are
charged, rather than treating a Huffman decode as one operation.
-/

namespace Qpack.Work

def prefixWork {α : Type} [BEq α] : List α → List α → Nat
  | [], _ => 1
  | _ :: _, [] => 1
  | a :: as, b :: bs => 1 + if a == b then prefixWork as bs else 0

theorem prefix_bound {α : Type} [BEq α] (a b : List α) : prefixWork a b ≤ a.length + 1 := by
  induction a generalizing b with
  | nil => simp [prefixWork]
  | cons a as ih =>
      cases b with
      | nil => simp [prefixWork]
      | cons b bs => simp only [prefixWork, List.length_cons]; split <;> have := ih bs <;> omega

/-- Table indexing visits at most `symbol+1` cells. Constructing, comparing
and dropping one code is charged by its actual code length. -/
def candidate (symbol : Nat) (bits : List Bool) : Nat :=
  symbol + 3 + match huffmanCode[symbol]? with
    | none => 0
    | some (code, width) =>
      20 * width + prefixWork (codeBits code width) bits + min width bits.length

theorem candidate_bound (symbol : Nat) (bits : List Bool) (valid : symbol < 256) :
    candidate symbol bits ≤ 1000 := by
  have table : ∀ entry ∈ huffmanCode, entry.2 ≤ 30 := by decide +kernel
  unfold candidate
  cases found : huffmanCode[symbol]? with
  | none => simp; omega
  | some entry =>
      have width := table entry (List.mem_of_getElem? found)
      have compared := prefix_bound (codeBits entry.1 entry.2) bits
      have dropped := Nat.min_le_left entry.2 bits.length
      have codeLength : (codeBits entry.1 entry.2).length = entry.2 := by simp [codeBits]
      rw [codeLength] at compared
      simp only
      omega

/-- The same early-stop branches as `matchSymbol`'s `findSome?`. The final
drop is included in the candidate charge even when no prefix matches. -/
def search : List Nat → List Bool → Nat
  | [], _ => 1
  | symbol :: rest, bits =>
      candidate symbol bits +
        match huffmanCode[symbol]? with
        | none => search rest bits
        | some (code, width) =>
            if (codeBits code width).isPrefixOf bits then 1 else search rest bits

theorem search_bound (symbols : List Nat) (bits : List Bool)
    (valid : ∀ symbol ∈ symbols, symbol < 256) :
    search symbols bits ≤ 1001 * symbols.length + 1 := by
  induction symbols with
  | nil => simp [search]
  | cons symbol rest ih =>
      have head := candidate_bound symbol bits (valid symbol (by simp))
      have tail := ih (fun symbol member => valid symbol (by simp [member]))
      simp only [search, List.length_cons]
      cases huffmanCode[symbol]? with
      | none => simp only []; omega
      | some entry => simp only []; split <;> omega

def symbols : Nat → List Bool → Nat
  | 0, _ => 1
  | fuel + 1, bits =>
      search (List.range 256) bits +
        match matchSymbol bits with
        | none => 1
        | some (_, rest) => 2 + symbols fuel rest

theorem symbols_bound (fuel : Nat) (bits : List Bool) :
    symbols fuel bits ≤ 256260 * fuel + 1 := by
  induction fuel generalizing bits with
  | zero => simp [symbols]
  | succ fuel ih =>
      have searchBound := search_bound (List.range 256) bits (by simp)
      simp only [List.length_range] at searchBound
      simp only [symbols]
      cases matched : matchSymbol bits with
      | none => simp only []; omega
      | some pair => have := ih pair.2; simp only []; omega

theorem decoded_symbols_length (fuel : Nat) (bits : List Bool) :
    (readSymbols fuel bits).length ≤ fuel := by
  induction fuel generalizing bits with
  | zero => simp [readSymbols]
  | succ fuel ih =>
      simp only [readSymbols]
      split
      · simp only [List.length_cons]; exact Nat.succ_le_succ (ih _)
      · simp

def encodeSymbols : Bytes → Nat
  | [] => 1
  | byte :: rest => byte.toNat + 3 + 20 * (symbolBits byte).length + encodeSymbols rest

theorem encodeSymbols_bound (input : Bytes) : encodeSymbols input ≤ 859 * input.length + 1 := by
  induction input with
  | nil => simp [encodeSymbols]
  | cons byte rest ih =>
      have byteBound := byte.toNat_lt
      have width := symbolBits_bound byte
      simp only [encodeSymbols, List.length_cons]
      omega

/-- Construct symbol bits once, measure/append padding, then group eight
bits at a time. Ten visits per bit pay for length, append, take, drop, fold
and grouping. EOS contributes fewer than eight bits. -/
def encode (input : Bytes) : Nat :=
  encodeSymbols input + 10 * (input.flatMap symbolBits).length + 100

theorem encode_bound (input : Bytes) : encode input ≤ 1159 * input.length + 101 := by
  have bits : (input.flatMap symbolBits).length ≤ 30 * input.length := by
    induction input with
    | nil => simp
    | cons byte rest ih =>
        have := symbolBits_bound byte
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  have := encodeSymbols_bound input
  unfold encode
  omega

def huffman (input : Bytes) : Nat :=
  let bits := bytesBits input
  let decoded := readSymbols bits.length bits
  20 * input.length + symbols bits.length bits + encode decoded + input.length + 1

/-- Includes malformed strings: the candidate is re-encoded and compared
with the original input on both success and failure. -/
theorem huffman_bound (input : Bytes) : huffman input ≤ 2060000 * input.length + 103 := by
  have bitLength : (bytesBits input).length = 8 * input.length := by
    simp [bytesBits, codeBits, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  have scan := symbols_bound (bytesBits input).length (bytesBits input)
  have decoded := decoded_symbols_length (bytesBits input).length (bytesBits input)
  have encoded := encode_bound (readSymbols (bytesBits input).length (bytesBits input))
  dsimp only [huffman]
  rw [bitLength] at scan decoded encoded ⊢
  omega

namespace Streaming

open Qpack.Streaming

def octets (lim : Limits) : Nat :=
  lim.maxOctets .capacity + lim.maxOctets .nameIndex + lim.maxOctets .duplicateIndex +
    lim.maxOctets .stringLength + lim.maxOctets .streamId + lim.maxOctets .increment +
    lim.maxOctets .requiredInsertCount + lim.maxOctets .deltaBase + lim.maxOctets .fieldIndex

theorem octets_use (lim : Limits) (use : IntUse) : lim.maxOctets use ≤ octets lim := by
  cases use <;> unfold octets <;> omega

/-- All scalar branches, including an empty Huffman string completed in
`numberDone`, fit the fixed charge. A completed nonempty string additionally
pays for reversing the buffer and its entire Huffman decode. -/
def step (state : State) (byte : UInt8) : Nat :=
  1000 + match state with
    | .integer _ _ shift _ _ => 2 * shift
    | .stringData coded 0 reversed _ =>
        reversed.length + 1 + if coded then huffman (List.reverse (byte :: reversed)) else 0
    | _ => 0

def perByte (lim : Limits) : Nat := 2060001 * lim.maxStringLength + 14 * octets lim + 1103

theorem step_bound (lim : Limits) (state : State) (byte : UInt8) (safe : Bounded lim state) :
    step state byte ≤ perByte lim := by
  cases state with
  | stringData coded remaining reversed next =>
      cases remaining with
      | zero =>
          have room : reversed.length + 1 ≤ lim.maxStringLength := safe.1.1
          have decoded := huffman_bound (List.reverse (byte :: reversed))
          simp only [List.length_reverse, List.length_cons] at decoded
          cases coded <;> simp only [step, Bool.false_eq_true, ↓reduceIte, perByte] <;> omega
      | succ remaining => simp only [step, perByte]; omega
  | integer use value shift count next =>
      have accumulator : value ≤ lim.maxValue use ∧ count ≤ lim.maxOctets use ∧ shift = 7 * count := safe.2.1
      have maximum := octets_use lim use
      simp only [step, perByte]
      omega
  | _ => simp only [step, perByte]; omega

def feed (lim : Limits) (state : State) : Bytes → Nat
  | [] => 1
  | byte :: rest =>
      if terminal state then 1 else step state byte + 1 + feed lim (stepByte lim state byte) rest

theorem feed_bound (lim : Limits) (state : State) (input : Bytes) (safe : Bounded lim state) :
    feed lim state input ≤ input.length * (perByte lim + 1) + 1 := by
  induction input generalizing state with
  | nil => simp [feed]
  | cons byte rest ih =>
      simp only [feed]
      split
      · omega
      · have next : Bounded lim (stepByte lim state byte) :=
          ⟨stepByte_memory lim state byte safe.1, stepByte_accumulator lim state byte safe.2.1,
            stepByte_numbers lim state byte safe.2.2⟩
        have tail := ih (stepByte lim state byte) next
        have head := step_bound lim state byte safe
        change step state byte + 1 + feed lim (stepByte lim state byte) rest ≤
          (rest.length + 1) * (perByte lim + 1) + 1
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- Exact evaluator output plus its work: the state transition is unchanged. -/
def Transition (lim : Limits) (before : State) (input : Bytes)
    (after : State) (suffix : Bytes) (work : Nat) : Prop :=
  Qpack.Streaming.feed lim before input = (after, suffix) ∧ work = feed lim before input

theorem transition_bound {lim : Limits} {before after : State} {input suffix : Bytes} {work : Nat}
    (transition : Transition lim before input after suffix work) (safe : Bounded lim before) :
    work ≤ input.length * (perByte lim + 1) + 1 := by
  rw [transition.2]
  exact feed_bound lim before input safe

def requiredFeed (lim : Limits) (state : State) : Bytes → Nat
  | [] => 2
  | byte :: rest =>
      if terminal state || (requiredCount state).isSome then 2
      else step state byte + 2 + requiredFeed lim (stepByte lim state byte) rest

theorem requiredFeed_bound (lim : Limits) (state : State) (input : Bytes) (safe : Bounded lim state) :
    requiredFeed lim state input ≤ input.length * (perByte lim + 2) + 2 := by
  induction input generalizing state with
  | nil => simp [requiredFeed]
  | cons byte rest ih =>
      simp only [requiredFeed]
      split
      · omega
      · have next : Bounded lim (stepByte lim state byte) :=
          ⟨stepByte_memory lim state byte safe.1, stepByte_accumulator lim state byte safe.2.1,
            stepByte_numbers lim state byte safe.2.2⟩
        have tail := ih (stepByte lim state byte) next
        have head := step_bound lim state byte safe
        change step state byte + 2 + requiredFeed lim (stepByte lim state byte) rest ≤
          (rest.length + 1) * (perByte lim + 2) + 2
        rw [Nat.add_mul, Nat.one_mul]
        omega

namespace Section

open Qpack.Streaming.Section

def inputSize : Action → Nat
  | .feed input | .requiredFeed input => input.length
  | .take | .endInput => 0

/-- Six source-list passes pay for take/drop, both length reads, and the
returned suffix append. The source is charged even when the result slot is
already full; a caller cannot turn chunking into a prefix reparse. -/
def call (lim : Limits) (state : Qpack.Streaming.Section) : Action → Nat
  | .feed input => 6 * input.length + 20 + feed lim state.parser (input.take state.remaining)
  | .requiredFeed input =>
      6 * input.length + 20 + requiredFeed lim state.parser (input.take state.remaining)
  | .take | .endInput => 20

theorem call_bound {lim : Limits} {extent : Nat} (state : Qpack.Streaming.Section)
    (safe : Safe lim extent state) (action : Action) :
    call lim state action ≤ inputSize action * (perByte lim + 8) + 22 := by
  cases action with
  | feed input =>
      have work := feed_bound lim state.parser (input.take state.remaining) safe.2
      have taken : (input.take state.remaining).length ≤ input.length := by
        simp only [List.length_take]
        exact Nat.min_le_right _ _
      have monotone := Nat.mul_le_mul_right (perByte lim + 1) taken
      have workBound := Nat.le_trans work (Nat.add_le_add_right monotone 1)
      rw [Nat.mul_add] at workBound
      simp only [Nat.mul_one] at workBound
      simp only [call, inputSize]
      rw [Nat.mul_add input.length (perByte lim) 8]
      omega
  | requiredFeed input =>
      have work := requiredFeed_bound lim state.parser (input.take state.remaining) safe.2
      have taken : (input.take state.remaining).length ≤ input.length := by
        simp only [List.length_take]
        exact Nat.min_le_right _ _
      have monotone := Nat.mul_le_mul_right (perByte lim + 2) taken
      have workBound := Nat.le_trans work (Nat.add_le_add_right monotone 2)
      rw [Nat.mul_add] at workBound
      simp only [call, inputSize]
      rw [Nat.mul_add input.length (perByte lim) 8]
      omega
  | take => simp [call, inputSize]
  | endInput => simp [call, inputSize]

def run (lim : Limits) (state : Qpack.Streaming.Section) : List Action → Nat
  | [] => 0
  | action :: rest =>
      call lim state action + run lim (Qpack.Streaming.Section.call lim state action).2 rest

theorem run_bound {lim : Limits} {extent : Nat} (state : Qpack.Streaming.Section)
    (safe : Safe lim extent state) (actions : List Action) :
    run lim state actions ≤ (actions.map inputSize).sum * (perByte lim + 8) + actions.length * 22 := by
  induction actions generalizing state with
  | nil => simp [run]
  | cons action rest ih =>
      have head := call_bound state safe action
      have tail := ih _ (call_safe safe action)
      simp only [run, List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.add_mul rest.length 1 22]
      omega

/-- Arbitrary input, take, pause and end schedules remain input-linear.
The existing `call_safe` theorem discharges the invariant at every step. -/
theorem every_schedule (lim : Limits) (extent : Nat) (actions : List Action) :
    run lim (start extent) actions ≤
      (actions.map inputSize).sum * (perByte lim + 8) + actions.length * 22 :=
  run_bound _ (start_safe lim extent) actions

def Transition (lim : Limits) (before : Qpack.Streaming.Section) (action : Action)
    (output : Observation) (after : Qpack.Streaming.Section) (work : Nat) : Prop :=
  Qpack.Streaming.Section.call lim before action = (output, after) ∧ work = call lim before action

theorem transition_bound {lim : Limits} {extent : Nat} {before after : Qpack.Streaming.Section}
    {action : Action} {output : Observation} {work : Nat}
    (transition : Transition lim before action output after work) (safe : Safe lim extent before) :
    work ≤ inputSize action * (perByte lim + 8) + 22 := by
  rw [transition.2]
  exact call_bound before safe action

end Section

end Streaming
end Qpack.Work
