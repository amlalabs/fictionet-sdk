import QpackProtoSpec

set_option autoImplicit false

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
      have codeLength : (codeBits entry.1 entry.2).length = entry.2 :=
        Fictionet.Spec.Huffman.length_bitsOf _ _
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
  | zero => simp [readSymbols, Fictionet.Spec.Huffman.readOctets]
  | succ fuel ih =>
      simp only [readSymbols, Fictionet.Spec.Huffman.readOctets]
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
  have bitLength : (bytesBits input).length = 8 * input.length :=
    Fictionet.Spec.Huffman.length_octetsBits input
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

/-- The stronger form charges consumed octets, rather than a suffix that
the source still owns. It composes across representation boundaries. -/
theorem feed_consumed (lim : Limits) (state : State) (input : Bytes) (safe : Bounded lim state) :
    feed lim state input ≤
      (input.length - (Qpack.Streaming.feed lim state input).2.length) * (perByte lim + 1) + 1 := by
  induction input generalizing state with
  | nil => simp [feed, Qpack.Streaming.feed]
  | cons byte rest ih =>
      simp only [feed, Qpack.Streaming.feed]
      split
      · simp
      · have next : Bounded lim (stepByte lim state byte) :=
          ⟨stepByte_memory lim state byte safe.1, stepByte_accumulator lim state byte safe.2.1,
            stepByte_numbers lim state byte safe.2.2⟩
        have tail := ih (stepByte lim state byte) next
        have head := step_bound lim state byte safe
        have suffix := Qpack.Streaming.feed_length lim (stepByte lim state byte) rest
        have count : (byte :: rest).length -
            (Qpack.Streaming.feed lim (stepByte lim state byte) rest).2.length =
            (rest.length - (Qpack.Streaming.feed lim (stepByte lim state byte) rest).2.length) + 1 := by
          simp only [List.length_cons]; omega
        rw [count, Nat.add_mul, Nat.one_mul]
        omega

def extent (lim : Limits) (required : Bool) (state : State) : Nat → Bytes → Nat
  | 0, _ => 2
  | _ + 1, [] => 2
  | remaining + 1, byte :: rest =>
      if terminal state || (required && (requiredCount state).isSome) then 2
      else step state byte + 4 + extent lim required (stepByte lim state byte) remaining rest

theorem extent_count (lim : Limits) (required : Bool) (state : State) (remaining : Nat) (input : Bytes) :
    (feedExtent lim required state remaining input).2.2 ≤ remaining := by
  induction remaining generalizing state input with
  | zero => simp [feedExtent]
  | succ remaining ih =>
      cases input with
      | nil => simp [feedExtent]
      | cons byte rest =>
          simp only [feedExtent]
          split
          · change 0 ≤ remaining + 1; omega
          · change (feedExtent lim required (stepByte lim state byte) remaining rest).2.2 + 1 ≤ remaining + 1
            exact Nat.succ_le_succ (ih (stepByte lim state byte) rest)

theorem extent_bound (lim : Limits) (required : Bool) (state : State) (remaining : Nat) (input : Bytes)
    (safe : Bounded lim state) :
    extent lim required state remaining input ≤
      (feedExtent lim required state remaining input).2.2 * (perByte lim + 4) + 2 := by
  induction remaining generalizing state input with
  | zero => simp [extent, feedExtent]
  | succ remaining ih =>
      cases input with
      | nil => simp [extent, feedExtent]
      | cons byte rest =>
          simp only [extent, feedExtent]
          split
          · omega
          · have next : Bounded lim (stepByte lim state byte) :=
              ⟨stepByte_memory lim state byte safe.1, stepByte_accumulator lim state byte safe.2.1,
                stepByte_numbers lim state byte safe.2.2⟩
            have tail := ih (stepByte lim state byte) rest next
            have head := step_bound lim state byte safe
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

theorem read_suffix {lim : Limits} {mode : Mode} {input suffix : Bytes} {value : Output}
    (parsed : read lim mode input = .ok (value, suffix)) :
    (Qpack.Streaming.feed lim (.head mode) input).2 = suffix := by
  cases completed : finish (Qpack.Streaming.feed lim (.head mode) input).1 with
  | error error => simp [Qpack.Streaming.read, observe, completed] at parsed
  | ok output =>
      have equal : (output, (Qpack.Streaming.feed lim (.head mode) input).2) = (value, suffix) := by
        simpa only [Qpack.Streaming.read, observe, completed, Except.ok.injEq] using parsed
      exact congrArg Prod.snd equal

theorem read_suffix_length {lim : Limits} {mode : Mode} {input suffix : Bytes} {value : Output}
    (parsed : read lim mode input = .ok (value, suffix)) : suffix.length ≤ input.length := by
  have bounded := Qpack.Streaming.feed_length lim (.head mode) input
  rw [read_suffix parsed] at bounded
  exact bounded

theorem read_progress {lim : Limits} {mode : Mode} {byte : UInt8} {rest suffix : Bytes} {value : Output}
    (parsed : read lim mode (byte :: rest) = .ok (value, suffix)) : suffix.length < (byte :: rest).length := by
  have source := read_suffix parsed
  simp only [Qpack.Streaming.feed, terminal, Bool.false_eq_true, ↓reduceIte] at source
  have bounded := Qpack.Streaming.feed_length lim (stepByte lim (.head mode) byte) rest
  rw [source] at bounded
  simp only [List.length_cons]
  omega

def representations (lim : Limits) : Nat → Bytes → Nat
  | _, [] => 1
  | 0, _ :: _ => 1
  | fuel + 1, byte :: rest =>
      20 + feed lim (.head .representation) (byte :: rest) +
        match read lim .representation (byte :: rest) with
        | .ok (.representation _, suffix) => representations lim fuel suffix
        | _ => 0

/-- The whole-input driver charges the prefix actually consumed by each
representation. Successive suffixes telescope; caller fuel adds no work. -/
theorem representations_bound (lim : Limits) (fuel : Nat) (input : Bytes) :
    representations lim fuel input ≤ input.length * (perByte lim + 22) + 1 := by
  induction fuel generalizing input with
  | zero => cases input <;> simp [representations]
  | succ fuel ih =>
      cases input with
      | nil => simp [representations]
      | cons byte rest =>
          have start : Bounded lim (.head .representation) := ⟨trivial, trivial, trivial⟩
          simp only [representations]
          split
          · rename_i value suffix parsed
            have progress := read_progress parsed
            have source := read_suffix parsed
            have head := feed_consumed lim (.head .representation) (byte :: rest) start
            rw [source] at head
            have tail := ih suffix
            have scaled : (byte :: rest).length * (perByte lim + 22) =
                ((byte :: rest).length - suffix.length) * (perByte lim + 1) +
                  suffix.length * (perByte lim + 22) + 21 * ((byte :: rest).length - suffix.length) := by
              calc
                _ = (((byte :: rest).length - suffix.length) + suffix.length) * (perByte lim + 22) :=
                  congrArg (fun n => n * (perByte lim + 22)) (by omega)
                _ = _ := by
                  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
                  omega
            rw [scaled]
            omega
          · have head := feed_bound lim (.head .representation) (byte :: rest) start
            simp only [List.length_cons]
            simp only [List.length_cons] at head
            rw [Nat.mul_add] at head ⊢
            omega

def sectionWork (lim : Limits) (input : Bytes) : Nat :=
  20 + feed lim (.head .prefix) input +
    match read lim .prefix input with
    | .ok (.prefix _, suffix) => suffix.length + representations lim suffix.length suffix
    | _ => 0

theorem section_bound (lim : Limits) (input : Bytes) :
    sectionWork lim input ≤ input.length * (perByte lim + 23) + 22 := by
  have start : Bounded lim (.head .prefix) := ⟨trivial, trivial, trivial⟩
  simp only [sectionWork]
  split
  · rename_i header suffix parsed
    have source := read_suffix parsed
    have length := read_suffix_length parsed
    have head := feed_consumed lim (.head .prefix) input start
    rw [source] at head
    have tail := representations_bound lim suffix.length suffix
    change 20 + feed lim (.head .prefix) input +
      (suffix.length + representations lim suffix.length suffix) ≤ input.length * (perByte lim + 23) + 22
    rw [← Nat.add_assoc]
    have scaled : input.length * (perByte lim + 23) =
        (input.length - suffix.length) * (perByte lim + 1) +
          suffix.length * (perByte lim + 22) + suffix.length + 22 * (input.length - suffix.length) := by
      calc
        _ = ((input.length - suffix.length) + suffix.length) * (perByte lim + 23) :=
          congrArg (fun n => n * (perByte lim + 23)) (by omega)
        _ = _ := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
          omega
    rw [scaled]
    omega
  · have head := feed_bound lim (.head .prefix) input start
    rw [Nat.mul_add] at head ⊢
    omega

def SectionTransition (lim : Limits) (input : Bytes)
    (output : Except Fail (Interface.Prefix × List Rep)) (work : Nat) : Prop :=
  Qpack.Streaming.readSection lim input = output ∧ work = sectionWork lim input

theorem section_transition_bound {lim : Limits} {input : Bytes}
    {output : Except Fail (Interface.Prefix × List Rep)} {work : Nat}
    (transition : SectionTransition lim input output work) :
    work ≤ input.length * (perByte lim + 23) + 22 := by
  rw [transition.2]
  exact section_bound lim input

namespace Section

open Qpack.Streaming.Section

/-- Only consumed octets are charged. Extent-limited reading shares the
untouched source suffix, even across repeated result transfers. -/
def consumed (lim : Limits) (state : Qpack.Streaming.Section) : Action → Nat
  | .feed input => (feedExtent lim false state.parser state.remaining input).2.2
  | .requiredFeed input => (feedExtent lim true state.parser state.remaining input).2.2
  | .take | .endInput => 0

def call (lim : Limits) (state : Qpack.Streaming.Section) : Action → Nat
  | .feed input => 20 + extent lim false state.parser state.remaining input
  | .requiredFeed input => 20 + extent lim true state.parser state.remaining input
  | .take | .endInput => 20

theorem call_extent (lim : Limits) (state : Qpack.Streaming.Section) (action : Action) :
    (Qpack.Streaming.Section.call lim state action).2.remaining + consumed lim state action = state.remaining := by
  cases action with
  | feed input =>
      have := extent_count lim false state.parser state.remaining input
      simp only [Qpack.Streaming.Section.call, Qpack.Streaming.Section.feed, consumed]
      omega
  | requiredFeed input =>
      have := extent_count lim true state.parser state.remaining input
      simp only [Qpack.Streaming.Section.call, Qpack.Streaming.Section.feedRequired, consumed]
      omega
  | take =>
      simp only [Qpack.Streaming.Section.call, consumed, Nat.add_zero]
      unfold Qpack.Streaming.Section.take
      split <;> rfl
  | endInput => rfl

theorem call_bound {lim : Limits} {sectionExtent : Nat} (state : Qpack.Streaming.Section)
    (safe : Safe lim sectionExtent state) (action : Action) :
    call lim state action ≤ consumed lim state action * (perByte lim + 4) + 22 := by
  cases action with
  | feed input =>
      have work := extent_bound lim false state.parser state.remaining input safe.2
      simp only [call, consumed]
      omega
  | requiredFeed input =>
      have work := extent_bound lim true state.parser state.remaining input safe.2
      simp only [call, consumed]
      omega
  | take => simp [call, consumed]
  | endInput => simp [call, consumed]

def run (lim : Limits) (state : Qpack.Streaming.Section) : List Action → Nat
  | [] => 0
  | action :: rest =>
      call lim state action + run lim (Qpack.Streaming.Section.call lim state action).2 rest

def spent (lim : Limits) (state : Qpack.Streaming.Section) : List Action → Nat
  | [] => 0
  | action :: rest =>
      consumed lim state action + spent lim (Qpack.Streaming.Section.call lim state action).2 rest

theorem spent_conserves (lim : Limits) (state : Qpack.Streaming.Section) (actions : List Action) :
    (Qpack.Streaming.Section.run lim state actions).remaining + spent lim state actions = state.remaining := by
  induction actions generalizing state with
  | nil => simp [Qpack.Streaming.Section.run, spent]
  | cons action rest ih =>
      have head := call_extent lim state action
      have tail := ih (Qpack.Streaming.Section.call lim state action).2
      simp only [Qpack.Streaming.Section.run, spent]
      omega

theorem run_bound {lim : Limits} {sectionExtent : Nat} (state : Qpack.Streaming.Section)
    (safe : Safe lim sectionExtent state) (actions : List Action) :
    run lim state actions ≤ spent lim state actions * (perByte lim + 4) + actions.length * 22 := by
  induction actions generalizing state with
  | nil => simp [run]
  | cons action rest ih =>
      have head := call_bound state safe action
      have tail := ih _ (call_safe safe action)
      simp only [run, spent, List.length_cons]
      rw [Nat.add_mul, Nat.add_mul rest.length 1 22]
      omega

/-- Arbitrary schedules cost at most a constant times the section's extent
plus a constant per call. Re-presenting a retained suffix earns no new input
credit; `spent_conserves` telescopes consumption through result transfers. -/
theorem every_schedule (lim : Limits) (extent : Nat) (actions : List Action) :
    run lim (start extent) actions ≤ extent * (perByte lim + 4) + actions.length * 22 := by
  have work := run_bound _ (start_safe lim extent) actions
  have conservation := spent_conserves lim (start extent) actions
  have bounded : spent lim (start extent) actions ≤ extent := by
    change (Qpack.Streaming.Section.run lim (start extent) actions).remaining +
      spent lim (start extent) actions = extent at conservation
    omega
  have monotone := Nat.mul_le_mul_right (perByte lim + 4) bounded
  omega

def Transition (lim : Limits) (before : Qpack.Streaming.Section) (action : Action)
    (output : Observation) (after : Qpack.Streaming.Section) (work : Nat) : Prop :=
  Qpack.Streaming.Section.call lim before action = (output, after) ∧ work = call lim before action

theorem transition_bound {lim : Limits} {sectionExtent : Nat} {before after : Qpack.Streaming.Section}
    {action : Action} {output : Observation} {work : Nat}
    (transition : Transition lim before action output after work) (safe : Safe lim sectionExtent before) :
    work ≤ consumed lim before action * (perByte lim + 4) + 22 := by
  rw [transition.2]
  exact call_bound before safe action

end Section

end Streaming
end Qpack.Work

#print axioms Qpack.Streaming.feedExtent_meaning
#print axioms Qpack.Streaming.Section.feed_eq_reference
#print axioms Qpack.Streaming.Section.feedRequired_eq_reference
#print axioms Qpack.Work.Streaming.feed_consumed
#print axioms Qpack.Work.Streaming.section_transition_bound
#print axioms Qpack.Work.Streaming.Section.run_bound
#print axioms Qpack.Work.Streaming.Section.spent_conserves
