module

public import SerialArithmetic

@[expose] public section

/-!
# The serial arithmetic obligations can all hold at once

This file is a plain Lean model, not the Rust. It imports only the spec.

* `machineOps` is a masked machine for any width. It computes residues with
  `&&&` and the half cycle with `>>>`, and it decodes QUIC packet numbers with
  its own nearest-candidate search instead of the Appendix A.3 sample.
  `machineImplementation` proves that it satisfies every field of
  `Implementation bits wordBits` for every `0 < bits ≤ wordBits`, over every
  input the fields quantify over, invalid representations included.
* `Sender` and `Receiver` model one QUIC packet number space. They meet the
  boundary predicates the spec leaves to engines: `FreshSend`,
  `EncodingAllowed`, `ExhaustionAllowed` and `ReceiveAllowed`. Their state is
  constant size: the receiver keeps only the largest authenticated number, so
  nothing a peer sends grows it.
* The runs at the end show each obligation doing real work: wraps, ordering
  across the wrap, the antipode, window membership, decoding, fresh sends,
  the busy refusal, exhaustion, processing and duplicate suppression.
-/

namespace SerialArithmetic.Satisfiable

open SerialArithmetic SerialArithmetic.Quic

/-! ## A masked serial machine -/

/-- A positive width and a value inside its representation space. -/
def inSpace (bits value : Nat) : Bool := decide (0 < bits) && decide (value < 2 ^ bits)

/-- The low `bits` bits, taken with a mask. -/
def lowBits (bits value : Nat) : Nat := value &&& (2 ^ bits - 1)

/-- Half the cycle, taken with a shift. -/
def halfCycle (bits : Nat) : Nat := 2 ^ bits >>> 1

def machineWrapAdd (bits value increment : Nat) : Option Nat :=
  if inSpace bits value then some (lowBits bits (value + increment)) else none

def machineAdd (bits value increment : Nat) : Option Nat :=
  if increment < halfCycle bits then machineWrapAdd bits value increment else none

def machineDistance (bits first last : Nat) : Option Nat :=
  if inSpace bits first && inSpace bits last then
    some (lowBits bits (last + (2 ^ bits - first)))
  else none

/-- Ordering from the forward distance: zero is equal, less than half a cycle
is less, more than half is greater, exactly half is undefined. -/
def machineCompare (bits first last : Nat) : Option Comparison :=
  match machineDistance bits first last with
  | none => none
  | some d =>
      if d = 0 then some .equal
      else if d < halfCycle bits then some .less
      else if halfCycle bits < d then some .greater
      else some .undefined

def machineSigned (bits first last : Nat) : Option Int :=
  match machineDistance bits first last with
  | none => none
  | some d =>
      if d < halfCycle bits then some (Int.ofNat d)
      else if halfCycle bits < d then some (Int.ofNat d - Int.ofNat (2 ^ bits))
      else none

def machineInWindow (bits start length value : Nat) : Bool :=
  match machineDistance bits start value with
  | none => false
  | some d => decide (length ≤ 2 ^ bits) && decide (d < length)

def machineTruncate (number octets : Nat) : Option Nat :=
  if number < quicLimit ∧ FieldLength octets then
    some (number &&& (2 ^ (8 * octets) - 1))
  else none

/-- The in-range value with the received low bits that is closest to `next`.
It looks at the three candidates around `next` and never reduces modulo the
packet limit. Unlike the Appendix A.3 sample, it never rejects a valid input. -/
def nearest (next win truncated : Nat) : Nat :=
  pick next win (next / win * win + truncated)
where
  /-- The closest in-range value among `candidate - win`, `candidate` and
  `candidate + win`. -/
  pick (next win candidate : Nat) : Nat :=
    let base := if candidate < quicLimit then candidate else candidate - win
    let up :=
      if candidate + win < quicLimit ∧
          separation (candidate + win) next ≤ separation base next then candidate + win
      else base
    if win ≤ candidate ∧ separation (candidate - win) next < separation up next then
      candidate - win
    else up

def machineDecode (largest : Option Nat) (octets truncated : Nat) : Option Nat :=
  if LargestValid largest ∧ FieldLength octets ∧ truncated < window octets then
    some (nearest (expected largest) (window octets) truncated)
  else none

/-- Every call returns; none fails. -/
def machineOps (bits wordBits : Nat) : Operations wordBits where
  wrapAdd value increment := .returned (machineWrapAdd bits value.val increment.val)
  add value increment := .returned (machineAdd bits value.val increment.val)
  distance first last := .returned (machineDistance bits first.val last.val)
  compare first last := .returned (machineCompare bits first.val last.val)
  signedDistance first last := .returned (machineSigned bits first.val last.val)
  inWindow start length value :=
    .returned (machineInWindow bits start.val length.val value.val)
  quicTruncate number octets := .returned (machineTruncate number.val octets.val)
  quicDecode largest octets truncated :=
    .returned (machineDecode (largest.map Fin.val) octets.val truncated.val)

/-! ## The machine meets the arithmetic obligations -/

theorem lowBits_eq (bits value : Nat) : lowBits bits value = value % modulus bits :=
  Nat.and_two_pow_sub_one_eq_mod value bits

theorem halfCycle_eq (bits : Nat) : halfCycle bits = half bits := by
  simp only [halfCycle, half, modulus, Nat.shiftRight_eq_div_pow, Nat.pow_one]

theorem inSpace_iff (bits value : Nat) : inSpace bits value = true ↔ Valid bits value := by
  simp only [inSpace, Valid, modulus, Bool.and_eq_true, decide_eq_true_eq]

theorem two_half (bits : Nat) (h : 0 < bits) : 2 * half bits = modulus bits := by
  obtain ⟨k, rfl⟩ : ∃ k, bits = k + 1 := ⟨bits - 1, by omega⟩
  unfold half modulus
  rw [Nat.pow_succ]
  omega

/-- The forward offset of two valid values, without a modulo. -/
theorem offset_cases (m a b : Nat) (ha : a < m) (hb : b < m) :
    (b + (m - a)) % m = if a ≤ b then b - a else b + m - a := by
  split
  · rw [show b + (m - a) = (b - a) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show b + (m - a) = b + m - a by omega]
    exact Nat.mod_eq_of_lt (by omega)

theorem machineWrapAdd_eq (bits value increment : Nat) :
    machineWrapAdd bits value increment = wrapAdd bits value increment := by
  unfold machineWrapAdd wrapAdd
  by_cases h : Valid bits value
  · rw [ite_eq_left ((inSpace_iff _ _).2 h), ite_eq_left h, lowBits_eq]
  · rw [ite_eq_right (fun e => h ((inSpace_iff _ _).1 e)), ite_eq_right h]

theorem machineAdd_eq (bits value increment : Nat) :
    machineAdd bits value increment = add bits value increment := by
  simp only [machineAdd, add, halfCycle_eq, machineWrapAdd_eq]

theorem machineDistance_eq (bits first last : Nat) :
    machineDistance bits first last = distance bits first last := by
  unfold machineDistance distance
  by_cases h : Valid bits first ∧ Valid bits last
  · have hf := (inSpace_iff bits first).2 h.1
    have hl := (inSpace_iff bits last).2 h.2
    have hlt : first < modulus bits := h.1.2
    rw [ite_eq_left (by simp only [hf, hl, Bool.and_self]), ite_eq_left h, lowBits_eq,
      show last + (2 ^ bits - first) = last + modulus bits - first by
        unfold modulus at hlt ⊢; omega]
  · rw [ite_eq_right h, ite_eq_right]
    intro e
    simp only [Bool.and_eq_true, inSpace_iff] at e
    exact h e

/-- The masked comparison is the spec's own classification on every input. -/
theorem machineCompare_eq (bits first last : Nat) :
    machineCompare bits first last = classify bits first last := by
  unfold machineCompare
  rw [machineDistance_eq]
  unfold distance classify
  by_cases h : Valid bits first ∧ Valid bits last
  · rw [ite_eq_left h, ite_eq_left h]
    dsimp only
    obtain ⟨⟨hpos, ha⟩, ⟨_, hb⟩⟩ := h
    have hh := two_half bits hpos
    rw [show last + modulus bits - first = last + (modulus bits - first) by omega,
      offset_cases _ _ _ ha hb, halfCycle_eq]
    repeat' split
    all_goals first | rfl | omega
  · rw [ite_eq_right h, ite_eq_right h]

theorem machineSigned_eq (bits first last : Nat) :
    machineSigned bits first last = signedDistance bits first last := by
  unfold machineSigned signedDistance
  rw [machineDistance_eq, halfCycle_eq]
  cases distance bits first last <;> rfl

theorem machineInWindow_eq (bits start length value : Nat) :
    machineInWindow bits start length value = inWindow bits start length value := by
  unfold machineInWindow inWindow
  rw [machineDistance_eq]
  cases distance bits start value with
  | none => rfl
  | some d =>
      by_cases hl : length ≤ 2 ^ bits <;> by_cases hd : d < length <;>
        simp [hl, hd, modulus]

theorem machineTruncate_eq (number octets : Nat) :
    machineTruncate number octets = Quic.truncate number octets := by
  simp only [machineTruncate, Quic.truncate, window, Nat.and_two_pow_sub_one_eq_mod]

/-- The three-candidate choice, for any spacing: when `candidate` is within one
spacing of `next` and every value with the same residue is `candidate` or at
least one spacing away from it, the choice is in range, keeps the residue, and
is at least as close to `next` as every in-range value with that residue. -/
theorem pick_spec (next win candidate truncated : Nat)
    (low : next < candidate + win) (high : candidate < next + win)
    (hnext : next ≤ quicLimit) (hwin : win ≤ quicLimit)
    (residues : candidate % win = truncated ∧ (candidate + win) % win = truncated ∧
      (win ≤ candidate → (candidate - win) % win = truncated))
    (spacing : ∀ other, other % win = truncated →
      other + win ≤ candidate ∨ other = candidate ∨ candidate + win ≤ other) :
    nearest.pick next win candidate < quicLimit ∧
    nearest.pick next win candidate % win = truncated ∧
    ∀ other, other < quicLimit → other % win = truncated →
      separation (nearest.pick next win candidate) next ≤ separation other next := by
  obtain ⟨r0, r1, r2⟩ := residues
  unfold nearest.pick
  dsimp only
  by_cases h1 : candidate < quicLimit
  · simp only [ite_eq_left h1]
    by_cases h2 : candidate + win < quicLimit ∧
        separation (candidate + win) next ≤ separation candidate next
    · simp only [ite_eq_left h2]
      by_cases h3 : win ≤ candidate ∧
          separation (candidate - win) next < separation (candidate + win) next
      · simp only [ite_eq_left h3]
        refine ⟨by omega, r2 h3.1, fun other ho hm => ?_⟩
        rcases spacing other hm with s | s | s <;> unfold separation at * <;> omega
      · simp only [ite_eq_right h3]
        refine ⟨h2.1, r1, fun other ho hm => ?_⟩
        rcases spacing other hm with s | s | s <;> unfold separation at * <;> omega
    · simp only [ite_eq_right h2]
      by_cases h3 : win ≤ candidate ∧
          separation (candidate - win) next < separation candidate next
      · simp only [ite_eq_left h3]
        refine ⟨by omega, r2 h3.1, fun other ho hm => ?_⟩
        rcases spacing other hm with s | s | s <;> unfold separation at * <;> omega
      · simp only [ite_eq_right h3]
        refine ⟨h1, r0, fun other ho hm => ?_⟩
        rcases spacing other hm with s | s | s <;> unfold separation at * <;> omega
  · simp only [ite_eq_right h1]
    by_cases h2 : candidate + win < quicLimit ∧
        separation (candidate + win) next ≤ separation (candidate - win) next
    · exact absurd h2.1 (by omega)
    · simp only [ite_eq_right h2]
      have hw : win ≤ candidate := by omega
      simp only [Nat.lt_irrefl, and_false, ↓reduceIte]
      refine ⟨by omega, r2 hw, fun other ho hm => ?_⟩
      rcases spacing other hm with s | s | s <;> unfold separation at * <;> omega

/-- The nearest-candidate search returns a legal packet number with the
received low bits, at least as close to `next` as any other such number. -/
theorem nearest_spec (next octets truncated : Nat) (hlen : FieldLength octets)
    (htruncated : truncated < window octets) (hnext : next ≤ quicLimit) :
    nearest next (window octets) truncated < quicLimit ∧
    nearest next (window octets) truncated % window octets = truncated ∧
    ∀ other, other < quicLimit → other % window octets = truncated →
      separation (nearest next (window octets) truncated) next ≤ separation other next := by
  have lengths : octets = 1 ∨ octets = 2 ∨ octets = 3 ∨ octets = 4 := by
    unfold FieldLength at hlen
    omega
  unfold nearest
  rcases lengths with rfl | rfl | rfl | rfl
  all_goals
    simp only [window, Nat.reduceMul, Nat.reducePow] at htruncated ⊢
    exact pick_spec _ _ _ _ (by omega) (by omega) hnext (by decide)
      ⟨by omega, by omega, fun _ => by omega⟩ (fun other hm => by omega)

/-- The machine decoder meets the relational decoding contract on every input. -/
theorem machineDecodingAllowed (largest : Option Nat) (octets truncated : Nat) :
    DecodingAllowed largest octets truncated (machineDecode largest octets truncated) := by
  unfold DecodingAllowed machineDecode
  by_cases h : LargestValid largest ∧ FieldLength octets ∧ truncated < window octets
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨history, length, field⟩ := h
    have nextBound : expected largest ≤ quicLimit := by
      cases largest with
      | none => simp [expected]
      | some n =>
          unfold LargestValid at history
          simp only [expected]
          omega
    obtain ⟨bound, residue, closest⟩ := nearest_spec _ _ _ length field nextBound
    exact ⟨history, length, field, bound, residue, closest⟩
  · rw [ite_eq_right h, ite_eq_right h]

/-- Every field of the spec's obligation structure, for every positive width
that fits the machine word. -/
theorem machineImplementation (bits wordBits : Nat) (hpos : 0 < bits)
    (hfit : bits ≤ wordBits) :
    Implementation bits wordBits (machineOps bits wordBits) where
  positiveWidth := hpos
  widthFits := hfit
  modularAddition value increment := by
    simp only [machineOps, machineWrapAdd_eq]
  serialAddition value increment := by
    simp only [machineOps, machineAdd_eq]
  forwardDistance first last := by
    simp only [machineOps, machineDistance_eq]
  comparison first last :=
    ⟨_, rfl, by rw [machineCompare_eq]; exact canonicalAllowed _ _ _⟩
  signedDisplacement first last := by
    simp only [machineOps, machineSigned_eq]
  windowMembership start length value := by
    simp only [machineOps, machineInWindow_eq]
  packetTruncation number octets := by
    simp only [machineOps, machineTruncate_eq]
  packetDecoding largest octets truncated := by
    refine ⟨_, rfl, ?_⟩
    cases largest <;> exact machineDecodingAllowed _ _ _

/-- The supported machine widths of the importing protocols. -/
theorem machineImplementations :
    Implementation dnsBits 32 (machineOps dnsBits 32) ∧
    Implementation tcpBits 32 (machineOps tcpBits 32) ∧
    Implementation mptcpBits 64 (machineOps mptcpBits 64) :=
  ⟨machineImplementation _ _ (by decide) (by decide),
    machineImplementation _ _ (by decide) (by decide),
    machineImplementation _ _ (by decide) (by decide)⟩

/-! ## One QUIC packet number space -/

/-- The sending side of one packet number space. -/
structure Sender where
  previous : Option Nat
  largestAcked : Option Nat
  closed : Bool
  deriving DecidableEq, Repr

def Sender.initial : Sender := ⟨none, none, false⟩

inductive Output where
  | packet (number octets : Nat)
  | busy
  | silent
  | statelessReset
  deriving DecidableEq, Repr

def Output.isPacket : Output → Bool
  | .packet _ _ => true
  | _ => false

def Output.isReset : Output → Bool
  | .statelessReset => true
  | _ => false

/-- The shortest field length whose low bits cover more than `x`. -/
def fieldFor (x : Nat) : Option Nat :=
  if x < 2 ^ 8 then some 1
  else if x < 2 ^ 16 then some 2
  else if x < 2 ^ 24 then some 3
  else if x < 2 ^ 32 then some 4
  else none

/-- Section 17.1: the full number before any acknowledgment, more than twice
the unacknowledged gap afterwards. -/
def chooseLength (largestAcked : Option Nat) (number : Nat) : Option Nat :=
  if number < quicLimit then
    match largestAcked with
    | none => fieldFor number
    | some acked => if acked < number then fieldFor (2 * (number - acked)) else none
  else none

/-- Send the next fresh packet. At the terminal counter the sender closes
without a packet. When no field length can encode the number, the call is
refused as busy: the caller waits for acknowledgments. -/
def Sender.send (s : Sender) : Sender × Output :=
  if s.closed then (s, .silent)
  else if quicLimit - 1 ≤ expected s.previous then ({ s with closed := true }, .silent)
  else
    match chooseLength s.largestAcked (expected s.previous) with
    | some octets =>
        ({ s with previous := some (expected s.previous) },
          .packet (expected s.previous) octets)
    | none => (s, .busy)

/-- A packet arrived in this space. A closed sender answers with a Stateless
Reset; an open one acknowledges with a fresh packet. -/
def Sender.onInput (s : Sender) : Sender × Output :=
  if s.closed then (s, .statelessReset) else s.send

/-- Whether `number` is above the largest acknowledged number. -/
def Sender.ackAbove (s : Sender) (number : Nat) : Bool :=
  match s.largestAcked with
  | none => true
  | some acked => decide (acked < number)

/-- An acknowledgment of a sent number raises the largest acknowledged.
Acknowledgments of numbers never sent change nothing. -/
def Sender.acknowledge (s : Sender) (number : Nat) : Sender :=
  match s.previous with
  | none => s
  | some sent =>
      if number ≤ sent ∧ s.ackAbove number = true then
        { s with largestAcked := some number }
      else s

theorem fieldFor_spec (x octets : Nat) (h : fieldFor x = some octets) :
    FieldLength octets ∧ x < window octets := by
  unfold fieldFor at h
  by_cases h1 : x < 2 ^ 8
  · rw [ite_eq_left h1] at h
    cases h
    exact ⟨by decide, h1⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : x < 2 ^ 16
  · rw [ite_eq_left h2] at h
    cases h
    exact ⟨by decide, h2⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : x < 2 ^ 24
  · rw [ite_eq_left h3] at h
    cases h
    exact ⟨by decide, h3⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : x < 2 ^ 32
  · rw [ite_eq_left h4] at h
    cases h
    exact ⟨by decide, h4⟩
  rw [ite_eq_right h4] at h
  cases h

theorem chooseLength_spec (largestAcked : Option Nat) (number octets : Nat)
    (h : chooseLength largestAcked number = some octets) :
    EncodingAllowed largestAcked number octets := by
  unfold chooseLength at h
  by_cases hq : number < quicLimit
  · rw [ite_eq_left hq] at h
    cases largestAcked with
    | none =>
        obtain ⟨length, fits⟩ := fieldFor_spec _ _ h
        exact ⟨hq, length, fits⟩
    | some acked =>
        dsimp only at h
        by_cases ha : acked < number
        · rw [ite_eq_left ha] at h
          obtain ⟨length, fits⟩ := fieldFor_spec _ _ h
          exact ⟨hq, length, ha, fits⟩
        · rw [ite_eq_right ha] at h
          cases h
  · rw [ite_eq_right hq] at h
    cases h

/-- Every packet the sender emits is a fresh number with an allowed encoding,
and the counter records it. At or past the terminal counter the sender is
closed and emits no protected packet. -/
theorem send_obligations (s : Sender) :
    (∀ number octets, s.send.2 = .packet number octets →
      FreshSend s.previous number ∧ EncodingAllowed s.largestAcked number octets ∧
      s.send.1.previous = some number ∧ s.send.1.largestAcked = s.largestAcked) ∧
    ExhaustionAllowed (expected s.previous) s.send.1.closed s.send.2.isPacket
      s.send.2.isReset false := by
  by_cases hc : s.closed = true
  · have hs : s.send = (s, .silent) := by simp only [Sender.send, hc, ↓reduceIte]
    rw [hs]
    exact ⟨fun _ _ e => (by cases e), fun _ => ⟨hc, rfl, fun e => (by cases e)⟩⟩
  have hc' : s.closed = false := by simpa using hc
  by_cases hx : quicLimit - 1 ≤ expected s.previous
  · have hs : s.send = ({ s with closed := true }, .silent) := by
      simp only [Sender.send, hc', hx, Bool.false_eq_true, ↓reduceIte]
    rw [hs]
    exact ⟨fun _ _ e => (by cases e), fun _ => ⟨rfl, rfl, fun e => (by cases e)⟩⟩
  cases hl : chooseLength s.largestAcked (expected s.previous) with
  | none =>
      have hs : s.send = (s, .busy) := by
        simp only [Sender.send, hc', hx, hl, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      exact ⟨fun _ _ e => (by cases e), fun e => absurd e hx⟩
  | some octets =>
      have hs : s.send = ({ s with previous := some (expected s.previous) },
          .packet (expected s.previous) octets) := by
        simp only [Sender.send, hc', hx, hl, Bool.false_eq_true, ↓reduceIte]
      rw [hs]
      refine ⟨fun number len e => ?_, fun e => absurd e hx⟩
      cases e
      refine ⟨⟨by omega, ?_⟩, chooseLength_spec _ _ _ hl, rfl, rfl⟩
      cases hp : s.previous with
      | none => simp only [expected]
      | some n => simp only [expected]; omega

/-- On input, the same holds; a Stateless Reset only ever answers input. -/
theorem onInput_obligations (s : Sender) :
    (∀ number octets, s.onInput.2 = .packet number octets →
      FreshSend s.previous number ∧ EncodingAllowed s.largestAcked number octets ∧
      s.onInput.1.previous = some number) ∧
    ExhaustionAllowed (expected s.previous) s.onInput.1.closed s.onInput.2.isPacket
      s.onInput.2.isReset true := by
  by_cases hc : s.closed = true
  · have hs : s.onInput = (s, .statelessReset) := by
      simp only [Sender.onInput, hc, ↓reduceIte]
    rw [hs]
    exact ⟨fun _ _ e => (by cases e), fun _ => ⟨hc, rfl, fun _ => rfl⟩⟩
  have hs : s.onInput = s.send := by
    simp only [Sender.onInput, hc, Bool.false_eq_true, ↓reduceIte]
  rw [hs]
  obtain ⟨packets, exhaustion⟩ := send_obligations s
  refine ⟨fun number octets e => ?_, fun e => ?_⟩
  · obtain ⟨fresh, encoding, recorded, _⟩ := packets number octets e
    exact ⟨fresh, encoding, recorded⟩
  · obtain ⟨closed, packet, _⟩ := exhaustion e
    exact ⟨closed, packet, fun _ => rfl⟩

/-- The receiving side of one packet number space: only the largest
authenticated, processed number. -/
structure Receiver where
  largest : Option Nat
  deriving DecidableEq, Repr

def Receiver.initial : Receiver := ⟨none⟩

/-- Certain that no packet with this number was processed: it exceeds every
processed number. -/
def Receiver.certainlyNew (r : Receiver) (number : Nat) : Bool :=
  match r.largest with
  | none => true
  | some largest => decide (largest < number)

structure Delivery where
  number : Option Nat
  removed : Bool
  certain : Bool
  processed : Bool
  suppressed : Bool
  deriving DecidableEq, Repr

/-- Decode against the largest authenticated number, remove packet protection
with `unprotect` (the caller's AEAD), then suppress duplicates. The largest
number changes only after protection is removed. -/
def Receiver.receive (r : Receiver) (unprotect : Nat → Bool) (octets truncated : Nat) :
    Receiver × Delivery :=
  match machineDecode r.largest octets truncated with
  | none => (r, ⟨none, false, false, false, false⟩)
  | some number =>
      if unprotect number then
        if r.certainlyNew number then
          (⟨some number⟩, ⟨some number, true, true, true, false⟩)
        else (r, ⟨some number, true, false, false, true⟩)
      else (r, ⟨some number, false, r.certainlyNew number, false, false⟩)

/-- Every processed number is at most the largest one kept. -/
def Seen (r : Receiver) (history : List Nat) : Prop :=
  ∀ x ∈ history, ∃ largest, r.largest = some largest ∧ x ≤ largest

theorem certainlyNew_sound (r : Receiver) (history : List Nat) (seen : Seen r history)
    (number : Nat) (h : r.certainlyNew number = true) : number ∉ history := by
  intro mem
  obtain ⟨largest, hl, hle⟩ := seen number mem
  simp only [Receiver.certainlyNew, hl, decide_eq_true_eq] at h
  omega

theorem machineDecode_bound (largest : Option Nat) (octets truncated number : Nat)
    (h : machineDecode largest octets truncated = some number) : number < quicLimit := by
  have allowed := machineDecodingAllowed largest octets truncated
  rw [h] at allowed
  unfold DecodingAllowed at allowed
  split at allowed
  · exact allowed.2.2.2.1
  · cases allowed

/-- Each receive step satisfies `ReceiveAllowed` with the receiver's own
certainty, that certainty is never false, the processed history stays below
the kept largest number, and that number stays a legal packet number. -/
theorem receive_obligations (r : Receiver) (unprotect : Nat → Bool)
    (octets truncated : Nat) (history : List Nat) (seen : Seen r history)
    (valid : LargestValid r.largest) :
    ReceiveAllowed (r.receive unprotect octets truncated).2.removed
      (r.receive unprotect octets truncated).2.certain
      (r.receive unprotect octets truncated).2.processed
      (r.receive unprotect octets truncated).2.suppressed ∧
    (∀ number, (r.receive unprotect octets truncated).2.number = some number →
      (r.receive unprotect octets truncated).2.certain = true → number ∉ history) ∧
    (∀ number, (r.receive unprotect octets truncated).2.number = some number →
      (r.receive unprotect octets truncated).2.processed = true →
      Seen (r.receive unprotect octets truncated).1 (number :: history)) ∧
    ((r.receive unprotect octets truncated).2.processed = false →
      (r.receive unprotect octets truncated).1 = r) ∧
    LargestValid (r.receive unprotect octets truncated).1.largest := by
  cases hd : machineDecode r.largest octets truncated with
  | none =>
      have hs : r.receive unprotect octets truncated =
          (r, ⟨none, false, false, false, false⟩) := by
        simp only [Receiver.receive, hd]
      rw [hs]
      exact ⟨by simp [ReceiveAllowed], fun _ e => (by cases e), fun _ e => (by cases e), fun _ => rfl, valid⟩
  | some number =>
      have bound := machineDecode_bound _ _ _ _ hd
      by_cases hu : unprotect number = true
      · by_cases hn : r.certainlyNew number = true
        · have hs : r.receive unprotect octets truncated =
              (⟨some number⟩, ⟨some number, true, true, true, false⟩) := by
            simp only [Receiver.receive, hd, hu, hn, ↓reduceIte]
          rw [hs]
          refine ⟨by simp [ReceiveAllowed], fun n e _ => ?_, fun n e _ => ?_, fun e => (by cases e), bound⟩
          · cases e
            exact certainlyNew_sound r history seen _ hn
          · cases e
            intro x mem
            refine ⟨number, rfl, ?_⟩
            cases mem with
            | head => exact Nat.le_refl _
            | tail _ mem =>
                obtain ⟨largest, hl, hle⟩ := seen x mem
                simp only [Receiver.certainlyNew, hl, decide_eq_true_eq] at hn
                omega
        · have hs : r.receive unprotect octets truncated =
              (r, ⟨some number, true, false, false, true⟩) := by
            simp only [Receiver.receive, hd, hu, hn, Bool.false_eq_true, ↓reduceIte]
          rw [hs]
          exact ⟨by simp [ReceiveAllowed], fun _ _ e => (by cases e), fun _ _ e => (by cases e),
            fun _ => rfl, valid⟩
      · have hs : r.receive unprotect octets truncated =
            (r, ⟨some number, false, r.certainlyNew number, false, false⟩) := by
          simp only [Receiver.receive, hd, hu, Bool.false_eq_true, ↓reduceIte]
        rw [hs]
        refine ⟨⟨fun e => (by cases e), fun e => (by cases e)⟩, fun n e c => ?_,
          fun _ _ e => (by cases e), fun _ => rfl, valid⟩
        cases e
        exact certainlyNew_sound r history seen _ c

/-- All the obligations together: the arithmetic structure at every
supported width, and the packet number space rules on every state. -/
theorem satisfiable :
    (∀ bits wordBits, 0 < bits → bits ≤ wordBits →
      Implementation bits wordBits (machineOps bits wordBits)) ∧
    (∀ s : Sender, ∀ number octets, s.send.2 = .packet number octets →
      FreshSend s.previous number ∧ EncodingAllowed s.largestAcked number octets) ∧
    (∀ s : Sender, ExhaustionAllowed (expected s.previous) s.send.1.closed
      s.send.2.isPacket s.send.2.isReset false) ∧
    (∀ s : Sender, ExhaustionAllowed (expected s.previous) s.onInput.1.closed
      s.onInput.2.isPacket s.onInput.2.isReset true) ∧
    (∀ (r : Receiver) unprotect octets truncated history, Seen r history →
      LargestValid r.largest →
      let step := r.receive unprotect octets truncated
      ReceiveAllowed step.2.removed step.2.certain step.2.processed step.2.suppressed ∧
      ∀ number, step.2.number = some number → step.2.certain = true →
        number ∉ history) := by
  refine ⟨machineImplementation, fun s number octets e => ?_,
    fun s => (send_obligations s).2, fun s => (onInput_obligations s).2,
    fun r unprotect octets truncated history seen valid => ?_⟩
  · obtain ⟨fresh, encoding, _⟩ := (send_obligations s).1 number octets e
    exact ⟨fresh, encoding⟩
  · obtain ⟨allowed, certain, _⟩ :=
      receive_obligations r unprotect octets truncated history seen valid
    exact ⟨allowed, certain⟩

/-! ## Runs: each obligation does real work -/

/-- Arithmetic: wrap, RFC 1982 addition and its refusal, ordering across the
wrap, the antipode, signed displacement and window membership. -/
theorem arithmeticRuns :
    machineWrapAdd tcpBits 0xffffffff 2 = some 1 ∧
    machineWrapAdd mptcpBits 0xffffffffffffffff 1 = some 0 ∧
    machineAdd dnsBits 0xffffffff 1 = some 0 ∧
    machineAdd dnsBits 0 0x80000000 = none ∧
    machineDistance tcpBits 0xffffffff 1 = some 2 ∧
    machineCompare dnsBits 0xffffffff 0 = some .less ∧
    machineCompare dnsBits 0 0xffffffff = some .greater ∧
    machineCompare dnsBits 7 7 = some .equal ∧
    machineCompare dnsBits 0 0x80000000 = some .undefined ∧
    machineSigned tcpBits 1 0xffffffff = some (-2) ∧
    machineInWindow tcpBits 0xffffffff 3 1 = true ∧
    machineInWindow tcpBits 0xffffffff 2 1 = false ∧
    machineWrapAdd 8 256 0 = none := by decide

/-- QUIC arithmetic: the Appendix A.2 and A.3 values, and a valid input the
Appendix sample rejects, where this decoder returns the closest legal number. -/
theorem quicRuns :
    machineTruncate 0xac5c02 2 = some 0x5c02 ∧
    machineDecode (some 0xa82f30ea) 2 0x9b32 = some 0xa82f9b32 ∧
    machineDecode none 1 255 = some 255 ∧
    machineDecode (some 255) 1 0 = some 256 ∧
    machineDecode (some (quicLimit - 1)) 1 0 = some (quicLimit - 256) ∧
    Quic.decode (some (quicLimit - 1)) 1 0 = none ∧
    machineDecode none 5 0 = none := by decide

/-- The operation records return those values. -/
theorem operationRuns :
    (machineOps tcpBits 32).wrapAdd ⟨0xffffffff, by decide⟩ ⟨2, by decide⟩ =
      .returned (some 1) ∧
    (machineOps mptcpBits 64).quicDecode (some ⟨0xa82f30ea, by decide⟩)
      ⟨2, by decide⟩ ⟨0x9b32, by decide⟩ = .returned (some 0xa82f9b32) :=
  ⟨rfl, rfl⟩

/-- Fresh sends: zero first, then increasing numbers, a shorter field after
an acknowledgment, the busy refusal when no field covers the number, and its
end once an acknowledgment arrives. -/
theorem sendRuns :
    Sender.initial.send = (⟨some 0, none, false⟩, .packet 0 1) ∧
    (Sender.send ⟨some 0, none, false⟩) = (⟨some 1, none, false⟩, .packet 1 1) ∧
    (Sender.acknowledge ⟨some 1, none, false⟩ 1) = ⟨some 1, some 1, false⟩ ∧
    (Sender.send ⟨some 1000, some 999, false⟩) =
      (⟨some 1001, some 999, false⟩, .packet 1001 1) ∧
    (Sender.send ⟨some 1000, none, false⟩) =
      (⟨some 1001, none, false⟩, .packet 1001 2) ∧
    (Sender.send ⟨some (2 ^ 32 - 1), none, false⟩) =
      (⟨some (2 ^ 32 - 1), none, false⟩, .busy) ∧
    (Sender.send ⟨some (2 ^ 32 - 1), some (2 ^ 32 - 1), false⟩) =
      (⟨some (2 ^ 32), some (2 ^ 32 - 1), false⟩, .packet (2 ^ 32) 1) := by decide

/-- Exhaustion: the last fresh number is `quicLimit - 2`; the next send closes
without a packet, a further send stays silent, and input gets a Stateless Reset. -/
theorem exhaustionRuns :
    (Sender.send ⟨some (quicLimit - 3), some (quicLimit - 3), false⟩) =
      (⟨some (quicLimit - 2), some (quicLimit - 3), false⟩, .packet (quicLimit - 2) 1) ∧
    (Sender.send ⟨some (quicLimit - 2), some (quicLimit - 3), false⟩) =
      (⟨some (quicLimit - 2), some (quicLimit - 3), true⟩, .silent) ∧
    (Sender.send ⟨some (quicLimit - 2), some (quicLimit - 3), true⟩) =
      (⟨some (quicLimit - 2), some (quicLimit - 3), true⟩, .silent) ∧
    (Sender.onInput ⟨some (quicLimit - 2), some (quicLimit - 3), true⟩) =
      (⟨some (quicLimit - 2), some (quicLimit - 3), true⟩, .statelessReset) := by
  decide

set_option maxRecDepth 8192 in
/-- Receiving: the first packet is processed, a repeat after protection
removal is suppressed, a packet that fails authentication is neither, and the
next number is processed. -/
theorem receiveRuns :
    Receiver.initial.receive (fun _ => true) 1 0 =
      (⟨some 0⟩, ⟨some 0, true, true, true, false⟩) ∧
    (Receiver.receive ⟨some 0⟩ (fun _ => true) 1 0) =
      (⟨some 0⟩, ⟨some 0, true, false, false, true⟩) ∧
    (Receiver.receive ⟨some 0⟩ (fun _ => false) 1 1) =
      (⟨some 0⟩, ⟨some 1, false, true, false, false⟩) ∧
    (Receiver.receive ⟨some 0⟩ (fun _ => true) 1 1) =
      (⟨some 1⟩, ⟨some 1, true, true, true, false⟩) := by decide

#print axioms machineImplementation
#print axioms machineImplementations
#print axioms send_obligations
#print axioms onInput_obligations
#print axioms receive_obligations
#print axioms satisfiable
#print axioms arithmeticRuns
#print axioms quicRuns
#print axioms operationRuns
#print axioms sendRuns
#print axioms exhaustionRuns
#print axioms receiveRuns

end SerialArithmetic.Satisfiable
