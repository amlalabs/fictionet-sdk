import IpEngineSpec
import EntropySpec

/-! # How this engine picks IPv4 Identifications

RFC 6864 4.3 (a MUST, in the spec's `FreshId` and `remember`): a source
does not repeat the Identification of a non-atomic datagram for its
(source, destination, protocol) within one maximum datagram lifetime.
RFC 7739 5 adds a SHOULD: Identifications should be unpredictable to an
off-path observer, so they cannot be used to count a host's traffic or to
inject fragments. The protocol spec states the MUST; the SHOULD is a choice
of this engine, stated here, apart from the transitions, as the engine spec
the owner rule asks for.

The engine's choice (`IdDrawn`):

* An atomic datagram (Don't Fragment set) carries Identification 0. RFC 6864
  4.1 lets an atomic datagram's ID be any value, and 0 tells an observer
  nothing about the draws below.
* A non-atomic datagram's Identification comes from a seeded stream
  (`Config::id_seed`, the core ChaCha20 stream). Each draw is the low 16 bits
  of one `random_u32`. The first of at most eight draws that no live
  Identification of the tuple holds is taken (`IdTaken`, the negation of
  `FreshId`); when all eight are held, the first free value after the last
  draw. There is none only when all 65536 are live for the tuple
  (`idChoice_none`): the send is then refused, as RFC 6864 4.3 requires. The
  stream advances by the draws used.

What this gives:

* `idDrawn_fresh`: the choice keeps RFC 6864 4.3.
* `idDrawn_unique`: the Identification is a function of the stream and the
  live Identifications.
* `seedless_fails`: it depends on the seed. Two ChaCha20 seeds draw different
  first Identifications (`idDraw_seeds`, computed in the kernel), so a rule
  that picks the Identification without the seed, a counter among them,
  fails `IdDrawn` for some seed.
* `modelWeight_le`: the unpredictability RFC 7739 5 asks for, in the ideal
  model of the stream. The engine's choice is `choiceOf` at its first eight
  draws (`idChoice_model`). Counting every sequence of eight draws (each
  0-65535) equally, the number for which the choice is a given
  Identification is at most `8 * 65536^7 + t^8`, with `t` the
  Identifications live for the tuple: the chance is at most
  `8 / 65536 + (t / 65536)^8`, however the observer picks. A counter
  chooses one value with certainty. The ideal model is the assumption on the
  source: the seed is secret and ChaCha20 is a pseudorandom function, so an
  observer who does not hold the seed cannot tell the eight draws from
  independent uniform ones.

These are facts about the choice `idChoice`. The translated engine makes
that choice: `IpRust.fresh_id_spec` (`IpRustIds.lean`) proves, under the
state relation, that `fresh_id` returns `idChoice .chacha20` at the engine's
own stream and the spec state's live Identifications, and
`IpRust.skip_ids_spec` that the stream then moves on by four octets per
draw. The send step theorems will conclude `IdDrawn` through
`IpRust.fresh_id_drawn`. `seedless_fails` is stated at the start of a
stream (the first non-atomic send after the constructor); at later positions
it would need the ChaCha20 keystream to depend on the key at every block
counter, which is a property of the cipher that no finite computation
checks. -/

namespace IpSpec

open EntropySpec
open FictionetSpec.Ip (v4DF v4Identification)

/-- The `k`-th draw of a stream: the low 16 bits of its `k`-th `random_u32`. -/
def idDraw (G : Generator) (ids : Stream) (k : Nat) : Nat :=
  (randomU32 G (ids.skip (4 * k))).1 % 65536

theorem idDraw_lt (G : Generator) (ids : Stream) (k : Nat) : idDraw G ids k < 65536 :=
  Nat.mod_lt _ (by omega)

/-- Identification `id` is live for the request's tuple: a remembered
identity of the tuple with that ID whose lifetime has not passed. -/
def IdTaken (s : Machine) (req : Send) (id : Nat) : Bool :=
  s.recent.any (fun e =>
    decide (e.1 = Key.v4 req.source req.destination req.protocol id) && decide (s.now < e.2))

/-- The first of draws `k`, `k + 1`, ... (at most `fuel` of them) that is not
taken, and the count of draws used. -/
def drawFrom (draw : Nat → Nat) (taken : Nat → Bool) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, k => if taken (draw k) then drawFrom draw taken fuel (k + 1)
    else some (draw k, k + 1)

/-- The first value `id + step`, `id + step + 1`, ... (modulo 65536, at most
`fuel` of them) that is not taken. -/
def freeAfter (taken : Nat → Bool) (id : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, step => if taken ((id + step) % 65536) then freeAfter taken id fuel (step + 1)
    else some ((id + step) % 65536)

/-- The choice from draws `draw 0`, `draw 1`, ...: the first free of eight
draws, else the first free value after the eighth. -/
def choiceOf (draw : Nat → Nat) (taken : Nat → Bool) : Option (Nat × Nat) :=
  match drawFrom draw taken 8 0 with
  | some r => some r
  | none => (freeAfter taken (draw 7) 65535 1).map (fun n => (n, 8))

/-- The engine's choice of a non-atomic Identification and the draws it
used: `choiceOf` at the stream's draws (`src/send.rs` `fresh_id`). -/
def idChoice (G : Generator) (ids : Stream) (taken : Nat → Bool) : Option (Nat × Nat) :=
  choiceOf (idDraw G ids) taken

/-- RFC 7739 5 (SHOULD, this engine's choice): the datagram `bytes` sent for
`req` from `s` carries the Identification drawn from the stream `ids`, using
`draws` draws; an atomic one carries 0 and draws nothing (RFC 6864 4.1). -/
def IdDrawn (G : Generator) (ids : Stream) (s : Machine) (req : Send) (bytes : List UInt8)
    (draws : Nat) : Prop :=
  if v4DF bytes then v4Identification bytes = 0 ∧ draws = 0
  else idChoice G ids (IdTaken s req) = some (v4Identification bytes, draws)

theorem drawFrom_free {draw : Nat → Nat} {taken : Nat → Bool} :
    ∀ {fuel k id n}, drawFrom draw taken fuel k = some (id, n) → taken id = false
  | 0, _, _, _, h => by simp [drawFrom] at h
  | fuel + 1, k, id, n, h => by
    unfold drawFrom at h
    split at h
    · exact drawFrom_free h
    · rename_i free
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simpa using free

/-- A draw taken by `drawFrom` is one of the draws it read. -/
theorem drawFrom_drawn {draw : Nat → Nat} {taken : Nat → Bool} :
    ∀ {fuel k id n}, drawFrom draw taken fuel k = some (id, n) →
      ∃ j, k ≤ j ∧ j < k + fuel ∧ draw j = id
  | 0, _, _, _, h => by simp [drawFrom] at h
  | fuel + 1, k, id, n, h => by
    unfold drawFrom at h
    split at h
    · obtain ⟨j, lo, hi, e⟩ := drawFrom_drawn h
      exact ⟨j, by omega, by omega, e⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨k, le_refl _, by omega, h.1⟩

theorem drawFrom_congr {a b : Nat → Nat} {taken : Nat → Bool} :
    ∀ {fuel k}, (∀ j, k ≤ j → j < k + fuel → a j = b j) →
      drawFrom a taken fuel k = drawFrom b taken fuel k
  | 0, _, _ => rfl
  | fuel + 1, k, h => by
    unfold drawFrom
    rw [h k (le_refl _) (by omega), drawFrom_congr (fun j lo hi => h j (by omega) (by omega))]

theorem freeAfter_free {taken : Nat → Bool} {id : Nat} :
    ∀ {fuel step n}, freeAfter taken id fuel step = some n → taken n = false
  | 0, _, _, h => by simp [freeAfter] at h
  | fuel + 1, step, n, h => by
    unfold freeAfter at h
    split at h
    · exact freeAfter_free h
    · rename_i free
      simp only [Option.some.injEq] at h
      rw [← h]
      simpa using free

/-- The choice is never a live Identification of the tuple. -/
theorem choiceOf_free {draw : Nat → Nat} {taken : Nat → Bool} {id n : Nat}
    (h : choiceOf draw taken = some (id, n)) : taken id = false := by
  unfold choiceOf at h
  split at h
  · rename_i r e
    cases h
    exact drawFrom_free e
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact freeAfter_free hv

theorem idChoice_free {G : Generator} {ids : Stream} {taken : Nat → Bool} {id n : Nat}
    (h : idChoice G ids taken = some (id, n)) : taken id = false :=
  choiceOf_free h

/-- The choice reads only the first eight draws. -/
theorem choiceOf_congr {a b : Nat → Nat} {taken : Nat → Bool} (h : ∀ j, j < 8 → a j = b j) :
    choiceOf a taken = choiceOf b taken := by
  unfold choiceOf
  rw [drawFrom_congr (fun j _ hi => h j (by omega)), h 7 (by omega)]

theorem idTaken_false {s : Machine} {req : Send} {bytes : List UInt8}
    (h : IdTaken s req (v4Identification bytes) = false) : FreshId s req bytes := by
  refine .inr fun e mem key => ?_
  unfold IdTaken at h
  have := List.any_eq_false.mp h e mem
  simp [key] at this
  omega

/-- The engine's choice keeps RFC 6864 4.3: a drawn Identification is fresh. -/
theorem idDrawn_fresh {G : Generator} {ids : Stream} {s : Machine} {req : Send}
    {bytes : List UInt8} {draws : Nat} (h : IdDrawn G ids s req bytes draws) :
    FreshId s req bytes := by
  unfold IdDrawn at h
  split at h
  · rename_i atomic
    exact .inl atomic
  · exact idTaken_false (idChoice_free h)

/-- The Identification is a function of the stream and the live
Identifications: two datagrams that both meet `IdDrawn` from the same state
and stream carry the same Identification and use the same draws. -/
theorem idDrawn_unique {G : Generator} {ids : Stream} {s : Machine} {req : Send}
    {a b : List UInt8} {da db : Nat} (atomic : v4DF a = v4DF b)
    (ha : IdDrawn G ids s req a da) (hb : IdDrawn G ids s req b db) :
    v4Identification a = v4Identification b ∧ da = db := by
  unfold IdDrawn at ha hb
  rw [atomic] at ha
  split at ha
  · rename_i df
    simp only [df, ↓reduceIte] at hb
    exact ⟨ha.1.trans hb.1.symm, ha.2.trans hb.2.symm⟩
  · rename_i df
    simp only [df, Bool.false_eq_true, ↓reduceIte] at hb
    rw [ha] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    exact hb

theorem drawFrom_none {draw : Nat → Nat} {taken : Nat → Bool} :
    ∀ {fuel k}, drawFrom draw taken fuel k = none →
      ∀ j, k ≤ j → j < k + fuel → taken (draw j) = true
  | 0, _, _, j, lo, hi => by omega
  | fuel + 1, k, h, j, lo, hi => by
    unfold drawFrom at h
    split at h
    · rename_i t
      by_cases e : j = k
      · subst e; exact t
      · exact drawFrom_none h j (by omega) (by omega)
    · cases h

theorem freeAfter_none {taken : Nat → Bool} {id : Nat} :
    ∀ {fuel step}, freeAfter taken id fuel step = none →
      ∀ j, step ≤ j → j < step + fuel → taken ((id + j) % 65536) = true
  | 0, _, _, j, lo, hi => by omega
  | fuel + 1, step, h, j, lo, hi => by
    unfold freeAfter at h
    split at h
    · rename_i t
      by_cases e : j = step
      · subst e; exact t
      · exact freeAfter_none h j (by omega) (by omega)
    · cases h

/-- The engine finds no Identification only when all 65536 are live for the
tuple: a refusal for want of an Identification is the true exhaustion RFC
6864 4.3 forces, never a collision of draws. -/
theorem idChoice_none {G : Generator} {ids : Stream} {taken : Nat → Bool}
    (h : idChoice G ids taken = none) : ∀ id, id < 65536 → taken id = true := by
  unfold idChoice choiceOf at h
  split at h
  · cases h
  · rename_i none
    have draws := drawFrom_none none
    have after := freeAfter_none (Option.map_eq_none_iff.mp h)
    intro id lt
    have last := draws 7 (by omega) (by omega)
    have dl : idDraw G ids 7 < 65536 := idDraw_lt G ids 7
    by_cases e : id = idDraw G ids 7
    · rw [e]; exact last
    · have step := after ((id + 65536 - idDraw G ids 7) % 65536) (by omega) (by omega)
      have : (idDraw G ids 7 + (id + 65536 - idDraw G ids 7) % 65536) % 65536 = id := by omega
      rw [this] at step
      exact step

/-! ## The Identification depends on the seed -/

/-- With no live Identification for the tuple, the choice is the first draw. -/
theorem choiceOf_first {draw : Nat → Nat} {taken : Nat → Bool} (free : taken (draw 0) = false) :
    choiceOf draw taken = some (draw 0, 1) := by
  simp [choiceOf, drawFrom, free]

/-- An empty history leaves every Identification free. -/
theorem idTaken_empty {s : Machine} (h : s.recent = []) (req : Send) (id : Nat) :
    IdTaken s req id = false := by
  simp [IdTaken, h]

/-- Two ChaCha20 seeds (the all-zero seed of RFC 8439 A.1 and the one whose
first byte is 1) whose first draws differ, computed in the kernel. -/
theorem idDraw_seeds :
    idDraw .chacha20 (Stream.new Examples.zeroSeed) 0 ≠ idDraw .chacha20 (Stream.new Examples.oneSeed) 0 := by
  decide +kernel

/-- RFC 7739 5, a counter does not meet `IdDrawn`: for a tuple with no live
Identification, whatever non-atomic datagram a rule sends, some seed's
stream draws another Identification. So a rule that picks the Identification
without the seed (a counter, or any function of what an observer sees)
fails `IdDrawn` for some seed. -/
theorem seedless_fails (s : Machine) (req : Send) (free : ∀ id, IdTaken s req id = false)
    (bytes : List UInt8) (frag : v4DF bytes = false) :
    ∃ seed, ∀ draws, ¬ IdDrawn .chacha20 (Stream.new seed) s req bytes draws := by
  have drawn : ∀ seed draws, IdDrawn .chacha20 (Stream.new seed) s req bytes draws →
      v4Identification bytes = idDraw .chacha20 (Stream.new seed) 0 := by
    intro seed draws h
    unfold IdDrawn idChoice at h
    rw [frag, choiceOf_first (free _)] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  by_cases e : v4Identification bytes = idDraw .chacha20 (Stream.new Examples.zeroSeed) 0
  · refine ⟨Examples.oneSeed, fun draws h => idDraw_seeds ?_⟩
    rw [← e, drawn _ _ h]
  · exact ⟨Examples.zeroSeed, fun draws h => e (drawn _ _ h)⟩

/-! ## Unpredictability in the ideal model of the stream -/

/-- The 65536 Identifications. Irreducible, so that elaboration never unfolds
the literal inside `Fin` (finite sets of `Fin 8 → Fin 65536` otherwise
exceed the recursion limit). -/
@[irreducible] def idSpace : Nat := 65536

theorem idSpace_eq : idSpace = 65536 := by unfold idSpace; rfl

/-- Eight draws, each 0-65535, read as a stream of draws (0 past the eighth,
which the choice never reads). -/
def drawsOf (d : Fin 8 → Fin idSpace) (k : Nat) : Nat :=
  if h : k < 8 then (d ⟨k, h⟩).val else 0

theorem drawsOf_lt (d : Fin 8 → Fin idSpace) (k : Nat) : drawsOf d k < 65536 := by
  unfold drawsOf
  split
  · rename_i h; have := (d ⟨k, h⟩).isLt; have e := idSpace_eq; omega
  · omega

/-- The engine's first eight draws. -/
def engineDraws (G : Generator) (ids : Stream) : Fin 8 → Fin idSpace :=
  fun j => ⟨idDraw G ids j.val, by rw [idSpace_eq]; exact idDraw_lt G ids j.val⟩

/-- The engine's choice is the model's choice at the engine's eight draws. -/
theorem idChoice_model (G : Generator) (ids : Stream) (taken : Nat → Bool) :
    idChoice G ids taken = choiceOf (drawsOf (engineDraws G ids)) taken :=
  choiceOf_congr fun j hj => by simp [drawsOf, engineDraws, hj]

/-- The number of sequences of eight draws for which the choice is `id`. All
`65536 ^ 8` sequences are equally likely in the ideal model, so this over
`65536 ^ 8` is the chance an observer without the seed guesses `id`. -/
def modelWeight (taken : Nat → Bool) (id : Nat) : Nat :=
  (Finset.univ.filter fun d : Fin 8 → Fin idSpace =>
    (choiceOf (drawsOf d) taken).map Prod.fst = some id).card

/-- The Identifications live for the tuple. -/
def liveCount (taken : Nat → Bool) : Nat :=
  (Finset.univ.filter fun x : Fin idSpace => taken x.val = true).card

/-- A choice is one of the eight draws, or all eight were taken. -/
theorem choiceOf_cases {draw : Nat → Nat} {taken : Nat → Bool} {id n : Nat}
    (h : choiceOf draw taken = some (id, n)) :
    (∃ j, j < 8 ∧ draw j = id) ∨ ∀ j, j < 8 → taken (draw j) = true := by
  unfold choiceOf at h
  split at h
  · rename_i r e
    cases h
    obtain ⟨j, -, hi, hj⟩ := drawFrom_drawn e
    exact .inl ⟨j, by omega, hj⟩
  · rename_i none
    exact .inr fun j hj => drawFrom_none none j (by omega) (by omega)

theorem freeAfter_lt {taken : Nat → Bool} {id : Nat} :
    ∀ {fuel step n}, freeAfter taken id fuel step = some n → n < 65536
  | 0, _, _, h => by simp [freeAfter] at h
  | fuel + 1, step, n, h => by
    unfold freeAfter at h
    split at h
    · exact freeAfter_lt h
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact Nat.mod_lt _ (by omega)

/-- Draws below 65536 give a choice below 65536. -/
theorem choiceOf_lt {draw : Nat → Nat} {taken : Nat → Bool} {id n : Nat}
    (small : ∀ j, draw j < 65536) (h : choiceOf draw taken = some (id, n)) : id < 65536 := by
  unfold choiceOf at h
  split at h
  · rename_i r e
    cases h
    obtain ⟨j, -, -, hj⟩ := drawFrom_drawn e
    rw [← hj]
    exact small j
  · obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact freeAfter_lt hw

/-- A sequence of draws whose choice is `id`: one of its draws is `id`, or
all eight draws are live Identifications. -/
theorem choice_hit (taken : Nat → Bool) {id : Nat} (hx : id < idSpace) (d : Fin 8 → Fin idSpace)
    (h : (choiceOf (drawsOf d) taken).map Prod.fst = some id) :
    (∃ j, d j = ⟨id, hx⟩) ∨ ∀ j, taken (d j).val = true := by
  obtain ⟨⟨v, n⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
  simp only at e
  subst e
  rcases choiceOf_cases hv with ⟨j, hj, hd⟩ | all
  · exact .inl ⟨⟨j, hj⟩, Fin.ext (by simpa [drawsOf, hj] using hd)⟩
  · exact .inr fun j => by simpa [drawsOf, j.isLt] using all j.val j.isLt

/-- The draw sequences whose draw `j` is `x`, for some `j`. -/
def hitsOf (x : Fin idSpace) : Finset (Fin 8 → Fin idSpace) :=
  (Finset.univ : Finset (Fin 8)).biUnion fun j => Finset.univ.filter fun d => d j = x

/-- The live Identifications of the tuple, as a set. -/
def liveSet (taken : Nat → Bool) : Finset (Fin idSpace) :=
  Finset.univ.filter fun y => taken y.val = true

theorem hitsOf_card (x : Fin idSpace) : (hitsOf x).card ≤ 8 * 65536 ^ 7 := by
  have one : ∀ j : Fin 8, (Finset.univ.filter fun d : Fin 8 → Fin idSpace => d j = x).card =
      idSpace ^ 7 := by
    intro j
    have := Fintype.card_filter_piFinset_const_eq_of_mem (Finset.univ : Finset (Fin idSpace)) j
      (Finset.mem_univ x)
    simpa using this
  unfold hitsOf
  refine (Finset.card_biUnion_le).trans ?_
  simp [one, idSpace_eq]

/-- RFC 7739 5 in the ideal model: whatever Identification an observer
names, at most `8 * 65536 ^ 7 + t ^ 8` of the `65536 ^ 8` equally likely
draw sequences make it the choice (`t` live Identifications for the tuple):
a chance of at most `8 / 65536 + (t / 65536) ^ 8`. -/
theorem modelWeight_le (taken : Nat → Bool) (id : Nat) :
    modelWeight taken id ≤ 8 * 65536 ^ 7 + liveCount taken ^ 8 := by
  by_cases big : 65536 ≤ id
  · have : modelWeight taken id = 0 := by
      unfold modelWeight
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d _ h
      obtain ⟨⟨v, n⟩, hv, e⟩ := Option.map_eq_some_iff.mp h
      simp only at e
      subst e
      have := choiceOf_lt (drawsOf_lt d) hv
      omega
    omega
  have hx : id < idSpace := by rw [idSpace_eq]; omega
  have sub : (Finset.univ.filter fun d : Fin 8 → Fin idSpace =>
      (choiceOf (drawsOf d) taken).map Prod.fst = some id) ⊆
      hitsOf ⟨id, hx⟩ ∪ Fintype.piFinset fun _ => liveSet taken := by
    rw [Finset.subset_iff]
    intro d hd
    rw [Finset.mem_filter] at hd
    have hc := choice_hit taken hx d hd.2
    exact hc.elim
      (fun hit => hit.elim fun j hj => Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩))
      (fun all => Finset.mem_union_right _ (Fintype.mem_piFinset.mpr fun j =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, all j⟩))
  have allCard : (Fintype.piFinset fun _ : Fin 8 => liveSet taken).card = liveCount taken ^ 8 := by
    rw [Fintype.card_piFinset_const]
    rfl
  have hits := hitsOf_card ⟨id, hx⟩
  unfold modelWeight
  calc _ ≤ (hitsOf ⟨id, hx⟩ ∪ Fintype.piFinset fun _ => liveSet taken).card :=
        Finset.card_le_card sub
    _ ≤ (hitsOf ⟨id, hx⟩).card + (Fintype.piFinset fun _ => liveSet taken).card :=
        Finset.card_union_le _ _
    _ ≤ 8 * 65536 ^ 7 + liveCount taken ^ 8 := by rw [allCard]; omega

end IpSpec
