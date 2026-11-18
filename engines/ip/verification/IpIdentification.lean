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

A counter does not meet `IdDrawn`: the ID is a function of the stream
(`idDrawn_unique`), and `IdealIdStream` is the named assumption that makes
the stream unpredictable. `idDrawn_fresh` shows the choice keeps RFC 6864
4.3. -/

namespace IpSpec

open EntropySpec
open FictionetSpec.Ip (v4DF v4Identification)

/-- The `k`-th draw of a stream: the low 16 bits of its `k`-th `random_u32`. -/
def idDraw (G : Generator) (ids : Stream) (k : Nat) : Nat :=
  (randomU32 G (ids.skip (4 * k))).1 % 65536

/-- Identification `id` is live for the request's tuple: a remembered
identity of the tuple with that ID whose lifetime has not passed. -/
def IdTaken (s : Machine) (req : Send) (id : Nat) : Bool :=
  s.recent.any (fun e =>
    decide (e.1 = Key.v4 req.source req.destination req.protocol id) && decide (s.now < e.2))

/-- The first of draws `k`, `k + 1`, ... (at most `fuel` of them) that is not
taken, and the count of draws used. -/
def drawFrom (G : Generator) (ids : Stream) (taken : Nat → Bool) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, k => if taken (idDraw G ids k) then drawFrom G ids taken fuel (k + 1)
    else some (idDraw G ids k, k + 1)

/-- The first value `id + step`, `id + step + 1`, ... (modulo 65536, at most
`fuel` of them) that is not taken. -/
def freeAfter (taken : Nat → Bool) (id : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, step => if taken ((id + step) % 65536) then freeAfter taken id fuel (step + 1)
    else some ((id + step) % 65536)

/-- The engine's choice of a non-atomic Identification and the draws it
used: the first free of eight draws, else the first free value after the
eighth (`src/send.rs` `fresh_id`). -/
def idChoice (G : Generator) (ids : Stream) (taken : Nat → Bool) : Option (Nat × Nat) :=
  match drawFrom G ids taken 8 0 with
  | some r => some r
  | none => (freeAfter taken (idDraw G ids 7) 65535 1).map (fun n => (n, 8))

/-- RFC 7739 5 (SHOULD, this engine's choice): the datagram `bytes` sent for
`req` from `s` carries the Identification drawn from the stream `ids`, using
`draws` draws; an atomic one carries 0 and draws nothing (RFC 6864 4.1). -/
def IdDrawn (G : Generator) (ids : Stream) (s : Machine) (req : Send) (bytes : List UInt8)
    (draws : Nat) : Prop :=
  if v4DF bytes then v4Identification bytes = 0 ∧ draws = 0
  else idChoice G ids (IdTaken s req) = some (v4Identification bytes, draws)

/-- RFC 7739 5, the assumption on the source: the seed is secret and the
generator is a pseudorandom function, so to an observer who sees every
message the engine takes and every packet it sends, but not the seed, each
draw is uniform over 0-65535 and independent of what it has seen.
`weight history k id` is the observer's relative chance that draw `k` is
`id` after `history`. Conditioning on the history, which holds the earlier
IDs sent, rules out a counter with a secret start. -/
def IdealIdStream (weight : List Message → Nat → Nat → Nat) : Prop :=
  ∀ history k, ∃ count, 0 < count ∧ ∀ id, weight history k id = if id < 65536 then count else 0

theorem drawFrom_free {G : Generator} {ids : Stream} {taken : Nat → Bool} :
    ∀ {fuel k id n}, drawFrom G ids taken fuel k = some (id, n) → taken id = false
  | 0, _, _, _, h => by simp [drawFrom] at h
  | fuel + 1, k, id, n, h => by
    unfold drawFrom at h
    split at h
    · exact drawFrom_free h
    · rename_i free
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simpa using free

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
theorem idChoice_free {G : Generator} {ids : Stream} {taken : Nat → Bool} {id n : Nat}
    (h : idChoice G ids taken = some (id, n)) : taken id = false := by
  unfold idChoice at h
  split at h
  · rename_i r e
    cases h
    exact drawFrom_free e
  · obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact freeAfter_free hv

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

theorem drawFrom_none {G : Generator} {ids : Stream} {taken : Nat → Bool} :
    ∀ {fuel k}, drawFrom G ids taken fuel k = none →
      ∀ j, k ≤ j → j < k + fuel → taken (idDraw G ids j) = true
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
  unfold idChoice at h
  split at h
  · cases h
  · rename_i none
    have draws := drawFrom_none none
    have after := freeAfter_none (Option.map_eq_none_iff.mp h)
    intro id lt
    have last := draws 7 (by omega) (by omega)
    have dl : idDraw G ids 7 < 65536 := Nat.mod_lt _ (by omega)
    by_cases e : id = idDraw G ids 7
    · rw [e]; exact last
    · have step := after ((id + 65536 - idDraw G ids 7) % 65536) (by omega) (by omega)
      have : (idDraw G ids 7 + (id + 65536 - idDraw G ids 7) % 65536) % 65536 = id := by omega
      rw [this] at step
      exact step

end IpSpec
