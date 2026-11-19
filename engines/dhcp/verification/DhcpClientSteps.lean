import DhcpClientStart

/-! # The client's steps, function by function

Theorems about the translated functions the client's timers and inputs
are made of, each against the spec function it implements, for every
state `Related` to a spec state. The entropy the Rust draws from is the
spec's entropy source (`EntropyRel`), and every counter is within the
clock bound `LIMIT` (`Within`), the machine-integer bridge under which no
sum overflows. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)

namespace DhcpClient

/-- The Rust entropy `inst` at `e` draws what the spec's source `r` does,
index for index. -/
structure EntropyRel {E : Type} (inst : Entropy E) (e : E) (r : DhcpEngineSpec.Entropy) :
    Prop where
  word : ∀ i : U64, ∃ x, inst.word e i = ok x ∧ w32 x = r.word i.val
  bounded : ∀ i u : U64, ∃ x, inst.bounded e i u = ok x ∧ x.val = (r.bounded i.val u.val).val

/-- The clock bound, `LIMIT`. -/
abbrev limit : Nat := 4611686018427387904

/-- Every counter of the spec state within its machine-integer bound: the
clock within `LIMIT`, and the entropy index and try count within twice
`LIMIT`. A public call starts with all three within `LIMIT` (`within`) and
makes a bounded number of draws and tries, so every step inside it keeps
this bound, under which no sum overflows. -/
def Within (a : DhcpEngineSpec.ClientState) : Prop :=
  a.now ≤ limit ∧ a.entropyIndex ≤ 2 * limit ∧ a.tries ≤ 2 * limit

/-- What a collected offer's own fields say about its message. -/
structure OfferFact {B : Type} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (o : Offer B) : Prop where
  server : (msg o.message).serverId = some (w32 o.server)
  acceptable : o.acceptable = DhcpEngineSpec.acceptableOffer c (msg o.message)
  xid : (msg o.message).xid = w32 o.message.reading.header.xid
  yiaddr : (msg o.message).yiaddr = w32 o.message.reading.header.yiaddr

/-- Every collected offer's fields agree with its message. -/
def OfferFacts {B : Type} {OFFERS OUT : Usize} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (s : Client B OFFERS OUT) : Prop :=
  ∀ i (hi : i < OFFERS.val) o,
    s.offers.val[i]'(by simp [s.offers.property, hi]) = some o → OfferFact msg c o

/-- The chosen offer's fields agree with its message. -/
def ChosenFact {B : Type} {OFFERS OUT : Usize} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (s : Client B OFFERS OUT) : Prop :=
  ∀ o, s.chosen = some o → OfferFact msg c o

/-- What a call keeps of the Rust-only bookkeeping, which the spec state
does not show: the count `release_ahead`, and the facts about the
collected and the chosen offers. -/
structure Frame {B : Type} {OFFERS OUT : Usize} (msg : Received B → DhcpEngineSpec.Message)
    (c : DhcpEngineSpec.ClientConfig) (s s' : Client B OFFERS OUT) : Prop where
  ahead : s'.release_ahead = s.release_ahead
  facts : OfferFacts msg c s → OfferFacts msg c s'
  chosen : ChosenFact msg c s → ChosenFact msg c s'

theorem Frame.refl {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} (s : Client B OFFERS OUT) : Frame msg c s s :=
  ⟨rfl, id, id⟩

theorem Frame.trans {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} {s1 s2 s3 : Client B OFFERS OUT}
    (h1 : Frame msg c s1 s2) (h2 : Frame msg c s2 s3) : Frame msg c s1 s3 :=
  ⟨h2.ahead.trans h1.ahead, h2.facts ∘ h1.facts, h2.chosen ∘ h1.chosen⟩

/-- A state that keeps the count and the offers, and has no chosen offer
or the same one. -/
theorem Frame.of_eq {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} {s s' : Client B OFFERS OUT}
    (ha : s'.release_ahead = s.release_ahead) (ho : s'.offers = s.offers)
    (hc : s'.chosen = s.chosen ∨ s'.chosen = none) : Frame msg c s s' where
  ahead := ha
  facts := fun h i hi o ho' => h i hi o (by simpa [ho] using ho')
  chosen := fun h o ho' => by
    rcases hc with hc | hc
    · exact h o (hc ▸ ho')
    · rw [hc] at ho'; cases ho'

/-- A state that keeps the count and the offers, with a chosen offer
whose fields agree with its message. -/
theorem Frame.of_offers {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} {s s' : Client B OFFERS OUT}
    (ha : s'.release_ahead = s.release_ahead) (ho : s'.offers = s.offers)
    (hc : ChosenFact msg c s') : Frame msg c s s' where
  ahead := ha
  facts := fun h i hi o ho' => h i hi o (by simpa [ho] using ho')
  chosen := fun _ => hc

/-- A state whose offer rows are all empty and has no chosen offer or the
same one. -/
theorem Frame.of_empty {B : Type} {OFFERS OUT : Usize} {msg : Received B → DhcpEngineSpec.Message}
    {c : DhcpEngineSpec.ClientConfig} {s s' : Client B OFFERS OUT}
    (ha : s'.release_ahead = s.release_ahead)
    (ho : ∀ j (hj : j < OFFERS.val), s'.offers.val[j]'(by simp [s'.offers.property, hj]) = none)
    (hc : s'.chosen = s.chosen ∨ s'.chosen = none) : Frame msg c s s' where
  ahead := ha
  facts := fun _ i hi o ho' => by rw [ho i hi] at ho'; cases ho'
  chosen := fun h o ho' => by
    rcases hc with hc | hc
    · exact h o (hc ▸ ho')
    · rw [hc] at ho'; cases ho'

theorem draw_spec {E : Type} {inst : Entropy E} {e : E} {r : DhcpEngineSpec.Entropy}
    (h : EntropyRel inst e r) (i u : U64) :
    ∃ x, draw inst e i u = ok x ∧ x.val = (r.bounded i.val u.val).val := by
  obtain ⟨x, hx, hv⟩ := h.bounded i u
  have hle : x.val ≤ u.val := by have := (r.bounded i.val u.val).isLt; omega
  have hng : ¬ x > u := by
    intro hg
    have := (UScalar.lt_equiv _ _).mp hg
    omega
  refine ⟨x, ?_, hv⟩
  unfold draw
  simp only [hx, bind_ok]
  split
  · rename_i hg
    exact absurd hg hng
  · rfl

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B}

/-- A push onto a queue with room appends. -/
theorem push_spec (s : Client B OFFERS OUT) (xs : List (Output B))
    (h : QueueProofs.Holds s.outputs xs) (room : xs.length < OUT.val) (o : Output B) :
    ∃ q, Client.push inst cl s o = ok { s with outputs := q } ∧
      QueueProofs.Holds q (xs ++ [o]) := by
  obtain ⟨r, q, hp, hv⟩ := QueueProofs.push_spec s.outputs xs h o
  rcases hv with ⟨_, _, hq⟩ | ⟨hfull, _, _⟩
  · exact ⟨q, by simp [Client.push, hp], hq⟩
  · omega

/-- The offer table is emptied. -/
theorem clear_offers_loop_spec :
    ∀ (k : Nat) (s : Client B OFFERS OUT) (i : Usize), OFFERS.val - i.val ≤ k →
      ∃ a : Array (Option (Offer B)) OFFERS,
        Client.clear_offers_loop s i = ok { s with offers := a } ∧
        (∀ j (hj : j < OFFERS.val), i.val ≤ j →
          a.val[j]'(by simp [a.property, hj]) = none) ∧
        (∀ j (hj : j < OFFERS.val), j < i.val →
          a.val[j]'(by simp [a.property, hj]) = s.offers.val[j]'(by simp [s.offers.property, hj])) := by
  intro k
  induction k with
  | zero =>
    intro s i hk
    have hge : ¬ i < OFFERS := by
      intro h
      have := (UScalar.lt_equiv _ _).mp h
      omega
    refine ⟨s.offers, ?_, fun j hj hij => by omega, fun _ _ _ => rfl⟩
    rw [Client.clear_offers_loop]
    simp [hge]
  | succ k ih =>
    intro s i hk
    by_cases hi : i.val < OFFERS.val
    · have hlt : i < OFFERS := (UScalar.lt_equiv _ _).mpr hi
      have hlen : i.val < s.offers.length := by scalar_tac
      obtain ⟨⟨x, back⟩, hm, hx, hback⟩ := ok_of_spec (Array.index_mut_usize_spec s.offers i hlen)
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize)
        (by scalar_tac))
      have hi1' : i1.val = i.val + 1 := by rw [hi1v]; rfl
      obtain ⟨a, ha, hnone, hkeep⟩ := ih { s with offers := Std.Array.set s.offers i none } i1
        (by omega)
      refine ⟨a, ?_, ?_, ?_⟩
      · rw [Client.clear_offers_loop]
        simp only [hlt, ↓reduceIte, hm, bind_ok, hi1, hback, core.option.Option.take]
        exact ha
      · intro j hj hij
        by_cases e : j = i.val
        · subst e
          rw [hkeep i.val hj (by omega)]
          simp
        · exact hnone j hj (by omega)
      · intro j hj hji
        rw [hkeep j hj (by omega)]
        simp only [Std.Array.set_val_eq]
        rw [List.getElem_set_ne (by omega)]
    · have hge : ¬ i < OFFERS := by
        intro h
        have := (UScalar.lt_equiv _ _).mp h
        omega
      refine ⟨s.offers, ?_, fun j hj hij => by omega, fun _ _ _ => rfl⟩
      rw [Client.clear_offers_loop]
      simp [hge]

theorem clear_offers_spec (s : Client B OFFERS OUT) :
    ∃ a : Array (Option (Offer B)) OFFERS,
      Client.clear_offers inst cl s = ok { s with offers := a, offer_count := 0#usize } ∧
      ∀ j (hj : j < OFFERS.val), a.val[j]'(by simp [a.property, hj]) = none := by
  obtain ⟨a, ha, hnone, -⟩ := clear_offers_loop_spec OFFERS.val s 0#usize (by simp)
  refine ⟨a, ?_, fun j hj => hnone j hj (by simp)⟩
  simp [Client.clear_offers, ha]

end Client

end DhcpClient
