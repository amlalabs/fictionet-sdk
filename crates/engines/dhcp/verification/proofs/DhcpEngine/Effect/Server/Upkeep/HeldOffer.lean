import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.server_upkeep_held_offer_loop
import CoreProofs.Lemmas.Loop.For

/-! # `upkeep::held_offer`, the one place proofs read it

`held_offer rows len now_ms pool key`: returns the address of the first live
offer below `len` on `pool` whose key matches `key`, or `none`.

Form: search loop (`Loop.LoopFirst` via `Loop.loopSearch_iff`).
`held_offer_effect` is the only proof that unfolds `server.upkeep.held_offer`
or `server.upkeep.held_offer_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerUpkeep

/-- Row `i` matches `pool`, `now_ms`, and `key`. -/
inductive HeldOfferHit (rows : Slice server.Offer) (now_ms : U64) (pool : Usize)
    (key : server.Key) : Usize → Option U32 → Prop
  | hit {i : Usize} {o : server.Offer}
      (read : Slice.index_usize rows i = ok o)
      (on_pool : o.pool = pool)
      (live : now_ms < o.held_until_ms)
      (same_key : server.table.same_key o.key key = ok true) :
      HeldOfferHit rows now_ms pool key i (some (num o.address))

/-- Row `i` is not a live offer for `key` on `pool`. -/
inductive HeldOfferSkip (rows : Slice server.Offer) (now_ms : U64) (pool : Usize)
    (key : server.Key) : Usize → Prop
  | not_live_pool {i : Usize} {o : server.Offer}
      (read : Slice.index_usize rows i = ok o)
      (mismatch : ¬ (o.pool = pool ∧ now_ms < o.held_until_ms)) :
      HeldOfferSkip rows now_ms pool key i
  | other_key {i : Usize} {o : server.Offer}
      (read : Slice.index_usize rows i = ok o)
      (on_pool : o.pool = pool)
      (live : now_ms < o.held_until_ms)
      (diff_key : server.table.same_key o.key key = ok false) :
      HeldOfferSkip rows now_ms pool key i

private theorem held_offer_loop_effect (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key) :
    ∀ start r,
      server.upkeep.held_offer_loop rows len now_ms pool key start = ok r ↔
        Loop.LoopFirst len (HeldOfferSkip rows now_ms pool key)
          (HeldOfferHit rows now_ms pool key) none start r := by
  apply Loop.loopSearch_iff
    (fun i => server.upkeep.held_offer_loop rows len now_ms pool key i)
    len (HeldOfferSkip rows now_ms pool key) (HeldOfferHit rows now_ms pool key) none
  · intro i r hge
    rw [server.upkeep.held_offer_loop]
    have hnot : ¬ (i < len) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro i i1 r hlt hi1
    have hlt' : i < len := (UScalar.lt_equiv _ _).2 hlt
    rw [server.upkeep.held_offer_loop]
    simp only [hlt', ↓reduceIte, DhcpAddress.to_bits_eq, bind_ok]
    constructor
    · intro h
      obtain ⟨o, ho, h⟩ := Library.bind_eq_ok.1 h
      by_cases hcond : o.pool = pool ∧ now_ms < o.held_until_ms
      · have hb : ((decide (o.pool = pool)) && (decide (now_ms < o.held_until_ms))) = true := by
          simp [hcond.1, hcond.2]
        simp only [hb, ↓reduceIte] at h
        obtain ⟨sk, hsk, h⟩ := Library.bind_eq_ok.1 h
        cases sk with
        | true =>
          simp only [↓reduceIte] at h
          cases Library.ok_inj h
          exact Or.inl (.hit ho hcond.1 hcond.2 hsk)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok] at h
          exact Or.inr ⟨.other_key ho hcond.1 hcond.2 hsk, h⟩
      · have hb : ((decide (o.pool = pool)) && (decide (now_ms < o.held_until_ms))) = false := by
          by_cases h1 : o.pool = pool
          · have h2 : ¬ (now_ms < o.held_until_ms) := fun h2 => hcond ⟨h1, h2⟩
            simp [h2]
          · simp [h1]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok] at h
        exact Or.inr ⟨.not_live_pool ho hcond, h⟩
    · rintro (hh | ⟨hs, hrest⟩)
      · match hh with
        | .hit (o := o) (read := ho) (on_pool := hp) (live := hl) (same_key := hsk) .. =>
          have hb : ((decide (o.pool = pool)) && (decide (now_ms < o.held_until_ms))) = true := by
            simp [hp, hl]
          rw [ho, bind_ok]
          simp only [hb, ↓reduceIte, hsk, bind_ok]
      · match hs with
        | .not_live_pool (o := o) (read := ho) (mismatch := hmis) .. =>
          have hb : ((decide (o.pool = pool)) && (decide (now_ms < o.held_until_ms))) = false := by
            by_cases h1 : o.pool = pool
            · have h2 : ¬ (now_ms < o.held_until_ms) := fun h2 => hmis ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
          rw [ho, bind_ok]
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok, hrest]
        | .other_key (o := o) (read := ho) (on_pool := hp) (live := hl) (diff_key := hsk) .. =>
          have hb : ((decide (o.pool = pool)) && (decide (now_ms < o.held_until_ms))) = true := by
            simp [hp, hl]
          rw [ho, bind_ok]
          simp only [hb, ↓reduceIte, hsk, bind_ok, Bool.false_eq_true, hi1, hrest]

/-- The effect lemma of `upkeep::held_offer`. -/
theorem held_offer_effect (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key) (r : Option U32) :
    server.upkeep.held_offer rows len now_ms pool key = ok r ↔
      Loop.LoopFirst len (HeldOfferSkip rows now_ms pool key)
        (HeldOfferHit rows now_ms pool key) none 0#usize r :=
  held_offer_loop_effect rows len now_ms pool key 0#usize r

end DhcpServerUpkeep
