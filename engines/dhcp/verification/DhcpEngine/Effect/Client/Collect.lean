import FictionetEngineDhcp.Groups.Client_collect
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Build

/-! # `Client::collect`, the one place proofs read it

Form: Run + iff (`CollectRun`, `collect_effect`).

`collect` writes the offer (the message, its server and whether it is
acceptable) to row `offer_count` when a row is free and counts it
(`CollectRow`), and opens the collection window, `collect_milliseconds`
from now, when none is running. `collect_effect` states a run as
`CollectRun`. It is the only proof that unfolds `Client.collect`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The offer rows and their count after `collect` writes the offer. -/
inductive CollectRow (c : Client B M V D W S OFFERS OUT) (m : Received B) (server : U32)
    (acc : Bool) : Usize × Array (Option (Offer B)) OFFERS → Prop
  | written {o : Option (Offer B)} {back : Option (Offer B) → Array (Option (Offer B)) OFFERS}
      {a : Array (Option (Offer B)) OFFERS} {k : Usize}
      (room : c.offer_count < OFFERS)
      (slot : Array.index_mut_usize c.offers c.offer_count = ok (o, back))
      (write : Array.update (back o) c.offer_count
        (some (DhcpBuild.offer m server acc)) = ok a)
      (count : c.offer_count + 1#usize = ok k) :
      CollectRow c m server acc (k, a)
  | full (full : ¬ c.offer_count < OFFERS) : CollectRow c m server acc (c.offer_count, c.offers)

/-- A run of `Client::collect`: one constructor per outcome. -/
inductive CollectRun (c : Client B M V D W S OFFERS OUT) (m : Received B) (server : U32)
    (acc : Bool) : Client B M V D W S OFFERS OUT → Prop
  | opened {k : Usize} {a : Array (Option (Offer B)) OFFERS} {t : U64}
      (row : CollectRow c m server acc (k, a)) (idle : c.choose_at = none)
      (window : c.now + c.config.collect_milliseconds = ok t) :
      CollectRun c m server acc { c with choose_at := some t, offer_count := k, offers := a }
  | running {k : Usize} {a : Array (Option (Offer B)) OFFERS} {x : U64}
      (row : CollectRow c m server acc (k, a)) (open_ : c.choose_at = some x) :
      CollectRun c m server acc { c with choose_at := some x, offer_count := k, offers := a }

/-- The effect lemma of `Client::collect`. -/
theorem collect_effect (c c' : Client B M V D W S OFFERS OUT) (m : Received B) (server : U32)
    (acc : Bool) :
    Client.collect asRef cl inst c m server acc = ok c' ↔ CollectRun c m server acc c' := by
  unfold Client.collect
  constructor
  · intro h
    obtain ⟨u, -, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨k, a⟩, hr, h⟩ := bind_eq_ok.mp h
    have row : CollectRow c m server acc (k, a) := by
      by_cases hlt : c.offer_count < OFFERS
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hr
        obtain ⟨⟨o, back⟩, hs, hr⟩ := bind_eq_ok.mp hr
        obtain ⟨a', hw, hr⟩ := bind_eq_ok.mp hr
        obtain ⟨k', hk, hr⟩ := bind_eq_ok.mp hr
        rw [← ok_inj hr]
        exact .written hlt hs hw hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at hr
        rw [← ok_inj hr]
        exact .full hlt
    cases hch : c.choose_at with
    | none =>
      rw [hch] at h
      obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
      rw [← ok_inj h]
      exact .opened row hch ht
    | some x =>
      rw [hch] at h
      rw [← ok_inj h]
      exact .running row hch
  · have hassert : massert ((¬ (c.offer_count < OFFERS)) || (c.offer_count < OFFERS)) = ok () := by
      by_cases hlt : c.offer_count < OFFERS <;> simp [massert, hlt]
    intro run
    cases run with
    | @opened k a t row hch ht =>
      refine bind_eq_ok.mpr ⟨_, hassert, bind_eq_ok.mpr ⟨(k, a), ?_, ?_⟩⟩
      · cases row with
        | written hlt hs hw hk =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hw, bind_eq_ok.mpr ⟨_, hk, rfl⟩⟩⟩
        | full hlt => rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      · rw [hch]
        exact bind_eq_ok.mpr ⟨_, ht, rfl⟩
    | @running k a x row hch =>
      refine bind_eq_ok.mpr ⟨_, hassert, bind_eq_ok.mpr ⟨(k, a), ?_, ?_⟩⟩
      · cases row with
        | written hlt hs hw hk =>
          rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, hw, bind_eq_ok.mpr ⟨_, hk, rfl⟩⟩⟩
        | full hlt => rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      · simp only [hch, uncurry_apply_pair]

end DhcpEffect
