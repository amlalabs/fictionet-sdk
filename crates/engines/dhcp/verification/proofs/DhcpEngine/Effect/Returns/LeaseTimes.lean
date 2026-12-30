import DhcpEngine.Effect.Returns.Vendor

/-! # Lease timers fit even when the packet views disagree -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open DhcpEngineValues

theorem times_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (h : Clock c) (a : U32) (f : Facts) :
    Returns (Client.times read cl inst c a f) := by
  unfold Client.times
  cases f.lease_time with
  | none => exact ⟨_, rfl⟩
  | some d =>
    cases f.server_id with
    | none => simp [lease_at_least_eq, Returns]
    | some server =>
      simp only [lease_at_least_eq, host_address_spec, usable_spec, bind_ok]
      split
      · split
        · let dur := leaseAtLeast d c.config.lease_seconds_min
          obtain ⟨exp, he, ev⟩ := deadline_spec 0#u64 dur (by rw [U64.max_eq]; decide)
          obtain ⟨g, hg, gv⟩ := relative_timer_spec dur f.renewal 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨k, hk, kv⟩ := relative_timer_spec dur f.rebinding 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨x, hx, xv⟩ := relative_timer_spec dur none 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨y, hy, yv⟩ := relative_timer_spec dur none 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨lr⟩ := lease_timers_spec g k x y exp
          have fits {o : Option U64} (bound : ∀ t, o = some t → t.val ≤ 1000 * 4294967295) :
              Returns (after c.request_at o) := by
            obtain ⟨r, run, -⟩ := after_spec c.request_at o (by
              intro t ht
              have := bound t ht
              have := h.request
              rw [U64.max_eq]; omega)
            exact ⟨r, run⟩
          have endFits := fits (relative_end_le dur exp ev)
          have one : Returns (after c.request_at lr.r1) := by
            rcases lr.r1_source with eq | eq | eq <;> rw [eq]
            · exact fits (rel_timer_le dur f.renewal _ _ (.inl ⟨rfl, rfl⟩) g gv)
            · exact fits (rel_timer_le dur none _ _ (.inl ⟨rfl, rfl⟩) x xv)
            · exact endFits
          have two : Returns (after c.request_at lr.r2) := by
            rcases lr.r2_source with eq | eq | eq <;> rw [eq]
            · exact fits (rel_timer_le dur f.rebinding _ _ (.inr ⟨rfl, rfl⟩) k kv)
            · exact fits (rel_timer_le dur none _ _ (.inr ⟨rfl, rfl⟩) y yv)
            · exact endFits
          obtain ⟨t1, h1⟩ := one
          obtain ⟨t2, h2⟩ := two
          obtain ⟨e, h3⟩ := endFits
          rw [he, bind_ok, hg, bind_ok, hk, bind_ok, hx, bind_ok, hy, bind_ok, lr.result, bind_ok]
          simp only [uncurry_apply_pair, h1, h2, h3, DhcpAddress.from_bits_eq, bind_ok]
          exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩

theorem fuzz_returns (read : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (inst : Memory M B O Q V W S) (draws : Draws source)
    (s : State) (e : E) (f : Facts) (t : Times) :
    Returns (Client.fuzz read cl inst source s e f t) := by
  have run := fun r => (fuzz_effect read cl inst source s e f t r).mpr
  cases ha : t.t1 with
  | none => exact ⟨_, run _ (.unset (.inl ha))⟩
  | some a =>
  cases hb : t.t2 with
  | none => exact ⟨_, run _ (.unset (.inr (.inl hb)))⟩
  | some b =>
  cases hd : t.expires with
  | none => exact ⟨_, run _ (.unset (.inr (.inr hd)))⟩
  | some d =>
    have shift : ∃ x, FuzzAmount source s e (fuzzRadius a b d) x ∧
        x.val ≤ fuzzRadius a b d := by
      by_cases zero : fuzzRadius a b d = 0
      · exact ⟨_, .still zero, by scalar_tac⟩
      obtain ⟨i, hi⟩ := word64 (fuzzRadius a b d - 1) (by unfold fuzzRadius; scalar_tac)
      obtain ⟨x, rand⟩ := draws.bounded e s.entropy_index i
      exact ⟨_, .drawn i _ zero hi (draw_of_bounded rand), by have := drawn_le x i; omega⟩
    obtain ⟨x, amount, size⟩ := shift
    unfold fuzzRadius at size
    obtain ⟨u, hu⟩ := word64 (a.val + fuzzedBy f.renewal x)
      (by cases f.renewal <;> simp only [fuzzedBy] <;> scalar_tac)
    obtain ⟨v, hv⟩ := word64 (b.val + fuzzedBy f.rebinding x)
      (by cases f.rebinding <;> simp only [fuzzedBy] <;> scalar_tac)
    exact ⟨_, run _ (.fuzzed a b d x u v ha hb hd amount hu hv)⟩

end DhcpReturns
