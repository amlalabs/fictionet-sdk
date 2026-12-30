import DnsEngine.Lemmas.Resolver.Room
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Retry.Spend

/-! # `finish` and `spend` keep the room -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog

variable {L S A C Q P X : Usize} {m : Nat} {s s' : Dns L S A C Q P X}

/-- `finish` stores its failure in the place the lookup kept. -/
theorem finish_room {at_ : Usize} {why : Failure} (h : Room m 0 s)
    (hat : at_.val < s.lookups.count.val) (run : tick.Dns.finish s at_ why = ok s') :
    Room m 0 s' := by
  match (DnsEffect.Tick.finish_effect s s' at_ why).mp run with
  | .outside .. => exact h
  | .failed (credits := credits) (find := find) (read := read) (cost := cost) (remove := remove) (release := release)
      (drop := drop) (enqueue := enqueue) .. =>
    refine Room.enqueue (h.leaves ⟨hat, find⟩ read remove ?_ (drop_where_shorter _ drop)) enqueue
    have hsub := UScalar.sub_equiv s.client_credits credits
    rw [release] at hsub
    simp only [Result.match.ok] at hsub
    dsimp only [held]
    omega

/-- `spend` pays two credits for its unit of work. -/
theorem spend_room {at_ slot : Usize} (h : Room m 0 s) (hp : LivePos s at_ slot)
    (run : retry.Dns.spend s slot = ok s') : Room m 0 s' := by
  cases (DnsEffect.Retry.spend_effect s s' slot).mp run with
  | spent read _ take charge => exact h.spent hp read (u32_pred take) charge
  | idle => exact h

end DnsResolverRoom
