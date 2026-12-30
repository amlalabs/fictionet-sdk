import DnsEngine.Top.Resolver.Choice
import DnsEngine.Top.Resolver.Wrong.Sample

/-! # A resolver that asks one server again and again

`ChoosesNext` refuses a resolver that starts a new round before each server was asked
(`anew_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver.Wrong

/-- Every query starts a new round. -/
def anew (_ : Slice lookup.ServerRow) (_ : Bool) (_ : U32) : Result Bool := ok true

/-- The server was asked, and another one was not. -/
def two : List lookup.ServerRow :=
  [{ server with tried := true }, { server with remote := ⟨address 54#u8, 53#u16⟩ }]

theorem anew_refuted : ¬ ChoosesNext anew := by
  intro meets
  obtain ⟨_, first, -, over, run, -, next, -⟩ := meets (row .Optional false)
    (.from two (by simp [two]; scalar_tac)) 2#u32 3000#u64
    (by decide +kernel)
  cases ok_inj over
  obtain rfl : first = some 0#usize := by
    refine ok_inj (run.symm.trans ?_)
    rw [lookup.first_next, lookup.first_next_loop.eq_def]
    simp only [lookup.is_next, (slice_index_iff _ _ _).2 (show (Slice.from two _).val[
      (0#usize).val]? = some { server with tried := true } by simp [two]), eligible_eq, bind_ok]
    simp [two, row, askable, server]
  obtain ⟨s, at_, -, fresh⟩ := next
  cases at_
  simp [two, row, endpoints, askable, server, address, Dns.Resolver.NextAddressRecommended] at fresh
  exact absurd fresh (by decide)

end DnsResolver.Wrong
