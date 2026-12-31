import DnsEngine.Effect.Responder.Rate.Reply
import DnsEngine.Top.Rate.Limits

/-! # A rate limit that was just made

`build` checks the settings and frees every row. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open responder.rate (Account Config)
open DnsEffect DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

private theorem build_loop_spec (rows : Slice Account) («at» : Usize) (freed : ∀ i < «at».val, ∀ row, rows.val[i]? = some row → row = Account.EMPTY) :
    responder.rate.builder.Builder.build_loop rows «at» ⦃ after => after.val.length = rows.val.length ∧ ∀ row ∈ after.val, row = Account.EMPTY ⦄ := by
  rw [responder.rate.builder.Builder.build_loop]
  split
  · step*
    grind
  · refine (WP.spec_ok _).mpr ⟨rfl, fun row member => ?_⟩
    obtain ⟨i, there⟩ := List.mem_iff_getElem?.mp member
    exact freed i (by grind) row there
termination_by rows.val.length - «at».val
decreasing_by all_goals scalar_tac

/-- `build` answers as the docs of `Builder` say, and the rate limit that it makes has no account. -/
theorem build_ok {T : Type} {ref : core.convert.AsRef T (Slice Account)} {put : core.convert.AsMut T (Slice Account)}
    (lawful : DnsResponderArena.Lawful ref put) (settings : Config) {accounts : T} {table : Slice Account} (reads : ref.as_ref accounts = ok table) :
    match outOfRange settings table.length with
    | none => ∃ s rows, responder.rate.builder.Builder.build ref put ⟨settings, accounts⟩ = ok (.Ok s) ∧ Has ref settings s rows 0 ∧
        rows.length = table.length ∧ ∀ row ∈ rows, row.turn.val = 0
    | some why => responder.rate.builder.Builder.build ref put ⟨settings, accounts⟩ = ok (.Err why) := by
  obtain ⟨table', back, view⟩ := lawful accounts
  obtain rfl := Lib.ok_inj (reads.symm.trans view.as_ref)
  obtain ⟨rows, freed, same, empty⟩ := Lib.ok_of_spec (build_loop_spec table 0#usize (by simp))
  have has : Has ref settings ⟨settings, back rows, 0#u64⟩ rows.val 0 := ⟨rfl, ⟨rows, view.write_back rows (by simpa using same), rfl⟩, rfl,
    fun row member used => absurd (by simp [empty row member, Account.EMPTY]) used⟩
  simp [outOfRange, responder.rate.builder.Builder.build, view.as_mut, freed, core.slice.Slice.is_empty,
    responder.rate.builder.WINDOW_S_LEAST, responder.rate.builder.WINDOW_S_MOST, responder.rate.builder.SLIP_MOST,
    responder.rate.builder.IPV4_PREFIX_BITS_MOST, responder.rate.builder.IPV6_PREFIX_BITS_MOST]
  split_ifs <;> simp
  exact ⟨_, has, same, fun row member => by simp [empty row member, Account.EMPTY]⟩

end DnsRate
