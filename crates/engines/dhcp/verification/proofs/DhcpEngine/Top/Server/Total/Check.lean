import DhcpEngine.Top.Server.Total.Rfc
import DhcpEngine.Top.Server.Check

/-! # Concrete witnesses for the panic-freedom acceptance test

The witness is `DhcpServerCheck`'s: a server `Builder::build_in` makes of one
pool and one stored binding, run through one real `tick`.

The mutant `mutTick` is `Server::tick` without its first test (that the
milliseconds passed fit before `LIMIT`): it adds the milliseconds to the
clock unchecked. `refutes_overflow`: on the server `build_in` makes, a
`tick` of 2^64 - 1 milliseconds overflows the clock, a panic, so the
statement fails for it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerTotalCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `Server::tick` without the test `elapsed_ms > LIMIT - now_ms`. -/
def mutTick (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (elapsed_ms : U64) :
    Result (Bool × server.Server M B O D Pl J Po Va Pa Cl Cs Su) := do
  let config ← server.Kept.view inst s.kept
  let now ← s.state.now_ms + elapsed_ms
  let (offers, back) ← inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s.state.offers
  let (offers_len, offers) ← server.table.drop_offers offers s.state.offers_len now
  let (declined, back1) ←
    inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.state.declined
  let now_s ← now / 1000#u64
  let (declined_len, declined) ←
    server.table.drop_declined declined s.state.declined_len now_s config.rules.decline_probation_s
  ok (true, { s with state := { s.state with
    now_ms := now, offers_len, declined_len, offers := back offers, declined := back1 declined } })

/-- A tick without the clock test panics on the server `build_in` makes: the statement fails for
it. -/
theorem refutes_overflow : ¬ (srvRunsTotal @mutTick) := by
  intro h
  obtain ⟨-, -, tick, -⟩ := h mem lawful sample 1000#u64 arenas s0 build_ok 0 (fun _ => s0)
    (fun _ => true) (fun _ => 0#u64) (fun _ => true) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Silent)
    (fun _ => Slice.new U8) rfl (by intro i hi; omega)
  obtain ⟨r, run⟩ := tick 18446744073709551615#u64
  obtain ⟨config, -, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
  obtain ⟨now, sum, -⟩ := DhcpServerEffect.bind_ok_iff.1 run
  have value := DhcpEffect.add_val sum
  rw [holds.now] at value
  have := now.hBounds
  simp at value this
  omega

end DhcpServerTotalCheck
