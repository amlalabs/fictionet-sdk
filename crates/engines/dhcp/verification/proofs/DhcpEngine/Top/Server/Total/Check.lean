import DhcpEngine.Top.Server.Total.Rfc
import DhcpEngine.Top.Server.Check

/-! # Concrete witnesses for the panic-freedom acceptance test

The witness is `DhcpServerCheck`'s: a server `Builder::build_in` makes of one
pool and one stored binding, run through one real `step`.

The mutant `mutStep` is `Server::step` that measures the time passed with no test that the reading
is not before the last one. `refutes_backwards`: a reading before the last one is then a
subtraction below zero, a panic, so the statement fails for it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerTotalCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `Server::step` without the test `now < now_ms`. -/
def mutStep (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (time : fictionet_core.Time) :
    Result (Bool × server.Server M B O D Pl J Po Va Pa Cl Cs Su) := do
  let config ← server.Kept.view inst s.kept
  let now ← fictionet_core.Time.as_millis time
  let elapsed ← now - s.state.now_ms
  let (offers, back) ← inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s.state.offers
  let (offers_len, offers) ← server.table.drop_offers offers s.state.offers_len now
  let (declined, back1) ←
    inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.state.declined
  let now_s ← now / 1000#u64
  let (declined_len, declined) ←
    server.table.drop_declined declined s.state.declined_len now_s config.rules.decline_probation_s
  ok (true, { s with state := { s.state with
    now_ms := now, offers_len, declined_len, offers := back offers, declined := back1 declined } })

/-- A step without the clock test panics on the server `build_in` makes: the statement fails for
it. -/
theorem refutes_backwards : ¬ (srvRunsTotal @mutStep) := by
  intro h
  obtain ⟨-, -, returns, -⟩ := h mem lawful sample ⟨1000000#u64⟩ arenas s0 build_ok 0 (fun _ => s0)
    (fun _ => true) (fun _ => ⟨0#u64⟩) (fun _ => true) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Silent)
    (fun _ => Slice.new U8) rfl (by intro i hi; omega)
  obtain ⟨r, run⟩ := returns ⟨0#u64⟩
  obtain ⟨config, -, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
  obtain ⟨now, read, run⟩ := DhcpServerEffect.bind_ok_iff.1 run
  obtain ⟨elapsed, less, -⟩ := DhcpServerEffect.bind_ok_iff.1 run
  obtain ⟨_, same, zero⟩ := Machines.as_millis_spec ⟨0#u64⟩
  cases DhcpEffect.ok_inj (read.symm.trans same)
  have := DhcpEffect.sub_val less
  rw [holds.now] at this
  simp at zero this
  omega

end DhcpServerTotalCheck
