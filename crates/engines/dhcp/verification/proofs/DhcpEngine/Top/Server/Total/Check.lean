import DhcpEngine.Top.Server.Total.Rfc
import DhcpEngine.Top.Server.Check

/-! # Concrete witnesses for the panic-freedom acceptance test

The witness is `DhcpServerCheck`'s: a server `Server::new` makes from one
pool and one restored binding, run through one real `tick`.

The mutant `mutTick` is `Server::tick` without its first test (that the
milliseconds passed fit before `LIMIT`): it adds the milliseconds to the
clock unchecked. `refutes_overflow`: on the state `Server::new` returns, a
`tick` of 2^64 - 1 milliseconds overflows the clock, a panic, so the
statement fails for it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerTotalCheck

variable {M B O D Pl J : Type}

/-- `Server::tick` without the test `elapsed_ms > LIMIT - now_ms`. -/
def mutTick (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (elapsed_ms : U64) : Result (Bool × server.Server M B O D Pl J) := do
  let now ← s.now_ms + elapsed_ms
  let (so, back) ← inst.coreconvertAsMutSelf_OffersSliceOfferInst.as_mut s.arenas.offers
  let (i2, s1) ← server.table.drop_offers so s.offers_len now
  let (s2, back1) ← inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst.as_mut s.arenas.declined
  let i3 ← now / 1000#u64
  let (i4, s3) ← server.table.drop_declined s2 s.declined_len i3 s.config.decline_probation_s
  ok (true,
    { s with
      now_ms := now
      offers_len := i2
      declined_len := i4
      arenas := { s.arenas with offers := back s1, declined := back1 s3 } })

/-- A tick without the clock test panics on the state `Server::new` returns:
the statement fails for it. -/
theorem refutes_overflow : ¬ (srvRunsTotal @mutTick) := by
  intro h
  obtain ⟨-, -, htick, -⟩ := h mem (lawful _) (lawful _) (lawful _) (lawful _) (lawful _) cfg arenas0 1000#u64 restored0 s0
    new_ok 0 (fun _ => s0) (fun _ => true) (fun _ => 0#u64) (fun _ => true) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Silent)
      (fun _ => Slice.new U8) rfl
    (by intro i hi; omega)
  obtain ⟨r, hr⟩ := htick 18446744073709551615#u64
  unfold mutTick at hr
  obtain ⟨z, hz, -⟩ := DhcpEncode.bind_eq_ok hr
  have he := UScalar.add_equiv s0.now_ms 18446744073709551615#u64
  rw [hz] at he
  have hnow : s0.now_ms.val = 1000 := rfl
  have hbig : (18446744073709551615#u64).val = 18446744073709551615 := rfl
  have h1 := he.1
  rw [hnow, hbig] at h1
  simp at h1

end DhcpServerTotalCheck
