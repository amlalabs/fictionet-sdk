import DhcpEngine.Top.Server.Check
import DhcpEngine.Top.Server.Should.Rfc

/-! # The refutation for the server's SHOULDs

The memory of `DhcpServerCheck.arenas` has one offer row, which no offer was written to: held until
0 ms, a hold long over. The server `s0` that `Builder::build_in` makes on it holds no offer.

The mutant `keepStep` is a `step` that keeps that row as held. `refutes_keep`: the RFC statement
fails for it, since after the `step` the address of that row is on record as offered although no offer
held for it was held past the clock (`Dhcp.OfferReclaimShould`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerShouldCheck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The mutant: a `step` that keeps the offer row of the memory as held. -/
def keepStep (_inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.Server M B O D Pl J Po Va Pa Cl Cs Su) (_time : fictionet_core.Time) :
    Result (Bool × server.Server M B O D Pl J Po Va Pa Cl Cs Su) :=
  ok (true, { s with state := { s.state with offers_len := 1#usize } })

/-- RFC 2131 section 3.1 step 2: a server whose `step` keeps an offer whose hold has ended breaks the
statement on the one-step run from `s0`. -/
theorem refutes_keep : ¬ (srvShouldsRfc @keepStep) := by
  intro h
  have run := h mem lawful sample ⟨1000000#u64⟩ arenas s0 build_ok 1
    (fun i => if i = 0 then s0 else { s0 with state := { s0.state with offers_len := 1#usize } })
    (fun _ => true) (fun _ => ⟨0#u64⟩) (fun _ => true) (fun _ => Slice.new U8)
    (fun _ => DhcpAddress.unspecified) (fun _ => Slice.new U8) (fun _ => .Silent)
    (fun _ => Slice.new U8) rfl (by intro i hi; obtain rfl : i = 0 := (by omega); rfl) 0 (by omega)
  have keep := run.1 rfl rfl (srvAddr offer.address) (by simp [holds.offers_len])
  simp [mem, holds.offers, arenas, Slice.from_val] at keep

end DhcpServerShouldCheck
