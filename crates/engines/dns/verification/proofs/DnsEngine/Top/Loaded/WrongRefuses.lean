import DnsEngine.Top.Loaded.Refuses
import DnsEngine.Top.Loaded.WrongErrors

/-! # Servers that do not say that they have no answer

The program loads no zone, and the query asks for the addresses of `a.`. Each server below gives it a reply without records. One says that all
is well (`empty_refuted`), one that it failed (`failing_refuted`), and one that there is no such name (`missing_refuted`). The last one refuses
the query, though the program blocked `a.` (`unblocked_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongRefuses

open Example WrongErrors

/-- What the statement says of the RCODE that the server sends. -/
theorem code_of {code : Fin (2 ^ 4)} {loads : Loads} (given : Given (server code) room 512 loads ()) (none : loads.zones = [])
    (refuses : RefusesWhatItDoesNotGive (server code)) :
    (IsBlocked loads question.question[0] → code.val = Dns.Rcode.nxDomain) ∧
      (¬ IsBlocked loads question.question[0] → code.val = Dns.Rcode.refused) := by
  obtain ⟨_, _, _, _, allowed, codes⟩ := refuses given (on := .Udp) (ask := .Never) (rustSlice_octets _) (rustSlice_octets []) rfl question_read rfl
    nofun rfl (.outside (by simp [none]))
  rwa [read_code allowed] at codes

/-- Without a block, only REFUSED will do. -/
theorem other_refuted {code : Fin (2 ^ 4)} (other : code.val ≠ Dns.Rcode.refused) : ¬ RefusesWhatItDoesNotGive (server code) := fun refuses =>
  other ((code_of (loads := ⟨[], [], []⟩) (.made trivial) rfl refuses).2 fun is => nomatch is.blocked)

theorem empty_refuted : ¬ RefusesWhatItDoesNotGive (server 0) := other_refuted (by decide)

theorem failing_refuted : ¬ RefusesWhatItDoesNotGive (server 2) := other_refuted (by decide)

theorem missing_refuted : ¬ RefusesWhatItDoesNotGive (server 3) := other_refuted (by decide)

theorem unblocked_refuted : ¬ RefusesWhatItDoesNotGive (server 5) := fun refuses => by
  have given : Given (server 5) room 512 ⟨[], [], [origin]⟩ () := .blocked (loads := ⟨[], [], []⟩) (s := ()) (.made trivial) origin_ok rfl
  have blocked : IsBlocked ⟨[], [], [origin]⟩ question.question[0] :=
    ⟨by decide, by decide, origin, List.mem_singleton_self _, by decide +kernel⟩
  exact absurd ((code_of given rfl refuses).1 blocked) (by decide)

end DnsLoaded.WrongRefuses
