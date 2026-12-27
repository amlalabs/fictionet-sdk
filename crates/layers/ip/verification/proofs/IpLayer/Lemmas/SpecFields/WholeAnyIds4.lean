import RfcFormIpHostAnyIds4

/-! # The whole host with the IPv4 Identification rule left out

`wholeAnyIds4`: `whole` with the runs of `HostStepAnyIds4`. The proofs about IP
work on it, for no other rule reads the IPv4 datagrams sent. Every log a
related state reaches meets the rule the host keeps in its place, so the
theorems at the top name `wholeExceptIds4` (`IpLayer.Lemmas.Id4.DrawsRun`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

open Machines

/-- `whole`, its runs those of `HostStepAnyIds4`: below, above, up, down and
time are `whole`'s. -/
def wholeAnyIds4 (H : Hosts) (ch : Choices) : Rfc Ev Below Up FromTransport Down :=
  { whole H ch with
    Allowed := fun log => ∃ q, Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀) (HostStepAnyIds4 H ch) log q
    Finished := fun log =>
      (∃ q, Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀) (HostStepAnyIds4 H ch) log q ∧
          q.owed = [] ∧ q.reasm = [] ∧ q.held = none) ∧
        ∀ pre e post q t, log = pre ++ e :: post →
          Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀) (HostStepAnyIds4 H ch) pre q →
          (whole H ch).time e = some t → ¬ q.Overdue t
    controlOnly := fun log b => ∀ q, Rfc.Runs (fun q₀ => State.Initial q₀ ∧ H.Start q₀)
      (HostStepAnyIds4 H ch) log q → controlOnly (H.now q) log b }

end FictionetSpec.Ip.Host.Whole
