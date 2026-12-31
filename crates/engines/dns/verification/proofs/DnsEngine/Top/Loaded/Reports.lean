import DnsEngine.Top.Loaded.Stream

/-! # A name that `answer` reports missing was not loaded

A program that asks to hear of missing names looks them up elsewhere and loads what it finds. If the server reported a name that is there, the
program would do so again and again, and the client would have no reply. So a name that is reported is missing for the query (`Lacks`), over UDP and
over TCP (`ReportsWhatIsMissing`).

`KeepsEveryQuery` says the same of `serve`. `RepliesToEveryQuery` says that a name is reported only to a program that asked for it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

/-- Whatever was loaded, a name that `answer` reports is missing for the query. -/
def ReportsWhatIsMissing {S : Type} (server : Calls S) : Prop :=
  ∀ {limits : responder.Limits} {udp : Nat} {loads : Loads} {s : S}, Given server limits udp loads s →
  ∀ {on : responder.Transport} {query out out' : Slice U8} {ask : responder.Ask} {missing : names.Name} {s' : S},
    RustSlice query → server.answer s on query out ask = ok (.Missing missing, s', out') → Lacks loads udp (wireOf query.val) (nameOf missing)

end DnsLoaded
