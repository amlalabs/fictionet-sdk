import DnsEngine.Top.Loaded.Reports
import DnsEngine.Top.Loaded.WrongStream

/-! # A server that reports its own zone as missing

The zone `a.` is loaded, and nothing in it. The query asks for the addresses of `a.`, and the program asked to hear of missing names. The right
reply says that `a.` has no address. This server reports `a.` itself (`own_zone_refuted`). `RepliesToEveryQuery` allows that, for it says nothing
of the name, and `AnswersWhatWasLoaded` speaks only of a name that has an address. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded.WrongReports

open Example

def server : Calls Unit :=
  { WrongStream.server 0#usize .Incomplete [] with answer := fun _ _ _ out _ => ok (.Missing origin, (), out) }

theorem own_zone_refuted : ¬ ReportsWhatIsMissing server := by
  intro reports
  obtain ⟨_, _, read, -, _, isAsked, missing⟩ :=
    reports (.zone (.made (limits := room) (udp := 0) (s := ()) trivial) origin_ok (zone := zone) (s' := ()) rfl) (on := .Udp) (ask := .Missing)
      (rustSlice_octets (Dns.Encode.message question)) (out := octets []) rfl
  cases question_read.symm.trans read
  obtain rfl := List.mem_singleton.mp isAsked
  exact missing.noZone _ (List.mem_singleton_self _) rfl (List.suffix_refl _)

end DnsLoaded.WrongReports
