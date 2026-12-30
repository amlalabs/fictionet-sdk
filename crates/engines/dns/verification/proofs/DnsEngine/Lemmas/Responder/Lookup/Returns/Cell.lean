import DnsEngine.Lemmas.Names.Anywhere
import DnsEngine.Lemmas.Responder.Lookup.Exact.Cell

/-! # `node` can read every record row -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `node` finds whether it takes a row that is in use. -/
theorem cell_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) (z : Usize) (qtype : U16) (at_ : Usize) {i : Usize} (inUse : i.val < s.records_len.val) :
    ∃ row taken, DnsEffect.Responder.Resolve.Node.At MI s z at_ qtype i row taken := by
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) i inUse
  obtain ⟨selected, selects, -⟩ := DnsResponderNames.selects_rfc qtype ((recordRows MI s)[i.val]).kind
  cases taken : (((recordRows MI s)[i.val]).zone = z) && selected with
  | false => exact ⟨_, _, .untaken inUse read selects taken⟩
  | true =>
    obtain ⟨_, octets, -⟩ := octets_ok MI hlaw s
    obtain ⟨_, view⟩ := ref_ok hlaw.stage s.arenas.stage
    exact ⟨_, _, .taken inUse read selects taken octets view (DnsEngineNames.same_name_returns ..).choose_spec⟩

end DnsResponderLookupReturns
