import DnsEngine.Top.Loaded.Broken
import DnsEngine.Top.Loaded.FromLoads

/-! # The server that runs says what is wrong with a message -/

open DnsResponderRun

set_option autoImplicit false

namespace DnsLoaded

variable {M Z R B O S X : Type} {MI : fictionet_engine_dns.responder.Memory M Z R B O S X}

/-- Whatever a program loaded, a message that does not decode is told the error, in a buffer of any length. -/
theorem engine_says_what_is_wrong (hlaw : DnsResponderArena.MemoryLawful MI) : SaysWhatIsWrong (engine MI) := by
  intro _ _ _ _ given _ _ _ _ _ _ _ _ isQuery isOut run broken
  have held := tables hlaw given
  obtain ⟨_, good, rfl⟩ := held.good
  obtain ⟨reply, encodes, error, sets, unchecked, short⟩ := (replies_of_good hlaw good isQuery.short isOut.short run).undecoded _ broken
  exact ⟨_, reply, held.serves, encodes, error, sets, unchecked, short⟩

end DnsLoaded
