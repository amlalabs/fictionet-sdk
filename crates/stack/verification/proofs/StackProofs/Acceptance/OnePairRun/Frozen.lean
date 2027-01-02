import StackProofs.Acceptance.OnePairRun.Dials

/-! # A host whose initial sequence number stands still

The host of `dials` dials the same pair 10 s later and gives the SYN the number of time 0 again. -/

open TcpProtoSpec TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow TcpProtoSpec.EndpointSatisfiable

set_option autoImplicit false

namespace StackAccept.OnePair

def frozen : List (Entry Unit) :=
  [.user 10000 (.openActive none false none), .sourceSelected 10000 (.v4 0x0a000001#32), .sent (sent 10000 2048 synOctets synOptions) sendMore]

/-- Its number is the one that `dials` had. -/
theorem same_number : (sndState agreed (proj frozen)).iss = (sndState agreed (proj dials)).iss := by decide +kernel

/-- **The rule for the clock refuses it.** -/
theorem frozen_refused : ¬ IsnClockDrivenOk exNet (config 669149199 0) agreed frozen false := fun isn =>
  absurd ((isn rfl (frozen.take 2, .sent (sent 10000 2048 synOctets synOptions) sendMore) (by simp [frozen, prefixes, prefixesAux])).near
    (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

end StackAccept.OnePair

#print axioms StackAccept.OnePair.same_number
#print axioms StackAccept.OnePair.frozen_refused
