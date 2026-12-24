import LayerIpAcceptance.Runs.Arrive6
import StackProofs.Top.Glue.PollReassemblyDrop

/-! # Why the host drops an IPv6 reassembly

Its fragments mix CE with Not-ECT, one ends past the last, the packet has more than 65,535 octets, or the
packet asks for a message and the ring of owed messages is full. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the native code reads of the fragments is a reason of the rules to drop them. -/
theorem droppable6_of {k : Key} {r : Reassembly} (six : ∃ s d i, k = .v6 s d i)
    (why : (¬ ∃ code, ReassemblyEcn r.fragments code) ∨
      ∃ f ∈ r.fragments, f.more = false ∧ ∃ g ∈ r.fragments, f.finish < g.finish) : Droppable6 k r :=
  fun _ _ _ held left => ⟨r, held, six, .inr why, left⟩

/-- A reassembly whose packet asks for a message is dropped when the ring of owed messages is full. -/
theorem reasmDrop6_unroomed {cfg : HostConfig} {q : Whole.State} {r : Reassembly} {n code : Nat} {z : Zero}
    {body full : List UInt8} (finished : Finished r n z) (bytes : Reassembles r.fragments n body)
    (ecn : ReassemblyEcn r.fragments code) (whole : full = rebuildEcn6 z body code) (ring : q.ring ≤ q.owed.length)
    (asks : EchoRequest6 cfg full ∨ ∃ e, Stops6 cfg full e) : ReasmDrop6 cfg q r :=
  .inr (.inr ⟨n, z, finished, .inr ⟨body, code, bytes, ecn, ring, whole ▸ asks⟩⟩)

end StackGlue.Poll
