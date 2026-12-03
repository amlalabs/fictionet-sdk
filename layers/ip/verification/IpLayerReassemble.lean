import IpLayerReassembleEcn
import IpLayerReassembleNew
import IpLayerReassembleSlots
import IpLayerReassembleSlotOps
import IpLayerReassembleOpen
import IpLayerReassembleFree
import IpLayerReassembleUnit
import IpLayerReassembleHold
import IpLayerReassembleCovered
import IpLayerReassembleAssemble
import IpLayerReassemblePlace
import IpLayerReassembleDrain

/-! # Reassembly against RFC 3168 section 5.3 and `RfcFormIpHost.Whole`

`layers/ip/src/reasm.rs`, its proofs split by topic:

* `IpLayerReassembleEcn`: RFC 3168 section 5.3 for `ecn_of` (`ecn_rfc`).
* `IpLayerReassembleLayout`, `IpLayerReassemblePages`: the arena's pages and what
  a slot holds through them; the page operations.
* `IpLayerReassembleInv`: `SlotWf`, `SlotMatches`, `ReasmWf`, `ReasmInv`, `ReasmHeldInv`.
* `IpLayerReassembleFrame`: frame lemmas for one slot changed or the area written.
* `IpLayerReassembleNew`, `…Slots`, `…SlotOps`, `…Open`, `…Free`, `…Unit`, `…Hold`,
  `…Covered`, `…Assemble`, `…Place`: the specs of the methods.
* `IpLayerReassembleDrain`: draining the host's reassembly table by expiry. -/
