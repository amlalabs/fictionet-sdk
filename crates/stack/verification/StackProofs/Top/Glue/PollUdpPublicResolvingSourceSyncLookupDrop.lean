import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOutcome

/-! # A failed IPv6 lookup takes the first entry of a row

Native `queue_failed_v6` takes the first entry of the first row whose lookup had failed,
and puts its report in the one SEND error slot.

`PublicSourceDrop` is one entry taken, an ordinary packet or one of the public
history. `PublicSourceHeadDrop` reads it off the native rows before and after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- One entry native code took from the front of row `slot`, because its lookup had failed. -/
structure PublicSourceDrop where
  slot : Usize
  entry : Meta
  /-- The entry of the public history it was, or none for an ordinary packet. -/
  occ : Option PublicSourceOccurrence
  /-- That lookup, for an entry of the public history. An ordinary packet has its token in
  the model's run. -/
  token : Option U128

/-- What the pull that empties the slot answers. -/
def PublicSourceDrop.report (d : PublicSourceDrop) : Ab := .IpResult (some d.slot) (.Refused .AddressUnreachable6)

def publicSourceDropsAt (drops : List PublicSourceDrop) (i : Usize) : List PublicSourceDrop :=
  drops.filter fun d => decide (d.slot = i)

/-- How many entries left row `i`. -/
def publicSourceGone (drops : List PublicSourceDrop) (i : Usize) : Nat := (publicSourceDropsAt drops i).length

/-- The entry of the public history at index `k` of row `i`. -/
def publicSourceOccAt (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : Option PublicSourceOccurrence :=
  (entries.find? fun e => decide (e.slot = i ∧ e.pos = k)).map (·.occ)

/-- The entries after `gone i` entries left the front of each row `i`. -/
def publicSourceAfterDrops (gone : Usize → Nat) (entries : List PublicSourceEntry) : List PublicSourceEntry :=
  entries.filterMap fun e => if e.pos < gone e.slot then none else some (e.at_ (e.pos - gone e.slot))

section Native

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsDp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `d.slot` lost exactly its first entry and its wait. -/
structure PublicSourceHeadDrop (mem : memory.Memory UM U P Rows Addr) (n : Usize) (rows rows' : Rows)
    (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups) (d : PublicSourceDrop) : Prop where
  inside : d.slot.val < n.val
  occ : d.occ = publicSourceOccAt entries d.slot 0
  token : match d.occ with
    | none => d.token = none
    | some _ => ∃ hop, d.token = some hop ∧ lookups d.slot = .failed hop
  /-- Every row before this one gave the scan nothing to take. -/
  before : NoFailedLookupBelow mem rows d.slot.val
  /-- The metadata and octets of the entries behind it stay where they were. -/
  head : ∃ sock tx' es met pay, (uRowsDp mem).row rows d.slot = ok (some sock) ∧
    (uRowsDp mem).row rows' d.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay ∧
    sock.wait_v6 = .Failed ∧ ∀ e ∈ entries, e.slot = d.slot → e.pos = 0 → e.Match pay.val d.entry
  other : ∀ j, j ≠ d.slot → (uRowsDp mem).row rows' j = (uRowsDp mem).row rows j
  count : (uRowsDp mem).count rows' = (uRowsDp mem).count rows

/-- One native scan, from `u` to `u'`: what it took, and the entries and lookups left. -/
inductive PublicSourceScan (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u u' : UdpState)
    (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups) :
    List PublicSourceDrop → List PublicSourceEntry → ColdWildcardLookups → Prop
  /-- The slot still holds a report, so no row is looked at. -/
  | occupied (owed : u.send_error ≠ none) (same_ : u' = u) :
      PublicSourceScan mem n u u' entries lookups [] entries lookups
  | nothing (free : u.send_error = none) (noneFailed : NoFailedLookupBelow mem u.rows n.val) (same_ : u' = u) :
      PublicSourceScan mem n u u' entries lookups [] entries lookups
  /-- One entry went, and its report fills the slot. -/
  | took (d : PublicSourceDrop) (free : u.send_error = none)
      (drop : PublicSourceHeadDrop mem n u.rows u'.rows entries lookups d)
      (frame : u' = { u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := d.slot }) :
      PublicSourceScan mem n u u' entries lookups [d] (publicSourceLeft entries d.slot) (lookups.set d.slot .none)

/-- The report owed, if any, as the next pull gives it. -/
def udpSlotReports (u : UdpState) : List Ab :=
  match u.send_error with
  | none => []
  | some why => [.IpResult (some u.send_error_at) (.Refused why)]

end Native

end StackGlue.Poll
