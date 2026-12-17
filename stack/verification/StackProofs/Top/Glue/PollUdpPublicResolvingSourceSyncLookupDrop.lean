import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryHead
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncState
import StackProofs.Top.Glue.PollUdpColdWildcardOccurrenceSyncReportLimitsRead

/-! # Native code takes the first entry of a row

Two native scans take one entry off the front of a row and put its report in the
one SEND error slot:
- `queue_failed_v6` takes the first entry whose IPv6 lookup had failed;
- `drop_unfit` takes the first entry that does not fit the size limits.

`PublicSourceDrop` is one entry taken, an ordinary packet or one of the public
history. `PublicSourceHeadDrop` reads it off the native rows before and after. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- Why native code took the first entry of a row. -/
inductive PublicSourceDropCause where
  /-- The lookup its row waited for had failed. `token` is that lookup, for an
  entry of the public history. An ordinary packet has its token in the model's run. -/
  | lookup (token : Option U64)
  /-- It does not fit the limits of `live`, the configuration being installed.
  `limit` is the number native code holds in the report slot until the next pull. -/
  | size (live : UdpLiveCfg) (limit : U32)

/-- One entry native code took from the front of row `slot`. -/
structure PublicSourceDrop where
  slot : Usize
  /-- Its index in the row's FIFO before the call. -/
  pos : Nat
  entry : Meta
  /-- The entry of the public history it was, or none for an ordinary packet. -/
  occ : Option PublicSourceOccurrence
  cause : PublicSourceDropCause

/-- What native code puts in the report slot for it. -/
def PublicSourceDrop.why (d : PublicSourceDrop) : fictionet_interface_datagrams.SendRefusal :=
  match d.cause with
  | .lookup _ => .AddressUnreachable6
  | .size _ limit => .TooLarge limit

/-- The row native code notes with it. -/
def PublicSourceDrop.owedAt (d : PublicSourceDrop) : Usize :=
  match d.cause with
  | .lookup _ => d.slot
  | .size _ _ => UNFIT

/-- What the pull that empties the slot answers. -/
def PublicSourceDrop.report (d : PublicSourceDrop) : Ab :=
  match d.cause with
  | .lookup _ => .IpResult (some d.slot) (.Refused .AddressUnreachable6)
  | .size _ _ => .Sent (.Refused .DoesNotFit)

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

/-- The cause read off the native rows. Every row before this one gave the scan
nothing to take. -/
def PublicSourceDropCause.Holds (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (slot : Usize) (entry : Meta)
    (occ : Option PublicSourceOccurrence) (lookup : ColdWildcardLookup) (wait : WaitV6) :
    PublicSourceDropCause → Prop
  | .lookup token => wait = .Failed ∧ NoFailedLookupBelow mem rows slot.val ∧
      match occ with
      | none => token = none
      | some _ => ∃ hop, token = some hop ∧ lookup = .failed hop
  | .size live limit => wait ≠ .Failed ∧ AllFrontsFitBelow mem rows live.z4 live.z6 slot ∧
      fits_family entry.remote entry.len live.z4 live.z6 = ok false ∧
      limit = udpSlotLimit (live.z4, live.z6) entry.remote

/-- Row `d.slot` lost exactly its first entry and its wait. `gone i` entries had
left row `i` before in the same call. -/
structure PublicSourceHeadDrop (mem : memory.Memory UM U P Rows Addr) (n : Usize) (rows rows' : Rows)
    (gone : Usize → Nat) (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups)
    (d : PublicSourceDrop) : Prop where
  inside : d.slot.val < n.val
  pos : d.pos = gone d.slot
  occ : d.occ = publicSourceOccAt entries d.slot 0
  /-- The metadata and octets of the entries behind it stay where they were. -/
  head : ∃ sock tx' es met pay, (uRowsDp mem).row rows d.slot = ok (some sock) ∧
    (uRowsDp mem).row rows' d.slot = ok (some { sock with tx := tx', wait_v6 := .None }) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (d.entry :: es) met pay ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      tx' es met pay ∧
    d.cause.Holds mem rows d.slot d.entry d.occ (lookups d.slot) sock.wait_v6 ∧
    ∀ e ∈ entries, e.slot = d.slot → e.pos = 0 → e.Match pay.val d.entry
  other : ∀ j, j ≠ d.slot → (uRowsDp mem).row rows' j = (uRowsDp mem).row rows j
  count : (uRowsDp mem).count rows' = (uRowsDp mem).count rows

/-- One native scan, from `u` to `u'`: what it took, and the entries and lookups
left. `sized` says whether it looked at the size limits. -/
inductive PublicSourceScan (mem : memory.Memory UM U P Rows Addr) (n : Usize) (sized : Prop) (u u' : UdpState)
    (gone : Usize → Nat) (entries : List PublicSourceEntry) (lookups : ColdWildcardLookups) :
    List PublicSourceDrop → List PublicSourceEntry → ColdWildcardLookups → Prop
  /-- The slot still holds a report, so no row is looked at. -/
  | occupied (owed : u.send_error ≠ none) (same_ : u' = u) :
      PublicSourceScan mem n sized u u' gone entries lookups [] entries lookups
  | nothing (free : u.send_error = none) (noneFailed : NoFailedLookupBelow mem u.rows n.val)
      (allFit : sized → AllFrontsFitBelow mem u.rows u.size4_max u.size6_max n) (same_ : u' = u) :
      PublicSourceScan mem n sized u u' gone entries lookups [] entries lookups
  /-- One entry went, and its report fills the slot. -/
  | took (d : PublicSourceDrop) (free : u.send_error = none)
      (drop : PublicSourceHeadDrop mem n u.rows u'.rows gone entries lookups d)
      (limits : ∀ live limit, d.cause = .size live limit → sized ∧ live.z4 = u.size4_max ∧ live.z6 = u.size6_max)
      (frame : u' = { u with rows := u'.rows, send_error := some d.why, send_error_at := d.owedAt }) :
      PublicSourceScan mem n sized u u' gone entries lookups [d] (publicSourceLeft entries d.slot)
        (lookups.set d.slot .none)

/-- The report native `pull` gives for what the slot holds. -/
def udpSlotReport (u : UdpState) (why : fictionet_interface_datagrams.SendRefusal) : Ab :=
  if u.send_error_at = UNFIT then .Sent (.Refused .DoesNotFit)
  else .IpResult (some u.send_error_at) (.Refused why)

/-- The report owed, if any. -/
def udpSlotReports (u : UdpState) : List Ab :=
  match u.send_error with
  | none => []
  | some why => [udpSlotReport u why]

/-- Pulls at `now` until the slot is empty. Each hands up what the slot held, and
the same call fills the slot with at most one entry more. The states are the
native ones. -/
inductive PublicSourceDrain (mem : memory.Memory UM U P Rows Addr) (now : U64) (n : Usize) :
    UdpState → (Usize → Nat) → List PublicSourceEntry → ColdWildcardLookups → List PublicSourceDrop →
    UdpState → List PublicSourceEntry → ColdWildcardLookups → Prop
  | done {u : UdpState} {gone : Usize → Nat} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
      (free : u.send_error = none) : PublicSourceDrain mem now n u gone entries lookups [] u entries lookups
  | pull {u mid last : UdpState} {gone : Usize → Nat} {entries entries₁ entries' : List PublicSourceEntry}
      {lookups lookups₁ lookups' : ColdWildcardLookups} {first later : List PublicSourceDrop}
      {why : fictionet_interface_datagrams.SendRefusal}
      (owed : u.send_error = some why) (pulled : udpPull mem u now = ok (.Up (udpSlotReport u why), mid))
      (scan : PublicSourceScan mem n (u.send_error_at = UNFIT) { u with send_error := none } mid gone entries
        lookups first entries₁ lookups₁)
      (rest : PublicSourceDrain mem now n mid (fun i => gone i + publicSourceGone first i) entries₁ lookups₁ later
        last entries' lookups') :
      PublicSourceDrain mem now n u gone entries lookups (first ++ later) last entries' lookups'

end Native

end StackGlue.Poll
