import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex

/-! # Native `pull_all` on the history of every public SEND: the statement

`PublicSourcePullTotals` is what pulls add
up to: every entry queued before either left, as the `k`-th of its row, or is still queued, and
every report is handed up once. Ordinary packets are counted on the native rows.

An entry that left is named by `PublicSourceOccurrence` and the literal reason, so
a further kind of entry adds a case to `terminal`, `pullLeaves` and
`handedUp`, and no field. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open StackEffect (UdpPullAllFast)

/-- Why an entry left its row by a pull. -/
inductive PublicSourcePullReason where
  /-- It can never go. The same pull answered `why`. -/
  | answered (why : fictionet_interface_datagrams_with_ports.SendRefusal)
  /-- Its IPv6 lookup had failed. A later pull hands its report up. `token` is the
  lookup of an entry of the public history. -/
  | lookup (token : Option U128)

/-- One entry that left the front of row `slot`. `occ` is none for an ordinary
packet. -/
structure PublicSourcePullLeft where
  slot : Usize
  occ : Option PublicSourceOccurrence
  reason : PublicSourcePullReason
  /-- Where it was to go. -/
  destination : addresses.Address

/-- Its one report. -/
def PublicSourcePullLeft.report (d : PublicSourcePullLeft) : Ab :=
  match d.reason with
  | .answered why => .Unsent d.slot why d.destination
  | .lookup _ => .IpResult (some d.slot) (.Refused .AddressUnreachable6)

/-- The event by which the log says that it left. An ordinary packet leaves the
model's run. -/
def PublicSourcePullLeft.terminal (d : PublicSourcePullLeft) : Option PublicSourceEvent :=
  match d.occ, d.reason with
  | none, _ => none
  | some (.wildcard occ), .answered why => some (.refuseWildcard occ 0 why)
  | some (.named occ), .answered why => some (.named (.refuse occ why))
  | some (.wildcard occ), .lookup _ => some (.wildcard (.unsentRefusal occ .AddressUnreachable6))
  | some (.named occ), .lookup _ => some (.named (.unsent occ .AddressUnreachable6))
  | some (.bootstrap occ), .answered why => some (.bootstrap (.refuse occ why))
  | some (.bootstrap occ), .lookup _ => some (.bootstrap (.unsent occ .AddressUnreachable6))

/-- The refusal owed for it after it left, if it is an entry of the public history. -/
def PublicSourcePullLeft.owes (d : PublicSourcePullLeft) :
    Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal) :=
  match d.occ, d.reason with
  | some occ, .lookup _ => some (occ, .AddressUnreachable6)
  | _, _ => none

def publicSourceLeftAt (lefts : List PublicSourcePullLeft) (i : Usize) : List PublicSourcePullLeft :=
  lefts.filter fun d => decide (d.slot = i)

/-- How many entries left row `i`. -/
def publicSourceLeftCount (lefts : List PublicSourcePullLeft) (i : Usize) : Nat := (publicSourceLeftAt lefts i).length

/-- The datagram of an entry and its index, without its check. -/
def PublicSourceEntry.place (e : PublicSourceEntry) : PublicSourceOccurrence × Nat := (e.occ, e.pos)

/-- An entry with its source check left out. -/
def udpEntryUnchecked : Entry → Entry
  | .Outbound port _ tos hop df => .Outbound port .Unchecked tos hop df
  | other => other

/-- The same queued datagram: only its source check may differ. -/
def UdpSameDatagram (m m' : Meta) : Prop :=
  m' = { m with entry := m'.entry } ∧ udpEntryUnchecked m'.entry = udpEntryUnchecked m.entry

section Native

variable {UM U P Rows Addr : Type}
private abbrev uRowsPa (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `i` is one of the table's rows, it holds a socket, and the datagram at index `k` of its
queue is `m`. -/
def UdpRowEntry (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (i : Usize) (k : Nat) (m : Meta) : Prop :=
  ∃ n sock es met pay, (uRowsPa mem).count rows = ok n ∧ i.val < n.val ∧ (uRowsPa mem).row rows i = ok (some sock) ∧
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay ∧
    es[k]? = some m

/-- `gone i` entries left the front of each row `i`. -/
structure UdpQueuesLeft (mem : memory.Memory UM U P Rows Addr) (rows rows' : Rows) (gone : Usize → Nat) : Prop where
  /-- A place without a socket stays without one. -/
  empty : ∀ i, (uRowsPa mem).row rows i = ok none → (uRowsPa mem).row rows' i = ok none
  /-- The entries that did not leave, ordinary packets too, are the same datagrams in the same
  order over the same octets. A row nothing left waits for what it waited for; any other waits
  for nothing. The port, the addresses, the bootstrap permission and the receive queue stay. -/
  row : ∀ i sock es met pay, (uRowsPa mem).row rows i = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay →
    ∃ sock' es' met', (uRowsPa mem).row rows' i = ok (some sock') ∧
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock'.tx es' met' pay ∧
      gone i ≤ es.length ∧ List.Forall₂ UdpSameDatagram (es.drop (gone i)) es' ∧
      sock'.wait_v6 = (if gone i = 0 then sock.wait_v6 else .None) ∧
      sock'.port = sock.port ∧ sock'.address = sock.address ∧ sock'.remote = sock.remote ∧
      sock'.bootstrap = sock.bootstrap ∧ sock'.rx = sock.rx

end Native

variable {UM U P Rows Addr : Type}

/-- Where an entry of the public history queued before the drain went. -/
inductive PublicSourcePullFate (history final : PublicSourceHistory) (lefts : List PublicSourcePullLeft)
    (e : PublicSourceEntry) : Prop
  | left (d : PublicSourcePullLeft) (turn : (publicSourceLeftAt lefts e.slot)[e.pos]? = some d)
      (occ : d.occ = some e.occ)
  | kept (e' : PublicSourceEntry) (queued : e' ∈ final.entries) (occ : e'.occ = e.occ)
      (moved : e.pos = e'.pos + publicSourceLeftCount lefts e.slot)
      (lookup : e.pos = 0 → final.lookups e.slot = history.lookups e.slot)

end StackGlue.Poll
