import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEntryChecked
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressPulled
import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllNative

/-! # Native `pull_all` on the history of every public SEND: the statement

`PublicSourcePullStep` is one native pull. `PublicSourcePullTotals` is what pulls add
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
  | lookup (token : Option U64)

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

/-- An event that takes an entry off its row in a pull. -/
def PublicSourceEvent.pullLeaves : PublicSourceEvent → Bool
  | .refuseWildcard _ _ _ | .named (.refuse _ _) | .named (.unsent _ _) | .wildcard (.unsentRefusal _ _)
  | .bootstrap (.refuse _ _) | .bootstrap (.unsent _ _) => true
  | _ => false

/-- The owed refusal an event hands up. -/
def PublicSourceEvent.handedUp :
    PublicSourceEvent → Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)
  | .wildcard (.drainUnsentRefusal occ why _) => some (.wildcard occ, why)
  | .named (.report occ why) => some (.named occ, why)
  | .bootstrap (.report occ why) => some (.bootstrap occ, why)
  | _ => none

/-- An entry a failed lookup took, as `pull_all` counts it. -/
def PublicSourceDrop.pullLeft (d : PublicSourceDrop) : PublicSourcePullLeft :=
  ⟨d.slot, d.occ, .lookup d.token, d.entry.remote⟩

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
local notation "UdpState" => Udp UM U P Rows Addr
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

/-- `history` describes the UDP state `u`. `OnRows` is this at the UDP state of a
socket set. -/
def PublicSourceHistory.OnState (history : PublicSourceHistory) (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState) : Prop :=
  PublicSourceLookupsLogged history.entries history.lookups history.log.lookups ∧
    ∃ q tagged, PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model q tagged history.entries
      history.lookups history.refusal

/-- What pulls with the answers `answers` did from `u` to `out`. `lefts` are the
entries that left, in native order. -/
structure PublicSourcePullTotals (mem : memory.Memory UM U P Rows Addr) (history : PublicSourceHistory)
    (u : UdpState) (answers : List (layer.Pulled Ab)) (lefts : List PublicSourcePullLeft)
    (final : PublicSourceHistory) (out : UdpState) : Prop where
  /-- Both logs only grow. Each entry of the public history that left has one
  event that says so, in order. Each owed refusal is handed up once, in order, or
  is still owed. -/
  grown : ∃ ordinary log, final.ordinary = history.ordinary ++ ordinary ∧ final.log = history.log ++ log ∧
    log.sources.filter (·.pullLeaves) = lefts.filterMap (·.terminal) ∧
    log.sources.filterMap (·.handedUp) ++ final.refusal.toList =
      history.refusal.toList ++ lefts.filterMap (·.owes)
  /-- The reports in order: the one owed at the start, then one for each entry that
  left. The last is missing while it is still owed. -/
  reports : udpPullReports answers ++ udpSlotReports out = udpSlotReports u ++ lefts.map (·.report)
  /-- The `k`-th entry a row lost was the one at index `k` of that row. -/
  order : ∀ i k d, (publicSourceLeftAt lefts i)[k]? = some d → d.occ = publicSourceOccAt history.entries i k
  /-- It was the datagram there, an ordinary packet too, and its report names where it was to go. -/
  took : ∀ i k d, (publicSourceLeftAt lefts i)[k]? = some d →
    ∃ m, UdpRowEntry mem u.rows i k m ∧ d.destination = m.remote
  /-- The entries left are the others, each moved by the entries gone from its row. The source
  check of each is its old one, or what the host's sources and addresses give. -/
  checks : ∃ a, UdpEffect.ReadsAs mem.AddressListInst u.addresses a ∧
    PublicSourceAllChecked u.source4 u.source6 a
      (publicSourceAfterDrops (publicSourceLeftCount lefts) history.entries) final.entries
  /-- A row nothing left keeps its lookup, token included. -/
  lookups : final.lookups = history.lookups.left (publicSourceLeftCount lefts)
  /-- A failed lookup is the one the entry had. -/
  tokens : ∀ d ∈ lefts, ∀ token, d.reason = .lookup token →
    match d.occ with
    | none => token = none
    | some _ => ∃ hop, token = some hop ∧ history.lookups d.slot = .failed hop
  rows : UdpQueuesLeft mem u.rows out.rows (publicSourceLeftCount lefts)
  /-- The host's addresses, the size limits and every field not named here stay. -/
  fields : out = { u with
    rows := out.rows, deferred_at := out.deferred_at, turn := out.turn, chosen := out.chosen
    send_error := out.send_error, send_error_at := out.send_error_at }

/-- The entries left are the others, in order, each moved by the entries gone from its row. -/
theorem PublicSourcePullTotals.entries {mem : memory.Memory UM U P Rows Addr} {history final : PublicSourceHistory}
    {u out : UdpState} {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}
    (totals : PublicSourcePullTotals mem history u answers lefts final out) :
    final.entries.map (·.place) =
      (publicSourceAfterDrops (publicSourceLeftCount lefts) history.entries).map (·.place) :=
  let ⟨_, _, checked⟩ := totals.checks
  checked.places

/-- One native pull at `u` at the time `now`: what left its row, and the history after
it. -/
inductive PublicSourcePullStep (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (u : UdpState) (p : layer.Pulled Ab) :
    List PublicSourcePullLeft → PublicSourceHistory → UdpState → Prop
  /-- No report was owed. Native code chose row `row`, or none, and what left was
  its first entry. -/
  | idle {u' chose : UdpState} {row : Option Usize} {c : Cfg} {left : List PublicSourcePullLeft}
      {after : PublicSourceHistory} (free : u.send_error = none) (choice : UdpSelectRun mem n u now chose row)
      (config : SimConfig mem c u.source4 u.source6 u.size4_max u.size6_max u.addresses)
      (did : PublicSourcePulled c₀ facts₀ c history u p after)
      (first : ∀ d ∈ left, row = some d.slot ∧ ∃ why, d.reason = .answered why) (empty : u'.send_error = none) :
      PublicSourcePullStep mem c₀ facts₀ n now history u p left after u'
  /-- The slot held `why`. The pull handed it up, and the same call took at most one
  entry whose lookup had failed. -/
  | owed {u' : UdpState} {why : fictionet_interface_datagrams.SendRefusal} {first : List PublicSourceDrop}
      {entries' : List PublicSourceEntry} {lookups' : ColdWildcardLookups} (held : u.send_error = some why)
      (answer : p = .Up (.IpResult (some u.send_error_at) (.Refused why)))
      (owner : ∀ r, history.refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot)
      (scan : PublicSourceScan mem n { u with send_error := none } u' history.entries
        history.lookups first entries' lookups') :
      PublicSourcePullStep mem c₀ facts₀ n now history u p (first.map (·.pullLeft))
        (history.next (publicSourceDeliverEvents history.refusal why ++ publicSourceRefillEvents first)
          (publicSourceHandedLog (history.refusal.map Prod.fst) why
              (.IpResult (some u.send_error_at) (.Refused why)) ++ first.flatMap (·.leftLog))
          entries' (publicSourceRefusalAfter none first) lookups') u'

/-- One pull, with its own totals and the history at the state it left. -/
structure PublicSourcePullDid (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (u : UdpState) (p : layer.Pulled Ab)
    (left : List PublicSourcePullLeft) (after : PublicSourceHistory) (u' : UdpState) : Prop where
  step : PublicSourcePullStep mem c₀ facts₀ n now history u p left after u'
  total : PublicSourcePullTotals mem history u [p] left after u'
  at_ : after.OnState mem c₀ facts₀ n u'

end Native

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- What one native `pull_all` at `now` did to the UDP sockets `before`. -/
inductive PublicSourcePulledAll (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (now : U64) (history : PublicSourceHistory) (before : UdpSocks) :
    PublicSourceHistory → UdpSocks → Prop
  /-- One row whose first entry may go: no pull, and nothing written. -/
  | fast (head : UdpPullAllFast (udpMemOf udp) before.udp) :
      PublicSourcePulledAll udp c₀ facts₀ n now history before history before
  /-- The loop. At its end nothing is owed. -/
  | loop {final : PublicSourceHistory} {after : UdpSocks} {reads : List (layer.Pulled Ab × Udp UM U P Rows Addr)}
      {lefts : List PublicSourcePullLeft} (slow : ¬ UdpPullAllFast (udpMemOf udp) before.udp)
      (frame : UdpSetAfter udp before after after.udp (udpPullReports (reads.map Prod.fst)))
      (pulls : UdpPullDrain (udpMemOf udp) now (decide (n = 1#usize))
        (PublicSourcePullDid (udpMemOf udp) c₀ facts₀ n now) history before.udp reads lefts final after.udp)
      (totals : PublicSourcePullTotals (udpMemOf udp) history before.udp (reads.map Prod.fst ++ [.Nothing]) lefts final
        after.udp)
      (free : after.udp.send_error = none) (paid : final.refusal = none) :
      PublicSourcePulledAll udp c₀ facts₀ n now history before final after

/-- Where an entry of the public history queued before the drain went. -/
inductive PublicSourcePullFate (history final : PublicSourceHistory) (lefts : List PublicSourcePullLeft)
    (e : PublicSourceEntry) : Prop
  | left (d : PublicSourcePullLeft) (turn : (publicSourceLeftAt lefts e.slot)[e.pos]? = some d)
      (occ : d.occ = some e.occ)
  | kept (e' : PublicSourceEntry) (queued : e' ∈ final.entries) (occ : e'.occ = e.occ)
      (moved : e.pos = e'.pos + publicSourceLeftCount lefts e.slot)
      (lookup : e.pos = 0 → final.lookups e.slot = history.lookups e.slot)

end StackGlue.Poll
