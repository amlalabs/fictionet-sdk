import StackProofs.Top.Glue.PollUdpColdWildcardManySync
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupLog
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # Lookups, failed lookups and the sync on the public history: the results

Each structure says what one native call returned and gives the history at the
sockets it returned. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The refusal owed after `first` left. With nothing taken it is the one before. -/
def publicSourceRefusalAfter
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) :
    List PublicSourceDrop → Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)
  | [] => refusal
  | d :: _ => d.occ.map fun occ => (occ, .AddressUnreachable6)

/-- The run's events when an ordinary packet whose lookup had failed left. -/
def publicSourceRefillEvents (first : List PublicSourceDrop) : List RetainedUdpEvent :=
  first.flatMap fun d => if d.occ.isNone then [coldWildcardRefillEvent] else []

section Waits

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWt (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `waiting_for_v6`: the chosen row waits for `hop`. Nothing else is
written. -/
structure UdpWaitStarted (mem : memory.Memory UM U P Rows Addr) (u u' : UdpState) (hop : U64) : Prop where
  frame : u' = { u with rows := u'.rows }
  count : (uRowsWt mem).count u'.rows = (uRowsWt mem).count u.rows
  row : ∃ sock, (uRowsWt mem).row u.rows u.chosen = ok (some sock) ∧
    (uRowsWt mem).row u'.rows u.chosen = ok (some { sock with wait_v6 := .Resolving hop })
  other : ∀ j, j ≠ u.chosen → (uRowsWt mem).row u'.rows j = (uRowsWt mem).row u.rows j

end Waits

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- Native `failed_v6` for `token`, from the sockets `set` to the UDP state `u'`.
Every row that waits for `token` is marked. Then, if no report is owed, the first entry of the
first row marked leaves. -/
structure PublicSourceFailed (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts)
    (n : Usize) (history : PublicSourceHistory) (set : Sockets) (u' : UdpState) (token : U64) (marked : Rows)
    (first : List PublicSourceDrop) (entries' : List PublicSourceEntry) (lookups' : ColdWildcardLookups) :
    Prop where
  rows : UdpEverySocket (udpMemOf udp) (markResolutionFailed token) set.udp.udp.rows marked
  scan : PublicSourceScan (udpMemOf udp) n { set.udp.udp with rows := marked } u' history.entries
    (fun i => (history.lookups i).fail token) first entries' lookups'
  at_ : (history.next (retainedFailedV6 token :: publicSourceRefillEvents first)
    (publicLayerLog [.failed token.val] ++ publicSourceLookupFailures history.entries history.lookups token ++
      first.flatMap (·.leftLog))
    (entries'.map (·.settled)) (publicSourceRefusalAfter history.refusal first) lookups').OnRows udp c₀ facts₀ n
      { set with udp := { set.udp with udp := u' } }

/-- The run's events when the pull hands up the ordinary refusal `why`. -/
def publicSourceDeliverEvents
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) : List RetainedUdpEvent :=
  if refusal.isNone then
    [.configured (.pull (.reportPull none)), coldWildcardDeliverEvent (ipSendRefusalOf why)]
  else []

/-- Native `pull` with the report `why` owed, from the sockets `set` to the UDP
state `u'`. The same call may take one more entry whose lookup had failed. -/
structure PublicSourceOwedPulled (udp : sockets.UdpMemory UM UE U P Rows Addr) (c₀ : Cfg)
    (facts₀ : Udp.Host.Facts) (n : Usize) (history : PublicSourceHistory) (set : Sockets) (u' : UdpState)
    (why : fictionet_interface_datagrams.SendRefusal) (p : layer.Pulled Ab) (first : List PublicSourceDrop)
    (entries' : List PublicSourceEntry) (lookups' : ColdWildcardLookups) : Prop where
  answer : p = .Up (.IpResult (some set.udp.udp.send_error_at) (.Refused why))
  /-- An entry's refusal is for its own row. -/
  owner : ∀ r, history.refusal = some r → r.2 = why ∧ set.udp.udp.send_error_at = r.1.slot
  scan : PublicSourceScan (udpMemOf udp) n { set.udp.udp with send_error := none } u'
    history.entries history.lookups first entries' lookups'
  at_ : (history.next (publicSourceDeliverEvents history.refusal why ++ publicSourceRefillEvents first)
    (publicSourceHandedLog (history.refusal.map Prod.fst) why
        (.IpResult (some set.udp.udp.send_error_at) (.Refused why)) ++ first.flatMap (·.leftLog))
    entries' (publicSourceRefusalAfter none first) lookups').OnRows udp c₀ facts₀ n
      { set with udp := { set.udp with udp := u' } }

/-- What UDP holds during the sync, at the sizes `z4` and `z6`: the new addresses, and the
stack's sources as they are. Only the source check, last, fills a zero IPv4 source from the
addresses. -/
def udpSyncTold {R MB : Usize} (st : Stack R MB) (z4 z6 : Usize) : UdpLiveCfg :=
  { s4 := st.sources.1, s6 := st.sources.2, addrs := addressListsOf st.addresses, z4 := z4, z6 := z6 }

/-- What one native `sync_sockets_slow` from `ss` returned in `ss'`. It hands nothing up and
takes nothing off a row. A report owed before it is owed after it. -/
structure PublicSourceSynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Sockets) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : PublicSourceHistory) : Prop where
  ret : SyncSocketsSlowReturn tcp udp s ss ss'
  /-- The native stages. The sources, addresses and sizes are written, then every source is
  checked, then the marks are cleared. -/
  stages : ∃ addrs checked payload4 payload6 acquiring generation,
    SocketsSync tcp udp s ss ss' addrs checked payload4 payload6 acquiring generation ∧
    UdpEffect.ReadsAs (udpMemOf udp).AddressListInst addrs (addressListsOf s.stack.addresses) ∧
    UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) (syncedUdp s ss.udp.udp addrs) checked ∧
    UdpUnblocked (udpMemOf udp) checked ss'.udp.udp
  /-- Row by row: every datagram keeps its place, with its source checked again, and the
  row keeps the lookup it waits for. The report owed stays, with its row. -/
  table : UdpSyncedTable (udpMemOf udp) (udpSyncLive s.stack) ss.udp.udp ss'.udp.udp
  /-- The settings are logged where native code writes them, three times.
  1. The new addresses and the stack's sources, at the old sizes.
  2. The same at the new sizes.
  3. The IPv4 source filled in from the addresses, when the stack's is zero. Under it each
     entry queued has its source checked.
  No datagram goes and no report is handed up between them. An entry that does not fit the
  new sizes stays queued: the pull at its socket's turn refuses it. -/
  at_ : (history.next
    [.refresh (udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max),
      .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2)),
      .refresh (udpSyncLive s.stack)]
    (publicSourceSyncRechecks (udpSyncLive s.stack) history.entries)
    (history.entries.map
      (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
    history.refusal history.lookups).OnRows udp c₀ facts₀ n ss'

/-- The receipt of one slow sync, with the history it left. -/
def PublicSourceSyncedTo (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (s : iface.InterfaceOf R MB) (history : PublicSourceHistory)
    (ss : Sockets) (final : PublicSourceHistory) (ss' : Sockets) : Prop :=
  PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history ∧
    final = history.next
      [.refresh (udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max),
        .configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2)),
        .refresh (udpSyncLive s.stack)]
      (publicSourceSyncRechecks (udpSyncLive s.stack) history.entries)
      (history.entries.map
        (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
      history.refusal history.lookups

end StackGlue.Poll
