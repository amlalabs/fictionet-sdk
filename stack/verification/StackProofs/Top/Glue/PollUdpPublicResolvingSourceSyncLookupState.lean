import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupLog
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressOutcome

/-! # Lookups, failed lookups and size changes on the public history: the results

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
  | d :: _ => d.occ.map fun occ => (occ, d.why)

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
  scan : PublicSourceScan (udpMemOf udp) n False { set.udp.udp with rows := marked } u' (fun _ => 0) history.entries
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
  scan : PublicSourceScan (udpMemOf udp) n False { set.udp.udp with send_error := none } u' (fun _ => 0)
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

/-- What one native `sync_sockets_slow` from `ss` returned in `ss'`. `pre` are the
entries the pulls before the size change took, `post` those taken after it, each in
native order. `esPre` and `esPost` are the ordinary run's events for them. -/
structure PublicSourceSynced
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (s : iface.InterfaceOf R MB) (ss ss' : Sockets) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (history : PublicSourceHistory) (pre post : List PublicSourceDrop)
    (esPre esPost : List RetainedUdpEvent) : Prop where
  ret : SyncSocketsSlowReturn tcp udp s ss ss'
  /-- The native stages. The report owed goes first. Then each entry whose lookup
  had failed, at the old limits. Then the new limits are written and each entry
  that does not fit goes. Then every source is checked and the marks are cleared. -/
  stages : ∃ addrs' uPre uSized uDrained uChecked tMtu first later entries₁ entries₂ entries₃ lookups₂,
    RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
      (udpSlotReports ss.udp.udp ++ pre.map (·.report)) (post.map (·.report)) ∧
    PublicSourceDrain (udpMemOf udp) s.stack.last_now n { ss.udp.udp with
        source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs' }
      (fun _ => 0) history.entries history.lookups pre uPre entries₁
      (history.lookups.left (publicSourceGone pre)) ∧
    uPre.size4_max = ss.udp.udp.size4_max ∧ uPre.size6_max = ss.udp.udp.size6_max ∧
    NoFailedLookupBelow (udpMemOf udp) uPre.rows n.val ∧
    PublicSourceScan (udpMemOf udp) n True { uPre with size4_max := s.stack.sizes.1, size6_max := s.stack.sizes.2 }
      uSized (publicSourceGone pre) entries₁ (history.lookups.left (publicSourceGone pre)) first entries₂ lookups₂ ∧
    PublicSourceDrain (udpMemOf udp) s.stack.last_now n uSized (publicSourceGone (pre ++ first)) entries₂ lookups₂
      later uDrained entries₃ (history.lookups.left (publicSourceGone (pre ++ post))) ∧
    post = first ++ later ∧
    AllFrontsFitBelow (udpMemOf udp) uDrained.rows s.stack.sizes.1 s.stack.sizes.2 n ∧
    UdpTableChecked (udpMemOf udp) (addressListsOf s.stack.addresses) uDrained uChecked ∧
    UdpUnblocked (udpMemOf udp) uChecked ss'.udp.udp
  preLookup : ∀ d ∈ pre, ∃ token, d.cause = .lookup token
  postSize : ∀ d ∈ post, d.cause = .size (udpSyncLive s.stack)
    (udpSlotLimit s.stack.sizes d.entry.remote)
  /-- Row by row: the entries that went, the ones left with their source checks,
  and the fields no step writes. -/
  table : UdpSyncedTable (udpMemOf udp) (udpSyncLive s.stack)
    ((pre ++ post).map fun d => ⟨d.slot, d.entry, none, d.report⟩) ss.udp.udp ss'.udp.udp
  /-- The wait each row returned with. -/
  waits : ∀ i sock sock', (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row ss.udp.udp.rows i =
      ok (some sock) →
    (udpMemOf udp).fictionet_corelayerRowsSelf_RowsSocketInst.row ss'.udp.udp.rows i = ok (some sock') →
    sock'.wait_v6 = if publicSourceGone (pre ++ post) i = 0 then sock.wait_v6 else .None
  /-- Entries of the public history alone are no event of the ordinary run. -/
  preQuiet : (ss.udp.udp.send_error = none ∨ history.refusal.isSome) → (∀ d ∈ pre, d.occ.isSome) → esPre = []
  postQuiet : (∀ d ∈ post, d.occ.isSome) → esPost = []
  /-- The settings are logged where native code writes them, three times.
  1. The new addresses and the stack's sources, at the old sizes. Under them the report owed
     is handed up and each entry whose lookup failed goes. Neither reads a source or a size.
  2. The same at the new sizes. Under them each entry that does not fit goes.
  3. The IPv4 source filled in from the addresses, when the stack's is zero. Under it each
     entry still queued has its source checked.
  Until the third, an entry keeps the source check it had before the sync. -/
  at_ : (history.next
    (.refresh (udpSyncTold s.stack ss.udp.udp.size4_max ss.udp.udp.size6_max) :: esPre ++
      [.configured (.configure (udpSyncTold s.stack s.stack.sizes.1 s.stack.sizes.2))] ++
      esPost ++ [.refresh (udpSyncLive s.stack)])
    (publicSourceSyncLog (udpSyncLive s.stack) ss.udp.udp history.refusal pre post history.entries)
    ((publicSourceAfterDrops (publicSourceGone (pre ++ post)) history.entries).map
      (·.rechecked (udpSyncLive s.stack).s4 (udpSyncLive s.stack).s6 (udpSyncLive s.stack).addrs))
    none (history.lookups.left (publicSourceGone (pre ++ post)))).OnRows udp c₀ facts₀ n ss'

/-- Where an entry queued before the sync went. -/
inductive PublicSourceEntryFate (live : UdpLiveCfg) (history : PublicSourceHistory) (pre post : List PublicSourceDrop)
    (e : PublicSourceEntry) : Prop
  /-- Its lookup `hop` had failed, and it was first on its row. -/
  | refused (d : PublicSourceDrop) (hop : U64) (taken : d ∈ pre) (slot : d.slot = e.slot) (pos : d.pos = e.pos)
      (first : e.pos = 0) (occ : d.occ = some e.occ) (cause : d.cause = .lookup (some hop))
      (was : history.lookups e.slot = .failed hop)
      (single : publicSourceDropsAt pre e.slot = [d])
  /-- It did not fit. A lookup it still waited for ended with it. -/
  | unfit (d : PublicSourceDrop) (limit : U32) (k : Nat) (taken : d ∈ post) (slot : d.slot = e.slot)
      (pos : d.pos = e.pos) (occ : d.occ = some e.occ) (cause : d.cause = .size live limit)
      (order : e.pos = publicSourceGone pre e.slot + k) (turn : (publicSourceDropsAt post e.slot)[k]? = some d)
  /-- It is still queued, behind as many entries fewer as left its row. First on a
  row nothing left, it waits for the same lookup. -/
  | kept (pos : Nat) (moved : e.pos = pos + publicSourceGone (pre ++ post) e.slot)
      (queued : (e.at_ pos).rechecked live.s4 live.s6 live.addrs ∈
        (publicSourceAfterDrops (publicSourceGone (pre ++ post)) history.entries).map
          (·.rechecked live.s4 live.s6 live.addrs))
      (lookup : e.pos = 0 → history.lookups.left (publicSourceGone (pre ++ post)) e.slot = history.lookups e.slot)

end StackGlue.Poll
