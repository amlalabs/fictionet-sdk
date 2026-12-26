import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressLoop

/-! # Queued cold UDP wildcards, some of them waiting for an IPv6 lookup: the state

On Ethernet an IPv6 wildcard whose next hop is not resolved stays first in its
row, and native `waiting_for_v6` writes the lookup into that row's `wait_v6`.
`ColdWildcardManyBody.heads` asks such a row to wait for nothing.

`ColdWildcardManyResolvingBody` is that body with one clause changed: the row of
a wildcard tracked at index 0 reads the lookup `lookups` names for it. Every
clause is about the native table itself. With no lookup it is the old body
(`coldWildcardManyResolving_none_iff`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- The IPv6 lookup the wildcard first on a row waits for. `hop` is the token
Link gave. -/
inductive ColdWildcardLookup where
  | none
  | resolving (hop : U128)
  | failed (hop : U128)

/-- The native `wait_v6` of that row. -/
def ColdWildcardLookup.native : ColdWildcardLookup → WaitV6
  | .none => .None
  | .resolving hop => .Resolving hop
  | .failed _ => .Failed

def ColdWildcardLookup.hop? : ColdWildcardLookup → Option U128
  | .none => Option.none
  | .resolving hop | .failed hop => some hop

/-- The lookup after the notice that `token` failed. -/
def ColdWildcardLookup.fail (token : U128) : ColdWildcardLookup → ColdWildcardLookup
  | .resolving hop => if hop = token then .failed hop else .resolving hop
  | other => other

/-- The lookup of each row whose first entry is a wildcard. A row has at most
one first entry, so the row names the wildcard. -/
abbrev ColdWildcardLookups := Usize → ColdWildcardLookup

/-- Row `i` has the lookup `l`; every other row keeps its own. -/
def ColdWildcardLookups.set (lookups : ColdWildcardLookups) (i : Usize) (l : ColdWildcardLookup) :
    ColdWildcardLookups := Function.update lookups i l

/-- The lookups after `gone i` entries left the front of each row `i`. -/
def ColdWildcardLookups.left (lookups : ColdWildcardLookups) (gone : Usize → Nat) : ColdWildcardLookups :=
  fun i => if gone i = 0 then lookups i else .none

/-- What happened to the lookup of a queued wildcard. -/
inductive ColdWildcardLookupEvent where
  /-- Link has to resolve the next hop of `occ`, taken with the source `source`. -/
  | waits (occ : ColdWildcardOccurrence) (source : addresses.Address) (hop : U128)
  /-- Link gave up on `hop` while `occ` waited for it. -/
  | failed (occ : ColdWildcardOccurrence) (hop : U128)
  /-- `occ` left its queue unsent because `hop` had failed. -/
  | refused (occ : ColdWildcardOccurrence) (hop : U128)

/-- The wildcard each lookup belongs to is the one that started to wait for it. -/
def ColdWildcardLookupsLogged (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (log : List ColdWildcardLookupEvent) : Prop :=
  ∀ i hop, (lookups i).hop? = some hop → ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧
    ∃ source, .waits t.occ source hop ∈ log

section ColdWildcardManyResolvingState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsRs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `ColdWildcardManyBody` in which the first wildcard of a row may wait for an
IPv6 lookup. `heads` and `lookupHead` are the clauses that differ. -/
structure ColdWildcardManyResolvingBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsRs mem).count s.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsRs mem) s.rows = c.slotCount
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.udp.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsRs mem).row s.rows i = ok (some s') → (uRowsRs mem).row s.rows j = ok (some s'') →
    s'.port ≠ 0#u16 → s''.port ≠ 0#u16 → i ≠ j → ¬ (portOfSock s').Overlaps (portOfSock s'')
  heldPorts : ∀ d ∈ q.udp.host.held, d.port ∈ q.udp.host.ports
  report : ColdWildcardManyReport mem s q.udp.errors n refusal
  sentBound : q.udp.errors.length ≤ q.udp.host.sent
  perm : ((List.range n.val).flatMap (fun i =>
    tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm q.udp.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.udp.host.bootstrap n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  /-- On one row the tracked wildcards are listed in FIFO order, so no two share
  an index. -/
  ordered : tracked.Pairwise fun a b => a.occ.slot = b.occ.slot → a.pos < b.pos
  queuedPhase : ∀ t ∈ tracked, t.QueuedPhase c s.chosen s.send_error
  present : ∀ t ∈ tracked, t.occ.slot.val < n.val ∧
    ∃ sock, (uRowsRs mem).row s.rows t.occ.slot = ok (some sock)
  heads : ∀ i sock, i.val < n.val → (uRowsRs mem).row s.rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize →
    if coldWildcardAt tracked i 0 then sock.wait_v6 = (lookups i).native
    else ∃ packet, (pendingAtRow i tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution
  emptyRow : ∀ i, i.val < n.val → (uRowsRs mem).row s.rows i = ok none →
    pendingAtRow i tagged = [] ∧ handlePort ups i = nullPort
  fifo : ∀ i sock, i.val < n.val → (uRowsRs mem).row s.rows i = ok (some sock) →
    ColdWildcardManyRow mem c q.udp ups tracked i sock (pendingAtRow i tagged)
  tailsReady : ∀ i packet,
    packet ∈ (pendingAtRow i tagged).drop (if coldWildcardAt tracked i 0 then 0 else 1) →
    packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, (uRowsRs mem).row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val → (uRowsRs mem).row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None
  /-- Only a row whose first entry is a tracked IPv6 wildcard has a lookup of its own. -/
  lookupHead : ∀ i, lookups i ≠ .none → ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = 0 ∧ t.occ.family = .v6

/-- The table with its ordinary run and history. As in
`ColdWildcardManyOwingState`, a failed first entry stays queued only while a
SEND error is owed. -/
structure ColdWildcardManyResolvingState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked) (lookups : ColdWildcardLookups)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : ColdWildcardManyResolvingBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
    n tagged tracked lookups refusal
  slotSound : u.send_error = none → q.res.ReportSlotSound
  lookupSound : u.send_error = none → ∀ i hop, lookups i ≠ .failed hop

theorem coldWildcardManyResolvingBody_none_iff {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} :
    ColdWildcardManyResolvingBody mem c s q ups n tagged tracked (fun _ => .none) refusal ↔
      ColdWildcardManyBody mem c s q ups n tagged tracked refusal :=
  ⟨fun b => { b with fifo := b.fifo, heads := b.heads, report := b.report },
   fun b => { b with fifo := b.fifo, heads := b.heads, report := b.report, lookupHead := fun _ h => (h rfl).elim }⟩

/-- With no wildcard waiting it is the state that was there before. -/
theorem coldWildcardManyResolving_none_iff {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)} :
    ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked (fun _ => .none) refusal ↔
      ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked refusal :=
  ⟨fun st => ⟨st.run, st.kept, coldWildcardManyResolvingBody_none_iff.mp st.body, st.slotSound⟩,
   fun st => ⟨st.run, st.kept, coldWildcardManyResolvingBody_none_iff.mpr st.body, st.slotSound,
     fun _ _ _ h => by cases h⟩⟩

end ColdWildcardManyResolvingState

/-- The trackers and refusal with all histories, the lookups of the wildcards
that wait, and what happened to those lookups. -/
structure ColdWildcardResolvingHistory where
  base : ColdWildcardEgressHistory
  lookups : ColdWildcardLookups
  log : List ColdWildcardLookupEvent

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `history` describes the native sockets `set`. -/
def ColdWildcardResolvingHistory.At (history : ColdWildcardResolvingHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  set.udp.count = n ∧ ColdWildcardLookupsLogged history.base.tracked history.lookups history.log ∧
    ∃ q tagged, ColdWildcardManyResolvingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n
      set.udp.udp history.base.events.ordinary history.base.events.pulls q tagged history.base.tracked
      history.lookups history.base.refusal

/-- An exact chronological extension at a returned socket set. -/
def ColdWildcardResolvingHistory.Reaches (history : ColdWildcardResolvingHistory)
    (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  ∃ (after : ColdWildcardResolvingHistory) (added : ColdWildcardEgressEvents)
    (lookupAdded : List ColdWildcardLookupEvent), after.At udp c₀ facts₀ n set ∧
    after.base.events = history.base.events.append added ∧ after.log = history.log ++ lookupAdded

/-- A history with no wildcard waiting is `At` the sockets exactly when the old
one is. This is both how the stage is entered and how it is left. -/
theorem coldWildcardResolving_at_none_iff {base : ColdWildcardEgressHistory}
    {log : List ColdWildcardLookupEvent} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {set : Sockets} :
    ColdWildcardResolvingHistory.At ⟨base, fun _ => .none, log⟩ udp c₀ facts₀ n set ↔
      base.At udp c₀ facts₀ n set := by
  constructor
  · rintro ⟨count, _, q, tagged, st⟩
    exact ⟨count, .inr ⟨q, tagged, coldWildcardManyResolving_none_iff.mp st⟩⟩
  · rintro ⟨count, ⟨q, tagged, st⟩ | ⟨q, tagged, st⟩⟩
    · exact ⟨count, fun _ _ h => (by cases h), q, tagged,
        coldWildcardManyResolving_none_iff.mpr ⟨st.run, st.kept, st.body, fun _ => st.slotSound⟩⟩
    · exact ⟨count, fun _ _ h => (by cases h), q, tagged, coldWildcardManyResolving_none_iff.mpr st⟩

#print axioms coldWildcardManyResolving_none_iff
#print axioms coldWildcardResolving_at_none_iff

end StackGlue.Poll
