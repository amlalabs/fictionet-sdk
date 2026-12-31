import UdpLayer.Top.TableReads
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryLog
import StackProofs.Top.Glue.PollUdpPublicTookAll

/-! # The UDP table with every accepted public SEND

Each datagram in a row's native queue is one of `entries`, at its index, or stands for one of the
model's ordinary packets, in order. Whichever it is, it keeps the lookup it waits for.
`PublicSourceState` reads the upper boundary by `publicUdpReading`, so an ordinary SEND keeps its
DF mode, and adds `checks`: the row's own source checks are true of the host. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section State

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Row `i`'s native transmit queue: each of `entries` on the row is the native
entry at its index, and the others, in order, stand for `pending`. -/
structure PublicSourceTxQueue (mem : memory.Memory UM U P Rows Addr) (c : Cfg)
    (ports boots : List Udp.Host.ReceivePort) (entries : List PublicSourceEntry) (i : Usize)
    (q : Queue U P) (pending : List Udp.Host.PendingSend) (es : List Meta) (met : Slice Meta)
    (pay : Slice U8) : Prop where
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay
  tracked : ∀ e ∈ entries, e.slot = i → ∃ m, es[e.pos]? = some m ∧ e.Match pay.val m
  ordinary : List.Forall₂ (RetainedSendOf c ports boots pay.val) (publicOrdinaryFrom entries i 0 es) pending
  /-- No ordinary packet stands for an entry from 0.0.0.0: each of those is one of `entries`. -/
  plain : ∀ m ∈ publicOrdinaryFrom entries i 0 es, ¬ IsBootstrapMeta m
  /-- Behind a wrap no octets are free. -/
  packed : UdpRing.Packed pay.length (es.map run)

structure PublicSourceRow (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (q : Udp.Host.Run)
    (ups : List Up') (entries : List PublicSourceEntry) (i : Usize) (sock : Socket U P)
    (pending : List Udp.Host.PendingSend) : Prop where
  handle : handlePort ups i = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst q.host.held sock es met pay
  tx : ∃ es met pay, PublicSourceTxQueue mem c q.host.ports q.host.bootstrap entries i sock.tx pending es met pay

/-- A row for which the layer stands with no send is one on which nothing is queued. -/
theorem PublicSourceRow.of_empty {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {q : Udp.Host.Run}
    {ups : List Up'} {entries : List PublicSourceEntry} {i : Usize} {sock : Socket U P}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q ups i sock [])
    (free : ∀ e ∈ entries, e.slot ≠ i) : PublicSourceRow mem c q ups entries i sock [] := by
  obtain ⟨es, met, pay, tx⟩ := row.tx
  obtain rfl := List.forall₂_nil_right_iff.mp tx.sends
  exact ⟨row.handle, row.rx, [], met, pay, tx.view, fun e mem here => (free e mem here).elim, .nil, nofun, trivial⟩

/-- The report the host owes: an ordinary one, or the refusal of an entry outside
the ordinary run that left its queue. -/
def PublicSourceReport (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (errors : List StackBoundary.SendRefusal) (n : Usize)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop :=
  match refusal with
  | none => errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  | some (occ, why) => s.send_error = some why ∧ s.send_error_at = occ.slot ∧ errors = [] ∧
      occ.slot.val < n.val ∧ ∃ sock, (uRowsPs mem).row s.rows occ.slot = ok (some sock)

structure PublicSourceBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (entries : List PublicSourceEntry)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsPs mem).count s.rows = ok n
  sockets : SocketsAre mem s.rows q.udp.sockets
  /-- Every row is there. -/
  all : q.udp.sockets.length = n.val
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.udp.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsPs mem).row s.rows i = ok (some s') → (uRowsPs mem).row s.rows j = ok (some s'') →
    s'.port ≠ 0#u16 → s''.port ≠ 0#u16 → i ≠ j → ¬ (portOfSock s').Overlaps (portOfSock s'')
  heldPorts : ∀ d ∈ q.udp.host.held, d.port ∈ q.udp.host.ports
  report : PublicSourceReport mem s q.udp.errors n refusal
  sentBound : q.udp.errors.length ≤ q.udp.host.sent
  perm : ((List.range n.val).flatMap (fun i =>
    tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm q.udp.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.udp.host.bootstrap n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  /-- On one row `entries` is in FIFO order, so no two share an index. -/
  ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos
  queuedPhase : ∀ e ∈ entries, e.QueuedPhase c
  present : ∀ e ∈ entries, e.slot.val < n.val ∧ ∃ sock, (uRowsPs mem).row s.rows e.slot = ok (some sock)
  emptyRow : ∀ i, i.val < n.val → (uRowsPs mem).row s.rows i = ok none →
    pendingAtRow i tagged = [] ∧ handlePort ups i = nullPort
  fifo : ∀ i sock, i.val < n.val → (uRowsPs mem).row s.rows i = ok (some sock) →
    PublicSourceRow mem c q.udp ups entries i sock (pendingAtRow i tagged)
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧ ∃ sock, (uRowsPs mem).row s.rows entry.1 = ok (some sock)
  /-- Only a datagram to an IPv6 remote waits for a lookup. -/
  waits : ∀ e ∈ entries, e.wait ≠ .none → e.occ.isV6

/-- Whatever is queued, the table reads back. -/
theorem PublicSourceBody.reads {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries refusal) : TableReads mem n s where
  count := b.count
  views i sock inside read := let ⟨es, met, pay, tx⟩ := (b.fifo i sock inside read).tx; ⟨es, met, pay, tx.view⟩
  addresses := ⟨_, b.config.addresses⟩
  bootstrap := ⟨_, b.boot.mode, b.bootstrapMode⟩

/-- One of a row's own source checks, `sc`, made for the address `local_` the row
sends from. It is unchecked, or the host held that source. -/
def UdpRowCheckTrue (c : Cfg) (local_ : addresses.Address) (sc : SourceCheck) : Prop :=
  sc = .Unchecked ∨ sc = .Held ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs local_ = .Held

/-- Both checks of a row: for its bound address, or for the interface's source in
each family when it is bound to every one. And it has the permission to send from 0.0.0.0
only where the memory allows one. -/
def UdpRowChecksTrue (c : Cfg) (sock : Socket U P) : Prop :=
  (sock.bootstrap = .Acquiring → c.boot = .Acquiring) ∧ match sock.address with
  | none => UdpRowCheckTrue c (coldWildcardZeroAddr .v4) sock.checked4 ∧
      UdpRowCheckTrue c (coldWildcardZeroAddr .v6) sock.checked6
  | some (.V4 a) => UdpRowCheckTrue c (.V4 a) sock.checked4 ∧ sock.checked6 = .Unchecked
  | some (.V6 a) => sock.checked4 = .Unchecked ∧ UdpRowCheckTrue c (.V6 a) sock.checked6

def UdpTableChecksTrue (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState) : Prop :=
  ∀ i sock, (uRowsPs mem).row s.rows i = ok (some sock) → UdpRowChecksTrue c sock

/-- The UDP state `u` and its history. The host here is the one UDP has read, at the last
poll or `sync_sockets`: an address the stack was given or lost since is not in it yet, and
no `.Held` in this state says more than that. -/
structure PublicSourceState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List PublicUdpHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (entries : List PublicSourceEntry)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : PublicUdpKept facts₀ c₀ l h
  body : PublicSourceBody mem (cfgWithLive c₀ q.live) u q.res (publicUdpPortHistory h) n tagged entries
    refusal
  slotSound : u.send_error = none → q.res.ReportSlotSound
  /-- A datagram whose lookup failed stays queued only while a SEND error is owed. -/
  lookupSound : u.send_error = none → ∀ e ∈ entries, ∀ hop, e.wait ≠ .failed hop
  checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u

end State

/-- Each entry that waits for a lookup started to wait for it. -/
def PublicSourceLookupsLogged (entries : List PublicSourceEntry) (log : List PublicSourceLookupEvent) : Prop :=
  ∀ e ∈ entries, ∀ hop, e.wait.hop? = some hop → ∃ source, .waits e.occ source hop ∈ log

/-- The ordinary run, the one chronological log, and what is queued now. -/
structure PublicSourceHistory where
  ordinary : List RetainedUdpEvent
  log : PublicUdpLog
  entries : List PublicSourceEntry
  refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- `history` describes the rows of the native sockets `set`, `n` of them, however
many are in use. -/
def PublicSourceHistory.OnRows (history : PublicSourceHistory) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (set : Sockets) : Prop :=
  PublicSourceLookupsLogged history.entries history.log.lookups ∧
    ∃ q tagged, PublicSourceState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n set.udp.udp
      history.ordinary history.log.model q tagged history.entries history.refusal

/-- The history after a step that adds `ordinary` and `log` and leaves `entries` and
`refusal`. -/
def PublicSourceHistory.next (history : PublicSourceHistory) (ordinary : List RetainedUdpEvent)
    (log : PublicUdpLog) (entries : List PublicSourceEntry)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)) : PublicSourceHistory :=
  ⟨history.ordinary ++ ordinary, history.log ++ log, entries, refusal⟩

end StackGlue.Poll
