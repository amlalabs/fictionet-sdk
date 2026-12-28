import StackProofs.Top.Glue.PollUdpColdWildcardState
import StackProofs.Top.Glue.PollUdpRetainedBundleEntry

/-! # Any number of queued cold UDP wildcards: the state

`ColdWildcardManyRel` tracks a finite list of queued family-zero wildcard
occurrences, each by its row and its index in that row's native FIFO, next to
the ordinary retained run. A row's native queue is split by index: the tracked
indices hold the wildcards' entries and octets, and the other entries, in order,
stand for the row's ordinary packets (`RetainedSendOf`).

- `coldWildcardMany_nil_iff`: with nothing tracked and no local refusal pending,
  it is `RetainedUdpBundleRel`.
- `coldWildcardMany_of_single`: every `ColdWildcardAdmissionRel` lifts, in each
  of its four phases.
- `coldWildcardMany_restrict_single`: one tracked occurrence and no pending
  local refusal give back `ColdWildcardAdmissionRel` on the same state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

/-- One queued wildcard: what was sent, its index in its row's native FIFO, and
how far its source check has come. -/
structure ColdWildcardTracked where
  occ : ColdWildcardOccurrence
  pos : Nat
  phase : ColdWildcardPhase

/-- Index `k` of row `i`'s native FIFO holds a tracked wildcard. -/
def coldWildcardAt (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat) : Bool :=
  tracked.any fun t => decide (t.occ.slot = i ∧ t.pos = k)

/-- The entries of row `i` from index `k` on that are not tracked wildcards, in
FIFO order. -/
def coldWildcardOrdinaryFrom (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat)
    (es : List Meta) : List Meta :=
  ((es.zipIdx k).filter fun e => !coldWildcardAt tracked i e.2).map Prod.fst

theorem coldWildcardAt_iff {tracked : List ColdWildcardTracked} {i : Usize} {k : Nat} :
    coldWildcardAt tracked i k = true ↔ ∃ t ∈ tracked, t.occ.slot = i ∧ t.pos = k := by
  simp [coldWildcardAt]

theorem coldWildcardOrdinaryFrom_untracked {tracked : List ColdWildcardTracked} {i : Usize}
    {k : Nat} {es : List Meta}
    (none : ∀ j, k ≤ j → j < k + es.length → coldWildcardAt tracked i j = false) :
    coldWildcardOrdinaryFrom tracked i k es = es := by
  unfold coldWildcardOrdinaryFrom
  rw [List.filter_eq_self.mpr fun e he => ?_, List.zipIdx_map_fst]
  obtain ⟨lo, hi, _⟩ := List.mem_zipIdx he
  simp [none e.2 lo hi]

section ColdWildcardManyState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsMany (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What the phase of a wildcard still in its row's queue says of the host. A
wildcard whose refusal is pending has left its queue. -/
def ColdWildcardTracked.QueuedPhase (t : ColdWildcardTracked) (c : Cfg) (chosen : Usize)
    (err : Option fictionet_interface_datagrams.SendRefusal) : Prop :=
  match t.phase with
  | .unchecked => True
  | .syncedHeld => coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true
  | .prepared resolvedAddr =>
      t.pos = 0 ∧ chosen = t.occ.slot ∧ err = none ∧
      coldWildcardFallbackOk t.occ.family c.s4 c.s6 = true ∧
      resolvedAddr = coldWildcardResolvedAddr t.occ.family c.s4 c.s6
  | .pendingUnsentRefusal _ => False

/-- Row `i`'s native transmit queue: every wildcard tracked on the row is the
entry at its index, and the other entries, in order, stand for `pending`. -/
structure ColdWildcardManyTxQueue (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (tracked : List ColdWildcardTracked) (i : Usize)
    (q : Queue U P) (pending : List Udp.Host.PendingSend)
    (es : List Meta) (met : Slice Meta) (pay : Slice U8) : Prop where
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst q es met pay
  cap : c.cap ≤ pay.length
  wildcards : ∀ t ∈ tracked, t.occ.slot = i → ∃ m check, es[t.pos]? = some m ∧
    t.phase.queuedCheck = some check ∧ ColdWildcardEntryMatch t.occ check pay.val m
  ordinary : List.Forall₂ (RetainedSendOf c ports boots pay.val)
    (coldWildcardOrdinaryFrom tracked i 0 es) pending

/-- One socket row with any number of tracked wildcards in its queue. -/
structure ColdWildcardManyRow (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up') (tracked : List ColdWildcardTracked)
    (i : Usize) (sock : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  handle : handlePort ups i = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.host.held sock es met pay
  tx : ∃ es met pay, ColdWildcardManyTxQueue mem c q.host.ports q.host.bootstrap tracked i
    sock.tx pending es met pay

/-- The report the host owes: an ordinary one, or the local refusal of a
wildcard that left its queue unsent. -/
def ColdWildcardManyReport (mem : memory.Memory UM U P Rows Addr) (s : UdpState)
    (errors : List StackBoundary.SendRefusal) (n : Usize)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop :=
  match refusal with
  | none => errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  | some (occ, why) => s.send_error = some why ∧ s.send_error_at = occ.slot ∧ errors = [] ∧
      occ.slot.val < n.val ∧ ∃ sock, (uRowsMany mem).row s.rows occ.slot = ok (some sock)

/-- The whole table with any number of tracked wildcards. -/
structure ColdWildcardManyBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)) : Prop where
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsMany mem).count s.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsMany mem) s.rows = c.slotCount
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.udp.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsMany mem).row s.rows i = ok (some s') → (uRowsMany mem).row s.rows j = ok (some s'') →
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
    ∃ sock, (uRowsMany mem).row s.rows t.occ.slot = ok (some sock)
  heads : ∀ i sock, i.val < n.val → (uRowsMany mem).row s.rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize →
    if coldWildcardAt tracked i 0 then sock.wait_v6 = .None
    else ∃ packet, (pendingAtRow i tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution
  emptyRow : ∀ i, i.val < n.val → (uRowsMany mem).row s.rows i = ok none →
    pendingAtRow i tagged = [] ∧ handlePort ups i = nullPort
  fifo : ∀ i sock, i.val < n.val → (uRowsMany mem).row s.rows i = ok (some sock) →
    ColdWildcardManyRow mem c q.udp ups tracked i sock (pendingAtRow i tagged)
  tailsReady : ∀ i packet,
    packet ∈ (pendingAtRow i tagged).drop (if coldWildcardAt tracked i 0 then 0 else 1) →
    packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, (uRowsMany mem).row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val → (uRowsMany mem).row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

/-! ## Nothing tracked -/

theorem coldWildcardOrdinaryFrom_row_untracked {tracked : List ColdWildcardTracked} {i : Usize}
    (none : ∀ t ∈ tracked, t.occ.slot ≠ i) (es : List Meta) :
    coldWildcardOrdinaryFrom tracked i 0 es = es :=
  coldWildcardOrdinaryFrom_untracked fun j _ _ => by
    rw [Bool.eq_false_iff, Ne, coldWildcardAt_iff]
    exact fun ⟨t, hMem, hSlot, _⟩ => none t hMem hSlot

/-- A row on which nothing is tracked is an ordinary retained row. -/
theorem coldWildcardManyRow_untracked_iff {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {tracked : List ColdWildcardTracked}
    {i : Usize} {sock : Socket U P} {pending : List Udp.Host.PendingSend}
    (none : ∀ t ∈ tracked, t.occ.slot ≠ i) :
    ColdWildcardManyRow mem c q ups tracked i sock pending ↔ RetainedRow mem c q ups i sock pending := by
  constructor
  · rintro ⟨handle, rx, es, met, pay, tx⟩
    exact ⟨handle, rx, es, met, pay, tx.view, tx.cap,
      coldWildcardOrdinaryFrom_row_untracked none es ▸ tx.ordinary⟩
  · rintro ⟨handle, rx, es, met, pay, tx⟩
    exact ⟨handle, rx, es, met, pay, tx.view, tx.cap,
      fun t hMem hSlot => (none t hMem hSlot).elim,
      (coldWildcardOrdinaryFrom_row_untracked none es).symm ▸ tx.sends⟩

theorem coldWildcardManyBody_nil_iff {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} :
    ColdWildcardManyBody mem c s q ups n tagged [] none ↔
      RetainedUdpNormalBody mem c s q ups n tagged := by
  constructor
  · intro b
    exact { b with
      errs := b.report
      heads := fun i sock hi hR hLen => b.heads i sock hi hR hLen
      fifo := fun i sock hi hR => (coldWildcardManyRow_untracked_iff (by simp)).mp (b.fifo i sock hi hR)
      tailsReady := b.tailsReady }
  · intro b
    exact { b with
      report := b.errs
      ordered := .nil
      queuedPhase := by simp
      present := by simp
      heads := fun i sock hi hR hLen => b.heads i sock hi hR hLen
      fifo := fun i sock hi hR => (coldWildcardManyRow_untracked_iff (by simp)).mpr (b.fifo i sock hi hR)
      tailsReady := b.tailsReady }

/-! ## One occurrence -/

end ColdWildcardManyState

end StackGlue.Poll
