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

/-- `coldWildcardAt` at row `i` reads only the wildcards tracked on row `i`. -/
theorem coldWildcardAt_congr {tracked tracked' : List ColdWildcardTracked} {i : Usize}
    (hSame : ∀ t, t.occ.slot = i → (t ∈ tracked' ↔ t ∈ tracked)) (k : Nat) :
    coldWildcardAt tracked' i k = coldWildcardAt tracked i k := by
  rw [Bool.eq_iff_iff, coldWildcardAt_iff, coldWildcardAt_iff]
  exact ⟨fun ⟨t, hMem, hSlot, hPos⟩ => ⟨t, (hSame t hSlot).mp hMem, hSlot, hPos⟩,
    fun ⟨t, hMem, hSlot, hPos⟩ => ⟨t, (hSame t hSlot).mpr hMem, hSlot, hPos⟩⟩

theorem coldWildcardOrdinaryFrom_congr {tracked tracked' : List ColdWildcardTracked} {i : Usize}
    {k : Nat} {es : List Meta}
    (hSame : ∀ j, k ≤ j → j < k + es.length → coldWildcardAt tracked' i j = coldWildcardAt tracked i j) :
    coldWildcardOrdinaryFrom tracked' i k es = coldWildcardOrdinaryFrom tracked i k es := by
  unfold coldWildcardOrdinaryFrom
  congr 1
  refine List.filter_congr fun e he => ?_
  obtain ⟨lo, hi, _⟩ := List.mem_zipIdx he
  rw [hSame e.2 lo hi]

theorem coldWildcardOrdinaryFrom_untracked {tracked : List ColdWildcardTracked} {i : Usize}
    {k : Nat} {es : List Meta}
    (none : ∀ j, k ≤ j → j < k + es.length → coldWildcardAt tracked i j = false) :
    coldWildcardOrdinaryFrom tracked i k es = es := by
  unfold coldWildcardOrdinaryFrom
  rw [List.filter_eq_self.mpr fun e he => ?_, List.zipIdx_map_fst]
  obtain ⟨lo, hi, _⟩ := List.mem_zipIdx he
  simp [none e.2 lo hi]

theorem coldWildcardOrdinaryFrom_append (tracked : List ColdWildcardTracked) (i : Usize)
    (k : Nat) (es later : List Meta) :
    coldWildcardOrdinaryFrom tracked i k (es ++ later) =
      coldWildcardOrdinaryFrom tracked i k es ++
        coldWildcardOrdinaryFrom tracked i (k + es.length) later := by
  simp [coldWildcardOrdinaryFrom, List.zipIdx_append]

theorem coldWildcardOrdinaryFrom_tracked {tracked : List ColdWildcardTracked} {i : Usize}
    {k : Nat} (m : Meta) (at_ : coldWildcardAt tracked i k = true) :
    coldWildcardOrdinaryFrom tracked i k [m] = [] := by
  simp [coldWildcardOrdinaryFrom, at_]

theorem mem_of_coldWildcardOrdinaryFrom {tracked : List ColdWildcardTracked} {i : Usize}
    {k : Nat} {es : List Meta} {m : Meta} (h : m ∈ coldWildcardOrdinaryFrom tracked i k es) :
    m ∈ es := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
  obtain ⟨_, _, hEq⟩ := List.mem_zipIdx (List.mem_filter.mp he).1
  rw [hEq]; exact List.getElem_mem _

theorem coldWildcardOrdinaryFrom_waited (tracked : List ColdWildcardTracked) (i : Usize) (k : Nat)
    {pay pay' : List U8} {es waited : List Meta} (older : waited.map (waitingOf pay') = es.map (waitingOf pay)) :
    (coldWildcardOrdinaryFrom tracked i k waited).map (waitingOf pay') =
      (coldWildcardOrdinaryFrom tracked i k es).map (waitingOf pay) :=
  older_picked older k fun j => !coldWildcardAt tracked i j

/-- One tracked wildcard leaves exactly the entries before and after it. -/
theorem coldWildcardOrdinaryFrom_single {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    (before : List Meta) (m : Meta) (after : List Meta) :
    coldWildcardOrdinaryFrom [⟨occ, before.length, phase⟩] occ.slot 0 (before ++ [m] ++ after) =
      before ++ after := by
  rw [coldWildcardOrdinaryFrom_append, coldWildcardOrdinaryFrom_append,
    coldWildcardOrdinaryFrom_tracked m (by simp [coldWildcardAt]),
    coldWildcardOrdinaryFrom_untracked, coldWildcardOrdinaryFrom_untracked, List.append_nil]
  · intro j lo _
    simp only [List.length_append, List.length_singleton] at lo
    simp [coldWildcardAt]; omega
  · intro j _ hi
    simp [coldWildcardAt]; omega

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

/-- The table with its ordinary retained run and history. `wcLog` is carried
next to the run and, as in `ColdWildcardTableState`, no clause reads it. -/
structure ColdWildcardManyTableState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (wcLog : List ColdWildcardEvent) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
    n tagged tracked refusal
  slotSound : q.res.ReportSlotSound

/-- A finite list of queued wildcards (`tracked`), at most one wildcard whose
local refusal is still to be reported (`refusal`), and the ordinary run. -/
def ColdWildcardManyRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (tracked : List ColdWildcardTracked)
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (wcLog : List ColdWildcardEvent) : Prop :=
  ∃ q tagged, ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog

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

/-- With nothing tracked and no local refusal pending, the many-wildcard
relation is the ordinary retained one, whatever the wildcard log. -/
theorem coldWildcardMany_nil_iff {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {wcLog : List ColdWildcardEvent} :
    ColdWildcardManyRel mem c₀ facts₀ n u l h [] none wcLog ↔
      RetainedUdpBundleRel mem c₀ facts₀ n u l h :=
  ⟨fun ⟨q, tagged, st⟩ =>
    ⟨q, tagged, st.run, st.kept, coldWildcardManyBody_nil_iff.mp st.body, st.slotSound⟩,
   fun ⟨q, tagged, st⟩ =>
    ⟨q, tagged, st.run, st.kept, coldWildcardManyBody_nil_iff.mpr st.body, st.slotSound⟩⟩

/-! ## One occurrence -/

/-- The tracked list of a single occurrence: itself while it is queued. -/
def coldWildcardTrackedOf (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase) :
    List ColdWildcardTracked :=
  match phase with
  | .pendingUnsentRefusal _ => []
  | phase => [⟨occ, pos, phase⟩]

/-- The pending local refusal of a single occurrence. -/
def coldWildcardRefusalOf (occ : ColdWildcardOccurrence) (phase : ColdWildcardPhase) :
    Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal) :=
  match phase with
  | .pendingUnsentRefusal why => some (occ, why)
  | _ => none

/-- The wildcard's own row, read either way. -/
theorem coldWildcardManyRow_single_iff {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {q : Udp.Host.Run} {ups : List Up'} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {check : SourceCheck} (hCheck : phase.queuedCheck = some check)
    {sock : Socket U P} {pending : List Udp.Host.PendingSend} :
    ColdWildcardManyRow mem c q ups [⟨occ, pos, phase⟩] occ.slot sock pending ↔
      ColdWildcardRow mem c q ups occ pos check sock pending := by
  constructor
  · rintro ⟨handle, rx, es, met, pay, tx⟩
    obtain ⟨m, check', hAt, hCheck', hEntry⟩ := tx.wildcards _ (List.mem_singleton.mpr rfl) rfl
    obtain rfl := Option.some.inj (hCheck'.symm.trans hCheck)
    obtain ⟨hLt, hGet⟩ := List.getElem?_eq_some_iff.mp hAt
    dsimp only at hLt hGet
    have hSplit : es = es.take pos ++ [m] ++ es.drop (pos + 1) := by
      rw [← hGet, List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
    have hLen : (es.take pos).length = pos := by rw [List.length_take]; omega
    have hOrd := tx.ordinary
    have hView := tx.view
    rw [hSplit] at hOrd hView
    conv at hOrd in (ColdWildcardTracked.mk _ _ _) => rw [← hLen]
    rw [coldWildcardOrdinaryFrom_single] at hOrd
    exact ⟨handle, rx, _, m, _, met, pay, hView, tx.cap, hLen, hOrd, hEntry⟩
  · rintro ⟨handle, rx, before, m, after, met, pay, tx⟩
    obtain rfl := tx.posEq
    refine ⟨handle, rx, _, met, pay, tx.view, tx.cap, fun t hMem _ => ?_, ?_⟩
    · obtain rfl := List.mem_singleton.mp hMem
      exact ⟨m, check, by simp, hCheck, tx.entry⟩
    · rw [coldWildcardOrdinaryFrom_single]; exact tx.ordinary

private theorem single_at {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {i : Usize} {k : Nat} :
    coldWildcardAt [⟨occ, pos, phase⟩] i k = decide (occ.slot = i ∧ pos = k) := by
  simp [coldWildcardAt]

private theorem single_drop {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    {check : SourceCheck} (hCheck : phase.queuedCheck = some check) (i : Usize) :
    (if coldWildcardAt [⟨occ, pos, phase⟩] i 0 then 0 else 1) =
      if i = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome then 0 else 1 := by
  rw [single_at]
  simp only [hCheck, Option.isSome_some, and_true, decide_eq_true_eq, eq_comm (a := occ.slot)]

/-- The lift for a wildcard still in its queue. -/
private theorem manyBody_of_queued {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase} {check : SourceCheck} (hCheck : phase.queuedCheck = some check)
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hReport : ColdWildcardManyReport mem s q.udp.errors n none)
    (hPhase : ColdWildcardTracked.QueuedPhase ⟨occ, pos, phase⟩ c s.chosen s.send_error)
    (hHead : ∀ sock, (uRowsMany mem).row s.rows occ.slot = ok (some sock) →
      if pos = 0 then sock.wait_v6 = .None
      else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧
        HeadResolution sock.wait_v6 packet.resolution)
    (hRow : ∃ sock, (uRowsMany mem).row s.rows occ.slot = ok (some sock) ∧
      ColdWildcardRow mem c q.udp ups occ pos check sock (pendingAtRow occ.slot tagged)) :
    ColdWildcardManyBody mem c s q ups n tagged [⟨occ, pos, phase⟩] none := by
  obtain ⟨wildcard, hWildcard, hQueued⟩ := hRow
  exact { b with
    report := hReport
    ordered := List.pairwise_singleton _ _
    queuedPhase := fun t ht => by obtain rfl := List.mem_singleton.mp ht; exact hPhase
    present := fun t ht => by
      obtain rfl := List.mem_singleton.mp ht; exact ⟨b.slotLt, wildcard, hWildcard⟩
    heads := fun i sock hi hR hLen => by
      rw [single_at]
      by_cases hSlot : i = occ.slot
      · subst hSlot; simpa using hHead sock hR
      · simpa [Ne.symm hSlot] using b.headsOther i sock hi hSlot hR hLen
    emptyRow := fun i hi hR => (b.emptyRow i hi hR).2
    fifo := fun i sock hi hR => by
      by_cases hSlot : i = occ.slot
      · subst hSlot
        obtain rfl := Option.some.inj (Library.ok_inj (hWildcard.symm.trans hR))
        exact (coldWildcardManyRow_single_iff hCheck).mpr hQueued
      · exact (coldWildcardManyRow_untracked_iff (by simpa using Ne.symm hSlot)).mpr
          (b.fifoOther i sock hi hSlot hR)
    tailsReady := fun i packet hMem => b.tailsReady i packet (single_drop hCheck i ▸ hMem) }

/-- Every single-occurrence body, in each of its phases, is a many body. -/
theorem ColdWildcardBody.toMany {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase) :
    ColdWildcardManyBody mem c s q ups n tagged (coldWildcardTrackedOf occ pos phase)
      (coldWildcardRefusalOf occ phase) := by
  obtain ⟨sock, hRow, hAt⟩ := b.fifoAtSlot
  cases phase with
  | unchecked => exact manyBody_of_queued rfl b b.errs trivial b.headAtSlot ⟨sock, hRow, hAt⟩
  | syncedHeld => exact manyBody_of_queued rfl b b.errs hAt.1 b.headAtSlot ⟨sock, hRow, hAt.2⟩
  | prepared r =>
    obtain ⟨rfl, chosen, noError, fallback, address, queued⟩ := hAt
    exact manyBody_of_queued rfl b b.errs ⟨rfl, chosen, noError, fallback, address⟩ b.headAtSlot
      ⟨sock, hRow, queued⟩
  | pendingUnsentRefusal why =>
    exact { b with
      report := ⟨b.errs.1, b.errs.2.1, b.errs.2.2, b.slotLt, sock, hRow⟩
      ordered := .nil
      queuedPhase := by simp [coldWildcardTrackedOf]
      present := by simp [coldWildcardTrackedOf]
      heads := fun i sk hi hR hLen => by
        by_cases hSlot : i = occ.slot
        · subst hSlot; exact b.headAtSlot sk hR hLen
        · exact b.headsOther i sk hi hSlot hR hLen
      emptyRow := fun i hi hR => (b.emptyRow i hi hR).2
      fifo := fun i sk hi hR => by
        refine (coldWildcardManyRow_untracked_iff (by simp [coldWildcardTrackedOf])).mpr ?_
        by_cases hSlot : i = occ.slot
        · subst hSlot
          obtain rfl := Option.some.inj (Library.ok_inj (hRow.symm.trans hR))
          exact hAt
        · exact b.fifoOther i sk hi hSlot hR
      tailsReady := fun i packet hMem => b.tailsReady i packet (by
        simpa [coldWildcardTrackedOf, coldWildcardAt, ColdWildcardPhase.queuedCheck] using hMem) }

/-- Every single-occurrence state lifts: a queued occurrence is tracked at its
index, and one whose local refusal is pending is carried as that refusal. -/
theorem coldWildcardMany_of_single {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {occ : ColdWildcardOccurrence}
    {pos : Nat} {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ pos phase wcLog) :
    ColdWildcardManyRel mem c₀ facts₀ n u l h (coldWildcardTrackedOf occ pos phase)
      (coldWildcardRefusalOf occ phase) wcLog :=
  let ⟨q, tagged, st⟩ := rel
  ⟨q, tagged, st.run, st.kept, st.body.toMany, st.slotSound⟩

theorem ColdWildcardManyBody.restrict_single {mem : memory.Memory UM U P Rows Addr} {c : Cfg}
    {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {occ : ColdWildcardOccurrence} {pos : Nat}
    {phase : ColdWildcardPhase}
    (b : ColdWildcardManyBody mem c s q ups n tagged [⟨occ, pos, phase⟩] none) :
    ColdWildcardBody mem c s q ups n tagged occ pos phase := by
  have hPhase := b.queuedPhase _ (List.mem_singleton.mpr rfl)
  obtain ⟨slotLt, wildcard, hWildcard⟩ := b.present _ (List.mem_singleton.mpr rfl)
  dsimp only at slotLt hWildcard
  have hRow := b.fifo occ.slot wildcard slotLt hWildcard
  obtain ⟨check, hCheck⟩ : ∃ check, phase.queuedCheck = some check := by
    cases phase with
    | pendingUnsentRefusal _ => exact hPhase.elim
    | _ => exact ⟨_, rfl⟩
  have hQueued := (coldWildcardManyRow_single_iff hCheck).mp hRow
  have hNonempty : wildcard.tx.len ≠ 0#usize := by
    obtain ⟨before, m, after, met, pay, tx⟩ := hQueued.tx
    intro h0
    have := tx.view.len
    rw [h0] at this
    simp at this
  have hHead : ∀ sock, (uRowsMany mem).row s.rows occ.slot = ok (some sock) →
      if pos = 0 then sock.wait_v6 = .None
      else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧
        HeadResolution sock.wait_v6 packet.resolution := by
    intro sock hR
    obtain rfl := Option.some.inj (Library.ok_inj (hWildcard.symm.trans hR))
    simpa [single_at] using b.heads occ.slot wildcard slotLt hR hNonempty
  exact { b with
    slotLt := slotLt
    errs := by
      cases phase with
      | pendingUnsentRefusal _ => exact hPhase.elim
      | _ => exact b.report
    headsOther := fun i sock hi hSlot hR hLen => by
      simpa [single_at, Ne.symm hSlot] using b.heads i sock hi hR hLen
    headAtSlot := by
      cases phase with
      | pendingUnsentRefusal _ => exact hPhase.elim
      | _ => exact hHead
    emptyRow := fun i hi hR =>
      ⟨fun hSlot => (by subst hSlot; cases Library.ok_inj (hWildcard.symm.trans hR)), b.emptyRow i hi hR⟩
    fifoOther := fun i sock hi hSlot hR =>
      (coldWildcardManyRow_untracked_iff (by simpa using Ne.symm hSlot)).mp (b.fifo i sock hi hR)
    fifoAtSlot := by
      refine ⟨wildcard, hWildcard, ?_⟩
      cases phase with
      | pendingUnsentRefusal _ => exact hPhase.elim
      | unchecked => obtain rfl := Option.some.inj hCheck; exact hQueued
      | syncedHeld => obtain rfl := Option.some.inj hCheck; exact ⟨hPhase, hQueued⟩
      | prepared r =>
        obtain rfl := Option.some.inj hCheck
        obtain ⟨hPos, chosen, noError, fallback, address⟩ := hPhase
        dsimp only at hPos
        subst hPos
        exact ⟨rfl, chosen, noError, fallback, address, hQueued⟩
    tailsReady := fun i packet hMem => b.tailsReady i packet ((single_drop hCheck i).symm ▸ hMem) }

/-- One tracked occurrence and no pending local refusal: the single-occurrence
relation on the same UDP state, run, history, and log. The tracked phase is
`.unchecked`, `.syncedHeld`, or `.prepared`; the relation itself rules out the
refused one. -/
theorem coldWildcardMany_restrict_single {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {occ : ColdWildcardOccurrence}
    {pos : Nat} {phase : ColdWildcardPhase} {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h [⟨occ, pos, phase⟩] none wcLog) :
    ColdWildcardAdmissionRel mem c₀ facts₀ n u l h occ pos phase wcLog :=
  let ⟨q, tagged, st⟩ := rel
  ⟨q, tagged, st.run, st.kept, st.body.restrict_single, st.slotSound⟩

end ColdWildcardManyState

#print axioms coldWildcardMany_nil_iff
#print axioms coldWildcardMany_of_single
#print axioms coldWildcardMany_restrict_single

end StackGlue.Poll
