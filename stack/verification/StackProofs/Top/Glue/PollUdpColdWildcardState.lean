import StackProofs.Top.Glue.PollUdpRetainedBundleSync
import StackProofs.Top.Glue.PollUdpColdWildcardBridge
import UdpLayer.Top.SendQueue

/-! # Cold UDP wildcard admission state, events, and separation invariants

Defines the separate single-wildcard admission state (`ColdWildcardOccurrence`,
`ColdWildcardPhase`, `ColdWildcardEvent`, `ColdWildcardTxQueue`,
`ColdWildcardBody`, `ColdWildcardTableState`, `ColdWildcardAdmissionRel`)
outside `RetainedAcceptedEntry` and `RetainedUdpBundleRel`.

A single tracked family-zero wildcard occurrence (`V4 [0; 4]` or `V6 [0; 16]`)
is indexed by its exact row and FIFO position `(occ.slot, pos)` while all other
rows `j ≠ occ.slot` and all other queued entries on row `occ.slot` preserve
their exact `RetainedRow` / `RetainedSendOf` correspondence. (Repeated pre-poll
wildcard enqueues would require a compositional multi-wildcard relation.)

Proves exact separation invariants:
- neither `.unchecked`, `.syncedHeld`, nor `.prepared` satisfies
  `RetainedAcceptedEntry`, `RetainedTableAccepted`, `RetainedUdpNormalBody`, or
  nonzero `UdpLayerSim.CheckedSource`;
- stored zero placeholders are never classified as named `Withdrawn` and never
  trigger `unspecified_source` (even when `bootstrap.mode = .V4`);
- `StrictRechecked` on a stored zero placeholder yields `.Held` iff the reached
  same-family fallback is nonzero and non-group, and `.Unchecked` otherwise
  (including loss of a previously held fallback), with unchanged `local`,
  `remote`, `port`, `offset`, `len`, and payload bytes. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardAdmissionState

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsWc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- IP family of a tracked cold wildcard occurrence. -/
inductive ColdWildcardFamily where
  | v4
  | v6
deriving DecidableEq, Repr

/-- Family-zero local placeholder stored in `Meta.local` by `UdpSockets.send_slice`
on an unbound-address socket row (`row.address = none`, `to.local` the unspecified address). -/
def coldWildcardZeroAddr : ColdWildcardFamily → addresses.Address
  | .v4 => .V4 (Array.repeat 4#usize 0#u8)
  | .v6 => .V6 (Array.repeat 16#usize 0#u8)

/-- Remote address matches the wildcard family and is nonzero. -/
def coldWildcardFamilyMatches : ColdWildcardFamily → addresses.Address → Prop
  | .v4, a => ∃ o, a = .V4 o ∧ core.num.U32.from_be_bytes o ≠ 0#u32
  | .v6, a => ∃ o, a = .V6 o ∧ core.num.U128.from_be_bytes o ≠ 0#u128

/-- Same-family fallback check: the host has a nonzero, non-group default source
in the wildcard's family. -/
def coldWildcardFallbackOk (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) : Bool :=
  match fam with
  | .v4 => decide (s4 ≠ 0#u32) && !(UdpEffect.isGroup4 s4)
  | .v6 => decide (s6 ≠ 0#u128) && !(UdpEffect.isGroup6 s6)

/-- Reached source address selected by native `resolved` for a family-zero
wildcard occurrence. -/
def coldWildcardResolvedAddr (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) : addresses.Address :=
  match fam with
  | .v4 => .V4 (core.num.U32.to_be_bytes s4)
  | .v6 => .V6 (core.num.U128.to_be_bytes s6)

theorem coldWildcardZeroAddr_zero (fam : ColdWildcardFamily) :
    (toAddress (coldWildcardZeroAddr fam)).zero = true := by
  cases fam <;> rfl

theorem coldWildcard_same_family {fam : ColdWildcardFamily} {rem : addresses.Address}
    (hm : coldWildcardFamilyMatches fam rem) :
    same_family (coldWildcardZeroAddr fam) rem = ok true := by
  cases fam with
  | v4 => obtain ⟨o, rfl, _⟩ := hm; rfl
  | v6 => obtain ⟨o, rfl, _⟩ := hm; rfl

theorem coldWildcard_checkOf_eq (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128)
    (addrs : UdpEffect.AddressLists) :
    UdpEffect.checkOf s4 s6 addrs (coldWildcardZeroAddr fam) =
      if coldWildcardFallbackOk fam s4 s6 then .Held else .Unchecked := by
  cases fam with
  | v4 =>
    have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    unfold UdpEffect.checkOf UdpEffect.checkHeld coldWildcardZeroAddr coldWildcardFallbackOk
    simp [hZ]
  | v6 =>
    have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    unfold UdpEffect.checkOf UdpEffect.checkHeld coldWildcardZeroAddr coldWildcardFallbackOk
    simp [hZ]

theorem coldWildcard_resolved_eq (fam : ColdWildcardFamily) (s4 : U32) (s6 : U128) :
    resolved (coldWildcardZeroAddr fam) s4 s6 = ok (coldWildcardResolvedAddr fam s4 s6) := by
  cases fam with
  | v4 =>
    have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    simp [coldWildcardZeroAddr, coldWildcardResolvedAddr, resolved, hZ, addresses.Address.v4, lift]
  | v6 =>
    have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    simp [coldWildcardZeroAddr, coldWildcardResolvedAddr, resolved, hZ, addresses.Address.v6, lift]

theorem coldWildcard_resolved_ne_zero {fam : ColdWildcardFamily} {s4 : U32} {s6 : U128}
    (hOk : coldWildcardFallbackOk fam s4 s6 = true) :
    coldWildcardResolvedAddr fam s4 s6 ≠ coldWildcardZeroAddr fam := by
  cases fam with
  | v4 =>
    have hNz : s4 ≠ 0#u32 := by
      unfold coldWildcardFallbackOk at hOk
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hOk).1
    intro hEq
    have hArr := addresses.Address.V4.inj hEq
    have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
    have hBack := congrArg core.num.U32.from_be_bytes hArr
    rw [from_to_u32, hZ] at hBack
    exact hNz hBack
  | v6 =>
    have hNz : s6 ≠ 0#u128 := by
      unfold coldWildcardFallbackOk at hOk
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp hOk).1
    intro hEq
    have hArr := addresses.Address.V6.inj hEq
    have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
      apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
    have hBack := congrArg core.num.U128.from_be_bytes hArr
    rw [from_to_u128, hZ] at hBack
    exact hNz hBack

/-- Immutable identity of one tracked cold wildcard send occurrence queued via
`UdpSockets.send_slice`. -/
structure ColdWildcardOccurrence where
  slot : Usize
  family : ColdWildcardFamily
  srcPort : U16
  dstPort : U16
  remote : addresses.Address
  hop : Option U8
  df : fictionet_interface_datagrams.DfMode
  payload : List U8
  remoteOk : coldWildcardFamilyMatches family remote
  srcPortNz : srcPort ≠ 0#u16
  dstPortNz : dstPort ≠ 0#u16

/-- Lifecycle phase of the single tracked cold wildcard occurrence prior to
re-entering `RetainedUdpBundleRel`. -/
inductive ColdWildcardPhase where
  | unchecked
  | syncedHeld
  | prepared (resolvedAddr : addresses.Address)
  | pendingUnsentRefusal (why : fictionet_interface_datagrams.SendRefusal)

/-- Native `SourceCheck` carried by the queued entry while still in `row.tx`. -/
def ColdWildcardPhase.queuedCheck : ColdWildcardPhase → Option SourceCheck
  | .unchecked => some .Unchecked
  | .syncedHeld => some .Held
  | .prepared _ => some .Held
  | .pendingUnsentRefusal _ => none

/-- Separate event log recording the native lifecycle transitions of the single
tracked cold wildcard occurrence. -/
inductive ColdWildcardEvent where
  | enqueueUnchecked (occ : ColdWildcardOccurrence) (pos : Nat)
  | syncStayUnchecked (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | syncPromoteHeld (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | syncLoseFallback (occ : ColdWildcardOccurrence) (pos : Nat) (live : UdpLiveCfg)
  | prepareSelectSource (occ : ColdWildcardOccurrence) (resolvedAddr : addresses.Address)
  | emitReachedSource (occ : ColdWildcardOccurrence) (resolvedAddr : addresses.Address) (wire : List U8)
  | unsentRefusal (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal)
  | drainUnsentRefusal (occ : ColdWildcardOccurrence) (why : fictionet_interface_datagrams.SendRefusal) (report : Ab)
  | closeDiscard (occ : ColdWildcardOccurrence)

/-- Exact metadata and payload match for the queued cold wildcard entry. -/
structure ColdWildcardEntryMatch (occ : ColdWildcardOccurrence) (sc : SourceCheck)
    (pay : List U8) (m : Meta) : Prop where
  localEq : m.local = coldWildcardZeroAddr occ.family
  remoteEq : m.remote = occ.remote
  portEq : m.port = occ.dstPort
  entryEq : m.entry = .Outbound occ.srcPort sc 0#u8 occ.hop occ.df
  octetsEq : UdpQueue.octetsOf pay m = occ.payload
  lenEq : m.len.val = occ.payload.length

/-- A wildcard's entry is read by the datagram it stands for. -/
theorem ColdWildcardEntryMatch.same {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay pay' : List U8}
    {m m' : Meta} (h : ColdWildcardEntryMatch occ sc pay m) (same_ : waitingOf pay' m' = waitingOf pay m) :
    ColdWildcardEntryMatch occ sc pay' m' := by
  obtain ⟨hLocal, hRemote, hPort, hLen, hEntry, hOct⟩ := Waiting.mk.inj same_
  exact ⟨hLocal.trans h.localEq, hRemote.trans h.remoteEq, hPort.trans h.portEq, hEntry.trans h.entryEq,
    hOct.trans h.octetsEq, by rw [hLen]; exact h.lenEq⟩

/-- Native `StrictRechecked` on a stored zero-address wildcard entry preserves
all metadata and payload bytes, promotes `.Unchecked → .Held` when the reached
same-family fallback is nonzero and non-group, drops a previously held fallback
back to `.Unchecked` when absent, and never classifies stored zero as named
`Withdrawn`. -/
theorem ColdWildcardEntryMatch.recheck {occ : ColdWildcardOccurrence} {sc : SourceCheck}
    {pay : List U8} {m m' : Meta} {s4 : U32} {s6 : U128} {addrs : UdpEffect.AddressLists}
    (hMatch : ColdWildcardEntryMatch occ sc pay m)
    (hSc : sc = .Unchecked ∨ sc = .Held)
    (hRec : StrictRechecked s4 s6 addrs m m') :
    ColdWildcardEntryMatch occ (if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked)
      pay m' ∧
    m'.local = m.local ∧ m'.remote = m.remote ∧ m'.port = m.port ∧
    m'.offset = m.offset ∧ m'.len = m.len := by
  unfold StrictRechecked UdpQueue.QueueRechecked at hRec
  obtain ⟨hFields, hEntRaw⟩ := hRec
  have hSame : m'.local = m.local ∧ m'.remote = m.remote ∧ m'.port = m.port ∧
      m'.offset = m.offset ∧ m'.len = m.len := by
    have sameLocal := congrArg Meta.local hFields
    have sameRemote := congrArg Meta.remote hFields
    have samePort := congrArg Meta.port hFields
    have sameOffset := congrArg Meta.offset hFields
    have sameLength := congrArg Meta.len hFields
    exact ⟨sameLocal, sameRemote, samePort, sameOffset, sameLength⟩
  have hFam : same_family m.local m.remote = ok true := by
    rw [hMatch.localEq, hMatch.remoteEq]
    exact coldWildcard_same_family occ.remoteOk
  have hNotNamed : namedSource m.local = false := by
    rw [hMatch.localEq]
    cases occ.family with
    | v4 =>
      have hZ : core.num.U32.from_be_bytes (Array.repeat 4#usize 0#u8) = 0#u32 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u32_from_be_bytes]; decide
      unfold namedSource coldWildcardZeroAddr; simp [hZ]
    | v6 =>
      have hZ : core.num.U128.from_be_bytes (Array.repeat 16#usize 0#u8) = 0#u128 := by
        apply UScalar.eq_of_val_eq; rw [CodecMeaning.u128_from_be_bytes]; decide
      unfold namedSource coldWildcardZeroAddr; simp [hZ]
  have hChk : UdpEffect.checkOf s4 s6 addrs m.local =
      if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked := by
    rw [hMatch.localEq]; exact coldWildcard_checkOf_eq occ.family s4 s6 addrs
  rw [hMatch.entryEq] at hEntRaw
  have hEnt' : m'.entry =
      .Outbound occ.srcPort (if coldWildcardFallbackOk occ.family s4 s6 then .Held else .Unchecked)
        0#u8 occ.hop occ.df := by
    rcases hSc with rfl | rfl
    · obtain ⟨sc', hM', hSc'⟩ := hEntRaw
      have hEq := hSc' hFam
      rw [← hEq, hChk] at hM'
      cases hFb : coldWildcardFallbackOk occ.family s4 s6 <;>
        simpa [hFb, recheckOf, hNotNamed] using hM'
    · obtain ⟨sc', hM', hSc'⟩ := hEntRaw
      have hEq := hSc' hFam
      rw [← hEq, hChk] at hM'
      cases hFb : coldWildcardFallbackOk occ.family s4 s6 <;>
        simpa [hFb, recheckOf, hNotNamed] using hM'
  have hOct' : UdpQueue.octetsOf pay m' = occ.payload := by
    unfold UdpQueue.octetsOf
    rw [hSame.2.2.2.1, hSame.2.2.2.2]
    exact hMatch.octetsEq
  exact ⟨⟨hSame.1.trans hMatch.localEq, hSame.2.1.trans hMatch.remoteEq,
    hSame.2.2.1.trans hMatch.portEq, hEnt', hOct',
    (congrArg UScalar.val hSame.2.2.2.2).trans hMatch.lenEq⟩, hSame⟩

/-- Explicit separation: a tracked cold wildcard occurrence never satisfies
`RetainedAcceptedEntry` (whether `.Unchecked` or `.Held`). -/
theorem coldWildcardEntry_not_retainedAccepted
    {c : Cfg} {ports boots : List Udp.Host.ReceivePort}
    {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay : List U8}
    {m : Meta} {ps : Udp.Host.PendingSend}
    (hMatch : ColdWildcardEntryMatch occ sc pay m)
    (hSc : sc = .Unchecked ∨ sc = .Held) :
    ¬ RetainedAcceptedEntry c ports boots m ps :=
  zero_wildcard_not_retained_accepted
    (by rw [hMatch.localEq]; exact coldWildcardZeroAddr_zero occ.family)
    hMatch.entryEq hSc

/-- Explicit separation: whenever the host has a nonzero source in the wildcard's
family, the stored family-zero entry refutes `UdpLayerSim.CheckedSource`. -/
theorem coldWildcardEntry_refutes_checkedSource
    {c : Cfg} {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (hMatch : ColdWildcardEntryMatch occ sc pay m)
    (hOk : coldWildcardFallbackOk occ.family c.s4 c.s6 = true) :
    ¬ UdpLayerSim.CheckedSource c m sc := by
  cases hFam : occ.family with
  | v4 =>
    rw [hFam] at hOk
    have hNz : c.s4 ≠ 0#u32 := of_decide_eq_true (Bool.and_eq_true_iff.mp hOk).1
    exact builder_wildcard_placeholder_refutes_checkedSource
      (Or.inl ⟨(by simpa only [hFam, coldWildcardZeroAddr] using hMatch.localEq), hNz⟩)
  | v6 =>
    rw [hFam] at hOk
    have hNz : c.s6 ≠ 0#u128 := of_decide_eq_true (Bool.and_eq_true_iff.mp hOk).1
    exact builder_wildcard_placeholder_refutes_checkedSource
      (Or.inr ⟨(by simpa only [hFam, coldWildcardZeroAddr] using hMatch.localEq), hNz⟩)

/-- Explicit bootstrap separation: a cold wildcard occurrence (`.Unchecked` or
`.Held`) never satisfies `unspecified_source`, even when `boot.mode = .V4`. -/
theorem coldWildcard_not_bootstrap_unspecified
    {mem : memory.Memory UM U P Rows Addr} {occ : ColdWildcardOccurrence} {sc : SourceCheck} {pay : List U8} {m : Meta}
    (boot : fictionet_layer_udp.BootstrapMode UM)
    (hMatch : ColdWildcardEntryMatch occ sc pay m)
    (hSc : sc = .Unchecked ∨ sc = .Held) :
    unspecified_source mem m boot = ok false := by
  unfold unspecified_source
  rw [hMatch.entryEq]
  rcases hSc with rfl | rfl <;> simp [bind_ok]

/-- Transmit queue of row `occ.slot` containing one tracked cold wildcard entry
`m` at exact FIFO index `pos` (`esBefore.length = pos`), while every other entry
in `esBefore ++ esAfter` satisfies `RetainedSendOf` against `pending`. -/
structure ColdWildcardTxQueue (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (ports boots : List Udp.Host.ReceivePort)
    (occ : ColdWildcardOccurrence) (pos : Nat) (sc : SourceCheck)
    (q : Queue U P) (pending : List Udp.Host.PendingSend)
    (esBefore : List Meta) (m : Meta) (esAfter : List Meta)
    (met : Slice Meta) (pay : Slice U8) : Prop where
  view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst q (esBefore ++ [m] ++ esAfter) met pay
  cap : c.cap ≤ pay.length
  posEq : esBefore.length = pos
  ordinary : List.Forall₂ (RetainedSendOf c ports boots pay.val) (esBefore ++ esAfter) pending
  entry : ColdWildcardEntryMatch occ sc pay.val m

/-- Row correspondence at `occ.slot` while the single tracked cold wildcard
occurrence is queued at FIFO position `pos` with source check `sc`. -/
structure ColdWildcardRow (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (q : Udp.Host.Run) (ups : List Up')
    (occ : ColdWildcardOccurrence) (pos : Nat) (sc : SourceCheck)
    (sock : Socket U P) (pending : List Udp.Host.PendingSend) : Prop where
  handle : handlePort ups occ.slot = if sock.port = 0#u16 then nullPort else portOfSock sock
  rx : ∃ es met pay, RxQueue mem.coreconvertAsRefSelf_MetaSliceMetaInst
    mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q.host.held sock es met pay
  tx : ∃ esBefore m esAfter met pay,
    ColdWildcardTxQueue mem c q.host.ports q.host.bootstrap occ pos sc sock.tx pending
      esBefore m esAfter met pay

/-- Table-wide invariant for a single tracked cold wildcard occurrence `(occ, pos, phase)`
alongside an ordinary live `RetainedUdpNormalBody` table on all other rows `j ≠ occ.slot`
and all other entries on row `occ.slot`. -/
structure ColdWildcardBody (mem : memory.Memory UM U P Rows Addr)
    (c : Cfg) (s : UdpState) (q : Udp.Host.RunWithResolution)
    (ups : List Up') (n : Usize) (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase) : Prop where
  slotLt : occ.slot.val < n.val
  config : SimConfig mem c s.source4 s.source6 s.size4_max s.size6_max s.addresses
  bootstrapMode : s.bootstrap.mode = c.boot
  ephemeral : s.ephemeral_key = c.ephemeralKey ∧ s.ephemeral_binds.val = q.udp.ephemeralBinds % 2 ^ 64
  count : (uRowsWc mem).count s.rows = ok n
  slots : Udp.Host.udpSlotCount (uRowsWc mem) s.rows = c.slotCount
  ports : ∀ p, p ∈ q.udp.host.ports ↔ ∃ i s', BoundAt mem s.rows n i s' ∧ p = portOfSock s'
  nodup : q.udp.host.ports.Nodup
  apart : ∀ i j s' s'', i.val < n.val → j.val < n.val →
    (uRowsWc mem).row s.rows i = ok (some s') → (uRowsWc mem).row s.rows j = ok (some s'') →
    s'.port ≠ 0#u16 → s''.port ≠ 0#u16 → i ≠ j → ¬ (portOfSock s').Overlaps (portOfSock s'')
  heldPorts : ∀ d ∈ q.udp.host.held, d.port ∈ q.udp.host.ports
  errs : match phase with
    | .pendingUnsentRefusal why =>
        s.send_error = some why ∧ s.send_error_at = occ.slot ∧ q.udp.errors = []
    | _ =>
        q.udp.errors = match s.send_error with | none => [] | some f => [ipSendRefusalOf f]
  sentBound : q.udp.errors.length ≤ q.udp.host.sent
  perm : ((List.range n.val).flatMap (fun i =>
    tagged.filterMap fun e => if e.1.val = i then some e.2.taken else none)).Perm q.udp.sending
  far : ∀ i : Usize, n.val ≤ i.val → handlePort ups i = nullPort
  boot : BootOk mem c s.rows q.udp.host.bootstrap n
  agrees : q.agrees
  queueMap : tagged.map Prod.snd = q.pending
  headsOther : ∀ i sock, i.val < n.val → i ≠ occ.slot →
    (uRowsWc mem).row s.rows i = ok (some sock) →
    sock.tx.len ≠ 0#usize →
    ∃ packet, (pendingAtRow i tagged).head? = some packet ∧ HeadResolution sock.wait_v6 packet.resolution
  headAtSlot : ∀ sock, (uRowsWc mem).row s.rows occ.slot = ok (some sock) →
    match phase with
    | .pendingUnsentRefusal _ =>
        sock.tx.len ≠ 0#usize →
          ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧
            HeadResolution sock.wait_v6 packet.resolution
    | _ =>
        if pos = 0 then sock.wait_v6 = .None
        else ∃ packet, (pendingAtRow occ.slot tagged).head? = some packet ∧
          HeadResolution sock.wait_v6 packet.resolution
  emptyRow : ∀ i, i.val < n.val → (uRowsWc mem).row s.rows i = ok none →
    i ≠ occ.slot ∧ pendingAtRow i tagged = [] ∧ handlePort ups i = nullPort
  fifoOther : ∀ i sock, i.val < n.val → i ≠ occ.slot →
    (uRowsWc mem).row s.rows i = ok (some sock) →
    RetainedRow mem c q.udp ups i sock (pendingAtRow i tagged)
  fifoAtSlot : ∃ sock, (uRowsWc mem).row s.rows occ.slot = ok (some sock) ∧
    match phase with
    | .unchecked =>
        ColdWildcardRow mem c q.udp ups occ pos .Unchecked sock (pendingAtRow occ.slot tagged)
    | .syncedHeld =>
        coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
        ColdWildcardRow mem c q.udp ups occ pos .Held sock (pendingAtRow occ.slot tagged)
    | .prepared resolvedAddr =>
        pos = 0 ∧ s.chosen = occ.slot ∧ s.send_error = none ∧
        coldWildcardFallbackOk occ.family c.s4 c.s6 = true ∧
        resolvedAddr = coldWildcardResolvedAddr occ.family c.s4 c.s6 ∧
        ColdWildcardRow mem c q.udp ups occ 0 .Held sock (pendingAtRow occ.slot tagged)
    | .pendingUnsentRefusal _ =>
        RetainedRow mem c q.udp ups occ.slot sock (pendingAtRow occ.slot tagged)
  tailsReady : ∀ i packet,
    packet ∈ (pendingAtRow i tagged).drop (if i = occ.slot ∧ pos = 0 ∧ phase.queuedCheck.isSome then 0 else 1) →
    packet.resolution = .ready
  tagPresent : ∀ entry ∈ tagged, entry.1.val < n.val ∧
    ∃ sock, (uRowsWc mem).row s.rows entry.1 = ok (some sock)
  emptyReady : ∀ i sock, i.val < n.val → (uRowsWc mem).row s.rows i = ok (some sock) →
    sock.tx.len = 0#usize → sock.wait_v6 = .None

/-- Full cold wildcard admission state carrying the ordinary retained run
`(l, h, q, tagged)` plus the tracked wildcard `(occ, pos, phase)` and its
separate event log `wcLog`. -/
structure ColdWildcardTableState (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (wcLog : List ColdWildcardEvent) : Prop where
  run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q
  kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h
  body : ColdWildcardBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h))
    n tagged occ pos phase
  slotSound : q.res.ReportSlotSound

/-- Existential cold wildcard admission relation, separate from
`RetainedUdpBundleRel`. -/
def ColdWildcardAdmissionRel (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize) (u : UdpState)
    (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (occ : ColdWildcardOccurrence) (pos : Nat) (phase : ColdWildcardPhase)
    (wcLog : List ColdWildcardEvent) : Prop :=
  ∃ q tagged, ColdWildcardTableState mem c₀ facts₀ n u l h q tagged occ pos phase wcLog

/-- Explicit negative invariant: while the tracked cold wildcard remains queued
in `row.tx` (`.unchecked`, `.syncedHeld`, or `.prepared _`), the native table
cannot satisfy `RetainedTableAccepted` (and therefore cannot satisfy
`RetainedUdpNormalBody`). -/
theorem coldWildcardBody_not_retainedTableAccepted
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged taggedAny : List (Usize × Udp.Host.PendingSend)}
    {qAny : Udp.Host.RunWithResolution}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hQueued : phase = .unchecked ∨ phase = .syncedHeld ∨ ∃ r, phase = .prepared r) :
    ¬ RetainedTableAccepted mem c qAny n s taggedAny := by
  intro hAcc
  obtain ⟨sock, hRow, hAt⟩ := b.fifoAtSlot
  obtain ⟨es2, met2, pay2, hView2, hLen2, hEnts2⟩ := hAcc occ.slot sock b.slotLt hRow
  have extractFail : ∀ {p : Nat} {sc : SourceCheck},
      (sc = .Unchecked ∨ sc = .Held) →
      ColdWildcardRow mem c q.udp ups occ p sc sock (pendingAtRow occ.slot tagged) → False := by
    intro p sc hSc hWRow
    obtain ⟨esBefore, m, esAfter, met, pay, hTx⟩ := hWRow.tx
    obtain ⟨hEsEq, -, -⟩ := view_det hTx.view hView2
    have hMem : m ∈ es2 := by rw [← hEsEq]; simp
    obtain ⟨k, hk1, hMk⟩ := List.getElem_of_mem hMem
    have hk2 : k < (pendingAtRow occ.slot taggedAny).length := hLen2 ▸ hk1
    have hAccK := hEnts2 k hk1 hk2
    rw [hMk] at hAccK
    exact coldWildcardEntry_not_retainedAccepted hTx.entry hSc hAccK
  rcases hQueued with rfl | rfl | ⟨r, rfl⟩
  · exact extractFail (Or.inl rfl) hAt
  · exact extractFail (Or.inr rfl) hAt.2
  · exact extractFail (Or.inr rfl) hAt.2.2.2.2.2

/-- Corollary: no queued cold wildcard body can satisfy `RetainedUdpNormalBody`. -/
theorem coldWildcardBody_not_retainedUdpNormalBody
    {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q qAny : Udp.Host.RunWithResolution} {ups upsAny : List Up'} {n : Usize}
    {tagged taggedAny : List (Usize × Udp.Host.PendingSend)}
    {occ : ColdWildcardOccurrence} {pos : Nat} {phase : ColdWildcardPhase}
    (b : ColdWildcardBody mem c s q ups n tagged occ pos phase)
    (hQueued : phase = .unchecked ∨ phase = .syncedHeld ∨ ∃ r, phase = .prepared r) :
    ¬ RetainedUdpNormalBody mem c s qAny upsAny n taggedAny :=
  fun nb => coldWildcardBody_not_retainedTableAccepted b hQueued nb.toTableAccepted

end ColdWildcardAdmissionState

#print axioms coldWildcardZeroAddr_zero
#print axioms coldWildcard_same_family
#print axioms coldWildcard_checkOf_eq
#print axioms coldWildcard_resolved_eq
#print axioms coldWildcard_resolved_ne_zero
#print axioms ColdWildcardEntryMatch.recheck
#print axioms coldWildcardEntry_not_retainedAccepted
#print axioms coldWildcardEntry_refutes_checkedSource
#print axioms coldWildcard_not_bootstrap_unspecified
#print axioms coldWildcardBody_not_retainedTableAccepted
#print axioms coldWildcardBody_not_retainedUdpNormalBody

end StackGlue.Poll
