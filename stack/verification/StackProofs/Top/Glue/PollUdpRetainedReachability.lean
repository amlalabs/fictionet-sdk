import StackProofs.Top.Glue.PollUdpRetainedSourceContinuations
import StackProofs.Top.Glue.PollUdpRetainedSourceModel

/-! Symbolic defensive invariant audit for retained queued UDP sends across all
five `RetainedSendStatus` classifications: pointwise compatibility equivalence,
bootstrap exclusion and unconditional compatibility, whole-table equivalence
between `QueueSourcesCompatible` and exclusion of implicit-source drift and
ordinary source loss on `RetainedCheckSourcesReceipt`, symbolic sufficient
conditions discharging exclusion, and the selected-head compatibility corollary. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section StatusPredicates

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsReach (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Whether a retained send status is an active bootstrap send (`0.0.0.0`). -/
def RetainedSendStatus.IsBootstrapActive {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (_ : RetainedSendStatus cOld cNew m' ps) : Prop :=
  ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Unspecified o.tos o.ttl o.df ∧
    BootSource cNew m' ps.request .Unspecified ∧ ps.taken.ended = false

/-- Whether a retained send status is a revoked bootstrap send (`0.0.0.0`). -/
def RetainedSendStatus.IsBootstrapRevoked {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (_ : RetainedSendStatus cOld cNew m' ps) : Prop :=
  ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df ∧
    RevokedSource cNew m' ps.request .Revoked ∧ ps.taken.ended = true

/-- Whether a retained send status is an ordinary send whose historical address
is still held and still selected under `cNew`. -/
def RetainedSendStatus.IsOrdinaryHeldCurrent {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (_ : RetainedSendStatus cOld cNew m' ps) : Prop :=
  ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df ∧
    (toAddress m'.local).zero = false ∧
    toAddress m'.local ∈ hostAddressesOf cNew ∧
    Udp.Host.sendSource (sendFactsOf cNew [] [] ps.request) ps.request = some (toAddress m'.local)

/-- Whether a retained send status is an implicit-source ordinary send whose
historical address remains held while `cNew` chooses a different default. -/
def RetainedSendStatus.IsOrdinaryHeldImplicitDrift {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (_ : RetainedSendStatus cOld cNew m' ps) : Prop :=
  ∃ o : Outbound, m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df ∧
    (toAddress m'.local).zero = false ∧
    ps.request.source = none ∧
    toAddress m'.local ∈ hostAddressesOf cNew ∧
    (sendFactsOf cNew [] [] ps.request).chosenSource ≠ some (toAddress m'.local)

/-- Whether a retained send status is an ordinary send whose historical address
is no longer in `hostAddressesOf cNew`. -/
def RetainedSendStatus.IsOrdinaryLost {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (_ : RetainedSendStatus cOld cNew m' ps) : Prop :=
  ∃ o : Outbound, (m'.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df ∧
    (o.check = .Unchecked ∨ o.check = .Withdrawn)) ∧
    (toAddress m'.local).zero = false ∧
    toAddress m'.local ∉ hostAddressesOf cNew

/-- Per-send target compatibility predicate matching `QueueSourcesCompatible`. -/
def RetainedSendEntry.IsTargetCompatible {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (_ : RetainedSendEntry cOld cNew pay m m' ps) : Prop :=
  ∃ a, ps.taken.source = some a ∧
    ((ps.taken.req.source = some a ∧ a.isV4 = true ∧ a.zero = true) ∨
     (a ∈ hostAddressesOf cNew ∧
       Udp.Host.sendSource (sendFactsOf cNew [] [] ps.taken.req) ps.taken.req = some a))

/-- When target bootstrap mode is `Bootstrap.Off`, both bootstrap classifications
(`bootstrapActive` and `bootstrapRevoked`) are strictly excluded. -/
theorem retainedStatus_not_bootstrap_of_boot_off {cOld cNew : Cfg} {m' : Meta}
    {ps : Udp.Host.PendingSend} (st : RetainedSendStatus cOld cNew m' ps)
    (hOff : cNew.boot = .Off) :
    ¬ st.IsBootstrapActive ∧ ¬ st.IsBootstrapRevoked := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hBoot, _⟩
    have hEq := hBoot.acquiring.symm.trans hOff; cases hEq
  · rintro ⟨_, _, hRev, _⟩
    have hEq := hRev.boot.acquiring.symm.trans hOff; cases hEq

/-- Both bootstrap classifications (`bootstrapActive` and `bootstrapRevoked`)
satisfy target compatibility unconditionally for every target configuration
`cNew`, never blocking `QueueSourcesCompatible`. -/
theorem RetainedSendEntry.compat_of_bootstrap {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (hBoot : ent.status.IsBootstrapActive ∨ ent.status.IsBootstrapRevoked) :
    ent.IsTargetCompatible := by
  rcases hBoot with ⟨_, _, hB, _⟩ | ⟨_, _, hR, _⟩
  · exact ⟨toAddress m'.local, ent.reported, Or.inl ⟨hB.asked, hB.v4, hB.zero⟩⟩
  · exact ⟨toAddress m'.local, ent.reported, Or.inl ⟨hR.boot.asked, hR.boot.v4, hR.boot.zero⟩⟩

/-- Exact pointwise equivalence: a retained send entry satisfies the target
`QueueSourcesCompatible` condition if and only if its status is neither
`ordinaryHeldImplicitDrift` nor `ordinaryLost` (equivalently, it lies in
`{bootstrapActive, bootstrapRevoked, ordinaryHeldCurrent}`). -/
theorem RetainedSendEntry.compat_iff_no_drift_or_lost {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps) :
    ent.IsTargetCompatible ↔
      (¬ ent.status.IsOrdinaryHeldImplicitDrift ∧ ¬ ent.status.IsOrdinaryLost) := by
  constructor
  · intro hCompat
    obtain ⟨a, hRep, hCase⟩ := hCompat
    have ha : a = toAddress m'.local := Option.some.inj (hRep.symm.trans ent.reported)
    subst ha
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, hNz, hNone, _, hDrift⟩
      rcases hCase with ⟨_, _, hZ⟩ | ⟨_, hSrc⟩
      · rw [hNz] at hZ; cases hZ
      · simp only [Udp.Host.sendSource, Udp.Host.PendingSend.taken, hNone] at hSrc
        exact hDrift hSrc
    · rintro ⟨_, _, hNz, hAbs⟩
      rcases hCase with ⟨_, _, hZ⟩ | ⟨hMem, _⟩
      · rw [hNz] at hZ; cases hZ
      · exact hAbs hMem
  · rintro ⟨hNoDrift, hNoLost⟩
    rcases ent.status with
      ⟨o, hE, hB, _⟩ | ⟨o, hE, hR, _⟩ | ⟨o, hE, _, _, hMem, _, hSrc, _⟩ |
      ⟨o, hE, hNz, _, hNone, hMem, hDrift, _, _, _⟩ | ⟨o, hE, hNz, _, hAbs, hCheck, _, _⟩
    · exact ⟨toAddress m'.local, ent.reported, Or.inl ⟨hB.asked, hB.v4, hB.zero⟩⟩
    · exact ⟨toAddress m'.local, ent.reported, Or.inl ⟨hR.boot.asked, hR.boot.v4, hR.boot.zero⟩⟩
    · exact ⟨toAddress m'.local, ent.reported, Or.inr ⟨hMem, hSrc⟩⟩
    · exact (hNoDrift ⟨o, hE, hNz, hNone, hMem, hDrift⟩).elim
    · exact (hNoLost ⟨o, ⟨hE, hCheck.2⟩, hNz, hAbs⟩).elim

/-- Exhaustive positive characterization when drift and loss are excluded: the
entry is either `bootstrapActive`, `bootstrapRevoked`, or `ordinaryHeldCurrent`. -/
theorem RetainedSendEntry.compatible_tripartition {cOld cNew : Cfg} {pay : List U8}
    {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (hNoDrift : ¬ ent.status.IsOrdinaryHeldImplicitDrift)
    (hNoLost : ¬ ent.status.IsOrdinaryLost) :
    ent.status.IsBootstrapActive ∨ ent.status.IsBootstrapRevoked ∨ ent.status.IsOrdinaryHeldCurrent := by
  rcases ent.status with
    ⟨o, hE, hB, hNE⟩ | ⟨o, hE, hR, hEnd⟩ | ⟨o, hE, hNz, _, hMem, _, hSrc, _⟩ |
    ⟨o, hE, hNz, _, hNone, hMem, hDrift, _, _, _⟩ | ⟨o, hE, hNz, _, hAbs, hCheck, _, _⟩
  · exact Or.inl ⟨o, hE, hB, hNE⟩
  · exact Or.inr (Or.inl ⟨o, hE, hR, hEnd⟩)
  · exact Or.inr (Or.inr ⟨o, hE, hNz, hMem, hSrc⟩)
  · exact (hNoDrift ⟨o, hE, hNz, hNone, hMem, hDrift⟩).elim
  · exact (hNoLost ⟨o, ⟨hE, hCheck.2⟩, hNz, hAbs⟩).elim

/-- Table-wide exclusion predicate on a `RetainedCheckSourcesReceipt`: every
surviving entry across every populated row below `n` excludes both
`ordinaryHeldImplicitDrift` and `ordinaryLost`. -/
def NoDriftOrLostOnReceipt {mem : memory.Memory UM U P Rows Addr}
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (_ : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged) : Prop :=
  ∀ j sock', j.val < n.val → (uRowsReach mem).row s'.rows j = ok (some sock') →
    ∃ sock, (uRowsReach mem).row s.rows j = ok (some sock) ∧
      ∃ es es' met met' pay,
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock'.tx es' met' pay ∧
        es.length = (pendingAtRow j tagged).length ∧
        es'.length = (pendingAtRow j tagged).length ∧
        ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length),
          ∃ ent : RetainedSendEntry cOld cNew pay.val (es[k]'hk1) (es'[k]'hk2) ((pendingAtRow j tagged)[k]'hkp),
            ¬ ent.status.IsOrdinaryHeldImplicitDrift ∧ ¬ ent.status.IsOrdinaryLost

private theorem mem_sending_in_row {mem : memory.Memory UM U P Rows Addr}
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    {p : Udp.Host.Taken} (hp : p ∈ q.udp.sending) :
    ∃ (j : Usize) (sock' : Socket U P) (k : Nat) (hkp : k < (pendingAtRow j tagged).length),
      j.val < n.val ∧ (uRowsReach mem).row s'.rows j = ok (some sock') ∧
      ((pendingAtRow j tagged)[k]'hkp).taken = p := by
  have hmem : p ∈ (List.range n.val).flatMap (fun idx =>
      tagged.filterMap fun e => if e.1.val = idx then some e.2.taken else none) :=
    rec.perm.mem_iff.mpr hp
  obtain ⟨idx, hidxR, hpRow⟩ := List.mem_flatMap.mp hmem
  have hidxLt : idx < n.val := List.mem_range.mp hidxR
  let j : Usize := UScalar.ofNatCore idx (Nat.lt_trans hidxLt n.hBounds)
  have hjv : j.val = idx := UScalar.ofNatCore_val_eq _
  obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hpRow
  split at heEq
  · rename_i heIdx
    have hTaken : e.2.taken = p := Option.some.inj heEq
    have hJe : e.1 = j := UScalar.eq_of_val_eq (heIdx.trans hjv.symm)
    obtain ⟨_, sock', hrow'⟩ := rec.tagPresent e heMem
    rw [hJe] at hrow'
    have hInPend : e.2 ∈ pendingAtRow j tagged := by
      unfold pendingAtRow
      exact List.mem_filterMap.mpr ⟨e, heMem, by simp [hJe]⟩
    obtain ⟨k, hkp, hkEq⟩ := List.getElem_of_mem hInPend
    exact ⟨j, sock', k, hkp, by rw [hjv]; exact hidxLt, hrow', by rw [hkEq, hTaken]⟩
  · cases heEq

/-- `NoDriftOrLostOnReceipt`, asked only of the queued sends that fit under the new settings. -/
def FittingNoDriftOrLostOnReceipt {mem : memory.Memory UM U P Rows Addr}
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (_ : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged) : Prop :=
  ∀ j sock', j.val < n.val → (uRowsReach mem).row s'.rows j = ok (some sock') →
    ∃ sock, (uRowsReach mem).row s.rows j = ok (some sock) ∧
      ∃ es es' met met' pay,
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock'.tx es' met' pay ∧
        es.length = (pendingAtRow j tagged).length ∧
        es'.length = (pendingAtRow j tagged).length ∧
        ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length),
          ∃ ent : RetainedSendEntry cOld cNew pay.val (es[k]'hk1) (es'[k]'hk2) ((pendingAtRow j tagged)[k]'hkp),
            Udp.Host.SendFits (sendFactsOf cNew [] [] ((pendingAtRow j tagged)[k]'hkp).request)
                ((pendingAtRow j tagged)[k]'hkp).request →
              ¬ ent.status.IsOrdinaryHeldImplicitDrift ∧ ¬ ent.status.IsOrdinaryLost

/-- For the queued sends whose request `Asked` holds of: the new settings give the reported source
exactly when no entry drifted or lost its source. -/
private theorem compatible_where_iff
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (Asked : Udp.Host.SendRequest → Prop) :
    (∀ p ∈ q.udp.sending, Asked p.req → ∃ a, p.source = some a ∧ SourceSuits cNew p.req a) ↔
  ∀ j sock', j.val < n.val → (uRowsReach mem).row s'.rows j = ok (some sock') →
    ∃ sock, (uRowsReach mem).row s.rows j = ok (some sock) ∧
      ∃ es es' met met' pay,
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock.tx es met pay ∧
        View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          sock'.tx es' met' pay ∧
        es.length = (pendingAtRow j tagged).length ∧
        es'.length = (pendingAtRow j tagged).length ∧
        ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length),
          ∃ ent : RetainedSendEntry cOld cNew pay.val (es[k]'hk1) (es'[k]'hk2) ((pendingAtRow j tagged)[k]'hkp),
            Asked ((pendingAtRow j tagged)[k]'hkp).request →
              ¬ ent.status.IsOrdinaryHeldImplicitDrift ∧ ¬ ent.status.IsOrdinaryLost := by
  constructor
  · intro hCompat j sock' hj hrow'
    obtain ⟨sock, hrow, hrc⟩ := rec.rowSome j sock' hj hrow'
    obtain ⟨es, es', met, met', pay, hV, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
    refine ⟨sock, hrow, es, es', met, met', pay, hV, hV', hL1, hL2, fun k hk1 hk2 hkp => ?_⟩
    have ent := hEntries k hk1 hk2 hkp
    refine ⟨ent, fun asked => (ent.compat_iff_no_drift_or_lost).mp (hCompat _ ?_ asked)⟩
    rw [← rec.agrees, ← rec.queueMap, List.map_map]
    have hMemRow : (pendingAtRow j tagged)[k]'hkp ∈ pendingAtRow j tagged := List.getElem_mem hkp
    obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMemRow
    split at heEq
    · have hEq2 : e.2 = (pendingAtRow j tagged)[k]'hkp := Option.some.inj heEq
      rw [← hEq2]; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
    · cases heEq
  · intro hNo p hp asked
    obtain ⟨j, sock', k, hkp, hj, hrow', hTakenEq⟩ := mem_sending_in_row rec hp
    obtain ⟨_, _, es, es', _, _, _, _, _, hL1, hL2, hAll⟩ := hNo j sock' hj hrow'
    obtain ⟨ent, hExcl⟩ := hAll k (by omega) (by omega) hkp
    subst hTakenEq
    exact (ent.compat_iff_no_drift_or_lost).mpr (hExcl asked)

/-- Whole-table bidirectional characterization: on any `RetainedCheckSourcesReceipt`,
`QueueSourcesCompatible cNew q.udp` holds if and only if every surviving entry
excludes `ordinaryHeldImplicitDrift` and `ordinaryLost`. -/
theorem RetainedCheckSourcesReceipt.queueSourcesCompatible_iff_no_drift_or_lost
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged) :
    QueueSourcesCompatible cNew q.udp ↔ NoDriftOrLostOnReceipt rec := by
  have all := compatible_where_iff rec fun _ => True
  constructor
  · intro compatible j sock' below at_
    obtain ⟨sock, before, es, es', met, met', pay, view, view', len, len', entries⟩ :=
      all.mp (fun p queued _ => compatible p queued) j sock' below at_
    exact ⟨sock, before, es, es', met, met', pay, view, view', len, len', fun k h h' own =>
      let ⟨ent, excluded⟩ := entries k h h' own; ⟨ent, excluded trivial⟩⟩
  · intro excluded p queued
    refine all.mpr (fun j sock' below at_ => ?_) p queued trivial
    obtain ⟨sock, before, es, es', met, met', pay, view, view', len, len', entries⟩ := excluded j sock' below at_
    exact ⟨sock, before, es, es', met, met', pay, view, view', len, len', fun k h h' own =>
      let ⟨ent, free⟩ := entries k h h' own; ⟨ent, fun _ => free⟩⟩

/-- The same for the queued sends that fit. -/
theorem RetainedCheckSourcesReceipt.fittingQueueSourcesCompatible_iff_no_drift_or_lost
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged) :
    FittingQueueSourcesCompatible cNew q.udp ↔ FittingNoDriftOrLostOnReceipt rec :=
  compatible_where_iff rec fun req => Udp.Host.SendFits (sendFactsOf cNew [] [] req) req

end StatusPredicates

section SymbolicExclusionConditions

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsExcl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Empty surviving queues exclude all five retained statuses vacuously and
discharge both `NoDriftOrLostOnReceipt` and `QueueSourcesCompatible`. -/
theorem noDriftOrLost_of_empty_sending
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hEmpty : q.udp.sending = []) :
    QueueSourcesCompatible cNew q.udp ∧ NoDriftOrLostOnReceipt rec := by
  have hCompat : QueueSourcesCompatible cNew q.udp := fun p hp => by rw [hEmpty] at hp; cases hp
  exact ⟨hCompat, (rec.queueSourcesCompatible_iff_no_drift_or_lost).mp hCompat⟩

/-- When `cOld.boot = .Off`, `cNew.boot = .Off` and both bootstrap statuses
(`bootstrapActive` and `bootstrapRevoked`) are excluded on every surviving entry. -/
theorem noBootstrap_on_receipt_of_boot_off
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hOff : cOld.boot = .Off) :
    cNew.boot = .Off ∧
    ∀ j sock', j.val < n.val → (uRowsExcl mem).row s'.rows j = ok (some sock') →
      ∃ sock, (uRowsExcl mem).row s.rows j = ok (some sock) ∧
        ∃ es es' met met' pay,
          View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            sock.tx es met pay ∧
          View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            sock'.tx es' met' pay ∧
          es.length = (pendingAtRow j tagged).length ∧
          es'.length = (pendingAtRow j tagged).length ∧
          ∀ k (hk1 : k < es.length) (hk2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length),
            ∃ ent : RetainedSendEntry cOld cNew pay.val (es[k]'hk1) (es'[k]'hk2) ((pendingAtRow j tagged)[k]'hkp),
              ¬ ent.status.IsBootstrapActive ∧ ¬ ent.status.IsBootstrapRevoked := by
  have hOffNew : cNew.boot = .Off := rec.cNewBoot.trans hOff
  refine ⟨hOffNew, fun j sock' hj hrow' => ?_⟩
  obtain ⟨sock, hrow, hrc⟩ := rec.rowSome j sock' hj hrow'
  obtain ⟨es, es', met, met', pay, hV, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
  refine ⟨sock, hrow, es, es', met, met', pay, hV, hV', hL1, hL2, fun k hk1 hk2 hkp => ?_⟩
  have ent := hEntries k hk1 hk2 hkp
  exact ⟨ent, retainedStatus_not_bootstrap_of_boot_off ent.status hOffNew⟩

/-- Host-address retention (`hostAddressesOf cOld ⊆ hostAddressesOf cNew`, or
per-survivor nonzero source retention) excludes `ordinaryLost` on every
surviving entry. -/
theorem noOrdinaryLost_of_retained_host_addresses
    {cOld cNew : Cfg} {pay : List U8} {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (hRetain : ∀ a, ps.taken.source = some a → a.zero = false → a ∈ hostAddressesOf cNew) :
    ¬ ent.status.IsOrdinaryLost := by
  rintro ⟨_, _, hNz, hAbs⟩
  exact hAbs (hRetain (toAddress m'.local) ent.reported hNz)

/-- Explicit-source-only requests (`req.source ≠ none`) unconditionally exclude
`ordinaryHeldImplicitDrift` for every target configuration `cNew`. -/
theorem noImplicitDrift_of_explicit_source
    {cOld cNew : Cfg} {pay : List U8} {m m' : Meta} {ps : Udp.Host.PendingSend}
    (ent : RetainedSendEntry cOld cNew pay m m' ps)
    (hExplicit : ps.request.source ≠ none) :
    ¬ ent.status.IsOrdinaryHeldImplicitDrift := by
  rintro ⟨_, _, _, hNone, _, _⟩
  exact hExplicit hNone

/-- Minimal symbolic discharge on a `RetainedCheckSourcesReceipt`: if every
surviving nonzero ordinary source remains in `hostAddressesOf cNew` AND every
surviving implicit-source ordinary send matches `chosenSource` under `cNew`
(for example because defaults are unchanged or every send supplies an explicit
source), then `NoDriftOrLostOnReceipt rec`, `QueueSourcesCompatible cNew q.udp`,
and full `UdpSizeNormalBody` recovery all hold. -/
theorem noDriftOrLost_of_retained_and_default_or_explicit
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hRetain : ∀ p ∈ q.udp.sending, ∀ a, p.source = some a → a.zero = false → a ∈ hostAddressesOf cNew)
    (hImplicit : ∀ p ∈ q.udp.sending, ∀ a, p.source = some a → a.zero = false → p.req.source = none →
      (sendFactsOf cNew [] [] p.req).chosenSource = some a) :
    NoDriftOrLostOnReceipt rec ∧
    QueueSourcesCompatible cNew q.udp ∧
    UdpSizeNormalBody mem cNew s' q ups n tagged := by
  have hNo : NoDriftOrLostOnReceipt rec := by
    intro j sock' hj hrow'
    obtain ⟨sock, hrow, hrc⟩ := rec.rowSome j sock' hj hrow'
    obtain ⟨es, es', met, met', pay, hV, hV', _, hL1, hL2, _, _, hEntries⟩ := hrc.txReadback
    refine ⟨sock, hrow, es, es', met, met', pay, hV, hV', hL1, hL2, fun k hk1 hk2 hkp => ?_⟩
    have ent := hEntries k hk1 hk2 hkp
    have hpMem : ((pendingAtRow j tagged)[k]'hkp).taken ∈ q.udp.sending := by
      rw [← rec.agrees, ← rec.queueMap, List.map_map]
      have hMemRow : (pendingAtRow j tagged)[k]'hkp ∈ pendingAtRow j tagged := List.getElem_mem hkp
      obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMemRow
      split at heEq
      · have hEq2 : e.2 = (pendingAtRow j tagged)[k]'hkp := Option.some.inj heEq
        rw [← hEq2]; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
      · cases heEq
    refine ⟨ent, ?_, noOrdinaryLost_of_retained_host_addresses ent (hRetain _ hpMem)⟩
    rintro ⟨_, _, hNz, hNone, _, hDrift⟩
    exact hDrift (hImplicit _ hpMem (toAddress (es'[k]'hk2).local) ent.reported hNz hNone)
  have hCompat := (rec.queueSourcesCompatible_iff_no_drift_or_lost).mpr hNo
  exact ⟨hNo, hCompat, rec.toNormalBody_of_compatible hCompat⟩

/-- Unchanged sources and addresses (`cNew.s4 = cOld.s4`, `cNew.s6 = cOld.s6`,
`cNew.addrs = cOld.addrs`) discharge `NoDriftOrLostOnReceipt`, `QueueSourcesCompatible`, and
`UdpSizeNormalBody` when the old settings gave every queued send its source. -/
theorem noDriftOrLost_of_same_sources
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hOld : QueueSourcesCompatible cOld q.udp)
    (hS4 : cNew.s4 = cOld.s4) (hS6 : cNew.s6 = cOld.s6) (hAddrs : cNew.addrs = cOld.addrs) :
    NoDriftOrLostOnReceipt rec ∧
    QueueSourcesCompatible cNew q.udp ∧
    UdpSizeNormalBody mem cNew s' q ups n tagged :=
  have hCompat := queueSourcesCompatible_of_same_sources hS4 hS6 hAddrs hOld
  ⟨(rec.queueSourcesCompatible_iff_no_drift_or_lost).mp hCompat, hCompat, rec.toNormalBody_of_compatible hCompat⟩

/-- Selected-head compatibility corollary: whenever `NoDriftOrLostOnReceipt rec`
holds, any non-empty head selected by `retainedCheckSourcesReceipt_select_head`
is guaranteed to lie in `{bootstrapActive, bootstrapRevoked, ordinaryHeldCurrent}`,
ruling out both native-vs-RFC divergence statuses (`ordinaryHeldImplicitDrift`
and `ordinaryLost`). -/
theorem selectedHead_excludes_drift_and_lost_of_receipt
    {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsOk (uRowsCont mem))
    {cOld cNew : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    (hNo : NoDriftOrLostOnReceipt rec)
    (hErr : s'.send_error = none) (now : U64) :
    ∃ (s1 : UdpState) (r : Option Usize),
      (if s'.deferred_at = core.num.U64.MAX then do
          let at1 ← Udp.next_sender mem s'
          ok (s', at1)
        else do
          let (at1, u2) ← Udp.next_sender_maybe_deferred mem s' now
          ok (u2, at1)) = ok (s1, r) ∧
      match r with
      | none =>
          ∀ i sock, i.val < n.val → (uRowsCont mem).row s1.rows i = ok (some sock) →
            sock.tx.len = 0#usize ∨
              (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true)
      | some at_ =>
          ∃ sock m' rest met pay ps,
            RetainedSelectedHead mem cOld cNew s' s1 n at_ now sock m' rest met pay ps ∧
            ∃ (m : Meta) (ent : RetainedSendEntry cOld cNew pay.val m m' ps),
              ent.status.IsBootstrapActive ∨ ent.status.IsBootstrapRevoked ∨
              ent.status.IsOrdinaryHeldCurrent := by
  obtain ⟨s1, r, hSel, hRes⟩ := retainedCheckSourcesReceipt_select_head mem hRows rec hErr now
  refine ⟨s1, r, hSel, ?_⟩
  rcases r with _ | at_
  · exact hRes
  · obtain ⟨sock, m', rest, met, pay, ps, hHead, hPsMem⟩ := hRes
    obtain ⟨m, ent⟩ := hHead.entry
    have hCompatAll : QueueSourcesCompatible cNew q.udp :=
      (rec.queueSourcesCompatible_iff_no_drift_or_lost).mpr hNo
    have hTakenMem : ps.taken ∈ q.udp.sending := by
      rw [← rec.agrees, ← rec.queueMap, List.map_map]
      obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hPsMem
      split at heEq
      · have hEq2 : e.2 = ps := Option.some.inj heEq
        rw [← hEq2]; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
      · cases heEq
    have ⟨hNoDrift, hNoLost⟩ := (ent.compat_iff_no_drift_or_lost).mp (hCompatAll ps.taken hTakenMem)
    exact ⟨sock, m', rest, met, pay, ps, hHead, m, ent, ent.compatible_tripartition hNoDrift hNoLost⟩

end SymbolicExclusionConditions

#print axioms retainedStatus_not_bootstrap_of_boot_off
#print axioms RetainedSendEntry.compat_of_bootstrap
#print axioms RetainedSendEntry.compat_iff_no_drift_or_lost
#print axioms RetainedSendEntry.compatible_tripartition
#print axioms RetainedCheckSourcesReceipt.queueSourcesCompatible_iff_no_drift_or_lost
#print axioms noDriftOrLost_of_empty_sending
#print axioms noBootstrap_on_receipt_of_boot_off
#print axioms noOrdinaryLost_of_retained_host_addresses
#print axioms noImplicitDrift_of_explicit_source
#print axioms noDriftOrLost_of_retained_and_default_or_explicit
#print axioms noDriftOrLost_of_same_sources
#print axioms selectedHead_excludes_drift_and_lost_of_receipt

end StackGlue.Poll
