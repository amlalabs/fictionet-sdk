import StackProofs.Top.Glue.PollUdpConfiguredStable
import StackProofs.Top.Glue.PollUdpRetainedBundleProgress

/-! # Egress on `UdpConfiguredStable`: `prepare`, `emit`, `unsent`, `deferred`, `unblocked`, `wake` -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredEgress

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsEg (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `prepare` makes no RFC event and leads to this state again. -/
theorem UdpConfiguredStable.prepare {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsEg mem)) (now : U64) :
    ∃ header next,
      RetainedPrepareOut mem c₀ facts₀ n s (l.map RetainedUdpEvent.configured) h q tagged now header next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  obtain ⟨header, next, prepared⟩ := (RetainedUdpBundleState.of_configuredStable st).prepare hM rows now
  exact ⟨header, next, prepared, st.unchanged prepared.state⟩

/-- A prepared datagram is one `sendable` accepts: it fits, so its source suits the settings of now. -/
theorem UdpConfiguredStable.retainedReady {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    {hd : fictionet_core.layer.Header Rd} (ready : Ready mem s n hd) : RetainedReady mem s n hd := by
  refine ⟨ready, fun at' sock met pay m rest chosen row view plain => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, chosen₂, below, row₂, view₂, fits, _⟩ := ready
  subst chosen chosen₂
  obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans row₂))
  obtain ⟨heads, _, _⟩ := view_det view view₂
  obtain ⟨rfl, _⟩ := List.cons.inj heads
  obtain ⟨_, call, accepts⟩ := sendable_spec mem s m
  refine call.trans (congrArg ok (accepts.mpr ⟨?_, fits⟩))
  obtain ⟨es, met₃, pay₃, tx⟩ := (st.body.fifo _ sock below row).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det tx.view view
  cases own : pendingAtRow s.chosen tagged with
  | nil => rw [own] at tx; cases tx.sends
  | cons packet later =>
    rw [own] at tx
    cases tx.sends with
    | cons send _ =>
      have queued := st.body.row_sending (i := s.chosen) (ps := packet)
        (by rw [own]; exact List.mem_cons_self)
      have inside := UdpRing.layout_bounds view.layout (UdpQueue.run m)
        (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
      have asked := (send.fits_family_iff inside).mp
        (by rw [← st.body.config.size4_max, ← st.body.config.size6_max]; exact fits)
      obtain ⟨o, entry, _, _, _, _, kind⟩ := send.outbound
      rcases kind with boot | revoked | ⟨held, _⟩ | ⟨_, notZero, gone, _⟩
      · rw [st.body.bootstrapMode, boot.acquiring] at plain
        simp [entry, boot.unspecified, unspecOf, acquiringOf] at plain
      · rw [st.body.bootstrapMode, revoked.boot.acquiring] at plain
        simp [entry, revoked.revoked, unspecOf, acquiringOf] at plain
      · exact .inl (by simp [entry, held, checkedOf])
      · rcases st.sources.suit _ queued asked _ send.reported with ⟨_, _, zero⟩ | ⟨here, _⟩
        · rw [notZero] at zero; cases zero
        · exact (gone here).elim

/-- `emit` writes the octets of the prepared datagram, and leads to this state again. -/
theorem UdpConfiguredStable.emit {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (ready : Ready mem s n hd)
    (now : U64) (out : Slice U8) (length : out.length = hd.len.val)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ next encoded after events tagged',
      (UdpLayer mem).emit s now out = ok (next, encoded) ∧ encoded.length = hd.len.val ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ events)
        (h ++ [.down (.unit hd.requested encoded.val)]) after tagged' := by
  obtain ⟨next, encoded, es, q', tagged', run, count, after, _, _, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).emit rows hSendFacts (st.retainedReady ready) now out length
  exact ⟨next, encoded, q', _, tagged', run, count, st.went after (.inr hSendFacts) went⟩

/-- `unsent` takes the prepared datagram back with the reason below, and leads to this state again. -/
theorem UdpConfiguredStable.unsent {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {hd : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (ready : Ready mem s n hd)
    (now : U64) (reason : Nr) (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ next after events tagged',
      (UdpLayer mem).unsent s now reason = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ events)
        (h ++ [.down (.request hd.requested), .unsent reason]) after tagged' := by
  obtain ⟨next, es, q', tagged', run, after, _, _, went⟩ :=
    (RetainedUdpBundleState.of_configuredStable st).unsent rows hSendFacts (st.retainedReady ready) now reason
  exact ⟨next, q', _, tagged', run, st.went after (.inr hSendFacts) went⟩

/-- `deferred` makes no RFC event and leads to this state again. -/
theorem UdpConfiguredStable.deferred {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) (now : U64) :
    ∃ next, (UdpLayer mem).deferred s now = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l (h ++ [.deferred (callTime now)]) q tagged := by
  obtain ⟨next, run, after, _⟩ := (RetainedUdpBundleState.of_configuredStable st).deferred rows now
  exact ⟨next, run, st.unchanged after⟩

/-- `unblocked` makes no RFC event and leads to this state again. -/
theorem UdpConfiguredStable.unblocked {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsEg mem)) :
    ∃ next, (UdpLayer mem).unblocked s = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next l h q tagged := by
  obtain ⟨next, run, after, _⟩ := (RetainedUdpBundleState.of_configuredStable st).unblocked_step rows
  exact ⟨next, run, st.unchanged after⟩

/-- Complete `MeetsRfc.prepare` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_prepare {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem} (now : U64)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ o s' es, (UdpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) h ∧
      (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ Udp.maxLength ∧ True ∧
        OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now)
          ((udpConfiguredForm facts₀ c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
            OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
              ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
              ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', (UdpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
          UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es')
            (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∃ s'' es', (UdpTakes mem).LayerInst.deferred s' now = ok s'' ∧
          DeferredThen (udpConfiguredForm facts₀ c₀) udpPullReading
            (UdpConfiguredStableRel mem c₀ facts₀ n) s'' (l ++ es) es' h hd.requested now ∧
          (udpConfiguredForm facts₀ c₀).At ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (udpConfiguredForm facts₀ c₀) (l ++ es) es'
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now)
            ((udpConfiguredForm facts₀ c₀).clock (l ++ es) now))) ∧
      (o = none →
        OnTime (udpConfiguredForm facts₀ c₀) l es ((udpConfiguredForm facts₀ c₀).clock l now + 1)
          ((udpConfiguredForm facts₀ c₀).clock l now) ∧
        ((∃ s'', (UdpTakes mem).pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w →
            (udpConfiguredForm facts₀ c₀).clock l now < w.val →
            ¬ (udpConfiguredForm facts₀ c₀).Due (l ++ es) ((udpConfiguredForm facts₀ c₀).clock l now)) ∧
          ∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w → w.val = U64.max →
            (udpConfiguredForm facts₀ c₀).Recoverable (l ++ es) ((udpConfiguredForm facts₀ c₀).latest (l ++ es)) →
              QuietEnd false (UdpTakes mem) s' ((udpConfiguredForm facts₀ c₀).Finished (l ++ es)))) := by
  have rows := udpRowsOkOfLawful hRows
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨o, next, prepared, kept⟩ := st.prepare hM' rows now
  refine ⟨o, next, [], prepared.prepare, ⟨q, tagged, by simpa only [List.append_nil] using kept⟩,
    udpConfiguredForm_at facts₀ c₀ _ _, ?_, ?_⟩
  · intro hd selected
    obtain ⟨length, ready⟩ := prepared.ready hd selected
    refine ⟨length, trivial, (fun _ => by simpa only [List.append_nil] using st.recoverable hSendFacts _),
      ?_, ?_, ?_⟩
    · intro out capacity
      obtain ⟨s'', out', after, es', tagged', run, count, committed⟩ :=
        kept.emit rows ready.ready now out capacity hSendFacts
      exact ⟨s'', out', es', run, count, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable hSendFacts _⟩
    · intro f
      obtain ⟨s'', after, es', tagged', run, committed⟩ := kept.unsent rows ready.ready now f hSendFacts
      exact ⟨s'', es', run, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable hSendFacts _⟩
    · obtain ⟨s'', run, deferred⟩ := kept.deferred rows now
      have nextRel : UdpConfiguredStableRel mem c₀ facts₀ n s'' ((l ++ []) ++ []) (h ++ [.deferred (callTime now)]) :=
        ⟨q, tagged, by simpa only [List.append_nil] using deferred⟩
      exact ⟨s'', [], run, DeferredThen.plain (fun _ hp => hp) nextRel, udpConfiguredForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using deferred.recoverable hSendFacts _⟩
  · intro nothing
    refine ⟨(fun _ => by simpa only [List.append_nil] using st.recoverable hSendFacts _), ?_⟩
    rintro ⟨s'', quiet⟩
    refine ⟨(fun _ _ _ due => due), ?_⟩
    intro w read maxWake _
    obtain ⟨_, errors, _⟩ := prepared.idle nothing s'' quiet
    obtain ⟨actual, wake⟩ := kept.body.wake rows
    have readWake := Library.ok_inj (wake.call.symm.trans read)
    have top : w = core.num.U64.MAX := UScalar.eq_of_val_eq (by
      rw [maxWake]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
    have empty : q.res.pending = [] :=
      List.map_eq_nil_iff.mp (kept.body.agrees.trans (wake.idle.2 (readWake.trans top)))
    exact ⟨q, by simpa only [List.append_nil] using st.run, empty, errors⟩

/-- Complete `MeetsRfc.unblocked` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_unblocked {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ s', (UdpTakes mem).LayerInst.unblocked s = ok s' ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' l h := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨s', run, kept⟩ := st.unblocked (udpRowsOkOfLawful hRows)
  exact ⟨s', run, q, tagged, kept⟩

/-- Complete `MeetsRfc.wake` clause on `UdpConfiguredStableRel`. -/
theorem udpConfiguredStableRel_wake {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsEg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ w : U64, (UdpTakes mem).LayerInst.wake s = ok w ∧
      ((udpConfiguredForm facts₀ c₀).Recoverable l ((udpConfiguredForm facts₀ c₀).latest l) →
        ∀ t, ¬ (udpConfiguredForm facts₀ c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨_, _, st⟩ := rel
  obtain ⟨w, wake⟩ := st.body.wake rows
  exact ⟨w, wake.call, fun _ t missing => (missing (st.recoverable hSendFacts t)).elim⟩

end ConfiguredEgress

#print axioms UdpConfiguredStable.prepare
#print axioms UdpConfiguredStable.emit
#print axioms UdpConfiguredStable.unsent
#print axioms UdpConfiguredStable.deferred
#print axioms UdpConfiguredStable.unblocked
#print axioms udpConfiguredStableRel_prepare
#print axioms udpConfiguredStableRel_unblocked
#print axioms udpConfiguredStableRel_wake

end StackGlue.Poll
