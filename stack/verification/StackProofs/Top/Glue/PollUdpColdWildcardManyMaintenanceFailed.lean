import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedMark
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFailedNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietFrame
import StackProofs.Top.Glue.PollUdpColdWildcardManySizeFailed

/-! # Native UDP `failed_v6` with any number of queued cold wildcards -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyFailed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsFv (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- With no wildcard refusal pending, the two table states say the same. -/
theorem ColdWildcardManyOwingState.toTable {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n u l h q tagged tracked none)
    (wcLog : List ColdWildcardEvent) :
    ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked none wcLog := by
  refine ⟨st.run, st.kept, st.notUnfit, st.body, ?_⟩
  cases free : u.send_error with
  | none => exact st.slotSound free
  | some r =>
    intro empty
    have report := st.body.report
    rw [ColdWildcardManyReport, free] at report
    rw [report] at empty; cases empty

/-- Why the weaker state is needed: while a wildcard's refusal is pending,
`ColdWildcardManyRel` has no queue whose head has failed. -/
theorem coldWildcardMany_refusal_no_failed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {r : ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal}
    {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h tracked (some r) wcLog)
    {i : Usize} {sock : Socket U P} (inside : i.val < n.val)
    (read : (uRowsFv mem).row u.rows i = ok (some sock)) : sock.wait_v6 ≠ .Failed := by
  obtain ⟨_, _, st⟩ := rel
  exact st.body.not_failed st.body.report.2.2.1 st.slotSound inside read

/-- Native `Layer.failed_v6` for the lookup `token`, from any state the call can
itself leave. -/
theorem ColdWildcardManyOwingState.failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsFv mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {now token : U64}
    (st : ColdWildcardManyOwingState mem c₀ facts₀ n s l h q tagged tracked refusal)
    (run : (UdpLayer mem).failed_v6 s now token = ok next) :
    ColdWildcardManyFailedOutcome mem c₀ facts₀ n s next token l h q tagged tracked refusal := by
  have rows := udpRowsOkOfLawful law
  obtain ⟨after, all, scan⟩ := udp_failed_v6_marks rows st.body.count run
  let marked : RunWithConfig := { q with res := { q.res with
    pending := Udp.Host.recordResolutionFailure token.val q.res.pending } }
  have step := Udp.Host.ResolutionStep.failed q.res.pending token.val
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.notice (.failed token.val)) marked.res :=
    ⟨st.body.agrees, step.keeps_taken.trans st.body.agrees, rfl, step⟩
  have ran := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (retainedFailedV6 token) marked from ⟨rfl, committed⟩)
  have kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ [retainedFailedV6 token])
      (h ++ [.failed token.val]) := kept_append_retained_base_events (events := [.notice (.failed token.val)])
    (step := [.failed token.val]) st.kept ⟨marked, ran⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.failed token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have body : ColdWildcardManyBody mem (cfgWithLive c₀ marked.live) { s with rows := after }
      marked.res (ups (projectUdpHistory (h ++ [.failed token.val]))) n
      (tagged.map (pendingAfterFailedV6 token)) tracked refusal :=
    (st.body.mark_failed all).with_ups fun _ => by rw [sameUp]
  by_cases free : s.send_error = none
  swap
  · have stays : Udp.queue_failed_v6 mem { s with rows := after } = ok { s with rows := after } := by
      cases slot : s.send_error with
      | none => exact (free slot).elim
      | some _ => simp [Udp.queue_failed_v6, core.option.Option.is_some]
    obtain rfl := Library.ok_inj (stays.symm.trans scan)
    exact .marked (.inl free) rfl all ⟨ran, kept, st.notUnfit, body, fun empty => (free empty).elim⟩
  obtain rfl : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := st.body.report.1; rw [free] at this; cases this
  have errors : q.res.udp.errors = [] := by
    have := st.body.report; rw [ColdWildcardManyReport, free] at this; exact this
  have notFailed := fun {i sock} => st.body.not_failed errors (st.slotSound free) (i := i) (sock := sock)
  have inTable : ∀ {i sock}, (uRowsFv mem).row s.rows i = ok (some sock) → i.val < n.val := by
    intro i sock read
    by_contra outside
    rw [rows.past s.rows n i st.body.count (Nat.le_of_not_gt outside)] at read
    cases Library.ok_inj read
  -- A row that waits for `token` is nonempty, and the marking loop fails it.
  have waits_marked : ∀ {i sock}, (uRowsFv mem).row s.rows i = ok (some sock) →
      sock.wait_v6 = .Resolving token →
      (markResolutionFailed token sock).tx.len ≠ 0#usize ∧
        (markResolutionFailed token sock).wait_v6 = .Failed := by
    intro i sock read waits
    refine ⟨fun empty => ?_, markResolutionFailed_eq_failed.mpr (.inr waits)⟩
    have := st.body.emptyReady i sock (inTable read) read empty
    rw [waits] at this; cases this
  have readback := queue_failed_resolution_readback mem { s with rows := after } next n body.count scan
  cases native : readback.1 with
  | unchanged =>
    have clean := readback.2 free
    exact .marked (.inr fun i sock read waits =>
        let ⟨nonempty, failed⟩ := waits_marked read waits
        clean i _ (inTable read) (all.fwd read) nonempty failed)
      rfl all ⟨ran, kept, .inl free, body, fun _ => body.slotSound clean⟩
  | @queued i sockM popped inside readM failed nonempty refuse =>
    obtain ⟨sock, read, rfl⟩ := all.back readM
    have waits : sock.wait_v6 = .Resolving token :=
      (markResolutionFailed_eq_failed.mp failed).resolve_left (notFailed inside read)
    have settled := body.settled
    obtain ⟨m, rest, met, pay, queue⟩ := settled.head_queue inside readM nonempty
    obtain ⟨tx', taken⟩ := refuse_takes_head rows readM queue.view refuse
    have top : coldWildcardAt (tracked.map (·.settled)) i 0 = false := by
      rw [← Bool.not_eq_true]
      intro top
      have head := settled.heads i _ inside readM nonempty
      rw [ite_eq_left top, failed] at head
      cases head
    obtain ⟨earlierM, packetM, laterM, splitM, noEarlierM, status, sentM, popBody⟩ :=
      settled.pop_ordinary inside readM queue top taken (some .AddressUnreachable6) i
        (q.res.udp.host.sent + 1) [.addressUnreachable6] rfl (by simp) (.inr (ne_unfit inside))
        (.inr fun t member => by
          obtain ⟨old, here, rfl⟩ := List.mem_map.mp member
          have phase := body.queuedPhase old here
          unfold ColdWildcardTracked.QueuedPhase at phase
          unfold ColdWildcardTracked.settled
          cases at_ : old.phase with
          | unchecked => exact .inl rfl
          | syncedHeld | prepared _ => exact .inr rfl
          | pendingUnsentRefusal _ => rw [at_] at phase; exact phase.elim)
    obtain ⟨earlier, tail, split, rfl, tailEq⟩ := List.map_eq_append_iff.mp splitM
    obtain ⟨⟨slot, packet⟩, later, rfl, entryEq, rfl⟩ := List.map_eq_cons_iff.mp tailEq
    obtain ⟨sameSlot, rfl⟩ := Prod.mk.inj entryEq
    obtain rfl : i = slot := sameSlot.symm
    have head : pendingAtRow i earlier = [] := by
      have := pendingAtRow_map i (fun packet : Udp.Host.PendingSend =>
        { packet with resolution := packet.resolution.recordFailure token.val }) earlier
      exact List.map_eq_nil_iff.mp (this.symm.trans noEarlierM)
    have queued : packet ∈ q.res.pending := by
      rw [← st.body.queueMap, split]; simp
    rw [failed] at status
    obtain ⟨debtToken, debt⟩ := status.failed_token
    have waiting : packet.resolution = .waiting token.val := by
      rcases Udp.Host.SendResolution.recordFailure_eq_failed.mp debt with old | ⟨old, same_⟩
      · have good := st.slotSound free errors packet queued
        rw [old] at good; cases good
      · rw [old, same_]
    rw [← List.map_append] at popBody
    let q' : RunWithConfig := { q with res := (coldWildcardRunWith q.res
      ((earlier ++ later).map (pendingAfterFailedV6 token)) (q.res.udp.host.sent + 1)
      [.addressUnreachable6]) }
    have pendingEq : marked.res.pending = (earlier.map (pendingAfterFailedV6 token)).map Prod.snd ++
        (pendingAfterFailedV6 token (i, packet)).2 ::
          (later.map (pendingAfterFailedV6 token)).map Prod.snd := by
      rw [← body.queueMap, splitM, List.map_append, List.map_cons]
    have refill : Udp.Host.ResolutionEvent.step (Message := Msg)
        (effectiveConfigFacts facts₀ c₀ marked.live) marked.res .refill q'.res := by
      refine ⟨body.agrees, rfl, ?_⟩
      change Udp.Host.QueueResolutionError marked.res.udp marked.res.pending q'.res.udp q'.res.pending
      have sends := body.agrees
      unfold Udp.Host.RunWithResolution.agrees at sends
      rw [pendingEq] at sends ⊢
      simpa only [q', coldWildcardRunWith, List.map_append] using
        Udp.Host.QueueResolutionError.queue marked.res.udp (pendingAfterFailedV6 token (i, packet)).2
          ((earlier.map (pendingAfterFailedV6 token)).map Prod.snd)
          ((later.map (pendingAfterFailedV6 token)).map Prod.snd) debtToken debt errors sends.symm
    have ran' := Rfc.Runs.snoc ran
      (show RetainedUdpEvent.step facts₀ c₀ marked (.configured (.pull (.base .refill))) q' from
        ⟨rfl, refill⟩)
    have kept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        ((l ++ [retainedFailedV6 token]) ++ [.configured (.pull (.base .refill))])
        (h ++ [.failed token.val]) := by
      simpa only [List.append_nil] using
        kept_append_retained_events (step := []) kept ⟨_, ran'⟩ rfl rfl .nil .nil
    rw [List.append_assoc] at ran' kept'
    refine .dropped i sock tx' m rest met pay earlier later packet free rfl inside read waits
      (fun j sk before readJ waitsJ => ?_) split head waiting
      (sentM.with_resolution packet.resolution) (fun t member slot => ?_) queue.view taken.view ?_
      (taken.count.trans all.count) taken.rowAt (fun j other => (taken.rowOther j other).trans (all.row j))
      ⟨ran', kept', .inr (ne_unfit inside), popBody, fun empty => by cases empty⟩
    · obtain ⟨nonemptyJ, failedJ⟩ := waits_marked readJ waitsJ
      exact udp_queue_failed_v6_first body.count free scan (by simp) before (all.fwd readJ)
        nonemptyJ failedJ
    · refine Nat.pos_of_ne_zero fun zero => ?_
      have : coldWildcardAt (tracked.map (·.settled)) i 0 = true :=
        coldWildcardAt_iff.mpr ⟨_, List.mem_map.mpr ⟨t, member, rfl⟩, slot, zero⟩
      rw [top] at this; cases this
    · conv_lhs => rw [taken.frame]

/-- Native `Layer.failed_v6` with any number of queued cold wildcards, none
included, in any queued phase, with or without a pending local refusal. The last
part: with no wildcard refusal pending, or no socket waiting for `token`, the
result is in `ColdWildcardManyRel` again. -/
theorem coldWildcardMany_failed_v6_of_run {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsFv mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now token : U64}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h tracked refusal wcLog)
    (run : (UdpLayer mem).failed_v6 s now token = ok next) :
    (∃ q tagged, ColdWildcardManyTableState mem c₀ facts₀ n s l h q tagged tracked refusal wcLog ∧
      ColdWildcardManyFailedOutcome mem c₀ facts₀ n s next token l h q tagged tracked refusal) ∧
    (refusal = none ∨ (∀ i sock, (uRowsFv mem).row s.rows i = ok (some sock) →
        sock.wait_v6 ≠ .Resolving token) →
      ∃ es tracked', ColdWildcardManyRel mem c₀ facts₀ n next (l ++ retainedFailedV6 token :: es)
        (h ++ [.failed token.val]) tracked' refusal wcLog) := by
  obtain ⟨q, tagged, st⟩ := rel
  have outcome := ColdWildcardManyOwingState.failed_v6 law
    ⟨st.run, st.kept, st.notUnfit, st.body, fun _ => st.slotSound⟩ run
  refine ⟨⟨q, tagged, st, outcome⟩, fun clean => ?_⟩
  cases outcome with
  | marked stays fields rows state =>
    rcases clean with rfl | clean
    · exact ⟨[], tracked, _, _, state.toTable wcLog⟩
    · refine ⟨[], tracked, _, _, state.run, state.kept, state.notUnfit, state.body, ?_⟩
      exact fun empty => state.body.slotSound (fun i sock inside read _ failed => by
        obtain ⟨old, here, rfl⟩ := rows.back read
        rcases markResolutionFailed_eq_failed.mp failed with before | waits
        · exact st.body.not_failed empty st.slotSound inside here before
        · exact clean i old here waits) empty
  | dropped i sock tx' m rest met pay earlier later packet free noRefusal inside read waits first
      split head waiting sent behind before after fields count rowAt rowOther state =>
    subst noRefusal
    exact ⟨_, _, _, _, state.toTable wcLog⟩

/-- With nothing tracked it is the ordinary retained relation, before and after. -/
theorem coldWildcardMany_failed_v6_untracked {mem : memory.Memory UM U P Rows Addr}
    (law : RowsLawful (uRowsFv mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {now token : U64}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h)
    (run : (UdpLayer mem).failed_v6 s now token = ok next) :
    ∃ es, RetainedUdpBundleRel mem c₀ facts₀ n next (l ++ retainedFailedV6 token :: es)
      (h ++ [.failed token.val]) := by
  obtain ⟨⟨q, tagged, _, outcome⟩, _⟩ := coldWildcardMany_failed_v6_of_run law
    (coldWildcardMany_nil_iff (wcLog := []).mpr rel) run
  cases outcome with
  | marked _ _ _ state => exact ⟨[], coldWildcardMany_nil_iff.mp ⟨_, _, state.toTable []⟩⟩
  | dropped _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state =>
    exact ⟨_, coldWildcardMany_nil_iff.mp ⟨_, _, state.toTable []⟩⟩

end ColdWildcardManyFailed

#print axioms ColdWildcardManyOwingState.toTable
#print axioms coldWildcardMany_refusal_no_failed
#print axioms ColdWildcardManyOwingState.failed_v6
#print axioms coldWildcardMany_failed_v6_of_run
#print axioms coldWildcardMany_failed_v6_untracked

end StackGlue.Poll
