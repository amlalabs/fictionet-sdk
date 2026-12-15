import StackProofs.Top.Glue.PollUdpConfiguredEgress
import UdpLayer.Step.Pull
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! Combined `MeetsRfc.progress` and IPv6 resolution callbacks (`failed_v6` and
`waiting_for_v6` + `deferred`) on `UdpConfiguredStable` / `UdpConfiguredStableRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredProgressAndResolution

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsPr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Complete `MeetsRfc.progress` clause on `UdpConfiguredStableRel` across
arbitrary evolved live configurations (`rank := fun _ => 0`,
`burst := UdpLayerNoHangs.burst mem n`). -/
theorem udpConfiguredStableRel_progress {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ (rank burst : UdpState → Nat),
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') →
        (UdpTakes mem).pull s' now = ok (.Nothing, s'') →
        (UdpTakes mem).LayerInst.wake s' = ok w →
        w.val ≠ U64.max → (udpConfiguredForm facts₀ c₀).clock l now < U64.max / 2 →
        (udpConfiguredForm facts₀ c₀).clock l now < w.val ∧
          ∃ o'' s3, (UdpTakes mem).LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, (UdpTakes mem).pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, (UdpTakes mem).LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                (UdpTakes mem).pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val →
        (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        UdpConfiguredStableRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        (UdpTakes mem).LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  classical
  have rows := udpRowsOkOfLawful hRows
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  have hburst_eq : ∀ {c : Cfg} {s : UdpState} {q : Udp.Host.Run} {ups : List Up'},
      Sim mem c s q ups n → UdpLayerNoHangs.burst mem n s = q.sending.length :=
    fun hs => UdpLayerNoHangs.burst_eq mem rows hs
  refine ⟨fun _ => 0, UdpLayerNoHangs.burst mem n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l h now s' ⟨q, _, st⟩ hpull
    let fLive := effectiveConfigFacts facts₀ c₀ q.live
    have hSf := effectiveConfigFacts_sendFacts q.live hSendFacts
    obtain ⟨p, _, hres⟩ := pull_sim mem hM' rows st.body.sim now fLive hSf
    have hpull' := hres.returns
    obtain ⟨_, _, hev⟩ := hres.after
    have hne := hev.not_taken
    rw [hpull] at hpull'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpull'
    exact absurd hpull'.1.symm hne
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro s l h now s' s'' w ⟨q, _, st⟩ hprep hpull hwake hne hclk
    let fLive := effectiveConfigFacts facts₀ c₀ q.live
    have hSf := effectiveConfigFacts_sendFacts q.live hSendFacts
    obtain ⟨o, s1, hres⟩ := prepare_sim mem hM' rows st.body.sim now
    have hprep' := hres.prepare
    have hsim1 := hres.sim
    have hnone := hres.idle
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hprep'))
    obtain ⟨hse', -, hall⟩ := hnone rfl s'' hpull
    obtain ⟨w', hwo⟩ := wake_sim mem rows hsim1
    have hwake' := hwo.call
    have hiff := hwo.idle
    have hdefw := hwo.deferred
    have hwEq := Library.ok_inj (hwake.symm.trans hwake')
    subst hwEq
    have hwne : w ≠ core.num.U64.MAX := fun e => by
      apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    have hwd := hdefw (fun i sock hi hsi => (hall i sock hi hsi).imp id (fun hh => ⟨hh.2.1, hh.2.2⟩)) hwne
    have hwval := hwd.at_deferral
    have hsdef_ne := hwd.deferred
    obtain ⟨i0, sock0, hbusy⟩ := hwd.busy
    have hdef_eq_now : s'.deferred_at = now := by
      rcases hall i0 sock0 hbusy.lt hbusy.row with h0 | ⟨heq, -, -⟩
      · exact absurd h0 hbusy.nonempty
      · exact heq
    have hclk_eq : (udpConfiguredForm facts₀ c₀).clock l now = now.val := by
      have h0 := hclk
      unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
      rw [udpConfiguredForm_latest facts₀ c₀ l] at h0 ⊢
      have hm : 2 ≤ U64.max := by simp [U64.max_eq]
      omega
    have hnow_lt : now.val < w.val := by
      rw [hclk_eq] at hclk
      have hm : 2 ≤ U64.max := by simp [U64.max_eq]
      omega
    have hw_ne_def : w ≠ s'.deferred_at := by
      rw [hdef_eq_now]
      intro e; rw [e] at hnow_lt; omega
    refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
    obtain ⟨o'', s3, hres3⟩ := prepare_sim mem hM' rows hsim1 w
    have hprep3 := hres3.prepare
    have hsim3 := hres3.sim
    have hclr3 := hres3.clears_deferral
    have hnone3 := hres3.idle
    have hs3_def : s3.deferred_at = core.num.U64.MAX := hclr3 hse' hsdef_ne hw_ne_def
    refine ⟨o'', s3, hprep3, ?_⟩
    cases o'' with
    | some _ => exact Or.inl rfl
    | none =>
      obtain ⟨p3, s4, hres4⟩ := pull_sim mem hM' rows hsim3 w fLive hSf
      have hpull3 := hres4.returns
      obtain ⟨_, _, hev⟩ := hres4.after
      cases p3 with
      | Up x => exact Or.inr (Or.inl ⟨x, s4, hpull3⟩)
      | Taken => exact absurd rfl hev.not_taken
      | Nothing =>
        exfalso
        obtain ⟨-, -, hall3⟩ := hnone3 rfl s4 hpull3
        have hall3_0 : ∀ i sock, i.val < n.val → (uRowsPr mem).row s3.rows i = ok (some sock) →
            sock.tx.len = 0#usize := fun i sock hi hsi => by
          rcases hall3 i sock hi hsi with h0 | ⟨-, hne_max, -⟩
          · exact h0
          · exact absurd hs3_def hne_max
        have hqnil : q.res.udp.sending = [] := by
          obtain ⟨g, hg, hgn, hperm⟩ := hsim3.rows
          have hflat : (List.range n.val).flatMap g = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro j hj
            rw [List.mem_range] at hj
            have hjb : j < 2 ^ UScalarTy.Usize.numBits := by have := n.hBounds; scalar_tac
            let ji : Usize := UScalar.ofNatCore j hjb
            have hjv : ji.val = j := UScalar.ofNatCore_val_eq hjb
            obtain ⟨o, _, hrowAt⟩ := rows.law.agree s3.rows ji
            have ho := hrowAt.row
            rcases o with _ | sock
            · have := (hgn ji (by omega) ho).1; rwa [hjv] at this
            · have htx0' := hall3_0 ji sock (by omega) ho
              obtain ⟨es, _, _, htq⟩ := (hg ji sock (by omega) ho).tx
              have hes0 : es = [] := List.eq_nil_of_length_eq_zero
                (by have := htq.view.len; rw [htx0'] at this; simpa using this.symm)
              subst hes0
              have hfa := htq.sends
              rw [List.forall₂_nil_left_iff] at hfa
              rwa [hjv] at hfa
          rw [hflat] at hperm
          exact List.perm_nil.1 hperm.symm
        exact hwne (hiff.1 hqnil)
  · intro s l h now hd s' out s'' out' ⟨q, _, st⟩ hprep hout hemit
    let fLive := effectiveConfigFacts facts₀ c₀ q.live
    have hSf := effectiveConfigFacts_sendFacts q.live hSendFacts
    obtain ⟨o, s1, hres⟩ := prepare_sim mem hM' rows st.body.sim now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hres.prepare))
    obtain ⟨-, hready⟩ := hres.ready hd rfl
    obtain ⟨s2, out2, hres2⟩ := emit_sim mem rows hres.sim hready now out hout fLive hSf
    obtain ⟨_, q2, hev⟩ := hres2.after
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (hemit.symm.trans hres2.returns))
    rw [hburst_eq hev.sim, hburst_eq st.body.sim]
    exact hev.shrinks
  · intro s l h now hd s' f s'' ⟨q, _, st⟩ hprep hunsent
    let fLive := effectiveConfigFacts facts₀ c₀ q.live
    have hSf := effectiveConfigFacts_sendFacts q.live hSendFacts
    obtain ⟨o, s1, hres⟩ := prepare_sim mem hM' rows st.body.sim now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hres.prepare))
    obtain ⟨-, hready⟩ := hres.ready hd rfl
    obtain ⟨s2, hres2⟩ := unsent_sim mem rows hres.sim hready now f fLive hSf
    obtain ⟨_, q2, hev⟩ := hres2.after
    have hsEq := Library.ok_inj (hunsent.symm.trans hres2.returns)
    subst hsEq
    rw [hburst_eq hev.sim, hburst_eq st.body.sim]
    exact hev.shrinks

/-- Native `Layer.failed_v6` marks matching sockets failed and refills an empty
report slot on `UdpConfiguredStable`, preserving `q.live` and `ReportSlotSound`. -/
theorem UdpConfiguredStable.failed_v6 {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPr mem)) (now token : U64) :
    ∃ next after tagged' es,
      (UdpLayer mem).failed_v6 s now token = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es) (h ++ [.failed token.val]) after tagged' ∧
      after.live = q.live := by
  let mark (packet : Udp.Host.PendingSend) :=
    { packet with resolution := packet.resolution.recordFailure token.val }
  let taggedM := tagged.map fun entry => (entry.1, mark entry.2)
  let afterMarkRes : Udp.Host.RunWithResolution :=
    { q.res with pending := Udp.Host.recordResolutionFailure token.val q.res.pending }
  let afterMark : RunWithConfig := { res := afterMarkRes, live := q.live }
  obtain ⟨markedRows, read, count, run⟩ := failed_resolution_effect mem rows s now token n st.body.sim.count
  have step := Udp.Host.ResolutionStep.failed q.res.pending token.val
  have markedAgrees : afterMarkRes.agrees := step.keeps_taken.trans st.body.agrees
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg)
      (effectiveConfigFacts facts₀ c₀ q.live) q.res (.notice (.failed token.val)) afterMarkRes :=
    ⟨st.body.agrees, markedAgrees, rfl, step⟩
  have runMark := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.notice (.failed token.val)))) afterMark from ⟨rfl, committed⟩)
  have keptMark := kept_append_cfg_base_events (events := [.notice (.failed token.val)])
    (step := [.failed token.val]) st.kept ⟨afterMark, runMark⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.failed token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  have simMark := mark_failed_rows_sim mem rows.law st.body.sim count read
  let markedState : UdpState := { s with rows := markedRows }
  have bodyMark : UdpSizeNormalBody mem (cfgWithLive c₀ afterMark.live) markedState afterMark.res
      (ups (projectUdpHistory (h ++ [.failed token.val]))) n taggedM := by
    refine ⟨by rw [sameUp]; exact simMark, markedAgrees, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [taggedM, afterMark, afterMarkRes, List.map_map, Function.comp_def,
        Udp.Host.recordResolutionFailure, ← st.body.queueMap, mark]
    · intro i sock inside slot nonempty
      change ∃ packet, (pendingAtRow i taggedM).head? = some packet ∧
        HeadResolution sock.wait_v6 packet.resolution
      rw [show pendingAtRow i taggedM = (pendingAtRow i tagged).map mark from pendingAtRow_map i mark tagged,
        List.head?_map]
      exact st.body.heads.record_failure mem token rows.law read i sock inside slot nonempty
    · intro i sock inside slot
      rw [sameUp]
      change (uRowsPr mem).row markedRows i = ok (some sock) at slot
      obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      rw [read i inside, access.row, bind_ok] at slot
      cases old with
      | none => cases Library.ok_inj slot
      | some value =>
        obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
        change Row _ _ (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h)) i
          (markResolutionFailed token value) ((pendingAtRow i taggedM).map Udp.Host.PendingSend.taken)
        rw [pendingAtRow_map]
        change Row _ _ (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h)) i
          (markResolutionFailed token value)
          ((Udp.Host.recordResolutionFailure token.val (pendingAtRow i tagged)).map Udp.Host.PendingSend.taken)
        rw [Udp.Host.recordResolutionFailure_keeps_taken]
        have orig := st.body.fifo i value inside access.row
        exact ⟨orig.handle, RxQueue.socket orig.rx rfl rfl rfl rfl, orig.tx⟩
    · intro i packet member
      rw [pendingAtRow_map, ← List.map_drop, List.mem_map] at member
      obtain ⟨old, oldMember, rfl⟩ := member
      have ready := st.body.tailsReady i old oldMember
      simp only [mark, ready, Udp.Host.SendResolution.recordFailure]
    · intro entry member
      obtain ⟨old, actual, rfl⟩ := List.mem_map.mp member
      obtain ⟨inside, socket, slot⟩ := st.body.tagPresent old actual
      refine ⟨inside, markResolutionFailed token socket, ?_⟩
      change (uRowsPr mem).row markedRows old.1 = _
      rw [read old.1 inside, slot, bind_ok, Option.map_some]
    · intro i sock inside slot empty
      change (uRowsPr mem).row markedRows i = ok (some sock) at slot
      obtain ⟨old, _, access⟩ := rows.law.agree s.rows i
      rw [read i inside, access.row, bind_ok] at slot
      cases old with
      | none => cases Library.ok_inj slot
      | some old =>
        obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
        simp only [markResolutionFailed, st.body.emptyReady i old inside access.row empty]
  cases slot : markedState.send_error with
  | some reason =>
    have scanned : Udp.queue_failed_v6 mem markedState = ok markedState := by
      simp [Udp.queue_failed_v6, slot, core.option.Option.is_some]
    have sound : afterMark.res.ReportSlotSound := by
      intro empty
      have hne := bodyMark.sim.errs
      rw [slot] at hne
      rw [hne] at empty
      cases empty
    exact ⟨markedState, afterMark, taggedM, [.pull (.base (.notice (.failed token.val)))],
      run.trans scanned, ⟨runMark, keptMark, bodyMark.sim.config.send_error, bodyMark, sound⟩, rfl⟩
  | none =>
    obtain ⟨next, scan⟩ := queue_failed_resolution_returns mem rows bodyMark.sim
    obtain ⟨es2, q', tagged', hLv', _, hDelta, run', kept', mode', hSlot'⟩ :=
      cfg_queue_failed_v6_step rows runMark keptMark slot bodyMark scan
    have body' : UdpSizeNormalBody mem (cfgWithLive c₀ q'.live) next q'.res
        (ups (projectUdpHistory (h ++ [.failed token.val]))) n tagged' := by
      cases mode' with
      | normal _ b => exact b
      | unfit _ err _ noIpErr _ _ _ =>
        rcases hDelta with ⟨hSame, _, _⟩ | ⟨_, hErrSome⟩
        · rw [hSame, slot] at err; cases err
        · rw [hErrSome] at noIpErr; cases noIpErr
    have sound : q'.res.ReportSlotSound := by
      cases hErr' : next.send_error with
      | none => exact hSlot' hErr'
      | some _ =>
        intro empty
        have hne := body'.sim.errs
        rw [hErr'] at hne
        rw [hne] at empty
        cases empty
    refine ⟨next, q', tagged', .pull (.base (.notice (.failed token.val))) :: es2, run.trans scan, ?_, hLv'⟩
    simpa only [List.append_assoc, List.singleton_append] using
      UdpConfiguredStable.mk run' kept' body'.sim.config.send_error body' sound

/-- Resolution failure callback on `UdpConfiguredStableRel` (matching `UdpBundlePack.failedV6`). -/
theorem udpConfiguredStableRel_failed_v6 {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {h : List UdpPullHistoryItem} (now token : U64)
    (related : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ next, (UdpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
      ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n next l (h ++ [.failed token.val]) := by
  obtain ⟨l, q, tagged, st⟩ := related
  obtain ⟨next, after, tagged', es, run, kept, _⟩ := st.failed_v6 (udpRowsOkOfLawful hRows) now token
  exact ⟨next, run, l ++ es, after, tagged', kept⟩

private theorem UdpConfiguredStable.prepared_ipv6_head {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {header : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (ready : Ready mem s n header) {address : Std.Array U8 16#usize}
    (ipv6 : header.requested.destination = .V6 address) :
    ∃ sock packet,
      (uRowsPr mem).row s.rows s.chosen = ok (some sock) ∧
      sock.tx.len ≠ 0#usize ∧ (pendingAtRow s.chosen tagged).head? = some packet ∧
      packet.request.destination.isV4 = false := by
  obtain ⟨_, i, sock, _, _, entry, _, _, _, selected, inside, read, view, _, _, sending, _⟩ := ready
  obtain ⟨_, _, _, fifo⟩ := (st.body.fifo i sock inside read).tx
  obtain ⟨rfl, rfl, rfl⟩ := view_det fifo.view view
  have nonempty : sock.tx.len ≠ 0#usize := by
    intro empty; have len := view.len; rw [empty] at len; simp at len
  obtain ⟨packet, head, _⟩ := st.body.heads i sock inside read nonempty
  change (pendingAtRow i tagged).head? = some packet at head
  have destination : entry.remote = header.requested.destination := by
    unfold send_of at sending
    split at sending <;>
      obtain ⟨_, _, made⟩ := Library.bind_ok_inv sending <;>
      exact congrArg (fun req : fictionet_interface_datagrams.IpSend U32 Unit => req.destination)
        (Library.ok_inj made)
  have family : packet.request.destination.isV4 = false := by
    have queued := fifo.sends
    cases sameQueue : pendingAtRow i tagged with
    | nil => rw [sameQueue] at head; cases head
    | cons first _ =>
      rw [sameQueue] at head queued
      obtain rfl := (Option.some.inj head).symm
      cases queued with
      | cons sends _ =>
        have sameDest : toAddress entry.remote = packet.request.destination := sends.destination
        rw [← sameDest, destination, ipv6]; rfl
  exact ⟨sock, packet, by rw [selected]; exact read, nonempty, by rw [selected]; exact head, family⟩

private theorem UdpConfiguredStable.waiting {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsPr mem)) {sock : Socket U P}
    (selected : (uRowsPr mem).row s.rows s.chosen = ok (some sock))
    (nonempty : sock.tx.len ≠ 0#usize)
    {packet : Udp.Host.PendingSend} (head : (pendingAtRow s.chosen tagged).head? = some packet)
    (ipv6 : packet.request.destination.isV4 = false) (token : U64) :
    ∃ next after tagged',
      (UdpLayer mem).waiting_for_v6 s token = ok next ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ [.pull (.base (.notice (.waiting token.val)))])
        (h ++ [.waiting token.val]) after tagged' := by
  have within : s.chosen.val < n.val := by
    by_contra outside
    rw [rows.past s.rows n s.chosen st.body.sim.count (Nat.le_of_not_gt outside)] at selected
    cases Library.ok_inj selected
  obtain ⟨earlier, later, split, noEarlier, _⟩ := pendingAtRow_head_position head
  let marked : Udp.Host.PendingSend := { packet with resolution := .waiting token.val }
  let tagged' := earlier ++ (s.chosen, marked) :: later
  let afterRes : Udp.Host.RunWithResolution := { q.res with pending := tagged'.map Prod.snd }
  let after : RunWithConfig := { res := afterRes, live := q.live }
  have position : q.res.pending = earlier.map Prod.snd ++ packet :: later.map Prod.snd := by
    rw [← st.body.queueMap, split, List.map_append, List.map_cons]
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  obtain ⟨next, run, heads, step⟩ := st.body.heads.waiting_step mem rows st.body.sim.count
    selected nonempty st.body.agrees head ipv6 position fLive token
  obtain ⟨other, ran, sim⟩ := waiting_for_v6_sim mem rows st.body.sim token
  have hNext1 : other = next := Library.ok_inj (ran.symm.trans run)
  rw [hNext1] at sim
  obtain ⟨other2, ran2, read⟩ := waiting_for_v6_effect mem rows s token
  have hNext2 : other2 = next := Library.ok_inj (ran2.symm.trans run)
  rw [hNext2] at read
  obtain ⟨_, absent⟩ | ⟨old, oldRead, _, _, read⟩ := read
  · rw [selected] at absent; cases Library.ok_inj absent
  have hOld : old = sock := (Option.some.inj (Library.ok_inj (selected.symm.trans oldRead))).symm
  rw [hOld] at read
  have rowQueues (i : Usize) :
      ((pendingAtRow i tagged').map Udp.Host.PendingSend.taken) =
        (pendingAtRow i tagged).map Udp.Host.PendingSend.taken := by
    by_cases chosen : i = s.chosen <;>
      simp [tagged', pendingAtRow, split, List.filterMap_append, chosen, eq_comm, marked,
        Udp.Host.PendingSend.taken]
  have sameTail (i : Usize) : (pendingAtRow i tagged').drop 1 = (pendingAtRow i tagged).drop 1 := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', split, pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).drop 1 =
        (pendingAtRow s.chosen earlier ++ packet :: pendingAtRow s.chosen later).drop 1
      rw [noEarlier]; rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, Ne.symm chosen]
  have nextHeads (i : Usize) :
      (pendingAtRow i tagged').head? =
        if i = s.chosen then some marked else (pendingAtRow i tagged).head? := by
    by_cases chosen : i = s.chosen
    · subst i
      simp only [tagged', pendingAtRow, List.filterMap_append, List.filterMap_cons, ↓reduceIte]
      change (pendingAtRow s.chosen earlier ++ marked :: pendingAtRow s.chosen later).head? = _
      rw [noEarlier]; rfl
    · simp [tagged', split, pendingAtRow, List.filterMap_append, chosen, Ne.symm chosen]
  have committed : Udp.Host.ResolutionEvent.step (Message := Msg) fLive q.res (.notice (.waiting token.val)) afterRes := by
    simpa only [afterRes, tagged', marked, List.map_append, List.map_cons] using step
  have run' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.notice (.waiting token.val)))) after from ⟨rfl, committed⟩)
  have kept' := kept_append_cfg_base_events (events := [.notice (.waiting token.val)])
    (step := [.waiting token.val]) st.kept ⟨after, run'⟩ rfl rfl .nil .nil
  have sameUp : ups (projectUdpHistory (h ++ [.waiting token.val])) = ups (projectUdpHistory h) := by
    rw [projectUdpHistory_append, ups_append]; exact List.append_nil _
  refine ⟨next, after, tagged', run,
    ⟨run', kept', sim.config.send_error, ⟨by rw [sameUp]; exact sim, committed.2.1, rfl,
      by simpa only [nextHeads] using heads, ?_, ?_, ?_, ?_⟩, st.slotSound.waiting committed⟩⟩
  · intro i new inside slot
    rw [rowQueues, sameUp]
    rw [read i] at slot
    by_cases chosen : i = s.chosen
    · subst i
      rw [ite_eq_left rfl, ite_eq_right nonempty] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      have orig := st.body.fifo s.chosen sock within selected
      exact ⟨orig.handle, RxQueue.socket orig.rx rfl rfl rfl rfl, orig.tx⟩
    · rw [ite_eq_right chosen] at slot
      exact st.body.fifo i new inside slot
  · intro i p member
    rw [sameTail i] at member
    exact st.body.tailsReady i p member
  · intro entry member
    have source : entry.1.val < n.val ∧ ∃ old, (uRowsPr mem).row s.rows entry.1 = ok (some old) := by
      simp only [tagged', List.mem_append, List.mem_cons] at member
      rcases member with earlierMember | rfl | laterMember
      · exact st.body.tagPresent entry (by rw [split]; exact List.mem_append_left _ earlierMember)
      · exact ⟨within, sock, selected⟩
      · exact st.body.tagPresent entry
          (by rw [split]; exact List.mem_append_right _ (List.mem_cons_of_mem _ laterMember))
    obtain ⟨inside, old, slot⟩ := source
    refine ⟨inside, ?_⟩
    rw [read entry.1]
    by_cases chosen : entry.1 = s.chosen
    · rw [ite_eq_left chosen]; exact ⟨_, rfl⟩
    · rw [ite_eq_right chosen]; exact ⟨old, slot⟩
  · intro i new inside slot empty
    rw [read i] at slot
    by_cases chosen : i = s.chosen
    · subst i
      rw [ite_eq_left rfl, ite_eq_right nonempty] at slot
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact (nonempty empty).elim
    · rw [ite_eq_right chosen] at slot
      exact st.body.emptyReady i new inside slot empty

/-- Native `waiting_for_v6` + `deferred` after an IPv6 `prepare` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.waiting_after_prepare {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s next : UdpState}
    {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {now : U64} {header : fictionet_core.layer.Header Rd}
    (st : UdpConfiguredStable mem c₀ facts₀ n next l h q tagged)
    {cBefore : Cfg} {q₀ : Udp.Host.Run} {up₀ : List Up'} (before : Sim mem cBefore s q₀ up₀ n)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPr mem))
    (run : (UdpLayer mem).prepare s now = ok (some header, next))
    {address : Std.Array U8 16#usize} (ipv6 : header.requested.destination = .V6 address) (token : U64) :
    ∃ marked deferred after tagged',
      (UdpLayer mem).waiting_for_v6 next token = ok marked ∧
      (UdpLayer mem).deferred marked now = ok deferred ∧
      UdpConfiguredStable mem c₀ facts₀ n deferred (l ++ [.pull (.base (.notice (.waiting token.val)))])
        (h ++ [.waiting token.val, .deferred (callTime now)]) after tagged' := by
  obtain ⟨_, _, prepared⟩ := prepare_sim mem hM rows before now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (prepared.prepare.symm.trans run))
  obtain ⟨_, _, read, nonempty, head, family⟩ := st.prepared_ipv6_head (prepared.ready header rfl).2 ipv6
  obtain ⟨marked, after, tagged', waitRun, waiting⟩ := st.waiting rows read nonempty head family token
  obtain ⟨deferred, deferRun, finished⟩ := waiting.deferred rows now
  exact ⟨marked, deferred, after, tagged', waitRun, deferRun,
    by simpa only [List.append_assoc, List.singleton_append] using finished⟩

/-- Resolution waiting + deferral callback on `UdpConfiguredStableRel`
(matching `UdpBundlePack.waitingV6`). -/
theorem udpConfiguredStableRel_waiting_v6 {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s₀ s : UdpState} {h₀ h : List UdpPullHistoryItem} {now : U64}
    {hd : fictionet_core.layer.Header Rd} (token : U64)
    (before : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s₀ l h₀)
    (prepare : (UdpTakes mem).LayerInst.prepare s₀ now = ok (some hd, s))
    (ipv6 : ∃ a, hd.requested.destination = .V6 a)
    (related : ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    ∃ marked deferred,
      (UdpTakes mem).LayerInst.waiting_for_v6 s token = ok marked ∧
      (UdpTakes mem).LayerInst.deferred marked now = ok deferred ∧
      ∃ l, UdpConfiguredStableRel mem c₀ facts₀ n deferred l
        (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  obtain ⟨_, _, _, stBefore⟩ := before
  obtain ⟨l, _, _, stReady⟩ := related
  obtain ⟨_, family⟩ := ipv6
  obtain ⟨marked, deferred, after, tagged', waitRun, deferRun, kept⟩ :=
    stReady.waiting_after_prepare stBefore.body.sim (UdpLayerRfc.Lawful.of_chain hM)
      (udpRowsOkOfLawful hRows) prepare family token
  exact ⟨marked, deferred, waitRun, deferRun, _, after, tagged', kept⟩

end ConfiguredProgressAndResolution

#print axioms udpConfiguredStableRel_progress
#print axioms UdpConfiguredStable.failed_v6
#print axioms udpConfiguredStableRel_failed_v6
#print axioms UdpConfiguredStable.waiting_after_prepare
#print axioms udpConfiguredStableRel_waiting_v6

end StackGlue.Poll
