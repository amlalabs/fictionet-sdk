import StackProofs.Top.Glue.PollUdpRetainedBundleEgress
import StackProofs.Top.Glue.PollUdpRetainedBundleCheck
import UdpLayer.Step.Wake
import UdpLayer.Lemmas.NoHangs.Measure
import UdpLayer.Lemmas.Sim.ResolutionFailure

/-! Native `wake`, `prepare`, `unblocked`, `progress`, `failed_v6`, and
`waiting_for_v6` + `deferred` clauses on `RetainedUdpBundleState` /
`RetainedUdpBundleRel` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedProgressAndResolution

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

private abbrev uRowsPg (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- In any `RetainedUdpNormalBody`, the native burst measure equals the number
of queued sends `q.udp.sending.length`. -/
theorem burst_eq_retained {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsPg mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    UdpLayerNoHangs.burst mem n s = q.udp.sending.length := by
  classical
  let grp : Nat → List Udp.Host.Taken := fun j =>
    tagged.filterMap fun e => if e.1.val = j then some e.2.taken else none
  have hRowEq : ∀ j ∈ List.range n.val, UdpLayerNoHangs.rowTxLen mem n s j = (grp j).length := by
    intro j hj
    have hlt : j < n.val := List.mem_range.mp hj
    let ji : Usize := UdpLayerNoHangs.idx n j hlt
    have hjv : ji.val = j := UdpLayerNoHangs.idx_val n j hlt
    have hGrpEq : (grp j).length = (pendingAtRow ji tagged).length := by
      have hMap : grp j = (pendingAtRow ji tagged).map Udp.Host.PendingSend.taken := by
        clear b
        simp only [grp, pendingAtRow]
        induction tagged with
        | nil => rfl
        | cons e es ih =>
          simp only [List.filterMap_cons]
          by_cases hE : e.1 = ji
          · simp [hE, hjv, ih]
          · have hNe : e.1.val ≠ j := fun hv => hE (UScalar.eq_of_val_eq (hv.trans hjv.symm))
            simp [hE, hNe, ih]
      rw [hMap, List.length_map]
    obtain ⟨o, _, acc⟩ := rows.law.agree s.rows ji
    unfold UdpLayerNoHangs.rowTxLen
    simp only [hlt, ↓reduceDIte]
    cases o with
    | none =>
      have hNo : ¬ ∃ sock, (uRowsPg mem).row s.rows ji = ok (some sock) := by
        rintro ⟨sock, hR⟩; rw [acc.row] at hR; cases Library.ok_inj hR
      rw [dite_eq_right hNo, hGrpEq, (b.emptyRow ji (by omega) acc.row).1]; rfl
    | some sock =>
      have hEx : ∃ sock', (uRowsPg mem).row s.rows ji = ok (some sock') := ⟨sock, acc.row⟩
      rw [dite_eq_left hEx]
      have hRead : (uRowsPg mem).row s.rows ji = ok (some (Classical.choose hEx)) :=
        Classical.choose_spec hEx
      have hCh : Classical.choose hEx = sock :=
        Option.some.inj (Library.ok_inj (hRead.symm.trans acc.row))
      rw [hCh, hGrpEq]
      obtain ⟨es, met, pay, hTx⟩ := (b.fifo ji sock (by omega) acc.row).tx
      rw [hTx.view.len, List.Forall₂.length_eq hTx.sends]
  unfold UdpLayerNoHangs.burst
  rw [List.map_congr_left hRowEq, ← List.length_flatMap]
  exact b.perm.length_eq

/-- Native `Layer.wake` on `RetainedUdpNormalBody`. -/
theorem RetainedUdpNormalBody.wake {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsPg mem)) {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    ∃ w : U64, WakeOut mem s q.udp n w := by
  have hrow : ∀ i, ∃ o, (uRowsPg mem).row s.rows i = ok o := fun i => by
    obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i; exact ⟨o, acc.row⟩
  have hnil_of_all0 : (∀ i sock, i.val < n.val → (uRowsPg mem).row s.rows i = ok (some sock) →
      sock.tx.len = 0#usize) → q.udp.sending = [] := by
    intro hall0
    have hLen : UdpLayerNoHangs.burst mem n s = 0 := by
      unfold UdpLayerNoHangs.burst
      have hAll : ∀ j ∈ List.range n.val, UdpLayerNoHangs.rowTxLen mem n s j = 0 := by
        intro j hj; have hlt : j < n.val := List.mem_range.mp hj
        classical unfold UdpLayerNoHangs.rowTxLen; simp only [hlt, ↓reduceDIte]
        split
        · rename_i hEx
          have := hall0 (UdpLayerNoHangs.idx n j hlt) (Classical.choose hEx)
            (by rw [UdpLayerNoHangs.idx_val]; exact hlt) (Classical.choose_spec hEx)
          rw [this]; rfl
        · rfl
      rw [List.map_congr_left hAll]; simp
    rw [burst_eq_retained rows b] at hLen
    exact List.eq_nil_of_length_eq_zero hLen
  have hall0_of_nil : q.udp.sending = [] → ∀ i sock, i.val < n.val →
      (uRowsPg mem).row s.rows i = ok (some sock) → sock.tx.len = 0#usize := by
    intro hnil i sock hi hsock
    have hle := UdpLayerNoHangs.tx_len_le_burst mem hi hsock
    rw [burst_eq_retained rows b, hnil] at hle
    exact UScalar.eq_of_val_eq (by simpa using Nat.eq_zero_of_le_zero hle)
  by_cases hdef : s.deferred_at = core.num.U64.MAX
  · set a0 : Usize := if s.turn < n then s.turn else 0#usize with ha0
    obtain ⟨r, hr, hm⟩ := next_sender_loop_spec (X := UM) mem s.rows n a0.val
      hrow n.val a0 0#usize (by simp) (by simp) (fun h => by
        simp only [show (0#usize).val = 0 from rfl, Nat.add_zero]
        rw [Nat.mod_eq_of_lt]; rw [ha0]; split <;> [scalar_tac; (simp only [show (0#usize).val = 0 from rfl]; simpa using h)])
    have hns : Udp.next_sender mem s = ok r := by
      unfold Udp.next_sender; simp only [b.count, bind_ok]
      rw [show (if s.turn < n then ok s.turn else ok 0#usize : Result Usize) = ok a0 by rw [ha0]; split <;> rfl,
        bind_ok, hr]
    cases r with
    | none =>
      have hall0 : ∀ i sock, i.val < n.val → (uRowsPg mem).row s.rows i = ok (some sock) → sock.tx.len = 0#usize := by
        intro i sock hi hsi; obtain ⟨k, hk, hkv⟩ := reach a0.val n.val i.val hi
        exact hm k (by simp) hk i hkv.symm sock hsi
      exact ⟨core.num.U64.MAX,
        { call := by unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake; simp [hdef, hns],
          idle := ⟨fun _ => rfl, fun _ => hnil_of_all0 hall0⟩,
          deferred := fun _ hne => absurd rfl hne }⟩
    | some at' =>
      obtain ⟨hatn, sock, hsock, hne⟩ := hm
      exact ⟨0#u64,
        { call := by unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake; simp [hdef, hns],
          idle := ⟨fun hnil => absurd (hall0_of_nil hnil at' sock hatn hsock) hne, fun h0 => absurd h0 (by decide)⟩,
          deferred := fun hall _ => by
            rcases hall at' sock hatn hsock with h0 | ⟨hdne, -⟩
            · exact absurd h0 hne
            · exact absurd hdef hdne }⟩
  · obtain ⟨w, hwd'⟩ := wake_deferred_loop_spec (X := UM) mem
      s.rows n hrow n.val 0#usize false (by simp) (by simp)
    have hwd : Udp.wake_deferred mem s = ok w := by unfold Udp.wake_deferred; simp [b.count, hwd'.loop]
    refine ⟨w,
      { call := by unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake; simp [hdef, hwd],
        idle := ⟨fun hnil => hwd'.idle_of (fun i sock _ hi hsi => hall0_of_nil hnil i sock hi hsi) rfl,
          fun hwm => hnil_of_all0 (fun i sock hi hsi => (hwd'.idle hwm).2 i sock (by simp) hi hsi)⟩,
        deferred := fun hall hne => ?_ }⟩
    have hwval : w.val = U64.max - 1 := hwd'.deferred (fun i sock _ hi hsi => (hall i sock hi hsi).imp id And.right) hne
    have hex : ∃ i sock, BusyRow mem s.rows n i sock := by
      by_contra hno
      exact hne (hwd'.idle_of (fun i sock _ hi hsi => by
        by_contra hne0; exact hno ⟨i, sock, ⟨hi, hsi, hne0⟩⟩) rfl)
    exact ⟨hwval, hdef, hex⟩

/-- Complete `MeetsRfc.wake` clause on `RetainedUdpBundleRel`. -/
theorem retainedUdpBundleRel_wake {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ w : U64, (UdpTakes mem).LayerInst.wake s = ok w ∧
      ((retainedUdpForm facts₀ c₀).Recoverable l ((retainedUdpForm facts₀ c₀).latest l) →
        ∀ t, ¬ (retainedUdpForm facts₀ c₀).Recoverable l t → w.val ≠ U64.max ∧ w.val < t) := by
  have rows := udpRowsOkOfLawful hRows
  obtain ⟨_, _, st⟩ := rel
  obtain ⟨w, hwo⟩ := st.body.wake rows
  exact ⟨w, hwo.call, fun _ t missing => (missing (st.recoverable hSendFacts t)).elim⟩

/-- Complete `MeetsRfc.unblocked` clause on `RetainedUdpBundleRel`. -/
theorem retainedUdpBundleRel_unblocked {mem : memory.Memory UM U P Rows Addr}
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ s', (UdpTakes mem).LayerInst.unblocked s = ok s' ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s' l h := by
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨s', hRun, st', _⟩ := st.unblocked_step (udpRowsOkOfLawful hRows)
  exact ⟨s', hRun, q, tagged, st'⟩

/-- Complete `MeetsRfc.prepare` clause on `RetainedUdpBundleRel`. -/
theorem retainedUdpBundleRel_prepare {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (now : U64) (rel : RetainedUdpBundleRel mem c₀ facts₀ n s l h) :
    ∃ o s' es, (UdpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
      RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) h ∧
      (retainedUdpForm facts₀ c₀).At ((retainedUdpForm facts₀ c₀).clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ Udp.maxLength ∧ True ∧
        OnTime (retainedUdpForm facts₀ c₀) l es ((retainedUdpForm facts₀ c₀).clock l now)
          ((retainedUdpForm facts₀ c₀).clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            RetainedUdpBundleRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            (retainedUdpForm facts₀ c₀).At ((retainedUdpForm facts₀ c₀).clock (l ++ es) now) es' ∧
            OnTime (retainedUdpForm facts₀ c₀) (l ++ es) es'
              ((retainedUdpForm facts₀ c₀).clock (l ++ es) now)
              ((retainedUdpForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', (UdpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
          RetainedUdpBundleRel mem c₀ facts₀ n s'' (l ++ es ++ es')
            (h ++ [.down (.request hd.requested), .unsent f]) ∧
          (retainedUdpForm facts₀ c₀).At ((retainedUdpForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (retainedUdpForm facts₀ c₀) (l ++ es) es'
            ((retainedUdpForm facts₀ c₀).clock (l ++ es) now)
            ((retainedUdpForm facts₀ c₀).clock (l ++ es) now)) ∧
        (∃ s'' es', (UdpTakes mem).LayerInst.deferred s' now = ok s'' ∧
          DeferredThen (retainedUdpForm facts₀ c₀) udpPullReading
            (RetainedUdpBundleRel mem c₀ facts₀ n) s'' (l ++ es) es' h hd.requested now ∧
          (retainedUdpForm facts₀ c₀).At ((retainedUdpForm facts₀ c₀).clock (l ++ es) now) es' ∧
          OnTime (retainedUdpForm facts₀ c₀) (l ++ es) es'
            ((retainedUdpForm facts₀ c₀).clock (l ++ es) now)
            ((retainedUdpForm facts₀ c₀).clock (l ++ es) now))) ∧
      (o = none →
        OnTime (retainedUdpForm facts₀ c₀) l es ((retainedUdpForm facts₀ c₀).clock l now + 1)
          ((retainedUdpForm facts₀ c₀).clock l now) ∧
        ((∃ s'', (UdpTakes mem).pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w →
            (retainedUdpForm facts₀ c₀).clock l now < w.val →
            ¬ (retainedUdpForm facts₀ c₀).Due (l ++ es) ((retainedUdpForm facts₀ c₀).clock l now)) ∧
          ∀ w : U64, (UdpTakes mem).LayerInst.wake s' = ok w → w.val = U64.max →
            (retainedUdpForm facts₀ c₀).Recoverable (l ++ es) ((retainedUdpForm facts₀ c₀).latest (l ++ es)) →
              QuietEnd false (UdpTakes mem) s' ((retainedUdpForm facts₀ c₀).Finished (l ++ es)))) := by
  have rows := udpRowsOkOfLawful hRows
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨o, next, prepared⟩ := st.prepare hM' rows now
  refine ⟨o, next, [], prepared.prepare, ⟨q, tagged, by simpa only [List.append_nil] using prepared.state⟩,
    retainedUdpForm_at facts₀ c₀ _ _, ?_, ?_⟩
  · intro hd selected
    obtain ⟨hLe, hReady⟩ := prepared.ready hd selected
    refine ⟨hLe, trivial, (fun _ => by simpa only [List.append_nil] using st.recoverable hSendFacts _),
      ?_, ?_, ?_⟩
    · intro out capacity
      obtain ⟨s'', out', es', after, tagged', run, count, committed, _, _⟩ :=
        prepared.state.emit rows hSendFacts hReady now out capacity
      exact ⟨s'', out', es', run, count, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        retainedUdpForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable hSendFacts _⟩
    · intro f
      obtain ⟨s'', es', after, tagged', run, committed, _, _⟩ :=
        prepared.state.unsent rows hSendFacts hReady now f
      exact ⟨s'', es', run, ⟨after, tagged', by simpa only [List.append_nil] using committed⟩,
        retainedUdpForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using committed.recoverable hSendFacts _⟩
    · obtain ⟨s'', run, deferred, _⟩ := prepared.state.deferred rows now
      have nextRel : RetainedUdpBundleRel mem c₀ facts₀ n s'' ((l ++ []) ++ []) (h ++ [.deferred (callTime now)]) :=
        ⟨q, tagged, by simpa only [List.append_nil] using deferred⟩
      exact ⟨s'', [], run, DeferredThen.plain (fun _ hp => hp) nextRel, retainedUdpForm_at facts₀ c₀ _ _,
        fun _ => by simpa only [List.append_nil] using deferred.recoverable hSendFacts _⟩
  · intro nothing
    refine ⟨(fun _ => by simpa only [List.append_nil] using st.recoverable hSendFacts _), ?_⟩
    rintro ⟨s'', quiet⟩
    refine ⟨(fun _ _ _ due => due), ?_⟩
    intro w read maxWake _
    obtain ⟨_, errors, _⟩ := prepared.idle nothing s'' quiet
    obtain ⟨actual, hwo⟩ := prepared.state.body.wake rows
    have readWake := Library.ok_inj (hwo.call.symm.trans read)
    have top : w = core.num.U64.MAX := UScalar.eq_of_val_eq (by
      rw [maxWake]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax])
    have empty : q.res.pending = [] :=
      List.map_eq_nil_iff.mp (prepared.state.body.agrees.trans (hwo.idle.2 (readWake.trans top)))
    exact ⟨q, by simpa only [List.append_nil] using st.run, empty, errors⟩

/-- Complete `MeetsRfc.progress` clause on `RetainedUdpBundleRel`
(`rank := fun _ => 0`, `burst := UdpLayerNoHangs.burst mem n`). -/
theorem retainedUdpBundleRel_progress {mem : memory.Memory UM U P Rows Addr}
    (hM : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsLawful (uRowsPg mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) :
    ∃ (rank burst : UdpState → Nat),
      (∀ {s l h} (now : U64) s', RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (none, s') →
        (UdpTakes mem).pull s' now = ok (.Nothing, s'') →
        (UdpTakes mem).LayerInst.wake s' = ok w →
        w.val ≠ U64.max → (retainedUdpForm facts₀ c₀).clock l now < U64.max / 2 →
        (retainedUdpForm facts₀ c₀).clock l now < w.val ∧
          ∃ o'' s3, (UdpTakes mem).LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, (UdpTakes mem).pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, (UdpTakes mem).LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                (UdpTakes mem).pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val →
        (UdpTakes mem).LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        RetainedUdpBundleRel mem c₀ facts₀ n s l h →
        (UdpTakes mem).LayerInst.prepare s now = ok (some hd, s') →
        (UdpTakes mem).LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  classical
  have rows := udpRowsOkOfLawful hRows
  have hM' := UdpLayerRfc.Lawful.of_chain hM
  refine ⟨fun _ => 0, UdpLayerNoHangs.burst mem n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s l h now s' ⟨q, tagged, st⟩ hpull
    obtain ⟨p, _, _, _, _, hpull', hne, _, _, _⟩ := st.pull hM' rows hSendFacts now
    rw [hpull] at hpull'; simp only [ok.injEq, Prod.mk.injEq] at hpull'
    exact absurd hpull'.1.symm hne
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro s l h now s' s'' w ⟨q, tagged, st⟩ hprep hpull hwake hne hclk
    obtain ⟨o, s1, hres⟩ := st.prepare hM' rows now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hres.prepare))
    obtain ⟨hse', -, hall⟩ := hres.idle rfl s'' hpull
    obtain ⟨w', hwo⟩ := hres.state.body.wake rows
    have hwEq := Library.ok_inj (hwake.symm.trans hwo.call); subst hwEq
    have hwne : w ≠ core.num.U64.MAX := fun e => by apply hne; rw [e]; simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
    have hwd := hwo.deferred (fun i sock hi hsi => (hall i sock hi hsi).imp id (fun hh => ⟨hh.2.1, hh.2.2⟩)) hwne
    have hdef_eq_now : s'.deferred_at = now := by
      obtain ⟨i0, sock0, hbusy⟩ := hwd.busy
      rcases hall i0 sock0 hbusy.lt hbusy.row with h0 | ⟨heq, -, -⟩
      · exact absurd h0 hbusy.nonempty
      · exact heq
    have hclk_eq : (retainedUdpForm facts₀ c₀).clock l now = now.val := by
      have h0 := hclk
      unfold Machines.Rfc.clock Machines.callTime at h0 ⊢
      rw [retainedUdpForm_latest facts₀ c₀ l, Nat.max_zero] at h0 ⊢
      have hm : 2 ≤ U64.max := by simp [U64.max_eq]
      exact Nat.min_eq_left (by omega)
    have hnow_lt : now.val < w.val := by
      rw [hclk_eq] at hclk
      have hwVal := hwd.at_deferral
      have hm : 2 ≤ U64.max := by simp [U64.max_eq]
      omega
    have hw_ne_def : w ≠ s'.deferred_at := by rw [hdef_eq_now]; intro e; rw [e] at hnow_lt; omega
    refine ⟨by rw [hclk_eq]; exact hnow_lt, ?_⟩
    obtain ⟨o'', s3, hres3⟩ := hres.state.prepare hM' rows w
    have hs3_def : s3.deferred_at = core.num.U64.MAX := hres3.clears_deferral hse' hwd.deferred hw_ne_def
    refine ⟨o'', s3, hres3.prepare, ?_⟩
    cases o'' with
    | some _ => exact Or.inl rfl
    | none =>
      obtain ⟨p3, s4, _, _, _, hpull3, hne3, _, _, _⟩ := hres3.state.pull hM' rows hSendFacts w
      cases p3 with
      | Up x => exact Or.inr (Or.inl ⟨x, s4, hpull3⟩)
      | Taken => exact absurd rfl hne3
      | Nothing =>
        exfalso
        obtain ⟨-, -, hall3⟩ := hres3.idle rfl s4 hpull3
        have hall3_0 : ∀ i sock, i.val < n.val → (uRowsPg mem).row s3.rows i = ok (some sock) → sock.tx.len = 0#usize :=
          fun i sock hi hsi => by
            rcases hall3 i sock hi hsi with h0 | ⟨_, hneMax, _⟩
            · exact h0
            · exact (hneMax hs3_def).elim
        have hBurst0 : UdpLayerNoHangs.burst mem n s3 = 0 := by
          unfold UdpLayerNoHangs.burst
          have hAll : ∀ j ∈ List.range n.val, UdpLayerNoHangs.rowTxLen mem n s3 j = 0 := by
            intro j hj; have hlt : j < n.val := List.mem_range.mp hj
            unfold UdpLayerNoHangs.rowTxLen; simp only [hlt, ↓reduceDIte]
            split
            · rename_i hEx
              have := hall3_0 (UdpLayerNoHangs.idx n j hlt) (Classical.choose hEx)
                (by rw [UdpLayerNoHangs.idx_val]; exact hlt) (Classical.choose_spec hEx)
              rw [this]; rfl
            · rfl
          rw [List.map_congr_left hAll]; simp
        rw [burst_eq_retained rows hres3.state.body] at hBurst0
        exact hwne (hwo.idle.1 (List.eq_nil_of_length_eq_zero hBurst0))
  · intro s l h now hd s' out s'' out' ⟨q, tagged, st⟩ hprep hout hemit
    obtain ⟨o, s1, hres⟩ := st.prepare hM' rows now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hres.prepare))
    obtain ⟨-, hReady⟩ := hres.ready hd rfl
    obtain ⟨s2, out2, _, q2, _, hEmit', _, st2, hShrink, _⟩ := hres.state.emit rows hSendFacts hReady now out hout
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Library.ok_inj (hemit.symm.trans hEmit'))
    rw [burst_eq_retained rows st2.body, burst_eq_retained rows st.body,
      ← st2.body.agrees, ← st.body.agrees, List.length_map, List.length_map]
    exact hShrink
  · intro s l h now hd s' f s'' ⟨q, tagged, st⟩ hprep hunsent
    obtain ⟨o, s1, hres⟩ := st.prepare hM' rows now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (hprep.symm.trans hres.prepare))
    obtain ⟨-, hReady⟩ := hres.ready hd rfl
    obtain ⟨s2, _, q2, _, hUns', st2, hShrink, _⟩ := hres.state.unsent rows hSendFacts hReady now f
    have hsEq := Library.ok_inj (hunsent.symm.trans hUns'); subst hsEq
    rw [burst_eq_retained rows st2.body, burst_eq_retained rows st.body,
      ← st2.body.agrees, ← st.body.agrees, List.length_map, List.length_map]
    exact hShrink

end RetainedProgressAndResolution

#print axioms burst_eq_retained
#print axioms RetainedUdpNormalBody.wake
#print axioms retainedUdpBundleRel_wake
#print axioms retainedUdpBundleRel_unblocked
#print axioms retainedUdpBundleRel_prepare
#print axioms retainedUdpBundleRel_progress

end StackGlue.Poll
