import StackProofs.Top.Glue.PollUdpRetainedBundlePull

/-! Raw `Takes.pull` (`MeetsRfc.pull`) and addressed report pull (`.inr ()` of
`udpApiWithPull`) on `RetainedUdpBundleState` / `RetainedUdpBundleRel` over
`retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsPl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Addressed report pull (`.inr ()` of `udpApiWithPull`) on
`RetainedUdpBundleState` over `retainedUdpForm`. -/
theorem RetainedUdpBundleState.reportPull {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPl mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀) (now : U64) :
    ∃ report s' es q' tagged',
      (UdpTakes mem).pull s now = ok (report, s') ∧
      RetainedUdpBundleState mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr report))]) q' tagged' ∧
      q'.live = q.live ∧
      (Rfc.Runs (· = q) (RetainedUdpEvent.step facts₀ c₀) es q' ∧ ∀ e ∈ es, e.SizeFirst) ∧
      ∃ base, es.map RetainedUdpEvent.toConfigured =
        (udpAddressedPullEvents report base).map UdpConfiguredEvent.pull := by
  obtain ⟨p, s', es, q', tagged', hPull, hNotTaken, hNothingNil, st', hLv, went⟩ :=
    st.pull hM rows hSendFacts now
  cases p with
  | Taken => exact (hNotTaken rfl).elim
  | Nothing =>
    obtain ⟨rfl, _⟩ := hNothingNil rfl
    have hRun0 : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q' := by
      simpa using st'.run
    have hRun' := Rfc.Runs.snoc hRun0
      (show RetainedUdpEvent.step facts₀ c₀ q' (.configured (.pull (.reportPull (some false)))) q' from rfl)
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [.configured (.pull (.reportPull (some false)))])
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr .Nothing))]) :=
      kept_append_retained_events st.kept ⟨q', hRun'⟩ rfl rfl (.cons rfl .nil) .nil
    have hUpsEq : ups (projectUdpHistory (h ++ [.above (.call (.inr ())), .up (.answer (.inr .Nothing))])) =
        ups (projectUdpHistory (h ++ pulled (.Nothing : layer.Pulled Ab))) := by
      rw [projectUdpHistory_append, projectUdpHistory_append, projectUdpHistory_pull_call]
      rfl
    exact ⟨.Nothing, s', [.configured (.pull (.reportPull (some false)))], q', tagged', hPull,
      ⟨hRun', hKept', st'.body.with_ups (fun hd => by rw [hUpsEq]), st'.slotSound⟩, hLv,
      RetainedUdpEvent.went_append ⟨went.1, by simp⟩ (RetainedUdpEvent.went_one rfl trivial), [], rfl⟩
  | Up report =>
    have hInsertRun : ∀ (xs : List RetainedUdpEvent) (q2 : RunWithConfig),
        Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ xs) q2 →
        Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
          (l ++ (.configured (.pull (.reportPull none)) :: xs)) q2 := by
      intro xs
      induction xs using List.reverseRecOn with
      | nil =>
        intro q2 hR
        rw [List.append_nil] at hR
        exact Rfc.Runs.snoc hR rfl
      | append_singleton ys y ih =>
        intro q2 hR
        rw [← List.append_assoc] at hR
        generalize heq : (l ++ ys) ++ [y] = log at hR
        cases hR with
        | nil _ => exact absurd heq (by simp)
        | @snoc prev _ _ _ hPrev hStep =>
          have hlen : (l ++ ys).length = prev.length := by
            apply Nat.add_right_cancel (m := 1)
            simpa only [List.length_append, List.length_singleton] using congrArg List.length heq
          obtain ⟨hLog, hEvent⟩ := List.append_inj heq hlen
          cases hLog
          cases (List.cons.inj hEvent).1
          simpa only [List.append_assoc, List.cons_append] using
            Rfc.Runs.snoc (ih _ hPrev) hStep
    have hRun' := hInsertRun es q' st'.run
    have ⟨hBelowEs, hAboveEs, hUpEs, hDownEs⟩ := st.kept.step st'.kept
    change es.flatMap (retainedUdpForm facts₀ c₀).below = [] at hBelowEs
    change es.flatMap (retainedUdpForm facts₀ c₀).above = [] at hAboveEs
    have hDownNil : (retainedUdpForm facts₀ c₀).madeDown es = [] :=
      List.forall₂_nil_left_iff.mp hDownEs
    have hUpAns : List.Forall₂ udpPullReading.up [.answer (.inr (.Up report))]
        ((retainedUdpForm facts₀ c₀).madeUp (.configured (.pull (.reportPull none)) :: es)) := by
      change List.Forall₂ udpPullReading.up [.answer (.inr (.Up report))]
        ([] ++ (retainedUdpForm facts₀ c₀).madeUp es)
      rw [List.nil_append]
      change List.Forall₂ udpPullReading.up [.record report]
        ((retainedUdpForm facts₀ c₀).madeUp es) at hUpEs
      generalize hOut : (retainedUdpForm facts₀ c₀).madeUp es = outputs at hUpEs ⊢
      cases hUpEs with
      | cons hRead hTail =>
        cases hTail
        rename_i output
        cases output with
        | inl u => exact .cons hRead .nil
        | inr b => cases hRead
    have hKept' : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ (.configured (.pull (.reportPull none)) :: es))
        (h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up report)))]) :=
      kept_append_retained_events st.kept ⟨q', hRun'⟩
        (by rw [List.flatMap_cons]; exact hBelowEs)
        (by rw [List.flatMap_cons]; change [Sum.inr ()] ++ _ = [Sum.inr ()]; rw [hAboveEs, List.append_nil])
        hUpAns
        (by rw [Rfc.madeDown, List.flatMap_cons]; change List.Forall₂ _ [] ([] ++ (retainedUdpForm facts₀ c₀).madeDown es); rw [hDownNil]; exact .nil)
    have hUpsEq : ups (projectUdpHistory (h ++ [.above (.call (.inr ())), .up (.answer (.inr (.Up report)))])) =
        ups (projectUdpHistory (h ++ pulled (.Up report : layer.Pulled Ab))) := by
      rw [projectUdpHistory_append, projectUdpHistory_append, projectUdpHistory_pull_call]
      rfl
    obtain ⟨base, reads⟩ := PulledEvent.base went.2
    exact ⟨.Up report, s', .configured (.pull (.reportPull none)) :: es, q', tagged', hPull,
      ⟨hRun', hKept', st'.body.with_ups (fun hd => by rw [hUpsEq]), st'.slotSound⟩, hLv,
      RetainedUdpEvent.went_append (RetainedUdpEvent.went_one (facts₀ := facts₀) (c₀ := c₀)
        (Holds := RetainedUdpEvent.SizeFirst) (q := q) (q' := q) (e := .configured (.pull (.reportPull none))) rfl trivial)
        (went.imp_right fun told e inside => (told e inside).1),
      base, by rw [List.map_cons, reads]; rfl⟩

end RetainedPull

#print axioms RetainedUdpBundleState.reportPull

end StackGlue.Poll
