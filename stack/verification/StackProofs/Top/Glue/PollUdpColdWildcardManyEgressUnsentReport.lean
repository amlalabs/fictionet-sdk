import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsent

/-! # The report of the last queued cold UDP wildcard, refused by IP

With no wildcard left in a queue the state is still not the ordinary retained
one: the native report slot holds the refusal of a wildcard the ordinary run
never had. The native pull that hands the refusal up gives the ordinary state
back. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyUnsentReport

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsUr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Only the refusal is left: the single-occurrence relation on the same state. -/
theorem coldWildcardMany_restrict_refusal {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {occ : ColdWildcardOccurrence}
    {why : fictionet_interface_datagrams.SendRefusal} {wcLog : List ColdWildcardEvent}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h [] (some (occ, why)) wcLog) :
    ColdWildcardAdmissionRel mem c₀ facts₀ n s l h occ 0 (.pendingUnsentRefusal why) wcLog := by
  obtain ⟨q, tagged, st⟩ := rel
  have b := st.body
  obtain ⟨err, at_, noErrors, inside, sock, hRow⟩ := b.report
  have row : ∀ i sk, i.val < n.val → (uRowsUr mem).row s.rows i = ok (some sk) →
      RetainedRow mem (cfgWithLive c₀ q.live) q.res.udp (ups (projectUdpHistory h)) i sk
        (pendingAtRow i tagged) := fun i sk hi hR =>
    (coldWildcardManyRow_untracked_iff (by simp)).mp (b.fifo i sk hi hR)
  exact ⟨q, tagged, st.run, st.kept, st.notUnfit,
    { b with
      slotLt := inside
      errs := ⟨err, at_, noErrors⟩
      headsOther := fun i sk hi _ hR hLen => b.heads i sk hi hR hLen
      headAtSlot := fun sk hR hLen => b.heads occ.slot sk inside hR hLen
      emptyRow := fun i hi hR =>
        ⟨fun hSlot => (by subst hSlot; cases Library.ok_inj (hRow.symm.trans hR)), b.emptyRow i hi hR⟩
      fifoOther := fun i sk hi _ hR => row i sk hi hR
      fifoAtSlot := ⟨sock, hRow, row occ.slot sock inside hRow⟩
      tailsReady := fun i p hp => b.tailsReady i p (by
        simpa [coldWildcardAt, ColdWildcardPhase.queuedCheck] using hp) }, st.slotSound⟩

/-- The native pull of that refusal. The ordinary state is back unless the same
pull put another report in the slot. -/
theorem coldWildcardMany_pull_last_refusal_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {why : fictionet_interface_datagrams.SendRefusal}
    {wcLog : List ColdWildcardEvent} {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h [] (some (occ, why)) wcLog)
    (run : udpPull mem s now = ok (p, s')) :
    p = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    ∃ es q tagged, RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ es) h q tagged ∧
      (s'.send_error = none → RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) h) := by
  exact coldWildcardAdmission_drain_unsent_enters_retained storage.rows
    (coldWildcardMany_restrict_refusal rel) run

/-- The last queued wildcard: native `prepare`, IP's refusal, and the pull that
hands it up. -/
theorem coldWildcardMany_unsent_last_pull_of_run {mem : memory.Memory UM U P Rows Addr}
    (storage : UdpStorageLaws mem) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s s1 s2 s' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {now later pulled_ : U64}
    {header : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled Ab}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n s l h [⟨occ, 0, phase⟩] refusal wcLog)
    (prepare : udpPrepare mem s now = ok (some header, s1)) (selected : s1.chosen = occ.slot)
    (unsent : udpUnsent mem s1 later why = ok s2)
    (run : udpPull mem s2 pulled_ = ok (p, s')) :
    ColdWildcardUnsent mem s1 s2 occ why ∧
    p = .Up (.IpResult (some occ.slot) (.Refused why)) ∧
    ∃ es q tagged, RetainedUdpSyncRel mem c₀ facts₀ n s' (l ++ es) h q tagged ∧
      (s'.send_error = none → RetainedUdpBundleRel mem c₀ facts₀ n s' (l ++ es) h) := by
  obtain ⟨_, _, left, _, _, next⟩ := coldWildcardMany_prepare_unsent_of_run (before := []) (after := [])
    storage rel prepare selected unsent
  exact ⟨left, coldWildcardMany_pull_last_refusal_of_run storage next run⟩

end ColdWildcardManyUnsentReport

#print axioms coldWildcardMany_restrict_refusal
#print axioms coldWildcardMany_pull_last_refusal_of_run
#print axioms coldWildcardMany_unsent_last_pull_of_run

end StackGlue.Poll
