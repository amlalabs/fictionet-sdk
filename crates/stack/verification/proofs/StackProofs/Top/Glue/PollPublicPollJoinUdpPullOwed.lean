import StackProofs.Top.Glue.PollPublicPollJoinUdpFailed

/-! # UDP's `pull` while a report is owed

The report the slot holds is handed up, and that number ends. The same call may take one
more datagram whose lookup had failed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- What the log gains when the owed report is handed up as a record. -/
def publicSourceRecordLog (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) (report : Ab) : PublicUdpLog :=
  match refusal with
  | none => publicLayerLog [.up (.record report)]
  | some (occ, _) => publicSourceHandedLog (some occ) why report

theorem publicSourceRecordLog_reads
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) (report : Ab) :
    (publicSourceRecordLog refusal why report).model =
        (publicSourceRecordItems refusal report).map PublicUdpHistoryItem.layerEvent ∧
      (publicSourceRecordLog refusal why report).sends = [] := by
  rcases refusal with _ | ⟨_ | _, _⟩ <;> exact ⟨rfl, rfl⟩

/-- It passed the report, whoever owned it. -/
theorem PublicUdpCrossing.recorded {old : List PublicUdpSend} {log : PublicUdpLog} {h : List PublicUdpHistoryItem}
    (before : PublicUdpCrossing old log h)
    (refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))
    (why : fictionet_interface_datagrams.SendRefusal) (row : Usize)
    (owner : ∀ r, refusal = some r → row = r.1.slot) :
    PublicUdpCrossing old (log ++ publicSourceRecordLog refusal why (.IpResult (some row) (.Refused why)))
      (h ++ [.up (.record (.IpResult (some row) (.Refused why)))]) := by
  rcases refusal with _ | ⟨occ, reason⟩
  · exact before.layer [.up (.record (.IpResult (some row) (.Refused why)))] (by simp [PublicUdpHistoryItem.layerEvent])
  · obtain rfl : row = occ.slot := owner _ rfl
    cases occ with
    | wildcard o => exact before.passedUp (event := .wildcard (.drainUnsentRefusal o why _)) rfl rfl
    | named o => exact before.passedUp (event := .named (.report o why)) rfl rfl
    | bootstrap o => exact before.passedUp (event := .bootstrap (.report o why)) rfl rfl

variable {p : PublicProfile} {m : PublicModel p}

/-- The number whose report the slot held has ended, and the slot is empty. -/
theorem PublicUdpAt.reported {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem}
    {next : PublicSourceHistory} {log : PublicUdpLog} {accepted : List PublicUdpOrdinalEntry}
    {ends : List (Nat × UdpOutcome)} {owing : Option Nat} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (at_ : PublicUdpAt m u h next log accepted ends owing q tagged) {why : fictionet_interface_datagrams.SendRefusal}
    (owed : u.send_error = some why) (owner : ∀ r, next.refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) :
    ∃ id entry accepted', accepted[id]? = some entry ∧ u.send_error_at = entry.accepted.slot ∧ UdpReportOwed accepted owing id ∧
      PublicUdpOrdinalAlignment accepted' { next with refusal := none } tagged ∧
      UdpLedger accepted' (m.ended ++ (ends ++ [(id, .reported why)])) none ∧
      UdpLedgerKept accepted accepted' := by
  have slot := at_.owing.slot
  rw [owed] at slot
  cases refusal : next.refusal with
  | some r =>
    obtain ⟨occ, reason⟩ := r
    obtain ⟨rfl, row⟩ := owner _ refusal
    rw [refusal] at slot
    obtain ⟨id, entry, accepted', read, owes, aligned, ledger, kept⟩ := at_.aligned.report_up (after := { next with
        refusal := none })
      at_.ledger (Option.not_isSome_iff_eq_none.mp (by rw [slot]; simp)) refusal rfl rfl rfl
    have sends := at_.ledger.reports entry (List.mem_iff_getElem?.mpr ⟨id, read⟩) _ owes
    refine ⟨id, entry, accepted', read, row.trans ?_, .inr ⟨entry, read, by rw [owes]; rfl⟩, aligned, ?_, kept⟩
    · exact PublicSourceOccurrence.Sends.slot sends
    · rw [← List.append_assoc]; exact ledger
  | none =>
    rw [refusal] at slot
    obtain ⟨id, holds⟩ := Option.isSome_iff_exists.mp slot
    obtain ⟨fresh, entry, read, queued, free⟩ := at_.ledger.owed id holds
    have same_ : ({ entry with queued := none, reportOwed := none } : PublicUdpOrdinalEntry) = entry := by
      obtain ⟨_, _, _, _⟩ := entry; cases queued; cases free; rfl
    have moved := at_.ledger.move read fresh (.ended owing (.inr holds) (.reported why) trivial)
    rw [same_, list_set_same read] at moved
    obtain ⟨_, read', row⟩ := at_.owing.row id holds
    obtain rfl := Option.some.inj (read.symm.trans read')
    exact ⟨id, entry, accepted, read, row, .inl holds, at_.aligned.of_same rfl refusal.symm rfl,
      by rw [← List.append_assoc]; exact moved, UdpLedgerKept.refl _⟩

theorem PublicUdpOn.pull_owed {u u' : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} {now : U64}
    {why : fictionet_interface_datagrams.SendRefusal} {a : layer.Pulled Ab} (on : PublicUdpOn m u h)
    (owed : u.send_error = some why)
    (run : udpPull p.udp.fictionet_layer_udpmemoryMemoryInst u now = ok (a, u')) :
    PublicUdpOn m u' (h ++ pulled a) := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  obtain ⟨rfl, owner, lost, q', tagged', scan, state⟩ := at_.state.pull_owed p.storage.udpLayer owed run
  obtain ⟨id, entry, accepted₁, atId, row, mine, aligned₁, ledger₁, kept₁⟩ := at_.reported owed owner
  let report : Ab := .IpResult (some u.send_error_at) (.Refused why)
  let added : PublicUdpLog := publicSourceRecordLog next.refusal why report ++ lost.log
  let after := next.next (publicSourceRecordEvents next.refusal why ++ lost.events) added
    (lost.entries next.entries) (lost.refusal none)
  obtain ⟨readModel, readSends⟩ := publicSourceRecordLog_reads next.refusal why report
  have addedSends : added.sends = [] := by
    rw [PublicUdpLog.sends_append, readSends, lost.log_quiet.2]; rfl
  have addedModel : added.model = (publicSourceRecordItems next.refusal report).map PublicUdpHistoryItem.layerEvent := by
    rw [PublicUdpLog.model_append, readModel, lost.log_quiet.1, List.append_nil]
  have sends : after.log.sends = next.log.sends := by
    change PublicUdpLog.sends (next.log ++ added) = _
    rw [PublicUdpLog.sends_append, addedSends, List.append_nil]
  have crosses {old l crossed} (before : PublicUdpCrossing old l crossed) :
      PublicUdpCrossing old (l ++ added) (crossed ++ [.up (.record report)]) := by
    have passed := (before.recorded next.refusal why u.send_error_at fun r is => (owner r is).2).lost lost
    rwa [List.append_assoc] at passed
  have free (some_ : owing.isSome) : next.refusal = none := by
    have slot := at_.owing.slot
    rw [some_, owed] at slot
    simpa using slot.symm
  have told₁ := at_.told.reported (u' := { u with send_error := none }) (owing' := none) owed crosses (by simp)
    (aligned₁.sends.trans at_.aligned.sends.symm) rfl fun _ other => other.unique at_.aligned.owed free mine
  rw [List.append_assoc] at told₁
  obtain ⟨accepted', owing', aligned, ledger, owes, told, kept₂⟩ := ledger₁.scanned (u := { u with send_error := none })
    (after := after) ⟨rfl, fun _ no => nomatch no⟩ told₁ aligned₁ at_.state.body.ordered (fun _ => rfl) scan rfl rfl sends
  exact ⟨after, log ++ added, accepted', ends ++ [(id, .reported why)], owing', q', tagged', {
    run := at_.run.more rfl
    logged := by change next.log ++ added = _; rw [at_.logged, List.append_assoc]
    quiet := by rw [PublicUdpLog.sends_append, at_.quiet, addedSends]; rfl
    crossing := crosses at_.crossing
    ledger
    owing := owes
    told := by change UdpTooLongTold _ _ (next.log ++ added) _ _; exact told
    read := by
      refine (at_.read.append (more := [(id, .reported why)]) (added := [.up (.record report)])
        (.cons ⟨entry, atId, ?_⟩ .nil)).kept (more := []) (by
          rw [aligned.sends, sends, at_.aligned.sends, List.append_nil])
      have shown := UdpOutcome.Shown.reported (send := entry.accepted) why
      rwa [← row] at shown
    lookups := by
      change PublicSourceLookupsLogged _ (PublicUdpLog.lookups (next.log ++ added))
      rw [PublicUdpLog.lookups_append]; exact (at_.lookups.lost lost).more _
    state := by
      change PublicSourceState _ _ _ _ _ (next.ordinary ++ _) (PublicUdpLog.model (next.log ++ added)) _ _ _ _
      rw [PublicUdpLog.model_append, addedModel, ← List.append_assoc]; exact state
    aligned
    ledgerKept := (at_.ledgerKept.trans kept₁).trans kept₂
    noUdpCall := by
      rw [PublicUdpLog.model_append, addedModel]
      refine List.forall_mem_append.mpr ⟨at_.noUdpCall, fun item hi => ?_⟩
      cases h : next.refusal with
      | none => rw [h] at hi; obtain rfl := List.mem_singleton.mp hi; exact udpRecord_not_user _
      | some _ => rw [h] at hi; cases hi }⟩

#print axioms PublicUdpAt.reported
#print axioms PublicUdpOn.pull_owed

end StackGlue.Poll
