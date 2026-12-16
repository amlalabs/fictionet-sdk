import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedOrigin
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullOwedRefill
import StackProofs.Lemmas.StackStorageSliceVec

/-! # `Udp.pull` with any number of queued cold wildcards and a SEND error owed

`coldWildcardMany_pull_send_error_of_run` reads the report handed up, where it
came from, and the returned state off the native call. With nothing tracked the
result is the ordinary relation (`coldWildcardMany_pull_send_error_untracked`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec
open scoped UdpLayerRfc

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyPullOwed

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The pull at one state of the table. `slotSound` is not asked for: a lookup may
have failed while the slot was taken, and its packet may still be queued. -/
theorem ColdWildcardManyBody.pull_send_error
    {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {why : Nr} {now : U64} {p : layer.Pulled Ab} (wcLog : List ColdWildcardEvent)
    (ran : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (atRow : u.send_error_at ≠ UNFIT)
    (b : ColdWildcardManyBody mem (cfgWithLive c₀ q.live) u q.res (ups (projectUdpHistory h)) n
      tagged tracked refusal)
    (owed : u.send_error = some why)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
    (∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) ∧
    ∃ l₁ h₁ q₁ wcLog₁,
      ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p refusal l₁ h₁ q₁ wcLog₁ ∧
      ColdWildcardOwedRefill mem c₀ facts₀ n u u' l₁ h₁ q₁ tagged tracked wcLog₁ := by
  have phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld := fun t ht => by
    have old := b.queuedPhase t ht
    unfold ColdWildcardTracked.QueuedPhase at old
    cases hP : t.phase with
    | unchecked => exact .inl rfl
    | syncedHeld => exact .inr rfl
    | prepared _ => rw [hP] at old; rw [owed] at old; cases old.2.2.1
    | pendingUnsentRefusal _ => rw [hP] at old; exact old.elim
  rw [pull_ip_refusal_effect mem u now owed atRow] at run
  obtain ⟨_, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  refine ⟨rfl, phases, ?_⟩
  cases refusal with
  | some w =>
    obtain ⟨occ, why'⟩ := w
    obtain ⟨err, slot, noErrors, inside, _⟩ := b.report
    obtain rfl := Option.some.inj (err.symm.trans owed)
    have cleared := b.with_report_taken phases q.res.udp.host.sent
    rw [← noErrors] at cleared
    exact ⟨_, _, _, _, .wildcard occ slot inside noErrors,
      cleared.owed_refill rows _ phases ran kept failed⟩
  | none =>
    have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
      have := b.report; rw [ColdWildcardManyReport, owed] at this; exact this
    have sentPos : 0 < q.res.udp.host.sent := by
      have := b.sentBound; rw [errors, List.length_singleton] at this; omega
    let report : Ab := .IpResult (some u.send_error_at) (.Refused why)
    have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
        (.deliverError (ipSendRefusalOf why)) (coldWildcardDelivered q).res.udp :=
      Udp.Host.runStep_deliverError_iff.mpr
        { held := ⟨[], [], errors, rfl⟩, step := ⟨sentPos, rfl, rfl⟩, sending := rfl,
          ephemeral_binds := rfl }
    have ran₁ : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
        (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)]) (coldWildcardDelivered q) :=
      Rfc.Runs.snoc ran ⟨rfl, b.agrees, b.agrees, trivial, delivered, rfl⟩
    have reads : udpPullReading.up (.record report)
        (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
    have kept₁ : Kept (retainedUdpForm facts₀ c₀) udpPullReading
        (l ++ [coldWildcardDeliverEvent (ipSendRefusalOf why)]) (h ++ pulled (.Up report)) :=
      kept_append_retained_events kept ⟨_, ran₁⟩ rfl rfl (.cons reads .nil) .nil
    have handles : ∀ i, handlePort (ups (projectUdpHistory (h ++ pulled (.Up report)))) i =
        handlePort (ups (projectUdpHistory h)) i := fun i => by
      have : ups (projectUdpHistory (h ++ pulled (.Up report))) =
          ups (projectUdpHistory h) ++ [.record report] := by
        simp only [projectUdpHistory_append, ups_append]; rfl
      rw [this, handlePort_append]
    exact ⟨_, _, _, _, .ordinary errors (coldWildcardOwedOrigin_of_run ran (by rw [errors]; simp)),
      ((b.with_report_taken phases _).with_ups handles).owed_refill rows _ phases ran₁ kept₁ failed⟩

/-- The result of an actual `Udp.pull` with a SEND error owed, with any number
of wildcards queued. -/
theorem coldWildcardMany_pull_send_error_of_run
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h tracked refusal wcLog)
    (owed : u.send_error = some why)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
    u.send_error_at ≠ UNFIT ∧
    (∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld) ∧
    ∃ q tagged l₁ h₁ q₁ wcLog₁,
      ColdWildcardManyTableState mem c₀ facts₀ n u l h q tagged tracked refusal wcLog ∧
      ColdWildcardOwedTaken c₀ facts₀ n u l h q wcLog why p refusal l₁ h₁ q₁ wcLog₁ ∧
      ColdWildcardOwedRefill mem c₀ facts₀ n u u' l₁ h₁ q₁ tagged tracked wcLog₁ := by
  obtain ⟨q, tagged, st⟩ := rel
  have atRow : u.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [owed]; simp)
  obtain ⟨answer, phases, l₁, h₁, q₁, wcLog₁, taken, refill⟩ :=
    st.body.pull_send_error (udpRowsOkOfLawful storage.rows) wcLog st.run st.kept atRow owed run
  exact ⟨answer, atRow, phases, q, tagged, l₁, h₁, q₁, wcLog₁, st, taken, refill⟩

/-- Nothing queued is a wildcard: the ordinary relation after the pull. The
report it hands up may still be one a wildcard left, and then the history stays. -/
theorem coldWildcardMany_pull_send_error_untracked
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {wcLog : List ColdWildcardEvent} {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (rel : ColdWildcardManyRel mem c₀ facts₀ n u l h [] refusal wcLog)
    (owed : u.send_error = some why)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧
    ∃ es, (es = [] ∨ es = [coldWildcardRefillEvent]) ∧
      RetainedUdpBundleRel mem c₀ facts₀ n u'
        (l ++ (if refusal.isSome then [] else [coldWildcardDeliverEvent (ipSendRefusalOf why)]) ++ es)
        (h ++ if refusal.isSome then [] else pulled p) := by
  obtain ⟨answer, _, _, q, tagged, l₁, h₁, q₁, wcLog₁, _, taken, refill⟩ :=
    coldWildcardMany_pull_send_error_of_run storage rel owed run
  refine ⟨answer, ?_⟩
  have ends : l₁ = l ++ (if refusal.isSome then [] else [coldWildcardDeliverEvent (ipSendRefusalOf why)]) ∧
      h₁ = h ++ if refusal.isSome then [] else pulled p := by cases taken <;> simp
  rw [← ends.1, ← ends.2]
  cases refill with
  | empty _ _ state =>
    exact ⟨[], .inl rfl, by rw [List.append_nil]; exact coldWildcardMany_nil_iff.mp ⟨_, _, state⟩⟩
  | lookupFailed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state =>
    exact ⟨_, .inr rfl, coldWildcardMany_nil_iff.mp ⟨_, _, state⟩⟩

end ColdWildcardManyPullOwed

#print axioms ColdWildcardManyBody.pull_send_error
#print axioms coldWildcardMany_pull_send_error_of_run
#print axioms coldWildcardMany_pull_send_error_untracked

end StackGlue.Poll
