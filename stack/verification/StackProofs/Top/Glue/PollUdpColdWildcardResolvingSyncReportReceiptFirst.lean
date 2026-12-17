import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptState
import StackProofs.Top.Glue.PollUdpColdWildcardResolvingSyncReportReceiptQueued
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncFirst

/-! # The first drain, pull by pull

Each pull of a refusal for a row runs `queue_failed_v6` once. That takes the
first entry off the first row whose lookup had failed, and the next pull answers
for it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section FirstDrain

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

private abbrev uRowsRf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The entry one native scan for a failed lookup took off, from the rows alone. -/
theorem udp_queue_failed_drop {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRf mem))
    {u u' : UdpState} {n : Usize} {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (count : (uRowsRf mem).count u.rows = ok n) (queued : ColdWildcardRowsQueued mem u.rows tracked)
    (waits : ColdWildcardRowsWait mem u.rows tracked lookups)
    (free : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok u') (filled : u'.send_error ≠ none) :
    ∃ d, ColdWildcardFailedDropAt mem u.rows tracked lookups d u'.rows
        (coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked) (lookups.set d.slot .none) ∧
      u'.send_error = some .AddressUnreachable6 ∧ u'.send_error_at = d.slot ∧ d.slot.val < n.val := by
  have first := queue_failed_first mem free run filled
  cases queue_failed_resolution_effect mem _ u' n count run with
  | unchanged => exact (filled free).elim
  | @queued i sock popped inside read failed nonempty refuse =>
    obtain ⟨m, es, met, pay, view, owns⟩ := queued.head read nonempty
    obtain ⟨tx', taken⟩ := refuse_takes_head rows read view refuse
    refine ⟨⟨i, m, coldWildcardOccAt tracked i 0, .IpResult (some i) (.Refused .AddressUnreachable6)⟩,
      ⟨first, ⟨sock, tx', es, met, pay, read, taken.rowAt, failed, view, taken.view, owns⟩, rfl,
        fun occ h => ?_, taken.rowOther, taken.count, rfl, rfl, rfl⟩, rfl, rfl, inside⟩
    have wait := waits i sock read (by dsimp only at h; rw [h]; simp)
    rw [failed] at wait
    exact ColdWildcardLookup.native_failed wait.symm

/-- The first drain, with each drop tied to the pull that made it and the pull
that answers for it. -/
theorem udp_failed_drain_in_order {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsRf mem))
    {now : U64} {u final : UdpState} (drain : UdpSendErrorDrain mem now u final)
    {n : Usize} {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal))
    (count : (uRowsRf mem).count u.rows = ok n) (queued : ColdWildcardRowsQueued mem u.rows tracked)
    (waits : ColdWildcardRowsWait mem u.rows tracked lookups)
    (atRow : u.send_error = none ∨ u.send_error_at ≠ UNFIT) :
    ∃ drops tracked' lookups',
      UdpSendErrorDrainReports mem now u final
        ((coldWildcardOwed u refusal ++ coldWildcardDropReports drops).map Prod.fst) ∧
      ColdWildcardFailedDrops mem u.rows tracked lookups drops final.rows tracked' lookups' ∧
      (u.send_error = none → drops = []) ∧
      ∀ k d, drops[k]? = some d → ColdWildcardFailedRefused mem now u tracked lookups drops k d := by
  induction drain generalizing tracked lookups refusal with
  | @done u free =>
    refine ⟨[], tracked, lookups, ?_, .nil _ _ _, fun _ => rfl, fun _ _ here => by simp at here⟩
    rw [show coldWildcardOwed u refusal = [] by simp [coldWildcardOwed, free]]
    exact .done free
  | @step u mid final why had owed once rest ih =>
    have other := atRow.resolve_left (by rw [owed]; simp)
    obtain ⟨p, pull⟩ := pull_once_to_pull mem once
    change (UdpTakes mem).pull u now = ok (p, mid) at pull
    obtain ⟨⟨why', rfl⟩, failed⟩ := udp_pull_other (by rw [owed]; simp) other pull
    obtain rfl : why' = why := by
      have run := pull
      rw [pull_ip_refusal_effect mem u now owed other] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have := (Library.ok_pair_inj run).1
      simp only [layer.Pulled.Up.injEq, fictionet_interface_datagrams_with_ports.FromUdp.IpResult.injEq,
        fictionet_interface_datagrams.SendResult.Refused.injEq, true_and] at this
      exact this.symm
    have slot : coldWildcardOwed u refusal = [(.IpResult (some u.send_error_at) (.Refused why'), refusal.map Prod.fst)] := by
      simp [coldWildcardOwed, owed, other]
    have midRow := (udp_queue_failed_keeps rows (u := { u with send_error := none }) rfl failed).2
    by_cases free : mid.send_error = none
    · obtain rfl : mid = { u with send_error := none } := by
        cases queue_failed_resolution_effect mem { u with send_error := none } mid n count failed with
        | unchanged => rfl
        | queued => cases free
      obtain ⟨drops, tracked', lookups', reports, gone, none_, _⟩ := ih none count queued waits (.inl rfl)
      obtain rfl := none_ rfl
      refine ⟨[], tracked', lookups', ?_, gone, fun _ => rfl, fun _ _ here => by simp at here⟩
      rw [slot]
      exact .ipRefusal owed other once pull reports
    · obtain ⟨d, one, err, at_, inside⟩ := udp_queue_failed_drop rows (u := { u with send_error := none }) count queued
        waits rfl failed free
      obtain ⟨later, tracked', lookups', reports, gone, _, taken⟩ := ih (d.occ.map (·, .NoRoute))
        (one.count.trans count) (one.queued queued) (one.waits waits) midRow
      have ne : d.slot ≠ UNFIT := by rw [← at_]; exact midRow.resolve_left free
      have midSlot : coldWildcardOwed mid (d.occ.map (·, .NoRoute)) = coldWildcardDropReports [d] := by
        simp only [coldWildcardOwed, err, at_, ne, ↓reduceIte, coldWildcardDropReports, List.map_cons, List.map_nil,
          one.report]
        cases d.occ <;> rfl
      refine ⟨d :: later, tracked', lookups', ?_, .cons one gone, fun h => by (rw [owed] at h; cases h), fun k e here => ?_⟩
      · rw [slot, show coldWildcardDropReports (d :: later) = _ from coldWildcardDropReports_append [d] later, ← midSlot]
        exact .ipRefusal owed other once pull reports
      · cases k with
        | zero =>
          obtain rfl := Option.some.inj here
          rw [midSlot] at reports
          obtain ⟨before, _, read, _, _, _, _, none_, pulls, _, _, _, answer, _⟩ :=
            reports.pulled (k := 0) (report := d.report) rfl
          obtain rfl := List.length_eq_zero_iff.mp none_
          cases pulls
          exact ⟨one.report, ⟨u, why', mid, tracked, lookups, _, _, [], _, .nil u, rfl, owed, other, pull, failed,
            .nil _ _ _, one, err, at_, answer⟩⟩
        | succ k =>
          obtain ⟨report, prior, why, next, before, l₁, after, l₂, answers, last, pulls, number, facts⟩ :=
            taken k e (by simpa using here)
          obtain ⟨a, b, c, f, chain, facts⟩ := facts
          exact ⟨report, prior, why, next, before, l₁, after, l₂, _, last, .cons (by rw [owed]; simp) pull pulls,
            by rw [List.length_cons, number], a, b, c, f, .cons one chain, facts⟩

/-- A native drain gives one list of reports. -/
theorem UdpSendErrorDrainReports.unique {mem : memory.Memory UM U P Rows Addr} {now : U64} {u v v' : UdpState}
    {reports reports' : List Ab} (one : UdpSendErrorDrainReports mem now u v reports)
    (two : UdpSendErrorDrainReports mem now u v' reports') : reports = reports' := by
  induction one generalizing reports' with
  | done free => cases two with
    | done => rfl
    | unfit owed => rw [free] at owed; cases owed
    | ipRefusal owed => rw [free] at owed; cases owed
  | unfit owed at_ _ pulled _ ih => cases two with
    | done free => rw [free] at owed; cases owed
    | unfit _ _ _ pulled' rest =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (pulled.symm.trans pulled')
      rw [ih rest]
    | ipRefusal _ other => exact (other at_).elim
  | ipRefusal owed at_ _ pulled _ ih => cases two with
    | done free => rw [free] at owed; cases owed
    | unfit _ other => exact (at_ other).elim
    | ipRefusal owed' _ _ pulled' rest =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (pulled.symm.trans pulled')
      obtain rfl := Option.some.inj (owed.symm.trans owed')
      rw [ih rest]

/-- The failed heads of a drain are fixed by its reports: each names its row, and
no row loses two. -/
theorem ColdWildcardFailedDrops.unique {mem : memory.Memory UM U P Rows Addr} {rows rows₁ rows₂ : Rows}
    {tracked tracked₁ tracked₂ : List ColdWildcardTracked} {lookups lookups₁ lookups₂ : ColdWildcardLookups}
    {drops drops' : List ColdWildcardManyDrop}
    (one : ColdWildcardFailedDrops mem rows tracked lookups drops rows₁ tracked₁ lookups₁)
    (two : ColdWildcardFailedDrops mem rows tracked lookups drops' rows₂ tracked₂ lookups₂)
    (same_ : drops.map (·.report) = drops'.map (·.report)) : drops = drops' := by
  have len : drops.length = drops'.length := by simpa using congrArg List.length same_
  refine List.ext_getElem len fun k lt lt' => ?_
  have report : drops[k].report = drops'[k].report := by
    have := congrArg (·[k]?) same_
    simpa [lt, lt'] using this
  have member := List.getElem_mem lt
  have member' := List.getElem_mem lt'
  generalize drops[k] = d at report member ⊢
  generalize drops'[k] = d' at report member' ⊢
  have r := (one.reports d member).1
  have r' := (two.reports d' member').1
  have slot : d'.slot = d.slot := by
    rw [r, r'] at report
    simp only [fictionet_interface_datagrams_with_ports.FromUdp.IpResult.injEq, Option.some.injEq] at report
    exact report.1.symm
  have row : ∀ {e : ColdWildcardManyDrop} {l : List ColdWildcardManyDrop} {i : Usize}, e ∈ l → e.slot = i →
      e ∈ coldWildcardDropsAt l i := fun h s => List.mem_filter.mpr ⟨h, by simp [s]⟩
  have here := row member rfl
  have there := row member' slot
  have occs := one.occs d.slot
  have occs' := two.occs d.slot
  rcases one.row_drops d.slot with ⟨none_, _⟩ | ⟨e, sock, _, es, met, pay, at_, _, read, _, _, view, _⟩
  · rw [none_] at here; cases here
  rcases two.row_drops d.slot with ⟨none_, _⟩ | ⟨e', sock', _, es', met', pay', at', _, read', _, _, view', _⟩
  · rw [none_] at there; cases there
  rw [at_] at here; rw [at'] at there
  obtain rfl := List.mem_singleton.mp here
  obtain rfl := List.mem_singleton.mp there
  obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans read'))
  have entry := (List.cons.inj (coldWildcard_view_unique view view').1).1
  have owner : d.occ = d'.occ := by
    unfold coldWildcardGone at occs occs'
    rw [at_] at occs; rw [at'] at occs'
    exact (List.cons.inj (occs.trans occs'.symm)).1
  cases d; cases d'
  simp_all

end FirstDrain

#print axioms udp_queue_failed_drop
#print axioms udp_failed_drain_in_order
#print axioms ColdWildcardFailedDrops.unique

end StackGlue.Poll
