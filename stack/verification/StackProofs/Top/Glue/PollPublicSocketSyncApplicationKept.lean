import StackProofs.Top.Glue.PollPublicSocketSyncApplicationState
import StackProofs.Top.Glue.PollUdpColdWildcardManySyncLog

/-! # What a public `sync_sockets` pulled, and what it left queued and waiting -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- An entry of a queue that went is in the drop list at its own place. -/
private theorem drop_at {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked} {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked') {i : Usize} {pos : Nat}
    {occ : ColdWildcardOccurrence} (at_ : coldWildcardOccAt tracked i pos = some occ)
    (lt : pos < coldWildcardGone drops i) :
    (.Sent (.Refused .DoesNotFit), some occ) ∈ coldWildcardDropReports drops := by
  have lt : pos < (coldWildcardDropsAt drops i).length := lt
  have own : ((coldWildcardDropsAt drops i)[pos]).occ = some occ := by
    have occs := congrArg (·[pos]?) (gone.occs i)
    simpa [lt, at_] using occs
  have member := List.mem_of_mem_filter (List.getElem_mem lt)
  have report := (gone.wildcard_unfit member (by rw [own]; simp)).2
  exact List.mem_map.mpr ⟨_, member, by rw [own, report]⟩

private theorem drops_none {mem : memory.Memory UM U P Rows Addr} {z4 z6 : Usize} {rows rows' : Rows}
    {tracked tracked' : List ColdWildcardTracked}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked [] rows' tracked') : rows' = rows := by
  generalize none_ : ([] : List ColdWildcardManyDrop) = drops at gone
  cases gone with
  | nil => rfl
  | cons _ _ => cases none_

/-- A wildcard that no drop reached is queued after the check, nearer the front. -/
private theorem synced_at {live : UdpLiveCfg} {drops : List ColdWildcardManyDrop}
    {tracked : List ColdWildcardTracked} {t : ColdWildcardTracked} (ht : t ∈ tracked)
    (kept : ¬ t.pos < coldWildcardGone drops t.occ.slot) :
    ∃ t' ∈ coldWildcardSynced live drops tracked, t'.occ = t.occ ∧
      t'.pos = t.pos - coldWildcardGone drops t.occ.slot :=
  ⟨_, List.mem_map.mpr ⟨{ t with pos := t.pos - coldWildcardGone drops t.occ.slot },
    mem_coldWildcardAfterDrops.mpr (by simpa [Nat.sub_add_cancel (Nat.le_of_not_lt kept)] using ht), rfl⟩, rfl, rfl⟩

/-- The SEND error slot. The fast branch pulls nothing: an owed refusal stays
owed, and a failed head stays queued. After the slow branch nothing is owed, no
queued head has a failed lookup, and an owed refusal was the first report. -/
theorem PublicSyncResolving.slot {before after : State} {history final : ColdWildcardResolvingHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final reports)
    (at_ : final.At udp c₀ facts₀ n after.sockets) :
    (PublicSyncBranch tcp udp before after false ∧ reports = [] ∧ final = history) ∨
    (PublicSyncBranch tcp udp before after true ∧ after.sockets.udp.udp.send_error = none ∧
      final.base.refusal = none ∧
      NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst after.sockets.udp.udp.rows n.val ∧
      coldWildcardOwed before.sockets.udp.udp history.base.refusal <+: reports ∧
      (before.sockets.udp.udp.send_error = none → ∀ r ∈ reports, r.1 = .Sent (.Refused .DoesNotFit))) := by
  cases done with
  | fast branch => exact .inl ⟨branch, rfl, rfl⟩
  | @slow pre post _ _ _ branch udpDone synced unowed =>
    have free : after.sockets.udp.udp.send_error = none := by rw [udpDone.host]
    obtain ⟨_, _, _, _, st⟩ := at_
    refine .inr ⟨branch, free, rfl, (st.no_failed free).2, List.prefix_append _ _, fun owed r hr => ?_⟩
    rw [unowed owed, List.nil_append] at hr
    have empty : coldWildcardOwed before.sockets.udp.udp history.base.refusal = [] := by
      unfold coldWildcardOwed; rw [owed]
    rw [empty, List.nil_append] at hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    exact synced.postUnfit d hd

theorem PublicSyncOrdinary.slot {before after : State} {history final : ColdWildcardEgressHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (done : PublicSyncOrdinary tcp udp c₀ facts₀ n history before after final reports)
    (initial : history.At udp c₀ facts₀ n before.sockets)
    (at_ : final.At udp c₀ facts₀ n after.sockets) :
    (PublicSyncBranch tcp udp before after false ∧ reports = [] ∧ final = history) ∨
    (PublicSyncBranch tcp udp before after true ∧ after.sockets.udp.udp.send_error = none ∧
      final.refusal = none ∧
      NoFailedLookupBelow udp.fictionet_layer_udpmemoryMemoryInst after.sockets.udp.udp.rows n.val ∧
      coldWildcardOwed before.sockets.udp.udp history.refusal <+: reports ∧
      (before.sockets.udp.udp.send_error = none → ∀ r ∈ reports, r.1 = .Sent (.Refused .DoesNotFit))) := by
  cases done with
  | fast branch => exact .inl ⟨branch, rfl, rfl⟩
  | @slow pre post _ _ _ branch udpDone synced unowed failed _ =>
    have free : after.sockets.udp.udp.send_error = none := by rw [udpDone.host]
    obtain ⟨_, _, _, _, st⟩ := (coldWildcardResolving_at_none_iff (log := [])).mpr at_
    refine .inr ⟨branch, free, rfl, (st.no_failed free).2, List.prefix_append _ _, fun owed r hr => ?_⟩
    have empty : coldWildcardOwed before.sockets.udp.udp history.refusal = [] := by
      unfold coldWildcardOwed; rw [owed]
    rw [unowed owed, List.nil_append, empty, List.nil_append] at hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    obtain ⟨_, _, _, _, st₀⟩ := (coldWildcardResolving_at_none_iff (log := [])).mpr initial
    obtain ⟨_, _, _, _, _, _, _, _, _, first, second⟩ := synced.stages
    obtain rfl := unowed owed
    rw [drops_none first] at second
    exact second.all_unfit (udpRowsOkOfLawful storage.rows) st₀.body.count (st₀.no_failed owed).2 d hd

/-- Every wildcard queued before the call was reported, or is the same send on
the same row, nearer the front by `gone`. That is one number for each row, so the
sends left on a row keep their order. -/
theorem PublicSyncResolving.queued {before after : State} {history final : ColdWildcardResolvingHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final reports)
    (initial : history.At udp c₀ facts₀ n before.sockets) :
    ∃ gone : Usize → Nat, ∀ t ∈ history.base.tracked,
      if t.pos < gone t.occ.slot then
        (.IpResult (some t.occ.slot) (.Refused .AddressUnreachable6), some t.occ) ∈ reports ∨
          (.Sent (.Refused .DoesNotFit), some t.occ) ∈ reports
      else ∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = t.pos - gone t.occ.slot := by
  cases done with
  | fast _ => exact ⟨fun _ => 0, fun t ht => by simpa using ⟨t, ht, rfl, rfl⟩⟩
  | @slow pre post _ _ _ _ _ synced _ =>
    refine ⟨coldWildcardGone (pre ++ post), fun t ht => ?_⟩
    split
    · rename_i lt
      have member : ∀ {d : ColdWildcardManyDrop} {l : List ColdWildcardManyDrop} {i : Usize} {k : Nat},
          (coldWildcardDropsAt l i)[k]? = some d → d ∈ l := fun h =>
        List.mem_of_mem_filter (List.mem_of_getElem? h)
      rcases synced.accounted initial ht with
        ⟨_, d, _, _, one, own, report, _⟩ | ⟨d, _, _, here, own, report, _⟩ | ⟨pos, split_, _⟩
      · exact .inl (List.mem_append_right _ (List.mem_map.mpr
          ⟨d, List.mem_append_left _ (member (k := 0) (by rw [one]; rfl)), by rw [own, report]⟩))
      · exact .inr (List.mem_append_right _ (List.mem_map.mpr
          ⟨d, List.mem_append_right _ (member here), by rw [own, report]⟩))
      · omega
    · rename_i kept
      exact synced_at ht kept

theorem PublicSyncOrdinary.queued {before after : State} {history final : ColdWildcardEgressHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncOrdinary tcp udp c₀ facts₀ n history before after final reports) :
    ∃ gone : Usize → Nat, ∀ t ∈ history.tracked,
      if t.pos < gone t.occ.slot then (.Sent (.Refused .DoesNotFit), some t.occ) ∈ reports
      else ∃ t' ∈ final.tracked, t'.occ = t.occ ∧ t'.pos = t.pos - gone t.occ.slot := by
  cases done with
  | fast _ => exact ⟨fun _ => 0, fun t ht => by simpa using ⟨t, ht, rfl, rfl⟩⟩
  | @slow pre post _ _ _ _ _ synced _ _ ordered =>
    obtain ⟨_, _, _, _, _, _, _, _, _, first, second⟩ := synced.stages
    have settledOcc : ∀ i k, coldWildcardOccAt (history.tracked.map (·.settled)) i k =
        coldWildcardOccAt history.tracked i k := fun i k => by
      unfold coldWildcardOccAt; rw [List.find?_map, Option.map_map]; rfl
    refine ⟨coldWildcardGone (pre ++ post), fun t ht => ?_⟩
    split
    · rename_i lt
      have at_ := coldWildcardOccAt_of_mem ordered ht
      rw [← settledOcc] at at_
      refine List.mem_append_right _ ?_
      unfold coldWildcardDropReports
      rw [List.map_append]
      by_cases early : t.pos < coldWildcardGone pre t.occ.slot
      · exact List.mem_append_left _ (drop_at first at_ early)
      · refine List.mem_append_right _ (drop_at (i := t.occ.slot) (pos := t.pos - coldWildcardGone pre t.occ.slot) second ?_ ?_)
        · rw [first.tracked_eq, coldWildcardOccAt_afterDrops]
          exact (congrArg (coldWildcardOccAt _ _) (Nat.add_sub_cancel' (Nat.le_of_not_lt early))).trans at_
        · rw [coldWildcardGone_append] at lt; omega
    · rename_i kept
      exact synced_at (t := t.settled) (List.mem_map_of_mem ht) kept

/-- A row that waits for a lookup still waits for it, with the same token in the
native row, unless the wildcard that waits was reported as not fitting. -/
theorem PublicSyncResolving.waiting {before after : State} {history final : ColdWildcardResolvingHistory}
    {reports : List (Ab × Option ColdWildcardOccurrence)}
    (done : PublicSyncResolving tcp udp c₀ facts₀ n history before after final reports)
    (initial : history.At udp c₀ facts₀ n before.sockets) {i : Usize} {hop : U64}
    (waits : history.lookups i = .resolving hop) :
    ∃ t ∈ history.base.tracked, t.occ.slot = i ∧ t.pos = 0 ∧
      ((final.lookups i = .resolving hop ∧ (∃ t' ∈ final.base.tracked, t'.occ = t.occ ∧ t'.pos = 0) ∧
          ∃ sock, udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
            after.sockets.udp.udp.rows i = ok (some sock) ∧ sock.wait_v6 = .Resolving hop) ∨
        (final.lookups i = .none ∧ (.Sent (.Refused .DoesNotFit), some t.occ) ∈ reports)) := by
  obtain ⟨_, _, _, _, st⟩ := id initial
  obtain ⟨t, ht, slot, pos, _⟩ := st.body.lookupHead i (by rw [waits]; simp)
  subst slot
  obtain ⟨inside, sock, read⟩ := st.body.present t ht
  have head : coldWildcardAt history.base.tracked t.occ.slot 0 = true :=
    List.any_eq_true.mpr ⟨t, ht, by simp [pos]⟩
  refine ⟨t, ht, rfl, pos, ?_⟩
  obtain ⟨es, met, pay, queue⟩ := (st.body.fifo _ sock inside read).tx
  have nativeWait : sock.wait_v6 = .Resolving hop := by
    have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
      have len := queue.view.len
      rw [empty] at len
      obtain ⟨_, _, entry, _⟩ := queue.wildcards t ht rfl
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp entry
      exact absurd (len ▸ lt) (Nat.not_lt_zero _)
    have here := st.body.heads _ sock inside read nonempty
    rw [head, ite_eq_left rfl, waits] at here
    exact here
  cases done with
  | fast branch =>
    cases branch with
    | fast _ _ unchanged =>
      exact .inl ⟨waits, ⟨t, ht, rfl, pos⟩, sock, by rw [unchanged]; exact read, nativeWait⟩
  | @slow pre post _ _ _ _ _ synced _ =>
    rcases synced.accounted initial ht with
      ⟨_, _, _, lost, _⟩ | ⟨d, k, at_, here, own, report, _⟩ | ⟨pos', split_, left, _, kept⟩
    · rw [waits] at lost; cases lost
    · have member : d ∈ post := List.mem_of_mem_filter (List.mem_of_getElem? here)
      have some_ : coldWildcardGone (pre ++ post) t.occ.slot ≠ 0 := fun none_ => by
        rw [coldWildcardGone_append] at none_
        have lt := (List.getElem?_eq_some_iff.mp here).1
        have : coldWildcardGone post t.occ.slot = 0 := by omega
        unfold coldWildcardGone at this; omega
      refine .inr ⟨by change history.lookups.left _ _ = _; unfold ColdWildcardLookups.left; exact ite_eq_right some_,
        List.mem_append_right _ (List.mem_map.mpr ⟨d, List.mem_append_right _ member, by rw [own, report]⟩)⟩
    · have none_ : coldWildcardGone (pre ++ post) t.occ.slot = 0 := by omega
      obtain ⟨sock', _, _, _, read', _⟩ := synced.table.row _ sock es met pay read queue.view
      refine .inl ⟨(kept pos).trans waits, ⟨_, left, rfl, by change pos' = 0; omega⟩, sock', read', ?_⟩
      rw [synced.waits _ sock sock' read read', ite_eq_left none_, nativeWait]

#print axioms PublicSyncResolving.slot
#print axioms PublicSyncOrdinary.slot
#print axioms PublicSyncResolving.queued
#print axioms PublicSyncOrdinary.queued
#print axioms PublicSyncResolving.waiting

end StackGlue.Poll
