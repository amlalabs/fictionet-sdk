import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncDrops
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady

/-! # The first drain of `sync_sockets_slow` while cold wildcards wait

Each pull hands up the report owed, and the first row whose lookup had failed
fills the slot again. The drain ends with the slot empty and no failed lookup. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFd (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The entry one native scan for a failed lookup took off. -/
theorem ColdWildcardManyResolvingBody.failed_drop {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsFd mem)) {c : Cfg} {u u' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    (b : ColdWildcardManyResolvingBody mem c u q ups n tagged tracked lookups none)
    (free : u.send_error = none) (run : Udp.queue_failed_v6 mem u = ok u') (filled : u'.send_error ≠ none) :
    ∃ d, ColdWildcardFailedDropAt mem u.rows tracked lookups d u'.rows
        (coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked) (lookups.set d.slot .none) ∧
      d.slot.val < n.val ∧ u' = { u with
        rows := u'.rows, send_error := some .AddressUnreachable6, send_error_at := d.slot } := by
  have first := queue_failed_first mem free run filled
  cases queue_failed_resolution_effect mem _ u' n b.count run with
  | unchanged => exact (filled free).elim
  | @queued i sock popped inside read failed nonempty refuse =>
    obtain ⟨es, met, pay, queue⟩ := (b.fifo i sock inside read).tx
    cases es with
    | nil => exact (nonempty (UScalar.eq_of_val_eq (by simpa using queue.view.len))).elim
    | cons m es =>
      obtain ⟨tx', taken⟩ := refuse_takes_head rows read queue.view refuse
      refine ⟨⟨i, m, coldWildcardOccAt tracked i 0, .IpResult (some i) (.Refused .AddressUnreachable6)⟩,
        ⟨first, ⟨sock, tx', es, met, pay, read, taken.rowAt, failed, queue.view, taken.view,
          fun occ h => queue.head_match occ h⟩, rfl, fun occ h => ?_, taken.rowOther, taken.count, rfl, rfl, rfl⟩,
        inside, by conv_lhs => rw [taken.frame]⟩
      have top : coldWildcardAt tracked i 0 = true := by
        rw [coldWildcardAt_eq_isSome]; dsimp only at h; rw [h]; rfl
      have head := b.heads i sock inside read nonempty
      rw [ite_eq_left top, failed] at head
      exact ColdWildcardLookup.native_failed head.symm

/-- With no report owed, no row's lookup has failed. -/
theorem ColdWildcardManyResolvingState.no_failed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (free : u.send_error = none) : refusal = none ∧ NoFailedLookupBelow mem u.rows n.val := by
  have noRefusal : refusal = none := by
    cases refusal with
    | none => rfl
    | some r => have := st.body.report.1; rw [free] at this; cases this
  subst noRefusal
  refine ⟨rfl, fun i sock inside read nonempty failed => ?_⟩
  have head := st.body.heads i sock inside read nonempty
  split at head
  · rw [failed] at head
    obtain ⟨hop, lost⟩ := ColdWildcardLookup.native_failed head.symm
    exact st.lookupSound free i hop lost
  · obtain ⟨packet, first, status⟩ := head
    rw [failed] at status
    obtain ⟨token, debt⟩ := status.failed_token
    have errors : q.res.udp.errors = [] := by
      have := st.body.report; rw [ColdWildcardManyReport, free] at this; exact this
    have member : packet ∈ q.res.pending := by
      rw [← st.body.queueMap]
      obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? (Option.mem_def.mpr first))
      split at eq
      · obtain rfl := Option.some.inj eq; exact List.mem_map_of_mem he
      · cases eq
    have sound := st.slotSound free errors packet member
    rw [debt] at sound; cases sound

/-- One native pull of the report owed. -/
theorem ColdWildcardManyResolvingState.pull_report_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (rows : RowsOk (uRowsFd mem))
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {why : Nr} {now : U64} {p : layer.Pulled Ab}
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (owed : u.send_error = some why) (run : (udpLayerTakes mem).pull u now = ok (p, u')) :
    ∃ es q' tagged' tracked' lookups' refusal' drops,
      p = .Up (.IpResult (some u.send_error_at) (.Refused why)) ∧ u.send_error_at ≠ UNFIT ∧
      coldWildcardOwed u refusal = [(.IpResult (some u.send_error_at) (.Refused why), refusal.map Prod.fst)] ∧
      coldWildcardOwed u' refusal' = coldWildcardDropReports drops ∧
      ColdWildcardFailedDrops mem u.rows tracked lookups drops u'.rows tracked' lookups' ∧
      u' = { u with rows := u'.rows, send_error := u'.send_error, send_error_at := u'.send_error_at } ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n u' (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u refusal)))
        q' tagged' tracked' lookups' refusal' ∧
      q'.live = q.live ∧ (refusal.isSome → (∀ d ∈ drops, d.occ.isSome) → es = []) := by
  have atRow : u.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [owed]; simp)
  let report : Ab := .IpResult (some u.send_error_at) (.Refused why)
  have hOwed : coldWildcardOwed u refusal = [(report, refusal.map Prod.fst)] := by
    simp [coldWildcardOwed, owed, atRow, report]
  obtain ⟨ready, cleared, stP⟩ := st.ready rows
  have b := stP.body
  have emptied : UdpLookupsCleared mem lookups { u with send_error := none } { ready with send_error := none } :=
    ⟨by conv_lhs => rw [cleared.frame], cleared.count, cleared.row, cleared.waits⟩
  change (udpLayerTakes mem).pull u now = _ at run
  have run := (pull_ip_refusal_effect mem u now owed atRow).symm.trans run
  obtain ⟨mid, failed, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, same_⟩ := Library.ok_pair_inj run
  rw [same_] at failed
  -- The run with the report handed up, and the table it leaves.
  obtain ⟨es, q₁, ran₁, kept₁, live₁, quiet₁, taken⟩ : ∃ es q₁,
      Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ es) q₁ ∧
      Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u refusal))) ∧
      q₁.live = q.live ∧ (refusal.isSome → es = []) ∧
      ColdWildcardManyResolvingBody mem (cfgWithLive c₀ q₁.live) { u with send_error := none } q₁.res
        (ups (projectUdpHistory
          (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports (coldWildcardOwed u refusal)))))
        n tagged tracked lookups none := by
    rw [hOwed]
    cases refusal with
    | some w =>
      obtain ⟨_, _, noErrors, _⟩ := st.body.report
      have taken := b.with_report_taken phases q.res.udp.host.sent
      rw [← noErrors] at taken
      have same_ : h ++ pullHistoryOfReports (coldWildcardOrdinaryReports [(report, (some w).map Prod.fst)]) = h := by
        simp [coldWildcardOrdinaryReports, pullHistoryOfReports]
      rw [same_]
      exact ⟨[], q, by simpa using st.run, by simpa using st.kept, rfl, fun _ => rfl,
        taken.of_ready rows emptied st.body.lookupHead⟩
    | none =>
      have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
        have := st.body.report; rw [ColdWildcardManyReport, owed] at this; exact this
      have sentPos : 0 < q.res.udp.host.sent := by
        have := st.body.sentBound; rw [errors, List.length_singleton] at this; omega
      have delivered : Udp.Host.RunStep (Message := Msg) q.res.udp
          (.deliverError (ipSendRefusalOf why)) (coldWildcardDelivered q).res.udp :=
        Udp.Host.runStep_deliverError_iff.mpr
          { held := ⟨[], [], errors, rfl⟩, step := ⟨sentPos, rfl, rfl⟩, sending := rfl,
            ephemeral_binds := rfl }
      have ran₁ : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
          (l ++ [.configured (.pull (.reportPull none)), coldWildcardDeliverEvent (ipSendRefusalOf why)])
          (coldWildcardDelivered q) := by
        simpa only [List.append_assoc, List.singleton_append] using Rfc.Runs.snoc (Rfc.Runs.snoc st.run
          (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q from rfl))
          (show RetainedUdpEvent.step facts₀ c₀ q (coldWildcardDeliverEvent (ipSendRefusalOf why))
            (coldWildcardDelivered q) from ⟨rfl, b.agrees, b.agrees, trivial, delivered, rfl⟩)
      have reads : udpPullReading.up (.answer (.inr (.Up report)))
          (.inl (.result (.sendError (.passedUp (ipSendRefusalOf why))))) := by cases why <;> rfl
      have handles : ∀ i, handlePort (ups (projectUdpHistory (h ++ pullHistoryOfReports [report]))) i =
          handlePort (ups (projectUdpHistory h)) i := fun i => by
        have : ups (projectUdpHistory (h ++ pullHistoryOfReports [report])) =
            ups (projectUdpHistory h) ++ [.record report] := by
          simp only [pullHistoryOfReports, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            projectUdpHistory_append, projectUdpHistory_pull_call, ups_append]
          rfl
        rw [this, handlePort_append]
      exact ⟨_, _, ran₁, kept_append_retained_events st.kept ⟨_, ran₁⟩ rfl rfl (.cons reads .nil) .nil, rfl,
        (fun h0 => by cases h0),
        ((b.with_report_taken phases (q.res.udp.host.sent - 1)).with_ups handles).of_ready rows emptied
          st.body.lookupHead⟩
  have refill := taken.refill rows phases ran₁ kept₁ failed
  have first := taken.failed_drop rows rfl failed
  cases refill with
  | empty _ frame state =>
    have free : u'.send_error = none := by rw [frame]
    have sameRows : u'.rows = u.rows := by rw [frame]
    refine ⟨es, q₁, tagged, tracked, lookups, none, [], rfl, atRow, hOwed,
      by simp [coldWildcardOwed, free, coldWildcardDropReports], by rw [sameRows]; exact .nil _ _ _,
      by conv_lhs => rw [frame]
         rw [frame], state, live₁, fun some_ _ => quiet₁ some_⟩
  | wildcard before after occ phase hop split_ was _ _ frame state =>
    obtain ⟨d, drop, _, frame'⟩ := first (by rw [frame]; simp)
    have err : u'.send_error = some .AddressUnreachable6 := by rw [frame]
    have slot : d.slot = occ.slot := by
      have a : u'.send_error_at = d.slot := by rw [frame']
      have b : u'.send_error_at = occ.slot := by rw [frame]
      exact a.symm.trans b
    have at_ : u'.send_error_at = d.slot := by rw [frame']
    have inside : d.slot ≠ UNFIT := by rw [← at_]; exact state.notUnfit.resolve_left (by rw [err]; simp)
    have ordered := st.body.ordered
    have own : d.occ = some occ := by
      rw [drop.occ, slot]
      exact coldWildcardOccAt_of_mem (t := ⟨occ, 0, phase⟩) ordered (by rw [split_]; simp)
    have left : coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked =
        (before ++ after).map (·.behindHead occ.slot) := by
      rw [split_] at ordered
      rw [slot, split_]; exact coldWildcardAfterDrops_head (t := ⟨occ, 0, phase⟩) ordered rfl
    rw [left, slot] at drop
    exact ⟨es, q₁, tagged, _, _, _, [d], rfl, atRow, hOwed,
      by simp [coldWildcardOwed, err, at_, inside, coldWildcardDropReports, drop.report, own],
      .cons drop (.nil _ _ _), by rw [err, at_]; exact frame', state, live₁, fun some_ _ => quiet₁ some_⟩
  | ordinary i _ _ earlier later _ _ untracked _ _ _ _ frame state =>
    obtain ⟨d, drop, _, frame'⟩ := first (by rw [frame]; simp)
    have err : u'.send_error = some .AddressUnreachable6 := by rw [frame]
    have slot : d.slot = i := by
      have a : u'.send_error_at = d.slot := by rw [frame']
      have b : u'.send_error_at = i := by rw [frame]
      exact a.symm.trans b
    have at_ : u'.send_error_at = d.slot := by rw [frame']
    have inside : d.slot ≠ UNFIT := by rw [← at_]; exact state.notUnfit.resolve_left (by rw [err]; simp)
    have own : d.occ = none := by
      rw [drop.occ, slot]
      exact Option.not_isSome_iff_eq_none.mp (by rw [← coldWildcardAt_eq_isSome, untracked]; simp)
    have left : coldWildcardAfterDrops (coldWildcardOneGone d.slot) tracked = tracked.map (·.behindHead i) := by
      rw [slot]
      exact coldWildcardAfterDrops_behind fun t ht here =>
        Nat.pos_of_ne_zero fun pos => by rw [coldWildcardAt_iff.mpr ⟨t, ht, here, pos⟩] at untracked; cases untracked
    have idle : lookups.set d.slot .none = lookups := ColdWildcardLookups.set_none_idle (by
      by_contra some_
      obtain ⟨t, ht, here, pos, _⟩ := st.body.lookupHead _ some_
      rw [coldWildcardAt_iff.mpr ⟨t, ht, here.trans slot, pos⟩] at untracked; cases untracked)
    rw [left, idle] at drop
    exact ⟨es ++ [coldWildcardRefillEvent], coldWildcardLookupRefused q₁ (earlier ++ later), _, _, _, none, [d],
      rfl, atRow, hOwed,
      by simp [coldWildcardOwed, err, at_, inside, coldWildcardDropReports, drop.report, own],
      .cons drop (.nil _ _ _), by rw [err, at_]; exact frame', by rw [← List.append_assoc]; exact state, live₁,
      fun _ all => by have := all d (by simp); rw [own] at this; cases this⟩

/-- The first drain. `v4`, `v6` and `ad` are the sources written before it; no
pull reads them. -/
theorem ColdWildcardManyResolvingState.drain_failed {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} (rows : RowsOk (uRowsFd mem))
    {start final : UdpState} {now : U64} {v4 : U32} {v6 : U128} {ad : Addr}
    (drain : UdpSendErrorDrain mem now start final)
    {u : UdpState} (installed : start = { u with source4 := v4, source6 := v6, addresses := ad })
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal) :
    ∃ es q' tagged' tracked' lookups' drops,
      let reports := coldWildcardOwed u refusal ++ coldWildcardDropReports drops
      UdpSendErrorDrainReports mem now start final (reports.map Prod.fst) ∧
      ColdWildcardFailedDrops mem u.rows tracked lookups drops final.rows tracked' lookups' ∧
      final = { start with rows := final.rows, send_error := none, send_error_at := final.send_error_at } ∧
      ColdWildcardManyResolvingState mem c₀ facts₀ n
        { final with source4 := u.source4, source6 := u.source6, addresses := u.addresses } (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports reports)) q' tagged' tracked' lookups' none ∧
      q'.live = q.live ∧ ((∀ r ∈ reports, r.2.isSome) → es = []) := by
  induction drain generalizing u l h q tagged tracked lookups refusal with
  | @done start free =>
    subst installed
    have free : u.send_error = none := free
    obtain ⟨rfl, _⟩ := st.no_failed free
    have none_ : coldWildcardOwed u none = [] := by simp [coldWildcardOwed, free]
    refine ⟨[], q, tagged, tracked, lookups, [], ?_⟩
    rw [none_]
    exact ⟨.done free, .nil _ _ _, by rw [← free],
      by simpa [coldWildcardOrdinaryReports, pullHistoryOfReports, coldWildcardDropReports] using st, rfl,
      fun _ => rfl⟩
  | @step start mid final why had owed once rest ih =>
    subst installed
    have owed : u.send_error = some why := owed
    obtain ⟨p, pull⟩ := pull_once_to_pull mem once
    obtain ⟨old, pullOld, next, o4, o6, oa⟩ := udp_pull_error_sources_commute mem owed pull
    obtain ⟨es₁, q₁, tagged₁, tracked₁, lookups₁, refusal₁, drops₁, rfl, atRow, hOwed, owed₁, gone₁, frame₁, st₁,
      live₁, quiet₁⟩ := st.pull_report_step rows phases owed pullOld
    obtain ⟨es₂, q₂, tagged₂, tracked₂, lookups₂, drops₂, reports₂, gone₂, frame₂, st₂, live₂, quiet₂⟩ :=
      ih next (by rw [gone₁.left_eq.1]; exact coldWildcardAfterDrops_phases phases) st₁
    have all_ : coldWildcardOwed u refusal ++ coldWildcardDropReports (drops₁ ++ drops₂) =
        coldWildcardOwed u refusal ++ (coldWildcardOwed old refusal₁ ++ coldWildcardDropReports drops₂) := by
      rw [coldWildcardDropReports_append, owed₁]
    refine ⟨es₁ ++ es₂, q₂, tagged₂, tracked₂, lookups₂, drops₁ ++ drops₂, ?_⟩
    dsimp only
    rw [all_]
    refine ⟨?_, gone₁.append gone₂, ?_, ?_, live₂.trans live₁, fun all => ?_⟩
    · rw [List.map_append, hOwed]
      exact .ipRefusal owed atRow once pull reports₂
    · rw [next, frame₁] at frame₂; exact frame₂
    · rw [o4, o6, oa] at st₂
      simpa only [coldWildcardOrdinaryReports, pullHistoryOfReports, List.filter_append,
        List.map_append, List.flatMap_append, List.append_assoc] using st₂
    · rw [quiet₂ fun r hr => all r (List.mem_append_right _ hr), List.append_nil]
      refine quiet₁ ?_ fun d hd => all (d.report, d.occ) (List.mem_append_right _ (List.mem_append_left _ ?_))
      · have := all _ (List.mem_append_left _ (by rw [hOwed]; exact List.mem_singleton.mpr rfl))
        simpa using this
      · rw [owed₁]; exact List.mem_map.mpr ⟨d, hd, rfl⟩

#print axioms ColdWildcardManyResolvingBody.failed_drop
#print axioms ColdWildcardManyResolvingState.no_failed
#print axioms ColdWildcardManyResolvingState.pull_report_step
#print axioms ColdWildcardManyResolvingState.drain_failed

end StackGlue.Poll
