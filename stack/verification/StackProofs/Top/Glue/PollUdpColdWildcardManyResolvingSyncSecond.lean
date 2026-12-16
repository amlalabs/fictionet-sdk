import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncCleared
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingSyncDrops

/-! # Size drops of the second drain while cold wildcards wait

`set_sizes` and the pulls after it run on the real table and on the one without
its lookups. Each takes the same entry off both, so the old relation gives the
ordinary run, and the drops are read off the real rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- A row neither call wrote on the table without its lookups is the same on the
real one. -/
private theorem same_place {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSs mem))
    {lookups lookups' : ColdWildcardLookups} {s s' p p' : UdpState}
    (cleared : UdpLookupsCleared mem lookups s p) (cleared' : UdpLookupsCleared mem lookups' s' p')
    {j : Usize} (same_ : (uRowsSs mem).row p'.rows j = (uRowsSs mem).row p.rows j) (keeps : lookups' j = lookups j) :
    (uRowsSs mem).row s'.rows j = (uRowsSs mem).row s.rows j := by
  obtain ⟨o, _, acc⟩ := rows.law.agree s.rows j
  obtain ⟨o', _, acc'⟩ := rows.law.agree s'.rows j
  have both := cleared.row j
  rw [← same_, cleared'.row j, acc.row, acc'.row, keeps] at both
  simp only [Std.bind_ok] at both
  have both := Library.ok_inj both
  rw [acc.row, acc'.row]
  cases o with
  | none => cases o' with
    | none => rfl
    | some _ => cases both
  | some a => cases o' with
    | none => cases both
    | some b =>
      have both : (lookups j).clear b = (lookups j).clear a := Option.some.inj both
      cases l : lookups j with
      | none => rw [l] at both; rw [show b = a from both]
      | resolving _ | failed _ =>
        have wa := cleared.waits j a (by rw [l]; intro h; cases h) acc.row
        have wb := cleared'.waits j b (by rw [keeps, l]; intro h; cases h) acc'.row
        rw [keeps] at wb
        have wait : b.wait_v6 = a.wait_v6 := wb.trans wa.symm
        rw [l] at both
        cases a; cases b
        simp only [ColdWildcardLookup.clear, Socket.mk.injEq] at both wait
        simp [both, wait]

/-- One head drop on the table without its lookups is the same drop on the real
one. -/
private theorem drop_of_cleared {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSs mem))
    {lookups : ColdWildcardLookups} {s s' p p' : UdpState} {i z4 z6 : Usize}
    {tracked tracked' : List ColdWildcardTracked} {d : ColdWildcardManyDrop}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    (cleared' : UdpLookupsCleared mem (lookups.set i .none) s' p')
    (others : ∀ j, j ≠ i → (uRowsSs mem).row p'.rows j = (uRowsSs mem).row p.rows j)
    (one : ColdWildcardDropAt mem z4 z6 p.rows tracked d p'.rows tracked') :
    d.slot = i ∧ ColdWildcardDropAt mem z4 z6 s.rows tracked d s'.rows tracked' := by
  obtain ⟨sockP, tx', es, met, pay, read, after, cause, view, view', own⟩ := one.head
  have slot : d.slot = i := by
    by_contra ne
    have same_ := others _ ne
    rw [read, after] at same_
    have same_ := congrArg Socket.tx (Option.some.inj (Library.ok_inj same_))
    dsimp only at same_
    rw [same_] at view'
    have := congrArg List.length (coldWildcard_view_unique view view').1
    simp at this
  subst slot
  obtain ⟨sock, here, rfl⟩ := cleared.back read
  obtain ⟨sock', there, eq⟩ := cleared'.back after
  rw [ColdWildcardLookups.set_same] at eq
  have eq : sock' = { sock with tx := tx', wait_v6 := .None } := by
    obtain ⟨w, clear⟩ := (lookups d.slot).clear_eq sock
    rw [clear] at eq; exact eq.symm
  rw [eq] at there
  rw [ColdWildcardLookup.clear_tx] at view
  refine ⟨rfl, ⟨⟨sock, tx', es, met, pay, here, there, ?_, view, view', own⟩, fun j other => ?_, ?_, one.occ,
    one.trackers⟩⟩
  · have wait := cleared.waits d.slot sock
    cases l : lookups d.slot with
    | none => rw [l] at cause; exact cause
    | failed hop => exact (sound _ _ l).elim
    | resolving hop =>
      have wait := wait (by rw [l]; intro h; cases h) here
      rw [l] at cause wait
      cases cause with
      | unfit _ unfit report => exact .unfit (by rw [wait]; intro h; cases h) unfit report
      | unresolved failed _ _ => cases failed
  · exact same_place rows cleared cleared' (others j other) (ColdWildcardLookups.set_other _ other)
  · rw [← cleared'.count, ← cleared.count]; exact one.count

/-- One native scan on both tables, with the drops the old relation gave for it. -/
theorem UdpScanCleared.drops {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSs mem))
    {lookups : ColdWildcardLookups} {s s' p p' : UdpState} {z4 z6 : Usize}
    {tracked tracked' : List ColdWildcardTracked} {drops : List ColdWildcardManyDrop}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (scan : UdpScanCleared mem lookups s s' p p')
    (free : s.send_error = none) (cleared : UdpLookupsCleared mem lookups s p)
    (sound : ∀ i hop, lookups i ≠ .failed hop)
    (gone : ColdWildcardDrops mem z4 z6 p.rows tracked drops p'.rows tracked')
    (owed : coldWildcardOwed p' refusal = coldWildcardDropReports drops)
    (frame : p' = { p with
      rows := p'.rows, send_error := p'.send_error, send_error_at := p'.send_error_at }) :
    UdpLookupsCleared mem (lookups.left (coldWildcardGone drops)) s' p' ∧
    ColdWildcardDrops mem z4 z6 s.rows tracked drops s'.rows tracked' ∧
    coldWildcardOwed s' refusal = coldWildcardDropReports drops ∧
    s' = { s with rows := s'.rows, send_error := s'.send_error, send_error_at := s'.send_error_at } := by
  have nothing : drops = [] → lookups.left (coldWildcardGone drops) = lookups := by
    rintro rfl; exact lookups.left_nil
  cases scan with
  | idle stays staysP =>
    subst stays staysP
    have none_ : drops = [] := by
      have freeP : p'.send_error = none := cleared.choice.2.trans free
      rw [coldWildcardOwed, freeP] at owed
      exact List.map_eq_nil_iff.mp owed.symm
    rw [nothing none_]
    subst none_
    have same_ : tracked' = tracked := by cases gone; rfl
    subst same_
    exact ⟨cleared, .nil _ _, by simp [coldWildcardOwed, free, coldWildcardDropReports], rfl⟩
  | took i full reports others cleared' =>
    have owedS : coldWildcardOwed s' refusal = coldWildcardDropReports drops := by
      rw [← owed]; unfold coldWildcardOwed; rw [reports.1, reports.2]
    obtain ⟨d, rfl⟩ : ∃ d, drops = [d] := by
      refine List.length_eq_one_iff.mp ?_
      have := congrArg List.length owedS
      unfold coldWildcardOwed at this
      cases e : s'.send_error with
      | none => exact (full e).elim
      | some _ => rw [e] at this; simpa [coldWildcardDropReports] using this.symm
    cases gone with
    | cons one rest =>
      cases rest
      obtain ⟨rfl, real⟩ := drop_of_cleared rows cleared sound cleared' others one
      have left : lookups.left (coldWildcardGone [d]) = lookups.set d.slot .none := by
        rw [coldWildcardGone_cons_fun, ← ColdWildcardLookups.left_set]
        funext i; simp [ColdWildcardLookups.left, coldWildcardGone, coldWildcardDropsAt]
      rw [left]
      refine ⟨cleared', .cons real (.nil _ _), owedS, ?_⟩
      have a : s' = { p' with rows := s'.rows } := by rw [cleared'.frame]
      rw [frame, cleared.frame, reports.1, reports.2] at a
      exact a

/-- With no failed lookup on entry, every drop went because it did not fit. -/
theorem ColdWildcardDrops.all_unfit {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsSs mem))
    {z4 z6 n : Usize} {rows rows' : Rows} {tracked tracked' : List ColdWildcardTracked}
    {drops : List ColdWildcardManyDrop}
    (gone : ColdWildcardDrops mem z4 z6 rows tracked drops rows' tracked')
    (count : (uRowsSs mem).count rows = ok n) (noneFailed : NoFailedLookupBelow mem rows n.val) :
    ∀ d ∈ drops, d.report = .Sent (.Refused .DoesNotFit) := by
  induction gone with
  | nil => intro d hd; cases hd
  | @cons rows rows₁ _ _ _ _ d _ first _ ih =>
    obtain ⟨sock, tx', es, met, pay, read, after, cause, view, _⟩ := first.head
    have inside : d.slot.val < n.val := by
      by_contra out
      rw [laws.past rows n d.slot count (Nat.le_of_not_lt out)] at read
      cases Library.ok_inj read
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · cases cause with
      | unfit _ _ report => exact report
      | unresolved failed _ _ =>
        refine (noneFailed _ sock inside read (fun empty => ?_) failed).elim
        have len := view.len
        rw [empty] at len; simp at len
    · refine ih (first.count.trans count) (fun i sk lt here nonempty failed => ?_) e he
      by_cases eq : i = d.slot
      · subst eq
        obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans here))
        cases failed
      · exact noneFailed i sk lt ((first.other i eq).symm.trans here) nonempty failed

/-- The second drain, on the real table `s` and on `p`, the one without its
lookups. The pre-check state is that of `p`. -/
theorem coldWildcardResolving_drain_unfit {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {s final : UdpState} {now : U64}
    (hRows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hSendFacts : facts₀.sendFacts = sendFactsOf c₀)
    (drain : UdpSendErrorDrain mem now s final)
    {p : UdpState} {lookups : ColdWildcardLookups}
    (cleared : UdpLookupsCleared mem lookups s p) (sound : ∀ i hop, lookups i ≠ .failed hop)
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {raw4 : U32} {raw6 : U128} {targetAddrs : UdpEffect.AddressLists}
    (phases : ∀ t ∈ tracked, t.phase = .unchecked ∨ t.phase = .syncedHeld)
    (ps : ColdWildcardManyPendingSync mem c₀ facts₀ n p l h q tagged tracked refusal raw4 raw6 targetAddrs)
    (slot : s.send_error = none → q.res.ReportSlotSound) :
    ∃ es q' tagged' tracked' drops last,
      let reports := coldWildcardOwed s refusal ++ coldWildcardDropReports drops
      UdpSendErrorDrainReports mem now s final (reports.map Prod.fst) ∧
      ColdWildcardDrops mem s.size4_max s.size6_max s.rows tracked drops final.rows tracked' ∧
      final = { s with rows := final.rows, send_error := none, send_error_at := final.send_error_at } ∧
      UdpLookupsCleared mem (lookups.left (coldWildcardGone drops)) final last ∧
      ColdWildcardManyPendingSync mem c₀ facts₀ n last (l ++ es)
        (h ++ pullHistoryOfReports (coldWildcardOrdinaryReports reports)) q' tagged' tracked' none
        raw4 raw6 targetAddrs ∧
      q'.res.ReportSlotSound ∧ q'.live = q.live ∧ ((∀ r ∈ reports, r.2.isSome) → es = []) := by
  have rows := udpRowsOkOfLawful hRows
  induction drain generalizing p lookups l h q tagged tracked refusal with
  | @done s free =>
    have freeP : p.send_error = none := cleared.choice.2.trans free
    have none_ : coldWildcardOwed s refusal = [] := by simp [coldWildcardOwed, free]
    obtain rfl : refusal = none := by
      obtain ⟨_, _, _, _, mode⟩ := ps.pending
      cases refusal with
      | none => rfl
      | some w =>
        cases mode with
        | normal _ b => have := b.report.1; rw [freeP] at this; cases this
        | unfitWildcard _ _ err _ _ => rw [freeP] at err; cases err
    refine ⟨[], q, tagged, tracked, [], p, ?_⟩
    rw [none_, ColdWildcardLookups.left_nil]
    exact ⟨.done free, .nil _ _, by rw [← free], cleared,
      by simpa [coldWildcardOrdinaryReports, pullHistoryOfReports, coldWildcardDropReports] using ps,
      slot free, rfl, fun _ => rfl⟩
  | @step s mid final why had owed once rest ih =>
    obtain ⟨midP, onceP, scan⟩ := udp_pull_owed_cleared rows cleared sound owed once
    have owedP : p.send_error = some why := cleared.choice.2.trans owed
    have emptied : UdpLookupsCleared mem lookups { s with send_error := none } { p with send_error := none } :=
      ⟨by conv_lhs => rw [cleared.frame], cleared.count, cleared.row, cleared.waits⟩
    obtain ⟨_, pullP⟩ := pull_once_to_pull mem onceP
    obtain ⟨report, es₁, q₁, tagged₁, tracked₁, refusal₁, drops₁, rfl, hOwed, owed₁, gone₁, frame₁,
      ps₁, sound₁, live₁, stay₁⟩ := ps.pull_report_step hRows hSendFacts phases owedP pullP
    obtain ⟨cleared₁, real₁, ownS, frameS⟩ :=
      scan.drops rows rfl emptied sound gone₁ owed₁ frame₁
    have errs : mid.send_error = midP.send_error := cleared₁.choice.2.symm
    have sameOwed : coldWildcardOwed s refusal = coldWildcardOwed p refusal := by
      have at_ : p.send_error_at = s.send_error_at := by rw [cleared.frame]
      unfold coldWildcardOwed; rw [owedP, owed, at_]
    obtain ⟨es₂, q₂, tagged₂, tracked₂, drops₂, last, reports₂, gone₂, frame₂, cleared₂, ps₂, sound₂, live₂, quiet₂⟩ :=
      ih cleared₁ (ColdWildcardLookups.left_sound sound _)
        (gone₁.phases phases) ps₁ (fun free => sound₁ (errs ▸ free))
    have all_ : coldWildcardOwed s refusal ++ coldWildcardDropReports (drops₁ ++ drops₂) =
        coldWildcardOwed s refusal ++ (coldWildcardOwed mid refusal₁ ++ coldWildcardDropReports drops₂) := by
      rw [coldWildcardDropReports_append, ownS]
    have z4 : mid.size4_max = s.size4_max := by rw [frameS]
    have z6 : mid.size6_max = s.size6_max := by rw [frameS]
    have left : (lookups.left (coldWildcardGone drops₁)).left (coldWildcardGone drops₂) =
        lookups.left (coldWildcardGone (drops₁ ++ drops₂)) := by
      rw [ColdWildcardLookups.left_left]
      congr 1; funext i; rw [coldWildcardGone_append]
    have zP : p.size4_max = s.size4_max ∧ p.size6_max = s.size6_max := by rw [cleared.frame]; exact ⟨rfl, rfl⟩
    rw [zP.1, zP.2] at real₁
    rw [z4, z6] at gone₂
    refine ⟨es₁ ++ es₂, q₂, tagged₂, tracked₂, drops₁ ++ drops₂, last, ?_⟩
    dsimp only
    rw [all_]
    refine ⟨?_, real₁.append gone₂, ?_, left ▸ cleared₂, ?_, sound₂, live₂.trans live₁, fun all => ?_⟩
    · obtain ⟨answer, pull⟩ := pull_once_to_pull mem once
      rw [List.map_append]
      by_cases atUnfit : s.send_error_at = UNFIT
      · have hReport : coldWildcardOwed s refusal = [(.Sent (.Refused .DoesNotFit), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        obtain ⟨_, count, _⟩ : ∃ count, (uRowsSs mem).count s.rows = ok count ∧ True := by
          obtain ⟨_, _, _, _, mode⟩ := ps.pending
          refine ⟨n, ?_, trivial⟩
          rw [← cleared.count]
          cases mode with
          | normal _ b => exact b.count
          | unfitOrdinary _ _ _ _ _ _ b => exact b.count
          | unfitWildcard _ _ _ _ b => exact b.count
        obtain ⟨rfl, _⟩ := pull_unfit_exact mem owed atUnfit count pull
        rw [hReport]
        exact .unfit owed atUnfit once pull reports₂
      · have hReport : coldWildcardOwed s refusal =
            [(.IpResult (some s.send_error_at) (.Refused why), refusal.map Prod.fst)] := by
          simp [coldWildcardOwed, owed, atUnfit]
        have run := (pull_ip_refusal_effect mem s now owed atUnfit).symm.trans pull
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
        rw [hReport]
        exact .ipRefusal owed atUnfit once pull reports₂
    · rw [frameS] at frame₂; exact frame₂
    · rw [← sameOwed] at ps₂
      simpa only [coldWildcardOrdinaryReports, pullHistoryOfReports, List.filter_append,
        List.map_append, List.flatMap_append, List.append_assoc] using ps₂
    · rw [quiet₂ fun r hr => all r (List.mem_append_right _ hr), List.append_nil]
      have hSome : refusal.isSome := by
        have := all (report, refusal.map Prod.fst) (by rw [sameOwed, hOwed]; simp)
        simpa using this
      exact (stay₁ hSome fun d hd =>
        all (d.report, d.occ) (List.mem_append_right _ (List.mem_append_left _ (by
          rw [ownS]; exact List.mem_map.mpr ⟨d, hd, rfl⟩)))).1

#print axioms UdpScanCleared.drops
#print axioms ColdWildcardDrops.all_unfit
#print axioms coldWildcardResolving_drain_unfit

end StackGlue.Poll
