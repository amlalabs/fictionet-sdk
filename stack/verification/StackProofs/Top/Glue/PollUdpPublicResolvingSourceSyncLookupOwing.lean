import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupDrain
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLater

/-! # Into a drain and out of it

`PublicSourceState.draining` hands up the report a state owes.
`PublicSourceDraining.owes` is the way back: the state after one scan, with the
report of the entry it took still owed. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Owing

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsOg (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- While a report is owed no entry has a chosen source. -/
theorem PublicSourceBody.settled_of_owed {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (owed : s.send_error ≠ none) :
    entries.map (·.settled) = entries := by
  refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
  have phase := b.queuedPhase e he
  cases e with
  | named _ | bootstrap _ | late _ _ => rfl
  | wildcard t =>
    obtain ⟨occ, pos, kind⟩ := t
    cases kind with
    | prepared _ => exact (owed phase.2.2.1).elim
    | _ => rfl

/-- The state once the report it owes, if any, is handed up. The run `l'` it goes on from is at
the same point, but may already have other sources and addresses, `live`. -/
theorem PublicSourceState.draining_at {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) {live : Option UdpLiveCfg}
    {l' : List RetainedUdpEvent} (base : PublicSourceRunKept c₀ facts₀ l' h { q with live := live })
    (near : SameButSources (cfgWithLive c₀ q.live) (cfgWithLive c₀ live)) :
    (u.send_error = none → refusal = none ∧
      PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u l' h { q with live := live } tagged entries lookups) ∧
    ∀ why, u.send_error = some why → u.send_error_at ≠ UNFIT ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ q', PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u
          (l' ++ publicSourceDeliverEvents refusal why)
          (h ++ (publicSourceHandedLog (refusal.map Prod.fst) why
            (.IpResult (some u.send_error_at) (.Refused why))).model) q' tagged entries lookups ∧
        q'.live = live := by
  refine ⟨fun free => ?_, fun why owed => ?_⟩
  · obtain ⟨rfl, _⟩ := st.body.free free
    refine ⟨rfl, base, near, ?_, st.checks⟩
    have same_ : ({ u with send_error := none } : UdpState) = u := by rw [← free]
    change PublicSourceBody mem _ { u with send_error := none } _ _ _ _ _ _ _
    rw [same_]; exact st.body
  · have atRow : u.send_error_at ≠ UNFIT := st.notUnfit.resolve_left (by rw [owed]; simp)
    have settled := st.body.settled_of_owed (by rw [owed]; simp)
    have report := st.body.report
    cases refusal with
    | some r =>
      obtain ⟨occ, reason⟩ := r
      obtain ⟨same_, row, noErrors, _⟩ := report
      obtain rfl : reason = why := Option.some.inj (same_.symm.trans owed)
      refine ⟨atRow, fun _ eq => by cases eq; exact ⟨rfl, row⟩, { q with live := live }, ⟨?_, near, ?_, st.checks⟩, rfl⟩
      · have quiet : (publicSourceHandedLog ((some (occ, reason)).map Prod.fst) reason
            (.IpResult (some u.send_error_at) (.Refused reason))).model = [] := by cases occ <;> rfl
        rw [quiet]
        simpa [publicSourceDeliverEvents] using base
      · have quiet : (publicSourceHandedLog ((some (occ, reason)).map Prod.fst) reason
            (.IpResult (some u.send_error_at) (.Refused reason))).model = [] := by cases occ <;> rfl
        have b := st.body.with_owed settled u.turn u.chosen u.send_error_at none (.inl rfl) (errors := [])
          (sent := q.res.udp.host.sent) (Nat.zero_le _) rfl
        rw [← noErrors] at b
        rw [quiet, List.append_nil]
        exact b
    | none =>
      have errors : q.res.udp.errors = [ipSendRefusalOf why] := by
        unfold PublicSourceReport at report; rw [owed] at report; exact report
      have sent : 0 < q.res.udp.host.sent := by
        have := st.body.sentBound; rw [errors, List.length_singleton] at this; omega
      have base := PublicSourceRunKept.deliver base st.body.agrees errors sent u.send_error_at
      have items : (publicSourceHandedLog (Option.map Prod.fst
          (none : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal))) why
            (.IpResult (some u.send_error_at) (.Refused why))).model =
          (pullHistoryOfReports [.IpResult (some u.send_error_at) (.Refused why)]).map
            PublicUdpHistoryItem.layerEvent := (publicLayerLog_model _).1
      have b := st.body.with_owed settled u.turn u.chosen u.send_error_at none (.inl rfl) (errors := [])
        (sent := q.res.udp.host.sent - 1) (Nat.zero_le _) rfl
      refine ⟨atRow, (fun _ no => nomatch no), coldWildcardDelivered { q with live := live }, ⟨?_, near, ?_, st.checks⟩, rfl⟩
      · rw [items]; exact base
      · rw [items]; exact b.with_ups (handlePort_report h _)

/-- The state once the report it owes, if any, is handed up. -/
theorem PublicSourceState.draining {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) :
    (u.send_error = none → refusal = none ∧
      PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u l h q tagged entries lookups) ∧
    ∀ why, u.send_error = some why → u.send_error_at ≠ UNFIT ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ q', PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u
          (l ++ publicSourceDeliverEvents refusal why)
          (h ++ (publicSourceHandedLog (refusal.map Prod.fst) why
            (.IpResult (some u.send_error_at) (.Refused why))).model) q' tagged entries lookups ∧
        q'.live = q.live :=
  st.draining_at (live := q.live) ⟨st.run, st.kept⟩ (.refl _)

/-- The same with the new sources and addresses logged first, as native code writes them before
it hands the owed report up. -/
theorem PublicSourceState.draining_told {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal) (live : UdpLiveCfg)
    (z4 : live.z4 = u.size4_max) (z6 : live.z6 = u.size6_max) :
    (u.send_error = none → refusal = none ∧
      PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u
        (l ++ [.refresh live]) h { q with live := some live } tagged entries lookups) ∧
    ∀ why, u.send_error = some why → u.send_error_at ≠ UNFIT ∧
      (∀ r, refusal = some r → r.2 = why ∧ u.send_error_at = r.1.slot) ∧
      ∃ q', PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u
          (l ++ [.refresh live] ++ publicSourceDeliverEvents refusal why)
          (h ++ (publicSourceHandedLog (refusal.map Prod.fst) why
            (.IpResult (some u.send_error_at) (.Refused why))).model) q' tagged entries lookups ∧
        q'.live = some live :=
  st.draining_at (live := some live) (PublicSourceRunKept.told ⟨st.run, st.kept⟩ live) (by
    have a : u.size4_max = (cfgWithLive c₀ q.live).z4 := st.body.config.size4_max
    have b : u.size6_max = (cfgWithLive c₀ q.live).z6 := st.body.config.size6_max
    unfold SameButSources
    cases eq : q.live <;> rw [eq] at a b <;> simp only [cfgWithLive] at a b ⊢ <;> simp only [z4, z6, a, b])

/-- The state after one scan of rows for a failed lookup, with the report of the
entry it took owed. -/
theorem PublicSourceDraining.owes {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {gone : Usize → Nat} {sized : Prop} {first : List PublicSourceDrop}
    (st : PublicSourceDraining mem c₀ (cfgWithLive c₀ q.live) facts₀ n u.source4 u.source6 u.addresses u l h q tagged entries lookups)
    (free : u.send_error = none)
    (scan : PublicSourceScan mem n sized u u' gone entries lookups first entries' lookups')
    (causes : ∀ d ∈ first, ∃ token, d.cause = .lookup token) :
    ∃ q' tagged', PublicSourceState mem c₀ facts₀ n u' (l ++ publicSourceRefillEvents first) h q' tagged'
      (entries'.map (·.settled)) lookups' (publicSourceRefusalAfter none first) := by
  have same_ : ({ u with send_error := none } : UdpState) = u := by rw [← free]
  have b : PublicSourceBody mem (cfgWithLive c₀ q.live) u q.res (publicUdpPortHistory h) n tagged entries lookups
      none := by
    have b := st.body
    change PublicSourceBody mem _ { u with send_error := none } _ _ _ _ _ _ _ at b
    rwa [same_] at b
  cases scan with
  | occupied owed _ => exact (owed free).elim
  | nothing _ clean _ eq =>
    subst eq
    obtain ⟨slot, looks⟩ := st.sound clean
    refine ⟨q, tagged, ?_⟩
    rw [show publicSourceRefillEvents [] = [] from rfl, List.append_nil]
    exact ⟨st.base.run, st.base.kept, .inl free, b.settled, fun _ => slot, fun _ => looks, st.checks⟩
  | took d _ drop _ frame =>
    obtain ⟨token, cause⟩ := causes d List.mem_cons_self
    obtain ⟨sock, tx', es, met, pay, read, after, view, view', holds, _⟩ := drop.head
    rw [cause] at holds
    have w : UdpSendRowWritten mem u { u with rows := u'.rows } d.slot sock
        { sock with tx := tx', wait_v6 := .None } :=
      ⟨rfl, drop.count, read, after, drop.other, rfl, rfl, rfl, rfl, rfl⟩
    have checks : UdpTableChecksTrue mem (cfgWithLive c₀ q.live) u' :=
      UdpTableChecksTrue.written (u := u) (u' := { u with rows := u'.rows }) st.checks w
        (show UdpRowChecksTrue _ sock from st.checks _ _ read)
    have why : d.why = .AddressUnreachable6 := by unfold PublicSourceDrop.why; rw [cause]
    have at_ : d.owedAt = d.slot := by unfold PublicSourceDrop.owedAt; rw [cause]
    rw [why, at_] at frame
    have owed : u'.send_error ≠ none := by rw [frame]; simp
    have row : u'.send_error_at ≠ UNFIT := by rw [frame]; exact drop.slot_ne
    cases front : publicSourceAt entries d.slot 0 with
    | true =>
      obtain ⟨occ, named⟩ := Option.isSome_iff_exists.mp ((publicSourceOccAt_isSome ..).trans front)
      obtain ⟨e, _, slot, _, eqOcc⟩ := publicSourceOccAt_some named
      have slot : occ.slot = d.slot := by rw [← eqOcc]; exact slot
      have left := (b.entry_left drop.inside front w rfl view view').settled
      have owing := left.owes (occ := occ) free (publicSource_settled_twice _) (by rw [slot]; exact drop.inside)
        ⟨_, by rw [slot]; exact after⟩ u.turn u.chosen .AddressUnreachable6
      rw [slot] at owing
      refine ⟨q, tagged, ?_⟩
      rw [show publicSourceRefillEvents [d] = [] by
          unfold publicSourceRefillEvents; simp [drop.occ, named], List.append_nil,
        show publicSourceRefusalAfter none [d] = some (occ, .AddressUnreachable6) by
          change d.occ.map _ = _; rw [drop.occ, named, why]; rfl]
      refine ⟨st.base.run, st.base.kept, .inr row, ?_, fun no => (owed no).elim, fun no => (owed no).elim, checks⟩
      rw [frame]; exact owing
    | false =>
      have none_ : publicSourceOccAt entries d.slot 0 = none :=
        Option.not_isSome_iff_eq_none.mp (by rw [publicSourceOccAt_isSome, front]; simp)
      obtain ⟨earlier, packet, later, split, head, status, _, _⟩ :=
        b.ordinary_front drop.inside front read view
      rw [holds.1] at status
      obtain ⟨_, debt⟩ := status.failed_token
      have whole := b
      rw [split] at whole
      have left := (whole.ordinary_left drop.inside front head w rfl view view').settled
      have owing := left.with_owed (publicSource_settled_twice _) u.turn u.chosen d.slot
        (some .AddressUnreachable6) (.inr drop.slot_ne) (errors := [.addressUnreachable6])
        (sent := q.res.udp.host.sent + 1) (Nat.succ_le_succ (Nat.zero_le _)) rfl
      have ran := st.base.refill b.agrees (by rw [← b.queueMap, split]) debt (b.free free).2
      refine ⟨coldWildcardLookupRefused q (earlier ++ later), earlier ++ later, ?_⟩
      rw [show publicSourceRefillEvents [d] = [coldWildcardRefillEvent] by
          unfold publicSourceRefillEvents; simp [drop.occ, none_],
        show publicSourceRefusalAfter none [d] = none by
          change d.occ.map _ = _; rw [drop.occ, none_]; rfl,
        ColdWildcardLookups.set_idle (b.ordinary_idle front)]
      refine ⟨ran.run, ran.kept, .inr row, ?_, fun no => (owed no).elim, fun no => (owed no).elim, checks⟩
      rw [frame]; exact owing

end Owing

end StackGlue.Poll
