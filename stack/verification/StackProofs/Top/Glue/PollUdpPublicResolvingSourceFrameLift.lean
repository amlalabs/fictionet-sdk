import StackProofs.Top.Glue.PollUdpPublicResolvingSourceFrameLiftChecks
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryKept

/-! # The public source history over native steps that write nothing it reads

`UdpSourceFrame` is the widest such step: the rows may change their deferral marks,
and the UDP state its deferral time, its sender selection and the `TooBig` it
holds. Queues, checks, lookups, ports, the owed report and the host fields are the
same. The returned sockets then have the same history:
- `OnRows.framed_same`, when the chosen row is the same: every entry as it was;
- `OnRows.framed`, otherwise: every entry, with a source chosen by an earlier
  `prepare` forgotten (`PublicSourceHistory.settled`).
The run, the log and the lookups do not change in either. No part of the returned
socket set but its UDP rows and fields is mentioned. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsFl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

structure UdpSourceFrame (mem : memory.Memory UM U P Rows Addr) (n : Usize) (u u' : UdpState) : Prop where
  fields : u' = { u with
    rows := u'.rows, deferred_at := u'.deferred_at, turn := u'.turn, chosen := u'.chosen, too_big := u'.too_big }
  count : (uRowsFl mem).count u'.rows = (uRowsFl mem).count u.rows
  rows : ∀ i, i.val < n.val → UdpRowKept mem u.rows u'.rows i

theorem UdpRowsExtEq.sourceFrame {mem : memory.Memory UM U P Rows Addr} {u u' : UdpState}
    (same_ : UdpRowsExtEq mem u u') (n : Usize) : UdpSourceFrame mem n u u' := by
  refine ⟨by rw [same_.sameFields], same_.countEq, fun i _ => ⟨fun none => (same_.rowEq i).trans none,
    fun sock read => ⟨sock.deferred, (same_.rowEq i).trans read⟩⟩⟩

theorem UdpSourceFrame.trans {mem : memory.Memory UM U P Rows Addr} {n : Usize} {u v w : UdpState}
    (first : UdpSourceFrame mem n u v) (second : UdpSourceFrame mem n v w) : UdpSourceFrame mem n u w := by
  refine ⟨by rw [second.fields, first.fields], second.count.trans first.count, fun i inside =>
    ⟨fun none => (second.rows i inside).1 ((first.rows i inside).1 none), fun sock read => ?_⟩⟩
  obtain ⟨_, mid⟩ := (first.rows i inside).2 sock read
  obtain ⟨d, last⟩ := (second.rows i inside).2 _ mid
  exact ⟨d, last⟩

theorem UdpSourceFrame.checks {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsFl mem)) {n : Usize}
    {u u' : UdpState} (frame : UdpSourceFrame mem n u u') (count : (uRowsFl mem).count u.rows = ok n) :
    UdpRowChecksKept mem u u' := by
  refine ⟨by rw [frame.fields]; rfl, by rw [frame.fields], fun i sock' read => ?_⟩
  have inside : i.val < n.val := by
    by_contra past
    cases Library.ok_inj (read.symm.trans (laws.past _ _ i (frame.count.trans count) (Nat.le_of_not_lt past)))
  obtain ⟨o, _, access⟩ := laws.law.agree u.rows i
  cases o with
  | none => cases Library.ok_inj (((frame.rows i inside).1 access.row).symm.trans read)
  | some old =>
    obtain ⟨d, now⟩ := (frame.rows i inside).2 old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact ⟨old, access.row, rfl, rfl, rfl, rfl⟩

/-- Entries whose sources are settled, with the phases they had. -/
theorem PublicSourceBody.of_settled {mem : memory.Memory UM U P Rows Addr} {c : Cfg} {s : UdpState}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry}
    {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : PublicSourceBody mem c s q ups n tagged (entries.map (·.settled)) lookups refusal)
    (phases : ∀ e ∈ entries, e.QueuedPhase c s.chosen s.send_error) :
    PublicSourceBody mem c s q ups n tagged entries lookups refusal := by
  have at_ := publicSourceAt_map (f := (·.settled)) (fun e => ⟨e.settled_slot, e.settled_pos⟩) entries
  exact { b with
    ordered := by simpa using List.pairwise_map.mp b.ordered
    queuedPhase := phases
    present := fun e he => by simpa using b.present _ (List.mem_map_of_mem he)
    heads := fun i sock hi hR hLen => by rw [← at_]; exact b.heads i sock hi hR hLen
    fifo := fun i sock hi hR => by
      obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i sock hi hR
      refine ⟨handle, rx, es, met, pay, tx.view, tx.cap, fun e he slot => ?_, ?_,
        by rw [← publicOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.plain⟩
      · obtain ⟨m, get, entry⟩ := tx.tracked _ (List.mem_map_of_mem he) (by simpa using slot)
        exact ⟨m, by simpa using get, e.settled_match.mp entry⟩
      · rw [← publicOrdinaryFrom_congr fun j _ _ => at_ i j]; exact tx.ordinary
    tailsReady := fun i p hp => b.tailsReady i p (by rwa [at_])
    lookupHead := fun i some_ => by
      obtain ⟨e', he', slot, pos, v6⟩ := b.lookupHead i some_
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      exact ⟨e, he, by simpa using slot, by simpa using pos, by simpa using v6⟩ }

theorem PublicSourceState.framed {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsFl mem))
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged entries lookups refusal)
    (frame : UdpSourceFrame mem n u u') :
    PublicSourceState mem c₀ facts₀ n u' l h q tagged (entries.map (·.settled)) lookups refusal ∧
      (u'.chosen = u.chosen → PublicSourceState mem c₀ facts₀ n u' l h q tagged entries lookups refusal) := by
  have count := frame.count.trans st.body.count
  have selected := st.body.settled.with_selection (deferredAt := u'.deferred_at) (turn := u'.turn)
    (chosen := u'.chosen) laws count frame.rows
  have body : PublicSourceBody mem (cfgWithLive c₀ q.live) u' q.res (publicUdpPortHistory h) n tagged
      (entries.map (·.settled)) lookups refusal := by
    rw [frame.fields]; exact { selected with }
  have error : u'.send_error = u.send_error := by rw [frame.fields]
  have at_ : u'.send_error_at = u.send_error_at := by rw [frame.fields]
  have checks := (udpTableChecks_native_iff body.config body.bootstrapMode).mpr
    (((udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mp st.checks).kept (frame.checks laws st.body.count))
  exact ⟨st.moved body error at_ (fun _ _ failed => failed) checks, fun chosen =>
    st.moved (body.of_settled fun e he => by rw [chosen, error]; exact st.body.queuedPhase e he) error at_
      (fun _ _ failed => failed) checks⟩

end Frame

/-- The history with no source chosen by an earlier `prepare`. -/
def PublicSourceHistory.settled (history : PublicSourceHistory) : PublicSourceHistory :=
  { history with entries := history.entries.map (·.settled) }

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

theorem PublicSourceHistory.OnRows.framed {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (uRowsFl (udpMemOf udp)))
    (initial : history.OnRows udp c₀ facts₀ n set)
    (frame : UdpSourceFrame (udpMemOf udp) n set.udp.udp set'.udp.udp) :
    history.settled.OnRows udp c₀ facts₀ n set' := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  refine ⟨fun i hop some_ => ?_, q, tagged, (st.framed laws frame).1⟩
  obtain ⟨e, he, slot, pos, source, waits⟩ := logged i hop some_
  exact ⟨_, List.mem_map_of_mem he, e.settled_slot.trans slot, e.settled_pos.trans pos, source,
    by rw [e.settled_occ]; exact waits⟩

theorem PublicSourceHistory.OnRows.framed_same {history : PublicSourceHistory} {set set' : Sockets}
    (laws : RowsOk (uRowsFl (udpMemOf udp)))
    (initial : history.OnRows udp c₀ facts₀ n set)
    (frame : UdpSourceFrame (udpMemOf udp) n set.udp.udp set'.udp.udp)
    (chosen : set'.udp.udp.chosen = set.udp.udp.chosen) : history.OnRows udp c₀ facts₀ n set' := by
  obtain ⟨logged, q, tagged, st⟩ := initial
  exact ⟨logged, q, tagged, (st.framed laws frame).2 chosen⟩

/-- Rows that read the same and the same UDP fields: the same histories describe
both socket sets. -/
theorem publicSource_on_rows_iff {history : PublicSourceHistory} {set set' : Sockets}
    (same_ : UdpRowsExtEq (udpMemOf udp) set.udp.udp set'.udp.udp) :
    history.OnRows udp c₀ facts₀ n set' ↔ history.OnRows udp c₀ facts₀ n set := by
  have back : UdpRowsExtEq (udpMemOf udp) set'.udp.udp set.udp.udp :=
    ⟨by rw [same_.sameFields], same_.countEq.symm, fun i => (same_.rowEq i).symm⟩
  exact ⟨fun after => after.same_rows (us' := set.udp) back, fun before => before.same_rows (us' := set'.udp) same_⟩

/-- While a report is owed no entry has a chosen source. -/
theorem PublicSourceHistory.OnRows.settled_of_owed {history : PublicSourceHistory} {set : Sockets}
    (initial : history.OnRows udp c₀ facts₀ n set)
    (owed : set.udp.udp.send_error ≠ none) : history.settled = history := by
  obtain ⟨_, q, tagged, st⟩ := initial
  have same_ : history.entries.map (·.settled) = history.entries := by
    refine (List.map_congr_left fun e he => ?_).trans (List.map_id _)
    have phase := st.body.queuedPhase e he
    cases e with
    | named _ | bootstrap _ | late _ _ => rfl
    | wildcard t =>
      obtain ⟨occ, pos, queued⟩ := t
      cases queued with
      | prepared _ => exact (owed phase.2.2.1).elim
      | _ => rfl
  unfold PublicSourceHistory.settled
  rw [same_]

/-- What the sockets say of the sources, in native fields, with no configuration. -/
theorem PublicSourceHistory.OnRows.native_checks {history : PublicSourceHistory} {set : Sockets}
    (initial : history.OnRows udp c₀ facts₀ n set) :
    (udpRowsOf udp).count set.udp.udp.rows = ok n ∧
    UdpTableChecksNative (udpMemOf udp) set.udp.udp ∧
    ∀ e ∈ history.entries, e.check? = none ∨ ∃ sc, e.check? = some sc ∧
      UdpSourceNative (udpMemOf udp).AddressListInst (udpSourceHost set.udp.udp) e.occ sc := by
  obtain ⟨_, q, tagged, st⟩ := initial
  refine ⟨st.body.count, (udpTableChecks_native_iff st.body.config st.body.bootstrapMode).mp st.checks, fun e he => ?_⟩
  have phase := st.body.queuedPhase e he
  cases carried : e.check? with
  | none => exact .inl rfl
  | some sc => exact .inr ⟨sc, rfl, PublicSourceEntry.QueuedPhase.native st.body.config phase sc carried⟩

#print axioms PublicSourceState.framed
#print axioms PublicSourceHistory.OnRows.framed
#print axioms PublicSourceHistory.OnRows.framed_same
#print axioms publicSource_on_rows_iff
#print axioms PublicSourceHistory.OnRows.native_checks

end StackGlue.Poll
