import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingOutcome
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollActiveUdpSocketRetainedOps

/-! # Public UDP calls while IPv6 lookups are active: the frames

- `UdpRowWritten`: a call read one row and wrote it back changed.
- `UdpLookupsCleared.row_written`: the same write on the table without lookups.
- `ColdWildcardResolvingHistory.At.same_rows`: a call after which every row reads
  the same keeps the whole history, every lookup included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Frame

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsAf (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- From `before` to `after` row `slot` went from `row` to `row'`. Every other
row and every other UDP field is the same. -/
structure UdpRowWritten (mem : memory.Memory UM U P Rows Addr) (before after : UdpState) (slot : Usize)
    (row row' : Socket U P) : Prop where
  fields : after = { before with rows := after.rows }
  count : (uRowsAf mem).count after.rows = (uRowsAf mem).count before.rows
  read : (uRowsAf mem).row before.rows slot = ok (some row)
  written : (uRowsAf mem).row after.rows slot = ok (some row')
  other : ∀ j, j ≠ slot → (uRowsAf mem).row after.rows j = (uRowsAf mem).row before.rows j

theorem UdpRowWritten.of_native {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsLawful (uRowsAf mem)) {s : UdpState} {slot : Usize} {row : Socket U P}
    {back : Option (Socket U P) → Rows} (read : (uRowsAf mem).row s.rows slot = ok (some row))
    (access : (uRowsAf mem).row_mut s.rows slot = ok (some row, back)) (row' : Socket U P) :
    UdpRowWritten mem s { s with rows := back (some row') } slot row row' := by
  obtain ⟨count, rows⟩ := laws.2.1 s.rows slot row back access row'
  exact ⟨rfl, count, read, by rw [rows]; simp, fun j other => by rw [rows]; simp [other]⟩

/-- No row's lookup changed. -/
theorem UdpRowWritten.waits {mem : memory.Memory UM U P Rows Addr} {before after : UdpState} {slot : Usize}
    {row row' : Socket U P} (w : UdpRowWritten mem before after slot row row')
    (wait : row'.wait_v6 = row.wait_v6) {i : Usize} {old new : Socket U P}
    (read : (uRowsAf mem).row before.rows i = ok (some old))
    (read' : (uRowsAf mem).row after.rows i = ok (some new)) : new.wait_v6 = old.wait_v6 := by
  by_cases here : i = slot
  · subst here
    obtain rfl := Option.some.inj (Library.ok_inj (w.read.symm.trans read))
    obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans read'))
    exact wait
  · obtain rfl := Option.some.inj (Library.ok_inj ((w.other i here).symm.trans read' |>.symm.trans read))
    rfl

/-- The same write on the table with the lookups taken off. -/
theorem UdpLookupsCleared.row_written {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsAf mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState} {slot : Usize} {row row' : Socket U P}
    (cleared : UdpLookupsCleared mem lookups s p) (w : UdpRowWritten mem s s' slot row row')
    (wait : row'.wait_v6 = row.wait_v6) :
    ∃ p', UdpLookupsCleared mem lookups s' p' ∧
      UdpRowWritten mem p p' slot ((lookups slot).clear row) ((lookups slot).clear row') := by
  have readP := cleared.fwd w.read
  obtain ⟨_, back, access⟩ := laws.law.agree p.rows slot
  obtain rfl := Library.ok_inj (access.row.symm.trans readP)
  have write := laws.law.write p.rows slot _ back access.row_mut ((lookups slot).clear row')
  refine ⟨{ p with rows := back (some ((lookups slot).clear row')) },
    ⟨?_, (write.count.trans cleared.count).trans w.count.symm, fun i => ?_, fun i sock some_ read => ?_⟩,
    ⟨rfl, write.count, readP, by rw [write.rows]; simp, fun j other => by rw [write.rows]; simp [other]⟩⟩
  · rw [cleared.frame, w.fields]
  · change (uRowsAf mem).row (back _) i = _
    rw [write.rows]
    by_cases here : i = slot
    · subst here; rw [w.written]; simp
    · rw [w.other i here, ite_eq_right here]; exact cleared.row i
  · by_cases here : i = slot
    · subst here
      obtain rfl := Option.some.inj (Library.ok_inj (w.written.symm.trans read))
      exact wait.trans (cleared.waits _ _ some_ w.read)
    · exact cleared.waits i sock some_ ((w.other i here).symm.trans read)

/-- Every row reads the same, so the table is the same. -/
theorem ColdWildcardManyResolvingBody.same_rows {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsAf mem)) {c : Cfg} {s s' : UdpState} {q : Udp.Host.RunWithResolution}
    {ups : List Up'} {n : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    {tracked : List ColdWildcardTracked} {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (b : ColdWildcardManyResolvingBody mem c s q ups n tagged tracked lookups refusal)
    (same_ : UdpRowsExtEq mem s s') :
    ColdWildcardManyResolvingBody mem c s' q ups n tagged tracked lookups refusal := by
  rw [same_.sameFields]
  refine b.with_waits ⟨same_.countEq, fun i => ?_⟩ (fun i sock read top => ?_)
    (fun i old sock read read' _ => ?_) b.lookupHead
  · obtain ⟨o, _, access⟩ := laws.law.agree s.rows i
    cases o with
    | none => exact .inl ⟨access.row, (same_.rowEq i).trans access.row⟩
    | some sock => exact .inr ⟨sock, sock.wait_v6, access.row, (same_.rowEq i).trans access.row⟩
  · have read := (same_.rowEq i).symm.trans read
    obtain ⟨t, ht, rfl, pos⟩ := coldWildcardAt_iff.mp top
    have inside := (b.present t ht).1
    have nonempty : sock.tx.len ≠ 0#usize := fun empty => by
      obtain ⟨es, met, pay, tx⟩ := (b.fifo _ sock inside read).tx
      obtain ⟨m, _, at_, _, _⟩ := tx.wildcards t ht rfl
      have len := tx.view.len
      rw [pos] at at_
      rw [empty] at len
      cases es with
      | nil => cases at_
      | cons _ _ => simp at len
    have head := b.heads _ sock inside read nonempty
    rwa [ite_eq_left top] at head
  · rw [Option.some.inj (Library.ok_inj (((same_.rowEq i).symm.trans read').symm.trans read))]

theorem ColdWildcardManyResolvingState.same_rows {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsAf mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {u u' : UdpState}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {lookups : ColdWildcardLookups}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : ColdWildcardManyResolvingState mem c₀ facts₀ n u l h q tagged tracked lookups refusal)
    (same_ : UdpRowsExtEq mem u u') :
    ColdWildcardManyResolvingState mem c₀ facts₀ n u' l h q tagged tracked lookups refusal := by
  have error : u'.send_error = u.send_error ∧ u'.send_error_at = u.send_error_at := by
    rw [same_.sameFields]; exact ⟨rfl, rfl⟩
  exact ⟨st.run, st.kept, by rw [error.1, error.2]; exact st.notUnfit, st.body.same_rows laws same_,
    fun free => st.slotSound (error.1.symm.trans free), fun free => st.lookupSound (error.1.symm.trans free)⟩

end Frame

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- Every row reads the same after the call, so the same history describes the
returned sockets: the same runs, trackers, lookups and refusal. -/
theorem ColdWildcardResolvingHistory.At.same_rows {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws (udpMemOf udp)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : ColdWildcardResolvingHistory} {set : Sockets} {us' : UdpSocks}
    (initial : history.At udp c₀ facts₀ n set) (count : us'.count = set.udp.count)
    (same_ : UdpRowsExtEq (udpMemOf udp) set.udp.udp us'.udp) :
    history.At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  exact ⟨count.trans named, logged, q, tagged, st.same_rows (udpRowsOkOfLawful storage.rows) same_⟩

/-- The history reads the UDP state and the number of sockets, and no entry. -/
theorem ColdWildcardResolvingHistory.At.same_udp {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory} {set : Sockets}
    {us' : UdpSocks} (initial : history.At udp c₀ facts₀ n set) (count : us'.count = set.udp.count)
    (same_ : us'.udp = set.udp.udp) : history.At udp c₀ facts₀ n { set with udp := us' } := by
  obtain ⟨named, logged, q, tagged, st⟩ := initial
  exact ⟨count.trans named, logged, q, tagged, by rw [same_]; exact st⟩

theorem ColdWildcardResolvingHistory.At.reaches_self {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize} {history : ColdWildcardResolvingHistory} {set : Sockets}
    (at_ : history.At udp c₀ facts₀ n set) : history.Reaches udp c₀ facts₀ n set :=
  ⟨history, .empty, [], at_, (ColdWildcardEgressEvents.append_empty _).symm, (List.append_nil _).symm⟩

#print axioms UdpLookupsCleared.row_written
#print axioms ColdWildcardResolvingHistory.At.same_rows

end StackGlue.Poll
