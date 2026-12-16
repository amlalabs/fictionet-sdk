import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # The queued datagrams across a permission and its end

The same datagrams stay queued at the same rows and indexes with the same octets.
Only a new permission changes a check, and only on its own port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "memOf" udp => sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp
local notation "rowsOf" udp => memory.Memory.fictionet_corelayerRowsSelf_RowsSocketInst (sockets.UdpMemory.fictionet_layer_udpmemoryMemoryInst udp)

theorem BootstrapUdpTracked.permittedOn_occ (port : U16) (t : BootstrapUdpTracked) :
    (t.permittedOn port).occ = t.occ ∧ (t.permittedOn port).pos = t.pos := by
  unfold BootstrapUdpTracked.permittedOn
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The native rewrite of an entry is the one of its record. -/
theorem BootstrapUdpEntry.revoked {t : BootstrapUdpTracked} {pay : List U8} {m : Meta} (port : U16)
    (entry : BootstrapUdpEntry t.occ t.check pay m) :
    BootstrapUdpEntry t.occ (t.permittedOn port).check pay (revokeMeta port m) := by
  unfold BootstrapUdpTracked.permittedOn revokeMeta
  have was := entry.entryEq
  rcases entry.checkOf with check | check
  · rw [check] at was
    simp only [check, was]
    split
    · exact { entry with checkOf := .inr rfl, entryEq := rfl }
    · rw [check] at entry; simp only [check]; exact entry
  · rw [check] at was
    simp only [check, was]
    rw [check] at entry; exact entry

/-- An entry that was not queued under a permission is not rewritten. -/
theorem revokeMeta_other {m : Meta} (port : U16) (other : ¬ IsBootstrapMeta m) : revokeMeta port m = m := by
  unfold revokeMeta
  split
  · rename_i sp tos ttl df is_
    exact (other ⟨sp, .Unspecified, tos, ttl, df, is_, .inl rfl⟩).elim
  · rfl

/-- The records after `permit_ipv4_bootstrap`: the same, or after a new permission
each one on its port revoked. -/
theorem UdpPermitCall.table {udp : sockets.UdpMemory UM UE U P Rows Addr} (storage : UdpStorageLaws (memOf udp))
    {before after : Sockets} {handle : sockets.UdpHandle}
    {answer : core.result.Result Unit sockets.udp.BootstrapError} {n : Usize} {entries : List BootstrapUdpTracked}
    (call : UdpPermitCall udp before handle answer after)
    (table : BootstrapUdpTable (memOf udp) n before.udp.udp entries) :
    (BootstrapUdpTable (memOf udp) n after.udp.udp entries ∧
        UdpSplitRowsSame udp before.udp.udp.rows after.udp.udp.rows) ∨
      ∃ slot row, answer = .Ok () ∧ UdpMayPermit (memOf udp) before.udp.udp slot row ∧ row.bootstrap = .Off ∧
        sockets.udp.UdpSockets.row_of udp before.udp handle = ok (.Ok slot) ∧
        UdpRowsRechecked (memOf udp) (revokeMeta row.port) before.udp.udp.rows after.udp.udp.rows ∧
        BootstrapUdpTable (memOf udp) n after.udp.udp (entries.map (·.permittedOn row.port)) := by
  cases call with
  | invalidHandle _ => exact .inl ⟨table, rfl, fun _ => rfl⟩
  | refused _ _ => exact .inl ⟨table, rfl, fun _ => rfl⟩
  | again _ _ _ rows _ frame =>
    refine .inl ⟨?_, rows⟩
    have kept := table.recheck storage.rows (u' := after.udp.udp) (f := id) (g := id)
      (.of_same rows.count rows.rows) (by rw [frame]) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ h => h) (fun _ h => h)
      (fun _ => ⟨rfl, rfl⟩) (fun i old new was now held => .inl (by
        obtain rfl := Option.some.inj (Library.ok_inj (((rows.rows i).trans was).symm.trans now)); exact held))
    rwa [List.map_id] at kept
  | @fresh _ slot n' row revoked tx named may off count revoke rows _ frame =>
    obtain ⟨kept, boots⟩ := udpRowsRechecked_of_fresh storage count revoke rows
    refine .inr ⟨slot, row, rfl, may, off, named, kept, ?_⟩
    refine table.recheck storage.rows kept (by rw [frame]) (BootstrapUdpTracked.permittedOn_occ row.port)
      (fun t _ _ _ h => h.revoked row.port) (fun m is_ => ?_)
      (fun m => by rw [revokeMeta_rest]; exact ⟨rfl, rfl⟩) (fun i old new was now held => ?_)
    · by_contra not_
      rw [revokeMeta_other row.port not_] at is_
      exact not_ is_
    · by_cases here : i = slot
      · subst here
        obtain rfl := Option.some.inj (Library.ok_inj (may.read.symm.trans was))
        exact .inr ⟨may.on, may.port, may.every.1, may.every.2, may.alone⟩
      · rw [boots i old new was now, ite_eq_right here] at held
        exact .inl held

/-- `end_ipv4_bootstrap` keeps every record, its check included. -/
theorem UdpEndCall.table {udp : sockets.UdpMemory UM UE U P Rows Addr} (laws : RowsLawful (rowsOf udp)) {before after : Sockets}
    {handle : sockets.UdpHandle} {answer : core.result.Result Unit sockets.InvalidHandle} {n : Usize}
    {entries : List BootstrapUdpTracked} (call : UdpEndCall udp before handle answer after)
    (table : BootstrapUdpTable (memOf udp) n before.udp.udp entries) :
    BootstrapUdpTable (memOf udp) n after.udp.udp entries ∧
      UdpRowsRechecked (memOf udp) id before.udp.udp.rows after.udp.udp.rows := by
  cases call with
  | invalidHandle _ => exact ⟨table, .of_same rfl fun _ => rfl⟩
  | noRow _ _ _ frame =>
    have same_ : after.udp.udp = before.udp.udp := by rw [frame]
    rw [same_]; exact ⟨table, .of_same rfl fun _ => rfl⟩
  | @ended _ slot _ row _ rows _ frame =>
    have kept : UdpRowsRechecked (memOf udp) id before.udp.udp.rows after.udp.udp.rows := by
      refine ⟨rows.count, fun i h => ?_, fun i old h => ?_⟩
      · exact (rows.other i fun e => by subst e; cases Library.ok_inj (h.symm.trans rows.read)).trans h
      · by_cases here : i = slot
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (rows.read.symm.trans h))
          exact ⟨_, rows.wrote, rfl, fun es met pay v => ⟨met, by rw [List.map_id]; exact v⟩⟩
        · exact ⟨old, (rows.other i here).trans h, rfl, fun es met pay v => ⟨met, by rw [List.map_id]; exact v⟩⟩
    refine ⟨?_, kept⟩
    have done_ := table.recheck laws (u' := after.udp.udp) (g := id) kept (by rw [frame]) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ h => h) (fun _ h => h) (fun _ => ⟨rfl, rfl⟩) (fun i old new was now held => .inl (by
        by_cases here : i = slot
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (rows.wrote.symm.trans now))
          cases held
        · obtain rfl := Option.some.inj (Library.ok_inj (((rows.other i here).trans was).symm.trans now))
          exact held))
    rwa [List.map_id] at done_

end StackGlue.Poll
