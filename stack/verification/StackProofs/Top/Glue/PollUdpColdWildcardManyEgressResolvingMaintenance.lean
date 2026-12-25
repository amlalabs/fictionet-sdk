import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun
import StackProofs.Top.Glue.PollUdpColdWildcardManyOwingIngress
import StackProofs.Top.Glue.PollPublicEmptyRoutesClosedUdpSync

/-! # A waiting wildcard read from the sockets, and native `unblocked`

`unblocked` clears deferral marks and nothing else, so a wildcard goes on
waiting for its lookup until a later call consumes, fails or replaces it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The wildcard that waits on row `i`: the first entry of that native row, with
its occurrence, lookup, phase and the source it was last taken with. -/
theorem coldWildcardResolving_waiting_head {history : ColdWildcardResolvingHistory} {set : Sockets}
    (at_ : history.At udp c₀ facts₀ n set) {i : Usize} {hop : U64}
    (waits : (history.lookups i).hop? = some hop) :
    ∃ before after occ phase check source sock m rest met, ∃ pay : Slice U8,
      history.base.tracked = before ++ ⟨occ, 0, phase⟩ :: after ∧ occ.slot = i ∧ occ.family = .v6 ∧
      i.val < n.val ∧ phase.queuedCheck = some check ∧ .waits occ source hop ∈ history.log ∧
      udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        set.udp.udp.rows i = ok (some sock) ∧
      sock.wait_v6 = (history.lookups i).native ∧
      View udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
        udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock.tx (m :: rest) met pay ∧
      ColdWildcardEntryMatch occ check pay.val m ∧
      ∀ t ∈ before ++ after, t.occ.slot = i → 0 < t.pos := by
  obtain ⟨_, logged, _, _, st⟩ := at_
  have some_ : history.lookups i ≠ .none := fun h => by rw [h] at waits; cases waits
  obtain ⟨⟨occ, pos, phase⟩, member, rfl, rfl, source, log⟩ := logged i hop waits
  obtain ⟨inside, sock, read⟩ := st.body.present _ member
  obtain ⟨es, met, pay, tx⟩ := (st.body.fifo _ sock inside read).tx
  obtain ⟨m, check, at_, checked, entry⟩ := tx.wildcards _ member rfl
  have family : occ.family = .v6 := by
    obtain ⟨t, ht, slot, pos, family⟩ := st.body.lookupHead _ some_
    obtain ⟨_, _, at_', _, entry'⟩ := tx.wildcards t ht slot
    rw [pos] at at_'
    obtain rfl := Option.some.inj (at_'.symm.trans at_)
    have same_ := entry.localEq.symm.trans entry'.localEq
    rw [family] at same_
    cases fam : occ.family with
    | v6 => rfl
    | v4 => rw [fam] at same_; cases same_
  cases es with
  | nil => cases at_
  | cons m0 rest =>
    obtain rfl := Option.some.inj at_
    obtain ⟨before, after, split_⟩ := List.append_of_mem member
    refine ⟨before, after, occ, phase, check, source, sock, _, rest, met, pay, split_, rfl, family, inside, checked,
      log, read, st.body.waiting some_ read, tx.view, entry, ?_⟩
    have ordered := st.body.ordered
    rw [split_] at ordered
    exact coldWildcard_behind_head ordered rfl

/-- Native `unblocked` of the socket layer. Every waiting wildcard goes on
waiting, and the next `prepare` may choose it again. -/
theorem coldWildcardResolving_unblocked_of_run
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {before after : Sockets} {history : ColdWildcardResolvingHistory}
    (run : (socketUpper tcp udp).unblocked before = ok after)
    (initial : history.At udp c₀ facts₀ n before) :
    UdpUnblocked udp.fictionet_layer_udpmemoryMemoryInst before.udp.udp after.udp.udp ∧
    history.At udp c₀ facts₀ n after := by
  obtain ⟨count, logged, q, tagged, st⟩ := initial
  have rows := udpRowsOkOfLawful storage.rows
  have native := socket_unblock_udp_run tcp udp run
  obtain ⟨read, all⟩ := udp_unblocked_of_run rows st.body.count native
  refine ⟨read, (socket_unblocked_keeps_udp_count run).trans count, logged, q, tagged, ?_⟩
  obtain ⟨p, cleared, stP⟩ := st.ready rows
  -- The same call on the table without the lookups.
  obtain ⟨p', nativeP⟩ : ∃ p', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      udp.fictionet_layer_udpmemoryMemoryInst p = ok p' := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    split
    · obtain ⟨_, clear⟩ := clear_deferred_loop_spec udp.fictionet_layer_udpmemoryMemoryInst rows n n.val 0#usize
        p.rows (by simp) (by simp) stP.body.count
      unfold Udp.clear_deferred
      simp only [stP.body.count, Std.bind_ok, clear.loop]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨readP, _, _, error, body⟩ := stP.body.unblocked storage.rows nativeP
  have sameAt : p.deferred_at = before.udp.udp.deferred_at := by rw [cleared.frame]
  have stP' : ColdWildcardManyOwingState udp.fictionet_layer_udpmemoryMemoryInst c₀ facts₀ n p' _ _ q tagged _ _ :=
    ⟨stP.run, stP.kept, body,
      fun empty => stP.slotSound (error.1.symm.trans empty)⟩
  have cleared' : UdpLookupsCleared udp.fictionet_layer_udpmemoryMemoryInst history.lookups after.udp.udp p' := by
    refine ⟨?_, readP.count.trans (cleared.count.trans read.count.symm), fun i => ?_, fun i sock some_ here => ?_⟩
    · have a := read.fields
      have b := readP.fields
      rw [cleared.frame] at b
      rw [b, a]
    · obtain ⟨o, _, acc⟩ := rows.law.agree before.udp.udp.rows i
      rw [readP.row, cleared.row, read.row, sameAt, acc.row]
      cases o with
      | none => simp
      | some sock => cases history.lookups i <;> simp [ColdWildcardLookup.clear]
    · obtain ⟨old, there, rfl⟩ := all.back here
      exact st.body.waiting (sock := old) some_ there
  have sameError : after.udp.udp.send_error = before.udp.udp.send_error := by rw [read.fields]
  exact stP'.of_ready rows cleared' st.body.lookupHead fun empty => st.lookupSound (sameError.symm.trans empty)

#print axioms coldWildcardResolving_waiting_head
#print axioms coldWildcardResolving_unblocked_of_run

end StackGlue.Poll
