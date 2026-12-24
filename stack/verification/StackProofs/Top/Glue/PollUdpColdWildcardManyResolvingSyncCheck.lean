import StackProofs.Top.Glue.PollUdpColdWildcardManyCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingTable

/-! # The source check and `unblocked` on a table without its lookups

Neither call reads or writes a wait, so each does the same to both tables. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSk (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The native check of a socket is the same whatever its wait. -/
private theorem check_source_wait {mem : memory.Memory UM U P Rows Addr} {sock sock' : Socket U P}
    {s4 : U32} {s6 : U128} {ad : Addr} (w : WaitV6)
    (run : socketCheckSource mem sock s4 s6 ad = ok sock') :
    socketCheckSource mem { sock with wait_v6 := w } s4 s6 ad = ok { sock' with wait_v6 := w } := by
  unfold socketCheckSource Socket.check_source at run ⊢
  obtain ⟨⟨o, c4, c6⟩, checks, run⟩ := Library.bind_ok_inv run
  obtain ⟨tx, queue, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  dsimp only at checks ⊢
  rw [checks, Std.bind_ok, Std.uncurry_apply_pair, Std.uncurry_apply_pair]
  rw [queue, Std.bind_ok]

/-- The checked socket's wait is the old one. -/
theorem UdpSocketChecked.wait {mem : memory.Memory UM U P Rows Addr} {s4 : U32} {s6 : U128}
    {a : UdpEffect.AddressLists} {sock sock' : Socket U P} (h : UdpSocketChecked mem s4 s6 a sock sock') :
    sock'.wait_v6 = sock.wait_v6 := by rw [h.fields]

/-- The native source check, carried to the table without the lookups. -/
theorem UdpLookupsCleared.checked {mem : memory.Memory UM U P Rows Addr} (law : RowsLawful (uRowsSk mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState} {a : UdpEffect.AddressLists} {n : Usize}
    (cleared : UdpLookupsCleared mem lookups s p) (count : (uRowsSk mem).count s.rows = ok n)
    (table : UdpTableChecked mem a s s') :
    ∃ p', UdpTableChecked mem a p p' ∧ UdpLookupsCleared mem lookups s' p' := by
  obtain ⟨rowsP, rfl⟩ : ∃ rowsP, p = { s with rows := rowsP } := ⟨_, cleared.frame⟩
  obtain ⟨p', cleared'⟩ := UdpLookupsCleared.exists_ (udpRowsOkOfLawful law) (table.count.trans count) (lookups := lookups)
    fun i sock' some_ read => by
      obtain ⟨sock, here, one⟩ := table.back law read
      rw [one.wait]; exact cleared.waits i sock some_ here
  refine ⟨p', ⟨?_, (cleared'.count.trans table.count).trans cleared.count.symm,
    fun i none_ => cleared'.none_fwd (table.empty i (cleared.none_back none_)), fun i sockP read => ?_⟩, cleared'⟩
  · have a := cleared'.frame
    rw [table.fields] at a; exact a
  · obtain ⟨sock, here, rfl⟩ := cleared.back read
    obtain ⟨sock', run, there, one⟩ := table.row i sock here
    obtain ⟨w, eq⟩ : ∃ w, (lookups i).clear sock = { sock with wait_v6 := w } ∧
        (lookups i).clear sock' = { sock' with wait_v6 := w } := by
      cases lookups i with
      | none => exact ⟨sock.wait_v6, rfl, by rw [← one.wait]; rfl⟩
      | resolving _ | failed _ => exact ⟨.None, rfl, rfl⟩
    refine ⟨_, ?_, cleared'.fwd there, ?_⟩
    · rw [eq.1, eq.2]; exact check_source_wait w run
    · rw [eq.1, eq.2]
      refine ⟨?_, one.entries⟩
      conv_lhs => rw [one.fields]

/-- Native `unblocked` on both tables. -/
theorem UdpLookupsCleared.unblocked {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsSk mem))
    {lookups : ColdWildcardLookups} {s s' p : UdpState} {n : Usize}
    (cleared : UdpLookupsCleared mem lookups s p) (count : (uRowsSk mem).count s.rows = ok n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok s') :
    UdpUnblocked mem s s' ∧
    ∃ p', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem p = ok p' ∧
      UdpLookupsCleared mem lookups s' p' := by
  obtain ⟨read, all⟩ := udp_unblocked_of_run rows count run
  have countP : (uRowsSk mem).count p.rows = ok n := cleared.count.trans count
  obtain ⟨p', runP⟩ : ∃ p', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem p =
      ok p' := by
    unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
    split
    · obtain ⟨_, clear⟩ := clear_deferred_loop_spec mem rows n n.val 0#usize p.rows (by simp) (by simp) countP
      unfold Udp.clear_deferred
      simp only [countP, Std.bind_ok, clear.loop]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨readP, _⟩ := udp_unblocked_of_run rows countP runP
  have sameAt : p.deferred_at = s.deferred_at := by rw [cleared.frame]
  refine ⟨read, p', runP, ?_, readP.count.trans (cleared.count.trans read.count.symm), fun i => ?_,
    fun i sock some_ here => ?_⟩
  · have a := read.fields
    have b := readP.fields
    rw [cleared.frame] at b
    rw [b, a]
  · obtain ⟨o, _, acc⟩ := rows.law.agree s.rows i
    rw [readP.row, cleared.row, read.row, sameAt, acc.row]
    cases o with
    | none => simp
    | some sock => cases lookups i <;> simp [ColdWildcardLookup.clear]
  · obtain ⟨old, there, rfl⟩ := all.back here
    exact cleared.waits i old some_ there

#print axioms UdpLookupsCleared.checked
#print axioms UdpLookupsCleared.unblocked

end StackGlue.Poll
