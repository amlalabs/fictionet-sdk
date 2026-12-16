import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalSyncAll

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem filter_at_prefix_rank {A : Type} (test : A → Bool) {xs : List A} {i : Nat} {a : A}
    (read : xs[i]? = some a) (passes : test a = true) :
    (xs.filter test)[((xs.take i).filter test).length]? = some a := by
  induction xs generalizing i with
  | nil => simp at read
  | cons head tail ih =>
    cases i with
    | zero =>
      obtain rfl : head = a := Option.some.inj read
      simp [passes]
    | succ i =>
      have rest := ih (i := i) read
      cases h : test head <;> simpa [h, List.filter_cons] using rest

private theorem filter_prefix_rank_lt {A : Type} (test : A → Bool) {xs : List A} {i j : Nat} {a : A}
    (before : i < j) (read : xs[i]? = some a) (passes : test a = true) :
    ((xs.take i).filter test).length < ((xs.take j).filter test).length := by
  induction xs generalizing i j with
  | nil => simp at read
  | cons head tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain rfl : head = a := Option.some.inj read
        simp [passes]
      | succ i =>
        have rest := ih (i := i) (j := j) (Nat.lt_of_succ_lt_succ before) read
        cases h : test head <;> simpa [h, List.filter_cons] using rest

/-- The number of earlier native removals from this row in one sync. -/
def publicSourceDropRowRank (drops : List PublicSourceDrop) (slot : Usize) (turn : Nat) : Nat :=
  (publicSourceDropsAt (drops.take turn) slot).length

theorem publicSourceDropsAt_of_turn {drops : List PublicSourceDrop} {turn : Nat} {d : PublicSourceDrop}
    (atTurn : drops[turn]? = some d) :
    (publicSourceDropsAt drops d.slot)[publicSourceDropRowRank drops d.slot turn]? = some d :=
  filter_at_prefix_rank (fun (t : PublicSourceDrop) => decide (t.slot = d.slot)) atTurn (by simp)

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- In the exact native pre- and post-size pull trace, each chronological
removal answers at its own turn, after the original report slot if occupied. -/
theorem PublicSourceSynced.sync_report_turn_ordinal
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState (udpMemOf udp) c₀ facts₀ n ss.udp.udp history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {turn : Nat} {d : PublicSourceDrop} (atTurn : (pre ++ post)[turn]? = some d) :
    ∃ (id : Nat) (addrs' : Addr) (uPre uSized uDrained uChecked : Udp UM U P Rows Addr)
      (tMtu : fictionet_layer_tcp.Tcp TM B G C O),
      PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger d.slot
        (publicSourceDropRowRank (pre ++ post) d.slot turn) d id ∧
      RetainedUdpSyncReportReceipt tcp udp s ss ss' addrs' uPre uSized uDrained uChecked tMtu
        (udpSlotReports ss.udp.udp ++ pre.map (·.report)) (post.map (·.report)) ∧
      ((udpSlotReports ss.udp.udp ++ pre.map (·.report)) ++ post.map (·.report))[(udpSlotReports ss.udp.udp).length + turn]? = some d.report := by
  obtain ⟨id, found⟩ := synced.drop_ordinal state aligned (publicSourceDropsAt_of_turn atTurn)
  obtain ⟨addrs', uPre, uSized, uDrained, uChecked, tMtu, _, _, _, _, _, _, receipt, _⟩ := synced.stages
  refine ⟨id, addrs', uPre, uSized, uDrained, uChecked, tMtu, found, receipt, ?_⟩
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, ← List.map_append,
    List.getElem?_map, atTurn]
  rfl

/-- The same ordinal cannot report two removals at distinct chronological
native turns, even if the resulting report codes and datagram bytes agree. -/
theorem PublicSourceSynced.sync_report_turn_ordinal_injective
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s : iface.InterfaceOf R MB} {ss ss' : Sockets} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {history : PublicSourceHistory} {pre post : List PublicSourceDrop} {esPre esPost : List RetainedUdpEvent}
    {oldAddrs : UdpEffect.AddressLists}
    (synced : PublicSourceSynced tcp udp s ss ss' c₀ facts₀ n history pre post esPre esPost oldAddrs)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {left right id : Nat} {a b : PublicSourceDrop}
    (atLeft : (pre ++ post)[left]? = some a) (atRight : (pre ++ post)[right]? = some b)
    (ordinalA : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger a.slot
      (publicSourceDropRowRank (pre ++ post) a.slot left) a id)
    (ordinalB : PublicUdpSyncDropOrdinal udp ss c₀ q tagged history ledger b.slot
      (publicSourceDropRowRank (pre ++ post) b.slot right) b id) :
    left = right := by
  obtain ⟨_, sameRank, rfl⟩ := synced.drop_ordinal_injective
    (publicSourceDropsAt_of_turn atLeft) (publicSourceDropsAt_of_turn atRight) ordinalA ordinalB
  rcases Nat.lt_trichotomy left right with earlier | sameTurn | later
  · have rankLt := filter_prefix_rank_lt (fun d => decide (d.slot = a.slot)) earlier atLeft (by simp)
    exact (Nat.ne_of_lt rankLt sameRank).elim
  · exact sameTurn
  · have rankLt := filter_prefix_rank_lt (fun d => decide (d.slot = a.slot)) later atRight (by simp)
    exact (Nat.ne_of_lt rankLt sameRank.symm).elim

#print axioms publicSourceDropsAt_of_turn
#print axioms PublicSourceSynced.sync_report_turn_ordinal
#print axioms PublicSourceSynced.sync_report_turn_ordinal_injective

end StackGlue.Poll
