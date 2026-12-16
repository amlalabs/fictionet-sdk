import StackProofs.Top.Glue.PollPublicActiveUdpWakeScan
import StackProofs.Top.Glue.PollPublicClockContextObservationsWake
import StackProofs.Top.Glue.PollPublicUdpLifecycleOccupancy

/-! # The UDP half of the socket set's wake

The socket set asks the UDP layer only while its occupancy is not zero. A
closing row still counts, so the occupancy is the named and the leaving rows,
not the number of physical rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The deadline the socket set takes for UDP, as it reads it. -/
def udpFacadeWake (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) : Result U64 :=
  if ss.udp.count > 0#usize then udpLayerWake udp ss else ok core.num.U64.MAX

/-- The branch the socket set takes for UDP, and its answer. -/
inductive UdpFacadeBranch (udp : sockets.UdpMemory UM UE U P Rows Addr) (ss : Socks) (wake : U64) : Prop where
  | asked (occupied : 0 < ss.udp.count.val) (layer : udpLayerWake udp ss = ok wake)
      (answer : UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp wake)
  | skipped (unoccupied : ss.udp.count = 0#usize) (isMax : wake = core.num.U64.MAX)
      (empty : ∀ i sock, ¬ UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock)

/-- At any occupied table, the socket set's read of UDP returns, and skipping the
layer gives the answer the layer would give. -/
theorem udp_facade_wake (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    {ss : Socks} {capacity : Usize} (table : UdpSocketOccupiedTable udp ss.udp capacity) :
    ∃ wake, udpFacadeWake udp ss = ok wake ∧ udpLayerWake udp ss = ok wake ∧
      UdpFacadeBranch udp ss wake ∧
      UdpWakeAnswer udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp wake := by
  obtain ⟨wake, layer, answer⟩ := udp_wake_answer udp.fictionet_layer_udpmemoryMemoryInst rowsLaw table.rowCount
  unfold udpFacadeWake
  by_cases occupied : ss.udp.count > 0#usize
  · exact ⟨wake, by rw [ite_eq_left occupied]; exact layer, layer, .asked occupied layer answer, answer⟩
  · have zero : ss.udp.count = 0#usize := UScalar.eq_of_val_eq (by
      have : ¬ (0#usize : Usize).val < ss.udp.count.val := occupied
      have : (0#usize : Usize).val = 0 := rfl
      omega)
    have empty : ∀ i sock, ¬ UdpTxRow udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows i sock := by
      intro i sock tx
      by_cases inside : i < capacity
      · exact tx.queued (table.physically_empty_of_zero_count zero i sock inside tx.row)
      · have past := rowsLaw.2.2.1 ss.udp.udp.rows capacity i table.rowCount (by scalar_tac)
        rw [tx.row] at past
        cases Library.ok_inj past
    obtain rfl := answer.max_iff.mpr empty
    exact ⟨_, by rw [ite_eq_right occupied], layer, .skipped zero rfl empty, answer⟩

/-- The whole native wake of the socket set: the least of the TCP deadline and
the UDP deadline, each read through its own branch. -/
theorem socket_set_wake_active (tcp : sockets.TcpMemory TM TE B G C O)
    (udp : sockets.UdpMemory UM UE U P Rows Addr) {ss : Socks} {tcpWake udpWake : U64}
    (tcpIdle : ss.tcp.count = 0#usize → ss.tcp.pending = false → tcpHostWake tcp ss = ok core.num.U64.MAX)
    (tcpRead : tcpHostWake tcp ss = ok tcpWake) (udpRead : udpFacadeWake udp ss = ok udpWake) :
    sockets.upper.SocketSet.wake tcp udp ss = ok (if tcpWake < udpWake then tcpWake else udpWake) := by
  have isZero {n : Usize} (none_ : ¬ n > 0#usize) : n = 0#usize := UScalar.eq_of_val_eq (by
    have : ¬ (0#usize : Usize).val < n.val := none_
    have : (0#usize : Usize).val = 0 := rfl
    omega)
  have udpPart : (if ss.udp.count > 0#usize then ok udpWake else ok core.num.U64.MAX) = ok udpWake := by
    by_cases occupied : ss.udp.count > 0#usize
    · rw [ite_eq_left occupied]
    · unfold udpFacadeWake at udpRead
      rw [ite_eq_right occupied] at udpRead ⊢
      exact udpRead
  unfold udpFacadeWake udpLayerWake at udpRead
  unfold sockets.upper.SocketSet.wake sockets.tcp.TcpSockets.live facade.select_transport_wake
  by_cases live : (ss.tcp.count > 0#usize || ss.tcp.pending) = true
  · have chosen : (ss.tcp.count > 0#usize || core.convert.num.FromUsizeBool.from ss.tcp.pending > 0#usize) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at live ⊢
      rcases live with named | pending
      · exact .inl named
      · rw [pending]; exact .inr (by decide)
    unfold tcpHostWake at tcpRead
    simp only [live, ↓reduceIte, tcpRead, Std.bind_ok, uncurry_apply_pair, udpRead, lift, chosen, udpPart]
    split <;> rfl
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at live
    have zero := isZero live.1
    obtain rfl := Library.ok_inj ((tcpIdle zero live.2).symm.trans tcpRead)
    have skipped : ¬ core.convert.num.FromUsizeBool.from false > 0#usize := by decide
    simp only [zero, live.2, show ¬ (0#usize > 0#usize) by decide, decide_false, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, Std.bind_ok, uncurry_apply_pair, udpRead, lift, skipped, udpPart]
    split <;> rfl

#print axioms udp_facade_wake
#print axioms socket_set_wake_active

end StackGlue.Poll
