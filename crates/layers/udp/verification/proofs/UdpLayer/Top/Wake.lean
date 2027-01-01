import UdpLayer.Lemmas.QueueEntries
import UdpLayer.Step.Wake
import UdpLayer.Top.RowsOk

/-! # When UDP asks for its next poll

At once while it holds a datagram it may send (`wake_ready`, `wake_now`), never while it holds none (`wake_idle`), and otherwise at
the end of the times (`wake_far`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage UdpLayerSim

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

section

variable (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s : Udp X M P R AD} {n : Usize}
  (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)

include rows count

/-- A datagram is queued that does not wait: the wake is 0. -/
theorem wake_ready {i : Usize} {sock : Socket M P} (busy : BusyRow mem s.rows n i sock)
    (free : sock.waiting.val < sock.tx.len.val) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64 :=
  UdpLayerSim.wake_ready mem (rows_ok rows) count ⟨busy.lt, sock, busy.row, free⟩

/-- A wake of 0 is for a datagram that does not wait. -/
theorem wake_now (call : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok 0#u64) :
    ∃ i sock, BusyRow mem s.rows n i sock ∧ sock.waiting.val < sock.tx.len.val := by
  by_contra none_
  refine UdpLayerSim.wake_later mem (rows_ok rows) count (fun i sock inside read => Nat.le_of_not_lt fun more => ?_) call
  exact none_ ⟨i, sock, ⟨inside, read, fun empty => by simp [empty] at more⟩, more⟩

/-- Nothing is queued to send: UDP asks for no poll. -/
theorem wake_idle (idle : NoneQueued mem s.rows n) :
    Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok core.num.U64.MAX := by
  obtain ⟨w, call, wakes⟩ := wake_spec mem (rows_ok rows) count
  cases wakes with
  | ready free =>
    obtain ⟨inside, sock, read, more⟩ := free
    rw [idle _ sock inside read] at more
    exact (Nat.not_lt_zero _ more).elim
  | quiet => exact call
  | deferred _ _ answer =>
    cases answer with
    | none => exact call
    | some busy => exact (busy.nonempty (idle _ _ busy.lt busy.row)).elim

/-- A wake that is not at once is at the end of the times. -/
theorem wake_far {w : U64}
    (call : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.wake mem s = ok w) (later : w ≠ 0#u64) :
    U64.max - 1 ≤ w.val := by
  obtain ⟨_, again, wakes⟩ := wake_spec mem (rows_ok rows) count
  obtain rfl := Library.ok_inj (again.symm.trans call)
  have top : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
  cases wakes with
  | ready => exact absurd rfl later
  | quiet => omega
  | deferred _ _ answer => cases answer <;> omega

end

/-- A queue that holds a datagram is not empty. -/
theorem queue_busy {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)} {q : Queue M P}
    {e : Meta} {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : UdpQueue.View refM refP q (e :: es) met pay) :
    q.len ≠ 0#usize := by
  intro none_
  have := view.len
  rw [none_] at this
  simp at this

#print axioms wake_ready
#print axioms wake_idle
#print axioms wake_far
#print axioms queue_busy

end UdpLayerTop
