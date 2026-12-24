import StackProofs.Top.Accept.ReadsTcpStatusRow

/-! # The status of a TCP socket: what waits to be read

The fields `canRecv` and `ready` of `TcpStatusOf`, for a socket that names a connection, in the text of the
fields. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records} {handle : sockets.TcpHandle} {nm : TcpName}
  {entry : sockets.TcpEntry} {row : fictionet_layer_tcp.conn.Conn p.B p.G} {status : sockets.tcp.TcpStatus}

/-- "Octets ready to read": as many as a RECEIVE may give, and no more. -/
theorem tcpStatus_ready (stands : StandsWith codeOffsets s n before m g r)
    (hasNm : g.nm handle = some nm) (seen : TcpSeen p before g handle nm entry row status) :
    (status.recv_queue = 0#usize ↔ status.can_recv = false) ∧ ∀ nm, g.nm handle = some nm →
      (∀ octets, Receivable codeOffsets s r nm octets → octets.length ≤ status.recv_queue.val) ∧
      (status.recv_queue ≠ 0#usize → ∃ octets, octets.length = status.recv_queue.val ∧
        Receivable codeOffsets s r nm octets) := by
  refine ⟨tcpStatus_ready_empty seen.said, fun nm' hasNm' => ?_⟩
  obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  have owns := stands.program.row_owns stands.table hasNm
  obtain ⟨first, second, run, total⟩ := seen.runs stands
  refine ⟨fun octets may => ?_, fun some_ => ⟨first.val ++ second.val, total, ?_⟩⟩
  · exact total ▸ (readable_prefix_of_receivable rel owns run may).length_le
  · refine receivable_of_readable rel run (List.prefix_refl _) fun none_ => some_ ?_
    rw [none_] at total
    exact UScalar.eq_of_val_eq total.symm

/-- "Octets are ready to read." -/
theorem tcpStatus_canRecv (stands : StandsWith codeOffsets s n before m g r)
    (hasNm : g.nm handle = some nm) (seen : TcpSeen p before g handle nm entry row status) :
    status.can_recv = true ↔ ∃ nm, g.nm handle = some nm ∧ ¬ NoneWaits codeOffsets s r nm := by
  have queue := tcpStatus_ready_empty seen.said
  constructor
  · intro can
    refine ⟨nm, hasNm, fun none_ => ?_⟩
    have some_ : status.recv_queue ≠ 0#usize := fun zero => by rw [queue.mp zero] at can; cases can
    obtain ⟨octets, length, may⟩ := ((tcpStatus_ready stands hasNm seen).2 nm hasNm).2 some_
    refine none_ octets (fun empty => some_ ?_) may
    rw [empty] at length
    exact UScalar.eq_of_val_eq length.symm
  · rintro ⟨nm', hasNm', some_⟩
    obtain rfl := Option.some.inj (hasNm.symm.trans hasNm')
    by_contra cannot
    have zero := queue.mpr (Bool.eq_false_iff.mpr cannot)
    obtain ⟨first, second, run, total⟩ := seen.runs stands
    rw [zero] at total
    have empty := List.append_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero total)
    exact some_ (noneWaits_of_empty_readable (tcpRel_of_reached stands.reached stands.records stands.holds)
      (stands.program.row_owns stands.table hasNm) run empty)

#print axioms tcpStatus_ready
#print axioms tcpStatus_canRecv

end StackAccept
