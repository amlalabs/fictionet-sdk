import UdpLayer.Lemmas.Sim.Prepare

/-! # `Udp::queue_failed_v6`

The scan for a socket whose IPv6 lookup failed: it answers whenever the rows
and their send queues can be read, and changes nothing while a report waits in
the slot. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

private theorem loop_returns {s : Udp X M P R AD} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (views : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ entries met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx entries met pay) :
    ∀ (left : Nat) (at_ : Usize), n.val - at_.val = left →
      ∃ result, Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max none s.send_error_at s.ephemeral_key s.ephemeral_binds
        s.deferred_at s.bootstrap s.too_big s.config n at_ = ok result := by
  have refuse : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → ∃ dropped, Udp.refuse mem { s with send_error := none } i = ok dropped := by
    intro i sock within read nonempty
    obtain ⟨entries, met, pay, view⟩ := views i sock within read
    cases entries with
    | nil => exact (nonempty (UScalar.eq_of_val_eq (by simpa using view.len))).elim
    | cons head rest =>
      obtain ⟨row, back, access⟩ := rows.law.agree s.rows i
      obtain rfl := Library.ok_inj (access.row.symm.trans read)
      obtain ⟨queue, popped, _⟩ := pop_view
        mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view
      exact ⟨_, refuse_spec mem { s with send_error := none } i sock back access.row_mut queue popped⟩
  intro left
  induction left with
  | zero =>
    intro at_ done
    have outside : ¬ at_ < n := by scalar_tac
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right outside]
    exact ⟨_, rfl⟩
  | succ left ih =>
    intro at_ more
    have inside : at_ < n := by scalar_tac
    obtain ⟨next, advance, value⟩ := Library.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    obtain ⟨result, tail⟩ := ih next (by scalar_tac)
    obtain ⟨row, _, access⟩ := rows.law.agree s.rows at_
    rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside, access.row, Std.bind_ok]
    cases row with
    | none => exact ⟨result, by simpa only [advance, Std.bind_ok] using tail⟩
    | some sock =>
      cases wait : sock.wait_v6 with
      | None | Resolving _ =>
        exact ⟨result, by simpa only [wait, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advance] using tail⟩
      | Failed =>
        by_cases empty : sock.tx.len = 0#usize
        · exact ⟨result, by
            simpa only [wait, Std.bind_ok, ↓reduceIte, empty, bne_self_eq_false,
              Bool.false_eq_true, advance] using tail⟩
        · obtain ⟨dropped, droppedRun⟩ := refuse at_ sock inside access.row empty
          have found : (sock.tx.len != 0#usize) = true := bne_iff_ne.mpr empty
          simp only [wait, Std.bind_ok, ↓reduceIte, found, droppedRun]
          exact ⟨_, rfl⟩

/-- With a report waiting in the slot, `queue_failed_v6` changes nothing. -/
theorem queue_failed_v6_full {s : Udp X M P R AD}
    {reason : fictionet_interface_datagrams.SendRefusal} (slot : s.send_error = some reason) :
    Udp.queue_failed_v6 mem s = ok s := by
  unfold Udp.queue_failed_v6
  simp [slot, core.option.Option.is_some]

/-- `queue_failed_v6` answers when the rows and their send queues can be read. -/
theorem queue_failed_v6_returns {s : Udp X M P R AD} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n)
    (views : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      ∃ entries met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx entries met pay) :
    ∃ s', Udp.queue_failed_v6 mem s = ok s' := by
  cases slot : s.send_error with
  | some reason => exact ⟨s, queue_failed_v6_full mem slot⟩
  | none =>
    obtain ⟨result, run⟩ := loop_returns mem rows views n.val 0#usize (by simp)
    unfold Udp.queue_failed_v6
    simp only [slot, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      count, Std.bind_ok, run]
    exact ⟨_, rfl⟩

end UdpLayerSim
