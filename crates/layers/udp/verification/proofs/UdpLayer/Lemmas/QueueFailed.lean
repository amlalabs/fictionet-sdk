import CoreProofs.Lemmas.CountedLength
import UdpLayer.Lemmas.QueueAt
import UdpLayer.Lemmas.QueueRemove

/-! # The datagram whose neighbour lookup failed

`Queue::failed_v6` finds it (`failed_v6_view`), `Socket::drop_send` takes a
datagram out of a socket's send queue (`drop_send_view`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
  {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}

private theorem failed_v6_loop_view (v : View refM refP q es met pay) :
    ∀ (left : Nat) (at_ : Usize), es.length - at_.val = left →
      ∃ found, Queue.failed_v6_loop refM mutM refP mutP at_ q = ok found ∧
        match found with
        | some before => es[before.val]?.map Meta.wait_v6 = some .Failed
        | none => ∀ m ∈ es.drop at_.val, m.wait_v6 ≠ .Failed := by
  intro left
  induction left with
  | zero =>
    intro at_ past
    have none_ : es.length ≤ at_.val := by omega
    rw [Queue.failed_v6_loop, at_view refM mutM refP mutP v, List.getElem?_eq_none none_, Std.bind_ok]
    exact ⟨none, rfl, by simp [List.drop_eq_nil_of_le none_]⟩
  | succ left ih =>
    intro at_ more
    have here : at_.val < es.length := by omega
    have len := v.len
    obtain ⟨next, advance, value⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have one : (1#usize).val = 1 := rfl
    rw [one] at value
    obtain ⟨found, run, answer⟩ := ih next (by omega)
    rw [Queue.failed_v6_loop, at_view refM mutM refP mutP v, List.getElem?_eq_getElem here, Std.bind_ok]
    cases wait : es[at_.val].wait_v6 with
    | Failed => exact ⟨some at_, by simp [wait], by simp [List.getElem?_eq_getElem here, wait]⟩
    | None | Resolving _ =>
      refine ⟨found, by simp [wait, advance, run], ?_⟩
      cases found with
      | some before => exact answer
      | none =>
        intro m queued
        rw [List.drop_eq_getElem_cons here, List.mem_cons] at queued
        rcases queued with rfl | later
        · simp [wait]
        · exact answer m (value ▸ later)

/-- `failed_v6` answers a datagram whose lookup failed, or none when no
datagram's did. -/
theorem failed_v6_view (v : View refM refP q es met pay) :
    ∃ found, Queue.failed_v6 refM mutM refP mutP q = ok found ∧
      match found with
      | some before => es[before.val]?.map Meta.wait_v6 = some .Failed
      | none => ∀ m ∈ es, m.wait_v6 ≠ .Failed :=
  failed_v6_loop_view refM mutM refP mutP v es.length 0#usize (by simp)

/-- It answers one only where one is queued. -/
theorem failed_v6_some {before : Usize} (run : Queue.failed_v6 refM mutM refP mutP q = ok (some before)) : q.len ≠ 0#usize := by
  rw [Queue.failed_v6, Queue.failed_v6_loop] at run
  obtain ⟨found, read, run⟩ := Library.bind_ok_inv run
  cases found with
  | none => cases Library.ok_inj run
  | some _ => exact fun none_ => by simpa [none_] using at_some _ _ _ _ read

/-- `drop_send` takes the datagram with `before` older ones out of the send
queue; if it was one of those that wait, one fewer waits. -/
theorem drop_send_view (hM : Lawful refM mutM) (hP : Lawful refP mutP) {sock : Socket M P}
    (v : View refM refP sock.tx es met pay) {before : Usize} (here : before.val < es.length) :
    ∃ tx es' met' pay' waiting, RemoveOut refM mutM refP mutP sock.tx es met pay before tx es' met' pay' ∧
      waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0) ∧
      Socket.drop_send refM mutM refP mutP sock before = ok { sock with tx, waiting } := by
  obtain ⟨tx, es', met', pay', out⟩ := remove_view refM mutM refP mutP hM hP v here
  by_cases waits : before < sock.waiting
  · obtain ⟨fewer, less, value⟩ := ok_of_spec (Usize.sub_spec (x := sock.waiting) (y := 1#usize) (by scalar_tac))
    exact ⟨tx, es', met', pay', fewer, out, by simpa [waits] using value.1,
      by simp [Socket.drop_send, out.call, waits, less]⟩
  · exact ⟨tx, es', met', pay', sock.waiting, out, by simp [waits],
      by simp [Socket.drop_send, out.call, waits]⟩

/-- What a run of `drop_send` leaves, whatever the queue holds. -/
theorem drop_send_run {sock sock' : Socket M P} {before : Usize}
    (run : Socket.drop_send refM mutM refP mutP sock before = ok sock') :
    ∃ tx waiting, Queue.remove refM mutM refP mutP sock.tx before = ok tx ∧
      waiting.val = sock.waiting.val - (if before < sock.waiting then 1 else 0) ∧ sock' = { sock with tx, waiting } := by
  unfold Socket.drop_send at run
  obtain ⟨tx, removed, run⟩ := Library.bind_ok_inv run
  split at run
  · next waits =>
    obtain ⟨fewer, less, run⟩ := Library.bind_ok_inv run
    exact ⟨tx, fewer, removed, by rw [ite_eq_left waits, Counted.uscalar_sub_ok less]; rfl, (Library.ok_inj run).symm⟩
  · next waits => exact ⟨tx, sock.waiting, removed, by rw [ite_eq_right waits]; rfl, (Library.ok_inj run).symm⟩

end UdpQueue
