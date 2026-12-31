import UdpLayer.Lemmas.QueueEntries
import FictionetLayerUdp.Groups.Queue_octets_loop

/-! # How many octets a queue holds

`octets_view`: `Queue::octets` adds up the lengths of the entries. They add up without overflow, since the runs do not
overlap in the ring of octets (`UdpRing.layout_sum`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpRing

/-- Runs that follow one another end where the first starts, plus their lengths. -/
theorem lastEnd_sum : ∀ (a : Nat × Nat) (rs : List (Nat × Nat)), Contig (a :: rs) →
    lastEnd (a :: rs) = a.1 + ((a :: rs).map (·.2)).sum
  | a, [], _ => by simp [lastEnd]
  | a, b :: rs, ⟨next, contig⟩ => by
    rw [lastEnd_cons, lastEnd_sum b rs contig, next]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The live runs together are no longer than the ring. -/
theorem layout_sum {cap t : Nat} {rs : List (Nat × Nat)} (layout : Layout cap t rs) : (rs.map (·.2)).sum ≤ cap := by
  cases rs with
  | nil => simp
  | cons r rest =>
    obtain ⟨u, w, segments⟩ := layout
    obtain ⟨a, us, rfl⟩ := List.exists_cons_of_ne_nil segments.nonempty
    obtain ⟨rfl, -⟩ := List.cons.inj segments.split
    have first := lastEnd_sum r us segments.contig
    have fits := segments.fits
    rw [segments.split, List.map_append, List.sum_append]
    rcases segments.tail with one | ⟨x, w', two⟩
    · rw [one.empty, List.map_nil, List.sum_nil]; omega
    · obtain rfl := two.cons
      have second := lastEnd_sum x w' two.contig
      have := two.tail
      have := two.before_first
      omega

end UdpRing

namespace UdpQueue

variable {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {refP : core.convert.AsRef P (Slice U8)}

private theorem octets_loop_view {q : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (view : View refM refP q es met pay) : ∀ (rest : List Meta) (seen sum : Usize), es.drop seen.val = rest →
      sum.val + (rest.map (·.len.val)).sum ≤ Usize.max →
      ∃ out, Queue.octets_loop refM q.meta q.start q.len (Slice.len met) sum seen = ok out ∧
        out.val = sum.val + (rest.map (·.len.val)).sum
  | [], seen, sum, left, _ => by
    have done : ¬ seen < q.len := by
      have := List.drop_eq_nil_iff.mp left
      have := view.len
      scalar_tac
    exact ⟨sum, by rw [Queue.octets_loop, ite_eq_right done], by simp⟩
  | m :: rest, seen, sum, left, room => by
    have inside : seen.val < es.length := by
      by_contra past
      rw [List.drop_eq_nil_of_le (by omega)] at left
      cases left
    obtain ⟨here, left⟩ := List.cons.inj ((List.drop_eq_getElem_cons inside).symm.trans left)
    simp only [List.map_cons, List.sum_cons] at room ⊢
    have := view.len
    have := view.room
    have := view.start
    have := view.fitsM
    obtain ⟨at_, atRun, atVal⟩ := ok_of_spec (Usize.add_spec (x := q.start) (y := seen) (by omega))
    obtain ⟨slot, slotRun, slotVal⟩ := wrap_slot_spec at_ (Slice.len met) (by simpa using view.entries (by omega))
    have read : met.val[slot.val]? = some m := by
      rw [slotVal, atVal, ← here]; simpa using view.slots seen.val inside
    obtain ⟨sum', sumRun, sumVal⟩ := ok_of_spec (Usize.add_spec (x := sum) (y := m.len) (by omega))
    obtain ⟨seen', seenRun, seenVal⟩ := ok_of_spec (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨out, run, added⟩ := octets_loop_view view rest seen' sum' (by rw [seenVal]; exact left) (by omega)
    refine ⟨out, ?_, by omega⟩
    rw [Queue.octets_loop, ite_eq_left (show seen < q.len by scalar_tac)]
    simp [view.hmeta, atRun, slotRun, Slice.index_usize, read, sumRun, seenRun, run]

/-- `Queue::octets` is the sum of the lengths of the entries. -/
theorem octets_view {mutM : core.convert.AsMut M (Slice Meta)} {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (view : View refM refP q es met pay) :
    ∃ total, Queue.octets refM mutM refP mutP q = ok total ∧ total.val = (es.map (·.len.val)).sum := by
  have within := UdpRing.layout_sum view.layout
  rw [List.map_map] at within
  have room : (es.map (·.len.val)).sum ≤ Usize.max := within.trans (by have := view.fitsP; omega)
  obtain ⟨out, run, added⟩ := octets_loop_view view es 0#usize 0#usize rfl (by simpa using room)
  exact ⟨out, by simp [Queue.octets, view.hmeta, run], by simpa using added⟩

end UdpQueue
