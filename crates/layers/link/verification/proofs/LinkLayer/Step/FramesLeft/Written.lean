import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Step.FramesLeft.Steps
import LinkLayer.Top.Solicited

/-! # A frame written takes one away -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerReady LinkLayerNdWire LinkLearn

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {t : U64} {s s' : lm.State} {out out' : Slice U8}

/-- The test of an own address (RFC 4862 section 5.4.2). -/
private theorem emit_dad_frames {at_ : Usize} (ready : LinkReady s) (first : discovery.Link.ready_dad lm.mem s t = ok at_)
    (inside : at_ < s.nd.own_len) (run : discovery.Link.emit_dad lm.mem s t at_ out = ok (s', out')) :
    framesAt t s' < framesAt t s ∧ s'.now = s.now := by
  obtain ⟨_, post⟩ := ready_dad_spec s t ready.own_len
  obtain rfl := Library.ok_inj (post.run.symm.trans first)
  obtain ⟨own, read, tentative, -, spaced, -⟩ := post.found inside
  obtain ⟨_, back, sent, _, _, index, count, rfl⟩ := emit_dad_own_update run
  obtain ⟨_, read', write⟩ := array_index_mut_bounds _ _ _ _ index
  obtain rfl := Option.some.inj (read.symm.trans read')
  have less {new : nd.Own} (may : dadMayAsk t s.nd.retrans_ms new = false) :
      ((arrayMutBack s.nd.own (back new)).val.take s.nd.own_len.val).countP (dadMayAsk t s.nd.retrans_ms) <
        testsLeft t s := by
    rw [write, List.take_set]
    refine countP_set_lt (by rw [List.getElem?_take_of_lt inside, read]) ?_ may
    rcases spaced with none_ | spaced
    · simp [dadMayAsk, tentative, show own.dad.sent = 0#u32 from UScalar.eq_of_val_eq none_]
    · simp [dadMayAsk, tentative, spaced]
  have some_ : sent ≠ 0#u32 := fun zero => by simpa [zero] using Library.add_val count
  refine ⟨?_, rfl⟩
  unfold framesAt
  exact Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.add_lt_add_left
    (less (by simpa [dadMayAsk, tentative, some_] using ready.retrans.ne')) _) _) _) _

/-- The solicitation of a neighbor (RFC 4861 section 7.2.2). -/
private theorem emit_ns_frames {place : Usize} (ready : LinkReady s) (first : discovery.Link.ready_ns lm.mem s t = ok place)
    (inside : place < s.nd.cache.to_slice.len) (run : discovery.Link.emit_ns lm.mem s t place out = ok (s', out')) :
    framesAt t s' < framesAt t s ∧ s'.now = s.now := by
  obtain ⟨_, _, post⟩ := ready_ns_spec s t ready.own_len
  obtain rfl := Library.ok_inj (post.run.symm.trans first)
  obtain ⟨-, row, read, used, -, spaced⟩ := post.found (by simpa [UScalar.lt_equiv] using inside)
  obtain ⟨_, _, _, read', write, keeps⟩ := emit_ns_row run
  obtain rfl := Option.some.inj (read.symm.trans read')
  have less : solicitsLeft t s' < solicitsLeft t s := by
    unfold solicitsLeft
    rw [write, keeps.nd_retrans_ms, keeps.nd_ns_unheld]
    refine asksLeft_asked read used rfl ?_ ?_
    · cases last : row.ns_spaced_from <;> simp_all [spacedAt]
    · simpa [spacedAt] using ready.retrans.ne'
  have tests := testsLeft_same (t := t) keeps
  have routers := rsBurst_same keeps
  have requests := requestsLeft_same (t := t) keeps
  exact ⟨by unfold framesAt; rw [keeps.owed_len]; omega, keeps.now⟩

/-- A Router Solicitation (RFC 4861 section 6.3.7). -/
private theorem emit_rs_frames (first : discovery.Link.ready_rs lm.mem s t = ok true)
    (run : discovery.Link.emit_rs lm.mem s t out = ok (s', out')) : framesAt t s' < framesAt t s ∧ s'.now = s.now := by
  obtain ⟨_, again, iff_⟩ := ready_rs_spec s t
  obtain ⟨active, few, -⟩ := iff_.mp (Library.ok_inj (again.symm.trans first))
  obtain ⟨-, sent, _, _, counted⟩ := LinkSolicited.emit_rs lm.mem run
  have count := counted.count
  have keeps := emit_rs_keeps_parts run
  have less : LinkLayerWakeProgress.rsBurst s' < LinkLayerWakeProgress.rsBurst s := by
    rw [counted.link]
    unfold LinkLayerWakeProgress.rsBurst
    simp only [beq_iff_eq, active, ↓reduceIte]
    split_ifs <;> omega
  have tests := testsLeft_same (t := t) keeps
  have solicits := solicitsLeft_same (t := t) keeps
  have requests := requestsLeft_same (t := t) keeps
  exact ⟨by unfold framesAt; rw [keeps.owed_len]; omega, keeps.now⟩

/-- A Neighbor Discovery frame that goes. -/
theorem write_nd_ready_frames (ready : LinkReady s)
    (run : discovery.Link.write_nd_ready lm.mem s t out = ok (true, s', out')) :
    framesAt t s' < framesAt t s ∧ s'.now = s.now := by
  cases write_nd_ready_steps run with
  | dad run first inside => exact emit_dad_frames ready first inside run
  | ns run first inside => exact emit_ns_frames ready first inside run
  | rs run first => exact emit_rs_frames first run

/-- An ARP request that goes (RFC 1122 section 2.3.2.1). -/
theorem write_request_frames {place count : Usize} (first : Link.wanted lm.mem s s.now = ok place)
    (length : Link.neighbours_len lm.mem s = ok count) (found : place ≠ count)
    (run : Link.write_request lm.mem s out = ok (true, s', out')) :
    framesAt s.now s' < framesAt s.now s ∧ s'.now = s.now := by
  obtain ⟨_, _, wanted, len, -, writes⟩ := write_request_effect lm.mem run
  obtain rfl := Library.ok_inj (first.symm.trans wanted)
  obtain rfl := Library.ok_inj (length.symm.trans len)
  obtain rfl := Library.ok_inj ((neighbours_len_eq s).symm.trans length)
  have written := writes found
  obtain ⟨_, post⟩ := wanted_spec s s.now
  obtain rfl := Library.ok_inj (post.run.symm.trans first)
  obtain ⟨-, row, read, -, -, -, spaced⟩ :=
    post.found (lt_of_le_of_ne post.idx_le fun isEnd => found (UScalar.eq_of_val_eq (by rw [nb_slice_len]; exact isEnd)))
  obtain ⟨_, _, borrow, _, put, sent, index, rows'⟩ := written.rows
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj ((mem_nb_mut _).symm.trans borrow))
  obtain ⟨_, read', write⟩ := nb_index_mut_bounds _ _ _ _ index
  obtain rfl := Option.some.inj (read.symm.trans read')
  have less : requestsLeft s.now s' < requestsLeft s.now s := by
    change s'.neighbours.val.countP _ < s.neighbours.val.countP _
    rw [rows', write]
    exact countP_set_lt read (arpMayAsk_iff.mpr (.inr spaced)) (by simp [arpMayAsk, Spaced])
  have keeps := written.keeps
  have tests := testsLeft_same (t := s.now) keeps
  have solicits := solicitsLeft_same (t := s.now) keeps
  have routers := rsBurst_same keeps
  exact ⟨by unfold framesAt; rw [keeps.owed_len]; omega, keeps.now⟩

end LinkLayerTop
