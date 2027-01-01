import CoreProofs.Lemmas.CountedLength
import UdpLayer.Lemmas.QueueWait

/-! # A check of the sources of a send queue, whatever the addresses

`check_sources_view` says what each source check becomes, from the lists the host's addresses read as. Here the
addresses are any: a run of `Queue::check_sources` leaves each datagram in its place, with at most its source check
changed (`check_sources_run`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

set_option autoImplicit false

namespace UdpQueue

variable {M P AD : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
  (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8)) (inst : memory.AddressList AD)

/-- `m'` is `m` but for its source check. -/
inductive OnlyCheck (m : Meta) : Meta → Prop
  | kept : OnlyCheck m m
  | sent {port sc sc' tos ttl df opts} (is : m.entry = .Outbound port sc tos ttl df opts) :
      OnlyCheck m { m with entry := .Outbound port sc' tos ttl df opts }

theorem OnlyCheck.trans {a b c : Meta} (first : OnlyCheck a b) (second : OnlyCheck b c) : OnlyCheck a c := by
  cases first with
  | kept => exact second
  | sent is =>
    cases second with
    | kept => exact .sent is
    | sent is' => cases is'; exact .sent is

private theorem OnlyCheck.runs {m m' : Meta} (only_ : OnlyCheck m m') : run m' = run m := by
  cases only_ <;> rfl

private theorem check_sources_loop_run (hM : Lawful refM mutM) {start len entries : Usize} {s4 : U32} {s6 : U128} {ad : AD}
    {t' : M} : ∀ (left : Nat) (seen : Usize) (t : M) (met : Slice Meta), len.val - seen.val = left → refM.as_ref t = ok met →
      Queue.check_sources_loop refM mutM inst t start len s4 s6 ad entries seen = ok t' →
      ∃ met', refM.as_ref t' = ok met' ∧ met'.length = met.length ∧
        ∀ (i : Nat) m, met.val[i]? = some m → ∃ m', met'.val[i]? = some m' ∧ OnlyCheck m m' := by
  intro left
  induction left with
  | zero =>
    intro seen t met done read run
    rw [Queue.check_sources_loop, ite_eq_right (show ¬ seen < len by scalar_tac)] at run
    obtain rfl := Library.ok_inj run
    exact ⟨met, read, rfl, fun _ m here => ⟨m, here, .kept⟩⟩
  | succ left ih =>
    intro seen t met more read run
    rw [Queue.check_sources_loop, ite_eq_left (show seen < len by scalar_tac)] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
    simp only [read, Std.bind_ok] at run
    obtain ⟨m, index, run⟩ := Library.bind_ok_inv run
    have here : met.val[slot.val]? = some m := by
      unfold Slice.index_usize at index
      split at index
      · simp at index
      · next is => cases Library.ok_inj index; exact is
    split at run
    · next port sc tos ttl df is =>
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨sc', _, run⟩ := Library.bind_ok_inv run
      obtain ⟨back, write, keeps⟩ := lawful_of hM read
      have written : Slice.index_mut_usize met slot = ok (m, met.set slot) := by simp [Slice.index_mut_usize, index]
      simp only [write, written, Std.bind_ok, Std.uncurry_apply_pair] at run
      obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      have value := Counted.uscalar_add_ok advance
      obtain ⟨met', read', length, each⟩ := ih next _ _ (by scalar_tac) (keeps _ (by simp)) run
      refine ⟨met', read', length.trans (by simp), fun i m' there => ?_⟩
      by_cases at_ : i = slot.val
      · subst at_
        obtain rfl := Option.some.inj (here.symm.trans there)
        obtain ⟨m', now_, only_⟩ := each slot.val _ (by
          rw [Slice.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.1 here).1])
        exact ⟨m', now_, .trans (.sent is) only_⟩
      · exact each i m' (by rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm at_)]; exact there)
    · obtain ⟨next, advance, run⟩ := Library.bind_ok_inv run
      have value := Counted.uscalar_add_ok advance
      exact ih next t met (by scalar_tac) read run

/-- `check_sources` writes nothing but the entries. -/
theorem check_sources_rest {q q' : Queue M P} {s4 : U32} {s6 : U128} {ad : AD}
    (run : Queue.check_sources refM mutM refP mutP inst q s4 s6 ad = ok q') : q' = { q with «meta» := q'.meta } := by
  unfold Queue.check_sources at run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  rw [← Library.ok_inj run]

/-- Every run of `check_sources` leaves each place of the queue as it was, but for the source check of what is in it. -/
theorem check_sources_places (hM : Lawful refM mutM) {q q' : Queue M P} {met : Slice Meta} (read : refM.as_ref q.meta = ok met)
    {s4 : U32} {s6 : U128} {ad : AD} (run : Queue.check_sources refM mutM refP mutP inst q s4 s6 ad = ok q') :
    ∃ met', refM.as_ref q'.meta = ok met' ∧ met'.length = met.length ∧
      ∀ (i : Nat) m, met.val[i]? = some m → ∃ m', met'.val[i]? = some m' ∧ OnlyCheck m m' := by
  unfold Queue.check_sources at run
  simp only [read, Std.bind_ok] at run
  obtain ⟨_, loop, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  exact check_sources_loop_run refM mutM inst hM _ _ _ _ rfl read loop

/-- Every run of `check_sources` leaves each datagram in its place, with at most its source check changed. -/
theorem check_sources_run (hM : Lawful refM mutM) {q q' : Queue M P} {es : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP q es met pay) {s4 : U32} {s6 : U128} {ad : AD}
    (run : Queue.check_sources refM mutM refP mutP inst q s4 s6 ad = ok q') :
    ∃ es' met', View refM refP q' es' met' pay ∧ met'.length = met.length ∧ es'.map UdpQueue.run = es.map UdpQueue.run ∧
      ∀ (k : Nat) m, es[k]? = some m → ∃ m', es'[k]? = some m' ∧ OnlyCheck m m' := by
  obtain ⟨met', read, length, each⟩ := check_sources_places refM mutM refP mutP inst hM v.hmeta run
  rw [check_sources_rest refM mutM refP mutP inst run]
  have found (k : Nat) (m : Meta) : ∃ m', OnlyCheck m m' ∧
      (es[k]? = some m → met'.val[(q.start.val + k) % met.length]? = some m') := by
    by_cases here : es[k]? = some m
    · obtain ⟨below, rfl⟩ := List.getElem?_eq_some_iff.1 here
      obtain ⟨m', now_, only_⟩ := each _ _ (v.slots k below)
      exact ⟨m', only_, fun _ => now_⟩
    · exact ⟨m, .kept, fun there => absurd there here⟩
  choose f only_ slots using found
  have runs (k m) : UdpQueue.run (f k m) = UdpQueue.run m := (only_ k m).runs
  exact ⟨es.mapIdx f, met', rewritten v runs read length fun k below => slots k _ (List.getElem?_eq_getElem below),
    length, mapIdx_runs runs, fun k m here => ⟨f k m, by rw [List.getElem?_mapIdx, here]; rfl, only_ k m⟩⟩

end UdpQueue
