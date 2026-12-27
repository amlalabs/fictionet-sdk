import UdpLayer.Lemmas.Rfc.Octets
import UdpLayer.Lemmas.Rfc.RangeMut
import UdpLayer.Effect.QueuePlace
import UdpLayer.Effect.QueuePut
import UdpLayer.Effect.WrapSlot

/-! # The receive queue

`Lawful` is a storage instance that reads back what it was given. `place_spec`,
`put_spec` and `wrap_slot_spec` state `Queue::place`, `put` and `wrap_slot`
over it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
@[mk_iff lawfulAt_fields]
structure LawfulAt {X T : Type} (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T))
    (x : X) (s : Slice T) (back : Slice T → X) : Prop where
  /-- `as_ref` gives `s`. -/
  as_ref : r.as_ref x = ok s
  /-- `as_mut` gives `s` and the write-back. -/
  as_mut : m.as_mut x = ok (s, back)
  /-- A slice of that length written back is what `as_ref` then gives. -/
  write_back : ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s'

/-- `as_ref` and `as_mut` give the same slice, and what is written back
through `as_mut` with that length is what `as_ref` then gives. -/
def Lawful {X T : Type} (r : core.convert.AsRef X (Slice T)) (m : core.convert.AsMut X (Slice T)) :
    Prop :=
  ∀ x, ∃ s back, LawfulAt r m x s back

/-- `Lawful` from the same facts written as one chain (as the pinned
statements and core's `SliceLawful` write them). -/
theorem Lawful.of_chain {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)}
    (h : ∀ x, ∃ s back, r.as_ref x = ok s ∧ m.as_mut x = ok (s, back) ∧
      ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s') : Lawful r m :=
  fun x =>
    let ⟨s, back, hx⟩ := h x
    ⟨s, back, (lawfulAt_fields ..).2 hx⟩

theorem slice_len_val {T : Type} (s : Slice T) : (Slice.len s).val = s.length := by
  simp [Slice.len, Slice.length]

/-- Where `place` puts a run of `len` octets: at `at'`, inside the octets,
with a free entry, as `UdpRing.Placed` describes for an empty queue and for
one whose oldest entry is `m`. -/
structure Placement (q : Queue M P) (len : Usize) (met : Slice Meta) (pay : Slice U8)
    (at' : Usize) : Prop where
  /-- The run ends inside the octets. -/
  fits : at'.val + len.val ≤ pay.length
  /-- The queue has a free entry. -/
  room : q.len.val < met.length
  /-- Empty, the run goes where `Placed` says for no oldest run. -/
  placed_empty : q.len.val = 0 → UdpRing.Placed pay.length q.tail.val len.val 0 false at'.val
  /-- Not empty, the run goes where `Placed` says for the oldest run. -/
  placed_after : ∀ m, q.len.val ≠ 0 → met.val[q.start.val]? = some m →
    UdpRing.Placed pay.length q.tail.val len.val m.offset.val true at'.val

theorem place_spec
    (q : Queue M P) (len : Usize)
    (met : Slice Meta) (pay : Slice U8)
    (hm : refM.as_ref q.meta = ok met) (hp : refP.as_ref q.payload = ok pay)
    (hl : q.len.val ≤ met.length)
    (hs : q.len.val ≠ 0 → q.start.val < met.length ∧
      ∀ m ∈ met.val[q.start.val]?, m.offset.val ≤ pay.length)
    (ht : q.tail.val ≤ pay.length) :
    ∃ o, Queue.place refM mutM refP mutP q len = ok o ∧
      match o with
      | none => q.len.val ≠ 0 ∨ met.length = 0 ∨ pay.length < len.val
      | some at' => Placement q len met pay at' := by
  have hviews : UdpEffect.QueueViews refM refP q met pay := .mk hp hm
  have hpl := slice_len_val pay
  have hml := slice_len_val met
  have z0 : (0#usize).val = 0 := rfl
  by_cases h1 : q.len = Slice.len met
  · refine ⟨none, UdpEffect.queue_place_of_run (.mk hviews (.full h1)), ?_⟩
    have := congrArg UScalar.val h1
    rw [hml] at this
    by_cases h0 : q.len.val = 0
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl h0
  · have hlt : q.len.val < met.length := by
      have : q.len.val ≠ (Slice.len met).val := fun e => h1 (UScalar.eq_of_val_eq e)
      omega
    by_cases h0 : q.len = 0#usize
    · by_cases h2 : len ≤ Slice.len pay
      · have hle : len.val ≤ (Slice.len pay).val := h2
        refine ⟨some 0#usize,
          UdpEffect.queue_place_of_run (.mk hviews (.empty_fits h1 h0 h2)), {
          fits := ?_, room := hlt,
          placed_empty := fun _ => Or.inl { empty := rfl, at_zero := rfl, fits := by omega },
          placed_after := fun _ hm => (hm (by simp [h0])).elim }⟩
        rw [z0]; omega
      · refine ⟨none,
          UdpEffect.queue_place_of_run (.mk hviews (.empty_full h1 h0 h2)), Or.inr (Or.inr ?_)⟩
        have : ¬ len.val ≤ (Slice.len pay).val := h2
        omega
    · have h0' : q.len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
      obtain ⟨hst, hoff⟩ := hs h0'
      obtain ⟨m, hmv, hmeq⟩ := ok_of_spec (Slice.index_usize_spec met q.start hst)
      have hmoff : m.offset.val ≤ pay.length := hoff m (by
        rw [hmeq]; simp [List.getElem?_eq_getElem hst])
      have hhead : ∀ m', met.val[q.start.val]? = some m' → m' = m := by
        intro m' hm'
        rw [List.getElem?_eq_getElem hst, Option.some.injEq] at hm'
        rw [hmeq]; exact hm'.symm
      have inside : q.tail ≤ Slice.len pay := by show q.tail.val ≤ (Slice.len pay).val; omega
      by_cases h3 : q.tail ≥ m.offset
      · have h3' : m.offset.val ≤ q.tail.val := h3
        by_cases h4 : q.tail.val + len.val ≤ (Slice.len pay).val
        · refine ⟨some q.tail,
            UdpEffect.queue_place_of_run (.mk hviews (.nonempty h1 h0 hmv (.tail_ge_fits h3 h4))), {
            fits := by omega, room := hlt,
            placed_empty := fun h => absurd h h0', placed_after := fun m' _ hm' => ?_ }⟩
          rw [hhead m' hm']
          exact Or.inr (Or.inl { nonempty := rfl, unwrapped := h3', fits := by omega, at_tail := rfl })
        · by_cases h5 : len < m.offset
          · have : len.val < m.offset.val := h5
            refine ⟨some 0#usize,
              UdpEffect.queue_place_of_run (.mk hviews (.nonempty h1 h0 hmv (.tail_ge_wrap h3 inside (by omega) h5))), {
              fits := by rw [z0]; omega, room := hlt,
              placed_empty := fun h => absurd h h0', placed_after := fun m' _ hm' => ?_ }⟩
            rw [hhead m' hm']
            exact Or.inr (Or.inr (Or.inl {
              nonempty := rfl, unwrapped := h3', past_end := by omega,
              before_first := this, at_zero := rfl }))
          · exact ⟨none,
              UdpEffect.queue_place_of_run (.mk hviews (.nonempty h1 h0 hmv (.tail_ge_full h3 inside (by omega) h5))),
              Or.inl h0'⟩
      · have h3' : ¬ m.offset.val ≤ q.tail.val := h3
        by_cases h4 : q.tail.val + len.val < m.offset.val
        · refine ⟨some q.tail,
            UdpEffect.queue_place_of_run (.mk hviews (.nonempty h1 h0 hmv (.tail_lt_fits h3 h4))), {
            fits := by omega, room := hlt,
            placed_empty := fun h => absurd h h0', placed_after := fun m' _ hm' => ?_ }⟩
          rw [hhead m' hm']
          exact Or.inr (Or.inr (Or.inr
            { nonempty := rfl, wrapped := by omega, before_first := by omega, at_tail := rfl }))
        · exact ⟨none,
            UdpEffect.queue_place_of_run (.mk hviews (.nonempty h1 h0 hmv (.tail_lt_full h3 (by omega)))),
            Or.inl h0'⟩

theorem lawful_of {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (h : Lawful r m) {x : X} {s : Slice T}
    (hr : r.as_ref x = ok s) :
    ∃ back, m.as_mut x = ok (s, back) ∧
      ∀ s' : Slice T, s'.length = s.length → r.as_ref (back s') = ok s' := by
  obtain ⟨s0, back, hx⟩ := h x
  have hr0 := hx.as_ref
  rw [hr, Result.ok.injEq] at hr0
  subst hr0
  exact ⟨back, hx.as_mut, hx.write_back⟩

/-- A lawful storage gives a slice for every store. -/
theorem lawful_ref {X T : Type} {r : core.convert.AsRef X (Slice T)}
    {m : core.convert.AsMut X (Slice T)} (h : Lawful r m) (x : X) : ∃ s, r.as_ref x = ok s := by
  obtain ⟨s, back, hx⟩ := h x
  exact ⟨s, hx.as_ref⟩

theorem setSlice_eq {α : Type} (s a : List α) (i : Nat) (h : i + a.length ≤ s.length) :
    s.setSlice! i a = s.take i ++ a ++ s.drop (i + a.length) := by
  unfold List.setSlice!
  have : min a.length (s.length - i) = a.length := by omega
  simp only [this, List.take_of_length_le (le_refl _)]

theorem setSlice_nil {α : Type} (s : List α) (i : Nat) : s.setSlice! i [] = s := by
  unfold List.setSlice!
  simp only [List.length_nil, Nat.zero_le, Nat.min_eq_left, List.take_nil, List.append_nil,
    Nat.add_zero]
  exact List.take_append_drop i s

theorem setSlice_append {α : Type} (s a b : List α) (i : Nat)
    (h : i + a.length + b.length ≤ s.length) :
    (s.setSlice! i a).setSlice! (i + a.length) b = s.setSlice! i (a ++ b) := by
  have h1 : i + a.length ≤ s.length := by omega
  have hl : (s.setSlice! i a).length = s.length := List.length_setSlice! _ _ _
  rw [setSlice_eq s a i h1, setSlice_eq _ b _ (by rw [← setSlice_eq s a i h1, hl]; omega),
    setSlice_eq s (a ++ b) i (by simp; omega)]
  have ht : (s.take i ++ a).length = i + a.length := by simp; omega
  have hdl : (s.take i ++ a ++ s.drop (i + a.length)).drop (i + a.length) = s.drop (i + a.length) :=
    List.drop_left' ht
  rw [List.take_left' ht]
  have hd2 : (s.take i ++ a ++ s.drop (i + a.length)).drop (i + a.length + b.length) =
      s.drop (i + a.length + b.length) := by
    rw [show i + a.length + b.length = (i + a.length) + b.length from rfl, ← List.drop_drop, hdl,
      List.drop_drop]
  rw [hd2]
  simp only [List.append_assoc, List.length_append, Nat.add_assoc]

/-- What `put` leaves: the next free octet after `part`, the queue with only
its octets changed, `part` written at `at'`. -/
structure PutOut (q : Queue M P) (at' : Usize) (part pay : Slice U8) (next : Usize)
    (q' : Queue M P) : Prop where
  /-- The call. -/
  call : Queue.put refM mutM refP mutP q at' part = ok (next, q')
  /-- The next free octet follows `part`. -/
  next_val : next.val = at'.val + part.length
  /-- The entries are the same. -/
  metas : q'.meta = q.meta
  /-- The start is the same. -/
  start : q'.start = q.start
  /-- The length is the same. -/
  len : q'.len = q.len
  /-- The tail is the same. -/
  tail : q'.tail = q.tail
  /-- The octets hold `part` at `at'`. -/
  payload : ∃ pay', refP.as_ref q'.payload = ok pay' ∧
    pay'.val = pay.val.setSlice! at'.val part.val

theorem put_spec
    (hP : Lawful refP mutP)
    (q : Queue M P) (at' : Usize) (part : Slice U8) (pay : Slice U8)
    (hp : refP.as_ref q.payload = ok pay) (hfit : at'.val + part.length ≤ pay.length) :
    ∃ next q', PutOut refM mutM refP mutP q at' part pay next q' := by
  by_cases h0 : part.length = 0
  · have hemp : core.slice.Slice.is_empty part = ok true := by
      simp [core.slice.Slice.is_empty, h0]
    refine ⟨at', q, {
      call := UdpEffect.queue_put_of_run (.empty hemp),
      next_val := by omega, metas := rfl, start := rfl, len := rfl,
      tail := rfl, payload := ⟨pay, hp, ?_⟩ }⟩
    have : part.val = [] := List.eq_nil_of_length_eq_zero h0
    rw [this, setSlice_nil]
  · have hne : core.slice.Slice.is_empty part = ok false := by
      simp [core.slice.Slice.is_empty, h0]
    obtain ⟨backP, hmutP, hbP⟩ := lawful_of hP hp
    obtain ⟨e, he, hev⟩ := ok_of_spec (Usize.add_spec (x := at') (y := Slice.len part)
      (by rw [slice_len_val]; have := pay.property; scalar_tac))
    rw [slice_len_val] at hev
    obtain ⟨s1, imb, hs1, hs1f⟩ := range_mut_spec
        ({ start := at', «end» := e } : core.ops.range.Range Usize) pay
        (by show at'.val ≤ e.val; omega) (by show e.val ≤ pay.length; omega)
    have hs1v := hs1f.val
    have hs1l := hs1f.length
    have himb := hs1f.write
    obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
      core.marker.CopyU8 s1 part (by rw [hs1l]; simp only; omega))
    rw [hs2e] at hs2
    refine ⟨e, { q with payload := backP (imb part) }, {
      call := UdpEffect.queue_put_of_run (.copy hne (.mk he hmutP hs1 hs2)),
      next_val := hev, metas := rfl,
      start := rfl, len := rfl, tail := rfl, payload := ⟨imb part, ?_, ?_⟩ }⟩
    · exact hbP _ (by
        show (imb part).val.length = pay.val.length
        rw [himb]; simp)
    · rw [himb, Slice.setSlice!_val]

/-- `wrap_slot` wraps any index into `0..entries`. -/
theorem wrap_slot_spec (at' entries : Usize) (hne : 0 < entries.val) :
    ∃ slot, wrap_slot at' entries = ok slot ∧ slot.val = at'.val % entries.val := by
  by_cases h : at' < entries
  · refine ⟨at', UdpEffect.wrap_slot_of_run (.in_range h), ?_⟩
    have hv : at'.val < entries.val := h
    exact (Nat.mod_eq_of_lt hv).symm
  · have hge : entries.val ≤ at'.val := by
      have : ¬ at'.val < entries.val := h
      omega
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (Usize.sub_spec (x := at') (y := entries) (by omega))
    by_cases h2 : w < entries
    · refine ⟨w, UdpEffect.wrap_slot_of_run (.once h hw h2), ?_⟩
      have hwlt : w.val < entries.val := h2
      have hsub : at'.val = entries.val + w.val := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hwlt]
    · obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.rem_spec (x := at') (y := entries) (by omega))
      exact ⟨r, UdpEffect.wrap_slot_of_run (.modulo h hw h2 hr), hrv⟩

end UdpLayerRfc
