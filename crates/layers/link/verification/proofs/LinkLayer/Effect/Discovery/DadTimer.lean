import LinkLayer.Lemmas.Arp.Ring

/-! # `discovery::Link::dad_timer`, the one place proofs read it

Either the test of an own address goes on and nothing changes, or it is over and nobody else has the address:
the row is assigned, the timers run next, for what waited for it, and IP is told. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An own address once its test is over. -/
def assignedRow (own : nd.Own) : nd.Own := { own with state := .Assigned, deadline := core.num.U64.MAX }

/-- The link whose own address in row `at_` has just passed its test. -/
def assignOwn (s : lm.State) (at_ : Usize) (own : nd.Own) : lm.State :=
  { s with
    nd := { s.nd with
      own := s.nd.own.set at_ (assignedRow own), generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }
    due := 0#u64 }

/-- The effect relation of `discovery::Link::dad_timer` on the row `own`. -/
inductive DadTimerRun (s : lm.State) (now : U64) (at_ : Usize) (own : nd.Own) : lm.State → Prop
  | waits {verdict : nd.Verdict} (goes_on : verdict ≠ .Unique)
      (test : nd.dad_done (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms own.last now own.dad =
        ok verdict) : DadTimerRun s now at_ own s
  | ends {told : Bool} {s' : lm.State}
      (test : nd.dad_done (core.convert.num.FromU32U8.from s.nd.dad_transmits) s.nd.retrans_ms own.last now own.dad =
        ok .Unique)
      (owe : Link.owe_up lm.mem (assignOwn s at_ own) (.Address (.Assigned own.address)) = ok (told, s')) :
      DadTimerRun s now at_ own s'

theorem dad_timer_effect {s s' : lm.State} {now : U64} {at_ : Usize} {own : nd.Own}
    (read : s.nd.own.val[at_.val]? = some own) :
    discovery.Link.dad_timer lm.mem s now at_ = ok s' ↔ DadTimerRun s now at_ own s' := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  have index : Slice.index_usize s.nd.own.to_slice at_ = ok own := by
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, read]
  -- Both writes of the row, as one.
  have wrote (row : nd.Own) (rows : Std.Array nd.Own 4#usize) (there : rows.val[at_.val]? = some row) :
      ∃ back, Slice.index_mut_usize rows.to_slice at_ = ok (row, back) ∧
        ∀ new, arrayMutBack rows (back new) = rows.set at_ new := by
    obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp there
    obtain ⟨⟨_, back⟩, run, first, second⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec rows.to_slice at_ (by simpa [Slice.length, Array.val_to_slice] using within))
    refine ⟨back, ?_, fun new => Std.Array.ext _ _ ?_⟩
    · rw [run]
      simp only [Array.val_to_slice] at first
      rw [first, ← (List.getElem?_eq_some_iff.mp there).2]
    · have set : (back new).val = rows.val.set at_.val new := by
        rw [congrFun second new, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val rows _ (by rw [set, List.length_set]; exact rows.property), set]
      exact (Array.set_val_eq ..).symm
  obtain ⟨back, first, rows⟩ := wrote own s.nd.own read
  obtain ⟨back', second, rows'⟩ := wrote { own with state := .Assigned } (s.nd.own.set at_ { own with state := .Assigned })
    (by rw [Array.set_val_eq, List.getElem?_set_self inside])
  have both : (s.nd.own.set at_ { own with state := .Assigned }).set at_ (assignedRow own) =
      s.nd.own.set at_ (assignedRow own) := Std.Array.ext _ _ (by simp [Std.Array.set])
  unfold discovery.Link.dad_timer
  simp only [link_places, Std.bind_ok, index, lift]
  constructor
  · intro run
    obtain ⟨verdict, test, run⟩ := Library.bind_ok_inv run
    cases verdict with
    | Pending | Duplicate =>
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      obtain rfl := Library.ok_inj run
      exact .waits (by simp) test
    | Unique =>
      simp only [Std.bind_ok, ↓reduceIte, link_places, uncurry_apply_pair, first, rows, second, rows'] at run
      obtain ⟨⟨told, _⟩, owe, run⟩ := Library.bind_ok_inv run
      obtain rfl := Library.ok_inj run
      exact .ends test (by rw [assignOwn, ← both]; exact owe)
  · rintro (⟨goes_on, test⟩ | ⟨test, owe⟩)
    · rw [test, Std.bind_ok]
      rename_i verdict
      cases verdict with
      | Unique => exact absurd rfl goes_on
      | Pending | Duplicate => simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    · rw [assignOwn, ← both] at owe
      simp only [test, Std.bind_ok, ↓reduceIte, link_places, uncurry_apply_pair, first, rows, second, rows']
      exact (congrArg (· >>= _) owe).trans (Std.bind_ok ..)

/-- A run reads its row. -/
theorem dad_timer_run {s s' : lm.State} {now : U64} {at_ : Usize}
    (run : discovery.Link.dad_timer lm.mem s now at_ = ok s') :
    ∃ own, s.nd.own.val[at_.val]? = some own ∧ DadTimerRun s now at_ own s' := by
  have reads := run
  unfold discovery.Link.dad_timer at reads
  obtain ⟨_, borrow, reads⟩ := Library.bind_ok_inv reads
  obtain rfl := Library.ok_inj borrow
  obtain ⟨own, index, -⟩ := Library.bind_ok_inv reads
  have read : s.nd.own.val[at_.val]? = some own := by
    change Slice.index_usize s.nd.own.to_slice at_ = ok own at index
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice] at index
    cases there : s.nd.own.val[at_.val]? with
    | none => rw [there] at index; simp at index
    | some _ => rw [there] at index; rw [Library.ok_inj index]
  exact ⟨own, read, (dad_timer_effect read).mp run⟩

end LinkEffect
