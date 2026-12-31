import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::slot`, the one place proofs read it

`slot row`: where a new binding goes: the client's own row when it has
one; else the next unused row of the bindings arena, or with none left an
inactive row (`now_s`, `inactive_row`).

Form: branching (three outcomes). `SlotRun` has one constructor per outcome
and `slot_effect` is the iff; `slot_own` and `slot_next` build a run, and
`slot_inactive` states the third outcome as an equation with
`inactive_row`'s answer, whatever that answer is. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `slot`, one constructor per outcome. -/
inductive SlotRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    Option Usize → Option Usize → Prop
  /-- The client's own row. -/
  | own (j : Usize) : SlotRun inst s (some j) (some j)
  /-- No own row, an unused row left: the next one. -/
  | next {sb : Slice server.Binding}
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        s.bindings = ok sb)
      (room : s.bindings_len < Slice.len sb) :
      SlotRun inst s none (some s.bindings_len)
  /-- No own row and every row used: the inactive row `inactive_row` finds. -/
  | inactive {sb : Slice server.Binding} {t : U64} {r : Option Usize}
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        s.bindings = ok sb)
      (full : ¬ s.bindings_len < Slice.len sb)
      (now : server.receive.State.now_s inst s = ok t)
      (pick : server.table.inactive_row sb s.bindings_len t = ok r) :
      SlotRun inst s none r

/-- The effect lemma of `acknowledge::State::slot`. -/
theorem slot_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (row r : Option Usize) :
    server.acknowledge.State.slot inst s row = ok r ↔ SlotRun inst s row r := by
  unfold server.acknowledge.State.slot
  constructor
  · intro h
    cases row with
    | some j => cases ok_inj h; exact .own j
    | none =>
      simp only at h
      obtain ⟨sb, hsb, h⟩ := bind_ok_iff.1 h
      by_cases hlt : s.bindings_len < Slice.len sb
      · simp only [hlt, ↓reduceIte] at h
        cases ok_inj h; exact .next hsb hlt
      · simp only [hlt, ↓reduceIte] at h
        obtain ⟨t, ht, h⟩ := bind_ok_iff.1 h
        exact .inactive hsb hlt ht h
  · intro hr
    cases hr with
    | own j => rfl
    | next hsb hlt => simp only [hsb, bind_ok, hlt, ↓reduceIte]
    | inactive hsb hlt ht hp => simp only [hsb, bind_ok, hlt, ↓reduceIte, ht, hp]

/-- `slot` of the client's own row: that row. -/
theorem slot_own (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (j : Usize) :
    server.acknowledge.State.slot inst s (some j) = ok (some j) :=
  (slot_effect inst s _ _).mpr (.own j)

/-- `slot` with an unused row left: the next one. -/
theorem slot_next (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (sb : Slice server.Binding)
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings = ok sb)
    (hlt : s.bindings_len < Slice.len sb) :
    server.acknowledge.State.slot inst s none = ok (some s.bindings_len) :=
  (slot_effect inst s _ _).mpr (.next hsb hlt)

/-- `slot` with every row used: an inactive row at the server's second. -/
theorem slot_inactive (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (sb : Slice server.Binding) (t : U64)
    (hsb : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.bindings = ok sb)
    (hlt : ¬ s.bindings_len < Slice.len sb)
    (ht : server.receive.State.now_s inst s = ok t) :
    server.acknowledge.State.slot inst s none = server.table.inactive_row sb s.bindings_len t := by
  unfold server.acknowledge.State.slot
  simp only [hsb, bind_ok, hlt, ↓reduceIte, ht]

end DhcpServerAck
