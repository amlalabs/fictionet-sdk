import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::live_binding`, the one place proofs read it

`live_binding row address`: the binding at `row` (`Server::row`) when it is
active at the server's second (`now_s`, `active`) and holds `address`;
none otherwise, and none without a row.

Form: branching (three outcomes). `LiveRun` has one constructor per outcome
and `live_binding_effect` is the iff; `live_binding_none` and
`live_binding_some` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `live_binding`, one constructor per outcome. -/
inductive LiveRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (a : U32) :
    Option Usize → Option server.Binding → Prop
  /-- No row: none. -/
  | no_row : LiveRun inst s a none none
  /-- Row `j` holds `a` and is active at the server's second: its binding. -/
  | live {j : Usize} {b : server.Binding} {ns : U64} {act : Bool}
      (row : server.receive.State.row inst s j = ok b)
      (now : server.receive.State.now_s inst s = ok ns)
      (active : server.table.active b ns = ok act)
      (holds : act = true ∧ num b.address = a) :
      LiveRun inst s a (some j) (some b)
  /-- Row `j` is not active, or holds another address: none. -/
  | dead {j : Usize} {b : server.Binding} {ns : U64} {act : Bool}
      (row : server.receive.State.row inst s j = ok b)
      (now : server.receive.State.now_s inst s = ok ns)
      (active : server.table.active b ns = ok act)
      (notHeld : ¬ (act = true ∧ num b.address = a)) :
      LiveRun inst s a (some j) none

private theorem live_cond (act : Bool) (b : server.Binding) (a : U32) :
    (act && decide (num b.address = a)) = true ↔ (act = true ∧ num b.address = a) := by
  simp

/-- The effect lemma of `acknowledge::State::live_binding`. -/
theorem live_binding_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (row : Option Usize) (a : U32) (r : Option server.Binding) :
    server.acknowledge.State.live_binding inst s row a = ok r ↔ LiveRun inst s a row r := by
  unfold server.acknowledge.State.live_binding
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  constructor
  · intro h
    cases row with
    | none => cases ok_inj h; exact .no_row
    | some j =>
      simp only at h
      obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
      obtain ⟨ns, hn, h⟩ := bind_ok_iff.1 h
      obtain ⟨act, ha, h⟩ := bind_ok_iff.1 h
      by_cases hc : act = true ∧ num b.address = a
      · rw [ite_eq_left ((live_cond act b a).2 hc)] at h
        cases ok_inj h; exact .live hb hn ha hc
      · rw [ite_eq_right (fun h' => hc ((live_cond act b a).1 h'))] at h
        cases ok_inj h; exact .dead hb hn ha hc
  · intro hr
    cases hr with
    | no_row => rfl
    | live hb hn ha hc =>
      simp only [hb, bind_ok, hn, ha]
      rw [ite_eq_left ((live_cond _ _ a).2 hc)]
    | dead hb hn ha hc =>
      simp only [hb, bind_ok, hn, ha]
      rw [ite_eq_right (fun h' => hc ((live_cond _ _ a).1 h'))]

/-- `live_binding` without a row: none. -/
theorem live_binding_none (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (a : U32) :
    server.acknowledge.State.live_binding inst s none a = ok none :=
  (live_binding_effect inst s none a none).mpr .no_row

/-- `live_binding` of row `j`, through the answers of `Server::row`, `now_s`
and `active`. -/
theorem live_binding_some (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (j : Usize) (a : U32) (b : server.Binding) (ns : U64) (act : Bool)
    (hr : server.receive.State.row inst s j = ok b)
    (hn : server.receive.State.now_s inst s = ok ns)
    (ha : server.table.active b ns = ok act) :
    server.acknowledge.State.live_binding inst s (some j) a =
      ok (if act = true ∧ num b.address = a then some b else none) := by
  by_cases hc : act = true ∧ num b.address = a
  · rw [ite_eq_left hc]; exact (live_binding_effect inst s _ a _).mpr (.live hr hn ha hc)
  · rw [ite_eq_right hc]; exact (live_binding_effect inst s _ a _).mpr (.dead hr hn ha hc)

end DhcpServerAck
