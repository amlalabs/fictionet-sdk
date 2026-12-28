import FictionetRouter.Groups.table_Table_find
import RouterProofs.Effect.Table.Stop

/-! # Effect of `Table::find`

This is the only file that unfolds `table.Table.find`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- Helper for the shared `way` + `leads_to` tail of `Table::find`. -/
private theorem find_from_stop_ok {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (st : table.Stop)
    (hWay : ∃ w : table.Way, table.Table.way portRoom routeRoom t from_ is_made st.address = ok w)
    (hSame : ∀ x y, ∃ r : Bool, kinds.same x y = ok r) :
    ∃ res : core.result.Result table.Found table.Fate,
      Std.bind (table.Table.way portRoom routeRoom t from_ is_made st.address) (fun w =>
        match w with
        | table.Way.Hop hop =>
          Std.bind (table.leads_to hop st.address) fun b =>
            if (st.is_strict && st.is_followed) && (¬ b) then
              Std.bind (table.Stop.unreached st) fun f => ok (core.result.Result.Err f)
            else ok (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
        | table.Way.NoRoute =>
          Std.bind (table.Stop.unreached st) fun f => ok (core.result.Result.Err f)
        | table.Way.Never =>
          ok (core.result.Result.Err (table.Fate.Drop table.End.Unrouted))) = ok res := by
  obtain ⟨w, hw⟩ := hWay
  rw [hw, bind_ok]
  cases w with
  | Hop hop =>
    obtain ⟨b, hb⟩ := leads_to_ok hop st.address hSame
    dsimp only
    rw [hb, bind_ok]
    by_cases hc : (st.is_strict && st.is_followed) && (¬ b)
    · rw [ite_eq_left hc, stop_unreached_eq, bind_ok]
      exact ⟨_, rfl⟩
    · rw [ite_eq_right hc]
      exact ⟨_, rfl⟩
  | NoRoute =>
    dsimp only
    rw [stop_unreached_eq, bind_ok]
    exact ⟨_, rfl⟩
  | Never =>
    exact ⟨_, rfl⟩

/-- `Table::find` always returns `Ok found` or `Err fate` whenever `Table::stop`,
`Table::way`, `interface.owns`, and `kinds.same` are total. -/
theorem find_ok {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (from_ : rules.Origin) (is_made : Bool)
    (seen : header.Seen)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, ∃ b : Bool, interface.owns s from_ a = ok b)
    (hStop : seen.fault = none → is_made = false →
      ∃ res : core.result.Result table.Stop table.Fate,
        table.Table.stop portRoom routeRoom t from_ seen = ok res)
    (hWay : ∀ a, ∃ w : table.Way, table.Table.way portRoom routeRoom t from_ is_made a = ok w)
    (hSame : ∀ x y, ∃ r : Bool, kinds.same x y = ok r) :
    ∃ res : core.result.Result table.Found table.Fate,
      table.Table.find portRoom routeRoom t from_ is_made seen = ok res := by
  unfold table.Table.find
  cases from_ with
  | Host =>
    cases hf : seen.fault with
    | some octet => exact ⟨_, rfl⟩
    | none =>
      dsimp only
      rw [stop_at_eq, bind_ok]
      exact find_from_stop_ok portRoom routeRoom t .Host is_made _ (hWay _) hSame
  | Port p =>
    cases hm : is_made with
    | true =>
      dsimp only
      simp only [↓reduceIte]
      cases hf : seen.fault with
      | some octet => exact ⟨_, rfl⟩
      | none =>
        dsimp only
        rw [stop_at_eq, bind_ok]
        exact find_from_stop_ok portRoom routeRoom t (.Port p) true _ (hm ▸ hWay _) hSame
    | false =>
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
      obtain ⟨owns, howns⟩ := hOwns s seen.source
      rw [hall, bind_ok, howns, bind_ok]
      cases owns with
      | true => exact ⟨_, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hf : seen.fault with
        | some octet => exact ⟨_, rfl⟩
        | none =>
          obtain ⟨r, hr⟩ := hStop hf hm
          dsimp only
          rw [hr, bind_ok]
          cases r with
          | Ok val =>
            rw [Library.result_branch_ok, bind_ok]
            dsimp only
            exact find_from_stop_ok portRoom routeRoom t (.Port p) false val (hm ▸ hWay _) hSame
          | Err err =>
            rw [Library.result_branch_err, bind_ok]
            dsimp only
            rw [Library.result_residual_same]
            exact ⟨_, rfl⟩

end RouterProofs.Table
