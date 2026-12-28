import FictionetRouter.Groups.table_Table_find_expiry_loop
import CoreProofs.Lemmas.Loop.For
import RouterProofs.Inv.Room
import RouterProofs.Effect.Table.IsLive

/-! # Effect of `Table::find_expiry`

This is the only file that unfolds `table.Table.find_expiry_loop` and
`table.Table.find_expiry`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::find_expiry_loop` always terminates for any route slice and cursor. -/
theorem find_expiry_loop_spec (now : fictionet_stack.time.Instant)
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (first : I64) (at_ : Usize) :
    ∃ next : I64, table.Table.find_expiry_loop now routes first at_ = ok next := by
  generalize hk : routes.length - at_.val = k
  induction k generalizing first at_ with
  | zero =>
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val)
      rw [Slice.len_val]
      omega
    refine ⟨first, ?_⟩
    rw [table.Table.find_expiry_loop]
    simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : at_.val < routes.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val
      rw [Slice.len_val]
      exact hlt_len
    obtain ⟨⟨port, route⟩, hidx, _⟩ :=
      Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_len)
    obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by
      rw [Slice.len_val]; exact hlt_len)
    cases hexp : route.expires_at with
    | none =>
      obtain ⟨next, hrec⟩ := ih first at1 (by omega)
      refine ⟨next, ?_⟩
      rw [table.Table.find_expiry_loop]
      simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp, hat1]
      exact hrec
    | some end_ =>
      by_cases hlive : now.micros <= end_.micros
      · by_cases hlt' : end_.micros < first
        · obtain ⟨next, hrec⟩ := ih end_.micros at1 (by omega)
          refine ⟨next, ?_⟩
          rw [table.Table.find_expiry_loop]
          simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
            is_live_eq, hlive, decide_true, StackTime.total_micros_eq, hlt', hat1]
          exact hrec
        · obtain ⟨next, hrec⟩ := ih first at1 (by omega)
          refine ⟨next, ?_⟩
          rw [table.Table.find_expiry_loop]
          simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
            is_live_eq, hlive, decide_true, StackTime.total_micros_eq, hlt', hat1]
          exact hrec
      · obtain ⟨next, hrec⟩ := ih first at1 (by omega)
        refine ⟨next, ?_⟩
        rw [table.Table.find_expiry_loop]
        simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
          is_live_eq, hlive, decide_false, Bool.false_eq_true, hat1]
        exact hrec

/-- `Table::find_expiry` always succeeds and only updates `expiry`. -/
theorem find_expiry_spec {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) :
    ∃ first : I64,
      table.Table.find_expiry portRoom routeRoom t = ok { t with expiry := first } := by
  obtain ⟨routes, hall, _, _, _⟩ := Room.all_spec hRoutes t.routes
  obtain ⟨first, hloop⟩ := find_expiry_loop_spec t.now routes core.num.I64.MAX 0#usize
  refine ⟨first, ?_⟩
  unfold table.Table.find_expiry
  rw [hall, bind_ok, hloop, bind_ok]

/-- `Table::find_expiry` leaves `ports`, `routes`, `now`, `has_net`, `waiting`,
`limit`, and `identification` unchanged. -/
theorem find_expiry_frame {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)}
    {routesIn : Routes → List (Usize × fictionet_net.iface.types.Route)}
    (hRoutes : Keeps routeRoom routesIn)
    (t t' : table.Table Ports Routes)
    (h : table.Table.find_expiry portRoom routeRoom t = ok t') :
    t'.ports = t.ports ∧ t'.routes = t.routes ∧ t'.now = t.now ∧
    t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
    t'.limit = t.limit ∧ t'.identification = t.identification := by
  obtain ⟨first, hf⟩ := find_expiry_spec portRoom hRoutes t
  rw [hf] at h
  simp only [ok.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end RouterProofs.Table
