import FictionetRouter.Groups.table_Table_port
import FictionetRouter.Groups.table_Table_port_mut
import RouterProofs.Inv.Room

/-! # Effect of `Table::port` and `Table::port_mut`

This is the only file that unfolds `table.Table.port` and `table.Table.port_mut`.
It does not open `interface.at` or `interface.at_mut`. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::port` borrows `self.ports` and delegates to `interface.at`. -/
theorem port_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (port : Usize) :
    ∃ s : Slice (interface.Port D),
      portRoom.all t.ports = ok s ∧ s.val = portsIn t.ports ∧
      table.Table.port portRoom routeRoom t port = interface.at s port := by
  obtain ⟨s, hall, hs, _, _⟩ := Room.all_spec hPorts t.ports
  refine ⟨s, hall, hs, ?_⟩
  unfold table.Table.port
  rw [hall, bind_ok]

/-- `Table::port_mut` borrows `self.ports` mutably, delegates to
`interface.at_mut`, and writes same-length slice updates back into `self.ports`
without changing any other field of `t`. -/
theorem port_mut_spec {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (port : Usize)
    (hAt : ∀ s : Slice (interface.Port D),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s port = ok (o, at_back) ∧
        ∀ o', (at_back o').length = s.length) :
    ∃ (s : Slice (interface.Port D)) (all_back : Slice (interface.Port D) → Ports)
      (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
      portRoom.all_mut t.ports = ok (s, all_back) ∧ s.val = portsIn t.ports ∧
      interface.at_mut s port = ok (o, at_back) ∧
      table.Table.port_mut portRoom routeRoom t port =
        ok (o, fun o' => { t with ports := all_back (at_back o') }) ∧
      ∀ o', portsIn (all_back (at_back o')) = (at_back o').val ∧
        (portsIn (all_back (at_back o'))).length = (portsIn t.ports).length := by
  obtain ⟨s, all_back, hmut, hs, hlen, _, hback⟩ := Room.change_spec hPorts t.ports
  obtain ⟨o, at_back, hat, hsame⟩ := hAt s
  refine ⟨s, all_back, o, at_back, hmut, hs, hat, ?_, ?_⟩
  · unfold table.Table.port_mut
    simp only [hmut, bind_ok, uncurry_apply_pair, hat]
  · intro o'
    have hval := hback (at_back o') (hsame o')
    refine ⟨hval, ?_⟩
    rw [hval]
    have := hsame o'
    simpa only [Slice.length, hs] using this

/-- Element-wise contract for `interface.at_mut`: preserves slice length, leaves
every port `j ≠ p.val` unchanged, and writes `o'` back at `p.val` when that
slot holds a used port. -/
def AtMutFrame {D : Type} (s : Slice (interface.Port D)) (p : Usize)
    (o : Option (interface.Used D))
    (at_back : Option (interface.Used D) → Slice (interface.Port D)) : Prop :=
  (∀ o', (at_back o').length = s.length) ∧
  (∀ o' j, j ≠ p.val → (at_back o').val[j]? = s.val[j]?) ∧
  (∀ o', (at_back o').val[p.val]? =
    (s.val[p.val]?).map fun pt =>
      match pt.used with
      | none => ⟨none⟩
      | some u => ⟨some (o'.getD u)⟩) ∧
  (o = (s.val[p.val]?).bind (·.used))

/-- A `Used` port update that only changes metadata (`limit`, `counts`, or
`waiting`), preserving `device`, `link`, `device_mtu`, `own`, `wake`, and
`has_more`. -/
def UsedOnlyMeta {D : Type} (u u' : interface.Used D) : Prop :=
  u'.device = u.device ∧ u'.link = u.link ∧ u'.device_mtu = u.device_mtu ∧
  u'.own = u.own ∧ u'.wake = u.wake ∧ u'.has_more = u.has_more

/-- Two port lists have the same length and differ at most in metadata fields
(`limit`, `counts`, `waiting`) of already-used ports. -/
def PortsOnlyMeta {D : Type} (ps ps' : List (interface.Port D)) : Prop :=
  ps'.length = ps.length ∧
  ∀ j : Nat, match (ps[j]? : Option (interface.Port D)), (ps'[j]? : Option (interface.Port D)) with
    | some p1, some p2 =>
      match p1.used, p2.used with
      | some u, some u' => UsedOnlyMeta u u'
      | u1, u2 => u1 = u2
    | p1, p2 => p1 = p2

theorem portsOnlyMeta_refl {D : Type} (ps : List (interface.Port D)) :
    PortsOnlyMeta ps ps := by
  refine ⟨rfl, fun j => ?_⟩
  cases ps[j]? with
  | none => rfl
  | some pt =>
    cases pt with
    | mk u =>
      cases u with
      | none => rfl
      | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Table::port_mut` with full element-wise frame propagation from
`interface.at_mut`. -/
theorem port_mut_frame {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)}
    {portsIn : Ports → List (interface.Port D)}
    (hPorts : Keeps portRoom portsIn)
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (port : Usize)
    (hAt : ∀ s : Slice (interface.Port D),
      ∃ (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
        interface.at_mut s port = ok (o, at_back) ∧ AtMutFrame s port o at_back) :
    ∃ (s : Slice (interface.Port D)) (all_back : Slice (interface.Port D) → Ports)
      (o : Option (interface.Used D)) (at_back : Option (interface.Used D) → Slice (interface.Port D)),
      portRoom.all_mut t.ports = ok (s, all_back) ∧ s.val = portsIn t.ports ∧
      interface.at_mut s port = ok (o, at_back) ∧
      o = (portsIn t.ports)[port.val]?.bind (·.used) ∧
      table.Table.port_mut portRoom routeRoom t port =
        ok (o, fun o' => { t with ports := all_back (at_back o') }) ∧
      ∀ o', portsIn (all_back (at_back o')) = (at_back o').val ∧
        (portsIn (all_back (at_back o'))).length = (portsIn t.ports).length ∧
        (∀ j, j ≠ port.val → (portsIn (all_back (at_back o')))[j]? = (portsIn t.ports)[j]?) ∧
        (portsIn (all_back (at_back o')))[port.val]? =
          ((portsIn t.ports)[port.val]?).map (fun pt =>
            match pt.used with
            | none => ⟨none⟩
            | some u => ⟨some (o'.getD u)⟩) := by
  obtain ⟨s, all_back, hmut, hs, hlen, _, hback⟩ := Room.change_spec hPorts t.ports
  obtain ⟨o, at_back, hat, hlen_at, hne_at, heq_at, ho_at⟩ := hAt s
  refine ⟨s, all_back, o, at_back, hmut, hs, hat, by rw [← hs]; exact ho_at, ?_, ?_⟩
  · unfold table.Table.port_mut
    simp only [hmut, bind_ok, uncurry_apply_pair, hat]
  · intro o'
    have hval := hback (at_back o') (hlen_at o')
    refine ⟨hval, ?_, ?_, ?_⟩
    · rw [hval]
      have := hlen_at o'
      simpa only [Slice.length, hs] using this
    · intro j hj
      rw [hval, hne_at o' j hj, hs]
    · rw [hval, heq_at o', hs]

/-- Writing back `none` or a metadata-only update through `port_mut_frame`
satisfies `PortsOnlyMeta`. -/
theorem portsOnlyMeta_of_write {D : Type} {ps ps' : List (interface.Port D)} {port : Usize}
    {o o' : Option (interface.Used D)}
    (ho : o = ps[port.val]?.bind (·.used))
    (hlen : ps'.length = ps.length)
    (hne : ∀ j, j ≠ port.val → ps'[j]? = ps[j]?)
    (heq : ps'[port.val]? =
      (ps[port.val]?).map fun pt =>
        match pt.used with
        | none => ⟨none⟩
        | some u => ⟨some (o'.getD u)⟩)
    (hmeta : o' = none ∨ ∃ u u', o = some u ∧ o' = some u' ∧ UsedOnlyMeta u u') :
    PortsOnlyMeta ps ps' := by
  refine ⟨hlen, fun j => ?_⟩
  by_cases hj : j = port.val
  · subst hj
    rw [heq]
    cases hp : ps[port.val]? with
    | none => rfl
    | some pt =>
      cases pt with
      | mk u =>
        cases u with
        | none => rfl
        | some used =>
          simp only [Option.map_some]
          rcases hmeta with rfl | ⟨u0, u', ho0, rfl, hm⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          · rw [hp] at ho
            simp only [Option.bind_some] at ho
            have hu : u0 = used := Option.some.inj (ho0.symm.trans ho)
            subst hu
            exact hm
  · rw [hne j hj]
    cases ps[j]? with
    | none => rfl
    | some pt =>
      cases pt with
      | mk u =>
        cases u with
        | none => rfl
        | some _ => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end RouterProofs.Table
