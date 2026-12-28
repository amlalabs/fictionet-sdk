import FictionetRouterCounted.host_List_add_loop
import FictionetRouterCounted.host_List_add_all_loop
import FictionetRouterCounted.host_Router_addresses_loop0
import FictionetRouterCounted.host_Router_first_for_host_loop
import RouterProofs.Effect.Host.List
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Step bounds for `router/src/host.rs`

Counted bounds for `host.List.add`, `host.List.add_all`,
`host.Router.addresses`, and `host.Router.first_for_host`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

/-- Steps for one round of `host.List.add_loop`. -/
noncomputable abbrev listAddStepCost : Nat :=
  1 + 2 * fictionet_core.Counted.addresses.Cidr.impl.address.cost + kinds.same.cost

/-- Steps for the tail after `host.List.add_loop` exits. -/
noncomputable abbrev listAddBaseCost : Nat := 0

theorem host.List.add_loop.work_le (self : host.List) (new : fictionet_core.addresses.Cidr)
    («at» : Usize) :
    Bounded (host.List.add_loop self new «at»)
      ((self.len.val - «at».val) * listAddStepCost + listAddBaseCost) := by
  generalize hk : self.len.val - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [host.List.add_loop.eq_def]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» self.len (by scalar_tac)
      have hstep : self.len.val - «at».val = (self.len.val - nxt.val) + 1 := by scalar_tac
      have IH : Bounded (host.List.add_loop self new nxt)
          ((self.len.val - nxt.val) * listAddStepCost + listAddBaseCost) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddStepCost; omega)
      refine Bounded.bind_lift fun ic _ => ?_
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded ic)
        (fun a _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddStepCost; omega)
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded new)
        (fun a1 _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddStepCost; omega)
      refine Bounded.bind_sub (kinds.same.bounded a a1)
        (fun b _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddStepCost; omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.lift_known hnxt ?_
        exact IH.mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddStepCost; omega)
    · refine Bounded.bind_lift fun s _ => ?_
      dsimp only
      bound_ite
      · exact Bounded.pure_le _ _
      · exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _

theorem host.List.add.work_le (self : host.List) (new : fictionet_core.addresses.Cidr) :
    Bounded (host.List.add self new)
      (1 + self.len.val * listAddStepCost + listAddBaseCost) := by
  unfold host.List.add
  refine Bounded.bind_tick_sub ?_ (by omega)
  have hloop : Bounded (host.List.add_loop self new 0#usize)
      (self.len.val * listAddStepCost + listAddBaseCost) := by
    simpa [show (0#usize : Usize).val = 0 from rfl] using host.List.add_loop.work_le self new 0#usize
  exact Bounded.bind_sub hloop (fun _ _ _ => Bounded.pure_le _ _) (by omega)

/-- Upper bound for `host.List.add` when `self.len ≤ 8`. -/
noncomputable abbrev listAddMaxCost : Nat := 1 + 8 * listAddStepCost + listAddBaseCost

theorem host.List.add.work_le_8 (self : host.List) (new : fictionet_core.addresses.Cidr)
    (hlen : self.len.val ≤ 8) :
    Bounded (host.List.add self new) listAddMaxCost :=
  (host.List.add.work_le self new).mono (by
    unfold listAddMaxCost
    have := Nat.mul_le_mul_right listAddStepCost hlen
    omega)

/-- Steps for one round of `host.List.add_all_loop` when `self.len ≤ 8`. -/
noncomputable abbrev listAddAllStepCost : Nat :=
  1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
    kinds.is_link_local.cost + listAddMaxCost

private theorem list_add_preserves_len {self : host.List} {new : fictionet_core.addresses.Cidr}
    {r : core.result.Result Unit Error} {self' : host.List} {c : Nat}
    (hlen : self.len.val ≤ 8) (hrun : (host.List.add self new).run = ok ((r, self'), c)) :
    self'.len.val ≤ 8 := by
  have hraw := (host.List.add.erase self new (r, self')).mpr ⟨c, hrun⟩
  obtain ⟨r0, self0, hok, hlen0⟩ := RouterProofs.Effect.Host.list_add_ok self new hlen
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hok.symm.trans hraw))
  exact hlen0

theorem host.List.add_all_loop.work_le (self : host.List)
    (own : Slice fictionet_core.addresses.Cidr) («at» : Usize) (hlen : self.len.val ≤ 8) :
    Bounded (host.List.add_all_loop self own «at»)
      ((own.length - «at».val) * listAddAllStepCost) := by
  generalize hk : own.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing self «at» with
  | _ k ih =>
    subst hk
    rw [host.List.add_all_loop.eq_def]
    dsimp only
    bound_ite
    · rename_i h
      have hlenOwn : (Slice.len own).val = own.length := by simp [Slice.len]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (Slice.len own) (by scalar_tac)
      have hstep : own.length - «at».val = (own.length - nxt.val) + 1 := by scalar_tac
      have IH : ∀ s : host.List, s.len.val ≤ 8 →
          Bounded (host.List.add_all_loop s own nxt) ((own.length - nxt.val) * listAddAllStepCost) :=
        fun s hs => ih _ (by scalar_tac) s nxt hs rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
      refine Bounded.bind_lift fun gc _ => ?_
      refine Bounded.bind_sub (fictionet_core.Counted.addresses.Cidr.impl.address.bounded gc)
        (fun addr _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
      refine Bounded.bind_sub (kinds.is_link_local.bounded addr) (fun b _ _ => ?_) (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        refine Bounded.lift_known hnxt ?_
        exact (IH self hlen).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (host.List.add.work_le_8 self gc hlen) (fun p c hrun => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
        obtain ⟨r, self1⟩ := p
        have hlen1 := list_add_preserves_len hlen hrun
        refine Bounded.bind_lift fun cf _ => ?_
        cases cf with
        | Continue _ =>
          refine Bounded.lift_known hnxt ?_
          exact (IH self1 hlen1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold listAddAllStepCost; omega)
        | Break _ =>
          exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

theorem host.List.add_all.work_le {D : Type} (self : host.List) (used : interface.Used D)
    {A : Nat} (hlen : self.len.val ≤ 8)
    (hown : ∀ own c, (interface.Used.impl.own used).run = ok (own, c) → own.length ≤ A) :
    Bounded (host.List.add_all self used)
      (1 + interface.Used.impl.own.cost + A * listAddAllStepCost) := by
  unfold host.List.add_all
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (interface.Used.impl.own.bounded used) (fun own c hrun => ?_) (by omega)
  have hle := hown own c hrun
  exact (host.List.add_all_loop.work_le self own 0#usize hlen).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]
    have := Nat.mul_le_mul_right listAddAllStepCost hle
    omega)

private theorem list_add_all_preserves_len {D : Type} {self : host.List} {used : interface.Used D}
    {r : core.result.Result Unit Error} {self' : host.List} {c : Nat}
    (hlen : self.len.val ≤ 8) (hrun : (host.List.add_all self used).run = ok ((r, self'), c)) :
    self'.len.val ≤ 8 := by
  have hraw := (host.List.add_all.erase self used (r, self')).mpr ⟨c, hrun⟩
  unfold fictionet_router.host.List.add_all at hraw
  obtain ⟨own, _, hloop⟩ := Library.bind_ok_inv hraw
  obtain ⟨_, self0, hok, hlen0⟩ := RouterProofs.Effect.Host.list_add_all_loop_ok self own 0#usize hlen
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj (hok.symm.trans hloop))
  exact hlen0

/-- Steps for one round of `host.Router.addresses_loop0` or `addresses_loop1`. -/
noncomputable abbrev addressesStepCost (A : Nat) : Nat :=
  2 + interface.Used.impl.own.cost + A * listAddAllStepCost

theorem host.Router.addresses_loop0.work_le {D : Type} (list : host.List)
    (ports : Slice (interface.Port D)) (port : Usize) {A : Nat} (hlen : list.len.val ≤ 8)
    (hown : ∀ (used : interface.Used D) own c,
      (interface.Used.impl.own used).run = ok (own, c) → own.length ≤ A) :
    Bounded (host.Router.addresses_loop0 list ports port)
      ((ports.length - port.val) * addressesStepCost A) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing list port with
  | _ k ih =>
    subst hk
    rw [host.Router.addresses_loop0.eq_def]
    dsimp only
    bound_ite
    · rename_i h
      have hlenP : (Slice.len ports).val = ports.length := by simp [Slice.len]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
      have hstep : ports.length - port.val = (ports.length - nxt.val) + 1 := by scalar_tac
      have IH : ∀ l : host.List, l.len.val ≤ 8 →
          Bounded (host.Router.addresses_loop0 l ports nxt)
            ((ports.length - nxt.val) * addressesStepCost A) :=
        fun l hl => ih _ (by scalar_tac) l nxt hl rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
      refine Bounded.bind_lift fun p _ => ?_
      cases p.used with
      | none =>
        refine Bounded.lift_known hnxt ?_
        exact (IH list hlen).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
      | some used =>
        refine Bounded.bind_sub (host.List.add_all.work_le list used hlen (hown used))
          (fun res c hrun => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
        obtain ⟨r, list1⟩ := res
        have hlen1 := list_add_all_preserves_len hlen hrun
        refine Bounded.bind_lift fun cf _ => ?_
        cases cf with
        | Continue _ =>
          refine Bounded.lift_known hnxt ?_
          exact (IH list1 hlen1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
        | Break _ => exact (Bounded.lift _).mono (by omega)
    · exact Bounded.pure_le _ _

theorem host.Router.addresses_loop1.work_le {D : Type} (list : host.List)
    (ports : Slice (interface.Port D)) (port : Usize) {A : Nat} (hlen : list.len.val ≤ 8)
    (hown : ∀ (used : interface.Used D) own c,
      (interface.Used.impl.own used).run = ok (own, c) → own.length ≤ A) :
    Bounded (host.Router.addresses_loop1 list ports port)
      ((ports.length - port.val) * addressesStepCost A) := by
  generalize hk : ports.length - port.val = k
  induction k using Nat.strong_induction_on generalizing list port with
  | _ k ih =>
    subst hk
    rw [host.Router.addresses_loop1.eq_def]
    dsimp only
    bound_ite
    · rename_i h
      have hlenP : (Slice.len ports).val = ports.length := by simp [Slice.len]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
      have hstep : ports.length - port.val = (ports.length - nxt.val) + 1 := by scalar_tac
      have IH : ∀ l : host.List, l.len.val ≤ 8 →
          Bounded (host.Router.addresses_loop1 l ports nxt)
            ((ports.length - nxt.val) * addressesStepCost A) :=
        fun l hl => ih _ (by scalar_tac) l nxt hl rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
      refine Bounded.bind_lift fun p _ => ?_
      cases p.used with
      | none =>
        refine Bounded.lift_known hnxt ?_
        exact (IH list hlen).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
      | some used =>
        refine Bounded.bind_sub (host.List.add_all.work_le list used hlen (hown used))
          (fun res c hrun => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
        obtain ⟨r, list1⟩ := res
        have hlen1 := list_add_all_preserves_len hlen hrun
        refine Bounded.bind_lift fun cf _ => ?_
        cases cf with
        | Continue _ =>
          refine Bounded.lift_known hnxt ?_
          exact (IH list1 hlen1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold addressesStepCost; omega)
        | Break _ => exact (Bounded.lift _).mono (by omega)
    · exact Bounded.pure_le _ _

theorem host.Router.addresses.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {P A Kdef : Nat}
    (hdef : Bounded (table.Table.default_port portRoom routeRoom self.table) Kdef)
    (hports : ∀ s, portRoom.all self.table.ports = ok s → s.length ≤ P)
    (hown : ∀ (used : interface.Used D) own c,
      (interface.Used.impl.own used).run = ok (own, c) → own.length ≤ A) :
    Bounded (host.Router.addresses portRoom routeRoom slotRoom rule dev self)
      (1 + Kdef + (P + 1) * addressesStepCost A + 1) := by
  unfold host.Router.addresses
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hdef (fun o _ _ => ?_) (by omega)
  have h0len : (0#usize : Usize).val ≤ 8 := by decide
  cases o with
  | none =>
    refine Bounded.bind_storage_sub (fun s hs => ?_) (by omega)
    have hps : s.length ≤ P := hports s hs
    exact (host.Router.addresses_loop0.work_le _ s 0#usize h0len hown).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      rw [h0, Nat.sub_zero]
      have hmul : s.length * addressesStepCost A ≤ P * addressesStepCost A :=
        Nat.mul_le_mul_right (addressesStepCost A) hps
      have hexp : (P + 1) * addressesStepCost A = P * addressesStepCost A + addressesStepCost A := by
        rw [Nat.add_mul, Nat.one_mul]
      omega)
  | some used =>
    have hexp : (P + 1) * addressesStepCost A = P * addressesStepCost A + addressesStepCost A := by
      rw [Nat.add_mul, Nat.one_mul]
    refine Bounded.bind_sub (host.List.add_all.work_le _ used h0len (hown used))
      (fun res c hrun => ?_) (by unfold addressesStepCost at *; omega)
    obtain ⟨r, list⟩ := res
    have hlen := list_add_all_preserves_len h0len hrun
    refine Bounded.bind_lift fun cf _ => ?_
    cases cf with
    | Continue _ =>
      refine Bounded.bind_storage_sub (fun s hs => ?_) (by unfold addressesStepCost at *; omega)
      have hps : s.length ≤ P := hports s hs
      exact (host.Router.addresses_loop1.work_le list s 0#usize hlen hown).mono (by
        have h0 : (0#usize : Usize).val = 0 := rfl
        rw [h0, Nat.sub_zero]
        have hmul : s.length * addressesStepCost A ≤ P * addressesStepCost A :=
          Nat.mul_le_mul_right (addressesStepCost A) hps
        unfold addressesStepCost at *
        omega)
    | Break _ => exact (Bounded.lift _).mono (by omega)

/-- Steps for one round of `host.Router.first_for_host_loop`. -/
noncomputable abbrev firstForHostStepCost : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + queue.Queue.after.cost

theorem host.Router.first_for_host_loop.work_le {Slots : Type} {MTU : Usize}
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (next : Option queue.Place) (q : queue.Queue Slots) (steps : Usize) {S : Nat}
    (hlen : ∀ i c, (queue.Queue.len slotRoom q).run = ok (i, c) → i.val ≤ S) :
    Bounded (host.Router.first_for_host_loop slotRoom next q steps)
      ((S - steps.val) * firstForHostStepCost + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next steps with
  | _ k ih =>
    subst hk
    rw [host.Router.first_for_host_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom q) (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ p, Bounded (host.Router.first_for_host_loop slotRoom p q nxt)
            ((S - nxt.val) * firstForHostStepCost + (1 + queue.Queue.len.cost)) :=
          fun p => ih _ (by omega) p nxt rfl
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom q place.at) (fun s _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold firstForHostStepCost; omega)
        cases s.held.hop with
        | Host =>
          refine Bounded.bind_sub (Bounded.pure true) (fun b _ hb => ?_) (by omega)
          simp only [C.run, C.pure, ok.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, _⟩ := hb
          simp only [↓reduceIte]
          exact Bounded.pure_le _ _
        | Port _ _ =>
          refine Bounded.bind_sub (Bounded.pure false) (fun b _ hb => ?_) (by omega)
          simp only [C.run, C.pure, ok.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, _⟩ := hb
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.bind_sub (queue.Queue.after.bounded slotRoom q place) (fun next1 _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold firstForHostStepCost; omega)
          refine Bounded.lift_known hnxt ?_
          exact (IH next1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold firstForHostStepCost; omega)
      · exact Bounded.pure_le _ _

theorem host.Router.first_for_host.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {S : Nat}
    (hlen : ∀ i c, (queue.Queue.len slotRoom self.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (host.Router.first_for_host portRoom routeRoom slotRoom rule dev self)
      (1 + queue.Queue.impl.first.cost + S * firstForHostStepCost + (1 + queue.Queue.len.cost)) := by
  unfold host.Router.first_for_host
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue) (fun next _ _ => ?_) (by omega)
  exact (host.Router.first_for_host_loop.work_le slotRoom next self.queue 0#usize hlen).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

end fictionet_router.Counted
