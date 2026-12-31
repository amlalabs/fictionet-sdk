import RouterProofs.Contained.Top.FinalContained
import RouterProofs.Effect.Table.Port
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Router.Basic
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_send_own_loop
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_drop_for
import FictionetRouter.Groups.router_Router_drop_packet
import FictionetRouter.Groups.table_Table_report
import FictionetRouter.Groups.table_Table_may_tell
import FictionetLayerLink.Groups.nd_Nd_assigned_source_loop
import FictionetLayerLink.Groups.nd_Nd_has_tentative_loop
import LinkLayer.Effect.MarkKept.EveryCall
import LinkLayer.Effect.Unblocked
import CoreProofs.Lemmas.Loop.For
import CoreProofs.Lemmas.Loop.Admissible

/-! # Post-poll timeliness (`PollInTimeObl`) outside tentative address resolution

Proves refusal monotonicity across `Router.poll` and shows that every active
unrefused port finishes `poll` with `Link.prepare` returning `none` at the
current millisecond clock. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## 1. Tentative-only IPv6 predicate and port-list refusal relations -/

abbrev linkPrepare :=
  fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem

/-- Exact concrete link state where IPv6 neighbor discovery suspends
solicitations while waiting for tentative address detection: Ethernet medium
with no assigned IPv6 source and at least one tentative address. -/
def IsIpv6TentativeOnly (l : PLink) : Prop :=
  l.medium = .Ethernet ∧
  fictionet_layer_link.nd.Nd.assigned_source placesMem l.nd = ok 0#u128 ∧
  fictionet_layer_link.nd.Nd.has_tentative placesMem l.nd = ok true

/-- Every active port keeps its occupancy and its device refusal count never decreases. -/
abbrev PortsRefusalsMono {D : Type} :=
  PortsRel (D := Recorded D) (fun u u' => u.device.refusals ≤ u'.device.refusals)

/-- Refusals are monotone everywhere, and every port `j ≠ port` keeps its
exact `link` and `device.refusals`. -/
def PortsServeRel {D : Type} (port : Nat) (ps ps' : List (interface.Port (Recorded D))) : Prop :=
  PortsRefusalsMono ps ps' ∧
  ∀ j, j ≠ port → match ps[j]?, ps'[j]? with
    | some p1, some p2 => match p1.used, p2.used with
        | some u1, some u2 => u2.link = u1.link ∧ u2.device.refusals = u1.device.refusals
        | u1, u2 => u1 = u2
    | p1, p2 => p1 = p2

/-- If port `port` starts with `deferred = .Never` and suffers no new device
refusals, it ends with `deferred = .Never`. -/
def PortsUnrefusedDefNever {D : Type} (port : Nat) (ps ps' : List (interface.Port (Recorded D))) : Prop :=
  ∀ u1 u2, (ps[port]?).bind (·.used) = some u1 → (ps'[port]?).bind (·.used) = some u2 →
    u1.link.deferred = .Never → u2.device.refusals = u1.device.refusals → u2.link.deferred = .Never

theorem portsUnrefusedDefNever_refl {D : Type} (port : Nat) (ps : List (interface.Port (Recorded D))) :
    PortsUnrefusedDefNever port ps ps := fun _ _ h1 h2 hd _ => by
  rw [h1] at h2; obtain rfl := Option.some.inj h2; exact hd

theorem portsUnrefusedDefNever_trans {D : Type} {port : Nat}
    {ps1 ps2 ps3 : List (interface.Port (Recorded D))}
    (hm1 : PortsRefusalsMono ps1 ps2) (hm2 : PortsRefusalsMono ps2 ps3)
    (hd1 : PortsUnrefusedDefNever port ps1 ps2) (hd2 : PortsUnrefusedDefNever port ps2 ps3) :
    PortsUnrefusedDefNever port ps1 ps3 := by
  intro u1 u3 h1 h3 hdef heq
  have h12 := hm1.2 port; have h23 := hm2.2 port
  cases a1 : ps1[port]? <;> simp only [a1, Option.bind_none, Option.bind_some] at h1 h12
  · cases h1
  · rename_i p1; rcases p1 with ⟨o1⟩; cases o1 with
    | none => cases h1
    | some x1 =>
      obtain rfl := (Option.some.inj h1).symm
      cases a2 : ps2[port]? <;> simp only [a2] at h12 h23
      · cases h12
      · rename_i p2; rcases p2 with ⟨o2⟩; cases o2 with
        | none => cases h12
        | some x2 =>
          cases a3 : ps3[port]? <;> simp only [a3, Option.bind_none, Option.bind_some] at h3 h23
          · cases h3
          · rename_i p3; rcases p3 with ⟨o3⟩; cases o3 with
            | none => cases h3
            | some x3 =>
              obtain rfl := (Option.some.inj h3).symm
              have hle1 : u1.device.refusals ≤ x2.device.refusals := h12
              have hle2 : x2.device.refusals ≤ u3.device.refusals := h23
              exact hd2 x2 u3 (by rw [a2]; rfl) (by rw [a3]; rfl)
                (hd1 u1 x2 (by rw [a1]; rfl) (by rw [a2]; rfl) hdef (by omega)) (by omega)

theorem portsUnrefusedDefNever_of_onlyMeta {D : Type} (port : Nat) {ps ps' : List (interface.Port (Recorded D))}
    (hm : Table.PortsOnlyMeta ps ps') : PortsUnrefusedDefNever port ps ps' := by
  intro u1 u2 h1 h2 hdef _
  have hj := hm.2 port
  cases a1 : ps[port]? <;> cases a2 : ps'[port]? <;> simp only [a1, a2, Option.bind_none, Option.bind_some] at hj h1 h2
  · cases h1
  · cases h1
  · cases h2
  · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
    cases o1 <;> cases o2 <;> simp only at hj h1 h2
    · cases h1
    · cases h1
    · cases h2
    · obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; rw [hj.2.1]; exact hdef

theorem portsRefusalsMono_refl {D : Type} (ps : List (interface.Port (Recorded D))) :
    PortsRefusalsMono ps ps :=
  portsRel_refl (fun _ => Nat.le_refl _) ps

theorem portsRefusalsMono_trans {D : Type} {ps1 ps2 ps3 : List (interface.Port (Recorded D))}
    (h1 : PortsRefusalsMono ps1 ps2) (h2 : PortsRefusalsMono ps2 ps3) : PortsRefusalsMono ps1 ps3 :=
  portsRel_trans (fun (u1 u2 u3 : interface.Used (Recorded D)) (a : u1.device.refusals ≤ u2.device.refusals) (b : u2.device.refusals ≤ u3.device.refusals) => Nat.le_trans a b) h1 h2

theorem portsRefusalsMono_of_onlyMeta {D : Type} {ps ps' : List (interface.Port (Recorded D))}
    (hm : Table.PortsOnlyMeta ps ps') : PortsRefusalsMono ps ps' :=
  portsRel_mono (fun _ _ h => by rw [h.1]) hm

theorem refusalsAt_le_of_mono {D : Type} {ps ps' : List (interface.Port (Recorded D))}
    (h : PortsRefusalsMono ps ps') (q : Nat) : refusalsAt ps q ≤ refusalsAt ps' q := by
  have hj := h.2 q; unfold refusalsAt
  cases h1 : ps[q]? <;> cases h2 : ps'[q]? <;> simp only [h1, h2] at hj ⊢
  · exact Nat.le_refl 0
  · cases hj
  · cases hj
  · rename_i p1 p2; rcases p1 with ⟨u1⟩; rcases p2 with ⟨u2⟩
    cases u1 <;> cases u2 <;> simp only at hj ⊢
    · exact Nat.le_refl 0
    · cases hj
    · cases hj
    · exact hj

theorem portsServeRel_refl {D : Type} (port : Nat) (ps : List (interface.Port (Recorded D))) :
    PortsServeRel port ps ps :=
  ⟨portsRefusalsMono_refl ps, fun j _ => by
    cases ps[j]? with
    | none => rfl
    | some pt => cases pt with | mk u => cases u with | none => rfl | some _ => exact ⟨rfl, rfl⟩⟩

theorem portsServeRel_trans {D : Type} {port : Nat} {ps1 ps2 ps3 : List (interface.Port (Recorded D))}
    (h1 : PortsServeRel port ps1 ps2) (h2 : PortsServeRel port ps2 ps3) : PortsServeRel port ps1 ps3 := by
  refine ⟨portsRefusalsMono_trans h1.1 h2.1, fun j hj => ?_⟩
  have m1 := h1.2 j hj; have m2 := h2.2 j hj
  cases a1 : ps1[j]? with
  | none =>
    cases a2 : ps2[j]? with
    | none =>
      cases a3 : ps3[j]? with
      | none => rfl
      | some _ => simp only [a2, a3] at m2; cases m2
    | some _ => simp only [a1, a2] at m1; cases m1
  | some p1 =>
    cases a2 : ps2[j]? with
    | none => simp only [a1, a2] at m1; cases m1
    | some p2 =>
      cases a3 : ps3[j]? with
      | none => simp only [a2, a3] at m2; cases m2
      | some p3 =>
        simp only [a1, a2] at m1; simp only [a2, a3] at m2; dsimp only
        cases u1 : p1.used with
        | none =>
          cases u2 : p2.used with
          | none =>
            cases u3 : p3.used with
            | none => rfl
            | some _ => simp only [u2, u3] at m2; cases m2
          | some _ => simp only [u1, u2] at m1; cases m1
        | some x1 =>
          cases u2 : p2.used with
          | none => simp only [u1, u2] at m1; cases m1
          | some x2 =>
            cases u3 : p3.used with
            | none => simp only [u2, u3] at m2; cases m2
            | some x3 =>
              simp only [u1, u2] at m1; simp only [u2, u3] at m2; dsimp only
              exact ⟨m2.1.trans m1.1, m2.2.trans m1.2⟩

theorem portsServeRel_of_onlyMeta {D : Type} (port : Nat) {ps ps' : List (interface.Port (Recorded D))}
    (hm : Table.PortsOnlyMeta ps ps') : PortsServeRel port ps ps' := by
  refine ⟨portsRefusalsMono_of_onlyMeta hm, fun j _ => ?_⟩
  have hj := hm.2 j
  cases a1 : ps[j]? <;> cases a2 : ps'[j]? <;> simp only [a1, a2] at hj ⊢
  · exact hj
  · exact hj
  · rename_i p1 p2
    cases u1 : p1.used <;> cases u2 : p2.used <;> simp only [u1, u2] at hj ⊢
    · exact hj
    · exact hj
    · exact ⟨hj.2.1, by rw [hj.1]⟩

theorem portsServeRel_of_portMut {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port (Recorded D))}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (port : Usize) :
    ∃ (all_back : Slice (interface.Port (Recorded D)) → Ports)
      (o : Option (interface.Used (Recorded D)))
      (at_back : Option (interface.Used (Recorded D)) → Slice (interface.Port (Recorded D))),
      o = (portsIn t.ports)[port.val]?.bind (·.used) ∧
      table.Table.port_mut portRoom routeRoom t port =
        ok (o, fun o' => { t with ports := all_back (at_back o') }) ∧
      (∀ o', (∀ u u', o = some u → o' = some u' → u.device.refusals ≤ u'.device.refusals) →
        PortsServeRel port.val (portsIn t.ports) (portsIn (all_back (at_back o')))) ∧
      (∀ u u', o = some u →
        (portsIn (all_back (at_back (some u'))))[port.val]? = some ⟨some u'⟩ ∧
        refusalsAt (portsIn t.ports) port.val = u.device.refusals ∧
        refusalsAt (portsIn (all_back (at_back (some u')))) port.val = u'.device.refusals) := by
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
  refine ⟨all_back, o, at_back, ho, hpm, fun o' href => ?_, fun u u' hou => ?_⟩
  · obtain ⟨_, hlen, hne, heq⟩ := hback o'
    refine ⟨⟨hlen, fun j => ?_⟩, fun j hj => ?_⟩
    · by_cases hjp : j = port.val
      · subst hjp; rw [heq]
        cases hp : (portsIn t.ports)[port.val]? with
        | none => rfl
        | some pt =>
          cases pt with
          | mk ou =>
            cases ou with
            | none => rfl
            | some u =>
              simp only [Option.map_some]
              cases o' with
              | none => exact Nat.le_refl _
              | some u' => exact href u u' (by rw [ho, hp, Option.bind_some]) rfl
      · rw [hne j hjp]; exact (portsRefusalsMono_refl _).2 j
    · rw [hne j hj]; exact (portsServeRel_refl port.val _).2 j hj
  · obtain ⟨_, _, _, heq⟩ := hback (some u')
    have hget := port_getElem?_of_bind_some (ho.symm.trans hou)
    have heq' : (portsIn (all_back (at_back (some u'))))[port.val]? = some ⟨some u'⟩ := by
      rw [heq, hget]; rfl
    exact ⟨heq', by simp only [refusalsAt, hget], by simp only [refusalsAt, heq']⟩

theorem portsServeRel_ne_refusals {D : Type} {port j : Nat}
    {ps ps' : List (interface.Port (Recorded D))}
    (h : PortsServeRel port ps ps') (hne : j ≠ port) :
    refusalsAt ps' j = refusalsAt ps j := by
  have hj := h.2 j hne; unfold refusalsAt
  cases a1 : ps[j]? with
  | none =>
    cases a2 : ps'[j]? with
    | none => rfl
    | some _ => simp only [a1, a2] at hj; cases hj
  | some p1 =>
    cases a2 : ps'[j]? with
    | none => simp only [a1, a2] at hj; cases hj
    | some p2 =>
      rw [a1, a2] at hj
      rcases p1 with ⟨u1⟩; rcases p2 with ⟨u2⟩
      cases u1 <;> cases u2 <;> simp only at hj ⊢
      · cases hj
      · cases hj
      · exact hj.2

/-! ## 2. Concrete `PortsRefusalsMono` and `PortsServeRel` across `Router.poll` -/

section PollRefusals

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts

theorem table_count_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin} {end_ : table.End}
    (hrun : table.Table.count portRoom routeRoom t from_ end_ = ok t') :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧ t'.now = t.now := by
  unfold table.Table.count at hrun
  cases from_ with
  | Host => obtain rfl := Library.ok_inj hrun; exact ⟨Table.portsOnlyMeta_refl _, rfl⟩
  | Port port =>
    obtain ⟨_, _, o, _, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
    simp only [hpm, bind_ok, uncurry_apply_pair] at hrun
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl), rfl⟩
    | some u =>
      cases end_ <;> (
        simp only [bind_ok, uncurry_apply_pair] at hrun
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain rfl := Library.ok_inj h1
        obtain ⟨_, hlen, hne, heq⟩ := hback (some _)
        exact ⟨Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inr ⟨u, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩)

theorem table_set_waiting_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin} {n : Usize}
    (hrun : table.Table.set_waiting portRoom routeRoom t from_ n = ok t') :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧ t'.now = t.now := by
  unfold table.Table.set_waiting at hrun
  cases from_ with
  | Host => obtain rfl := Library.ok_inj hrun; exact ⟨Table.portsOnlyMeta_refl _, rfl⟩
  | Port port =>
    obtain ⟨_, _, o, _, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
    simp only [hpm, bind_ok, uncurry_apply_pair] at hrun
    cases o with
    | none =>
      obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact ⟨Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl), rfl⟩
    | some u =>
      obtain rfl := Library.ok_inj hrun; obtain ⟨_, hlen, hne, heq⟩ := hback (some _)
      exact ⟨Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inr ⟨u, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩), rfl⟩

theorem table_one_goes_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin}
    (hrun : table.Table.one_goes portRoom routeRoom t from_ = ok t') :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧ t'.now = t.now := by
  unfold table.Table.one_goes at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  simp only [lift, bind_ok] at h1; exact table_set_waiting_onlyMeta portRoom routeRoom hPorts h1

theorem table_one_waits_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin}
    (hrun : table.Table.one_waits portRoom routeRoom t from_ = ok t') :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧ t'.now = t.now := by
  unfold table.Table.one_waits at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  simp only [lift, bind_ok] at h1; exact table_set_waiting_onlyMeta portRoom routeRoom hPorts h1

theorem table_may_tell_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin} {b : Bool}
    (hrun : table.Table.may_tell portRoom routeRoom t from_ = ok (b, t')) :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.may_tell at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  cases from_ with
  | Host =>
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact Table.portsOnlyMeta_refl _
  | Port port =>
    obtain ⟨_, _, o, _, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
    simp only [hpm, bind_ok, uncurry_apply_pair] at h1
    cases o with
    | none =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; obtain ⟨_, hlen, hne, heq⟩ := hback none
      exact Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)
    | some u =>
      obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; obtain ⟨_, hlen, hne, heq⟩ := hback (some _)
      exact Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inr ⟨u, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem table_report_onlyMeta {t t' : table.Table Ports Routes} {from_ : rules.Origin}
    {seen : header.Seen} {rep : message.Report} {most : Usize} {out out' : Array U8 1280#usize} {res : Option Usize}
    (hrun : table.Table.report portRoom routeRoom t from_ seen rep most out = ok (res, t', out')) :
    Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.report at hrun; obtain ⟨b, _, h1⟩ := Library.bind_ok_inv hrun
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h1; exact Table.portsOnlyMeta_refl _
  | true =>
    simp only [↓reduceIte] at h1; obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h2; exact Table.portsOnlyMeta_refl _
    | Hop _ =>
      obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h3; exact Table.portsOnlyMeta_refl _
      | some _ =>
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨⟨b1, t1⟩, hmt, h5⟩ := Library.bind_ok_inv h4
        simp only [uncurry_apply_pair] at h5; have hm := table_may_tell_onlyMeta portRoom routeRoom hPorts hmt
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; exact hm
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h5; obtain ⟨⟨o1, _⟩, _, h6⟩ := Library.bind_ok_inv h5
          simp only [uncurry_apply_pair] at h6
          cases o1 with
          | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; exact hm
          | some _ =>
            dsimp only at h6; split at h6 <;> (obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; exact hm)

theorem drop_for_onlyMeta {s after : router.Router Ports Routes Slots R} {place : queue.Place} {end_ : table.End}
    {next' : Option queue.Place}
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', after)) :
    Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now := by
  unfold router.Router.drop_for at hrun; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨t1, ht1, hdp⟩ := Library.bind_ok_inv h1
  have hm1 : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn t1.ports) ∧ t1.now = s.table.now := by
    cases hmade : sl.held.is_made with
    | true => rw [hmade, ite_eq_left rfl] at ht1; obtain rfl := Library.ok_inj ht1; exact ⟨Table.portsOnlyMeta_refl _, rfl⟩
    | false => rw [hmade, ite_eq_right (by decide)] at ht1; exact table_count_onlyMeta portRoom routeRoom hPorts ht1
  unfold router.Router.drop_packet at hdp; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv hdp
  obtain ⟨t2, hgoes, h3⟩ := Library.bind_ok_inv h2; obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
  simp only [uncurry_apply_pair] at h4; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5
  have hm2 := table_one_goes_onlyMeta portRoom routeRoom hPorts hgoes
  exact ⟨portsRel_trans (fun _ _ _ a b =>
    ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1,
     b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.1.trans a.2.2.2.2.1, b.2.2.2.2.2.trans a.2.2.2.2.2⟩) hm1.1 hm2.1,
    hm2.2.trans hm1.2⟩

private theorem send_from_loop_serveRel (at_ : Usize) (b allowFresh : Bool) (now : Instant) (ms : U64)
    (port : Usize) (next_hop : fictionet_core.addresses.Address) :
    ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize)
      (out : router.Sent × table.Table Ports Routes × queue.Queue Slots),
      router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
        t q at_ b allowFresh now ms port next_hop sent = ok out →
      PortsServeRel port.val (portsIn t.ports) (portsIn out.2.1.ports) ∧ out.2.1.now = t.now ∧
      PortsUnrefusedDefNever port.val (portsIn t.ports) (portsIn out.2.1.ports) := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ t q sent out, f t q sent = ok out →
      PortsServeRel port.val (portsIn t.ports) (portsIn out.2.1.ports) ∧ out.2.1.now = t.now ∧
      PortsUnrefusedDefNever port.val (portsIn t.ports) (portsIn out.2.1.ports))
  · exact Loop.answers_admissible3 _
  · intro _ ih t q sent out hrun
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨all_back, o, at_back, ho, hpm, hsr, hat⟩ := portsServeRel_of_portMut hPorts routeRoom t port
    rw [hpm, bind_ok] at h2; simp only [uncurry_apply_pair] at h2
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h2
      refine ⟨hsr none (fun _ _ h => by cases h), rfl, fun u1 _ h1' _ _ _ => ?_⟩
      rw [← ho] at h1'; cases h1'
    | some used =>
      have hstep : ∀ u' : interface.Used (Recorded D), used.device.refusals ≤ u'.device.refusals →
          PortsServeRel port.val (portsIn t.ports) (portsIn (all_back (at_back (some u')))) :=
        fun u' hu => hsr (some u') (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact hu)
      have hdef_step : ∀ u' : interface.Used (Recorded D),
          (used.link.deferred = .Never → u'.device.refusals = used.device.refusals → u'.link.deferred = .Never) →
          PortsUnrefusedDefNever port.val (portsIn t.ports) (portsIn (all_back (at_back (some u')))) := by
        intro u' hdu u1 u2 h1' h2' hdef heq
        rw [← ho] at h1'; obtain rfl := Option.some.inj h1'
        have hg := (hat used u' rfl).1
        rw [hg, Option.bind_some] at h2'; obtain rfl := Option.some.inj h2'
        exact hdu hdef heq
      dsimp only at h2
      obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨piece, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; simp only [lift, bind_ok] at h5
      obtain ⟨la, hadv, h6⟩ := Library.bind_ok_inv h5; obtain ⟨⟨s1, lh⟩, hhdr, h7⟩ := Library.bind_ok_inv h6
      have hhdr_def : lh.deferred = used.link.deferred :=
        (LinkMarkKept.header_mark placesMem hhdr).trans (LinkMarkKept.advance_mark placesMem hadv)
      simp only [uncurry_apply_pair] at h7
      cases s1 with
      | Now hdr =>
        dsimp only at h7; obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨w, _, h9⟩ := Library.bind_ok_inv h8
        obtain ⟨⟨o1, tback⟩, htr, h10⟩ := Library.bind_ok_inv h9; simp only [uncurry_apply_pair] at h10
        have htrInv := recording_transmit_inv driver used.device now _ htr
        cases o1 with
        | none =>
          dsimp only at h10; obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11
          have href := (htrInv none).2.2.2; simp only [Option.any, Bool.false_eq_true, ↓reduceIte] at href
          exact ⟨hstep _ (by dsimp only; omega), rfl, hdef_step _ (fun _ heq => by dsimp only at heq; omega)⟩
        | some outBuf =>
          dsimp only at h10
          by_cases hge : Slice.len outBuf >= core.cmp.impls.OrdUsize.max w hdr.least
          · rw [ite_eq_left hge] at h10
            obtain ⟨⟨l2, _⟩, hwrap, h11⟩ := Library.bind_ok_inv h10; simp only [uncurry_apply_pair] at h11
            have hwrap_def : l2.deferred = lh.deferred := LinkMarkKept.wrap_mark placesMem hwrap
            obtain ⟨⟨_, _⟩, _, h12⟩ := Library.bind_ok_inv h11; simp only [uncurry_apply_pair] at h12
            obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12; obtain ⟨⟨_, _⟩, _, h14⟩ := Library.bind_ok_inv h13
            simp only [uncurry_apply_pair] at h14; obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14
            obtain ⟨t2, hsend, h16⟩ := Library.bind_ok_inv h15
            have href2 : used.device.refusals ≤ t2.refusals := by
              have h1' := (recording_send_inv driver _ t2 hsend).2.2
              rw [(htrInv _).2.2.2] at h1'; omega
            have hdef2 := hdef_step { used with device := t2, link := l2 } (fun hdef _ => by dsimp only; rw [hwrap_def, hhdr_def]; exact hdef)
            cases hm : piece.more with
            | true =>
              simp only [hm, ↓reduceIte] at h16; obtain ⟨_, _, h17⟩ := Library.bind_ok_inv h16
              obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17; obtain ⟨hsr', hnow', hdef'⟩ := ih _ _ _ out h18
              have hsr1 := hstep { used with device := t2, link := l2 } href2
              exact ⟨portsServeRel_trans hsr1 hsr', hnow', portsUnrefusedDefNever_trans hsr1.1 hsr'.1 hdef2 hdef'⟩
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at h16; obtain rfl := Library.ok_inj h16
              exact ⟨hstep { used with device := t2, link := l2 } href2, rfl, hdef2⟩
          · rw [ite_eq_right hge] at h10
            obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11
            have hnotle : ¬ ((core.cmp.impls.OrdUsize.max w hdr.least).val ≤ outBuf.length) := by have hlv : (Slice.len outBuf).val = outBuf.length := Slice.len_val outBuf; scalar_tac
            have href := (htrInv (some outBuf)).2.2.2; simp only [Option.any, decide_eq_false hnotle, Bool.false_eq_true, ↓reduceIte] at href
            exact ⟨hstep _ (by dsimp only; omega), rfl, hdef_step _ (fun _ heq => by dsimp only at heq; omega)⟩
      | Later =>
        dsimp only at h7
        have htail_res : ∀ (lw : PLink), lw.deferred = lh.deferred →
            (do
              let b1 ← fictionet_layer_link.Link.resolving placesMem lw next_hop
              if b1 then
                let q1 ← queue.Queue.is_asked slotRoom q at_
                let t1 := { t with ports := all_back (at_back (some { used with link := lw })) }
                ok (router.Sent.Waits, t1, q1)
              else
                let t1 := { t with ports := all_back (at_back (some { used with link := lw })) }
                ok (router.Sent.Ended table.End.Full, t1, q)) = ok out →
            PortsServeRel port.val (portsIn t.ports) (portsIn out.2.1.ports) ∧ out.2.1.now = t.now ∧
            PortsUnrefusedDefNever port.val (portsIn t.ports) (portsIn out.2.1.ports) := by
          intro lw hlw hrem
          obtain ⟨b1, _, h9⟩ := Library.bind_ok_inv hrem
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h9; obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; obtain rfl := Library.ok_inj h10
            exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hlw, hhdr_def]; exact hdef)⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h9; obtain rfl := Library.ok_inj h9
            exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hlw, hhdr_def]; exact hdef)⟩
        cases b with
        | true => simp only [↓reduceIte] at h7; exact htail_res lh rfl h7
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          cases allowFresh with
          | true =>
            simp only [↓reduceIte] at h7; obtain ⟨lw, hwant, h8⟩ := Library.bind_ok_inv h7
            exact htail_res lw (LinkMarkKept.want_mark placesMem hwant) h8
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h7
            by_cases hsent0 : sent = 0#usize
            · rw [ite_eq_left hsent0] at h7; obtain ⟨b1, _, h8⟩ := Library.bind_ok_inv h7
              cases b1 with
              | true =>
                simp only [↓reduceIte] at h8; obtain ⟨lw, hwant, h9⟩ := Library.bind_ok_inv h8
                exact htail_res lw (LinkMarkKept.want_mark placesMem hwant) h9
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
                exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hhdr_def]; exact hdef)⟩
            · rw [ite_eq_right hsent0] at h7; obtain ⟨lw, hwant, h8⟩ := Library.bind_ok_inv h7
              exact htail_res lw (LinkMarkKept.want_mark placesMem hwant) h8
      | Never _ =>
        dsimp only at h7
        cases b with
        | true =>
          simp only [↓reduceIte] at h7; obtain rfl := Library.ok_inj h7
          exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hhdr_def]; exact hdef)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h7; obtain ⟨i4, _, h7⟩ := Library.bind_ok_inv h7
          by_cases hlt : ms < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt] at h7; obtain ⟨b1, _, h8⟩ := Library.bind_ok_inv h7
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
              exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hhdr_def]; exact hdef)⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
              exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hhdr_def]; exact hdef)⟩
          · rw [ite_eq_right hlt] at h7; obtain rfl := Library.ok_inj h7
            exact ⟨hstep _ (Nat.le_refl _), rfl, hdef_step _ (fun hdef _ => by dsimp only; rw [hhdr_def]; exact hdef)⟩

theorem send_from_serveRel {s after : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held}
    {allowFresh : Bool} {res : router.Sent} {port : Usize}
    (hhop : ∀ q a, held.hop = .Port q a → q = port)
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held allowFresh = ok (res, after)) :
    PortsServeRel port.val (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now ∧
    PortsUnrefusedDefNever port.val (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_from at hrun; obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv hrun
  cases hh : held.hop with
  | Host => rw [hh] at h1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact ⟨portsServeRel_refl _ _, rfl, portsUnrefusedDefNever_refl _ _⟩
  | Port q addr =>
    have hqp : q = port := hhop q addr hh; subst hqp; rw [hh] at h1
    obtain ⟨⟨_, _, _⟩, hloop, hok⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at hok
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    exact send_from_loop_serveRel portRoom routeRoom slotRoom hPorts driver at_ held.is_asked allowFresh s.table.now ms q addr s.table s.queue held.sent _ hloop

theorem send_from_refusalsMono {s after : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held}
    {allowFresh : Bool} {res : router.Sent}
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held allowFresh = ok (res, after)) :
    PortsRefusalsMono (portsIn s.table.ports) (portsIn after.table.ports) := by
  cases hh : held.hop with
  | Host => exact (send_from_serveRel portRoom routeRoom slotRoom hPorts rule driver (port := 0#usize) (fun _ _ h => by rw [hh] at h; cases h) hrun).1.1
  | Port q _ => exact (send_from_serveRel portRoom routeRoom slotRoom hPorts rule driver (port := q) (fun _ _ h => by rw [hh] at h; exact (rules.Hop.Port.inj h).1.symm) hrun).1.1

theorem send_waiting_for_serveRel {s after : router.Router Ports Routes Slots R} {port : Usize}
    {asked bOut : Bool}
    (hrun : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s port asked = ok (bOut, after)) :
    PortsServeRel port.val (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now ∧
    PortsUnrefusedDefNever port.val (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hloop : ∀ (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize)
      (out : Bool × router.Router Ports Routes Slots R),
      router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver) next self port asked steps = ok out →
      PortsServeRel port.val (portsIn self.table.ports) (portsIn out.2.table.ports) ∧ out.2.table.now = self.table.now ∧
      PortsUnrefusedDefNever port.val (portsIn self.table.ports) (portsIn out.2.table.ports) := by
    apply router.Router.send_waiting_for_loop.fixpoint_induct
      (motive := fun f => ∀ next self steps out, f next self steps = ok out →
        PortsServeRel port.val (portsIn self.table.ports) (portsIn out.2.table.ports) ∧ out.2.table.now = self.table.now ∧
        PortsUnrefusedDefNever port.val (portsIn self.table.ports) (portsIn out.2.table.ports))
    · exact Loop.answers_admissible3 _
    · intro _ ih next self steps out h
      cases next with
      | none => obtain rfl := Library.ok_inj h; exact ⟨portsServeRel_refl _ _, rfl, portsUnrefusedDefNever_refl _ _⟩
      | some _ =>
        dsimp only at h; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨steps1, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
          by_cases hneq : (sl.held.is_asked != asked) = true
          · rw [ite_eq_left hneq] at h3; obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3; exact ih next1 self steps1 out h4
          · rw [ite_eq_right hneq] at h3; obtain ⟨b, hb, h4⟩ := Library.bind_ok_inv h3
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4; exact ih next1 self steps1 out h5
            | true =>
              simp only [↓reduceIte] at h4; obtain ⟨⟨s1, self1⟩, hsf, h5⟩ := Library.bind_ok_inv h4
              simp only [uncurry_apply_pair] at h5
              have hhop : ∀ q a, sl.held.hop = .Port q a → q = port := fun q a hq => by
                rw [hq, Effect.Router.leaves_by_ok] at hb; exact of_decide_eq_true (Library.ok_inj hb)
              obtain ⟨hsr1, hnow1, hdef1⟩ := send_from_serveRel portRoom routeRoom slotRoom hPorts rule driver hhop hsf
              cases s1 with
              | Blocked => obtain rfl := Library.ok_inj h5; exact ⟨hsr1, hnow1, hdef1⟩
              | Waits | Ask =>
                obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨hsr2, hnow2, hdef2⟩ := ih next1 self1 steps1 out h6
                exact ⟨portsServeRel_trans hsr1 hsr2, hnow2.trans hnow1,
                  portsUnrefusedDefNever_trans hsr1.1 hsr2.1 hdef1 hdef2⟩
              | Ended _ =>
                obtain ⟨⟨next1, self2⟩, hdf, h6⟩ := Library.bind_ok_inv h5; simp only [uncurry_apply_pair] at h6
                have hm := drop_for_onlyMeta portRoom routeRoom slotRoom hPorts rule driver hdf
                obtain ⟨hsr2, hnow2, hdef2⟩ := ih next1 self2 steps1 out h6
                have hsr12 := portsServeRel_trans hsr1 (portsServeRel_of_onlyMeta port.val hm.1)
                have hdef12 := portsUnrefusedDefNever_trans hsr1.1 (portsRefusalsMono_of_onlyMeta hm.1) hdef1
                  (portsUnrefusedDefNever_of_onlyMeta port.val hm.1)
                exact ⟨portsServeRel_trans hsr12 hsr2, hnow2.trans (hm.2.trans hnow1),
                  portsUnrefusedDefNever_trans hsr12.1 hsr2.1 hdef12 hdef2⟩
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact ⟨portsServeRel_refl _ _, rfl, portsUnrefusedDefNever_refl _ _⟩
  unfold router.Router.send_waiting_for at hrun
  obtain ⟨nxt, _, hloopRun⟩ := Library.bind_ok_inv hrun
  exact hloop nxt s 0#usize (bOut, after) hloopRun

theorem send_waiting_serveRel {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsServeRel port.val (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now ∧
    PortsUnrefusedDefNever port.val (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.send_waiting at hrun
  obtain ⟨all_back, o, at_back, ho, hpm, hsr, hat⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
  rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  obtain ⟨t1, ht1, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨b, s1⟩, hswf1, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
  have hsr0 : PortsServeRel port.val (portsIn s.table.ports) (portsIn t1.ports) ∧ t1.now = s.table.now ∧
      PortsUnrefusedDefNever port.val (portsIn s.table.ports) (portsIn t1.ports) := by
    cases o with
    | none =>
      obtain rfl := Library.ok_inj ht1
      exact ⟨hsr none (fun _ _ h => by cases h), rfl, fun _ _ h1' _ _ _ => by rw [← ho] at h1'; cases h1'⟩
    | some u =>
      obtain rfl := Library.ok_inj ht1
      refine ⟨hsr (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _), rfl, ?_⟩
      intro u1 u2 h1' h2' hdef _
      rw [← ho] at h1'; obtain rfl := Option.some.inj h1'
      have hg := (hat u { u with wake := core.num.U64.MAX, is_blocked := false } rfl).1
      dsimp only at h2'; rw [hg, Option.bind_some] at h2'; obtain rfl := Option.some.inj h2'; exact hdef
  obtain ⟨hsr1, hnow1, hdef1⟩ := send_waiting_for_serveRel portRoom routeRoom slotRoom hPorts rule driver hswf1
  have h01_sr := portsServeRel_trans hsr0.1 hsr1
  have h01_now : s1.table.now = s.table.now := hnow1.trans hsr0.2.1
  have h01_def := portsUnrefusedDefNever_trans hsr0.1.1 hsr1.1 hsr0.2.2 hdef1
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h2; obtain rfl := Library.ok_inj h2
    exact ⟨h01_sr, h01_now, h01_def⟩
  | true =>
    simp only [↓reduceIte] at h2
    obtain ⟨⟨_, s2⟩, hswf2, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
    obtain rfl := Library.ok_inj h3
    obtain ⟨hsr2, hnow2, hdef2⟩ := send_waiting_for_serveRel portRoom routeRoom slotRoom hPorts rule driver hswf2
    exact ⟨portsServeRel_trans h01_sr hsr2, hnow2.trans h01_now,
      portsUnrefusedDefNever_trans h01_sr.1 hsr2.1 h01_def hdef2⟩

omit hPorts in
private theorem send_own_loop_refusals_and_prepare
    (portMutBack : Option (interface.Used (Recorded D)) → table.Table Ports Routes)
    (ms : U64) (now : Instant) :
    ∀ (used : interface.Used (Recorded D)) (t' : table.Table Ports Routes),
      router.Router.send_own_loop (recording driver) portMutBack ms now used = ok t' →
      ∃ used', t' = portMutBack (some used') ∧
        used.device.refusals ≤ used'.device.refusals ∧
        (used'.device.refusals = used.device.refusals →
          (∃ l0, linkPrepare l0 ms = ok (none, used'.link)) ∧ used'.link.deferred = used.link.deferred) := by
  apply router.Router.send_own_loop.fixpoint_induct (recording driver) portMutBack ms now
    (motive := fun f => ∀ (used : interface.Used (Recorded D)) (t' : table.Table Ports Routes), f used = ok t' →
      ∃ used', t' = portMutBack (some used') ∧
        used.device.refusals ≤ used'.device.refusals ∧
        (used'.device.refusals = used.device.refusals →
          (∃ l0, linkPrepare l0 ms = ok (none, used'.link)) ∧ used'.link.deferred = used.link.deferred))
  · exact Loop.answers_admissible1 _
  · intro _ ih used t' hrun
    obtain ⟨⟨o, l⟩, hprep, h1⟩ := Library.bind_ok_inv hrun
    have hprep_def : l.deferred = used.link.deferred := LinkMarkKept.prepare_mark placesMem hprep
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h1
      exact ⟨{ used with link := l }, rfl, Nat.le_refl _, fun _ => ⟨⟨used.link, hprep⟩, hprep_def⟩⟩
    | some own =>
      obtain ⟨⟨o1, tback⟩, htr, h2⟩ := Library.bind_ok_inv h1
      simp only [uncurry_apply_pair] at h2
      have htrInv := recording_transmit_inv driver used.device now own.len htr
      cases o1 with
      | none =>
        obtain ⟨l1, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3
        have href := (htrInv none).2.2.2; simp only [Option.any, Bool.false_eq_true, ↓reduceIte] at href
        exact ⟨{ used with device := tback none, link := l1 }, rfl, by dsimp only; omega, fun heq => by dsimp only at heq; omega⟩
      | some out =>
        dsimp only at h2
        by_cases hge : Slice.len out >= own.len
        · rw [ite_eq_left hge] at h2
          obtain ⟨⟨_, idxBack⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [uncurry_apply_pair] at h3
          obtain ⟨⟨l1, s1⟩, hemit, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
          have hemit_def : l1.deferred = l.deferred := LinkMarkKept.emit_mark placesMem hemit
          obtain ⟨t1, hsend, h5⟩ := Library.bind_ok_inv h4
          have hle : own.len.val ≤ out.length := by have hlv : (Slice.len out).val = out.length := Slice.len_val out; scalar_tac
          have hany : (some out).any (own.len.val ≤ ·.length) = true := by simp [Option.any, hle]
          have htr1 := (htrInv (some (idxBack s1))).2.2.2; rw [hany] at htr1; simp only [↓reduceIte, Nat.add_zero] at htr1
          have hs1 := (recording_send_inv driver _ t1 hsend).2.2
          obtain ⟨used', ht', href', hprep'⟩ := ih { used with device := t1, link := l1 } t' h5
          refine ⟨used', ht', by dsimp only at href'; omega, fun heq => ?_⟩
          obtain ⟨hpr, hdef⟩ := hprep' (by dsimp only; omega)
          exact ⟨hpr, hdef.trans (hemit_def.trans hprep_def)⟩
        · rw [ite_eq_right hge] at h2
          obtain ⟨l1, _, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3
          have hnotle : ¬ (own.len.val ≤ out.length) := by have hlv : (Slice.len out).val = out.length := Slice.len_val out; scalar_tac
          have hany : (some out).any (own.len.val ≤ ·.length) = false := by simp [Option.any, hnotle]
          have href := (htrInv (some out)).2.2.2; rw [hany] at href; simp only [Bool.false_eq_true, ↓reduceIte] at href
          exact ⟨{ used with device := tback (some out), link := l1 }, rfl, by dsimp only; omega, fun heq => by dsimp only at heq; omega⟩

theorem send_own_serveRel_and_prepare {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.send_own portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsServeRel port.val (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now ∧
    (refusalsAt (portsIn after.table.ports) port.val = refusalsAt (portsIn s.table.ports) port.val →
      ∀ used', ((portsIn after.table.ports)[port.val]?).bind (·.used) = some used' →
        (∃ l0 ms, ms.val = after.table.now.micros.val.toNat / 1000 ∧ linkPrepare l0 ms = ok (none, used'.link)) ∧
        (∀ u0, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u0 → u0.link.deferred = .Never → used'.link.deferred = .Never)) := by
  unfold router.Router.send_own at hrun
  obtain ⟨ms, hms, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨ms0, hms0, hmsv⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain rfl := Library.ok_inj (hms.symm.trans hms0)
  obtain ⟨all_back, o, at_back, ho, hpm, hsr, hat⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
  rw [hpm, bind_ok] at h1; simp only [uncurry_apply_pair] at h1
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h1
    refine ⟨hsr none (fun _ _ h => by cases h), rfl, fun _ used' hu' => ?_⟩
    have hnone : ((portsIn s.table.ports)[port.val]?).bind (·.used) = none := ho.symm
    have hrel := (hsr none (fun _ _ h => by cases h)).1.2 port.val
    cases a1 : (portsIn s.table.ports)[port.val]? with
    | none =>
      cases a2 : (portsIn (all_back (at_back none)))[port.val]? with
      | none => simp only [a2] at hu'; cases hu'
      | some _ => simp only [a1, a2] at hrel; cases hrel
    | some p1 =>
      cases a2 : (portsIn (all_back (at_back none)))[port.val]? with
      | none => simp only [a2] at hu'; cases hu'
      | some p2 =>
        simp only [a1, a2] at hrel hnone hu'
        rcases p1 with ⟨u1⟩; rcases p2 with ⟨u2⟩
        cases u1 <;> cases u2 <;> simp only [Option.bind_some] at hrel hnone hu'
        · cases hu'
        · cases hrel
        · cases hnone
        · cases hnone
  | some used =>
    obtain ⟨t', hloop, hok⟩ := Library.bind_ok_inv h1; obtain rfl := Library.ok_inj hok
    obtain ⟨used1, rfl, href, hprep⟩ :=
      send_own_loop_refusals_and_prepare driver (fun o' => { s.table with ports := all_back (at_back o') }) ms s.table.now used t' hloop
    obtain ⟨hget', href0, href1⟩ := hat used used1 rfl
    refine ⟨hsr (some used1) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact href), rfl,
      fun heq used' hu' => ?_⟩
    rw [hget', Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'
    obtain ⟨⟨l0, hlp⟩, hdef⟩ := hprep (by rw [← href1, ← href0]; exact heq)
    exact ⟨⟨l0, ms, hmsv, hlp⟩, fun u0 hu0 hd0 => by rw [← ho] at hu0; obtain rfl := Option.some.inj hu0; rw [hdef, hd0]⟩

theorem serve_serveRel_and_prepare {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.serve portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    PortsServeRel port.val (portsIn s.table.ports) (portsIn after.table.ports) ∧ after.table.now = s.table.now ∧
    (refusalsAt (portsIn after.table.ports) port.val = refusalsAt (portsIn s.table.ports) port.val →
      ∀ used', ((portsIn after.table.ports)[port.val]?).bind (·.used) = some used' →
        ∃ l0 ms, ms.val = after.table.now.micros.val.toNat / 1000 ∧
          linkPrepare l0 ms = ok (none, used'.link) ∧ used'.link.deferred = .Never) := by
  unfold router.Router.serve at hrun
  obtain ⟨all_back, o, at_back, ho, hpm, hsr, hat⟩ := portsServeRel_of_portMut hPorts routeRoom s.table port
  rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  cases o with
  | none =>
    obtain rfl := Library.ok_inj hrun
    refine ⟨hsr none (fun _ _ h => by cases h), rfl, fun _ used' hu' => ?_⟩
    have hnone : ((portsIn s.table.ports)[port.val]?).bind (·.used) = none := ho.symm
    have hrel := (hsr none (fun _ _ h => by cases h)).1.2 port.val
    cases a1 : (portsIn s.table.ports)[port.val]? with
    | none =>
      cases a2 : (portsIn (all_back (at_back none)))[port.val]? with
      | none => simp only [a2] at hu'; cases hu'
      | some _ => simp only [a1, a2] at hrel; cases hrel
    | some p1 =>
      cases a2 : (portsIn (all_back (at_back none)))[port.val]? with
      | none => simp only [a2] at hu'; cases hu'
      | some p2 =>
        simp only [a1, a2] at hrel hnone hu'
        rcases p1 with ⟨u1⟩; rcases p2 with ⟨u2⟩
        cases u1 <;> cases u2 <;> simp only [Option.bind_some] at hrel hnone hu'
        · cases hu'
        · cases hrel
        · cases hnone
        · cases hnone
  | some used =>
    obtain ⟨l', hunb, h1⟩ := Library.bind_ok_inv hrun
    have hl'_def : l'.deferred = .Never := by
      rw [LinkEffect.unblocked_eq] at hunb; obtain rfl := Library.ok_inj hunb; rfl
    obtain ⟨s1, hsw, hso⟩ := Library.bind_ok_inv h1
    have hsr0 : PortsServeRel port.val (portsIn s.table.ports) (portsIn (all_back (at_back (some { used with link := l' })))) :=
      hsr (some { used with link := l' }) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact Nat.le_refl _)
    obtain ⟨hsr1, hnow1, hdef1⟩ := send_waiting_serveRel portRoom routeRoom slotRoom hPorts rule driver hsw
    obtain ⟨hsr2, hnow2, hprep2⟩ := send_own_serveRel_and_prepare portRoom routeRoom slotRoom hPorts rule driver hso
    have hsrAll := portsServeRel_trans (portsServeRel_trans hsr0 hsr1) hsr2
    refine ⟨hsrAll, hnow2.trans hnow1, fun heq used' hu' => ?_⟩
    have hle01 : refusalsAt (portsIn s.table.ports) port.val ≤ refusalsAt (portsIn s1.table.ports) port.val :=
      refusalsAt_le_of_mono (portsServeRel_trans hsr0 hsr1).1 port.val
    have hle12 : refusalsAt (portsIn s1.table.ports) port.val ≤ refusalsAt (portsIn after.table.ports) port.val :=
      refusalsAt_le_of_mono hsr2.1 port.val
    obtain ⟨⟨l0, ms, hmsv, hlp⟩, hdef2⟩ := hprep2 (by omega) used' hu'
    obtain ⟨hget0, href00, href01⟩ := hat used { used with link := l' } rfl
    have hused1 : ∃ u1, ((portsIn s1.table.ports)[port.val]?).bind (·.used) = some u1 ∧
        u1.device.refusals = used.device.refusals := by
      have hm1 := hsr1.1.2 port.val
      rw [hget0] at hm1
      cases a1 : (portsIn s1.table.ports)[port.val]? with
      | none => rw [a1] at hm1; cases hm1
      | some p1 =>
        rw [a1] at hm1; rcases p1 with ⟨o1⟩; cases o1 with
        | none => cases hm1
        | some u1 =>
          have hr1 : refusalsAt (portsIn s1.table.ports) port.val = u1.device.refusals := by simp [refusalsAt, a1]
          exact ⟨u1, by simp, by omega⟩
    obtain ⟨u1, hu1, hu1_ref⟩ := hused1
    have hu1_def : u1.link.deferred = .Never :=
      hdef1 { used with link := l' } u1 (by rw [hget0]; rfl) hu1 hl'_def hu1_ref
    exact ⟨l0, ms, hmsv, hlp, hdef2 u1 hu1 hu1_def⟩

end PollRefusals

theorem used_of_portsOnlyMeta {D : Type} {ps1 ps2 : List (interface.Port D)} {j : Nat} {u1 : interface.Used D}
    (hm : Table.PortsOnlyMeta ps1 ps2) (h1 : (ps1[j]?).bind (·.used) = some u1) :
    ∃ u2, (ps2[j]?).bind (·.used) = some u2 ∧ u2.link = u1.link := by
  have hj := hm.2 j
  cases a1 : ps1[j]? <;> cases a2 : ps2[j]? <;> simp only [a1, a2] at hj h1
  · cases h1
  · cases hj
  · cases hj
  · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
    cases o1 <;> cases o2
    · cases h1
    · cases h1
    · cases hj
    · obtain rfl := Option.some.inj h1; exact ⟨_, rfl, hj.2.1⟩

theorem used_of_serveRel_ne {D : Type} {ps1 ps2 : List (interface.Port (Recorded D))} {q j : Nat} {u1 : interface.Used (Recorded D)}
    (hsr : PortsServeRel q ps1 ps2) (hne : j ≠ q) (h1 : (ps1[j]?).bind (·.used) = some u1) :
    ∃ u2, (ps2[j]?).bind (·.used) = some u2 ∧ u2.link = u1.link := by
  have hj := hsr.2 j hne
  cases a1 : ps1[j]? <;> cases a2 : ps2[j]? <;> simp only [a1, a2] at hj h1
  · cases h1
  · cases hj
  · cases hj
  · rename_i p1 p2; rcases p1 with ⟨o1⟩; rcases p2 with ⟨o2⟩
    cases o1 <;> cases o2
    · cases h1
    · cases h1
    · cases hj
    · obtain rfl := Option.some.inj h1; exact ⟨_, rfl, hj.1⟩

end RouterProofs.Contained.Top
