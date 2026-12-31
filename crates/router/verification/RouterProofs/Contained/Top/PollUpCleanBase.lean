import RouterProofs.Contained.Top.PollSteps
import CoreProofs.Lemmas.Loop.Admissible
import RouterProofs.Contained.Link.PlacesBridge
import RouterProofs.Contained.Link.PlacesUpCleanArrive
import RouterProofs.Contained.Link.PlacesOwedUpArrive
import RouterProofs.Top.BridgePollSettle
import RouterProofs.Top.BridgeTable
import RouterProofs.Top.GlueSettle
import FictionetRouter.Groups.router_Router_poll_loop0
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_send_own_loop
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_go
import FictionetRouter.Groups.router_Router_may_go
import FictionetRouter.Groups.router_Router_enter
import FictionetRouter.Groups.router_Router_make_room_loop
import FictionetRouter.Groups.router_Router_pass
import FictionetRouter.Groups.router_Router_pass_made
import FictionetRouter.Groups.router_Router_send_made
import FictionetRouter.Groups.router_Router_leave
import FictionetRouter.Groups.router_Router_leave_and_tell
import FictionetRouter.Groups.router_Router_go_a_hop
import FictionetRouter.Groups.router_Router_report
import FictionetRouter.Groups.router_Router_judge
import FictionetRouter.Groups.router_Router_ask_received
import FictionetRouter.Groups.router_Router_ask_routed
import FictionetRouter.Groups.router_Router_change
import FictionetRouter.Groups.router_Router_drop_for
import FictionetRouter.Groups.router_Router_drop_changed_loop
import FictionetRouter.Groups.router_Router_free_read
import FictionetRouter.Groups.router_Router_advance
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_send
import FictionetRouter.Groups.table_Table_report
import FictionetRouter.Groups.table_Table_may_tell

/-! # Generic port-link invariant preservation across router send/pass/drop operations

Defines `PortsLinkPred`, `PortsUpCleanPoll`, `PortsNoUnreach4`, `PortLinkReady`,
and `SendLinkPres`, and proves preservation across table metadata updates,
`drop_for`, `send_from`, `send_waiting`, `enter`, `go`, `pass`, and `send_made`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-- Pointwise port-link invariant lifted over a router's port list. -/
def PortsLinkPred {D : Type} (P : PLink → Prop) (ports : List (interface.Port D)) : Prop :=
  ∀ (p : Nat) (used : interface.Used D),
    (ports[p]?).bind (·.used) = some used → P used.link

/-- Every active port link satisfies `Link.LinkUpCleanPoll ms`. -/
abbrev PortsUpCleanPoll {D : Type} (ports : List (interface.Port D)) (ms : Nat) : Prop :=
  PortsLinkPred (Link.LinkUpCleanPoll ms) ports

/-- Every active port link satisfies `Link.NoUnreach4`. -/
abbrev PortsNoUnreach4 {D : Type} (ports : List (interface.Port D)) : Prop :=
  PortsLinkPred Link.NoUnreach4 ports

/-- Link readiness bundle carried alongside `P` during router operations at millisecond `ms`. -/
def PortLinkReady (ms : Nat) (l : PLink) : Prop :=
  PlacesLinkInv l ∧ RouterProofs.Top.ExtraSettleInv l ∧ l.now.val ≤ ms

theorem portsLinkPred_mono {D : Type} {P Q : PLink → Prop} {ps : List (interface.Port D)}
    (himp : ∀ l, P l → Q l) (h : PortsLinkPred P ps) : PortsLinkPred Q ps :=
  fun p u hu => himp u.link (h p u hu)

theorem portsLinkPred_of_portMut {Ports Routes D : Type}
    {portRoom : room.Room Ports (interface.Port D)} (routeRoom : room.Room Routes RouteBy)
    {portsIn : Ports → List (interface.Port D)} (hPorts : Keeps portRoom portsIn)
    {P : PLink → Prop} {t : table.Table Ports Routes} {port : Usize} {ou : Option (interface.Used D)}
    {back : Option (interface.Used D) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (ou, back))
    (hP : PortsLinkPred P (portsIn t.ports)) :
    (∀ u, ou = some u → P u.link) ∧
    (∀ ou', (∀ u', ou' = some u' → P u'.link) →
      (back ou').now = t.now ∧ PortsLinkPred P (portsIn (back ou').ports)) := by
  obtain ⟨_, all_back, cur, at_back, _, _, _, ho, hpm0, hback⟩ :=
    Table.port_mut_frame hPorts routeRoom t port (fun s' => interface_at_mut_frame s' port)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
  refine ⟨fun u hu => hP port.val u (by rw [← ho, hu]), fun ou' hou' => ?_⟩
  obtain ⟨_, _, hne, heq⟩ := hback ou'
  refine ⟨rfl, fun j u' hu' => ?_⟩
  by_cases hj : j = port.val
  · subst hj; rw [heq] at hu'
    cases hpt : (portsIn t.ports)[port.val]? with
    | none => rw [hpt] at hu'; cases hu'
    | some pt =>
      rw [hpt, Option.map_some, Option.bind_some] at hu'
      cases hpu : pt.used with
      | none => rw [hpu] at hu'; cases hu'
      | some u0 =>
        rw [hpu] at hu'; dsimp only at hu'
        cases ou' with
        | none => obtain rfl := Option.some.inj hu'; exact hP port.val u0 (by rw [hpt, Option.bind_some, hpu])
        | some u1 => obtain rfl := Option.some.inj hu'; exact hou' u1 rfl
  · rw [hne j hj] at hu'; exact hP j u' hu'

theorem portsLinkReady_of_pollStateRel {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))}
    {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv}
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : PLink},
      LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    {s : router.Router Ports Routes Slots R} {v : View R}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) :
    PortsLinkPred (PortLinkReady v.ms) (portsIn s.table.ports) := by
  intro p used hu
  have hr := hrel.core.ports_rel.2 p
  cases hp : (portsIn s.table.ports)[p]? with
  | none => rw [hp] at hu; cases hu
  | some pt =>
    rw [hp, Option.bind_some] at hu; rw [hp] at hr
    cases hv : v.ports[p]? with
    | none => rw [hv] at hr; exact False.elim hr
    | some vp =>
      rw [hv] at hr; dsimp only at hr; rw [hu] at hr
      cases vp with
      | none => exact False.elim hr
      | some set =>
        obtain ⟨hst, hnow⟩ := hlink (hrel.links p used set (by rw [hp, Option.bind_some, hu]) hv)
        exact ⟨hst.inv, hst.extra, hnow⟩

/-! ## 1. `PortLinkReady` and generic `SendLinkPres` across send/pass/poll loops -/

/-- Preservation obligations on a link predicate `P` for `send_from`, `go`, `pass`, `send`. -/
structure SendLinkPres (ms : Nat) (P : PLink → Prop) : Prop where
  advance : ∀ l l' now, PortLinkReady ms l → now.val = ms → P l →
    fictionet_layer_link.Link.advance placesMem l now = ok l' → P l'
  header : ∀ l l' req res, PortLinkReady ms l → P l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
      placesMem l req = ok (res, l') → P l'
  wrap : ∀ l l' now req out out', PortLinkReady ms l → now.val = ms → P l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
      placesMem l now req out = ok (l', out') → P l'
  want : ∀ l l' now req, PortLinkReady ms l → now.val = ms → P l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      placesMem l now req = ok l' → P l'
  deferred : ∀ l l' now, PortLinkReady ms l → now.val = ms → P l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred
      placesMem l now = ok l' → P l'
  unblocked : ∀ l l', PortLinkReady ms l → P l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked
      placesMem l = ok l' → P l'

private theorem ready_advance {ms : Nat} {l l' : PLink} {now : U64}
    (hr : PortLinkReady ms l) (hms : now.val = ms)
    (h : fictionet_layer_link.Link.advance placesMem l now = ok l') : PortLinkReady ms l' := by
  have hi' := Effect.Interface.places_advance_inv hr.1 h
  have hx' := RouterProofs.Top.places_advance_extra_inv hr.2.1 h
  rw [LinkEffect.advance_eq] at h; obtain rfl := Library.ok_inj h
  exact ⟨hi', hx', by change (LinkEffect.advancedNow l.now now).val ≤ ms; rw [LinkEffect.advancedNow_val]; have := hr.2.2; omega⟩

theorem ready_deferred {ms : Nat} {l l' : PLink} {now : U64}
    (hr : PortLinkReady ms l) (hms : now.val = ms)
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem l now = ok l') :
    PortLinkReady ms l' := by
  have hi' := Effect.Interface.places_deferred_inv hr.1 h
  have hx' := RouterProofs.Top.places_deferred_extra_inv hr.2.1 h
  rw [LinkEffect.deferred_eq] at h; obtain rfl := Library.ok_inj h
  exact ⟨hi', hx', by change (LinkEffect.advancedNow l.now now).val ≤ ms; rw [LinkEffect.advancedNow_val]; have := hr.2.2; omega⟩

theorem ready_unblocked {ms : Nat} {l l' : PLink}
    (hr : PortLinkReady ms l)
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem l = ok l') :
    PortLinkReady ms l' := by
  have hi' := Effect.Interface.places_unblocked_inv hr.1 h
  have hx' := RouterProofs.Top.places_unblocked_extra_inv hr.2.1 h
  rw [LinkEffect.unblocked_eq] at h; obtain rfl := Library.ok_inj h
  exact ⟨hi', hx', hr.2.2⟩

private theorem ready_header {ms : Nat} {l l' : PLink} {req res}
    (hr : PortLinkReady ms l)
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem l req = ok (res, l')) :
    PortLinkReady ms l' := by
  obtain ⟨hi', hfr⟩ := RouterProofs.Top.places_header_inv_frame hr.1 h
  exact ⟨hi', RouterProofs.Top.places_header_extra_inv hr.2.1 h, by rw [show l'.now = l.now by rw [hfr]]; exact hr.2.2⟩

private theorem ready_wrap {ms : Nat} {l l' : PLink} {now : U64} {req out out'}
    (hr : PortLinkReady ms l) (hms : now.val = ms)
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem l now req out = ok (l', out')) :
    PortLinkReady ms l' := by
  have hi' := (RouterProofs.Top.places_wrap_inv_owed_up_full hr.1 h).1
  have hn' := Link.places_wrap_now_le hr.1 h
  exact ⟨hi', RouterProofs.Top.places_wrap_extra_inv hr.2.1 h, by have := hr.2.2; omega⟩

private theorem ready_want {ms : Nat} {l l' : PLink} {now : U64} {req}
    (hr : PortLinkReady ms l) (hms : now.val = ms)
    (h : fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem l now req = ok l') :
    PortLinkReady ms l' := by
  obtain ⟨l0, h0, hi', hn'⟩ := RouterProofs.Top.places_want_ok l now req hr.1 hr.2.1.hint_at_lt
  obtain rfl := Library.ok_inj (h.symm.trans h0)
  exact ⟨hi', RouterProofs.Top.places_want_extra_inv hr.1 hr.2.1 h, by have := hr.2.2; omega⟩

section GenericPres

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port (Recorded D))}
  (hPorts : Keeps portRoom portsIn)
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)

include hPorts

theorem table_count_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} {end_ : table.End}
    (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.count portRoom routeRoom t from_ end_ = ok t') :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.count at hrun
  cases from_ with
  | Host => obtain rfl := Library.ok_inj hrun; exact ⟨rfl, h⟩
  | Port port =>
    obtain ⟨⟨o, back⟩, hpm, hrest⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrest
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h
    cases o with
    | none => obtain rfl := Library.ok_inj hrest; exact hbk none (fun _ hc => by cases hc)
    | some u =>
      cases end_ <;> (
        simp only [bind_ok, Std.uncurry_apply_pair] at hrest
        obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrest; obtain rfl := Library.ok_inj h1
        exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl))

private theorem table_set_waiting_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} {n : Usize} (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.set_waiting portRoom routeRoom t from_ n = ok t') :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.set_waiting at hrun
  cases from_ with
  | Host => obtain rfl := Library.ok_inj hrun; exact ⟨rfl, h⟩
  | Port port =>
    obtain ⟨⟨o, back⟩, hpm, hrest⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrest
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h
    cases o with
    | none => obtain rfl := Library.ok_inj hrest; exact hbk none (fun _ hc => by cases hc)
    | some u =>
      obtain rfl := Library.ok_inj hrest
      exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl)

theorem table_one_goes_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.one_goes portRoom routeRoom t from_ = ok t') :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.one_goes at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  simp only [lift, bind_ok] at h1; exact table_set_waiting_pres portRoom routeRoom hPorts h h1

private theorem table_one_waits_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.one_waits portRoom routeRoom t from_ = ok t') :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.one_waits at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  simp only [lift, bind_ok] at h1; exact table_set_waiting_pres portRoom routeRoom hPorts h h1

private theorem table_may_tell_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} {b : Bool} (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.may_tell portRoom routeRoom t from_ = ok (b, t')) :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.may_tell at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  cases from_ with
  | Host =>
    obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact ⟨rfl, h⟩
  | Port port =>
    obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h2; exact hbk none (fun _ hc => by cases hc)
    | some u =>
      obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h3
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3
      exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl)

private theorem table_report_pres {P : PLink → Prop} {t t' : table.Table Ports Routes}
    {from_ : rules.Origin} {seen : header.Seen} {rep : message.Report} {most : Usize}
    {out out' : Array U8 1280#usize} {res : Option Usize}
    (h : PortsLinkPred P (portsIn t.ports))
    (hrun : table.Table.report portRoom routeRoom t from_ seen rep most out = ok (res, t', out')) :
    t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
  unfold table.Table.report at hrun; obtain ⟨b, _, h1⟩ := Library.bind_ok_inv hrun
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h1; exact ⟨rfl, h⟩
  | true =>
    simp only [↓reduceIte] at h1; obtain ⟨w, _, h2⟩ := Library.bind_ok_inv h1
    cases w with
    | NoRoute | Never => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h2; exact ⟨rfl, h⟩
    | Hop _ =>
      obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h3; exact ⟨rfl, h⟩
      | some _ =>
        obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨⟨b1, t1⟩, hmt, h5⟩ := Library.bind_ok_inv h4
        simp only [Std.uncurry_apply_pair] at h5
        have ht1 := table_may_tell_pres portRoom routeRoom hPorts h hmt
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h5; exact ht1
        | true =>
          simp only [↓reduceIte, lift, bind_ok] at h5; obtain ⟨⟨o1, _⟩, _, h6⟩ := Library.bind_ok_inv h5
          simp only [Std.uncurry_apply_pair] at h6
          cases o1 with
          | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; exact ht1
          | some _ => dsimp only at h6; split at h6 <;> (obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h6; exact ht1)

theorem drop_for_pres {P : PLink → Prop} {s after : router.Router Ports Routes Slots R}
    {place : queue.Place} {end_ : table.End} {nxt}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (nxt, after)) :
    after.table.now = s.table.now ∧ PortsLinkPred P (portsIn after.table.ports) := by
  unfold router.Router.drop_for at hrun; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨t1, ht1, hdp⟩ := Library.bind_ok_inv h1
  have h1' : t1.now = s.table.now ∧ PortsLinkPred P (portsIn t1.ports) := by
    cases hmade : sl.held.is_made with
    | true => rw [hmade, ite_eq_left rfl] at ht1; obtain rfl := Library.ok_inj ht1; exact ⟨rfl, h⟩
    | false => rw [hmade, ite_eq_right (by decide)] at ht1; exact table_count_pres portRoom routeRoom hPorts h ht1
  unfold router.Router.drop_packet at hdp; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv hdp
  obtain ⟨t2, hgoes, h3⟩ := Library.bind_ok_inv h2; obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
  simp only [Std.uncurry_apply_pair] at h4; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5
  have h2' := table_one_goes_pres portRoom routeRoom hPorts h1'.2 hgoes
  exact ⟨h2'.1.trans h1'.1, h2'.2⟩

private theorem send_from_loop_pres {P : PLink → Prop} {ms : Nat}
    (hp : SendLinkPres ms P) (at_ : Usize) (b allowFresh : Bool) (now : Instant) (msU : U64)
    (port : Usize) (next_hop : fictionet_core.addresses.Address) (hmsUv : msU.val = ms) :
    ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize)
      (out : router.Sent × table.Table Ports Routes × queue.Queue Slots),
      router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver)
        t q at_ b allowFresh now msU port next_hop sent = ok out →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn t.ports) →
      out.2.1.now = t.now ∧
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn out.2.1.ports) := by
  apply router.Router.send_from_loop.fixpoint_induct
    (motive := fun f => ∀ t q sent out,
      f t q sent = ok out →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn t.ports) →
      out.2.1.now = t.now ∧
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn out.2.1.ports))
  · exact Loop.answers_admissible3 _
  · intro _ ih t q sent out hr h0
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hr; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h3
    obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h0
    cases o with
    | none => obtain rfl := Library.ok_inj h3; exact hbk none (fun _ hc => by cases hc)
    | some used =>
      have hu := ho used rfl
      dsimp only at h3
      obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨piece, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; simp only [lift, bind_ok] at h6
      obtain ⟨l0, hadv, h7⟩ := Library.bind_ok_inv h6
      have hl0 : PortLinkReady ms l0 ∧ P l0 :=
        ⟨ready_advance hu.1 hmsUv hadv, hp.advance used.link l0 msU hu.1 hmsUv hu.2 hadv⟩
      obtain ⟨⟨s1, l1⟩, hhdr, h8⟩ := Library.bind_ok_inv h7; simp only [Std.uncurry_apply_pair] at h8
      have hl1 : PortLinkReady ms l1 ∧ P l1 :=
        ⟨ready_header hl0.1 hhdr, hp.header l0 l1 _ _ hl0.1 hl0.2 hhdr⟩
      cases s1 with
      | Now hdr =>
        dsimp only at h8; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8; obtain ⟨w, _, h10⟩ := Library.bind_ok_inv h9
        obtain ⟨⟨o1, _⟩, _, h11⟩ := Library.bind_ok_inv h10; simp only [Std.uncurry_apply_pair] at h11
        cases o1 with
        | none =>
          obtain ⟨l2, hdef, h12⟩ := Library.bind_ok_inv h11; obtain rfl := Library.ok_inj h12
          have hl2 : PortLinkReady ms l2 ∧ P l2 :=
            ⟨ready_deferred hl1.1 hmsUv hdef, hp.deferred l1 l2 msU hl1.1 hmsUv hl1.2 hdef⟩
          exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl2)
        | some outBuf =>
          dsimp only at h11
          by_cases hge : Slice.len outBuf >= core.cmp.impls.OrdUsize.max w hdr.least
          · rw [ite_eq_left hge] at h11
            obtain ⟨⟨l2, _⟩, hwrap, h12⟩ := Library.bind_ok_inv h11; simp only [Std.uncurry_apply_pair] at h12
            have hl2 : PortLinkReady ms l2 ∧ P l2 :=
              ⟨ready_wrap hl1.1 hmsUv hwrap, hp.wrap l1 l2 msU _ _ _ hl1.1 hmsUv hl1.2 hwrap⟩
            obtain ⟨⟨_, _⟩, _, h13⟩ := Library.bind_ok_inv h12; simp only [Std.uncurry_apply_pair] at h13
            obtain ⟨_, _, h14⟩ := Library.bind_ok_inv h13; obtain ⟨⟨_, _⟩, _, h15⟩ := Library.bind_ok_inv h14
            simp only [Std.uncurry_apply_pair] at h15; obtain ⟨_, _, h16⟩ := Library.bind_ok_inv h15
            obtain ⟨t2, _, h17⟩ := Library.bind_ok_inv h16
            have hstep := hbk (some { used with device := t2, link := l2 }) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl2)
            cases hm : piece.more with
            | true =>
              simp only [hm, ↓reduceIte] at h17
              obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17; obtain ⟨_, _, h19⟩ := Library.bind_ok_inv h18
              have hrec := ih _ _ _ out h19 hstep.2
              exact ⟨hrec.1.trans hstep.1, hrec.2⟩
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at h17; obtain rfl := Library.ok_inj h17
              exact hstep
          · rw [ite_eq_right hge] at h11
            obtain ⟨l2, hdef, h12⟩ := Library.bind_ok_inv h11; obtain rfl := Library.ok_inj h12
            have hl2 : PortLinkReady ms l2 ∧ P l2 :=
              ⟨ready_deferred hl1.1 hmsUv hdef, hp.deferred l1 l2 msU hl1.1 hmsUv hl1.2 hdef⟩
            exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl2)
      | Later =>
        dsimp only at h8
        have htail_res : ∀ (lw : PLink), PortLinkReady ms lw ∧ P lw →
            (do
              let b1 ← fictionet_layer_link.Link.resolving placesMem lw next_hop
              if b1 then
                let q1 ← queue.Queue.is_asked slotRoom q at_
                let t1 := back (some { used with link := lw })
                ok (router.Sent.Waits, t1, q1)
              else
                let t1 := back (some { used with link := lw })
                ok (router.Sent.Ended table.End.Full, t1, q)) = ok out →
            out.2.1.now = t.now ∧
            PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn out.2.1.ports) := by
          intro lw hlw hrem
          obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv hrem
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h10; obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11
            exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hlw)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h10; obtain rfl := Library.ok_inj h10
            exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hlw)
        cases b with
        | true => simp only [↓reduceIte] at h8; exact htail_res l1 hl1 h8
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h8
          cases allowFresh with
          | true =>
            simp only [↓reduceIte] at h8; obtain ⟨lw, hwant, h9⟩ := Library.bind_ok_inv h8
            exact htail_res lw ⟨ready_want hl1.1 hmsUv hwant, hp.want l1 lw msU _ hl1.1 hmsUv hl1.2 hwant⟩ h9
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h8
            by_cases hsent0 : sent = 0#usize
            · rw [ite_eq_left hsent0] at h8; obtain ⟨b1, _, h9⟩ := Library.bind_ok_inv h8
              cases b1 with
              | true =>
                simp only [↓reduceIte] at h9; obtain ⟨lw, hwant, h10⟩ := Library.bind_ok_inv h9
                exact htail_res lw ⟨ready_want hl1.1 hmsUv hwant, hp.want l1 lw msU _ hl1.1 hmsUv hl1.2 hwant⟩ h10
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h9; obtain rfl := Library.ok_inj h9
                exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1)
            · rw [ite_eq_right hsent0] at h8; obtain ⟨lw, hwant, h9⟩ := Library.bind_ok_inv h8
              exact htail_res lw ⟨ready_want hl1.1 hmsUv hwant, hp.want l1 lw msU _ hl1.1 hmsUv hl1.2 hwant⟩ h9
      | Never _ =>
        dsimp only at h8
        cases b with
        | true =>
          simp only [↓reduceIte] at h8; obtain rfl := Library.ok_inj h8
          exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h8
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h8; obtain ⟨i4, _, h8⟩ := Library.bind_ok_inv h8
          by_cases hlt : msU < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt] at h8; obtain ⟨b1, _, h9⟩ := Library.bind_ok_inv h8
            cases b1 with
            | true =>
              simp only [↓reduceIte] at h9; obtain rfl := Library.ok_inj h9
              exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h9; obtain rfl := Library.ok_inj h9
              exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1)
          · rw [ite_eq_right hlt] at h8; obtain rfl := Library.ok_inj h8
            exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact hl1)

private theorem send_from_pres {P : PLink → Prop} {ms : Nat}
    (hp : SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held} {allowFresh : Bool} {st}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held allowFresh = ok (st, after)) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  unfold router.Router.send_from at hrun; obtain ⟨msU, hmsU, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨ms0, hms0, hmsv⟩ := Table.now_ms_spec portRoom routeRoom s.table
  obtain rfl := Library.ok_inj (hmsU.symm.trans hms0)
  have hmsUv : msU.val = ms := hmsv.trans hnow
  cases hh : held.hop with
  | Host => rw [hh] at h1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact ⟨rfl, h⟩
  | Port port addr =>
    rw [hh] at h1; obtain ⟨⟨_, _, _⟩, hloop, hok⟩ := Library.bind_ok_inv h1
    simp only [Std.uncurry_apply_pair] at hok; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
    exact send_from_loop_pres portRoom routeRoom slotRoom hPorts driver hp
      at_ held.is_asked allowFresh s.table.now msU port addr hmsUv s.table s.queue held.sent _ hloop h

private theorem send_waiting_for_pres {P : PLink → Prop} {ms : Nat}
    (hp : SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R} {port : Usize} {asked bOut : Bool}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s port asked = ok (bOut, after)) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  have hloop : ∀ (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
      (steps : Usize) (out : Bool × router.Router Ports Routes Slots R),
      router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver) next self port asked steps = ok out →
      self.table.now = s.table.now →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn self.table.ports) →
      out.2.table.now = s.table.now ∧
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn out.2.table.ports) := by
    apply router.Router.send_waiting_for_loop.fixpoint_induct
      (motive := fun f => ∀ next self steps out,
        f next self steps = ok out →
        self.table.now = s.table.now →
        PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn self.table.ports) →
        out.2.table.now = s.table.now ∧
        PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn out.2.table.ports))
    · exact Loop.answers_admissible3 _
    · intro _ ih next self steps out hr hn0 h0
      cases next with
      | none => obtain rfl := Library.ok_inj hr; exact ⟨hn0, h0⟩
      | some _ =>
        dsimp only at hr; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv hr
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨steps1, _, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
          by_cases hneq : (sl.held.is_asked != asked) = true
          · rw [ite_eq_left hneq] at h3; obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3
            exact ih next1 self steps1 out h4 hn0 h0
          · rw [ite_eq_right hneq] at h3; obtain ⟨b, _, h4⟩ := Library.bind_ok_inv h3
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h4; obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4
              exact ih next1 self steps1 out h5 hn0 h0
            | true =>
              simp only [↓reduceIte] at h4; obtain ⟨⟨s1, self1⟩, hsf, h5⟩ := Library.bind_ok_inv h4
              simp only [Std.uncurry_apply_pair] at h5
              have hA := send_from_pres portRoom routeRoom slotRoom hPorts rule driver hp (hn0.symm ▸ hnow) h0 hsf
              cases s1 with
              | Blocked => obtain rfl := Library.ok_inj h5; exact ⟨hA.1.trans hn0, hA.2⟩
              | Waits | Ask =>
                obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5
                exact ih next1 self1 steps1 out h6 (hA.1.trans hn0) hA.2
              | Ended _ =>
                obtain ⟨⟨next1, self2⟩, hdf, h6⟩ := Library.bind_ok_inv h5; simp only [Std.uncurry_apply_pair] at h6
                have hD := drop_for_pres portRoom routeRoom slotRoom hPorts rule driver hA.2 hdf
                exact ih next1 self2 steps1 out h6 (hD.1.trans (hA.1.trans hn0)) hD.2
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact ⟨hn0, h0⟩
  unfold router.Router.send_waiting_for at hrun
  obtain ⟨nxt, _, hloopRun⟩ := Library.bind_ok_inv hrun
  exact hloop nxt s 0#usize (bOut, after) hloopRun rfl h

theorem send_waiting_pres {P : PLink → Prop} {ms : Nat}
    (hp : SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  unfold router.Router.send_waiting at hrun
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h
  obtain ⟨t1, ht1, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨b, s1⟩, hswf1, h3⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h3
  have ht1' : t1.now = s.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn t1.ports) := by
    cases o with
    | none => obtain rfl := Library.ok_inj ht1; exact hbk none (fun _ hc => by cases hc)
    | some u =>
      obtain rfl := Library.ok_inj ht1
      exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl)
  have h1' := send_waiting_for_pres portRoom routeRoom slotRoom hPorts rule driver hp (ht1'.1.symm ▸ hnow) ht1'.2 hswf1
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain rfl := Library.ok_inj h3
    exact ⟨h1'.1.trans ht1'.1, h1'.2⟩
  | true =>
    simp only [↓reduceIte] at h3
    obtain ⟨⟨_, s2⟩, hswf2, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
    obtain rfl := Library.ok_inj h4
    have h2' := send_waiting_for_pres portRoom routeRoom slotRoom hPorts rule driver hp ((h1'.1.trans ht1'.1).symm ▸ hnow) h1'.2 hswf2
    exact ⟨h2'.1.trans (h1'.1.trans ht1'.1), h2'.2⟩

private theorem enter_pres {P : PLink → Prop} {s after : router.Router Ports Routes Slots R}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.enter portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    after.table.now = s.table.now ∧ PortsLinkPred P (portsIn after.table.ports) := by
  have hmr : ∀ {s0 s1 : router.Router Ports Routes Slots R} {from_ o},
      PortsLinkPred P (portsIn s0.table.ports) →
      router.Router.make_room portRoom routeRoom slotRoom rule (recording driver) s0 from_ = ok (o, s1) →
      s1.table.now = s0.table.now ∧ PortsLinkPred P (portsIn s1.table.ports) := by
    have hloop : ∀ (k : Nat) (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots)
        (r : R) (b : Bool) (o0 : Option Usize) (bus : rules.Origin) (steps : Usize) {o1 t' q' r' b' o2},
        Usize.max - steps.val = k → PortsLinkPred P (portsIn t.ports) →
        router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver) next t q r b o0 bus steps =
          ok (o1, t', q', r', b', o2) →
        t'.now = t.now ∧ PortsLinkPred P (portsIn t'.ports) := by
      intro k; induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro next t q r b o0 bus steps o1 t' q' r' b' o2 hk h0 hr; subst hk
        rw [router.Router.make_room_loop.eq_def] at hr
        cases next with
        | none => have h6 := Library.ok_inj hr; simp only [Prod.mk.injEq] at h6; rw [← h6.2.1]; exact ⟨rfl, h0⟩
        | some _ =>
          dsimp only at hr; obtain ⟨i, _, hr⟩ := Library.bind_ok_inv hr
          by_cases hlt : steps < i
          · rw [ite_eq_left hlt] at hr; obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨b1, _, hr⟩ := Library.bind_ok_inv hr
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hr; obtain ⟨⟨_, _⟩, hdf, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
              obtain ⟨⟨_, _⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
              have h6 := Library.ok_inj hr; simp only [Prod.mk.injEq] at h6; rw [← h6.2.1]
              exact drop_for_pres portRoom routeRoom slotRoom hPorts rule driver h0 hdf
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hr; obtain ⟨next1, _, hr⟩ := Library.bind_ok_inv hr
              obtain ⟨steps1, hst1, hr⟩ := Library.bind_ok_inv hr
              obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps i hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1')
              exact ih (Usize.max - steps1.val) (by scalar_tac) next1 t q r b o0 bus steps1 rfl h0 hr
          · rw [ite_eq_right hlt] at hr; have h6 := Library.ok_inj hr; simp only [Prod.mk.injEq] at h6; rw [← h6.2.1]; exact ⟨rfl, h0⟩
    intro s0 s1 from_ o h0 hr; unfold router.Router.make_room at hr
    obtain ⟨⟨o0, q0⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
    cases o0 with
    | some _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj hr; exact ⟨rfl, h0⟩
    | none =>
      dsimp only at hr; obtain ⟨bus, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨nxt, _, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨⟨_, _, _, _, _, _⟩, hl, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj hr; exact hloop _ nxt s0.table q0 s0.rule s0.is_lent s0.read_by_net bus 0#usize rfl h0 hl
  unfold router.Router.enter at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨o, s1⟩, hmr1, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
  have h1' := hmr h hmr1
  cases o with
  | none => obtain rfl := Library.ok_inj h2; exact h1'
  | some _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, how, h4⟩ := Library.bind_ok_inv h3
    obtain rfl := Library.ok_inj h4
    have h2' := table_one_waits_pres portRoom routeRoom hPorts h1'.2 how
    exact ⟨h2'.1.trans h1'.1, h2'.2⟩

theorem may_go_pres {P : PLink → Prop} {s after : router.Router Ports Routes Slots R} {port : Usize}
    (h : PortsLinkPred P (portsIn s.table.ports))
    (hrun : router.Router.may_go portRoom routeRoom slotRoom rule (recording driver) s port = ok after) :
    after.table.now = s.table.now ∧ PortsLinkPred P (portsIn after.table.ports) := by
  unfold router.Router.may_go at hrun
  obtain ⟨⟨o, back⟩, hpm, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨ho, hbk⟩ := portsLinkPred_of_portMut routeRoom hPorts hpm h
  cases o with
  | none => obtain rfl := Library.ok_inj h1; exact hbk none (fun _ hc => by cases hc)
  | some u =>
    obtain rfl := Library.ok_inj h1
    exact hbk (some _) (fun _ h1 => by obtain rfl := Option.some.inj h1; exact ho u rfl)

private theorem go_pres {P : PLink → Prop} {ms : Nat} {atOnce : Bool}
    (hp : atOnce = true → SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R} {held : memory.Held}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.go portRoom routeRoom slotRoom rule (recording driver) s held atOnce = ok after) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  unfold router.Router.go at hrun; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
  cases hh : held.hop with
  | Host =>
    rw [hh] at h1; dsimp only at h1
    have h' := enter_pres portRoom routeRoom slotRoom hPorts rule driver (h := by dsimp only; exact h) h1
    exact h'
  | Port port _ =>
    rw [hh] at h1; dsimp only at h1; obtain ⟨turn, hturn, h2⟩ := Library.bind_ok_inv h1
    have htrue_of : turn ≠ .Later → atOnce = true := by
      intro hne; cases ha : atOnce with
      | true => rfl
      | false =>
        rw [ha] at hturn; unfold router.Router.turn at hturn
        obtain ⟨o, _, ht1⟩ := Library.bind_ok_inv hturn
        cases o with
        | none => exact absurd (Library.ok_inj ht1).symm hne
        | some _ =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ht1
          exact absurd (Library.ok_inj ht1).symm hne
    cases turn with
    | Now =>
      obtain ⟨⟨st, s1⟩, hsf, h3⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h3
      have h1' := send_from_pres portRoom routeRoom slotRoom hPorts rule driver (hp (htrue_of (by simp))) (hnow := by dsimp only; exact hnow) (h := by dsimp only; exact h) hsf
      cases st with
      | Ended _ =>
        cases hm : held.is_made with
        | true => simp only [hm, ↓reduceIte] at h3; obtain rfl := Library.ok_inj h3; exact h1'
        | false =>
          simp only [hm, Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
          obtain ⟨_, hcnt, h5⟩ := Library.bind_ok_inv h4; obtain rfl := Library.ok_inj h5
          have h2' := table_count_pres portRoom routeRoom hPorts h1'.2 hcnt
          exact ⟨h2'.1.trans h1'.1, h2'.2⟩
      | Waits | Blocked =>
        have h2' := enter_pres portRoom routeRoom slotRoom hPorts rule driver h1'.2 h3
        exact ⟨h2'.1.trans h1'.1, h2'.2⟩
      | Ask =>
        have hpT := hp (htrue_of (by simp))
        obtain ⟨⟨b, s2⟩, hswf, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
        have h2' := send_waiting_for_pres portRoom routeRoom slotRoom hPorts rule driver hpT (h1'.1.symm ▸ hnow) h1'.2 hswf
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h4
          have h3' := enter_pres portRoom routeRoom slotRoom hPorts rule driver h2'.2 h4
          exact ⟨h3'.1.trans (h2'.1.trans h1'.1), h3'.2⟩
        | true =>
          simp only [↓reduceIte] at h4
          obtain ⟨⟨st2, s3⟩, hsf2, h5⟩ := Library.bind_ok_inv h4; simp only [Std.uncurry_apply_pair] at h5
          have h3' := send_from_pres portRoom routeRoom slotRoom hPorts rule driver hpT ((h2'.1.trans h1'.1).symm ▸ hnow) h2'.2 hsf2
          cases st2 with
          | Ended _ =>
            cases hm : held.is_made with
            | true => simp only [hm, ↓reduceIte] at h5; obtain rfl := Library.ok_inj h5; exact ⟨h3'.1.trans (h2'.1.trans h1'.1), h3'.2⟩
            | false =>
              simp only [hm, Bool.false_eq_true, ↓reduceIte] at h5; obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
              obtain ⟨_, hcnt, h7⟩ := Library.bind_ok_inv h6; obtain rfl := Library.ok_inj h7
              have h4' := table_count_pres portRoom routeRoom hPorts h3'.2 hcnt
              exact ⟨h4'.1.trans (h3'.1.trans (h2'.1.trans h1'.1)), h4'.2⟩
          | Waits | Ask | Blocked =>
            have h4' := enter_pres portRoom routeRoom slotRoom hPorts rule driver h3'.2 h5
            exact ⟨h4'.1.trans (h3'.1.trans (h2'.1.trans h1'.1)), h4'.2⟩
    | AfterOthers =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1' := enter_pres portRoom routeRoom slotRoom hPorts rule driver (h := by dsimp only; exact h) he
      have h2' := send_waiting_pres portRoom routeRoom slotRoom hPorts rule driver (hp (htrue_of (by simp))) (h1'.1.symm ▸ hnow) h1'.2 h3
      exact ⟨h2'.1.trans h1'.1, h2'.2⟩
    | Later =>
      obtain ⟨s1, he, h3⟩ := Library.bind_ok_inv h2
      have h1' := enter_pres portRoom routeRoom slotRoom hPorts rule driver (h := by dsimp only; exact h) he
      have h2' := may_go_pres portRoom routeRoom slotRoom hPorts rule driver h1'.2 h3
      exact ⟨h2'.1.trans h1'.1, h2'.2⟩

omit hPorts in
private theorem change_table_eq_local {s after : router.Router Ports Routes Slots R} {fl : flows.Flow}
    {res : core.result.Result Unit rules.Refusal}
    (hrun : router.Router.change portRoom routeRoom slotRoom rule (recording driver) s fl = ok (res, after)) :
    after.table = s.table := by
  unfold router.Router.change at hrun
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl

omit hPorts in
private theorem judge_table_eq_local {s after : router.Router Ports Routes Slots R} {isMade : Bool} {f : table.Fate}
    (hrun : router.Router.judge portRoom routeRoom slotRoom rule (recording driver) s isMade = ok (f, after)) :
    after.table = s.table := by
  have har : ∀ {s0 s1 : router.Router Ports Routes Slots R} {r},
      router.Router.ask_received portRoom routeRoom slotRoom rule (recording driver) s0 = ok (r, s1) → s1.table = s0.table := by
    intro s0 s1 r h; unfold router.Router.ask_received at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨cf, _, h⟩ := Library.bind_ok_inv h
    cases cf with
    | Break _ => obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
    | Continue _ =>
      obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
      cases o with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; rfl
      | some _ => dsimp only at h; have hc := change_table_eq_local portRoom routeRoom slotRoom rule driver h; exact hc
  have haro : ∀ {s0 s1 : router.Router Ports Routes Slots R} {hop hop1 r},
      router.Router.ask_routed portRoom routeRoom slotRoom rule (recording driver) s0 hop = ok (r, s1, hop1) → s1.table = s0.table := by
    intro s0 s1 hop hop1 r h; unfold router.Router.ask_routed at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h
    obtain ⟨cf, _, h⟩ := Library.bind_ok_inv h
    cases cf with
    | Break _ => obtain ⟨_, _, h⟩ := Library.bind_ok_inv h; obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h; rfl
    | Continue _ =>
      obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h; rfl
      | some _ =>
        obtain ⟨⟨_, _⟩, h1, h2⟩ := Library.bind_ok_inv h; simp only [Std.uncurry_apply_pair] at h2
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj h2
        have hc := change_table_eq_local portRoom routeRoom slotRoom rule driver h1; exact hc
  unfold router.Router.judge at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨r, s1⟩, hrec, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2; have ht1 := har hrec
  cases r with
  | Err _ => obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h3; exact ht1
  | Ok _ =>
    obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4
    cases o with
    | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact ht1
    | some _ =>
      obtain ⟨r1, _, h6⟩ := Library.bind_ok_inv h5
      cases r1 with
      | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h6; exact ht1
      | Ok _ =>
        obtain ⟨⟨r2, s2, _⟩, hro, h7⟩ := Library.bind_ok_inv h6; simp only [Std.uncurry_apply_pair] at h7; have ht2 := (haro hro).trans ht1
        cases r2 with
        | Err _ => obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h8; exact ht2
        | Ok _ =>
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
          obtain ⟨o1, _, h10⟩ := Library.bind_ok_inv h9
          cases o1 with
          | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h10; exact ht2
          | some _ => obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h11; exact ht2

private theorem send_made_pres {P : PLink → Prop} {ms : Nat} {atOnce : Bool}
    (hp : atOnce = true → SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.send_made portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  unfold router.Router.send_made at hrun; obtain ⟨⟨_, _⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at h1
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
  have ht1 : s1.table = s.table := by have h := judge_table_eq_local portRoom routeRoom slotRoom rule driver hj; exact h
  cases f with
  | Pass _ =>
    have hg := go_pres portRoom routeRoom slotRoom hPorts rule driver hp (by rw [ht1]; exact hnow) (by rw [ht1]; exact h) h2
    exact ⟨hg.1.trans (congrArg table.Table.now ht1), hg.2⟩
  | Answer _ | Tell _ _ | Drop _ => obtain rfl := Library.ok_inj h2; exact ⟨congrArg table.Table.now ht1, by rw [ht1]; exact h⟩

theorem pass_pres {P : PLink → Prop} {ms : Nat} {atOnce : Bool}
    (hp : atOnce = true → SendLinkPres ms P)
    {s after : router.Router Ports Routes Slots R}
    (hnow : s.table.now.micros.val.toNat / 1000 = ms)
    (h : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s.table.ports))
    (hrun : router.Router.pass portRoom routeRoom slotRoom rule (recording driver) s atOnce = ok after) :
    after.table.now = s.table.now ∧
    PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn after.table.ports) := by
  have hrep : ∀ {s0 s1 : router.Router Ports Routes Slots R} {from_ rep out out' res},
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s0.table.ports) →
      router.Router.report portRoom routeRoom slotRoom rule (recording driver) s0 from_ rep out = ok (res, s1, out') →
      s1.table.now = s0.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s1.table.ports) := by
    intro s0 s1 from_ rep out out' res h0 hr; unfold router.Router.report at hr
    obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
    split at hr
    · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hr; exact ⟨rfl, h0⟩
    · obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨o, _, hr⟩ := Library.bind_ok_inv hr
      cases o with
      | none => obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hr; exact ⟨rfl, h0⟩
      | some _ =>
        obtain ⟨⟨_, _, _⟩, htr, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hr
        exact table_report_pres portRoom routeRoom hPorts h0 htr
  have hpm : ∀ {s0 s1 : router.Router Ports Routes Slots R} {from_ octs},
      s0.table.now.micros.val.toNat / 1000 = ms →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s0.table.ports) →
      router.Router.pass_made portRoom routeRoom slotRoom rule (recording driver) s0 from_ octs atOnce = ok s1 →
      s1.table.now = s0.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s1.table.ports) := by
    intro s0 s1 from_ octs hn0 h0 hr; unfold router.Router.pass_made at hr
    obtain ⟨⟨_, _⟩, _, hr⟩ := Library.bind_ok_inv hr; simp only [Std.uncurry_apply_pair] at hr
    obtain ⟨_, _, hr⟩ := Library.bind_ok_inv hr
    have hsm := send_made_pres portRoom routeRoom slotRoom hPorts rule driver hp (hnow := by dsimp only; exact hn0) (h := by dsimp only; exact h0) hr; exact hsm
  have hlv : ∀ {s0 s1 : router.Router Ports Routes Slots R} {from_ held},
      s0.table.now.micros.val.toNat / 1000 = ms →
      PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s0.table.ports) →
      router.Router.leave portRoom routeRoom slotRoom rule (recording driver) s0 from_ held atOnce = ok s1 →
      s1.table.now = s0.table.now ∧ PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s1.table.ports) := by
    intro s0 s1 from_ held hn0 h0 hr; unfold router.Router.leave at hr
    obtain ⟨b, _, hr⟩ := Library.bind_ok_inv hr; obtain ⟨s2, hs2, hr⟩ := Library.bind_ok_inv hr
    have ht2 : s2.table = s0.table := by
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at hs2; obtain rfl := Library.ok_inj hs2; rfl
      | true =>
        simp only [↓reduceIte] at hs2; unfold router.Router.go_a_hop at hs2
        obtain ⟨⟨_, _⟩, _, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
        obtain ⟨⟨_, _⟩, _, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
        obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
        split at hs2
        · obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; simp only [lift, Std.bind_ok] at hs2
          obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; obtain rfl := Library.ok_inj hs2; rfl
        · obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; simp only [lift, Std.bind_ok] at hs2
          obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2
          obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; obtain ⟨⟨_, _⟩, _, hs2⟩ := Library.bind_ok_inv hs2; simp only [Std.uncurry_apply_pair] at hs2
          obtain ⟨_, _, hs2⟩ := Library.bind_ok_inv hs2; obtain rfl := Library.ok_inj hs2; rfl
    have hg := go_pres portRoom routeRoom slotRoom hPorts rule driver hp (by rw [ht2]; exact hn0) (by rw [ht2]; exact h0) hr
    exact ⟨hg.1.trans (congrArg table.Table.now ht2), hg.2⟩
  unfold router.Router.pass at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨f, s1⟩, hj, h2⟩ := Library.bind_ok_inv h1; simp only [Std.uncurry_apply_pair] at h2
  have ht1 : s1.table = s.table := by have h := judge_table_eq_local portRoom routeRoom slotRoom rule driver hj; exact h
  have hn1 : s1.table.now.micros.val.toNat / 1000 = ms := by rw [ht1]; exact hnow
  have hp1 : PortsLinkPred (fun l => PortLinkReady ms l ∧ P l) (portsIn s1.table.ports) := by rw [ht1]; exact h
  cases f with
  | Pass _ =>
    obtain ⟨o, _, h3⟩ := Library.bind_ok_inv h2
    cases o with
    | none =>
      have h' := hlv hn1 hp1 h3; exact ⟨h'.1.trans (congrArg table.Table.now ht1), h'.2⟩
    | some _ =>
      unfold router.Router.leave_and_tell at h3
      obtain ⟨⟨told, s2, _⟩, hr1, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
      obtain ⟨s3, hl2, h5⟩ := Library.bind_ok_inv h4
      have h2' := hrep hp1 hr1
      have h3' := hlv (by rw [h2'.1]; exact hn1) h2'.2 hl2
      cases told with
      | none => obtain rfl := Library.ok_inj h5; exact ⟨h3'.1.trans (h2'.1.trans (congrArg table.Table.now ht1)), h3'.2⟩
      | some _ =>
        obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
        have h4' := hpm (by rw [h3'.1, h2'.1]; exact hn1) h3'.2 h6
        exact ⟨h4'.1.trans (h3'.1.trans (h2'.1.trans (congrArg table.Table.now ht1))), h4'.2⟩
  | Answer _ =>
    simp only [lift, Std.bind_ok] at h2; obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2; simp only [Std.uncurry_apply_pair] at h3
    obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
    obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
    have h' := send_made_pres portRoom routeRoom slotRoom hPorts rule driver hp (hnow := by dsimp only; exact hn1) (h := by dsimp only; exact hp1) h5
    exact ⟨by rw [h'.1]; dsimp only; exact congrArg table.Table.now ht1, h'.2⟩
  | Tell _ _ =>
    obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2
    have h2' := table_count_pres portRoom routeRoom hPorts hp1 hcnt
    obtain ⟨⟨o, s2, _⟩, hr1, h4⟩ := Library.bind_ok_inv h3; simp only [Std.uncurry_apply_pair] at h4
    have h3' := hrep h2'.2 hr1
    cases o with
    | none => obtain rfl := Library.ok_inj h4; exact ⟨h3'.1.trans (h2'.1.trans (congrArg table.Table.now ht1)), h3'.2⟩
    | some _ =>
      obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
      have h4' := hpm (by rw [h3'.1, h2'.1]; exact hn1) h3'.2 h5
      exact ⟨h4'.1.trans (h3'.1.trans (h2'.1.trans (congrArg table.Table.now ht1))), h4'.2⟩
  | Drop _ =>
    obtain ⟨_, hcnt, h3⟩ := Library.bind_ok_inv h2; obtain rfl := Library.ok_inj h3
    have h2' := table_count_pres portRoom routeRoom hPorts hp1 hcnt
    exact ⟨h2'.1.trans (congrArg table.Table.now ht1), h2'.2⟩

end GenericPres

end RouterProofs.Contained.Top
