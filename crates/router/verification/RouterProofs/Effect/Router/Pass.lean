import FictionetRouter.Groups.router_Router_may_ask
import FictionetRouter.Groups.router_Router_no_source6
import FictionetRouter.Groups.router_Router_unanswered
import FictionetRouter.Groups.router_Router_is_for_many
import FictionetRouter.Groups.router_Router_better_hop
import FictionetRouter.Groups.router_Router_report
import FictionetRouter.Groups.router_Router_change
import FictionetRouter.Groups.router_Router_ask_received
import FictionetRouter.Groups.router_Router_ask_routed
import FictionetRouter.Groups.router_Router_judge
import FictionetRouter.Groups.router_Router_go_a_hop
import FictionetRouter.Groups.router_Router_enter
import FictionetRouter.Groups.router_Turn
import FictionetRouter.Groups.router_Router_may_go
import FictionetRouter.Groups.router_Router_go
import FictionetRouter.Groups.router_Router_leave
import FictionetRouter.Groups.router_Router_leave_and_tell
import FictionetRouter.Groups.router_Router_send_made
import FictionetRouter.Groups.router_Router_pass_made
import FictionetRouter.Groups.router_Router_pass
import FictionetRouter.Groups.router_Router_fail
import RouterProofs.Effect.Router.Basic
import RouterAcceptance.Answers

/-! # Forwarding and rule-query helpers of `router::Router`

Totality lemmas for `may_ask`, `unanswered`, `is_for_many`, `better_hop`,
`report`, `change`, `ask_received`, `ask_routed`, `judge`, `go_a_hop`, `enter`,
`turn`, `may_go`, `go`, `leave`, `leave_and_tell`, `send_made`, `pass_made`,
`pass`, and `fail`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section Pass

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

theorem may_ask_ok (self : router.Router Ports Routes Slots R) (port : Usize)
    (hop : fictionet_core.addresses.Address)
    (hport : ∃ o, table.Table.port portRoom routeRoom self.table port = ok o)
    (hused : ∀ used : interface.Used D, ∃ b, interface.Used.may_ask used hop = ok b) :
    ∃ b, router.Router.may_ask portRoom routeRoom slotRoom rule dev self port hop = ok b := by
  unfold router.Router.may_ask
  obtain ⟨o, ho⟩ := hport
  rw [ho, Std.bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some used => exact hused used

theorem no_source6_ok (self : router.Router Ports Routes Slots R) (port : Usize)
    (hport : ∃ o, table.Table.port portRoom routeRoom self.table port = ok o)
    (hused : ∀ used : interface.Used D, ∃ b, interface.Used.no_source6 used = ok b) :
    ∃ b, router.Router.no_source6 portRoom routeRoom slotRoom rule dev self port = ok b := by
  unfold router.Router.no_source6
  obtain ⟨o, ho⟩ := hport
  rw [ho, Std.bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some used => exact hused used

theorem unanswered_ok (self : router.Router Ports Routes Slots R) (port : Usize) (ms : U64)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back))
    (hused : ∀ used : interface.Used D, ∃ o1 used1, interface.Used.unanswered used ms = ok (o1, used1)) :
    ∃ res after, router.Router.unanswered portRoom routeRoom slotRoom rule dev self port ms = ok (res, after) := by
  unfold router.Router.unanswered
  obtain ⟨o, back, hpm⟩ := hpmut
  simp only [hpm, Std.bind_ok, Std.uncurry_apply_pair]
  cases o with
  | none => exact ⟨none, { self with table := back none }, rfl⟩
  | some used =>
    try dsimp only
    obtain ⟨o1, used1, hu1⟩ := hused used
    simp only [hu1, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨o1, { self with table := back (some used1) }, rfl⟩

theorem is_for_many_ok (self : router.Router Ports Routes Slots R)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hocts : ∀ s : memory.Slot MTU, ∃ octs, memory.Slot.impl.octets s = ok octs)
    (hread : ∀ octs : Slice U8, ∃ o, header.read octs = ok o)
    (hmany : ∀ seen, ∃ b, table.Table.is_for_many portRoom routeRoom self.table seen = ok b) :
    ∃ b, router.Router.is_for_many portRoom routeRoom slotRoom rule dev self = ok b := by
  unfold router.Router.is_for_many
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨octs, hocts⟩ := hocts s
  obtain ⟨o, ho⟩ := hread octs
  simp only [hs, hocts, ho, Std.bind_ok]
  cases o with
  | none => exact ⟨false, rfl⟩
  | some seen => exact hmany seen

theorem better_hop_ok (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hocts : ∀ s : memory.Slot MTU, ∃ octs, memory.Slot.impl.octets s = ok octs)
    (hread : ∀ octs : Slice U8, ∃ o, header.read octs = ok o)
    (hbetter : ∀ seen, ∃ o, table.Table.better_hop portRoom routeRoom self.table «from» seen hop = ok o) :
    ∃ o, router.Router.better_hop portRoom routeRoom slotRoom rule dev self «from» hop = ok o := by
  unfold router.Router.better_hop
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨octs, hocts⟩ := hocts s
  obtain ⟨o, ho⟩ := hread octs
  simp only [hs, hocts, ho, Std.bind_ok]
  cases o with
  | none => exact ⟨none, rfl⟩
  | some seen => exact hbetter seen

theorem report_ok (self : router.Router Ports Routes Slots R) («from» : rules.Origin)
    (rep : message.Report) (out : Array U8 1280#usize)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hocts : ∀ s : memory.Slot MTU, ∃ octs, memory.Slot.impl.octets s = ok octs)
    (hread : ∀ octs : Slice U8, ∃ o, header.read octs = ok o)
    (hrep : ∀ seen, ∃ o t out1, table.Table.report portRoom routeRoom self.table «from» seen rep MTU out =
      ok (o, t, out1)) :
    ∃ o after out1, router.Router.report portRoom routeRoom slotRoom rule dev self «from» rep out =
      ok (o, after, out1) := by
  unfold router.Router.report
  obtain ⟨s, hs⟩ := hhand
  rw [hs, Std.bind_ok]
  cases s.is_silent with
  | true => exact ⟨none, self, out, rfl⟩
  | false =>
    obtain ⟨octs, hocts⟩ := hocts s
    obtain ⟨o, ho⟩ := hread octs
    simp only [Bool.false_eq_true, ↓reduceIte, hocts, ho, Std.bind_ok]
    cases o with
    | none => exact ⟨none, self, out, rfl⟩
    | some seen =>
      obtain ⟨o1, t, out1, hr⟩ := hrep seen
      exact ⟨o1, { self with table := t }, out1, by simp [hr]⟩

theorem change_ok (self : router.Router Ports Routes Slots R) (flow : flows.Flow)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hocts : ∀ s : memory.Slot MTU, ∃ octs, memory.Slot.impl.octets s = ok octs)
    (hread : ∀ octs : Slice U8, ∃ o, header.read octs = ok o)
    (htold : ∀ seen, ∃ b, table.Table.may_be_told portRoom routeRoom self.table seen = ok b)
    (hmut : ∃ slot back, queue.Queue.at_hand_mut slotRoom self.queue = ok (slot, back))
    (hset : ∀ slot : memory.Slot MTU, ∃ r s2, memory.Slot.set_flow slot flow = ok (r, s2)) :
    ∃ r after, router.Router.change portRoom routeRoom slotRoom rule dev self flow = ok (r, after) := by
  unfold router.Router.change
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨octs, hocts⟩ := hocts s
  obtain ⟨o, ho⟩ := hread octs
  obtain ⟨slot, back, hmut⟩ := hmut
  rw [hs, Std.bind_ok, hocts, Std.bind_ok, ho, Std.bind_ok]
  cases o with
  | none =>
    simp only [Std.bind_ok, hmut, Std.uncurry_apply_pair]
    obtain ⟨r, s2, hset2⟩ := hset { slot with is_silent := slot.is_silent || decide (¬ false = true) }
    exact ⟨r, { self with queue := back s2 }, by simp only [hset2, Std.bind_ok, Std.uncurry_apply_pair]⟩
  | some seen =>
    obtain ⟨mb, hmb⟩ := htold seen
    simp only [hmb, hmut, Std.bind_ok, Std.uncurry_apply_pair]
    obtain ⟨r, s2, hset2⟩ := hset { slot with is_silent := slot.is_silent || decide (¬ mb = true) }
    exact ⟨r, { self with queue := back s2 }, by simp only [hset2, Std.bind_ok, Std.uncurry_apply_pair]⟩

theorem ask_received_ok (hrep : RouterAccept.Replying rule) (self : router.Router Ports Routes Slots R)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hpkt : ∀ s : memory.Slot MTU, ∃ p, view.Packet.of s = ok p)
    (hchg : ∀ p, ∃ o, view.Packet.impl.changed p = ok o)
    (hset : ∀ r1 flow, ∃ res after, router.Router.change portRoom routeRoom slotRoom rule dev
      { self with rule := r1 } flow = ok (res, after)) :
    ∃ res after, router.Router.ask_received portRoom routeRoom slotRoom rule dev self = ok (res, after) := by
  unfold router.Router.ask_received
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨pkt, hpkt⟩ := hpkt s
  obtain ⟨⟨r, t, pkt1⟩, hrule⟩ := hrep.received self.rule pkt
  cases r with
  | Err ref =>
    exact ⟨.Err ref, { self with rule := t }, by
      simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]⟩
  | Ok _ =>
    obtain ⟨o, ho⟩ := hchg pkt1
    cases o with
    | none => exact ⟨.Ok (), { self with rule := t }, by simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch, ho]⟩
    | some flow =>
      obtain ⟨res, after, hch⟩ := hset t flow
      exact ⟨res, after, by simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch, ho, hch]⟩

theorem ask_routed_ok (hrep : RouterAccept.Replying rule)
    (self : router.Router Ports Routes Slots R) (hop : rules.Hop)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hpkt : ∀ s : memory.Slot MTU, ∃ p, view.Packet.of s = ok p)
    (hchg : ∀ p, ∃ o, view.Packet.impl.changed p = ok o)
    (hset : ∀ r1 flow, ∃ res after, router.Router.change portRoom routeRoom slotRoom rule dev
      { self with rule := r1 } flow = ok (res, after)) :
    ∃ res after hop1, router.Router.ask_routed portRoom routeRoom slotRoom rule dev self hop =
      ok (res, after, hop1) := by
  unfold router.Router.ask_routed
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨pkt, hpkt⟩ := hpkt s
  obtain ⟨⟨r, t, pkt1, hop1⟩, hrule⟩ := hrep.routed self.rule pkt hop
  cases r with
  | Err ref =>
    exact ⟨.Err ref, { self with rule := t }, hop1, by
      simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]⟩
  | Ok _ =>
    obtain ⟨o, ho⟩ := hchg pkt1
    cases o with
    | none => exact ⟨.Ok (), { self with rule := t }, hop1, by simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch, ho]⟩
    | some flow =>
      obtain ⟨r1, self1, hch⟩ := hset t flow
      exact ⟨r1, self1, hop1, by simp [hs, hpkt, hrule, core.result.Result.Insts.CoreOpsTry.branch, ho, hch]⟩

theorem enter_ok (self : router.Router Ports Routes Slots R)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hroom : ∀ from_, ∃ o s1, router.Router.make_room portRoom routeRoom slotRoom rule dev self from_ = ok (o, s1))
    (happ : ∀ (s1 : router.Router Ports Routes Slots R) at_, ∃ q, queue.Queue.append slotRoom s1.queue at_ = ok q)
    (hwaits : ∀ (s1 : router.Router Ports Routes Slots R) from_, ∃ t, table.Table.one_waits portRoom routeRoom s1.table from_ = ok t) :
    ∃ after, router.Router.enter portRoom routeRoom slotRoom rule dev self = ok after := by
  unfold router.Router.enter
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨o, s1, hroom⟩ := hroom s.origin
  cases o with
  | none => exact ⟨s1, by simp [hs, hroom]⟩
  | some at_ =>
    obtain ⟨q, hq⟩ := happ s1 at_
    obtain ⟨t, ht⟩ := hwaits s1 s.origin
    exact ⟨{ s1 with table := t, queue := q }, by simp [hs, hroom, hq, ht]⟩

theorem turn_ok (self : router.Router Ports Routes Slots R) (port : Usize) (atOnce : Bool)
    (hport : ∃ o, table.Table.port portRoom routeRoom self.table port = ok o)
    (hnow : ∃ ms, table.Table.now_ms portRoom routeRoom self.table = ok ms) :
    ∃ t, router.Router.turn portRoom routeRoom slotRoom rule dev self port atOnce = ok t := by
  unfold router.Router.turn
  obtain ⟨o, ho⟩ := hport
  rw [ho, Std.bind_ok]
  cases o with
  | none => exact ⟨.Later, rfl⟩
  | some used =>
    dsimp only
    split
    · obtain ⟨ms, hms⟩ := hnow
      rw [hms, Std.bind_ok]
      by_cases hle : used.wake <= ms
      · rw [ite_eq_left hle]; exact ⟨.AfterOthers, rfl⟩
      · rw [ite_eq_right hle]; exact ⟨.Now, rfl⟩
    · exact ⟨.Later, rfl⟩

theorem may_go_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (port : Usize)
    (hpmut : ∃ o back, table.Table.port_mut portRoom routeRoom self.table port = ok (o, back) ∧
      (o = none → Inv { self with table := back none }) ∧
      (∀ used, o = some used → Inv { self with table := back (some { used with wake := 0#u64 }) })) :
    ∃ after, router.Router.may_go portRoom routeRoom slotRoom rule dev self port = ok after ∧
      Inv after := by
  unfold router.Router.may_go
  obtain ⟨o, back, hpm, hnone, hsome⟩ := hpmut
  cases o with
  | none => exact ⟨{ self with table := back none }, by simp [hpm], hnone rfl⟩
  | some used =>
    exact ⟨{ self with table := back (some { used with wake := 0#u64 }) }, by simp [hpm], hsome used rfl⟩

theorem go_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (held : memory.Held) (atOnce : Bool)
    (hmut : ∃ s back, queue.Queue.at_hand_mut slotRoom self.queue = ok (s, back) ∧
      Inv { self with queue := back { s with held } })
    (henter : ∀ s1, Inv s1 → ∃ s2, router.Router.enter portRoom routeRoom slotRoom rule dev s1 = ok s2 ∧ Inv s2)
    (hturn : ∀ s1 port, Inv s1 → ∃ t, router.Router.turn portRoom routeRoom slotRoom rule dev s1 port atOnce = ok t)
    (hsendFrom : ∀ (allowFresh : Bool) (s1 : router.Router Ports Routes Slots R), Inv s1 →
      ∃ res s2, router.Router.send_from portRoom routeRoom slotRoom rule dev s1 s1.queue.at_hand held allowFresh = ok (res, s2) ∧ Inv s2)
    (hhand : ∀ (s1 : router.Router Ports Routes Slots R), Inv s1 → ∃ sl, queue.Queue.impl.at_hand slotRoom s1.queue = ok sl)
    (hcount : ∀ (s1 : router.Router Ports Routes Slots R) orig e, Inv s1 →
      ∃ t, table.Table.count portRoom routeRoom s1.table orig e = ok t ∧ Inv { s1 with table := t })
    (hsendWaitFor : ∀ s1 port asked, Inv s1 →
      ∃ b s2, router.Router.send_waiting_for portRoom routeRoom slotRoom rule dev s1 port asked = ok (b, s2) ∧ Inv s2)
    (hsendWait : ∀ s1 port, Inv s1 →
      ∃ s2, router.Router.send_waiting portRoom routeRoom slotRoom rule dev s1 port = ok s2 ∧ Inv s2)
    (hmayGo : ∀ s1 port, Inv s1 →
      ∃ s2, router.Router.may_go portRoom routeRoom slotRoom rule dev s1 port = ok s2 ∧ Inv s2) :
    ∃ after, router.Router.go portRoom routeRoom slotRoom rule dev self held atOnce = ok after ∧
      Inv after := by
  unfold router.Router.go
  obtain ⟨s, back, hqmut, hinv0⟩ := hmut
  simp only [hqmut, Std.bind_ok, Std.uncurry_apply_pair]
  cases held.hop with
  | Host =>
    try dsimp only
    exact henter { self with queue := back { s with held } } hinv0
  | Port port _ =>
    try dsimp only
    obtain ⟨t, ht⟩ := hturn { self with queue := back { s with held } } port hinv0
    rw [ht, Std.bind_ok]
    cases t with
    | Now =>
      try dsimp only
      obtain ⟨res, s1, hsf, hinv1⟩ := hsendFrom false { self with queue := back { s with held } } hinv0
      simp only [hsf, Std.bind_ok, Std.uncurry_apply_pair]
      cases res with
      | Ended «end» =>
        try dsimp only
        cases held.is_made with
        | true =>
          simp only [↓reduceIte]
          exact ⟨s1, rfl, hinv1⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, hs2⟩ := hhand s1 hinv1
          obtain ⟨t1, ht1, hinv2⟩ := hcount s1 s2.origin «end» hinv1
          rw [hs2, Std.bind_ok, ht1, Std.bind_ok]
          exact ⟨{ s1 with table := t1 }, rfl, hinv2⟩
      | Waits => try dsimp only; exact henter s1 hinv1
      | Ask =>
        try dsimp only
        obtain ⟨b, s2, hswf, hinv2⟩ := hsendWaitFor s1 port true hinv1
        simp only [hswf, Std.bind_ok, Std.uncurry_apply_pair]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact henter s2 hinv2
        | true =>
          simp only [↓reduceIte]
          obtain ⟨res2, s3, hsf2, hinv3⟩ := hsendFrom true s2 hinv2
          simp only [hsf2, Std.bind_ok, Std.uncurry_apply_pair]
          cases res2 with
          | Ended «end» =>
            try dsimp only
            cases held.is_made with
            | true =>
              simp only [↓reduceIte]
              exact ⟨s3, rfl, hinv3⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              obtain ⟨s4, hs4⟩ := hhand s3 hinv3
              obtain ⟨t1, ht1, hinv4⟩ := hcount s3 s4.origin «end» hinv3
              rw [hs4, Std.bind_ok, ht1, Std.bind_ok]
              exact ⟨{ s3 with table := t1 }, rfl, hinv4⟩
          | Waits | Ask | Blocked => try dsimp only; exact henter s3 hinv3
      | Blocked => try dsimp only; exact henter s1 hinv1
    | AfterOthers =>
      try dsimp only
      obtain ⟨s1, he1, hinv1⟩ := henter { self with queue := back { s with held } } hinv0
      obtain ⟨s2, hsw, hinv2⟩ := hsendWait s1 port hinv1
      rw [he1, Std.bind_ok, hsw]
      exact ⟨s2, rfl, hinv2⟩
    | Later =>
      try dsimp only
      obtain ⟨s1, he1, hinv1⟩ := henter { self with queue := back { s with held } } hinv0
      obtain ⟨s2, hmg, hinv2⟩ := hmayGo s1 port hinv1
      rw [he1, Std.bind_ok, hmg]
      exact ⟨s2, rfl, hinv2⟩

theorem leave_ok (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (held : memory.Held)
    (atOnce : Bool)
    (hgoHop : ∀ p a b, «from» = .Port p → held.hop = .Port a b →
      ∃ s1, router.Router.go_a_hop portRoom routeRoom slotRoom rule dev self «from» held.hop = ok s1)
    (hgo : ∀ s1, ∃ s2, router.Router.go portRoom routeRoom slotRoom rule dev s1 held atOnce = ok s2) :
    ∃ after, router.Router.leave portRoom routeRoom slotRoom rule dev self «from» held atOnce = ok after := by
  unfold router.Router.leave
  cases «from» with
  | Host =>
    try dsimp only
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    exact hgo self
  | Port p =>
    cases hhop : held.hop with
    | Host =>
      try dsimp only
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      exact hgo self
    | Port a b =>
      obtain ⟨s1, hs1⟩ := hgoHop p a b rfl hhop
      rw [hhop] at hs1
      try dsimp only
      simp only [Std.bind_ok, ↓reduceIte]
      rw [hs1, Std.bind_ok]
      exact hgo s1

theorem send_made_ok (self : router.Router Ports Routes Slots R) (atOnce : Bool)
    (hmut : ∃ s back, queue.Queue.at_hand_mut slotRoom self.queue = ok (s, back))
    (hjudge : ∀ q, ∃ f s1, router.Router.judge portRoom routeRoom slotRoom rule dev { self with queue := q } true =
      ok (f, s1))
    (hgo : ∀ s1 held, ∃ s2, router.Router.go portRoom routeRoom slotRoom rule dev s1 held atOnce = ok s2) :
    ∃ after, router.Router.send_made portRoom routeRoom slotRoom rule dev self atOnce = ok after := by
  unfold router.Router.send_made
  obtain ⟨s, back, hmut⟩ := hmut
  obtain ⟨f, s1, hjudge⟩ := hjudge (back { s with time := self.table.now })
  cases f with
  | Answer _ | Tell _ _ | Drop _ => exact ⟨s1, by simp [hmut, hjudge]⟩
  | Pass held =>
    obtain ⟨s2, hs2⟩ := hgo s1 held
    exact ⟨s2, by simp [hmut, hjudge, hs2]⟩

theorem pass_made_ok (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (octets : Slice U8)
    (atOnce : Bool)
    (hmut : ∃ slot back, queue.Queue.at_hand_mut slotRoom self.queue = ok (slot, back))
    (hfill : ∀ slot : memory.Slot MTU, ∃ slot1, memory.Slot.fill slot octets = ok slot1)
    (hsend : ∀ q, ∃ after, router.Router.send_made portRoom routeRoom slotRoom rule dev
      { self with queue := q } atOnce = ok after) :
    ∃ after, router.Router.pass_made portRoom routeRoom slotRoom rule dev self «from» octets atOnce = ok after := by
  unfold router.Router.pass_made
  obtain ⟨slot, back, hmut⟩ := hmut
  obtain ⟨slot1, hfill⟩ := hfill slot
  obtain ⟨after, hs⟩ := hsend (back { slot1 with origin := «from» })
  exact ⟨after, by simp [hmut, hfill, hs]⟩

private theorem array_index_range_to_ok {N : Usize} (a : Array U8 N) (len : Usize)
    (h : len.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len } = ok s ∧
      s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left h]

private theorem slice_index_mut_range_to_ok (s : Slice U8) (len : Usize) (h : len.val ≤ s.length) :
    ∃ sub back, core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice U8) s { «end» := len } = ok (sub, back) ∧
      sub.length = len.val ∧ ∀ sub' : Slice U8, (back sub').length = s.length := by
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h, ↓reduceIte]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp [Slice.length, List.slice, Nat.min_eq_left h]
  · intro sub'
    simp [Slice.length, List.length_setSlice!]

theorem judge_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (isMade : Bool) (hinv : Inv self)
    (hhand : ∀ s, Inv s → ∃ sl, queue.Queue.impl.at_hand slotRoom s.queue = ok sl)
    (hocts : ∀ sl : memory.Slot MTU, ∃ octs, memory.Slot.impl.octets sl = ok octs)
    (hread : ∀ octs : Slice U8, ∃ o, header.read octs = ok o)
    (hrec : ∀ s, Inv s → ∃ r s1, router.Router.ask_received portRoom routeRoom slotRoom rule dev s =
      ok (r, s1) ∧ Inv s1)
    (hfind : ∀ s1 orig seen, Inv s1 →
      ∃ r1, table.Table.find portRoom routeRoom s1.table orig isMade seen = ok r1)
    (hrout : ∀ s1 hop, Inv s1 → ∃ r2 s2 hop',
      router.Router.ask_routed portRoom routeRoom slotRoom rule dev s1 hop = ok (r2, s2, hop') ∧ Inv s2)
    (hsettle : ∀ s2 orig seen found hop, Inv s2 →
      ∃ fate, table.Table.settle portRoom routeRoom s2.table orig isMade seen found hop = ok fate) :
    ∃ fate after, router.Router.judge portRoom routeRoom slotRoom rule dev self isMade =
      ok (fate, after) ∧ Inv after := by
  unfold router.Router.judge
  obtain ⟨sl, hsl⟩ := hhand self hinv
  obtain ⟨r, s1, hrec1, hinv1⟩ := hrec self hinv
  cases r with
  | Err ref =>
    exact ⟨_, s1, by simp [hsl, hrec1, refused_ok]; rfl, hinv1⟩
  | Ok _ =>
    obtain ⟨sl1, hsl1⟩ := hhand s1 hinv1
    obtain ⟨octs1, hocts1⟩ := hocts sl1
    obtain ⟨o1, ho1⟩ := hread octs1
    cases o1 with
    | none => exact ⟨.Drop .Malformed, s1, by simp [hsl, hrec1, hsl1, hocts1, ho1], hinv1⟩
    | some seen1 =>
      obtain ⟨r1, hr1⟩ := hfind s1 sl.origin seen1 hinv1
      cases r1 with
      | Err fate => exact ⟨fate, s1, by simp [hsl, hrec1, hsl1, hocts1, ho1, hr1], hinv1⟩
      | Ok found =>
        obtain ⟨r2, s2, hop', hrout2, hinv2⟩ := hrout s1 found.hop hinv1
        cases r2 with
        | Err ref =>
          exact ⟨_, s2, by simp [hsl, hrec1, hsl1, hocts1, ho1, hr1, hrout2, refused_ok]; rfl, hinv2⟩
        | Ok _ =>
          obtain ⟨sl2, hsl2⟩ := hhand s2 hinv2
          obtain ⟨octs2, hocts2⟩ := hocts sl2
          obtain ⟨o2, ho2⟩ := hread octs2
          cases o2 with
          | none =>
            exact ⟨.Drop .Malformed, s2,
              by simp [hsl, hrec1, hsl1, hocts1, ho1, hr1, hrout2, hsl2, hocts2, ho2], hinv2⟩
          | some seen2 =>
            obtain ⟨fate, hfate⟩ := hsettle s2 sl.origin seen2 found hop' hinv2
            exact ⟨fate, s2,
              by simp [hsl, hrec1, hsl1, hocts1, ho1, hr1, hrout2, hsl2, hocts2, ho2, hfate], hinv2⟩

theorem go_a_hop_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hop : rules.Hop)
    (_hinv : Inv self)
    (hmut : ∃ s back octets oback,
      queue.Queue.at_hand_mut slotRoom self.queue = ok (s, back) ∧
      memory.Slot.octets_mut s = ok (octets, oback) ∧
      9 ≤ octets.length ∧
      ∀ octets' : Slice U8, octets'.length = octets.length →
        Inv { self with queue := back (oback octets') })
    (hlen4 : ∀ octets1 : Slice U8, 9 ≤ octets1.length →
      ∃ len, header.ipv4_header_len octets1 = ok len ∧ len.val ≤ octets1.length)
    (hopts : ∀ s1 : Slice U8,
      ∃ s2, table.Table.write_options portRoom routeRoom self.table s1 «from» hop = ok s2)
    (hseal : ∀ s1 : Slice U8, ∃ s2, cuts.seal s1 = ok s2) :
    ∃ after, router.Router.go_a_hop portRoom routeRoom slotRoom rule dev self «from» hop = ok after ∧
      Inv after := by
  unfold router.Router.go_a_hop
  obtain ⟨s, back, octets, oback, hqmut, homut, hlen9, hinvBack⟩ := hmut
  obtain ⟨b0, hb0, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octets 0#usize (by scalar_tac))
  obtain ⟨ver, hver, -⟩ := Library.ok_of_spec
    (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
  simp only [hqmut, homut, hb0, hver, Std.bind_ok, Std.uncurry_apply_pair]
  by_cases hne : (ver != 4#u8) = true
  · rw [ite_eq_left hne]
    obtain ⟨b7, hb7, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octets 7#usize (by scalar_tac))
    obtain ⟨octets1, hupd, hupdVal⟩ := Library.ok_of_spec
      (Slice.update_spec octets 7#usize (core.num.U8.saturating_sub b7 1#u8) (by scalar_tac))
    have ho1len : octets1.length = octets.length := by
      rw [Slice.length, hupdVal, Slice.set_val_eq, List.length_set]
    exact ⟨{ self with queue := back (oback octets1) },
      by simp [hb7, lift, hupd], hinvBack octets1 ho1len⟩
  · rw [ite_eq_right hne]
    obtain ⟨b8, hb8, -⟩ := Library.ok_of_spec (Slice.index_usize_spec octets 8#usize (by scalar_tac))
    obtain ⟨octets1, hupd, hupdVal⟩ := Library.ok_of_spec
      (Slice.update_spec octets 8#usize (core.num.U8.saturating_sub b8 1#u8) (by scalar_tac))
    have ho1len : octets1.length = octets.length := by
      rw [Slice.length, hupdVal, Slice.set_val_eq, List.length_set]
    obtain ⟨len, hlen, hlenLe⟩ := hlen4 octets1 (by omega)
    simp only [hb8, lift, hupd, hlen, Std.bind_ok]
    have hoct2 : ∃ octets2,
        (if len > 20#usize then do
          let (s1, idxBack) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice U8) octets1 { «end» := len }
          let s2 ← table.Table.write_options portRoom routeRoom self.table s1 «from» hop
          ok (idxBack s2)
        else ok octets1) = ok octets2 ∧ octets2.length = octets.length := by
      by_cases hgt : len > 20#usize
      · rw [ite_eq_left hgt]
        obtain ⟨s1, idxBack, hidx, _, hbackLen⟩ := slice_index_mut_range_to_ok octets1 len hlenLe
        obtain ⟨s2, hs2⟩ := hopts s1
        exact ⟨idxBack s2, by simp [hidx, hs2], by rw [hbackLen s2, ho1len]⟩
      · rw [ite_eq_right hgt]
        exact ⟨octets1, rfl, ho1len⟩
    obtain ⟨octets2, hoct2Eq, ho2len⟩ := hoct2
    rw [hoct2Eq, Std.bind_ok]
    obtain ⟨s1, idxBack, hidx, _, hbackLen⟩ := slice_index_mut_range_to_ok octets2 len (by omega)
    obtain ⟨s2, hs2⟩ := hseal s1
    exact ⟨{ self with queue := back (oback (idxBack s2)) },
      by simp [hidx, hs2], hinvBack (idxBack s2) (by rw [hbackLen s2, ho2len])⟩

theorem leave_and_tell_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin)
    (held : memory.Held) (better : message.Neighbor) (atOnce : Bool) (_hinv : Inv self)
    (hrep : ∃ told s1 out,
      router.Router.report portRoom routeRoom slotRoom rule dev self «from»
        (message.Report.Redirect better) message.NOTHING = ok (told, s1, out) ∧
      Inv s1 ∧ ∀ len, told = some len → len.val ≤ 1280)
    (hleave : ∀ s1, Inv s1 → ∃ s2,
      router.Router.leave portRoom routeRoom slotRoom rule dev s1 «from» held atOnce = ok s2 ∧ Inv s2)
    (hpm : ∀ s2 octets, Inv s2 → ∃ s3,
      router.Router.pass_made portRoom routeRoom slotRoom rule dev s2 «from» octets atOnce = ok s3 ∧ Inv s3) :
    ∃ after, router.Router.leave_and_tell portRoom routeRoom slotRoom rule dev self «from» held better atOnce =
      ok after ∧ Inv after := by
  unfold router.Router.leave_and_tell
  obtain ⟨told, s1, out, hrep1, hinv1, hlenBound⟩ := hrep
  obtain ⟨s2, hleave2, hinv2⟩ := hleave s1 hinv1
  cases told with
  | none => exact ⟨s2, by simp [hrep1, hleave2], hinv2⟩
  | some len =>
    obtain ⟨octets, hidx, _⟩ := array_index_range_to_ok out len (hlenBound len rfl)
    obtain ⟨s3, hpm3, hinv3⟩ := hpm s2 octets hinv2
    exact ⟨s3, by simp only [hrep1, hleave2, hidx, hpm3, Std.bind_ok, Std.uncurry_apply_pair], hinv3⟩

theorem pass_ok {Inv : router.Router Ports Routes Slots R → Prop}
    (self : router.Router Ports Routes Slots R) (atOnce : Bool) (_hinv : Inv self)
    (hhand : ∃ s, queue.Queue.impl.at_hand slotRoom self.queue = ok s)
    (hjudge : ∃ f s1, router.Router.judge portRoom routeRoom slotRoom rule dev self false = ok (f, s1) ∧ Inv s1)
    (hbet : ∀ s1 orig hop, Inv s1 →
      ∃ o, router.Router.better_hop portRoom routeRoom slotRoom rule dev s1 orig hop = ok o)
    (hleave : ∀ s1 orig held, Inv s1 →
      ∃ s2, router.Router.leave portRoom routeRoom slotRoom rule dev s1 orig held atOnce = ok s2 ∧ Inv s2)
    (hlt : ∀ s1 orig held better, Inv s1 →
      ∃ s2, router.Router.leave_and_tell portRoom routeRoom slotRoom rule dev s1 orig held better atOnce = ok s2 ∧ Inv s2)
    (hecho : ∀ s1 me id, Inv s1 →
      ∃ s2 back1 s3 back2 s4,
        queue.Queue.at_hand_mut slotRoom s1.queue = ok (s2, back1) ∧
        memory.Slot.octets_mut s2 = ok (s3, back2) ∧
        message.answer_echo s3 me id = ok s4 ∧
        Inv { s1 with table := { s1.table with identification := id }, queue := back1 (back2 s4) })
    (hsm : ∀ s2, Inv s2 →
      ∃ after, router.Router.send_made portRoom routeRoom slotRoom rule dev s2 atOnce = ok after ∧ Inv after)
    (hcount : ∀ s1 orig e, Inv s1 →
      ∃ t, table.Table.count portRoom routeRoom s1.table orig e = ok t ∧ Inv { s1 with table := t })
    (hrep : ∀ s1 orig rep, Inv s1 →
      ∃ o s2 out,
        router.Router.report portRoom routeRoom slotRoom rule dev s1 orig rep message.NOTHING =
          ok (o, s2, out) ∧ Inv s2 ∧ ∀ len, o = some len → len.val ≤ 1280)
    (hpm : ∀ s2 orig octets, Inv s2 →
      ∃ after, router.Router.pass_made portRoom routeRoom slotRoom rule dev s2 orig octets atOnce =
        ok after ∧ Inv after) :
    ∃ after, router.Router.pass portRoom routeRoom slotRoom rule dev self atOnce = ok after ∧ Inv after := by
  unfold router.Router.pass
  obtain ⟨s, hs⟩ := hhand
  obtain ⟨f, s1, hjudge1, hinv1⟩ := hjudge
  cases f with
  | Pass held =>
    obtain ⟨o, ho⟩ := hbet s1 s.origin held.hop hinv1
    cases o with
    | none =>
      obtain ⟨s2, hl2, hinv2⟩ := hleave s1 s.origin held hinv1
      exact ⟨s2, by simp [hs, hjudge1, ho, hl2], hinv2⟩
    | some better =>
      obtain ⟨s2, hlt2, hinv2⟩ := hlt s1 s.origin held better hinv1
      exact ⟨s2, by simp [hs, hjudge1, ho, hlt2], hinv2⟩
  | Answer me =>
    let id := core.num.U16.wrapping_add s1.table.identification 1#u16
    obtain ⟨s2, back1, s3, back2, s4, hqmut, homut, hech, hinv2⟩ := hecho s1 me id hinv1
    obtain ⟨after, hsm2, hinvA⟩ := hsm _ hinv2
    dsimp only [id] at hech
    simp only [hs, hjudge1, lift, hqmut, homut, hech, Std.bind_ok, Std.uncurry_apply_pair]
    exact ⟨after, hsm2, hinvA⟩
  | Tell «end» rep =>
    obtain ⟨t, hcnt, hinv1'⟩ := hcount s1 s.origin «end» hinv1
    obtain ⟨o, s2, out, hrep2, hinv2, hlenBound⟩ := hrep { s1 with table := t } s.origin rep hinv1'
    cases o with
    | none => exact ⟨s2, by simp [hs, hjudge1, hcnt, hrep2], hinv2⟩
    | some len =>
      obtain ⟨octets, hidx, _⟩ := array_index_range_to_ok out len (hlenBound len rfl)
      obtain ⟨after, hpm3, hinvA⟩ := hpm s2 s.origin octets hinv2
      exact ⟨after, by simp only [hs, hjudge1, hcnt, hrep2, hidx, hpm3, Std.bind_ok, Std.uncurry_apply_pair], hinvA⟩
  | Drop «end» =>
    obtain ⟨t, hcnt, hinv1'⟩ := hcount s1 s.origin «end» hinv1
    exact ⟨{ s1 with table := t }, by simp [hs, hjudge1, hcnt], hinv1'⟩

theorem fail_ok {Inv : router.Router Ports Routes Slots R → Prop}
    {Valid : router.Router Ports Routes Slots R → queue.Place → Prop}
    (self : router.Router Ports Routes Slots R) (place : queue.Place) (wasAsked : Bool)
    (hinv : Inv self) (hval : Valid self place)
    (hslot : ∃ slot, queue.Queue.slot slotRoom self.queue place.at = ok slot)
    (hocts : ∀ slot : memory.Slot MTU, ∃ s, memory.Slot.impl.octets slot = ok s)
    (hread : ∀ s : Slice U8, ∃ o, header.read s = ok o)
    (hrep : ∀ (slot : memory.Slot MTU) seen,
      ∃ told t1 out1,
        table.Table.report portRoom routeRoom self.table slot.origin seen
          message.Report.NoAnswer MTU message.NOTHING = ok (told, t1, out1) ∧
        Inv { self with table := t1 } ∧ Valid { self with table := t1 } place ∧
        ∀ len, told = some len → len.val ≤ 1280)
    (hdrop : ∀ s1, Inv s1 → Valid s1 place →
      ∃ next s2, router.Router.drop_for portRoom routeRoom slotRoom rule dev s1 place table.End.NoAnswer =
        ok (next, s2) ∧ Inv s2 ∧ ∀ p, next = some p → Valid s2 p)
    (hpm : ∀ s2 orig octets next, Inv s2 → (∀ p, next = some p → Valid s2 p) →
      ∃ s3, router.Router.pass_made portRoom routeRoom slotRoom rule dev s2 orig octets false = ok s3 ∧
        Inv s3 ∧ ∀ p, next = some p → Valid s3 p) :
    ∃ next after, router.Router.fail portRoom routeRoom slotRoom rule dev self place wasAsked =
      ok (next, after) ∧ Inv after ∧ ∀ p, next = some p → Valid after p := by
  unfold router.Router.fail
  obtain ⟨slot, hslot⟩ := hslot
  obtain ⟨octs, hocts⟩ := hocts slot
  obtain ⟨o, ho⟩ := hread octs
  rw [hslot, Std.bind_ok, hocts, Std.bind_ok, ho, Std.bind_ok]
  have hfinish : ∀ (t : table.Table Ports Routes) (out : Array U8 1280#usize) (told : Option Usize),
      Inv { self with table := t } → Valid { self with table := t } place →
      (∀ len, told = some len → len.val ≤ 1280) →
      ∃ (next : Option queue.Place) (after : router.Router Ports Routes Slots R),
        ((do
          let (next1, self1) ← router.Router.drop_for portRoom routeRoom slotRoom rule dev
            { self with table := t } place table.End.NoAnswer
          match told with
          | none => ok (next1, self1)
          | some len =>
            let s1 ← core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U8)) out { «end» := len }
            let self2 ← router.Router.pass_made portRoom routeRoom slotRoom rule dev
              self1 slot.origin s1 false
            ok (next1, self2)) : Result (Option queue.Place × router.Router Ports Routes Slots R)) =
          ok (next, after) ∧ Inv after ∧ ∀ p, next = some p → Valid after p := by
    intro t out told hinv1 hval1 hlenBound
    obtain ⟨next, s1, hdrop1, hinv2, hval2⟩ := hdrop { self with table := t } hinv1 hval1
    simp only [hdrop1, Std.bind_ok, Std.uncurry_apply_pair]
    cases told with
    | none => exact ⟨next, s1, rfl, hinv2, hval2⟩
    | some len =>
      try dsimp only
      obtain ⟨s1', hidx, _⟩ := array_index_range_to_ok out len (hlenBound len rfl)
      obtain ⟨s2, hpm2, hinv3, hval3⟩ := hpm s1 slot.origin s1' next hinv2 hval2
      exact ⟨next, s2, by simp only [hidx, hpm2, Std.bind_ok], hinv3, hval3⟩
  cases o with
  | none =>
    simp only [Std.bind_ok, Std.uncurry_apply_pair]
    exact hfinish self.table message.NOTHING none hinv hval (fun _ h => by cases h)
  | some seen =>
    try dsimp only
    split
    · obtain ⟨told1, t1, out1, hr, hinv1, hval1, hlen1⟩ := hrep slot seen
      simp only [hr, Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish t1 out1 told1 hinv1 hval1 hlen1
    · simp only [Std.bind_ok, Std.uncurry_apply_pair]
      exact hfinish self.table message.NOTHING none hinv hval (fun _ h => by cases h)

end Pass

end RouterProofs.Effect.Router
