import StackProofs.Acceptance.LinkRules
import StackProofs.Acceptance.Wire

/-! # An IPv6 hop that Link counts as solicited was asked for in a frame that Link made

Link's rules count a Neighbor Solicitation (`sent`) in the step that makes its frame, or in the step in which the device
refuses it for good. The stack never tells Link of such a refusal, so each neighbor with a count has a frame among those Link
made (`solicited_made`), and that frame asks for it (`SolicitationFor.asksFor`). The rules let a solicitation have extension
headers; the code writes none (`PlainSolicits`). -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackAccept

open _root_.Link.Nd (Ip6 IpFields ip6At)
open _root_.Link.Calls (Config NdState State Ev Accepts EvictClaim slla tlla)
open _root_.Link.Nd.Host (nsLearn naUpdate raLearn redirectLearn)

/-- The octets are those of an Ethernet frame with a Neighbor Solicitation (RFC 4861 4.3) for `hop`, right after the IPv6
header. -/
def SolicitationFor (wire hop : _root_.Link.Bytes) : Prop :=
  (wire.drop 12).take 2 = [0x86, 0xDD] ∧ (wire.drop 20).take 1 = [58] ∧ (wire.drop 54).take 1 = [135] ∧
    (wire.drop 62).take 16 = hop

/-- No solicitation on the record has an extension header. -/
def PlainSolicits (log : List LinkEvent) : Prop :=
  ∀ t target act opts ip icmp r w, .rule (.ns t target act opts ip icmp r w) ∈ log →
    ip.extensionHeaders = [] ∧ ip.securityOverhead = 0

/-- A chain that adds no octet is the message alone. -/
private theorem chain_plain {layer : _root_.Link.Nd.Ipv6Layer} {packet icmp payload : _root_.Link.Bytes} {kind : Nat}
    {route : Option Ip6} (chain : _root_.Link.Nd.ExtensionChain layer packet icmp true true kind payload [] 0 route) :
    kind = 58 ∧ payload = icmp := by
  generalize none_ : ([] : _root_.Link.Bytes) = headers at chain
  generalize zero : 0 = extra at chain
  have long {h rest : _root_.Link.Bytes} (none_ : [] = h ++ rest) (some_ : 0 < h.length) : False := by
    rw [(List.append_eq_nil_iff.mp none_.symm).1] at some_; cases some_
  cases chain with
  | upper => exact ⟨rfl, rfl⟩
  | options _ _ _ _ _ _ _ _ _ size => exact (long none_ (by omega)).elim
  | routing _ _ _ _ _ _ _ size => exact (long none_ (by omega)).elim
  | authentication _ _ _ _ _ _ _ least => exact (long none_ (by omega)).elim
  | esp _ _ _ _ _ _ _ _ _ size => omega

private theorem octet_at {wire : _root_.Link.Bytes} {i k : Nat} (is : _root_.Link.byteAt wire i = k) (some_ : i < wire.length)
    (small : k < 256) : (wire.drop i).take 1 = [UInt8.ofNat k] := by
  subst is
  simp [_root_.Link.byteAt, List.take_one, List.getElem?_eq_getElem some_]

private theorem target_at {icmp : _root_.Link.Bytes} {target : Ip6} (is : ip6At icmp 8 = target) (long : 24 ≤ icmp.length) :
    (icmp.drop 8).take 16 = target.toList := by
  subst is
  refine List.ext_getElem (by simp; omega) fun i inside _ => ?_
  have : i < 16 := by simp at inside; omega
  simp [ip6At, List.getElem?_eq_getElem (show 8 + i < icmp.length by omega)]

/-- The frame of a plain solicitation has the neighbor after 14 octets of Ethernet header, 40 of IPv6 header and 8 of ICMP. -/
theorem solicitation_octets {mtu : Nat} {s : _root_.Link.Nd.Sender} {target : Ip6} {opts : List _root_.Link.Nd.RawOption}
    {ip : IpFields} {icmp wire : _root_.Link.Bytes} {r : _root_.Link.Eth.Request}
    (encodes : _root_.Link.Nd.EncodesInEthernetUpTo mtu s .none (.ns target) opts ip icmp r wire)
    (plain : ip.extensionHeaders = [] ∧ ip.securityOverhead = 0) : SolicitationFor wire target.toList := by
  obtain ⟨⟨-, -, -, long, type, -, body, -⟩, -, ⟨-, untagged, -⟩, ⟨-, -, -, -, -, pad, -, rfl⟩, packet, is,
    ⟨header, payload, _, rfl, size, -, -, -, -, -, chain, -⟩, -⟩ := encodes
  rw [plain.1, plain.2] at chain
  obtain ⟨next, rfl⟩ := chain_plain chain
  have long : 24 ≤ payload.length := long
  have ends : (r.dst.toList ++ r.src.toList).length = 12 := by simp
  have header14 : _root_.Link.Eth.header r = (r.dst.toList ++ r.src.toList) ++ [0x86, 0xDD] := by
    unfold _root_.Link.Eth.header; rw [untagged, is, List.append_nil]
    exact congrArg _ (show _root_.Link.u16 _root_.Link.Eth.etherTypeIPv6 = [0x86, 0xDD] by decide)
  rw [header14, is]
  generalize r.dst.toList ++ r.src.toList = ends_ at ends
  have next := octet_at next (by omega) (by decide)
  have type : payload.take 1 = [135] := octet_at (k := 135) type (by omega) (by decide)
  have named := target_at (target := target) (by injection body) long
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [_root_.Link.Eth.Client.data, List.drop_append, List.take_append, ends, size,
      show 1 - payload.length = 0 by omega,
      show 16 - (payload.length - 8) = 0 by omega, next, type, named]

section Count

variable {n n' : NdState} {c : Config} {a : Ip6}

/-- From `n` to `n'` no neighbor gets a count of solicitations, and none a lookup that failed. -/
structure NoNewLookup (n n' : NdState) : Prop where
  count {a : Ip6} : n'.sent a ≠ 0 → n.sent a ≠ 0
  cools {a : Ip6} {til : Nat} : n'.failedUntil a = some til → n.failedUntil a = some til

theorem NoNewLookup.of_same (sent : n'.sent = n.sent) (failed : n'.failedUntil = n.failedUntil) : NoNewLookup n n' :=
  ⟨fun is => sent ▸ is, fun is => failed ▸ is⟩

theorem NoNewLookup.tell {cap d} (quiet : NoNewLookup n n') : NoNewLookup n (n'.tell cap d) := by
  unfold NdState.tell; split <;> exact ⟨quiet.count, quiet.cools⟩

/-- An entry that changes counts from none. -/
theorem NoNewLookup.of_entry {t b e confirmed} : NoNewLookup n (n.setEntry t b e confirmed) :=
  ⟨fun is => by unfold NdState.setEntry at is; grind, id⟩

private theorem quiet_seen {t b e confirmed} : NoNewLookup n (n.setObservedEntry t b e confirmed) :=
  ⟨(NoNewLookup.of_entry (t := t) (confirmed := confirmed)).count, fun is => by unfold NdState.setObservedEntry at is; grind⟩

private theorem quiet_observe {t b e declined} : NoNewLookup n (n.observe t b e declined) := by
  cases declined
  · exact quiet_seen
  · exact .of_same rfl rfl

private theorem quiet_changed {cap d m} (changed : m.RoutersChanged cap d n') (quiet : NoNewLookup n m) : NoNewLookup n n' := by
  obtain ⟨-, rfl⟩ := changed; split <;> [exact quiet; exact quiet.tell]

private theorem quiet_ends {b v} (ends_ : n.Ends c b v n') : NoNewLookup n n' := by
  obtain ⟨_, _, -, rfl⟩ := ends_
  exact ⟨id, fun is => by dsimp only at is; split at is <;> [cases is; exact is]⟩

/-- A message of Neighbor Discovery that the host acts on. -/
theorem NoNewLookup.of_accepts {t ip icmp body os declined selected}
    (accepts : Accepts c n t ip icmp body os n' declined selected) : NoNewLookup n n' := by
  unfold Accepts at accepts
  cases body with
  | ns target =>
    have quiet := quiet_observe (n := n) (t := t) (b := ip.src) (e := nsLearn ip.src (slla os) (n.cache ip.src))
      (declined := declined)
    dsimp only [NdState.WithObservation] at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact quiet_ends accepts
      | (have ended := quiet_ends accepts; exact ⟨ended.count, ended.cools⟩)
      | (subst accepts; exact .of_same rfl rfl)
      | (obtain ⟨-, rfl⟩ := accepts; exact ⟨quiet.count, quiet.cools⟩)
  | na router solicited override target =>
    have quiet := quiet_seen (n := n) (t := t) (b := target) (e := (naUpdate router solicited override (tlla os) (n.cache target)).1)
      (confirmed := solicited && (naUpdate router solicited override (tlla os) (n.cache target)).1.any (·.reach == .reachable))
    dsimp only at accepts
    repeat' split at accepts
    all_goals first
      | exact accepts.elim
      | exact quiet_ends accepts
      | (subst accepts; first | exact .of_same rfl rfl | exact ⟨quiet.count, quiet.cools⟩)
      | exact quiet_changed accepts ⟨quiet.count, quiet.cools⟩
  | ra =>
    have quiet := quiet_observe (n := n) (t := t) (b := ip.src) (e := raLearn (slla os) (n.cache ip.src)) (declined := declined)
    obtain ⟨_, _, -, -, -, ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := accepts <;>
      split <;> first | exact .tell ⟨quiet.count, quiet.cools⟩ | exact ⟨quiet.count, quiet.cools⟩
  | redirect target destination =>
    obtain ⟨-, rfl⟩ := accepts
    have quiet := quiet_observe (n := n) (t := t) (b := target) (e := redirectLearn target destination (tlla os) (n.cache target))
      (declined := declined)
    exact ⟨quiet.count, quiet.cools⟩
  | rs =>
    dsimp only at accepts
    split at accepts
    · exact accepts.elim
    · subst accepts; exact .of_same rfl rfl

private theorem nud_count {t b ev router} (counted : (n.afterNud c t b ev router).sent a ≠ 0) : n.sent a ≠ 0 := by
  have applied {cap hold} (counted : (n.applyNud cap hold t b ev).sent a ≠ 0) : n.sent a ≠ 0 := by
    unfold NdState.applyNud at counted
    dsimp only at counted
    split at counted
    · exact counted
    · cases ev <;> split at counted <;> exact (NoNewLookup.of_entry (t := t) (confirmed := false)).count counted
  have passed : (n.passedNud c t b ev).sent = (n.applyNud c.resolutionOwedUp c.unreachableMs t b ev).sent := by
    unfold NdState.passedNud; dsimp only; split <;> rfl
  unfold NdState.afterNud at counted
  dsimp only at counted
  split at counted
  · exact applied (passed ▸ (NoNewLookup.tell (.of_same rfl rfl)).count counted)
  · exact applied (passed ▸ counted)

/-- Only a solicitation that went, the timer of a neighbor and a refusal of the device give a neighbor a count or a failure. -/
theorem NoNewLookup.of_step {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    (ns : ∀ t a act opts ip icmp r w, e ≠ .ns t a act opts ip icmp r w) (nud : ∀ t a ev router, e ≠ .nud t a ev router)
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) : NoNewLookup q.nd q'.nd := by
  have entry t b e : NoNewLookup q.nd (q.nd.setEntry t b e false) := .of_entry
  cases e with
  | ns => exact absurd rfl (ns _ _ _ _ _ _ _ _)
  | nud => exact absurd rfl (nud _ _ _ _)
  | deviceRefusedOwn => exact absurd rfl (told _ _)
  | nd b f t ip icmp out disables declined router =>
    obtain ⟨-, -, -, -, -, _, -, step⟩ := step
    cases out with
    | accept => obtain ⟨_, accepts, -, rfl⟩ := step; exact ⟨(of_accepts accepts).count, (of_accepts accepts).cools⟩
    | _ => refine .of_same ?_ ?_ <;> grind [State.at]
  | dadEnd => obtain ⟨-, _, -, -, _, _, ends_, -, rfl⟩ := step; exact ⟨(quiet_ends ends_).count, (quiet_ends ends_).cools⟩
  | nsEnds t target =>
    obtain ⟨-, -, -, -, -, -, _, -, _, -, ⟨-, -, rfl⟩ | ⟨-, rfl⟩⟩ := step <;>
      exact ⟨(entry t target none).count, id⟩
  | resolve t a =>
    obtain ⟨-, -, -, -, -, -, -, -, -, _, -, rfl⟩ := step
    exact ⟨(entry t a _).count, id⟩
  | send6 t f hop =>
    obtain ⟨-, -, -, -, -, -, -, -, _, -, step⟩ := step
    dsimp only at step
    split at step
    · subst step; split <;> exact .of_same rfl rfl
    · obtain ⟨en, _, -, -, -, -, rfl⟩ := step
      split <;> exact ⟨(entry t hop _).count, id⟩
  | collect t a =>
    obtain ⟨-, -, _, _, -, -, -, rfl⟩ := step
    exact ⟨(entry t a none).count, id⟩
  | evict t claim a =>
    obtain ⟨-, -, -, -, _, -, step⟩ := step
    have freed {til b} (is : (if b = a then none else q.nd.failedUntil b) = some til) : q.nd.failedUntil b = some til := by grind
    cases claim <;> dsimp only [EvictClaim.Removes] at step
    case' peer | send => rcases step with step | step
    case' router => rcases step with step | step | step
    all_goals first
      | (obtain ⟨-, -, rfl⟩ := step; exact ⟨id, freed⟩)
      | (obtain ⟨_, -, -, rfl⟩ := step; exact ⟨(entry t a none).count, id⟩)
      | (obtain ⟨_, -, -, -, rfl⟩ := step; exact ⟨(entry t a none).count, id⟩)
      | (obtain ⟨_, -, -, -, -, rfl⟩ := step; exact ⟨(entry t a none).count, id⟩)
  | confirm t cf =>
    obtain ⟨-, _, -, ⟨a, -, rfl⟩ | ⟨-, rfl⟩⟩ := step
    · have seen e : NoNewLookup q.nd (q.nd.setObservedEntry t a e false) := quiet_seen
      exact ⟨(seen _).count, (seen none).cools⟩
    · exact .of_same rfl rfl
  | collectRouter =>
    obtain ⟨-, -, _, -, _, changed, rfl⟩ := step
    have quiet := quiet_changed changed (.of_same (n := q.nd) rfl rfl)
    exact ⟨quiet.count, quiet.cools⟩
  | routerExpires =>
    obtain ⟨-, _, -, -, _, -, _, changed, rfl⟩ := step
    have quiet := quiet_changed changed (.of_same (n := q.nd) rfl rfl)
    exact ⟨quiet.count, quiet.cools⟩
  | request => obtain ⟨-, _, -, ⟨-, -, -, rfl⟩ | ⟨-, -, _, -, -, rfl⟩⟩ := step <;> exact .of_same rfl rfl
  | up =>
    obtain ⟨_, _, -, step⟩ := step
    split at step
    · obtain ⟨-, rfl⟩ := step
      dsimp only
      split <;> [exact .of_same rfl rfl; exact .tell (.of_same rfl rfl)]
    · obtain ⟨-, rfl⟩ := step; exact .of_same rfl rfl
  | _ =>
    refine .of_same ?_ ?_ <;>
      (dsimp only [_root_.Link.Calls.Step, State.at] at step; grind [NdState.setTest, NdState.withDeferral])

/-- What gives a neighbor a count: it had one, or the event is a solicitation for it. -/
theorem step_solicited {q q' : State} {e : Ev} (step : _root_.Link.Calls.Step c q e q')
    (told : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped) (counted : q'.nd.sent a ≠ 0) :
    q.nd.sent a ≠ 0 ∨ c.bareIp = false ∧ ∃ t act opts ip icmp r w, e = .ns t a act opts ip icmp r w ∧
      _root_.Link.Nd.EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns a) opts ip icmp r w := by
  cases e with
  | ns t target act opts ip icmp r w =>
    obtain ⟨-, ether, -, -, -, -, encodes, _, -, rfl⟩ := step
    by_cases is : a = target
    · subst is; exact .inr ⟨ether, _, _, _, _, _, _, _, rfl, encodes⟩
    · left; simpa [is] using counted
  | nud => obtain ⟨-, -, -, _, -, -, rfl⟩ := step; exact .inl (nud_count counted)
  | _ => exact .inl ((NoNewLookup.of_step step nofun nofun told).count counted)

end Count

/-- **A neighbor that Link counts as solicited** has a frame that asks for it among those Link made. -/
theorem solicited_made {c : Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x)
    (told : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log) (plain : PlainSolicits log) {a : Ip6}
    (counted : x.state.nd.sent a ≠ 0) :
    c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown log ∧ SolicitationFor wire a.toList := by
  induction runs with
  | nil first => cases first; exact absurd rfl counted
  | @snoc log q q' e _ step ih =>
    have before (counted : q.state.nd.sent a ≠ 0) :
        c.bareIp = false ∧ ∃ wire, .frame wire ∈ (linkForm c).madeDown (log ++ [e]) ∧ SolicitationFor wire a.toList := by
      obtain ⟨ether, wire, made, asks⟩ := ih (fun why dropped mem => told why dropped (List.mem_append_left _ mem))
        (fun _ _ _ _ _ _ _ _ mem => plain _ _ _ _ _ _ _ _ (List.mem_append_left _ mem)) counted
      exact ⟨ether, wire, by unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; exact List.mem_append_left _ made, asks⟩
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      rcases step_solicited step (fun why dropped is => told why dropped (by simp [is])) counted with
        old | ⟨ether, _, _, _, _, _, _, wire, rfl, encodes⟩
      · exact before old
      · refine ⟨ether, wire, ?_, solicitation_octets encodes (plain _ _ _ _ _ _ _ _ (List.mem_append_right _ (.head _)))⟩
        unfold Machines.Rfc.madeDown
        rw [List.flatMap_append]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_singleton.mpr rfl, .head _⟩)
    | address4 | address6 =>
      obtain ⟨state, step, rfl⟩ := step
      exact (step_solicited step nofun counted).elim before fun ⟨_, _, _, _, _, _, _, _, no, _⟩ => nomatch no
    | broadcasts | station | neighbour => cases step; exact before counted
    | dropped => obtain ⟨-, rfl⟩ := step; exact before counted

/-- The frame with these octets asks for the hop, as the whole-stack statement reads a frame. -/
theorem SolicitationFor.asksFor {frame : List U8} {hop : List UInt8}
    (asks : SolicitationFor (frame.map _root_.Link.ofWire) hop) : AsksFor .Ethernet frame hop := by
  obtain ⟨type, next, message, target⟩ := asks
  have one {at_ : Nat} {a : UInt8} (is : ((frame.map _root_.Link.ofWire).drop at_).take 1 = [a]) :
      octet frame at_ = a.toNat := by
    rw [← List.map_drop, ← List.map_take] at is
    have first := congrArg (·[0]?) is
    simp [List.getElem?_drop] at first
    obtain ⟨x, atX, rfl⟩ := first
    simp [octet, atX, _root_.Link.ofWire]
  have two : word frame 12 = 0x86DD := by
    rw [← List.map_drop, ← List.map_take] at type
    have first := congrArg (·[0]?) type
    have second := congrArg (·[1]?) type
    simp [List.getElem?_drop] at first second
    obtain ⟨x, atX, isX⟩ := first
    obtain ⟨y, atY, isY⟩ := second
    have x' := congrArg UInt8.toNat isX
    have y' := congrArg UInt8.toNat isY
    simp [_root_.Link.ofWire] at x' y'
    simp [word, octet, atX, atY, x', y']
  refine ⟨rfl, .inr ⟨two, one next, one message, ?_⟩⟩
  rw [← target, ← List.map_drop, ← List.map_take]
  rfl

end StackAccept
