import LinkLayer.Record.Clause.Calls
import LinkLayer.Top.Form.Agree

/-! # Whose address an ARP reply names

An owed ARP reply names an address the interface holds: a request is answered only for one, and a
withdrawn address takes its replies with it. So every ARP reply of a run names an address that was
held at its start or installed since (`linkConfigRuns_replies`). -/

open Aeneas Aeneas.Std Result
open LinkDriven
open _root_.Link.Eth

set_option autoImplicit false

namespace LinkLayerForm

/-- Every reply owed names an address the interface holds. -/
def RepliesHeld (q : _root_.Link.Calls.State) : Prop :=
  ∀ o ∈ q.arp.owed, ∃ x ∈ q.addrs4, x.2 = o.reply.packet.spa

/-- RFC 826's reply comes from the address asked for, one of the station's, at its hardware address. -/
private theorem receive_reply {st : _root_.Link.Arp.Station} {chk : _root_.Link.Arp.OptionalChecks}
    {tbl tbl' : _root_.Link.Arp.Table} {p : _root_.Link.Arp.Packet} {r : _root_.Link.Arp.Reply}
    (made : _root_.Link.Arp.receive st chk tbl p = (tbl', some r)) :
    (p.pro, r.packet.spa) ∈ st.addrs ∧ r.packet.sha = st.hw := by
  unfold _root_.Link.Arp.receive at made
  grind

private theorem station_owed {c : _root_.Link.Station.Config} {s s' : _root_.Link.Station.State}
    {e : _root_.Link.Station.Ev} (step : _root_.Link.Station.Step c s e s') :
    ∀ o ∈ s'.owed, o ∈ s.owed ∨ ∃ x ∈ c.st.addrs, x.2 = o.reply.packet.spa := by
  intro o mem
  cases e with
  | arp b f t chk p =>
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := step
    rcases List.mem_append.mp mem with old | new
    · exact .inl old
    · cases made : _root_.Link.Arp.receive c.st chk s.tbl p with
      | mk after reply =>
        cases reply with
        | none => simp [made] at new
        | some r =>
          simp only [made, Option.map_some, Option.toList_some, List.mem_singleton] at new
          subst new
          exact .inr ⟨_, (receive_reply made).1, rfl⟩
  | reply r w =>
    obtain ⟨_, _, was, _, rfl⟩ := step
    exact .inl (was ▸ List.mem_cons_of_mem _ mem)
  | bad | ip | arpBad | arpIgnored | request | send | flush | forget | taken =>
    simp only [_root_.Link.Station.Step] at step
    grind

/-- Every other event keeps the replies owed and the addresses. -/
private theorem other_keeps {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (station : ∀ e', e ≠ .station e') (address : ∀ rq, e ≠ .address4 rq)
    (own : ∀ f d, e ≠ .deviceRefusedOwn f d) (step : _root_.Link.Calls.Step c q e q') :
    q'.arp.owed = q.arp.owed ∧ q'.addrs4 = q.addrs4 := by
  cases e with
  | station e => exact absurd rfl (station e)
  | address4 rq => exact absurd rfl (address rq)
  | deviceRefusedOwn f d => exact absurd rfl (own f d)
  | ipv6DisabledDrop => rw [(LinkStep.ipv6DisabledDrop_iff.mp step).next]; exact ⟨rfl, rfl⟩
  | tick => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | deferred => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | arpResolutionFailed => rw [(LinkStep.arpResolutionFailed_iff.mp step).next]; exact ⟨rfl, rfl⟩
  | nd _ _ _ _ _ out _ declined =>
    obtain ⟨_, step⟩ := LinkStep.nd_iff.mp step
    have next := step.outcome
    cases out with
    | discard => rw [step.discard_next]; exact ⟨rfl, rfl⟩
    | routerRedirect => cases next
    | accept => obtain ⟨_, _, _, rfl⟩ := next; exact ⟨rfl, rfl⟩
  | na => obtain ⟨_, _, _, step⟩ := LinkStep.na_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | dropUnresolvedNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.dropUnresolvedNa_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | expireUnresolvedAnycastNa =>
    obtain ⟨_, _, _, step⟩ := LinkStep.expireUnresolvedAnycastNa_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | retargetNa => obtain ⟨_, _, step⟩ := LinkStep.retargetNa_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | ns => obtain ⟨_, step⟩ := LinkStep.ns_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | nsUnsendable => obtain ⟨_, step⟩ := LinkStep.nsUnsendable_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | nsEnds => obtain ⟨_, _, step⟩ := LinkStep.nsEnds_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | dadNs => obtain ⟨_, _, step⟩ := LinkStep.dadNs_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | dadEnd => obtain ⟨_, _, _, step⟩ := LinkStep.dadEnd_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | rs => obtain ⟨_, step⟩ := LinkStep.rs_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | nud => obtain ⟨_, step⟩ := LinkStep.nud_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | resolve => obtain ⟨_, step⟩ := LinkStep.resolve_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | send6 _ _ hop =>
    obtain ⟨_, step⟩ := LinkStep.send6_iff.mp step
    have next := step.next
    dsimp only at next
    by_cases group : _root_.Link.Nd.isMulticast hop = true
    · rw [ite_eq_left group] at next; rw [next]; split <;> exact ⟨rfl, rfl⟩
    · rw [ite_eq_right group] at next
      obtain ⟨_, _, _, _, _, _, rfl⟩ := next
      split <;> exact ⟨rfl, rfl⟩
  | collect => obtain ⟨_, _, step⟩ := LinkStep.collect_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | evict _ claim =>
    obtain ⟨_, _, _, _, _, _, removes⟩ := step
    cases claim
    case peer => rcases removes with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
    case send => rcases removes with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
    case router => rcases removes with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  | collectDest => subst step; exact ⟨rfl, rfl⟩
  | collectRouter =>
    obtain ⟨_, step⟩ := LinkStep.collectRouter_iff.mp step
    obtain ⟨_, _, rfl⟩ := step.next_eq; exact ⟨rfl, rfl⟩
  | routerExpires =>
    obtain ⟨_, _, step⟩ := LinkStep.routerExpires_iff.mp step
    obtain ⟨_, _, rfl⟩ := step.next_eq; exact ⟨rfl, rfl⟩
  | age => obtain ⟨_, step⟩ := LinkStep.age_iff.mp step; rw [step.next]; exact ⟨rfl, rfl⟩
  | request =>
    obtain ⟨_, _, _, step⟩ := step
    rcases step with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨rfl, rfl⟩
  | confirm =>
    obtain ⟨_, _, _, step⟩ := step
    rcases step with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
  | queryReport | queryParameters | sendRefused => obtain ⟨_, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | deviceRefusedSend => subst step; exact ⟨rfl, rfl⟩
  | up => obtain ⟨_, _, rfl⟩ := _root_.Link.Calls.step_up_frame step; exact ⟨rfl, rfl⟩
  | bareIpIn | bareIpOut => obtain ⟨_, rfl, _⟩ := step; exact ⟨rfl, rfl⟩

/-- One event keeps the replies' addresses held, and adds only the address it installs. -/
theorem step_repliesHeld {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {e : _root_.Link.Calls.Ev} (held : RepliesHeld q) (step : _root_.Link.Calls.Step c q e q') :
    RepliesHeld q' ∧ ∀ x ∈ q'.addrs4, x ∈ q.addrs4 ∨ e = .address4 (.install x.2) := by
  have onStation {e' : _root_.Link.Station.Ev} {arp' : _root_.Link.Station.State}
      (st : _root_.Link.Station.Step (q.station c) q.arp e' arp') : RepliesHeld { q with arp := arp' } :=
    fun o mem => (station_owed st o mem).elim (held o) id
  cases e
  case station e' =>
    obtain ⟨_, _, st, _, rfl, _⟩ := step
    exact ⟨onStation st, fun _ mem => .inl mem⟩
  case address4 rq =>
    cases rq with
    | install a =>
      subst step
      split
      · refine ⟨fun o mem => ?_, fun x mem => ?_⟩
        · obtain ⟨x, there, same⟩ := held o mem
          exact ⟨x, List.mem_append_left _ there, same⟩
        · rcases List.mem_append.mp mem with old | new
          · exact .inl old
          · rw [List.mem_singleton.mp new]; exact .inr rfl
      · exact ⟨held, fun _ mem => .inl mem⟩
    | withdraw a =>
      subst step
      refine ⟨fun o mem => ?_, fun x mem => .inl (List.mem_filter.mp mem).1⟩
      obtain ⟨old, other⟩ := List.mem_filter.mp mem
      obtain ⟨x, there, same⟩ := held o old
      refine ⟨x, List.mem_filter.mpr ⟨there, ?_⟩, same⟩
      rw [← same] at other
      simp only [bne_iff_ne, ne_eq] at other ⊢
      exact fun is => other (by rw [is])
  case deviceRefusedOwn f d =>
    cases d
    case reply | request =>
      obtain ⟨_, _, st, _, rfl, _⟩ := step
      exact ⟨onStation st, fun _ mem => .inl mem⟩
    all_goals
      have same : q'.arp.owed = q.arp.owed ∧ q'.addrs4 = q.addrs4 := by
        simp only [_root_.Link.Calls.Step, _root_.Link.Calls.StepOwn, _root_.Link.Calls.State.at] at step
        aesop
      exact ⟨by unfold RepliesHeld; rw [same.1, same.2]; exact held, fun _ mem => .inl (same.2 ▸ mem)⟩
  all_goals
    obtain ⟨owed, addrs⟩ := other_keeps (by simp) (by simp) (by simp) step
    exact ⟨by unfold RepliesHeld; rw [owed, addrs]; exact held, fun _ mem => .inl (addrs ▸ mem)⟩

/-! ## The octets of a frame -/

private theorem typed_octets {r : _root_.Link.Eth.Request} {et : Nat} {data pad w : _root_.Link.Bytes}
    (untagged : r.tag = none) (body : r.body = .typed et data) (made : w = header r ++ r.body.data ++ pad) :
    w = (r.dst.toList ++ r.src.toList) ++ (_root_.Link.u16 et ++ (data ++ pad)) := by
  rw [made, header, untagged, body]
  simp [Client.lengthType, Client.data]

private theorem typed_kind {r : _root_.Link.Eth.Request} {et : Nat} {data pad w : _root_.Link.Bytes}
    (untagged : r.tag = none) (body : r.body = .typed et data) (made : w = header r ++ r.body.data ++ pad) :
    (w.drop 12).take 2 = _root_.Link.u16 et := by
  rw [typed_octets untagged body made, List.drop_left' (by simp)]
  exact List.take_left' rfl

/-- An ARP packet's operation and sender address, where its frame has them. -/
private theorem arp_octets {r : _root_.Link.Eth.Request} {p : _root_.Link.Arp.Packet} {pad w : _root_.Link.Bytes}
    (untagged : r.tag = none) (body : r.body = .typed etherTypeArp (_root_.Link.Arp.bytes p))
    (made : w = header r ++ r.body.data ++ pad) (sha : p.sha.length = 6) :
    (w.drop 20).take 2 = _root_.Link.u16 p.op ∧ (w.drop 28).take p.spa.length = p.spa := by
  have whole := typed_octets untagged body made
  have op : w = (r.dst.toList ++ r.src.toList ++ _root_.Link.u16 etherTypeArp ++ _root_.Link.u16 p.hrd ++
      _root_.Link.u16 p.pro ++ [UInt8.ofNat p.sha.length, UInt8.ofNat p.spa.length]) ++
      (_root_.Link.u16 p.op ++ (p.sha ++ p.spa ++ p.tha ++ p.tpa ++ pad)) := by
    rw [whole]; simp only [_root_.Link.Arp.bytes, List.append_assoc]
  have spa : w = (r.dst.toList ++ r.src.toList ++ _root_.Link.u16 etherTypeArp ++ _root_.Link.u16 p.hrd ++
      _root_.Link.u16 p.pro ++ [UInt8.ofNat p.sha.length, UInt8.ofNat p.spa.length] ++ _root_.Link.u16 p.op ++ p.sha) ++
      (p.spa ++ (p.tha ++ p.tpa ++ pad)) := by
    rw [whole]; simp only [_root_.Link.Arp.bytes, List.append_assoc]
  exact ⟨by rw [op, List.drop_left' (by simp [_root_.Link.u16])]; exact List.take_left' rfl,
    by rw [spa, List.drop_left' (by simp [_root_.Link.u16, sha]), List.take_left' rfl]⟩

/-- An ARP reply handed down on Ethernet names an address the interface holds. -/
theorem down_reply {c c₀ : _root_.Link.Calls.Config} (ether : c.bareIp = false)
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} (held : RepliesHeld q)
    (step : _root_.Link.Calls.Step c q e q') {w : _root_.Link.Bytes}
    (down : .frame w ∈ (_root_.Link.Calls.rfc c₀).down e) (kind : (w.drop 12).take 2 = [8, 6])
    (reply : (w.drop 20).take 2 = [0, 2]) : ∃ x ∈ q.addrs4, (w.drop 28).take x.2.length = x.2 := by
  have notNd {s : _root_.Link.Nd.Sender} {cause body opts ip icmp} {r : _root_.Link.Eth.Request} {layer} {mtu : Nat}
      (sent : _root_.Link.Nd.EncodesInEthernetUpTo mtu s cause body opts ip icmp r w layer) : False := by
    obtain ⟨_, _, ⟨⟨_, typed⟩, untagged, _⟩, ⟨_, _, _, _, _, _, _, made⟩, _⟩ := sent
    rw [typed_kind untagged typed made] at kind
    exact absurd kind (by decide)
  cases e <;> simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, List.not_mem_nil, List.mem_singleton,
    reduceCtorEq, _root_.Link.Calls.Down.frame.injEq] at down
  case station e' =>
    obtain ⟨arp', m, st, -⟩ := step
    cases e' <;> simp only [List.not_mem_nil, List.mem_singleton, _root_.Link.Calls.Down.frame.injEq] at down
    case reply r w' =>
      subst down
      obtain ⟨o, _, was, ⟨_, _, made, _, ⟨src, typed, _, untagged⟩, ⟨_, _, _, _, _, _, _, _, wire⟩⟩, _⟩ := st
      obtain ⟨x, there, same⟩ := held o (was ▸ List.mem_cons_self)
      refine ⟨x, there, ?_⟩
      rw [same]
      exact (arp_octets untagged typed wire (by rw [(receive_reply made).2, ← src]; simp)).2
    case request t target p r w' =>
      subst down
      have asks : ∃ pad, p.op = _root_.Link.Arp.opRequest ∧ r.tag = none ∧
          r.body = .typed etherTypeArp (_root_.Link.Arp.bytes p) ∧ p.sha.length = 6 ∧
          w = header r ++ r.body.data ++ pad := by
        rcases st.2.2.2.1 with ⟨_, ⟨_, ⟨_, _, _, _, _, op, sha, _⟩, _⟩, ⟨src, typed, _, untagged⟩, encodes⟩ |
          ⟨_, ⟨_, _, _, _, _, op, sha, _⟩, _, ⟨_, _, _, _, src, typed, _, untagged⟩, encodes⟩ <;>
        · obtain ⟨_, _, _, _, _, _, pad, _, wire⟩ := encodes
          exact ⟨pad, op, untagged, typed, by rw [sha, ← src]; simp, wire⟩
      obtain ⟨_, op, untagged, typed, sha, wire⟩ := asks
      rw [(arp_octets untagged typed wire sha).1, op] at reply
      exact absurd reply (by decide)
    case send f w' =>
      subst down
      obtain ⟨⟨_, _, _, _, _, _, ⟨_, _, _, _, _, _, _, wire⟩, _⟩, _⟩ := st
      rw [typed_kind rfl rfl wire] at kind
      exact absurd kind (by decide)
  case na => subst down; exact (notNd (LinkStep.na_iff.mp step).choose_spec.choose_spec.choose_spec.encodes).elim
  case ns => subst down; exact (notNd (LinkStep.ns_iff.mp step).choose_spec.encodes).elim
  case dadNs => subst down; exact (notNd (LinkStep.dadNs_iff.mp step).choose_spec.choose_spec.encodes).elim
  case rs => subst down; exact (notNd (LinkStep.rs_iff.mp step).choose_spec.encodes).elim
  case send6 =>
    subst down
    obtain ⟨_, _, typed, ⟨_, untagged, _⟩, ⟨_, _, _, _, _, _, _, made⟩⟩ :=
      (LinkStep.send6_iff.mp step).choose_spec.encodes
    rw [typed_kind untagged typed made] at kind
    exact absurd kind (by decide)
  case bareIpOut => exact absurd (step.1.symm.trans ether) (by decide)

/-! ## A run -/

/-- One event of the form keeps the replies' addresses held, and adds only the address it installs. -/
theorem linkConfigStep_repliesHeld {c₀ : _root_.Link.Calls.Config} {cs cs' : LinkConfigState} {e : LinkConfigEv}
    (held : RepliesHeld cs.state) (step : LinkConfigStep c₀ cs e cs') :
    RepliesHeld cs'.state ∧ ∀ x ∈ cs'.state.addrs4, x ∈ cs.state.addrs4 ∨
      e = .normal (.address4 (.install x.2)) ∨ e = .directAddress4 (.install x.2) := by
  cases e with
  | normal e =>
    obtain ⟨kept, adds⟩ := step_repliesHeld held step.1
    exact ⟨kept, fun x mem => (adds x mem).imp_right fun is => .inl (by rw [is])⟩
  | directAddress4 rq =>
    obtain ⟨kept, adds⟩ := step_repliesHeld held step.1
    exact ⟨kept, fun x mem => (adds x mem).imp_right fun is =>
      .inr (by rw [_root_.Link.Calls.Ev.address4.inj is])⟩
  | directRequest6 =>
    obtain ⟨kept, adds⟩ := step_repliesHeld held step.1
    exact ⟨kept, fun x mem => .inl ((adds x mem).resolve_right (by simp))⟩
  | directSetIpv4Broadcasts => subst step; exact ⟨held, fun _ mem => .inl mem⟩
  | directLearn4 => obtain ⟨_, rfl⟩ := step; exact ⟨held, fun _ mem => .inl mem⟩
  | directSetAddress =>
    subst step
    refine ⟨fun o mem => ?_, fun _ mem => .inl mem⟩
    obtain ⟨o', old, rfl⟩ := List.mem_map.mp mem
    exact held o' old

/-- Every reply owed in a reached state names an address the interface holds. -/
theorem linkConfigRuns_repliesHeld {c₀ : _root_.Link.Calls.Config} {l : List LinkConfigEv} {cs : LinkConfigState}
    (run : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs) : RepliesHeld cs.state := by
  induction run with
  | nil start => subst start; exact fun _ mem => absurd mem List.not_mem_nil
  | snoc _ step ih => exact (linkConfigStep_repliesHeld ih step).1

/-- If each address held at the start of `more` and each one installed in it has `P`, so has the
sender address of each ARP reply that goes down in `more`. -/
theorem linkConfigRuns_replies {c₀ : _root_.Link.Calls.Config} (ether : c₀.bareIp = false)
    {P : _root_.Link.Bytes → Prop} (four : ∀ a, P a → a.length = 4) {l more : List LinkConfigEv}
    {cs cs' : LinkConfigState}
    (first : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (held : ∀ x ∈ cs.state.addrs4, P x.2)
    (installs : ∀ a, (.normal (.address4 (.install a)) ∈ more ∨ .directAddress4 (.install a) ∈ more) → P a)
    (runs : Machines.Rfc.Runs (· = linkConfigInit c₀) (LinkConfigStep c₀) (l ++ more) cs') :
    (∀ x ∈ cs'.state.addrs4, P x.2) ∧
      ∀ w, .frame w ∈ (linkConfigRfc c₀).madeDown more → (w.drop 12).take 2 = [8, 6] →
        (w.drop 20).take 2 = [0, 2] → P ((w.drop 28).take 4) := by
  induction more using List.reverseRecOn generalizing cs' with
  | nil =>
    rw [List.append_nil] at runs
    exact ⟨by
      rw [← linkConfigRuns_addrs4 first runs]; exact held, fun _ mem => absurd mem (by simp [Machines.Rfc.madeDown])⟩
  | append_singleton more e ih =>
    rw [← List.append_assoc] at runs
    generalize whole : l ++ more ++ [e] = log at runs
    cases runs with
    | nil _ => simp at whole
    | snoc before step =>
      obtain ⟨rfl, last⟩ := List.append_inj' whole rfl
      obtain rfl := List.singleton_inj.mp last
      obtain ⟨addrs, sent⟩ := ih (fun a mem => installs a (mem.imp (List.mem_append_left _) (List.mem_append_left _)))
        before
      have replies := linkConfigRuns_repliesHeld before
      refine ⟨fun x mem => ?_, fun w mem kind reply => ?_⟩
      · rcases (linkConfigStep_repliesHeld replies step).2 x mem with old | new | new
        · exact addrs x old
        · exact installs _ (.inl (by simp [new]))
        · exact installs _ (.inr (by simp [new]))
      · simp only [Machines.Rfc.madeDown, List.flatMap_append, List.mem_append] at mem
        rcases mem with old | new
        · exact sent w old kind reply
        · cases e with
          | normal e =>
            obtain ⟨x, there, spa⟩ := down_reply (c₀ := c₀) (c := effectiveConfig c₀ _) ether replies step.1
              (by simpa [linkConfigRfc, Machines.Rfc.ofSteps] using new) kind reply
            have is := addrs x there
            rw [four _ is] at spa
            rwa [spa]
          | _ => simp [linkConfigRfc, Machines.Rfc.ofSteps] at new

#print axioms linkConfigRuns_replies

end LinkLayerForm
