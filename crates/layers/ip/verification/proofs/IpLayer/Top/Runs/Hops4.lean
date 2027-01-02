import IpLayer.Top.Routed.Inv
import IpLayer.Top.Routed.StaticHop4
import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.EvolvedStep
import IpLayer.Top.Runs.Learned4
import IpLayer.Top.Runs.OwedHops4

/-! # The next hops of owed IPv4 messages, from event to event

An event that is no change of the settings leaves the host's IPv4 side. The host learns a route only from a Redirect, and then the
owed messages for that destination may go by it (`Hops4.redirect`). After a change of the settings each message that is left goes by
the new ones (`Hops4.set`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerReassemble (ReassemblesFirst)

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

theorem ipNativeRoutedStep_host4 (setting : e.settingClock = none)
    (step : IpNativeRoutedStep c₀ st e st') : SameHost4 st st' ∧ st'.q.gateway4 = st.q.gateway4 := by
  cases e with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨silent, _, ⟨_, host, rfl⟩, rfl⟩, -⟩ := step
      refine ⟨.after, host.gateway4.trans ?_⟩
      cases ev <;> first | rfl | exact absurd trivial silent
    | routed => obtain ⟨_, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step; exact ⟨.after, (Whole.step_gateway4 whole :)⟩
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      exact ⟨.after, (ipEvolved_takenStep_gateway4 taken :)⟩
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨_, ⟨_, whole, rfl⟩, rfl⟩, rfl⟩ := step
      exact ⟨.of_q, (Whole.step_gateway4 whole :)⟩
    | routedWrap6 =>
      obtain ⟨_, _, _, _, _, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      exact ⟨.of_q, (Whole.step_gateway4 whole :)⟩
    | commit => cases setting
    | setting ev =>
      cases ev with
      | anyIp => cases setting
      | group => obtain ⟨_, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      | timeout _ ok =>
        obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step
        cases ok <;> exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
    | configuredExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | configuredReconfig6 => obtain ⟨_, _, _, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ := step <;> exact ⟨.of_q, rfl⟩
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
  | inHost => obtain ⟨_, _, move, rfl⟩ := step.inside; exact ⟨.of_q, (ipEvolved_takenStep_gateway4 move.step :)⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩
    | some => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact ⟨.of_q, rfl⟩

/-- The messages owed after a Redirect, behind the rest of a datagram that has begun to leave, are those before it: each as it was,
or with a first hop of its own path. -/
theorem RedirectRerouted4.behind {now : Nat} {paths : HostPaths} {owed owed' : List StackBoundary.Frame}
    (moved : RedirectRerouted4 c₀ st now paths owed owed') :
    ∀ f' ∈ owed'.dropWhile laterFragment, f' ∈ owed.dropWhile laterFragment ∨
      ∃ f ∈ owed.dropWhile laterFragment, owedWire f' = owedWire f ∧ ∃ (clock : U64) (source destination : U32) (tos : U8),
        clock.val = now ∧ frameKey f = PathKey.v4 source.val destination.val tos.val ∧
        OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) (st.takenFrom4 clock source destination)) st.tried4 st.tried6
          paths now (frameKey f) f'.nextHop := by
  obtain ⟨others, rfl, each⟩ := moved
  intro f' inside
  rw [List.dropWhile_append_of_pos fun f there => List.all_eq_true.mp List.all_takeWhile _ there] at inside
  obtain ⟨f, member, bytes, tos, hop⟩ := forall₂_left_mem each.flip ((List.dropWhile_sublist _).subset inside)
  rcases hop with same | first
  · exact .inl (by cases f; cases f'; cases bytes; cases tos; cases same; exact member)
  · exact .inr ⟨f, member, by rw [owedWire, owedWire, bytes, tos], first⟩

/-- The address that the host takes in to send a message from counts for a path to it only from it. -/
theorem IpEvolvedState.takenFrom4_apart {clock : U64} {source destination : U32} {bytes : List UInt8}
    (from_ : source4 bytes = natBytes 4 source.val) : (st.takenFrom4 clock source destination).OnlySelf4 bytes := by
  unfold IpEvolvedState.takenFrom4
  split
  · simp [TakenAddress.OnlySelf4, TakenAddress.names4, from_]
  · exact fun to_ => by cases to_

/-- An address the host holds is none that it takes in to send from. -/
theorem IpEvolvedState.takenFrom4_other {clock : U64} {source destination a : U32} (held : st.holds4 a = true) :
    (st.takenFrom4 clock source destination).names4 (natBytes 4 a.val) = false := by
  unfold IpEvolvedState.takenFrom4
  split
  · rename_i takes
    refine Bool.eq_false_iff.mpr fun same => ?_
    obtain rfl : a = source := UScalar.eq_of_val_eq
      (natBytes4_inj _ _ a.hBounds source.hBounds (by simpa [TakenAddress.names4] using same))
    unfold IpEvolvedState.holds4 at held
    simp [held] at takes
  · rfl

/-- A message keeps going to the group it names, and any other goes to the host's next hop at the time of the Redirect. -/
theorem OwedHops4.redirect {now : Nat} {log : List IpNativeRoutedEv} {but : List UInt8 → Prop}
    (hops : OwedHops4 c₀ log st but) (moved : RedirectRerouted4 c₀ st now st'.q.paths st.q.owed st'.q.owed)
    (is : st' = { st with q := st'.q }) (time : ipMovesTo c₀ e = some now)
    (gateway : st.q.gateway4 = RfcFormIpReading.ipGateway4 st.gateway4) (learned : Learned4 (takenIn c₀ (log ++ [e])) st'.q.paths) :
    OwedHops4 c₀ (log ++ [e]) st' but := by
  obtain ⟨q', rfl⟩ : ∃ q', st' = { st with q := q' } := ⟨_, is⟩
  have routes : Routes4From _ { st with q := { st.q with paths := q'.paths } } := ⟨gateway, learned⟩
  intro f' inside four
  rcases moved.behind f' inside with old | ⟨f, member, wire, clock, source, destination, tos, rfl, key, first⟩
  · exact hops.left (st' := { st with q := { q' with owed := st.q.owed } }) .of_q (fun _ here _ => here) f' old four
  have bytes : f'.bytes = f.bytes := congrArg Prod.fst wire
  rw [frameKey4 (bytes ▸ four.version), ← bytes] at key first
  rcases hops f member ⟨bytes ▸ four.long, bytes ▸ four.version⟩ with here | ⟨group, -⟩ | ⟨_, chosen, -⟩
  · exact .inl (bytes ▸ here)
  · rw [← bytes] at group
    exact .inr (.inl ⟨group, first.group4 four.long group⟩)
  · have from_ : source4 f'.bytes = natBytes 4 source.val := congrArg PathKey.source key
    exact .inr (.inr ⟨clock.val, chosen.again wire (.inl time), (HopOf4.of_first routes four.long
      (fun _ held => st.takenFrom4_other held) (st.takenFrom4_apart from_) first).of_host .of_q (List.Subset.refl _)⟩)

/-- **An event that is no Redirect learns no route**, unless it leaves one for what it sends. -/
theorem Learned4.step {came more : List Whole.Below} (learned : Learned4 came st.q.paths) (sub : came ⊆ more)
    (redirect : e.redirect4 = none)
    (answers : ∀ ev address, e.rule = some (ev, address) → AnswersControl4 ev → st'.q.paths.routes = st.q.paths.routes)
    (quiet : e.leavesRoute = false) (step : IpNativeRoutedStep c₀ st e st') : Learned4 more st'.q.paths :=
  (learned.mono sub).sub (ipNativeRoutedStep_route4 redirect answers quiet step)

/-- A Redirect put together from fragments has each octet of the first fragment that brought it. -/
def IpNativeRoutedEv.InOrder4 (st : IpEvolvedState) : IpNativeRoutedEv → Prop
  | .routedRedirect4 _ (some k) p .. => ∃ r n z code body, (k, r) ∈ st.q.reasm ∧ r.zero = some z ∧
      ReassemblesFirst r.fragments n body ∧ p = reassembledEcn4 z.header n code ++ body
  | _ => True

/-- What a Redirect names it says in a packet that came. -/
theorem Began4.says {came : List Whole.Below} {now : Nat} {key : Option Key} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {taken : RedirectTaking} (began : Began4 came st.q)
    (step : IpNativeRoutedStep c₀ st (.routedRedirect4 now key p link act sg taken) st')
    (inOrder : (IpNativeRoutedEv.routedRedirect4 now key p link act sg taken).InOrder4 st) (long : 28 ≤ (payload4 p).length)
    (type : byteAt (payload4 p) 0 = 5) :
    Redirected4 (came ++ ipNativeRoutedTakes c₀ (.routedRedirect4 now key p link act sg taken)) (slice (payload4 p) 24 4)
      (source4 p) (slice (payload4 p) 4 4) := by
  cases key with
  | none =>
    obtain ⟨icmp, accepted, _⟩ := step
    exact ⟨p, link, List.mem_append_right _ (.head _), isRedirect4_of_payload icmp type, accepted.2.1.2, rfl, by omega, rfl,
      .inl ⟨long, rfl⟩⟩
  | some k =>
    obtain ⟨_, _, _, _, _, _, _, _, v4, _, _, _, _, _, _, icmp, _⟩ := step
    obtain ⟨r, n, z, code, body, held, zero, joined, is⟩ := inOrder
    exact (began.redirected held v4 zero joined is icmp long type).mono (List.subset_append_left ..)

/-- A Redirect is the next step to the routes that it changes, and what it leaves of the messages owed is as `RedirectRerouted4`
says. -/
theorem redirect_step {came : List Whole.Below} {now : Nat} {key : Option Key} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {taken : RedirectTaking} (began : Began4 came st.q)
    (step : IpNativeRoutedStep c₀ st (.routedRedirect4 now key p link act sg taken) st')
    (inOrder : (IpNativeRoutedEv.routedRedirect4 now key p link act sg taken).InOrder4 st) (learned : Learned4 came st.q.paths) :
    Learned4 (came ++ ipNativeRoutedTakes c₀ (.routedRedirect4 now key p link act sg taken)) st'.q.paths ∧
      RedirectRerouted4 c₀ st now st'.q.paths st.q.owed st'.q.owed ∧
      st' = { st with q := st'.q } ∧ st'.q.gateway4 = st.q.gateway4 := by
  have said := began.says step inOrder
  have learned := learned.mono (List.subset_append_left _ (ipNativeRoutedTakes c₀ (.routedRedirect4 now key p link act sg taken)))
  cases key with
  | none =>
    obtain ⟨_, _, _, _, _, _, _, answer, moved, _, rfl⟩ := step
    exact ⟨learned.answer answer.2 said, moved, rfl, rfl⟩
  | some =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, answer, moved, _, rfl⟩ := step
    exact ⟨learned.answer answer.2 said, moved, rfl, rfl⟩

/-- What the next events need of a log: each open reassembly, the IPv4 routes and the hop of each owed IPv4 message are from what
the log took in. -/
structure Hops4 (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) (but : List UInt8 → Prop := fun _ => False) :
    Prop where
  began : Began4 (takenIn c₀ log) st.q
  routes : Routes4From (takenIn c₀ log) st
  hops : OwedHops4 c₀ log st but

/-- **Before the first event there is no open reassembly, no route learned and no message owed.** -/
theorem Hops4.start {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
    {but : List UInt8 → Prop} (made : ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor st) : Hops4 c₀ [] st but := by
  obtain ⟨⟨gateway, -⟩, -, -, -, -, -, initial, start, -⟩ := made
  have empty := initial.fields
  refine ⟨fun k r held => ?_, ⟨start.2.1.trans (by rw [gateway]; rfl), fun e held => ?_⟩, fun f owed => ?_⟩
  · rw [empty.reasm_nil] at held; cases held
  · rw [initial.1.1] at held; cases held
  · rw [initial.2.1] at owed; cases owed

theorem takenIn_snoc {log : List IpNativeRoutedEv} : takenIn c₀ (log ++ [e]) = takenIn c₀ log ++ ipNativeRoutedTakes c₀ e := by
  simp [takenIn]

theorem Hops4.began_next {log : List IpNativeRoutedEv} {but : List UInt8 → Prop} (before : Hops4 c₀ log st but)
    (step : IpNativeRoutedStep c₀ st e st') : Began4 (takenIn c₀ (log ++ [e])) st'.q :=
  takenIn_snoc ▸ (ipNativeRoutedStep_began4 before.began step).mono (List.append_subset.mpr
    ⟨List.subset_append_left .., fun _ inside => List.mem_append_right _ (gathers4_taken c₀ _ inside)⟩)

/-- **After a Redirect the routes and the hops are as `Hops4` says.** -/
theorem Hops4.redirect {log : List IpNativeRoutedEv} {but : List UInt8 → Prop} {now : Nat} {key : Option Key} {p : List UInt8}
    {link : StackBoundary.LinkCast} {act : Icmp4Action} {sg : Option U32} {taken : RedirectTaking} (before : Hops4 c₀ log st but)
    (step : IpNativeRoutedStep c₀ st (.routedRedirect4 now key p link act sg taken) st')
    (inOrder : (IpNativeRoutedEv.routedRedirect4 now key p link act sg taken).InOrder4 st) :
    Hops4 c₀ (log ++ [.routedRedirect4 now key p link act sg taken]) st' but := by
  have began := before.began_next step
  obtain ⟨learned, moved, is, gateway⟩ := redirect_step before.began step inOrder before.routes.learned
  rw [← takenIn_snoc] at learned
  exact ⟨began, ⟨by rw [gateway, before.routes.gateway, is], learned⟩,
    before.hops.redirect moved is rfl before.routes.gateway learned⟩

private theorem takenIn_sub {log : List IpNativeRoutedEv} : takenIn c₀ log ⊆ takenIn c₀ (log ++ [e]) := by
  rw [takenIn_snoc]; exact List.subset_append_left ..

/-- **After a change of the settings the routes and the hops are as `Hops4` says.** `last`: its clock is not behind the log. -/
theorem Hops4.set {log : List IpNativeRoutedEv} {but : List UInt8 → Prop} {clock : U64} (before : Hops4 c₀ log st but)
    (step : IpNativeRoutedStep c₀ st e st') (set_ : e.settingClock = some clock)
    (last : ∀ x ∈ log, ∀ time, ipMovesTo c₀ x = some time → time ≤ clock.val) : Hops4 c₀ (log ++ [e]) st' but := by
  have began := before.began_next step
  have learned (redirect : e.redirect4 = none) (rule : e.rule = none) (quiet : e.leavesRoute = false) :=
    before.routes.learned.step (takenIn_sub (e := e)) redirect (fun _ _ is _ => by rw [rule] at is; cases is) quiet step
  cases e with
  | evolved ev =>
    cases ev with
    | commit change =>
      cases set_
      replace learned := learned rfl rfl rfl
      obtain ⟨⟨fits, rfl⟩, -⟩ := step
      exact ⟨began, ⟨rfl, learned⟩, before.hops.again
        (view := change.view (st.settings c₀) (change.redirect (st.settings c₀) ⟨st.gateway4, st.addrs4, st.tried4⟩))
        rfl last rfl rfl rfl before.routes.learned
        (fun rs rd rt rg is => fits.inForce rs rd rt rg (Option.filter_eq_some_iff.mp is).1) rfl⟩
    | setting call =>
      cases call with
      | anyIp on reading =>
        cases set_
        replace learned := learned rfl rfl rfl
        obtain ⟨⟨fits, rfl⟩, -⟩ := step
        exact ⟨began, ⟨before.routes.gateway, learned⟩, before.hops.again (view := reading.view c₀ st on)
          rfl last rfl rfl rfl before.routes.learned fits.inForce rfl⟩
      | _ => cases set_
    | _ => cases set_
  | _ => cases set_

/-- After any other event but a Redirect, the routes are as `Hops4` says if the hops are. -/
theorem Hops4.next {log : List IpNativeRoutedEv} {but : List UInt8 → Prop} (before : Hops4 c₀ log st but)
    (step : IpNativeRoutedStep c₀ st e st') (setting : e.settingClock = none) (redirect : e.redirect4 = none)
    (quiet : e.leavesRoute = false)
    (answers : ∀ ev address, e.rule = some (ev, address) → AnswersControl4 ev → st'.q.paths.routes = st.q.paths.routes)
    (hops : OwedHops4 c₀ (log ++ [e]) st' but) : Hops4 c₀ (log ++ [e]) st' but :=
  have ⟨same, gateway⟩ := ipNativeRoutedStep_host4 setting step
  ⟨before.began_next step,
    ⟨by rw [gateway, before.routes.gateway, same.gateway],
      before.routes.learned.step (takenIn_sub (e := e)) redirect answers quiet step⟩, hops⟩

/-- An address the host holds is none that an event has the host take in. -/
theorem ipNativeRoutedStep_takes_other {ev : Whole.Ev} {address : TakenAddress} (step : IpNativeRoutedStep c₀ st e st')
    (rule : e.rule = some (ev, address)) (a : U32) (held : st.holds4 a = true) :
    address.names4 (natBytes 4 a.val) = false := by
  have other {at_ : U64} {p : Option (List UInt8)} (taking : st.Taking c₀ at_ address p) :
      address.names4 (natBytes 4 a.val) = false := by
    unfold TakenAddress.names4
    cases named : address.v4 with
    | none => rfl
    | some own =>
      refine Bool.eq_false_iff.mpr fun same => ?_
      have other := (taking.v4 own named).2
      rw [← beq_iff_eq.mp same, IpEvolvedState.hostConfig_local4, held] at other
      cases other
  cases e with
  | evolved e =>
    cases e with
    | taken =>
      cases rule
      obtain ⟨⟨_, _, _, taking, _⟩, -⟩ := step
      exact other taking
    | normal | routed | routedWrap4 | routedWrap6 | configuredReconfig6 => cases rule; rfl
    | _ => cases rule
  | inHost =>
    cases rule
    obtain ⟨_, _, ⟨-, -, -, -, -, _, taking⟩, -⟩ := step.inside
    exact other taking
  | _ => cases rule

end IpLayerTop
