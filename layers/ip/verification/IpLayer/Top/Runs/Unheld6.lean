import IpLayer.Top.Runs.OwnHops

/-! # A host without an IPv6 address owes IPv6 messages to groups alone

Every IPv6 message a host owes goes from an address it holds, or one it takes in by a route through one it holds. The
exception is the MLDv2 report, which may go from `::`, and it goes to a group. So while the host holds no IPv6 address,
every IPv6 message it owes is on its way to a multicast group (`Unheld6`). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerMulticast

set_option autoImplicit false

namespace IpLayerTop

/-- An IPv6 packet goes to a multicast group, and to that station. -/
def ToGroup6 (f : StackBoundary.Frame) : Prop :=
  40 ≤ f.bytes.length → byteAt f.bytes 0 / 16 = 6 →
    multicast6 (destination6 f.bytes) = true ∧ f.nextHop = destination6 f.bytes

/-- While the host holds no IPv6 address, the IPv6 messages it owes go to groups. -/
def Unheld6 (st : IpEvolvedState) : Prop := st.q.six.held = [] → ∀ f ∈ st.q.owed, ToGroup6 f

variable {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {f f' : StackBoundary.Frame} {paths : HostPaths}
  {k : PathKey} {hop : List UInt8} {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}

private theorem ToGroup6.of_four (packet : 20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4) : ToGroup6 f :=
  fun _ six => by omega

private theorem group_direct (six : k.ipv6 = true) (group : multicast6 k.destination = true) :
    direct cfg k.ipv6 k.source k.destination = true := by simp [direct, direct6, six, group]

private theorem firstHop_group (first : FirstHop cfg paths k hop) (six : k.ipv6 = true)
    (group : multicast6 k.destination = true) : hop = k.destination := by
  have here := group_direct (cfg := cfg) six group
  cases first with
  | onLink => rfl
  | _ => simp_all

private theorem firstHopWithStatic_group {r4 : List routes.Route4} {r6 : List routes.Route6} {now : Nat}
    (first : FirstHopWithStatic cfg r4 r6 paths now k hop) (six : k.ipv6 = true)
    (group : multicast6 k.destination = true) : hop = k.destination := by
  have here := group_direct (cfg := cfg) six group
  cases first with
  | onLink => rfl
  | _ => simp_all

/-- A message on its way to a group stays so when it is routed again. -/
private theorem ToGroup6.moved (before : ToGroup6 f) (bytes : f'.bytes = f.bytes)
    (first : f'.nextHop = f.nextHop ∨ ((frameKey f).ipv6 = true → multicast6 (frameKey f).destination = true →
      f'.nextHop = (frameKey f).destination)) : ToGroup6 f' := by
  rw [ToGroup6, bytes]
  intro long six
  obtain ⟨group, there⟩ := before long six
  rw [frameKey, ite_eq_left (by simpa using And.intro long six)] at first
  exact ⟨group, first.elim (·.trans there) fun first => first rfl group⟩

private theorem recheck6_group {view : IpAdmissionView} {now : U64} (none_ : view.addresses6.held = [])
    (kept : view.recheck6 now f = some f') : ToGroup6 f' := by
  unfold IpAdmissionView.recheck6 at kept
  split at kept
  · rename_i packet
    obtain ⟨long, -, admits⟩ := packet
    obtain ⟨next, goes, rfl⟩ := Option.map_eq_some_iff.mp kept
    have to_ : wireDestination6 f.bytes = mld.ALL_MLDV2_ROUTERS := by
      have unheld : view.holds6 = fun _ => false := by funext; simp [IpAdmissionView.holds6, none_]
      refine (admits.resolve_right ?_).2
      simp [IpAdmissionView.sends6, unheld]
    have wire : destination6 f.bytes = natBytes 16 (wireDestination6 f.bytes).val := by
      rw [IpLayerV6.destination6_eq _ long]
      exact congrArg _ (Nat.mod_eq_of_lt (beNat_lt f.bytes 24 16)).symm
    rw [IpAdmissionView.hop6, IpAdmissionView.nextHop6, to_, hop6Of,
      ite_eq_left (.inl (by rw [IpEffect.mld_ALL_MLDV2_ROUTERS_eq]; decide))] at goes
    obtain rfl := Option.some.inj goes
    refine fun _ _ => ⟨?_, by rw [wire, to_]⟩
    rw [wire, to_, IpEffect.mld_ALL_MLDV2_ROUTERS_eq]; decide
  · cases kept

private theorem recheckBoth_group {view : IpAdmissionView} {now : U64} (none_ : view.addresses6.held = [])
    (owed : List StackBoundary.Frame) : ∀ f ∈ owed.filterMap (view.recheckBoth now), ToGroup6 f := by
  intro f' inside
  obtain ⟨f, _, kept⟩ := List.mem_filterMap.mp inside
  unfold IpAdmissionView.recheckBoth at kept
  split at kept
  · unfold IpAdmissionView.recheck4 at kept
    split at kept
    · rename_i packet
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp kept
      exact .of_four ⟨packet.1.1, packet.1.2.1⟩
    · cases kept
  · exact recheck6_group none_ kept

private theorem revalidated_group {owed owed' : List StackBoundary.Frame}
    (kept : Whole.Revalidated6 cfg paths owed owed')
    (groups : ∀ f ∈ owed, ToGroup6 f) : ∀ f ∈ owed', ToGroup6 f := by
  induction kept with
  | nil => exact groups
  | keep4 _ _ ih => exact List.forall_mem_cons.mpr ⟨groups _ (.head _), ih fun f inside => groups f (.tail _ inside)⟩
  | keep6 _ packet _ first _ ih =>
    refine List.forall_mem_cons.mpr ⟨fun _ _ => ?_, ih fun f inside => groups f (.tail _ inside)⟩
    have group := (groups _ (.head _) packet.1 packet.2).1
    exact ⟨group, firstHop_group first rfl group⟩
  | drop6 _ _ _ ih => exact ih fun f inside => groups f (.tail _ inside)

private theorem frameFrom_group (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    ToGroup6 (call.frameFrom addrs4 addrs6) := by
  rcases frameFrom_own call addrs4 addrs6 with four | ⟨-, sixteen⟩
  · exact .of_four ⟨four.long, four.version⟩
  cases call with
  | join4 | leave4 => simp [MulticastCall.frameFrom, MulticastCall.hop, addrOf] at sixteen
  | join6 | leave6 =>
    have to_ (kind source group) :
        destination6 (mldPacket kind source group) = natBytes 16 mldAllMldv2Routers.toNat := by
      simp [destination6, slice, mldPacket]
    refine fun _ _ => ⟨?_, ?_⟩ <;> simp only [MulticastCall.frameFrom, MulticastCall.octetsFrom, MulticastCall.hop]
    · rw [to_]; decide
    · rw [to_, (addrOf_v6 _).2, IpEffect.mld_ALL_MLDV2_ROUTERS_eq]; decide

/-- The step makes no IPv6 message for a host that has no address to send one from. -/
private theorem taken_group (step : TakenStep wide cfg ipChoices q ev q') (none_ : ∀ a, wide.own6 a = false)
    (none' : ∀ a, cfg.own6 a = false) (groups : ∀ f ∈ q.owed, ToGroup6 f) : ∀ f ∈ q'.owed, ToGroup6 f :=
  takenStep_each step
    (fun _ moved =>
      forall₂_each moved (fun ⟨bytes, _, hop⟩ before => before.moved bytes (hop.imp_right firstHop_group)) groups)
    groups fun f member => by
      by_cases six : touchesHops4 ev = false
      · rcases takenStep_sends6 six step member with sent | sent
        · exact absurd sent.source (by simp [none_])
        · exact absurd sent.source (by simp [none'])
      · exact .of_four (takenStep_makes4 six step member)

/-- **After an event a host that holds no IPv6 address owes IPv6 messages to groups alone.** -/
theorem Unheld6.step (groups : Unheld6 st) (hops : OwnHops st) (step : IpNativeRoutedStep c₀ st e st') :
    Unheld6 st' := by
  intro none_
  have own (held : st.q.six.held = []) (a : List UInt8) : (st.hostConfig c₀).own6 a = false := by
    show st.q.six.held.any _ = false
    rw [held]; rfl
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, made, rfl⟩ := step
    refine List.forall_mem_append.mpr ⟨groups none_, fun f member => .of_four ?_⟩
    rcases made with ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, _, -, -, carries, -⟩
    · cases member
    · exact carries4Reply_packet carries f member
  | routedRedirect4 _ k =>
    have kept {now paths owed'} (moved : RedirectRerouted4 c₀ st now paths st.q.owed owed')
        (held : st.q.six.held = []) : ∀ f ∈ owed', ToGroup6 f :=
      forall₂_each moved (fun ⟨bytes, _, hop⟩ before => before.moved bytes (hop.imp_right fun first =>
        first.elim firstHopWithStatic_group fun ⟨_, _, _, _, first⟩ => firstHop_group first)) (groups held)
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, moved, -, rfl⟩ := step; exact kept moved none_
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, moved, -, rfl⟩ := step
      exact kept moved none_
  | evolved ev =>
    have ends := step.2.1
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨quiet, _, ⟨⟨_, host, rfl⟩, -⟩, rfl⟩, same⟩ := step
      have held : st.q.six.held = [] := congrArg (·.held) same ▸ none_
      by_cases settings : ev.Reconfig
      · cases ev with
        | linkMtu =>
          rcases host with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
          · exact groups held
          · exact revalidated_group kept (groups held)
        | linkAddress =>
          rcases host with ⟨_, rfl⟩ | ⟨_, _, kept, rfl⟩
          · exact groups held
          · exact revalidated_group kept (groups held)
        | setGateway4 => exact absurd trivial quiet
        | _ => exact settings.elim
      · exact (taken_group (takenStep_self.2 ((hostStep_iff settings).1 host)) (own held) (own held) (groups held) :)
    | routed =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩ := step
      have held : st.q.six.held = [] := (congrArg (·.held) (Whole.step_six whole) :) ▸ none_
      exact (taken_group (takenStep_self.2 whole) (own held) (own held) (groups held) :)
    | taken _ _ address =>
      obtain ⟨_, _, _, taking, _, _, _, ⟨⟨_, taken, rfl⟩, -⟩, rfl⟩ := step
      have held : st.q.six.held = [] := (congrArg (·.held) (takenStep_six taken) :) ▸ none_
      have some_ (x) : address.v6 ≠ some x := fun named => by
        have := (taking.v6 x named).1
        simp [IpEvolvedState.takes6, held] at this
      have wide a : (hostConfigTaking (st.hostConfig c₀) address).own6 a = false := by
        simpa [hostConfigTaking, TakenAddress.names6, Option.eq_none_iff_forall_ne_some.mpr some_] using own held a
      exact (taken_group taken wide (own held) (groups held) :)
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨_, ⟨⟨_, whole, rfl⟩, -⟩, rfl⟩, rfl⟩ := step
      obtain ⟨-, _, -, -, -, -, rfl⟩ := whole
      exact groups none_
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨_, whole, rfl⟩, rfl⟩ := step
      obtain ⟨-, -, -, -, -, _, _, -, rfl⟩ := whole
      exact groups none_
    | commit =>
      obtain ⟨fits, rfl⟩ := step
      exact recheckBoth_group (List.map_eq_nil_iff.mp (fits.held.symm.trans none_)) _
    | setting ev =>
      cases ev with
      | anyIp =>
        obtain ⟨fits, rfl⟩ := step
        exact recheckBoth_group (List.map_eq_nil_iff.mp (fits.held.symm.trans none_)) _
      | group =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine List.forall_mem_append.mpr ⟨groups none_, ?_⟩
        split
        · exact List.forall_mem_singleton.mpr (frameFrom_group _ _ _)
        · nofun
      | timeout _ ok => obtain ⟨_, rfl⟩ := IpSettingStep.timeout_iff.1 step; cases ok <;> exact groups none_
    | configuredOut =>
      obtain ⟨_, queue, _, _, _, rfl⟩ := step
      exact fun f inside => groups none_ f (queue ▸ .tail _ inside)
    | configuredOutUnsent =>
      obtain ⟨_, queue, _, _, rfl⟩ := step
      exact fun f inside => groups none_ f (queue ▸ .tail _ inside)
    | configuredExpire4 => cases ends
    | configuredReconfig6 =>
      obtain ⟨-, held, -, -, cases_⟩ := step
      rcases cases_ with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;>
      · intro f' inside
        obtain ⟨f, member, kept⟩ := List.mem_filterMap.mp inside
        simp only [IpAdmissionView.recheck] at kept
        split at kept
        · rename_i four
          have packet := hops.owed4 member four
          exact Option.some.inj kept ▸ .of_four ⟨packet.long, packet.version⟩
        · exact recheck6_group (List.map_eq_nil_iff.mp (held.symm.trans none_)) kept

end IpLayerTop
