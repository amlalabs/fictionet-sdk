import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Admission.Named4
import IpLayer.Top.Admission.OwedHop4
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.LeftHops4
import IpLayer.Top.Runs.OwnClock

/-! # When the next hop of an owed IPv4 message was chosen

IP chooses the next hop of a message it owes when it makes the message, and again when a caller changes its addresses,
its routes or `any_ip`, or follows a Redirect. `OwedHops4` says so of a log: every hop is the host's own, or one that Redirects
named, at the time of one of these events. A message for the host itself takes no hop: `but` names the octets of those. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

/-- The clock at which a change of the settings checks the owed messages. -/
def IpNativeRoutedEv.settingClock : IpNativeRoutedEv → Option U64
  | .evolved (.commit change) => some change.clock
  | .evolved (.setting (.anyIp _ reading)) => some reading.clock
  | _ => none

/-- At `t` the event `late` chose next hops: it moved the clock there and makes messages, or it is a change of the settings with
that clock, no earlier than any event of `before` that moved the clock. -/
def ChoosesAt (c₀ : Config) (before : List IpNativeRoutedEv) (late : IpNativeRoutedEv) (t : Nat) : Prop :=
  ipMovesTo c₀ late = some t ∨
    ∃ clock, late.settingClock = some clock ∧ clock.val = t ∧ ∀ e ∈ before, ∀ time, ipMovesTo c₀ e = some time → time ≤ t

/-- The log makes the message `f` for a packet that came by the link, and an event from there on chose next hops at `t`. -/
def ChosenAt (c₀ : Config) (log : List IpNativeRoutedEv) (f : StackBoundary.Frame) (t : Nat) : Prop :=
  ∃ before e after done late rest, log = before ++ e :: after ∧ (∀ now ev taken, e ≠ .inHost now ev taken) ∧
    (∃ g ∈ owedMade e, owedWire g = owedWire f) ∧ e :: after = done ++ late :: rest ∧ ChoosesAt c₀ (before ++ done) late t

/-- The packets that the events of the log took in. -/
abbrev takenIn (c₀ : Config) (log : List IpNativeRoutedEv) : List Whole.Below := log.flatMap (ipNativeRoutedTakes c₀)

/-- The next hop of `f` is the host's by a clock at `t`, by the Redirects that `came` and with one of its default routes in use,
if `f` is from an address the host holds. Which one was in use then the state does not say: a router that did not answer is
passed over later. -/
def HopOf4 (c₀ : Config) (came : List Whole.Below) (st : IpEvolvedState) (f : StackBoundary.Frame) (t : Nat) : Prop :=
  ∀ clock : U64, clock.val = t → st.holds4 (wireSource4 f.bytes) = true →
    ∃ first, { st with default4 := first }.GoesBy4 c₀ came clock
    (wireSource4 f.bytes) (wireDestination4 f.bytes) (wireTos4 f.bytes) f.nextHop

/-- An owed IPv4 message, behind the rest of a datagram that has begun to leave, is one of `but`, or goes to the group it names, or
to the host's next hop at a time when one was chosen. The rest of a datagram goes where its first fragment went. -/
def OwedHops4 (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) (but : List UInt8 → Prop := fun _ => False) :
    Prop :=
  ∀ f ∈ st.q.owed.dropWhile Whole.laterFragment, Brings4 f →
    but f.bytes ∨ (v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes)) ∨
      ∃ t, ChosenAt c₀ log f t ∧ HopOf4 c₀ (takenIn c₀ log) st f t

variable {c₀ : Config} {log more : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
  {f f' : StackBoundary.Frame} {t : Nat} {clock : U64} {came : List Whole.Below} {but : List UInt8 → Prop}

theorem ChosenAt.append (chosen : ChosenAt c₀ log f t) : ChosenAt c₀ (log ++ more) f t := by
  obtain ⟨before, e, after, done, late, rest, rfl, link, made, split, at_⟩ := chosen
  exact ⟨before, e, after ++ more, done, late, rest ++ more, by simp, link, made, by
    rw [← List.cons_append, split]; simp, at_⟩

/-- The event that makes the message chose its hop. -/
theorem ChosenAt.made (link : ∀ now ev taken, e ≠ .inHost now ev taken) (made : f ∈ owedMade e)
    (time : ipNativeRoutedTime c₀ e = some t) :
    ChosenAt c₀ (log ++ [e]) f t :=
  ⟨log, e, [], [], e, [], rfl, link, ⟨f, made, rfl⟩, rfl, .inl ((ipMovesTo_outside (by
    cases e with
    | inHost => exact (link _ _ _ rfl).elim
    | _ => rfl)).trans time)⟩

/-- A later event chose it again. -/
theorem ChosenAt.again {old : Nat} (chosen : ChosenAt c₀ log f old) (same : owedWire f' = owedWire f)
    (chooses : ChoosesAt c₀ log e t) :
    ChosenAt c₀ (log ++ [e]) f' t := by
  obtain ⟨before, x, after, _, _, _, rfl, link, ⟨g, made, wire⟩, -, -⟩ := chosen
  exact ⟨before, x, after ++ [e], x :: after, e, [], by simp, link, ⟨g, made, wire.trans same.symm⟩, rfl, chooses⟩

theorem HopOf4.of_host {came' : List Whole.Below} (fits : HopOf4 c₀ came st f t) (same : SameHost4 st st')
    (sub : came ⊆ came') : HopOf4 c₀ came' st' f t := by
  obtain ⟨addresses, routes, gateway⟩ := same
  have fits : HopOf4 c₀ came' st f t := fun clock at_ held => (fits clock at_ held).imp fun _ goes => goes.mono sub
  simpa only [HopOf4, IpEvolvedState.GoesBy4, IpEvolvedState.router4, IpEvolvedState.holds4, IpEvolvedState.hop4,
    IpEvolvedState.tried4, addresses, routes, gateway] using fits

private theorem takenIn_append : takenIn c₀ log ⊆ takenIn c₀ (log ++ more) := by
  rw [takenIn, takenIn, List.flatMap_append]; exact List.subset_append_left ..

/-- A first hop for a message, the host counting `address` as its own if it does not hold it. The message goes to that
address only from it. -/
theorem HopOf4.of_first {address : TakenAddress} (routes : Routes4From came st) (long : 20 ≤ f.bytes.length)
    (own : ∀ a, st.holds4 a = true → address.names4 (natBytes 4 a.val) = false)
    (apart : address.OnlySelf4 f.bytes)
    (first : OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) address) st.tried4 st.tried6 st.q.paths
      t (Whole.key4 f.bytes) f.nextHop) : HopOf4 c₀ came st f t :=
  fun clock at_ held => by
    have words := key4_words long
    rw [words, ← at_] at first
    refine ⟨st.default4, first.goesBy4 routes (own _ held) ?_⟩
    unfold TakenAddress.OnlySelf4 at apart
    rw [show source4 f.bytes = _ from congrArg PathKey.source words,
      show destination4 f.bytes = _ from congrArg PathKey.destination words, own _ held] at apart
    exact Bool.eq_false_iff.mpr fun to_ => Bool.false_ne_true (apart to_)

/-- Events that leave the messages and the host's IPv4 side leave the hops. -/
theorem OwedHops4.left (hops : OwedHops4 c₀ log st but) (same : SameHost4 st st') (left : Left4 st.q.owed st'.q.owed) :
    OwedHops4 c₀ (log ++ more) st' but := fun f inside four =>
  (hops f (left f inside four) four).imp_right (.imp_right
    fun ⟨t, chosen, fits⟩ => ⟨t, chosen.append, fits.of_host same takenIn_append⟩)

/-- An event that makes messages chooses their hops. -/
theorem OwedHops4.made (hops : OwedHops4 c₀ log st but) (same : SameHost4 st st')
    (owed : st'.q.owed = st.q.owed ++ owedMade e)
    (new : ∀ f ∈ owedMade e, Brings4 f → but f.bytes ∨
      (v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes)) ∨
      (∀ now ev taken, e ≠ .inHost now ev taken) ∧ ∃ t, ipNativeRoutedTime c₀ e = some t ∧
        HopOf4 c₀ (takenIn c₀ log) st f t) :
    OwedHops4 c₀ (log ++ [e]) st' but := by
  intro f inside four
  rw [owed, List.dropWhile_append] at inside
  replace inside : f ∈ st.q.owed.dropWhile Whole.laterFragment ∨ f ∈ owedMade e := by
    split at inside
    · exact .inr ((List.dropWhile_sublist _).subset inside)
    · exact List.mem_append.mp inside
  rcases inside with old | made
  · exact hops.left (st' := { st' with q := st.q }) ⟨same.addresses, same.routes, same.gateway⟩ (fun _ here _ => here)
      f old four
  · exact (new f made four).imp_right (.imp_right fun ⟨link, t, time, fits⟩ =>
      ⟨t, .made link made time, fits.of_host same takenIn_append⟩)

/-- A step that touches no IPv4 hop leaves the hops. -/
theorem OwedHops4.quiet (hops : OwedHops4 c₀ log st but) (step : IpNativeRoutedStep c₀ st e st')
    (leaves : e.touchesHops4 = false) : OwedHops4 c₀ (log ++ [e]) st' but :=
  have ⟨same, left⟩ := ipNativeRoutedStep_left4 leaves step
  hops.left same left

/-- The Redirect that the host reads is the route of its path, in the place of the router that it names. -/
def IpAdmissionView.InForce4 (view : IpAdmissionView) (paths : HostPaths) : Prop :=
  ∀ source destination tos gateway, view.redirect4 = some (source, destination, tos, gateway) →
    paths.route (PathKey.v4 source.val destination.val tos.val) =
      some ⟨PathKey.v4 source.val destination.val tos.val, natBytes 4 gateway.val,
        some (natBytes 4 view.router4.val)⟩

/-- The hop that the host reads from its own routes and the Redirect in force is its hop by the Redirects that came. `inForce`: the
Redirect in force is the route of its path. -/
theorem goesBy4_of_routed {c : Config} {router : U32} {redirect : Option (U32 × U32 × U8 × U32)} {src dst hop : U32} {tos : U8}
    (settings : c.gateway4 = st.gateway4) {paths : HostPaths} (learned : Learned4 came paths)
    (inForce : ∀ source destination tos gateway, redirect = some (source, destination, tos, gateway) →
      paths.route (PathKey.v4 source.val destination.val tos.val) =
        some ⟨PathKey.v4 source.val destination.val tos.val, natBytes 4 gateway.val,
          some (natBytes 4 router.val)⟩)
    (is : hop4Routed c st.addrs4 router redirect (selectRoute4 st.tried4 dst clock) src dst tos = some hop) :
    st.GoesBy4 c₀ came clock src dst tos (natBytes 4 hop.val) := by
  have plain : hop4WithStatic c st.addrs4 none (selectRoute4 st.tried4 dst clock) src dst tos = st.hop4 c₀ clock src dst tos := by
    unfold IpEvolvedState.hop4; rw [← settings]; rfl
  unfold hop4Routed at is
  simp only [plain] at is
  split at is
  · rename_i stands
    by_cases by_ : redirect = none ∨ st.hop4 c₀ clock src dst tos = some hop
    · exact .inl ⟨hop, by_.elim (fun none_ => by rwa [none_, plain] at is) id, rfl⟩
    · obtain ⟨set_, other⟩ := not_or.mp by_
      obtain ⟨⟨_, rd, _, rg⟩, rfl⟩ := Option.ne_none_iff_exists'.mp set_
      rw [← plain] at stands other
      unfold hop4WithStatic at is stands other
      cases near : direct4 (hostOf c st.addrs4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val)
          (natBytes 4 dst.val) <;> simp only [near, ↓reduceIte, Bool.false_eq_true] at is stands other
      · split at is
        · rename_i same
          obtain ⟨-, rfl, -⟩ := same
          obtain rfl : rg = hop := by unfold gatewayHop4 at is; grind
          obtain ⟨single, chain⟩ := learned.reached (inForce _ _ _ _ rfl)
          refine .inr ⟨?_, single, router, ?_, chain⟩
          · rw [← settings]; exact near
          · unfold staticOrDefault4 gatewayHop4 at stands
            unfold IpEvolvedState.router4
            rw [← settings]
            grind
        · exact absurd is other
      · exact absurd is other
  · exact .inl ⟨hop, is, rfl⟩

/-- For a source the host holds, `any_ip` does not matter. -/
theorem IpAdmissionView.goesBy4 {view : IpAdmissionView} (addresses : view.addresses4 = st'.addrs4)
    (routes : view.tried4 = st'.tried4) (settings : view.config.gateway4 = st'.gateway4)
    {paths : HostPaths} (learned : Learned4 came paths) (inForce : view.InForce4 paths)
    {bytes : List UInt8} (held : st'.holds4 (wireSource4 bytes) = true) {hop : U32} (is : view.hop4 clock bytes = some hop) :
    st'.GoesBy4 c₀ came clock (wireSource4 bytes) (wireDestination4 bytes) (wireTos4 bytes) (natBytes 4 hop.val) := by
  have own : takenDirect4 view.addresses4 (wireSource4 bytes) (wireDestination4 bytes) = false := by
    rw [addresses, takenDirect4, show (st'.addrs4.any fun c => decide (c.address = wireSource4 bytes)) = true from held]; rfl
  unfold IpAdmissionView.hop4 IpAdmissionView.nextHop4 at is
  rw [own, Bool.and_false, ite_eq_right Bool.false_ne_true, addresses, routes] at is
  exact goesBy4_of_routed settings learned inForce is

/-- A datagram to a group goes to the group. -/
theorem IpAdmissionView.hop4_group {view : IpAdmissionView} {bytes : List UInt8} (group : v4Dst bytes / 2 ^ 28 = 14) :
    view.hop4 clock bytes = some (wireDestination4 bytes) := by
  have to_ : multicast4 (natBytes 4 (wireDestination4 bytes).val) = true :=
    (multicast4_natBytes _).2 (by rw [wireDestination4_val]; exact group)
  have near : direct4 (hostOf view.config view.addresses4 ⟨[], [], []⟩ [] []) (natBytes 4 (wireSource4 bytes).val)
      (natBytes 4 (wireDestination4 bytes).val) = true := by simp [direct4, to_]
  simp [IpAdmissionView.hop4, IpAdmissionView.nextHop4, hop4WithStatic_direct near]

/-- The hop of a message checked again is the host's at the clock of the check. -/
theorem OwedHops4.again {view : IpAdmissionView} (hops : OwedHops4 c₀ log st but) (set_ : e.settingClock = some clock)
    (last : ∀ x ∈ log, ∀ time, ipMovesTo c₀ x = some time → time ≤ clock.val)
    (owed : st'.q.owed = recheckAll (view.recheckBoth clock) st.q.owed)
    (addresses : view.addresses4 = st'.addrs4) (routes : view.tried4 = st'.tried4)
    {paths : HostPaths} (learned : Learned4 (takenIn c₀ log) paths)
    (inForce : view.InForce4 paths) (settings : view.config.gateway4 = st'.gateway4) : OwedHops4 c₀ (log ++ [e]) st' but := by
  intro f inside four
  rw [owed] at inside
  obtain ⟨old, member, kept⟩ := recheckAll_behind
      (fun _ _ kept => laterFragment_bytes (congrArg Prod.fst (recheckBoth_owedWire kept))) inside
  have wire := recheckBoth_owedWire kept
  have bytes : f.bytes = old.bytes := congrArg Prod.fst wire
  obtain ⟨hop, hopIs, next⟩ : ∃ hop, view.hop4 clock f.bytes = some hop ∧
      f.nextHop = natBytes 4 hop.val := by
    unfold IpAdmissionView.recheckBoth at kept
    split at kept
    · unfold IpAdmissionView.recheck4 at kept
      split at kept
      · rw [ite_eq_right Bool.false_ne_true] at kept
        obtain ⟨hop, is, rfl⟩ := Option.map_eq_some_iff.mp kept; exact ⟨hop, is, rfl⟩
      · cases kept
    · unfold IpAdmissionView.recheck6 at kept
      split at kept
      · rename_i six
        have := six.2.1; have := four.version; unfold v6Version at *; rw [bytes] at *; omega
      · cases kept
  rcases hops old member ⟨bytes ▸ four.long, bytes ▸ four.version⟩ with
    here | ⟨group, -⟩ | ⟨_, chosen, -⟩
  · exact .inl (bytes ▸ here)
  · rw [← bytes] at group
    refine .inr (.inl ⟨group, ?_⟩)
    rw [IpAdmissionView.hop4_group group] at hopIs
    cases hopIs
    rw [next, wireDestination4_val]
  · exact .inr (.inr ⟨clock.val, chosen.again wire (.inr ⟨clock, set_, rfl, last⟩), fun t at_ held => by
      cases UScalar.eq_of_val_eq at_
      exact ⟨st'.default4, next ▸
        (IpAdmissionView.goesBy4 addresses routes settings learned inForce held hopIs).mono takenIn_append⟩⟩)

end IpLayerTop
