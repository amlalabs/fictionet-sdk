import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Admission.OwedHop4
import IpLayer.Top.Runs.LeftHops4

/-! # When the next hop of an owed IPv4 message was chosen

IP chooses the next hop of a message it owes when it makes the message, and again when a caller changes its addresses,
its routes or `any_ip`. `OwedHops4` says so of a log with no Redirect: every hop is the host's own, at the time of one of
these events. -/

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

/-- At `t` the event `late` chose next hops: it makes messages at that time, or it is a change of the settings with
that clock, no earlier than any event of `before`. -/
def ChoosesAt (c₀ : Config) (before : List IpNativeRoutedEv) (late : IpNativeRoutedEv) (t : U64) : Prop :=
  ipNativeRoutedTime c₀ late = some t.val ∨
    late.settingClock = some t ∧ ∀ e ∈ before, ∀ time, ipNativeRoutedTime c₀ e = some time → time ≤ t.val

/-- The log makes the message `f`, and an event from there on chose next hops at `t`. -/
def ChosenAt (c₀ : Config) (log : List IpNativeRoutedEv) (f : StackBoundary.Frame) (t : U64) : Prop :=
  ∃ before e after done late rest, log = before ++ e :: after ∧ (∃ g ∈ owedMade e, owedWire g = owedWire f) ∧
    e :: after = done ++ late :: rest ∧ ChoosesAt c₀ (before ++ done) late t

/-- The next hop of `f` is the host's at `t` with one of its default routes in use, if `f` is from an address the host
holds. Which one was in use then the state does not say: a router that did not answer is passed over later. -/
def HopOf4 (c₀ : Config) (st : IpEvolvedState) (f : StackBoundary.Frame) (t : U64) : Prop :=
  st.holds4 (wireSource4 f.bytes) = true → ∃ first hop, { st with default4 := first }.hop4 c₀ t f.bytes = some hop ∧
    f.nextHop = natBytes 4 hop.val

/-- An owed IPv4 message goes to the group it names, or to the host's next hop at a time when one was chosen. -/
def OwedHops4 (c₀ : Config) (log : List IpNativeRoutedEv) (st : IpEvolvedState) : Prop :=
  ∀ f ∈ st.q.owed, Owed4 f →
    (v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes)) ∨ ∃ t, ChosenAt c₀ log f t ∧ HopOf4 c₀ st f t

variable {c₀ : Config} {log more : List IpNativeRoutedEv} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
  {f f' : StackBoundary.Frame} {t : U64}

theorem ChosenAt.append (chosen : ChosenAt c₀ log f t) : ChosenAt c₀ (log ++ more) f t := by
  obtain ⟨before, e, after, done, late, rest, rfl, made, split, at_⟩ := chosen
  exact ⟨before, e, after ++ more, done, late, rest ++ more, by simp, made, by
    rw [← List.cons_append, split]; simp, at_⟩

/-- The event that makes the message chose its hop. -/
theorem ChosenAt.made (made : f ∈ owedMade e) (time : ipNativeRoutedTime c₀ e = some t.val) :
    ChosenAt c₀ (log ++ [e]) f t :=
  ⟨log, e, [], [], e, [], rfl, ⟨f, made, rfl⟩, rfl, .inl time⟩

/-- A change of the settings chose it again. -/
theorem ChosenAt.again {old : U64} (chosen : ChosenAt c₀ log f old) (same : owedWire f' = owedWire f)
    (clock : e.settingClock = some t)
    (last : ∀ x ∈ log, ∀ time, ipNativeRoutedTime c₀ x = some time → time ≤ t.val) :
    ChosenAt c₀ (log ++ [e]) f' t := by
  obtain ⟨before, x, after, _, _, _, rfl, ⟨g, made, wire⟩, -, -⟩ := chosen
  exact ⟨before, x, after ++ [e], x :: after, e, [], by simp, ⟨g, made, wire.trans same.symm⟩, rfl, .inr ⟨clock, last⟩⟩

theorem HopOf4.of_host (fits : HopOf4 c₀ st f t) (same : SameHost4 st st') : HopOf4 c₀ st' f t := by
  obtain ⟨addresses, routes, gateway⟩ := same
  simpa only [HopOf4, IpEvolvedState.holds4, IpEvolvedState.hop4, IpEvolvedState.tried4, addresses, routes, gateway]
    using fits

/-- A first hop for a message, the host counting `address` as its own if it does not hold it. -/
theorem HopOf4.of_first {address : TakenAddress} (routes : DefaultRoutes4 st) (long : 20 ≤ f.bytes.length)
    (own : ∀ a, st.holds4 a = true → address.names4 (natBytes 4 a.val) = false)
    (first : OrderedFirstHopWithStatic (hostConfigTaking (st.hostConfig c₀) address) st.tried4 st.tried6 st.q.paths
      t.val (Whole.key4 f.bytes) f.nextHop) : HopOf4 c₀ st f t :=
  fun held => ⟨st.default4, first.hop4 long routes (own _ held)⟩

/-- Events that leave the messages and the host's IPv4 side leave the hops. -/
theorem OwedHops4.left (hops : OwedHops4 c₀ log st) (same : SameHost4 st st') (left : Left4 st.q.owed st'.q.owed) :
    OwedHops4 c₀ (log ++ more) st' := fun f inside four =>
  (hops f (left f inside four) four).imp_right fun ⟨t, chosen, fits⟩ => ⟨t, chosen.append, fits.of_host same⟩

/-- An event that makes messages chooses their hops. -/
theorem OwedHops4.made (hops : OwedHops4 c₀ log st) (same : SameHost4 st st')
    (owed : st'.q.owed = st.q.owed ++ owedMade e)
    (new : ∀ f ∈ owedMade e, Owed4 f → (v4Dst f.bytes / 2 ^ 28 = 14 ∧ f.nextHop = natBytes 4 (v4Dst f.bytes)) ∨
      ∃ t : U64, ipNativeRoutedTime c₀ e = some t.val ∧ HopOf4 c₀ st f t) : OwedHops4 c₀ (log ++ [e]) st' := by
  intro f inside four
  rw [owed] at inside
  rcases List.mem_append.mp inside with old | made
  · exact hops.left (st' := { st' with q := st.q }) ⟨same.addresses, same.routes, same.gateway⟩ (fun _ here _ => here) f old four
  · exact (new f made four).imp_right fun ⟨t, time, fits⟩ => ⟨t, .made made time, fits.of_host same⟩

/-- A step that touches no IPv4 hop leaves the hops. -/
theorem OwedHops4.quiet (hops : OwedHops4 c₀ log st) (step : IpNativeRoutedStep c₀ st e st')
    (leaves : e.touchesHops4 = false) : OwedHops4 c₀ (log ++ [e]) st' :=
  have ⟨same, left⟩ := ipNativeRoutedStep_left4 leaves step
  hops.left same left

theorem OwedHops4.quiet_run {es : List IpNativeRoutedEv} (hops : OwedHops4 c₀ log st)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (leave : es.any (·.touchesHops4) = false) :
    OwedHops4 c₀ (log ++ es) st' := by
  induction run with
  | nil same => subst same; rwa [List.append_nil]
  | snoc _ step ih =>
    rw [List.any_append, Bool.or_eq_false_iff, List.any_cons, List.any_nil, Bool.or_false] at leave
    rw [← List.append_assoc]
    exact (ih leave.1).quiet step leave.2

/-- For a source the host holds, `any_ip` does not matter. -/
theorem IpAdmissionView.hop4_held {view : IpAdmissionView} (addresses : view.addresses4 = st'.addrs4)
    (routes : view.tried4 = st'.tried4) (free : view.redirect4 = none)
    (settings : view.config.gateway4 = st'.gateway4) {bytes : List UInt8}
    (held : st'.holds4 (wireSource4 bytes) = true) : view.hop4 t bytes = st'.hop4 c₀ t bytes := by
  have own : takenDirect4 view.addresses4 (wireSource4 bytes) (wireDestination4 bytes) = false := by
    rw [addresses, takenDirect4, show (st'.addrs4.any fun c => decide (c.address = wireSource4 bytes)) = true from held]; rfl
  unfold IpAdmissionView.hop4 IpAdmissionView.nextHop4 IpEvolvedState.hop4
  rw [own, Bool.and_false, ite_eq_right Bool.false_ne_true, addresses, routes, free, ← settings]
  rfl

/-- A datagram to a group goes to the group. -/
theorem IpAdmissionView.hop4_group {view : IpAdmissionView} {bytes : List UInt8} (group : v4Dst bytes / 2 ^ 28 = 14) :
    view.hop4 t bytes = some (wireDestination4 bytes) := by
  have to_ : multicast4 (natBytes 4 (wireDestination4 bytes).val) = true :=
    (multicast4_natBytes _).2 (by rw [wireDestination4_val]; exact group)
  have near : direct4 (hostOf view.config view.addresses4 ⟨[], []⟩ [] []) (natBytes 4 (wireSource4 bytes).val)
      (natBytes 4 (wireDestination4 bytes).val) = true := by simp [direct4, to_]
  unfold IpAdmissionView.hop4 IpAdmissionView.nextHop4 hop4WithStatic
  rw [near]; exact ite_self _

/-- The hop of a message checked again is the host's at the clock of the check. -/
theorem OwedHops4.again {view : IpAdmissionView} (hops : OwedHops4 c₀ log st) (clock : e.settingClock = some t)
    (last : ∀ x ∈ log, ∀ time, ipNativeRoutedTime c₀ x = some time → time ≤ t.val)
    (owed : st'.q.owed = st.q.owed.filterMap (view.recheckBoth t))
    (addresses : view.addresses4 = st'.addrs4) (routes : view.tried4 = st'.tried4) (free : view.redirect4 = none)
    (settings : view.config.gateway4 = st'.gateway4) : OwedHops4 c₀ (log ++ [e]) st' := by
  intro f inside four
  rw [owed] at inside
  obtain ⟨old, member, kept⟩ := List.mem_filterMap.mp inside
  have wire := recheckBoth_owedWire kept
  have bytes : f.bytes = old.bytes := congrArg Prod.fst wire
  obtain ⟨same, hop, hopIs, next⟩ : old.nextHop.length = 4 ∧ ∃ hop, view.hop4 t f.bytes = some hop ∧
      f.nextHop = natBytes 4 hop.val := by
    unfold IpAdmissionView.recheckBoth at kept
    split at kept
    · rename_i same
      unfold IpAdmissionView.recheck4 at kept
      split at kept
      · obtain ⟨hop, is, rfl⟩ := Option.map_eq_some_iff.mp kept; exact ⟨same, hop, is, rfl⟩
      · cases kept
    · unfold IpAdmissionView.recheck6 at kept
      split at kept
      · rename_i six
        have := six.2.1; have := four.version; unfold v6Version at *; rw [bytes] at *; omega
      · cases kept
  rcases hops old member ⟨same, bytes ▸ four.long, bytes ▸ four.version⟩ with ⟨group, -⟩ | ⟨_, chosen, -⟩
  · rw [← bytes] at group
    refine .inl ⟨group, ?_⟩
    rw [IpAdmissionView.hop4_group group] at hopIs
    cases hopIs
    rw [next, wireDestination4_val]
  · exact .inr ⟨t, chosen.again wire clock last, fun held =>
      ⟨st'.default4, hop, (IpAdmissionView.hop4_held addresses routes free settings held).symm.trans hopIs, next⟩⟩

end IpLayerTop
