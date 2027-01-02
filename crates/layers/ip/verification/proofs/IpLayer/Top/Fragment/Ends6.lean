import IpLayer.Lemmas.SpecFields.ReplyLost
import IpLayer.Top.Fragment.HeldTurn6
import IpLayer.Top.Routed.Longest6
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.Room6

/-! # The packet put together from fragments ends with nothing for a transport

The rules still hold its reassembly, and one event ends that with the packet (`HeldAt.ends`). The host is silent about
the packet (`HeldAt.silent`), or the reassembly is dropped (`HeldAt.dropped`), or the message it asks for is lost
(`HeldAt.lost`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {now : U64} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {stx sty : IpEvolvedState}
  {k : Key} {entry : Reassembly} {p : List UInt8} {destination : U128}

/-- The reassembly that `stx` holds ends as `Last6` says, and the call leaves `s'`. No setting, address, route or
Redirect changes from `s` and `sty`, the states without it. -/
def Ended6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (now : U64)
    (address : TakenAddress) (stx sty : IpEvolvedState) (s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ∃ es st', Last6 mem c₀ h now address stx (hostIds s.host) .Done s' es st' ∧ st' = { sty with q := st'.q } ∧
    st'.q.paths.routes = sty.q.paths.routes ∧ st'.q.six = sty.q.six ∧ redirOf s'.host = redirOf s.host ∧
    s'.host.now = now

/-- Nothing more is owed. -/
theorem none_owed {owed more : List StackBoundary.Frame} (same : owed = owed ++ more)
    {goes : StackBoundary.Frame → Prop} : ∀ f ∈ more, goes f := by
  cases List.self_eq_append_right.mp same
  simp

/-- **The event `ev` about the packet `p` ends the reassembly**, after events that show nothing. `step` and `reason`
are from the state that still holds it. -/
theorem HeldAt.ends (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty)
    {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State} (quiet : Quiet6 mem c₀ h now s sty host q)
    (aged : q.aged = now.val) (to_ : destination6 p = natBytes 16 destination.val) {ev : Whole.Ev}
    {router : Option U128}
    (selected : ∀ gw, router = some gw →
      ∃ dst, LongestPrefixRoute6 (h.routes6.map toSpecRoute6) dst now.val (some gw.bv))
    (silent : ¬ ev.SetsHost) (ordinary : ¬ ev.Reconfig) (other : endsReasm4 ev = false) (ends : Ends6 now.val ev)
    (nothing : ipNativeRoutedUp c₀ (.evolved (.normal ev)) = [])
    (step : ∀ qx, WithHeld k entry qx q →
      TakenStep (hostConfigTaking (hostConfigWithStatic h.host none router) (sty.takenFor6 c₀ now p))
        (hostConfigWithStatic h.host none router) ipChoices qx ev q')
    (reason : ∀ qx, WithHeld k entry qx q → ({ sty with q := qx } : IpEvolvedState).hostConfig c₀ = h.host →
      Reasoned6 c₀ { sty with q := qx } (.evolved (.taken ev now (sty.takenFor6 c₀ now p) none router)))
    (goes : ∀ more, q'.owed = q.owed ++ more → ∀ f ∈ more,
      OrderedFirstHopWithStatic (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) h.routes4 h.routes6 q.paths now.val
        (if byteAt f.bytes 0 / 16 = 6 then key6 f.bytes else key4 f.bytes) f.nextHop)
    (left : RoutedAt mem c₀ h { s with host := host' } { sty with q := q' }) (redirect : redirOf host' = redirOf host)
    (clock : host'.now = now) (ids : hostIds host' = hostIds host) (routes : q'.paths.routes = q.paths.routes)
    (six : q'.six = q.six)
    (kept : router.isSome = true → ∀ lost no, ev ≠ .refused lost no := by first | exact nofun | exact fun _ _ _ => nofun) :
    Ended6 mem c₀ h now (sty.takenFor6 c₀ now p) stx sty s { s with host := host' } := by
  obtain ⟨before, run, between, -⟩ := quiet.first
  obtain ⟨stx0, ran, held0⟩ := held.run run between
  obtain ⟨qx, rfl⟩ : ∃ qx, stx0 = { sty with q := qx } := ⟨_, held0.same⟩
  have with_ := held0.held
  have state : qx = { q with reasm := qx.reasm, held := some k } := with_.state_eq
  have taken : ({ sty with q := qx } : IpEvolvedState).takenFor6 c₀ now p = sty.takenFor6 c₀ now p := by
    rw [state]; exact quiet.taken at_ now p
  have host_ : ({ sty with q := qx } : IpEvolvedState).hostConfig c₀ = h.host := by rw [state]; exact quiet.left.host
  have time : qx.aged = now.val := by rw [state]; exact aged
  have moved := routedEv_step (c₀ := c₀) (st := { sty with q := qx }) (router := router) to_ silent ordinary other
    (fun _ => .inl time.symm) (at_.longest6 selected)
    (by rw [taken, host_]; exact step qx with_)
    (by cases ev <;> first | rfl | exact ends.elim) kept
  rw [taken] at moved
  have rule : (routedEv ev now (sty.takenFor6 c₀ now p) router).rule = some (ev, sty.takenFor6 c₀ now p) := by
    rw [← taken]; exact routedEv_rule
  refine ⟨_, { sty with q := q' }, .inr (.inl ⟨rfl, left, before, _, ev, router, rfl, by rw [ids]; exact ran, between, ends,
    (routedEv_shows _ _ _ _).2.2.1.trans nothing, moved, ?_, ?_⟩), rfl, routes.trans quiet.same.1, six.trans quiet.same.2.1,
    redirect.trans quiet.redirect, clock⟩
  · have reason := reason qx with_ host_
    unfold Reasoned6 at reason ⊢
    rw [rule]
    simp only [routedEv_seen]
    exact reason
  · intro ev' address rule' more owed f inside
    cases rule.symm.trans rule'
    refine ⟨now.val, .inl ⟨time.symm, other⟩, ?_⟩
    rw [host_]
    dsimp only at owed ⊢
    rw [at_.routes4, at_.routes6, state, routedEv_seen]
    exact goes more (by rw [owed, state]) f inside

variable {group : Bool}

/-- **The host is silent about the packet**, for a reason to drop it or an error that needs no message. -/
theorem HeldAt.silent (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty) (clock : s.host.now = now)
    (aged : sty.q.aged = now.val) (done : Completes6 k entry p group)
    (to_ : destination6 p = natBytes 16 destination.val)
    (untaken : ∀ protocol position, ¬ Accepted6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p protocol position)
    (whole : ∀ position, ¬ Frag6Input (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p position)
    (why : Dropped6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) h.config.loopback p ∨
      NeedsNoMessage6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p) :
    Ended6 mem c₀ h now (sty.takenFor6 c₀ now p) stx sty s s :=
  held.ends at_ at_.quiet aged to_ (ev := .completeReasm6 k p group .none) (router := none) nofun (by not_sets_host)
    id rfl trivial rfl (fun _ with_ => takenStep_of_plain rfl (done.dropped with_
      (fun ⟨protocol, position, accepted, _⟩ => untaken protocol position accepted)
      (fun ⟨position, accepted⟩ => untaken 58 position accepted) fun position input => (whole position input).elim))
    (fun qx with_ host_ => by
      unfold Reasoned6
      dsimp only [IpNativeRoutedEv.rule]
      rw [host_, show released qx k = sty.q from with_.released]
      exact .inl (why.imp (fun dropped => by rw [at_.inv.loopback]; exact dropped) .inl))
    (fun _ owed => none_owed owed)
    at_ rfl clock rfl rfl rfl

/-- **The reassembly is dropped**: its packet is too long, or it asks for a message and the ring of owed messages is
full. -/
theorem HeldAt.dropped (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty)
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (quiet : Quiet6 mem c₀ h now s sty host q)
    (clock : host.now = now) (aged : q.aged = now.val) (to_ : destination6 p = natBytes 16 destination.val)
    (six : ∃ source destination ident, k = .v6 source destination ident)
    (why : (∃ n z, Finished entry n z ∧ 65535 < z.header.length - 40 + n) ∨
      ∃ full group, Completes6 k entry full group ∧
        Addressed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) full ∧
        Unroomed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) q full) :
    Ended6 mem c₀ h now (sty.takenFor6 c₀ now p) stx sty s { s with host } := by
  obtain ⟨n, z, finished, why⟩ : ∃ n z, Finished entry n z ∧ (65535 < z.header.length - 40 + n ∨
      ∃ body code, Reassembles entry.fragments n body ∧ ReassemblyEcn entry.fragments code ∧
        Addressed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) (rebuildEcn6 z body code) ∧
        Unroomed6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) q (rebuildEcn6 z body code)) := by
    rcases why with ⟨n, z, finished, long⟩ | ⟨_, _, ⟨n, z, body, code, -, -, -, finished, bytes, ecn, rfl, -⟩, rest⟩
    · exact ⟨n, z, finished, .inl long⟩
    · exact ⟨n, z, finished, .inr ⟨body, code, bytes, ecn, rest⟩⟩
  refine held.ends at_ quiet aged to_ (ev := .dropReasm6 k) (router := none) nofun (by not_sets_host) id rfl trivial rfl
    (fun qx with_ => takenStep_of_plain rfl ⟨entry, with_.mem, six, .inl ⟨n, z, finished, ?_⟩, with_.released.symm⟩)
    (fun qx with_ host_ => ?_) (fun _ owed => none_owed owed)
    quiet.left rfl clock rfl rfl rfl
  · refine why.imp (fun long => ⟨rfl, long⟩) fun ⟨body, code, bytes, ecn, addressed, full, asks⟩ =>
      ⟨by rw [with_.state_eq]; exact full, body, code, bytes, ecn, asks.imp ?_ ?_⟩
    · exact fun ⟨position, walk, formed, _⟩ => ⟨position, formed, addressed, walk⟩
    · exact fun ⟨e, stops⟩ => ⟨e, stops.1⟩
  · unfold Reasoned6
    dsimp only [IpNativeRoutedEv.rule, Told6]
    rw [host_]
    exact ⟨entry, with_.mem, .inr (.inr ⟨n, z, finished, why.imp_right fun ⟨body, code, bytes, ecn, _, full, asks⟩ =>
      ⟨body, code, bytes, ecn, by rw [with_.state_eq]; exact full, asks⟩⟩)⟩

/-- **The memory refused the octets of the message that the packet asks for**: an Echo Reply, or a Parameter Problem. The host is
`host'`. -/
theorem HeldAt.lost (held : HeldAt k entry stx sty) (at_ : RoutedAt mem c₀ h s sty)
    {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (quiet : Quiet6 mem c₀ h now s sty host q)
    (clock : host.now = now) (aged : q.aged = now.val) (to_ : destination6 p = natBytes 16 destination.val)
    (done : Completes6 k entry p group)
    (asks : Asks6 (hostConfigTaking h.host (sty.takenFor6 c₀ now p)) p)
    {len t : Nat} (short : len ≤ p.length + 48) {no : Machines.Storage.Refusal} {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (lost : MessageLost mem h.host host q now t false len host' no ring q []) :
    Ended6 mem c₀ h now (sty.takenFor6 c₀ now p) stx sty s { s with host := host' } := by
  have inv := lost.routed_inv (s := { s with host }) quiet.left.inv
  have asked := lost.asks short
  rw [lost.same] at inv ⊢
  obtain ⟨n, z, body, code, six, -, -, finished, bytes, ecn, rfl, -⟩ := done
  refine held.ends at_ quiet aged to_ (ev := .refused (.completed k) no) (router := none)
    (q' := { q with refused := q.refused ++ [no] }) nofun (by not_sets_host) id rfl trivial rfl
    (fun qx with_ => ?_)
    (fun qx with_ host_ => ⟨entry, n, z, body, code, with_.mem, finished, bytes, ecn, by
      obtain ⟨_, _, _, rfl⟩ := six; rw [host_]; exact asks⟩) (fun _ owed => none_owed owed)
    { quiet.left with inv } rfl clock rfl rfl rfl
  have loses := loses_completed6 (ch := ipChoices) with_.mem six finished bytes ecn (asks.control group) (no := no) (by
    rw [with_.state_eq]
    exact ⟨asked.1.mono (by simp [rebuildEcn6, rebuild, bytes.1]), asked.2.mono (by simp [rebuildEcn6, rebuild, bytes.1, Whole.State.kept, Whole.State.longest])⟩)
  have after := congrArg (fun q : Whole.State => { q with refused := q.refused ++ [no] }) with_.released
  exact after ▸ loses

end IpLayerTop
