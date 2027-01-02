import IpLayer.Lemmas.MessageLost
import IpLayer.Top.Routed.Arrival6
import IpLayer.Top.Routed.Room6

/-! # The answer to an IPv6 packet whose octets the memory refused

`Quiet6.loses`: the packet is taken in by one event of the rules, which says that its answer is lost. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {now : U64} {c₀ : Config} {h : Hosted} {s s0 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState}
  {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {p : List UInt8} {destination : U128}

/-- The learned path MTUs age before a packet to an address that the host takes in. -/
theorem Quiet6.ages_for (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st)
    (clock : h.routes6 = [] ∨ host.now = now) (to_ : destination6 p = natBytes 16 destination.val) :
    ∃ q', Quiet6 mem c₀ h now s st host q' ∧ OnlyAged q q' ∧ ((st.takenFor6 c₀ now p).v6.isSome = true → now.val = q'.aged) := by
  obtain ⟨after, q', run', between', still, later, aged, here⟩ := quiet.left.ages_for (p := p) clock to_
  obtain ⟨before, run, between, first⟩ := quiet.first
  refine ⟨q', ⟨here, ⟨before ++ after, run.append run', fun e member => (List.mem_append.mp member).elim (between e) (between' e), ?_⟩,
    quiet.redirect, quiet.idle, by rw [later]; exact quiet.same⟩, later, by rwa [quiet.taken at_] at aged⟩
  exact still.elim (fun ⟨none_, _⟩ => first.imp_left fun same => by rw [same, none_]; rfl) .inr

/-- **The memory refused the octets of the answer** to the control message `p`, and the host is `host'`. -/
theorem Quiet6.loses (quiet : Quiet6 mem c₀ h now s st host q) (at_ : RoutedAt mem c₀ h s st)
    (redirect : redirOf s.host = redirOf s0.host) (idle : (hostIds s0.host).Idle (hostIds s.host))
    (clock : h.routes6 = [] ∧ host.now = s0.host.now ∨ host.now = now) (group : Bool)
    (to_ : destination6 p = natBytes 16 destination.val)
    (aged : (st.takenFor6 c₀ now p).v6.isSome = true → now.val = q.aged)
    (asked : Asks6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) p)
    {len : Nat} (short : len ≤ p.length + 48) {no : Machines.Storage.Refusal} {t : Nat}
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (lost : MessageLost mem h.host host q now t false len host' no ring q []) :
    Answered6 mem c₀ h now s0 st (.refused (.answer (.input (.ipv6 p group))) no) (st.takenFor6 c₀ now p) none { st with q }
      { s with host := host' } { st with q := { q with refused := q.refused ++ [no] } } := by
  have inv := lost.routed_inv (s := { s with host }) quiet.left.inv
  rw [lost.same] at inv ⊢
  have taken := quiet.taken at_ now p
  have moved := routedEv_step (c₀ := c₀) (st := { st with q }) (router := none)
    (ev := .refused (.answer (.input (.ipv6 p group))) no) (q := { q with refused := q.refused ++ [no] }) to_
    (by not_sets_host) id rfl (by rw [taken]; rintro (some_ | none_); exacts [.inl (aged some_), by cases none_]) nofun
    (by rw [taken, quiet.left.host]; exact ⟨asked.control group, (lost.asks short).1, (lost.asks short).2, rfl⟩)
  rw [taken] at moved
  obtain ⟨before, run, between, first⟩ := quiet.first
  refine {
    first := ⟨before, run.after idle, between, ?_⟩
    step := ⟨moved, ?_, .of_no_more le_rfl⟩
    left := { quiet.left with inv }
    same := ⟨rfl, quiet.same⟩
    redirect := quiet.redirect.trans redirect }
  · refine first.elim (fun none_ => clock.imp_left fun ⟨routes, same⟩ => ⟨routes, same, none_, ?_, (routedEv_shows _ _ _ _).2.2.2.2⟩) .inr
    exact congrArg (·.q.aged) (IpLayerExpire.runs_nil_eq run.runs none_ : ({ st with q } : IpEvolvedState) = st)
  · unfold Reasoned6
    rw [← taken, routedEv_rule, taken, quiet.left.host]
    simp only [routedEv_seen]
    exact asked

end IpLayerTop
