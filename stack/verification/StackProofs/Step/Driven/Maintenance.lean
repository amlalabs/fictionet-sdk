import StackProofs.Lemmas.Driven.DrainLinkUp
import StackProofs.Lemmas.Driven.Sync6
import StackProofs.Effect.Stack.PollMaintenanceNow
import StackProofs.Effect.Stack.Configure6

/-! # The driven step `maintenance`: `poll_maintenance_now`

`net` calls `Stack::poll_maintenance_now` (`net/src/iface.rs:429`, `:512`):
at the stack's time it expires IP's reassemblies that are due
(`ExpireKeeps`, bridge I1), pulls the link's notices into IP when the link
owes any or its timer is due (`drain_link_up`), and ends with `sync6`.

What the statement says that `Call.maintenance` as typed in D-K does not:
the step is the one whose `sync6` finds IPv6's configuration as it was
(the stack's `generation` unchanged). When the link's Neighbor Discovery
moved since the last `sync6` (a Router Advertisement delivered), this
`sync6` runs `configure6` and changes IP's host: that is Stage B, as for
`sync6Same` (`driven_step_tests.rs`,
`maintenance_runs_configure6_when_nd_moved`: the generation moves and
IP's IPv6 gateway with it). -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open Machines Machines.Calls

set_option autoImplicit false

namespace StackDriven

variable {R MB : Usize}

variable {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
variable {E₁ E₂ E₃ E₄ Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
variable {B₁ U₁ W₁ D₁ B₂ U₂ W₂ D₂ B₃ U₃ W₃ D₃ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
  {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
  {rd₁ : Reading B₁ U₁ W₁ D₁ (Took Frame Refusal)
    (Told ToIp fictionet_interface_packets.LinkAnswer Refusal)
    (Asked LinkReq fictionet_interface_packets.Taken fictionet_interface_packets.LinkCall)
    (Item Device Device)}
  {rd₂ : Reading B₂ U₂ W₂ D₂ (Took ToIp Refusal) (Told IpUp A₂ Refusal)
    (Asked IpReq (fictionet_core.layer.PairRefusal IpUp Unreachable) Q₂)
    (Item LinkReq fictionet_interface_packets.Taken)}
  {ipApi : Api (IpState R MB) Q₂ A₂}
  {b₁ b₂ : Nat} {back : Device → Frame → Prop} {bk₁ : fictionet_interface_packets.Taken → ToIp → Prop}
  {bk₂ : Unreachable → IpUp → Prop} {sz₀ : Device → Nat → Prop} {sz₁ : LinkReq → Nat → Prop}
  {sz₂ : IpReq → Nat → Prop}
variable {Rel₁ : LinkState → List E₁ → List LinkH → Prop}
  {Rel₂ : IpState R MB → List E₂ → List (IpEv Q₂ A₂) → Prop}
  {Rel₃ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow → List E₃ → List (TcpEv Q₃ X₃) → Prop}
  {Rel₄ : fictionet_layer_udp.Udp UX UM UP UR UAD → List E₄ → List (UdpEv Q₄ X₄) → Prop}

/-- **`poll_maintenance_now` returns** from a related state, given that
`configure6` returns (`Configure6Returns`, Stage B's: the final `sync6`
runs it when IPv6's configuration moved). -/
theorem maintenance_returns
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (ex : ExpireKeeps r₂ Rel₂) (ends : PullsEnd Rel₁)
    (c6 : ∀ st : Stack R MB, ∃ r, Stack.configure6 st = ok r)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) :
    ∃ st', Stack.poll_maintenance_now s.stack = ok st' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, rel₁, rel₂, -, -, -, own⟩ := hrel
  rw [StackEffect.poll_maintenance_now_eq]
  refine bind_ex (a := s.stack.ip.reasm.earliest) rfl ?_
  obtain ⟨i1, hi1, m₂, k₂, rel₂'⟩ : ∃ i1, (if s.stack.ip.reasm.earliest ≤ s.stack.last_now
      then fictionet_layer_ip.Ip.expire (ipMem R MB) s.stack.ip s.stack.last_now else ok s.stack.ip) = ok i1 ∧
      ∃ m₂ k₂, Rel₂ i1 m₂ k₂ := by
    split
    · obtain ⟨s', es, e, rel', -⟩ := ex s.stack.last_now rel₂ own.ip_clock
      exact ⟨s', e, _, _, rel'⟩
    · exact ⟨_, rfl, _, _, rel₂⟩
  refine bind_ex hi1 ?_
  split
  · obtain ⟨r, drun⟩ := drain_returns hl hi ends s.stack.last_now s.stack.link_failed
      rel₁ rel₂'
    obtain ⟨st1, hst1⟩ := drain_link_up_returns (st := { s.stack with ip := i1 }) drun
    refine bind_ex hst1 ?_
    obtain ⟨⟨c, st2⟩, hs⟩ := sync6_returns (c6 st1)
    exact bind_ex hs ⟨st2, rfl⟩
  · refine bind_ex rfl ?_
    obtain ⟨⟨c, st2⟩, hs⟩ := sync6_returns (c6 { s.stack with ip := i1 })
    exact bind_ex hs ⟨st2, rfl⟩

/-- **The step `maintenance`.** From a related state, `poll_maintenance_now`
whose `sync6` finds IPv6's configuration as it was keeps the relation:
IP's log grows by its expiry's events and its arrivals of the link's
notices, the link's by its pulls, at the clock each reads at the stack's
time; nothing crosses the outer sides. -/
theorem maintenance_keeps
    (hl : Machines.Calls.MeetsRfc linkTakes linkApi r₁ rd₁ b₁ back bk₁ Rel₁ sz₁ sz₀)
    (hi : Machines.Calls.MeetsRfc (ipTakes R MB) ipApi r₂ rd₂ b₂ bk₁ (pairBack bk₂) Rel₂ sz₂ sz₁)
    (lo : LinkOwn r₁ Rel₁) (io : IpOwn r₂ Rel₂) (ex : ExpireKeeps r₂ Rel₂)
    {s : State R MB M Bf Rn Rw Ow UX UM UP UR UAD} {g : List (Part E₁ E₂ E₃ E₄)}
    {H : List (DrivenEv Q₃ X₃ Q₄ X₄)} (hrel : Rel Rel₁ Rel₂ Rel₃ Rel₄ s g H) {st' : Stack R MB}
    (run : Stack.poll_maintenance_now s.stack = ok st') (same : st'.generation = s.stack.generation) :
    ∃ H', StackWithin r₁ r₂ r₃ r₄ (Rel Rel₁ Rel₂ Rel₃ Rel₄) g s.stack.last_now
      { s with stack := st' } H' ∧ Crossed .quiet H H' := by
  obtain ⟨h₁, h₂, hp, h₃, h₄, o₁, o₂, o₃, o₄, j, own⟩ := rel_holds (r₁ := r₁) (r₂ := r₂)
    (r₃ := r₃) (r₄ := r₄) hrel s.stack.last_now
  rw [StackEffect.poll_maintenance_now_eq] at run
  obtain ⟨w, hw, run⟩ := Library.bind_ok_inv run
  obtain ⟨i1, hi1, run⟩ := Library.bind_ok_inv run
  obtain ⟨st1, hst1, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨c, st2⟩, hsync, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  -- IP's reassemblies that are due.
  obtain ⟨m₂, o₂', ik₁⟩ : ∃ m₂, Holds Rel₂ r₂ (middles g) s.stack.last_now i1 m₂ h₂ ∧
      IpKeeps s.stack.ip i1 s.stack.last_now := by
    split at hi1
    · obtain ⟨s', es, e, rel', at', on'⟩ := ex s.stack.last_now o₂.1 own.ip_clock
      obtain rfl := Library.ok_inj (e.symm.trans hi1)
      exact ⟨_, o₂.grow rel' at' on', io.holds o₂ (o₂.grow rel' at' on')⟩
    · obtain rfl := Library.ok_inj hi1
      exact ⟨_, o₂, IpKeeps.refl _ _⟩
  -- The link's notices.
  obtain ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', lk, ik, last, gen, due⟩ : ∃ (n₁ : List E₁) (n₂ : List E₂)
      (k₁ : List LinkH) (k₂ : List (IpEv Q₂ A₂)),
      Holds Rel₁ r₁ (bottoms g) s.stack.last_now st1.link n₁ k₁ ∧
      Holds Rel₂ r₂ (middles g) s.stack.last_now st1.ip n₂ k₂ ∧
      Joins upRouted fictionet_layer_tcp.PROTOCOL fictionet_layer_udp.PROTOCOL k₁ k₂ hp h₃ h₄ H ∧
      LinkKeeps s.stack.link st1.link s.stack.last_now ∧ IpKeeps s.stack.ip st1.ip s.stack.last_now ∧
      st1.last_now = s.stack.last_now ∧ st1.generation = s.stack.generation ∧
      st1.link_due.val = min st1.link.due.val st1.link.arp_due.val := by
    split at hst1
    · obtain ⟨r, drun, est, due⟩ := drain_link_up_run hst1
      obtain ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', -, lk, ik⟩ :=
        drain_run_keeps hl hi lo io (T := s.stack.last_now) (fun _ _ _ => True)
          (fun _ _ _ _ _ => trivial) drun o₁ o₂' j trivial
      have e₁ : st1.link = r.1 := by rw [est]
      have e₂ : st1.ip = r.2.1 := by rw [est]
      have e₃ : st1.last_now = s.stack.last_now := by rw [est]
      have e₄ : st1.generation = s.stack.generation := by rw [est]
      rw [e₁, e₂]
      exact ⟨n₁, n₂, k₁, k₂, q₁, q₂, j', lk, ik₁.trans ik, e₃, e₄, due⟩
    · obtain rfl := Library.ok_inj hst1
      exact ⟨_, _, _, _, o₁, o₂', j, LinkKeeps.refl _ _, ik₁, rfl, rfl, own.link_due⟩
  -- `sync6` found IPv6's configuration as it was.
  cases c with
  | true =>
    exfalso
    obtain ⟨moved, hconf⟩ := sync6_true hsync
    obtain ⟨-, -, _, _, -, -, -, -, -, -, -, -, g6, -⟩ :=
      StackDifftest.configure6_queue_clock st1 st2 (ipMem_laws (R := R) (MB := MB)) hconf
    exact moved (g6.symm.trans (same.trans gen.symm))
  | false =>
    obtain rfl := sync6_false hsync
    exact ⟨H, within_of_holds q₁ q₂ o₃ o₄ j'
      (own_of_keeps own lk ik last rfl due), rfl, rfl⟩

end StackDriven
