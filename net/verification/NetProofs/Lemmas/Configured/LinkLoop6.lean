import NetProofs.Lemmas.Configured.LinkCalls
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.ConfigureLoop3Keeps
import StackProofs.Effect.Stack.DrainLinkUpLoopKeeps
import LinkLayer.Effect.Discovery.RequestNow

/-! # `configure`'s IPv6 loops and the drain of owed notices, on the link

`Stack::configure` installs each IPv6 address with `request` at the stack's
clock (`configure_loop2`), withdraws with `request` each own address
missing from the list (`configure_loop3`), and `drain_link_up` pulls the
notices the link owes. While the link's clock is the stack's, each
`request` is a call at the link's own clock, so a relation that meets the
spec keeps `Held` through both loops; `pull` keeps it too. `request` never
moves the link's clock. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

variable {R : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev → LinkDriven.Crossed → Prop}

/-- `request` at the link's own clock keeps `Held` and the clock. -/
theorem held_request_at (meets : Meets R) {s s' : LinkLayerState.ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest} (held : Held R s ∧ s.now = now)
    (run : fictionet_layer_link.discovery.Link.request LinkLayerState.Mem s now rq = ok s') :
    Held R s' ∧ s'.now = now := by
  obtain ⟨held, clock⟩ := held
  subst clock
  exact ⟨held_request meets held run, LinkEffect.request_now run⟩

/-- The IPv6 install loop from `j` keeps a property of the link that every
unicast install at `now` keeps (`Held` and the clock, for one). -/
theorem loop6_install {P : LinkLayerState.ArrayLink → Prop} {now : U64}
    (step : ∀ {s s' : LinkLayerState.ArrayLink} {a : U128}, P s →
      fictionet_layer_link.discovery.Link.request LinkLayerState.Mem s now
        (.Install a false none none) = ok s' → P s')
    (addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize) (len6 : Usize) :
    ∀ (k : Nat) (link link' : LinkLayerState.ArrayLink) (j : Usize), len6.val - j.val = k →
      P link → Stack.configure_loop2 addrs6 now len6 link j = ok link' → P link' := by
  intro k
  induction k with
  | zero =>
    intro link link' j hk held run
    have stop : ¬ (j < len6) := by
      intro lt
      have : j.val < len6.val := lt
      omega
    rw [StackEffect.configure_loop2_eq, ite_eq_right stop] at run
    cases Library.ok_inj run
    exact held
  | succ k ih =>
    intro link link' j hk held run
    have go : j < len6 := by
      show j.val < len6.val
      omega
    rw [StackEffect.configure_loop2_eq, ite_eq_left go] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨link1, installed, run⟩ := Library.bind_ok_inv run
    obtain ⟨j1, inc, run⟩ := Library.bind_ok_inv run
    have next : j1.val = j.val + 1 := by
      obtain ⟨n, hn, hnv⟩ := Library.ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      rw [hn] at inc
      cases Library.ok_inj inc
      simpa using hnv
    exact ih link1 link' j1 (by omega) (step held installed) run

/-- The IPv6 withdrawal loop keeps `Held` and the clock. -/
theorem loop6_withdraw (meets : Meets R) (addrs6 : Std.Array fictionet_layer_ip.Cidr6 8#usize)
    (now : U64) (len6 : Usize) (link : LinkLayerState.ArrayLink) (at_ : Usize) {res}
    (run : Stack.configure_loop3 addrs6 now len6 link at_ = ok res)
    (held : Held R link ∧ link.now = now) :
    ∃ link', (Held R link' ∧ link'.now = now) ∧ res = StackEffect.loop3Fields link' :=
  StackEffect.configure_loop3_keeps addrs6 now len6 (fun s => Held R s ∧ s.now = now)
    (fun _ _ _ held run => held_request_at meets held run) link at_ res run held

/-- The drain of owed notices keeps `Held`. -/
theorem drain_held {RA MB : Usize} (meets : Meets R) (now : U64) (l : LinkLayerState.ArrayLink)
    (i : StackEffect.StackIp RA MB) (b done : Bool)
    {res : LinkLayerState.ArrayLink × StackEffect.StackIp RA MB × Bool}
    (run : Stack.drain_link_up_loop l i b now done = ok res) (held : Held R l) : Held R res.1 :=
  StackEffect.drain_link_up_loop_keeps now (Held R)
    (fun _ _ _ held run => held_pull meets held run) l i b done res run held

end NetConfigured
