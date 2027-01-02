import IpWork.Waits
import StackProofs.Acceptance.OnMemory
import StackProofs.Effect.Stack.ConfigureLoops
import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.link_layer
import FictionetLayerIp.Groups.Host_take_redirect4
import FictionetLayerIp.Groups.Host_holds4_loop
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Configured
import IpLayer.Lemmas.Host.StaticRouteLifetime
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # What the stack's configuration keeps of IP's host

The IPv4 address walk (`Stack.configure_loop1`, `Host.add4`), the route
installation (`install_routes`: `Host.clear_routes4`, `Host.add_route4`,
`Host.clear_routes6`, `Host.add_route6`) and `Ip.configured` keep IP's ICMP
queue, its configured IPv6 set and its address and route limits
(`KeepsLimits`); the walks leave at most the limits of IPv4 addresses and of
routes of each family (`Fits`). Putting the Redirect back and the IPv4
recheck change none of these but the queue, which only gets shorter. So both
rechecks of `Stack.configure` walk a queue no longer than the one it started
with, over tables within their limits (`KeepsQueue`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackWork.ConfigureFrames

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `h'` has `h`'s ICMP queue, its configured IPv6 set and its address and
route limits. -/
def KeepsLimits (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.icmp = h.icmp ∧ h'.address_limits = h.address_limits ∧ h'.route_limits = h.route_limits ∧
    h'.six = h.six

theorem KeepsLimits.refl (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    KeepsLimits h h := ⟨rfl, rfl, rfl, rfl⟩

theorem KeepsLimits.trans {a b c : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h1 : KeepsLimits a b) (h2 : KeepsLimits b c) : KeepsLimits a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

/-- At most the IPv6 route limit of IPv6 routes. -/
def Routes6Fit (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.routes6_len.val ≤ h.route_limits.2.val

/-- At most the IPv4 address limit of IPv4 addresses. -/
def Addresses4Fit (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.v4_len.val ≤ h.address_limits.1.val

/-- At most the IPv4 route limit of IPv4 routes. -/
def Routes4Fit (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.routes4_len.val ≤ h.route_limits.1.val

/-- `h'` has `h`'s counts of IPv4 addresses and of routes of each family. -/
def KeepsCounts (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.v4_len = h.v4_len ∧ h'.routes4_len = h.routes4_len ∧ h'.routes6_len = h.routes6_len

/-- `index + 1` after a room test: the count stays within the limit tested. -/
private theorem next_within {count limit next : Usize} (below : count.val < limit.val)
    (add : count + 1#usize = ok next) : next.val ≤ limit.val := by
  obtain ⟨n, hn, hv⟩ := Library.ok_of_spec (Usize.add_spec (x := count) (y := 1#usize)
    (by scalar_tac))
  rw [add] at hn
  obtain rfl := Result.ok_injective hn
  have : next.val = count.val + 1 := by rw [hv]; rfl
  omega

theorem add4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entry : fictionet_layer_ip.Cidr4) (added : Bool) (fit : Addresses4Fit host)
    (run : fictionet_layer_ip.Host.add4 mem host entry = ok (added, host')) :
    KeepsLimits host host' ∧ Addresses4Fit host' := by
  rw [IpEffect.add4_eq] at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fit⟩
  · rename_i room
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, add, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨valid, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have below : host.v4_len.val < host.address_limits.1.val := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
        scalar_tac
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, next_within below add⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, fit⟩

/-- The clock step changes the clock and the kept next hops alone. -/
theorem set_now_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (run : fictionet_layer_ip.Host.set_now mem host now = ok host') :
    KeepsLimits host host' ∧ KeepsCounts host host' := by
  obtain rfl := Library.ok_inj ((IpLayerHost.set_now_route_cache_eq mem host now).symm.trans run)
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem add_route4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (route : fictionet_layer_ip.routes.Route4) (added : Bool) (fit : Routes4Fit host)
    (run : fictionet_layer_ip.Host.add_route4 mem host now route = ok (added, host')) :
    KeepsLimits host host' ∧ Routes4Fit host' ∧ host'.v4_len = host.v4_len ∧
      host'.routes6_len = host.routes6_len := by
  unfold fictionet_layer_ip.Host.add_route4 at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  unfold Routes4Fit at fit ⊢
  rw [hrl] at fit
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨⟨rfl, rfl, hrl.symm, rfl⟩, fit, rfl, rfl⟩
  · rename_i room
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨⟨icmp, addresses, limits, six⟩, count4, routes4, routes6⟩ := set_now_keeps _ _ _ _ moved
    have below : host.routes4_len.val < lim4.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
      scalar_tac
    refine ⟨⟨icmp, addresses, limits.trans hrl.symm, six⟩, ?_, count4, routes6⟩
    rw [routes4, limits]
    exact next_within below add

theorem add_route6_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (route : fictionet_layer_ip.routes.Route6) (added : Bool) (fit : Routes6Fit host)
    (run : fictionet_layer_ip.Host.add_route6 mem host now route = ok (added, host')) :
    KeepsLimits host host' ∧ Routes6Fit host' ∧ host'.v4_len = host.v4_len ∧
      host'.routes4_len = host.routes4_len := by
  unfold fictionet_layer_ip.Host.add_route6 at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  unfold Routes6Fit at fit ⊢
  rw [hrl] at fit
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨⟨rfl, rfl, hrl.symm, rfl⟩, fit, rfl, rfl⟩
  · rename_i room
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, moved, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨⟨icmp, addresses, limits, six⟩, count4, routes4, routes6⟩ := set_now_keeps _ _ _ _ moved
    have below : host.routes6_len.val < lim6.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
      scalar_tac
    refine ⟨⟨icmp, addresses, limits.trans hrl.symm, six⟩, ?_, count4, routes4⟩
    rw [routes6, limits]
    exact next_within below add

theorem configured_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (run : fictionet_layer_ip.Ip.configured mem ip = ok ip') :
    KeepsLimits ip.host ip'.host ∧ KeepsCounts ip.host ip'.host := by
  obtain ⟨w, r⟩ := IpEffect.configured_to_run mem ip ip' run
  rw [r.outEq]
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem take_redirect4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (taken : Option fictionet_layer_ip.Redirect4)
    (run : fictionet_layer_ip.Host.take_redirect4 mem host now = ok (taken, host')) :
    KeepsLimits host host' := by
  unfold fictionet_layer_ip.Host.take_redirect4 at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run) <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact KeepsLimits.refl host

theorem take_redirect4_counts (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (taken : Option fictionet_layer_ip.Redirect4)
    (run : fictionet_layer_ip.Host.take_redirect4 mem host now = ok (taken, host')) :
    KeepsCounts host host' := by
  unfold fictionet_layer_ip.Host.take_redirect4 at run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run <;> obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run) <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl⟩

theorem keep_redirect4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (learned : Option fictionet_layer_ip.Redirect4)
    (run : fictionet_layer_ip.Host.keep_redirect4 mem host now learned = ok host') :
    KeepsLimits host host' ∧ KeepsCounts host host' := by
  have same : ∀ h, h = host → KeepsLimits host h ∧ KeepsCounts host h := by
    intro h e
    rw [e]
    exact ⟨KeepsLimits.refl host, rfl, rfl, rfl⟩
  unfold fictionet_layer_ip.Host.keep_redirect4 at run
  split at run
  · exact same _ (Result.ok_injective run).symm
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · exact same _ (Result.ok_injective run).symm
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · exact same _ (Result.ok_injective run).symm
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            split at run
            · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              split at run
              · exact same _ (Result.ok_injective run).symm
              · rw [← Result.ok_injective run]
                exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            · exact same _ (Result.ok_injective run).symm
      · exact same _ (Result.ok_injective run).symm
    · exact same _ (Result.ok_injective run).symm

variable {im : IpMemory}

/-- IP's host as the stack holds it. -/
abbrev StackHost (im : IpMemory) :=
  fictionet_layer_ip.Host im.M (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize) (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize) (Array fictionet_layer_ip.reasm.Slot 4#usize)
    im.Reassembly im.Messages im.MessageBytes
    (Array fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6 61#usize)

/-- **The IPv4 address walk keeps IP's queue and limits**, and stays within
the address limit. -/
theorem configure_loop1_keeps {addrs4 : Array fictionet_layer_ip.Cidr4 8#usize} {len4 kept count i : Usize}
    {host : StackHost im} {link rows} {r : StackHost im × _}
    (run : Stack.configure_loop1 lm.mem im.mem addrs4 len4 host link kept rows count i = ok r) (fit : Addresses4Fit host) :
    KeepsLimits host r.1 ∧ Addresses4Fit r.1 := by
  obtain ⟨host', link', rows', count'⟩ := r
  replace run := StackEffect.configure_loop1_rounds.mp run
  induction run with
  | done _ => exact ⟨.refl _, fit⟩
  | round _ _ _ _ add _ _ _ _ _ _ ih =>
    obtain ⟨keeps, fit1⟩ := add4_keeps _ _ _ _ _ fit add
    obtain ⟨rest, fit2⟩ := ih fit1
    exact ⟨keeps.trans rest, fit2⟩

theorem install_routes_loop0_keeps (now : U64) (routing : fictionet_layer_ip.given.Routing) :
    ∀ (host : StackHost im) (at_ : Usize) (r : StackHost im × _),
      install_routes_loop0 im.mem host now routing at_ = ok r → Routes4Fit host →
        KeepsLimits host r.1 ∧ Routes4Fit r.1 ∧ r.1.v4_len = host.v4_len := by
  apply install_routes_loop0.fixpoint_induct
    (motive := fun f => ∀ (host : StackHost im) (at_ : Usize) (r : StackHost im × _),
      f host at_ = ok r → Routes4Fit host →
        KeepsLimits host r.1 ∧ Routes4Fit r.1 ∧ r.1.v4_len = host.v4_len)
  · exact Loop.answers_admissible2 (fun (host : StackHost im) (at_ : Usize) (r : StackHost im × _) =>
      Routes4Fit host → KeepsLimits host r.1 ∧ Routes4Fit r.1 ∧ r.1.v4_len = host.v4_len)
  · intro f ih host at_ r run fit
    dsimp only at run
    split at run
    · obtain ⟨route, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, hadd, run⟩ := Library.bind_ok_inv run
      obtain ⟨k1, fit1, v1, -⟩ := add_route4_keeps _ host host1 now route added fit hadd
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨k2, fit2, v2⟩ := ih _ _ _ run fit1
      exact ⟨k1.trans k2, fit2, v2.trans v1⟩
    · rw [← Result.ok_injective run]
      exact ⟨KeepsLimits.refl host, fit, rfl⟩

theorem install_routes_loop1_keeps (now : U64) (a : Array fictionet_layer_ip.routes.Route6 8#usize) (n : Usize) :
    ∀ (host : StackHost im) (at_ : Usize) r,
      install_routes_loop1 im.mem host now a n at_ = ok r → Routes6Fit host →
        KeepsLimits host r ∧ Routes6Fit r ∧ r.v4_len = host.v4_len ∧
          r.routes4_len = host.routes4_len := by
  apply install_routes_loop1.fixpoint_induct
    (motive := fun f => ∀ (host : StackHost im) (at_ : Usize) r,
      f host at_ = ok r → Routes6Fit host →
        KeepsLimits host r ∧ Routes6Fit r ∧ r.v4_len = host.v4_len ∧
          r.routes4_len = host.routes4_len)
  · exact Loop.answers_admissible2 (fun (host : StackHost im) (at_ : Usize) r =>
      Routes6Fit host → KeepsLimits host r ∧ Routes6Fit r ∧ r.v4_len = host.v4_len ∧
        r.routes4_len = host.routes4_len)
  · intro f ih host at_ r run fit
    dsimp only at run
    split at run
    · obtain ⟨route, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, hadd, run⟩ := Library.bind_ok_inv run
      obtain ⟨k1, fit1, v1, r1⟩ := add_route6_keeps _ host host1 now route added fit hadd
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨k2, fit2, v2, r2⟩ := ih _ _ _ run fit1
      exact ⟨k1.trans k2, fit2, v2.trans v1, r2.trans r1⟩
    · rw [← Result.ok_injective run]
      exact ⟨KeepsLimits.refl host, fit, rfl, rfl⟩

/-- **The route installation keeps IP's queue and limits and its IPv4
addresses**, and leaves at most the route limit of routes of each family. -/
theorem install_routes_keeps (host host' : StackHost im) (now : U64) (routing : fictionet_layer_ip.given.Routing)
    (run : install_routes im.mem host now routing = ok host') :
    KeepsLimits host host' ∧ Routes4Fit host' ∧ Routes6Fit host' ∧ host'.v4_len = host.v4_len := by
  unfold install_routes at run
  obtain ⟨host1, h1, run⟩ := Library.bind_ok_inv run
  unfold fictionet_layer_ip.Host.clear_routes4 at h1
  obtain rfl := Result.ok_injective h1
  obtain ⟨t2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨k2, fit2, v2⟩ := install_routes_loop0_keeps now routing _ _ _ h2 (by unfold Routes4Fit; simp)
  obtain ⟨host3, h3, run⟩ := Library.bind_ok_inv run
  unfold fictionet_layer_ip.Host.clear_routes6 at h3
  obtain rfl := Result.ok_injective h3
  obtain ⟨k4, fit4, v4, r4⟩ :=
    install_routes_loop1_keeps now _ _ _ _ _ run (by unfold Routes6Fit; simp)
  refine ⟨⟨k4.1.trans k2.1, k4.2.1.trans k2.2.1, k4.2.2.1.trans k2.2.2.1,
    k4.2.2.2.trans k2.2.2.2⟩, ?_, fit4, v4.trans v2⟩
  unfold Routes4Fit
  rw [r4, k4.2.2.1]
  exact fit2

/-- What the second recheck of `configure` walks: a queue no longer than
`ip0`'s, with every message as short, under `ip0`'s address limits and configured IPv6 set, with at most
`ip0`'s IPv6 route limit of IPv6 routes. -/
def KeepsQueue {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip0 ip : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ip.host.icmp.len.val ≤ ip0.host.icmp.len.val ∧ fictionet_layer_ip.Counted.icmp.Icmp.Kept mem ip0.host.icmp ip.host.icmp ∧
    ip.host.address_limits = ip0.host.address_limits ∧ ip.host.six = ip0.host.six ∧
    ip.host.routes6_len.val ≤ ip0.host.route_limits.2.val

end StackWork.ConfigureFrames
