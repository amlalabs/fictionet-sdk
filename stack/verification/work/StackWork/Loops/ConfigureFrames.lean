import FictionetStack.Groups.Stack_configure_loop0
import FictionetStack.Groups.link_layer
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Configured
import CoreProofs.Lemmas.Loop.Admissible
import Library

/-! # What the stack's configuration keeps of IP's host

The IPv4 address walk (`Stack.configure_loop1`, `Host.add4`), the route
installation (`install_routes`: `Host.clear_routes4`, `Host.add_route4`,
`Host.clear_routes6`, `Host.add_route6`) and `Ip.configured` keep IP's ICMP
queue and its address and route limits (`KeepsLimits`); the route
installation leaves at most the IPv6 route limit of IPv6 routes. So the IP
`Stack.configure` hands `Ip.configure6` revalidates the queue it started
with, over at most its route limit of IPv6 routes. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackWork.ConfigureFrames

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `h'` has `h`'s ICMP queue and its address and route limits. -/
def KeepsLimits (h h' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h'.icmp = h.icmp ∧ h'.address_limits = h.address_limits ∧ h'.route_limits = h.route_limits

theorem KeepsLimits.refl (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    KeepsLimits h h := ⟨rfl, rfl, rfl⟩

theorem KeepsLimits.trans {a b c : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (h1 : KeepsLimits a b) (h2 : KeepsLimits b c) : KeepsLimits a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

/-- At most the IPv6 route limit of IPv6 routes. -/
def Routes6Fit (h : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  h.routes6_len.val ≤ h.route_limits.2.val

theorem add4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entry : fictionet_layer_ip.Cidr4) (added : Bool)
    (run : fictionet_layer_ip.Host.add4 mem host entry = ok (added, host')) :
    KeepsLimits host host' := by
  rw [IpEffect.add4_eq] at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨valid, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl⟩

theorem add_route4_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (route : fictionet_layer_ip.routes.Route4) (added : Bool)
    (run : fictionet_layer_ip.Host.add_route4 mem host route = ok (added, host')) :
    KeepsLimits host host' := by
  unfold fictionet_layer_ip.Host.add_route4 at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, hrl.symm⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, hrl.symm⟩

theorem add_route6_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host host' : fictionet_layer_ip.Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (route : fictionet_layer_ip.routes.Route6) (added : Bool)
    (fit : Routes6Fit host)
    (run : fictionet_layer_ip.Host.add_route6 mem host route = ok (added, host')) :
    KeepsLimits host host' ∧ Routes6Fit host' := by
  unfold fictionet_layer_ip.Host.add_route6 at run
  obtain ⟨⟨places, back⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨⟨rfl, rfl, hrl.symm⟩, ?_⟩
    unfold Routes6Fit at fit ⊢
    rw [hrl] at fit
    exact fit
  · rename_i room
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    refine ⟨⟨rfl, rfl, hrl.symm⟩, ?_⟩
    have below : host.routes6_len.val < lim6.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at room
      scalar_tac
    have value := (Library.ok_of_spec (Usize.add_spec (x := host.routes6_len) (y := 1#usize)
      (by scalar_tac)))
    obtain ⟨n, hn, hv⟩ := value
    rw [add] at hn
    obtain rfl := Result.ok_injective hn
    change next.val ≤ lim6.val
    have : next.val = host.routes6_len.val + 1 := by rw [hv]; rfl
    omega

theorem configured_keeps (mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip ip' : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (run : fictionet_layer_ip.Ip.configured mem ip = ok ip') :
    KeepsLimits ip.host ip'.host ∧ ip'.host.routes6_len = ip.host.routes6_len := by
  obtain ⟨w, r⟩ := IpEffect.configured_to_run mem ip ip' run
  rw [r.outEq]
  exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩

variable {R MB : Usize}

/-- IP's host as the stack holds it. -/
abbrev StackHost (R MB : Usize) :=
  fictionet_layer_ip.Host (IpArena R MB) (Array fictionet_layer_ip.Cidr4 4#usize)
    (Array fictionet_layer_ip.Cidr6 4#usize) (Array fictionet_layer_ip.routes.Route4 8#usize)
    (Array fictionet_layer_ip.routes.Route6 8#usize) (Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Array Std.U8 R) (Array fictionet_layer_ip.icmp.Message 4#usize) (Array Std.U8 MB)
    (Array fictionet_layer_ip.PathMtu4 61#usize) (Array fictionet_layer_ip.Pmtu6 61#usize)

/-- **The IPv4 address walk keeps IP's queue and limits.** -/
theorem configure_loop1_keeps (addrs4 : Array fictionet_layer_ip.Cidr4 8#usize) (len4 : Usize) :
    ∀ (host : StackHost R MB) link broadcasts count (i : Usize) (r : StackHost R MB × _),
      Stack.configure_loop1 addrs4 len4 host link broadcasts count i = ok r →
      KeepsLimits host r.1 := by
  apply Stack.configure_loop1.fixpoint_induct
    (motive := fun f => ∀ (host : StackHost R MB) link broadcasts count (i : Usize) (r : StackHost R MB × _),
      f host link broadcasts count i = ok r → KeepsLimits host r.1)
  · exact Loop.answers_admissible5 (fun (host : StackHost R MB) link broadcasts count (i : Usize) (r : StackHost R MB × _) =>
      KeepsLimits host r.1)
  · intro f ih host link broadcasts count i r run
    dsimp only at run
    split at run
    · obtain ⟨cidr, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨p, hadd, run⟩ := Library.bind_ok_inv run
      have k1 : KeepsLimits host p.2 := add4_keeps _ host p.2 cidr p.1 hadd
      obtain ⟨q, hq, run⟩ := Library.bind_ok_inv run
      have same : q.1 = p.2 := by
        split at hq
        · obtain ⟨t, ht, hq⟩ := Library.bind_ok_inv hq
          have tt : t.1 = p.2 := by
            split at ht
            · obtain ⟨_, _, ht⟩ := Library.bind_ok_inv ht
              obtain ⟨_, _, ht⟩ := Library.bind_ok_inv ht
              rw [← Result.ok_injective ht]
            · rw [← Result.ok_injective ht]
          rw [← Result.ok_injective hq]
          exact tt
        · rw [← Result.ok_injective hq]
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      have k2 := ih _ _ _ _ _ _ run
      rw [same] at k2
      exact k1.trans k2
    · rw [← Result.ok_injective run]
      exact KeepsLimits.refl host

theorem install_routes_loop0_keeps (routing : Routing) :
    ∀ (host : StackHost R MB) (at_ : Usize) (r : StackHost R MB × _),
      install_routes_loop0 host routing at_ = ok r → KeepsLimits host r.1 ∧
        r.1.routes6_len = host.routes6_len := by
  apply install_routes_loop0.fixpoint_induct
    (motive := fun f => ∀ (host : StackHost R MB) (at_ : Usize) (r : StackHost R MB × _),
      f host at_ = ok r → KeepsLimits host r.1 ∧ r.1.routes6_len = host.routes6_len)
  · exact Loop.answers_admissible2 (fun (host : StackHost R MB) (at_ : Usize) (r : StackHost R MB × _) =>
      KeepsLimits host r.1 ∧ r.1.routes6_len = host.routes6_len)
  · intro f ih host at_ r run
    dsimp only at run
    split at run
    · obtain ⟨route, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, hadd, run⟩ := Library.bind_ok_inv run
      have k1 := add_route4_keeps _ host host1 route added hadd
      have r1 : host1.routes6_len = host.routes6_len := by
        unfold fictionet_layer_ip.Host.add_route4 at hadd
        obtain ⟨⟨places, back⟩, _, hadd⟩ := Library.bind_ok_inv hadd
        rcases hrl : host.route_limits with ⟨lim4, lim6⟩
        simp only [hrl] at hadd
        change ite _ _ _ = _ at hadd
        split at hadd
        · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hadd); rfl
        · obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
          obtain ⟨_, _, hadd⟩ := Library.bind_ok_inv hadd
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hadd); rfl
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨k2, r2⟩ := ih _ _ _ run
      exact ⟨k1.trans k2, r2.trans r1⟩
    · rw [← Result.ok_injective run]
      exact ⟨KeepsLimits.refl host, rfl⟩

theorem install_routes_loop1_keeps (a : Array fictionet_layer_ip.routes.Route6 8#usize) (n : Usize) :
    ∀ (host : StackHost R MB) (at_ : Usize) r,
      install_routes_loop1 host a n at_ = ok r → Routes6Fit host →
        KeepsLimits host r ∧ Routes6Fit r := by
  apply install_routes_loop1.fixpoint_induct
    (motive := fun f => ∀ (host : StackHost R MB) (at_ : Usize) r,
      f host at_ = ok r → Routes6Fit host → KeepsLimits host r ∧ Routes6Fit r)
  · exact Loop.answers_admissible2 (fun (host : StackHost R MB) (at_ : Usize) r =>
      Routes6Fit host → KeepsLimits host r ∧ Routes6Fit r)
  · intro f ih host at_ r run fit
    dsimp only at run
    split at run
    · obtain ⟨route, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨added, host1⟩, hadd, run⟩ := Library.bind_ok_inv run
      obtain ⟨k1, fit1⟩ := add_route6_keeps _ host host1 route added fit hadd
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨k2, fit2⟩ := ih _ _ _ run fit1
      exact ⟨k1.trans k2, fit2⟩
    · rw [← Result.ok_injective run]
      exact ⟨KeepsLimits.refl host, fit⟩

/-- **The route installation keeps IP's queue and limits**, and leaves at most
the IPv6 route limit of IPv6 routes. -/
theorem install_routes_keeps (host host' : StackHost R MB) (routing : Routing)
    (run : install_routes host routing = ok host') :
    KeepsLimits host host' ∧ Routes6Fit host' := by
  unfold install_routes at run
  obtain ⟨host1, h1, run⟩ := Library.bind_ok_inv run
  unfold fictionet_layer_ip.Host.clear_routes4 at h1
  obtain rfl := Result.ok_injective h1
  obtain ⟨t2, h2, run⟩ := Library.bind_ok_inv run
  obtain ⟨k2, -⟩ := install_routes_loop0_keeps routing _ _ _ h2
  obtain ⟨host3, h3, run⟩ := Library.bind_ok_inv run
  unfold fictionet_layer_ip.Host.clear_routes6 at h3
  obtain rfl := Result.ok_injective h3
  obtain ⟨k4, fit4⟩ := install_routes_loop1_keeps _ _ _ _ _ run (by unfold Routes6Fit; simp)
  exact ⟨⟨k4.1.trans k2.1, k4.2.1.trans k2.2.1, k4.2.2.trans k2.2.2⟩, fit4⟩

/-- `ip` revalidates `ip0`'s ICMP queue under `ip0`'s address limits, with
at most `ip0`'s IPv6 route limit of IPv6 routes. -/
def KeepsQueue {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (ip0 ip : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  ip.host.icmp = ip0.host.icmp ∧ ip.host.address_limits = ip0.host.address_limits ∧
    ip.host.routes6_len.val ≤ ip0.host.route_limits.2.val

end StackWork.ConfigureFrames
