import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import StackProofs.Top.Glue.PollEntryNativeConfigureStages
import StackProofs.Top.Glue.PollNativeRetainedConfigureReadback

/-! Field preservation through the ordered native stages of `Stack.configure`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link

set_option autoImplicit false

namespace StackGlue.Poll

/-- Fields of `Ip` unchanged across every stage of `Stack.configure`
(reassembly, deferred timestamp, retry slot, failure queue, clock, and
acquisition mode). -/
def IpConfigStable {R MB : Usize} (a b : StackDriven.IpState R MB) : Prop :=
  b.reasm = a.reasm ∧ b.deferred_at = a.deferred_at ∧
  b.retry = a.retry ∧ b.failed_v6 = a.failed_v6 ∧
  b.host.now = a.host.now ∧ b.host.acquiring4 = a.host.acquiring4

theorem IpConfigStable.refl {R MB : Usize} (a : StackDriven.IpState R MB) : IpConfigStable a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem IpConfigStable.trans {R MB : Usize} {a b c : StackDriven.IpState R MB}
    (h1 : IpConfigStable a b) (h2 : IpConfigStable b c) : IpConfigStable a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

private theorem add_route4_keeps_host {R MB : Usize} {host host' : StackHost R MB}
    {r : routes.Route4} {added : Bool}
    (run : Host.add_route4 (StackEffect.Tx.ipMem R MB) host r = ok (added, host')) :
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
    host'.v6 = host.v6 ∧ host'.v6_len = host.v6_len ∧
    host'.config = host.config ∧ host'.icmp = host.icmp ∧ host'.six = host.six := by
  unfold Host.add_route4 at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem add_route6_keeps_host {R MB : Usize} {host host' : StackHost R MB}
    {r : routes.Route6} {added : Bool}
    (run : Host.add_route6 (StackEffect.Tx.ipMem R MB) host r = ok (added, host')) :
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
    host'.v6 = host.v6 ∧ host'.v6_len = host.v6_len ∧
    host'.config = host.config ∧ host'.icmp = host.icmp ∧ host'.six = host.six := by
  unfold Host.add_route6 at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  rcases hrl : host.route_limits with ⟨lim4, lim6⟩
  simp only [hrl] at run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem install_routes_keeps {R MB : Usize} {host host' : StackHost R MB} {routing : fictionet_layer_ip.given.Routing}
    (run : install_routes host routing = ok host') :
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
    host'.v6 = host.v6 ∧ host'.v6_len = host.v6_len ∧
    host'.config = host.config ∧ host'.icmp = host.icmp ∧ host'.six = host.six := by
  unfold install_routes at run
  obtain ⟨h1, hc4, run⟩ := Library.bind_ok_inv run
  unfold Host.clear_routes4 at hc4
  cases Result.ok_injective hc4
  obtain ⟨⟨h2, a, i⟩, hl0, run⟩ := Library.bind_ok_inv run
  have kh2 : h2.now = host.now ∧ h2.acquiring4 = host.acquiring4 ∧
      h2.v4 = host.v4 ∧ h2.v4_len = host.v4_len ∧
      h2.v6 = host.v6 ∧ h2.v6_len = host.v6_len ∧
      h2.config = host.config ∧ h2.icmp = host.icmp ∧ h2.six = host.six := by
    revert hl0
    refine install_routes_loop0.fixpoint_induct routing
      (motive := fun f => ∀ (cur : StackHost R MB) at_
        (r : StackHost R MB × Array routes.Route6 8#usize × Usize), f cur at_ = ok r →
        r.1.now = cur.now ∧ r.1.acquiring4 = cur.acquiring4 ∧
        r.1.v4 = cur.v4 ∧ r.1.v4_len = cur.v4_len ∧
        r.1.v6 = cur.v6 ∧ r.1.v6_len = cur.v6_len ∧
        r.1.config = cur.config ∧ r.1.icmp = cur.icmp ∧ r.1.six = cur.six)
      (Loop.answers_admissible2 fun (cur : StackHost R MB) _
        (r : StackHost R MB × Array routes.Route6 8#usize × Usize) =>
        r.1.now = cur.now ∧ r.1.acquiring4 = cur.acquiring4 ∧
        r.1.v4 = cur.v4 ∧ r.1.v4_len = cur.v4_len ∧
        r.1.v6 = cur.v6 ∧ r.1.v6_len = cur.v6_len ∧
        r.1.config = cur.config ∧ r.1.icmp = cur.icmp ∧ r.1.six = cur.six)
      ?_ _ 0#usize (h2, a, i)
    intro rec ih cur at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, cur1⟩, ha, h⟩ := Library.bind_ok_inv h
      obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := add_route4_keeps_host ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ih cur1 at1 res h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
        b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨h3, hc6, run⟩ := Library.bind_ok_inv run
  unfold Host.clear_routes6 at hc6
  cases Result.ok_injective hc6
  have kh' : host'.now = h2.now ∧ host'.acquiring4 = h2.acquiring4 ∧
      host'.v4 = h2.v4 ∧ host'.v4_len = h2.v4_len ∧
      host'.v6 = h2.v6 ∧ host'.v6_len = h2.v6_len ∧
      host'.config = h2.config ∧ host'.icmp = h2.icmp ∧ host'.six = h2.six := by
    revert run
    refine install_routes_loop1.fixpoint_induct a i
      (motive := fun f => ∀ (cur : StackHost R MB) at_ (res : StackHost R MB), f cur at_ = ok res →
        res.now = cur.now ∧ res.acquiring4 = cur.acquiring4 ∧
        res.v4 = cur.v4 ∧ res.v4_len = cur.v4_len ∧
        res.v6 = cur.v6 ∧ res.v6_len = cur.v6_len ∧
        res.config = cur.config ∧ res.icmp = cur.icmp ∧ res.six = cur.six)
      (Loop.answers_admissible2 fun (cur : StackHost R MB) _ (res : StackHost R MB) =>
        res.now = cur.now ∧ res.acquiring4 = cur.acquiring4 ∧
        res.v4 = cur.v4 ∧ res.v4_len = cur.v4_len ∧
        res.v6 = cur.v6 ∧ res.v6_len = cur.v6_len ∧
        res.config = cur.config ∧ res.icmp = cur.icmp ∧ res.six = cur.six)
      ?_ _ 0#usize host'
    intro rec ih cur at_ res h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, cur1⟩, ha, h⟩ := Library.bind_ok_inv h
      obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := add_route6_keeps_host ha
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ih cur1 at1 res h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5,
        b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9⟩
    · cases Result.ok_injective h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨kh'.1.trans kh2.1, kh'.2.1.trans kh2.2.1, kh'.2.2.1.trans kh2.2.2.1,
    kh'.2.2.2.1.trans kh2.2.2.2.1, kh'.2.2.2.2.1.trans kh2.2.2.2.2.1,
    kh'.2.2.2.2.2.1.trans kh2.2.2.2.2.2.1, kh'.2.2.2.2.2.2.1.trans kh2.2.2.2.2.2.2.1,
    kh'.2.2.2.2.2.2.2.1.trans kh2.2.2.2.2.2.2.2.1, kh'.2.2.2.2.2.2.2.2.trans kh2.2.2.2.2.2.2.2.2⟩

theorem ip_configured_keeps {R MB : Usize} {ip ip' : StackDriven.IpState R MB}
    (run : Ip.configured (StackEffect.Tx.ipMem R MB) ip = ok ip') :
    IpConfigStable ip ip' ∧
    ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
    ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len ∧
    ip'.host.routes4_len = ip.host.routes4_len ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
    ip'.host.config = ip.host.config ∧ ip'.host.icmp = ip.host.icmp ∧
    ip'.host.six = ip.host.six := by
  unfold Ip.configured at run
  iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  cases Result.ok_injective run
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def unpackHold6 {R MB : Usize}
    (t : Config × Array Cidr4 4#usize × Usize × Array Cidr6 4#usize × Usize ×
      (U32 × Option U32) × (U128 × U128 × Option U128) × icmp.Limit × icmp.Limit ×
      icmp.Icmp (IpArena R MB) (Array Cidr4 4#usize) (Array Cidr6 4#usize)
        (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
        (Array reasm.Slot 4#usize) (Array U8 R) (Array icmp.Message 4#usize) (Array U8 MB)
        (Array PathMtu4 61#usize) (Array Pmtu6 61#usize) ×
      (U32 × U32) × Usize × Usize ×
      U64 × U64 × U64 × Array routes.Route4 8#usize × Array routes.Route6 8#usize × U64 ×
      U32 × U32 × U8 × Bool × U32 × Usize × Usize × Array U32 8#usize × Array U128 8#usize ×
      Array Pmtu6 61#usize × (Usize × Usize) × Bool × Bool × id4.Identifications × U64 × U32 ×
      Array Cidr6 8#usize × Usize × Array Bool 8#usize × Array Bool 8#usize × U128 × U128 × U64 ×
      Acquiring × Array PathMtu4 61#usize × (Usize × Usize) × (Usize × Usize)) : StackHost R MB :=
  match t with
  | (c, t, i, t1, i1, p, t2, l, l1, i2, p1, i3, i4, i5, i6, i7, t3, t4, i8,
     i9, i10, i11, b, i12, i13, i14, a, a1, t5, p2, b1, b2, i15, i16, i17, a2,
     i18, a3, a4, i19, i20, i21, a5, t6, p3, p4) =>
    { config := c, v4 := t, v4_len := i, v6 := t1, v6_len := i1, last4 := p, last6 := t2,
      limit := l, limit4 := l1, icmp := i2, payload_max := p1, routes4_len := i3,
      routes6_len := i4, now := i5, last4_until := i6, last6_until := i7, routes4 := t3,
      routes6 := t4, want_wake := i8, redirect4_src := i9, redirect4_dst := i10,
      redirect4_tos := i11, redirect4_set := b, redirect4_gw := i12, groups4_len := i13,
      groups6_len := i14, groups4 := a, groups6 := a1, pmtu6 := t5, path_mtu_entries := p2,
      has_pmtu4 := b1, has_pmtu6 := b2, ident4 := i15, ident4_wake := i16, link_mtu6 := i17,
      six := Configured6.mk a2 i18 a3 a4 i19 i20 i21,
      acquiring4 := a5, pmtu4 := t6, address_limits := p3, route_limits := p4 }

private theorem add6_keeps_stable {R MB : Usize} {h h1 : StackHost R MB}
    {c : Cidr6} {added : Bool}
    (run : Host.add6 (StackEffect.Tx.ipMem R MB) h c = ok (added, h1)) :
    h1.now = h.now ∧ h1.acquiring4 = h.acquiring4 ∧
    h1.v4 = h.v4 ∧ h1.v4_len = h.v4_len ∧
    h1.routes4_len = h.routes4_len ∧ h1.routes6_len = h.routes6_len ∧
    h1.config = h.config := by
  unfold Host.add6 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨valid, _, run⟩ := Library.bind_ok_inv run
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    rcases hal : h.address_limits with ⟨lim4, lim6⟩
    simp only [hal] at run
    change ite _ _ _ = _ at run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem hold6_keeps_stable {R MB : Usize} {host host' : StackHost R MB} {dep : Bool}
    (run : Host.hold6 (StackEffect.Tx.ipMem R MB) host dep = ok host') :
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.v4 = host.v4 ∧ host'.v4_len = host.v4_len ∧
    host'.routes4_len = host.routes4_len ∧ host'.routes6_len = host.routes6_len ∧
    host'.config = host.config := by
  unfold Host.hold6 at run
  obtain ⟨t, hl, run⟩ := Library.bind_ok_inv run
  have hh : host' = unpackHold6 t := by cases t; exact (Result.ok_injective run).symm
  rw [hh]
  clear hh run
  revert hl
  refine Host.hold6_loop.fixpoint_induct (StackEffect.Tx.ipMem R MB) dep
    (motive := fun f => ∀ (h : StackHost R MB) i res, f h i = ok res →
      (unpackHold6 res).now = h.now ∧ (unpackHold6 res).acquiring4 = h.acquiring4 ∧
      (unpackHold6 res).v4 = h.v4 ∧ (unpackHold6 res).v4_len = h.v4_len ∧
      (unpackHold6 res).routes4_len = h.routes4_len ∧
      (unpackHold6 res).routes6_len = h.routes6_len ∧
      (unpackHold6 res).config = h.config)
    (Loop.answers_admissible2 _) ?_ host 0#usize t
  intro rec ih h i res hl
  dsimp only at hl
  split at hl
  · obtain ⟨_, _, hl⟩ := Library.bind_ok_inv hl
    obtain ⟨_, _, hl⟩ := Library.bind_ok_inv hl
    obtain ⟨h1, hs1, hl⟩ := Library.bind_ok_inv hl
    obtain ⟨i1, _, hl⟩ := Library.bind_ok_inv hl
    have kh1 : h1.now = h.now ∧ h1.acquiring4 = h.acquiring4 ∧
        h1.v4 = h.v4 ∧ h1.v4_len = h.v4_len ∧
        h1.routes4_len = h.routes4_len ∧ h1.routes6_len = h.routes6_len ∧
        h1.config = h.config := by
      split at hs1
      · obtain ⟨_, _, hs1⟩ := Library.bind_ok_inv hs1
        obtain ⟨⟨_, h2⟩, hadd6, hs1⟩ := Library.bind_ok_inv hs1
        cases Result.ok_injective hs1
        exact add6_keeps_stable hadd6
      · cases Result.ok_injective hs1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ih h1 i1 res hl
    exact ⟨b1.trans kh1.1, b2.trans kh1.2.1, b3.trans kh1.2.2.1, b4.trans kh1.2.2.2.1,
      b5.trans kh1.2.2.2.2.1, b6.trans kh1.2.2.2.2.2.1, b7.trans kh1.2.2.2.2.2.2⟩
  · cases Result.ok_injective hl
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ip_configure6_keeps {R MB : Usize} {ip ip' : StackDriven.IpState R MB}
    {now : U64} {addrs6 : Slice Cidr6} {router6 : U128}
    (run : Ip.configure6 (StackEffect.Tx.ipMem R MB) ip now addrs6 router6 = ok ip') :
    IpConfigStable ip ip' ∧
    ip'.host.v4 = ip.host.v4 ∧ ip'.host.v4_len = ip.host.v4_len ∧
    ip'.host.routes4_len = ip.host.routes4_len ∧ ip'.host.routes6_len = ip.host.routes6_len ∧
    ip'.host.config.gateway4 = ip.host.config.gateway4 := by
  unfold Ip.configure6 at run
  obtain ⟨⟨six, at_⟩, _, run⟩ := Library.bind_ok_inv run
  unfold Ip.apply6 at run
  obtain ⟨h0, hh0, run⟩ := Library.bind_ok_inv run
  obtain ⟨h1, hh1, run⟩ := Library.bind_ok_inv run
  obtain ⟨gw, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨h2, hh2, run⟩ := Library.bind_ok_inv run
  obtain ⟨ch, _, run⟩ := Library.bind_ok_inv run
  cases Result.ok_injective run
  have kh0 := hold6_keeps_stable hh0
  have kh1 := hold6_keeps_stable hh1
  have kh2 : h2.now = h1.now ∧ h2.acquiring4 = h1.acquiring4 ∧
      h2.v4 = h1.v4 ∧ h2.v4_len = h1.v4_len ∧
      h2.routes4_len = h1.routes4_len ∧ h2.routes6_len = h1.routes6_len ∧
      h2.config.gateway4 = h1.config.gateway4 := by
    split at hh2
    · unfold Host.revalidate_owed at hh2
      obtain ⟨_, _, hh2⟩ := Library.bind_ok_inv hh2
      obtain ⟨⟨_, _, _, _, _, _⟩, _, hh2⟩ := Library.bind_ok_inv hh2
      cases Result.ok_injective hh2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases Result.ok_injective hh2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨⟨rfl, rfl, rfl, rfl, kh2.1.trans (kh1.1.trans kh0.1),
      kh2.2.1.trans (kh1.2.1.trans kh0.2.1)⟩,
    kh2.2.2.1.trans (kh1.2.2.1.trans kh0.2.2.1),
    kh2.2.2.2.1.trans (kh1.2.2.2.1.trans kh0.2.2.2.1),
    kh2.2.2.2.2.1.trans (kh1.2.2.2.2.1.trans kh0.2.2.2.2.1),
    kh2.2.2.2.2.2.1.trans (kh1.2.2.2.2.2.1.trans kh0.2.2.2.2.2.1),
    kh2.2.2.2.2.2.2.trans (congrArg Config.gateway4 (kh1.2.2.2.2.2.2.trans kh0.2.2.2.2.2.2))⟩

/-- The native stages of an accepted configuration, in their execution order. -/
abbrev StackConfigureSteps := @NativeStackConfigureStages

/-- The actual native configuration stages together with the link and IP fields,
turn, and clock preserved across the successful call. -/
theorem stack_configure_factor {R MB : Usize}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4_len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : fictionet_layer_ip.given.Routing}
    (hcfg : Stack.configure self addrs4 addrs4_len addrs6 addrs6_len routing = ok (true, out)) :
    Nonempty (StackConfigureSteps self addrs4 addrs4_len addrs6 addrs6_len routing out) ∧
    LinkConfigStable self.link out.link ∧ IpConfigStable self.ip out.ip ∧
    out.turn = self.turn ∧ out.last_now = self.last_now := by
  obtain ⟨stages⟩ := Stack_configure_native_stages hcfg
  obtain ⟨linkEq, ipEq, clockEq, turnEq⟩ := stages.returned_layers
  obtain ⟨cleared, clear, clearedEq⟩ := stages.clearV4
  obtain ⟨withdrawn, withdraw, withdrawnEq⟩ := stages.withdraw6
  have clearStable : LinkConfigStable self.link stages.linkCleared := by
    rw [clearedEq]
    exact (configure_loop0_keeps clear).1
  have withdrawStable : LinkConfigStable stages.withBroadcasts stages.linkWithdrawn := by
    rw [withdrawnEq]
    exact (configure_loop2_keeps withdraw).1
  have linkStable : LinkConfigStable self.link out.link := by
    rw [linkEq]
    exact clearStable.trans <| (configure_loop1_keeps stages.address4).1.trans <|
      (set_ipv4_broadcasts_keeps stages.setBroadcasts).1.trans <|
      withdrawStable.trans (configure_loop3_keeps stages.install6).1
  have take := native_configure_take_redirect4_readback
    (before := self) (after := { self with ip := { self.ip with host := stages.hostTaken } }) stages.takeRedirect
  have takenStable : stages.hostTaken.now = self.ip.host.now ∧
      stages.hostTaken.acquiring4 = self.ip.host.acquiring4 := by
    rcases take with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;>
      (have nowEq := congrArg Host.now same
       have acqEq := congrArg Host.acquiring4 same
       exact ⟨nowEq, acqEq⟩)
  have v4 := configure_loop1_keeps stages.address4
  have routes := install_routes_keeps stages.routes
  have routedStable : IpConfigStable self.ip { self.ip with host := stages.routed } :=
    ⟨rfl, rfl, rfl, rfl, routes.1.trans (v4.2.2.2.2.2.2.1.trans takenStable.1),
      routes.2.1.trans (v4.2.2.2.2.2.2.2.1.trans takenStable.2)⟩
  have configuredStable := (ip_configured_keeps stages.configureIp).1
  have keep := native_configure_keep_redirect4_readback
    (before := { self with ip := stages.configured })
    (after := { self with ip := { stages.configured with host := stages.keptRedirect } }) stages.keepRedirect
  have keptStable : IpConfigStable stages.configured { stages.configured with host := stages.keptRedirect } := by
    rcases keep with same | ⟨_, _, _, _, _, _, _, same⟩ <;>
      (have nowEq := congrArg Host.now same
       have acqEq := congrArg Host.acquiring4 same
       exact ⟨rfl, rfl, rfl, rfl, nowEq, acqEq⟩)
  have recheck := native_revalidate_owed_host_frame
    (before := { self with ip := { stages.configured with host := stages.keptRedirect } })
    (after := { self with ip := { stages.configured with host := stages.recheckedV4 } }) stages.recheckV4
  have recheckedStable : IpConfigStable { stages.configured with host := stages.keptRedirect }
      { stages.configured with host := stages.recheckedV4 } := by
    have nowEq := congrArg Host.now recheck
    have acqEq := congrArg Host.acquiring4 recheck
    exact ⟨rfl, rfl, rfl, rfl, nowEq, acqEq⟩
  have ipStable : IpConfigStable self.ip out.ip := by
    rw [ipEq]
    exact routedStable.trans <| configuredStable.trans <| keptStable.trans <|
      recheckedStable.trans (ip_configure6_keeps stages.configure6).1
  exact ⟨⟨stages⟩, linkStable, ipStable, turnEq, clockEq⟩

#print axioms install_routes_keeps
#print axioms ip_configured_keeps
#print axioms ip_configure6_keeps
#print axioms stack_configure_factor

end StackGlue.Poll
