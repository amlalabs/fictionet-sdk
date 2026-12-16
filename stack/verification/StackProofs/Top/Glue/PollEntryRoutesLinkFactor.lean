import StackProofs.Top.Driven.Call
import StackProofs.Effect.Tx.Memory
import FictionetStack.Groups.Stack_configure_loop0
import Library
import CoreProofs.Lemmas.Loop.Admissible
import LinkLayer.Effect.Address4
import LinkLayer.Effect.SetIpv4Broadcasts
import LinkLayer.Effect.Schedule
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.PopOwed
import IpLayer.Effect.Host.Add4

/-! Unconditional Link-layer and loop-level preservation lemmas across
`Stack.configure_loop0..3`, `Link.set_ipv4_broadcasts`, and `discovery.Link.request`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link

set_option autoImplicit false

namespace StackGlue.Poll

abbrev StackHost (R MB : Usize) :=
  fictionet_layer_ip.Host (IpArena R MB)
    (Array Cidr4 4#usize) (Array Cidr6 4#usize)
    (Array routes.Route4 8#usize) (Array routes.Route6 8#usize)
    (Array reasm.Slot 4#usize) (Array U8 R)
    (Array icmp.Message 4#usize) (Array U8 MB)
    (Array PathMtu4 61#usize) (Array Pmtu6 61#usize)

/-- Fields of `Link` unchanged across every stage of `Stack.configure`. -/
def LinkConfigStable (a b : StackDriven.LinkState) : Prop :=
  b.medium = a.medium ∧ b.now = a.now ∧
  b.deferred = a.deferred ∧ b.last_deferral = a.last_deferral ∧ b.prior_deferral = a.prior_deferral

theorem LinkConfigStable.refl (a : StackDriven.LinkState) : LinkConfigStable a a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem LinkConfigStable.trans {a b c : StackDriven.LinkState}
    (h1 : LinkConfigStable a b) (h2 : LinkConfigStable b c) : LinkConfigStable a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Fields of `Link` unchanged across `discovery.Link.request` (IPv6 install/withdraw). -/
def LinkRequest6Keeps (a b : StackDriven.LinkState) : Prop :=
  LinkConfigStable a b ∧
  b.addresses = a.addresses ∧ b.addresses_len = a.addresses_len ∧
  b.ipv4_broadcasts = a.ipv4_broadcasts ∧ b.broadcasts_len = a.broadcasts_len ∧
  b.arp_due = a.arp_due

theorem LinkRequest6Keeps.refl (a : StackDriven.LinkState) : LinkRequest6Keeps a a :=
  ⟨.refl a, rfl, rfl, rfl, rfl, rfl⟩

theorem LinkRequest6Keeps.trans {a b c : StackDriven.LinkState}
    (h1 : LinkRequest6Keeps a b) (h2 : LinkRequest6Keeps b c) : LinkRequest6Keeps a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

/-- Unpack the 29-tuple returned by `Stack.configure_loop0` into a `Link`. -/
def unpackLoop0
    (t : Medium × Usize × U32 × (Array U8 6#usize) × (Array U32 4#usize) × Usize ×
      (Array U32 4#usize) × Usize × Usize × (Array Neighbour 8#usize) × Usize × NeighbourHint ×
      U64 × U64 × U64 × (nd.Nd memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize)
        (Array nd.Own 4#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
        (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)) ×
      (Array Owed 8#usize) × Usize × Usize × (Array OwedUp 32#usize) × Usize × Usize ×
      Usize × U64 × U64 × U64 × When × When × When) : StackDriven.LinkState :=
  match t with
  | (m, i, i1, a, a1, i2, a2, i3, i4, a3, i5, nh, i6, i7, i8, n, a4, i9, i10,
     a5, i11, i12, i13, i14, i15, i16, w, w1, w2) =>
    { medium := m, receive_limit := i, device_mtu := i1, address := a,
      addresses := a1, addresses_len := i2, ipv4_broadcasts := a2,
      broadcasts_capacity := i3, broadcasts_len := i4, neighbours := a3,
      neighbours_used := i5, neighbour_hint := nh, keep_ms := i6,
      unreachable_ms := i7, resolution_serial := i8, nd := n, owed := a4,
      owed_start := i9, owed_len := i10, owed_up := a5, owed_up_start := i11,
      owed_up_len := i12, upward_notices := i13, now := i14, due := i15,
      arp_due := i16, deferred := w, last_deferral := w1, prior_deferral := w2 }

/-- Unpack the 52-tuple returned by `Stack.configure_loop3` into a `Link`. -/
def unpackLoop3
    (t : Medium × Usize × U32 × (Array U8 6#usize) × (Array U32 4#usize) × Usize ×
      (Array U32 4#usize) × Usize × Usize × (Array Neighbour 8#usize) × Usize × NeighbourHint ×
      U64 × U64 × U64 × (Array nd.Own 4#usize) × Usize × (Array nd.Neighbour6 8#usize) ×
      (Array nd.Router6 2#usize) × U64 × U64 × U64 × U8 × U32 × U8 × U8 × U64 ×
      (entropy.Stream entropy.ChaCha20) × (entropy.Stream entropy.ChaCha20) × U64 × U128 ×
      Usize × (Array nd.Dest6 8#usize) × nd.Enabled × U64 × U64 × When × When × Usize ×
      (Array Owed 8#usize) × Usize × Usize × (Array OwedUp 32#usize) × Usize × Usize ×
      Usize × U64 × U64 × U64 × When × When × When) : StackDriven.LinkState :=
  match t with
  | (m1, i17, i18, a6, a7, i19, a8, i20, i21, a9, i22, nh1, i23, i24, i25,
     a10, i26, a11, a12, i27, i28, i29, i30, i31, i32, i33, i34, s3, s4, i35,
     i36, i37, a13, e, i38, i39, w3, w4, i40, a14, i41, i42, a15, i43, i44,
     i45, i46, i47, i48, w5, w6, w7) =>
    { medium := m1, receive_limit := i17, device_mtu := i18, address := a6,
      addresses := a7, addresses_len := i19, ipv4_broadcasts := a8,
      broadcasts_capacity := i20, broadcasts_len := i21, neighbours := a9,
      neighbours_used := i22, neighbour_hint := nh1, keep_ms := i23,
      unreachable_ms := i24, resolution_serial := i25,
      nd := nd.Nd.mk a10 i26 a11 a12 i27 i28 i29 i30 i31 i32 i33 i34 s3 s4 i35 i36 i37 a13 e i38
        i39 w3 w4 i40,
      owed := a14, owed_start := i41, owed_len := i42, owed_up := a15,
      owed_up_start := i43, owed_up_len := i44, upward_notices := i45,
      now := i46, due := i47, arp_due := i48, deferred := w5,
      last_deferral := w6, prior_deferral := w7 }

private theorem link_address4_stable {s s' : StackDriven.LinkState}
    {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 StackEffect.Tx.linkMem s rq = ok s') :
    LinkConfigStable s s' ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.owed = s.owed ∧ s'.owed_up = s.owed_up ∧ s'.due = s.due := by
  have hk := LinkEffect.address4_keeps_parts StackEffect.Tx.linkMem run
  refine ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
    hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
    hk .ndOwn (by decide), hk .ndOwnLen (by decide),
    hk .owed (by decide), hk .owedUp (by decide), hk .due (by decide)⟩

theorem configure_loop0_keeps {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop0 link = ok t) :
    LinkConfigStable link (unpackLoop0 t) ∧
    (unpackLoop0 t).addresses_len = 0#usize ∧
    (unpackLoop0 t).nd.own = link.nd.own ∧ (unpackLoop0 t).nd.own_len = link.nd.own_len ∧
    (unpackLoop0 t).owed = link.owed ∧ (unpackLoop0 t).owed_up = link.owed_up ∧
    (unpackLoop0 t).due = link.due := by
  revert run
  refine Stack.configure_loop0.fixpoint_induct
    (motive := fun f => ∀ link t, f link = ok t →
      LinkConfigStable link (unpackLoop0 t) ∧ (unpackLoop0 t).addresses_len = 0#usize ∧
      (unpackLoop0 t).nd.own = link.nd.own ∧ (unpackLoop0 t).nd.own_len = link.nd.own_len ∧
      (unpackLoop0 t).owed = link.owed ∧ (unpackLoop0 t).owed_up = link.owed_up ∧
      (unpackLoop0 t).due = link.due)
    (Loop.answers_admissible1 fun link t =>
      LinkConfigStable link (unpackLoop0 t) ∧ (unpackLoop0 t).addresses_len = 0#usize ∧
      (unpackLoop0 t).nd.own = link.nd.own ∧ (unpackLoop0 t).nd.own_len = link.nd.own_len ∧
      (unpackLoop0 t).owed = link.owed ∧ (unpackLoop0 t).owed_up = link.owed_up ∧
      (unpackLoop0 t).due = link.due)
    ?_ link t
  intro rec ih link t h
  dsimp only at h
  by_cases hpos : link.addresses_len > 0#usize
  · simp only [hpos, ↓reduceIte] at h
    obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
    obtain ⟨hs1, ho1, hol1, how1, hou1, hd1⟩ := link_address4_stable ha4
    obtain ⟨hs2, hlen, ho2, hol2, how2, hou2, hd2⟩ := ih link1 t h
    exact ⟨hs1.trans hs2, hlen, ho2.trans ho1, hol2.trans hol1,
      how2.trans how1, hou2.trans hou1, hd2.trans hd1⟩
  · simp only [hpos, ↓reduceIte, ok.injEq] at h
    subst h
    have hz : link.addresses_len = 0#usize := by
      apply UScalar.eq_of_val_eq
      change link.addresses_len.val = 0
      have : ¬ (link.addresses_len.val > 0) := hpos
      omega
    exact ⟨.refl link, hz, rfl, rfl, rfl, rfl, rfl⟩

private theorem add4_keeps_stable {R MB : Usize} {host host' : StackHost R MB}
    {cidr : Cidr4} {added : Bool}
    (run : Host.add4 (StackEffect.Tx.ipMem R MB) host cidr = ok (added, host')) :
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.icmp = host.icmp ∧ host'.six = host.six ∧
    host'.routes4_len = host.routes4_len ∧ host'.routes6_len = host.routes6_len ∧
    host'.config = host.config := by
  rw [IpEffect.add4_eq] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  change ite _ _ _ = _ at run
  split at run
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem configure_loop1_keeps {R MB : Usize}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt')) :
    LinkConfigStable link link' ∧
    link'.nd.own = link.nd.own ∧ link'.nd.own_len = link.nd.own_len ∧
    link'.owed = link.owed ∧ link'.owed_up = link.owed_up ∧ link'.due = link.due ∧
    host'.now = host.now ∧ host'.acquiring4 = host.acquiring4 ∧
    host'.icmp = host.icmp ∧ host'.six = host.six ∧
    host'.routes4_len = host.routes4_len ∧ host'.routes6_len = host.routes6_len ∧
    host'.config = host.config := by
  revert run
  refine Stack.configure_loop1.fixpoint_induct addrs4 len4
    (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      f host link bcasts cnt i = ok r →
      LinkConfigStable link r.2.1 ∧
      r.2.1.nd.own = link.nd.own ∧ r.2.1.nd.own_len = link.nd.own_len ∧
      r.2.1.owed = link.owed ∧ r.2.1.owed_up = link.owed_up ∧ r.2.1.due = link.due ∧
      r.1.now = host.now ∧ r.1.acquiring4 = host.acquiring4 ∧
      r.1.icmp = host.icmp ∧ r.1.six = host.six ∧
      r.1.routes4_len = host.routes4_len ∧ r.1.routes6_len = host.routes6_len ∧
      r.1.config = host.config)
    (Loop.answers_admissible5 fun (host : StackHost R MB) (link : StackDriven.LinkState) _ _ _
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
      LinkConfigStable link r.2.1 ∧
      r.2.1.nd.own = link.nd.own ∧ r.2.1.nd.own_len = link.nd.own_len ∧
      r.2.1.owed = link.owed ∧ r.2.1.owed_up = link.owed_up ∧ r.2.1.due = link.due ∧
      r.1.now = host.now ∧ r.1.acquiring4 = host.acquiring4 ∧
      r.1.icmp = host.icmp ∧ r.1.six = host.six ∧
      r.1.routes4_len = host.routes4_len ∧ r.1.routes6_len = host.routes6_len ∧
      r.1.config = host.config)
    ?_ host link bcasts cnt i (host', link', bcasts', cnt')
  intro rec ih host link bcasts cnt i r h
  dsimp only at h
  by_cases hlt : i < len4
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨added, host1⟩, hadd, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, hbr, h⟩ := Library.bind_ok_inv h
    have hh2 : host2 = host1 := by
      cases added with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr
        exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm
      | true =>
        simp only [↓reduceIte] at hbr
        obtain ⟨⟨h0, _, _⟩, hsub, hbr⟩ := Library.bind_ok_inv hbr
        have hh0 : h0 = host1 := by
          split at hsub
          · obtain ⟨_, _, hsub⟩ := Library.bind_ok_inv hsub
            obtain ⟨⟨_, _⟩, _, hsub⟩ := Library.bind_ok_inv hsub
            exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective hsub)).1.symm
        exact (Prod.mk.inj (Result.ok_injective hbr)).1.symm.trans hh0
    obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
    obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨hl1, ho1, hol1, how1, hou1, hd1⟩ := link_address4_stable ha4
    obtain ⟨hn1, hac1, hi1, hsx1, hr41, hr61, hc1⟩ := add4_keeps_stable hadd
    obtain ⟨hl2, ho2, hol2, how2, hou2, hd2, hn2, hac2, hi2, hsx2, hr42, hr62, hc2⟩ :=
      ih host2 link1 bcasts1 cnt1 i1 r h
    rw [hh2] at hn2 hac2 hi2 hsx2 hr42 hr62 hc2
    exact ⟨hl1.trans hl2, ho2.trans ho1, hol2.trans hol1,
      how2.trans how1, hou2.trans hou1, hd2.trans hd1,
      hn2.trans hn1, hac2.trans hac1, hi2.trans hi1, hsx2.trans hsx1,
      hr42.trans hr41, hr62.trans hr61, hc2.trans hc1⟩
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨.refl link, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem set_ipv4_broadcasts_loop_keeps
    {cur final : StackDriven.LinkState} {at_ : Usize}
    (r : LinkEffect.SetIpv4BroadcastsLoopRun StackEffect.Tx.linkMem cur at_ final) :
    LinkConfigStable cur final ∧
    final.addresses = cur.addresses ∧ final.addresses_len = cur.addresses_len ∧
    final.nd = cur.nd ∧ final.owed = cur.owed ∧ final.owed_up = cur.owed_up ∧
    final.due = cur.due := by
  induction r with
  | done _ => exact ⟨.refl _, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | clear _ _ _ _ hforget _ _ _ _ ih =>
    rw [LinkEffect.forget_neighbour_hint_eq, ok.injEq] at hforget
    subst hforget
    exact ih
  | keep _ _ _ _ _ _ ih => exact ih

theorem set_ipv4_broadcasts_keeps {link link' : StackDriven.LinkState} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link bs = ok link') :
    LinkConfigStable link link' ∧
    link'.addresses = link.addresses ∧ link'.addresses_len = link.addresses_len ∧
    link'.nd = link.nd ∧ link'.owed = link.owed ∧ link'.owed_up = link.owed_up ∧
    link'.due = link.due := by
  obtain ⟨w, hw⟩ := LinkEffect.set_ipv4_broadcasts_to_run StackEffect.Tx.linkMem link bs link' run
  have hloop := set_ipv4_broadcasts_loop_keeps hw.loopRun
  have htrim := (LinkEffect.trim_neighbours_effect StackEffect.Tx.linkMem w.afterLoop w.afterTrim).mp
    hw.trimCall
  have hwOut := hw.outEq
  generalize w.afterTrim = afterTrim at htrim hwOut
  cases htrim
  rw [hwOut]
  exact hloop

private theorem drop_owed_na_keeps {s s' : StackDriven.LinkState} {addr : U128}
    (run : discovery.Link.drop_owed_na StackEffect.Tx.linkMem s addr = ok s') :
    LinkRequest6Keeps s s' := by
  unfold discovery.Link.drop_owed_na at run
  obtain ⟨sl, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨t, hloop, run⟩ := Library.bind_ok_inv run
  have hs' : s' = unpackLoop0 t := by
    cases t; exact (Result.ok_injective run).symm
  rw [hs']
  clear hs' run
  revert hloop
  refine discovery.Link.drop_owed_na_loop.fixpoint_induct StackEffect.Tx.linkMem addr (Slice.len sl)
    (motive := fun f => ∀ cur k t, f cur k = ok t → LinkRequest6Keeps cur (unpackLoop0 t))
    (Loop.answers_admissible2 fun cur _ t => LinkRequest6Keeps cur (unpackLoop0 t))
    ?_ s 0#usize t
  intro rec ih cur k t h
  dsimp only at h
  by_cases hlt : k < cur.owed_len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨dropIt, _, h⟩ := Library.bind_ok_inv h
    cases dropIt with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨_, cur1⟩, hpop, h⟩ := Library.bind_ok_inv h
      have hk := LinkEffect.pop_owed_keeps_parts StackEffect.Tx.linkMem hpop
      have hstep : LinkRequest6Keeps cur cur1 :=
        ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
          hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
          hk .addresses (by decide), hk .addressesLen (by decide),
          hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide),
          hk .arpDue (by decide)⟩
      exact hstep.trans (ih cur1 k t h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k1, _, h⟩ := Library.bind_ok_inv h
      exact ih cur k1 t h
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact .refl cur

private theorem withdraw_own_keeps {s s' : StackDriven.LinkState} {addr : U128}
    (run : discovery.Link.withdraw_own StackEffect.Tx.linkMem s addr = ok s') :
    LinkRequest6Keeps s s' := by
  unfold discovery.Link.withdraw_own at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Result.ok_injective run; exact .refl s
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    cases Result.ok_injective run
    exact .refl s

private theorem schedule_keeps_req6 {s s' : StackDriven.LinkState} {t : U64}
    (run : Link.schedule StackEffect.Tx.linkMem s t = ok s') :
    LinkRequest6Keeps s s' := by
  have hk := LinkEffect.schedule_keeps_parts StackEffect.Tx.linkMem run
  exact ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
    hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
    hk .addresses (by decide), hk .addressesLen (by decide),
    hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide), hk .arpDue (by decide)⟩

private theorem new_own_keeps {s s' : StackDriven.LinkState} {now : U64} {addr : U128}
    {anycast : Bool} {own : nd.Own}
    (run : discovery.Link.new_own StackEffect.Tx.linkMem s now addr anycast = ok (own, s')) :
    LinkRequest6Keeps s s' := by
  unfold discovery.Link.new_own at run
  obtain ⟨⟨m, b⟩, hm, run⟩ := Library.bind_ok_inv run
  have hmEq : m = s.medium := by cases hmed : s.medium <;> simp_all
  obtain ⟨b1, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨s1, hsch, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have hs1 := schedule_keeps_req6 hsch
    simpa [LinkRequest6Keeps, LinkConfigStable, hmEq] using hs1
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp [LinkRequest6Keeps, LinkConfigStable, hmEq]

theorem request6_keeps {s s' : StackDriven.LinkState} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request StackEffect.Tx.linkMem s now rq = ok s') :
    LinkRequest6Keeps s s' := by
  unfold discovery.Link.request at run
  cases rq with
  | Withdraw addr =>
    unfold discovery.Link.withdraw at run
    obtain ⟨s1, hd, run⟩ := Library.bind_ok_inv run
    exact (drop_owed_na_keeps hd).trans (withdraw_own_keeps run)
  | Install addr anycast pref valid =>
    dsimp only at run
    split at run
    · cases Result.ok_injective run; exact .refl s
    · unfold discovery.Link.install at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Result.ok_injective run; exact .refl s
      · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨keepNa, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨s1, hs1, run⟩ := Library.bind_ok_inv run
        have h1 : LinkRequest6Keeps s s1 := by
          cases keepNa with
          | true =>
            simp only [↓reduceIte, ok.injEq] at hs1; subst hs1; exact .refl s
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hs1; exact drop_owed_na_keeps hs1
        obtain ⟨s2, hs2, run⟩ := Library.bind_ok_inv run
        have h2 := h1.trans (withdraw_own_keeps hs2)
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · cases Result.ok_injective run; exact h2
        · obtain ⟨⟨m, eth⟩, hm, run⟩ := Library.bind_ok_inv run
          have hmEq : m = s2.medium := by
            cases hmed : s2.medium <;>
              (simp only [hmed] at hm
               exact (Library.ok_pair_inj hm).1.symm)
          obtain ⟨⟨e, b2⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨s3, hs3, run⟩ := Library.bind_ok_inv run
          have h3 : LinkRequest6Keeps s2 s3 := by
            split at hs3
            · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              simpa [LinkRequest6Keeps, LinkConfigStable, hmEq] using schedule_keeps_req6 hs3
            · cases Result.ok_injective hs3
              simp [LinkRequest6Keeps, LinkConfigStable, hmEq]
          obtain ⟨⟨own, s4⟩, hs4, run⟩ := Library.bind_ok_inv run
          have h4 := (h2.trans h3).trans (new_own_keeps hs4)
          obtain ⟨⟨_, assignedNow⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          cases assignedNow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at run
            subst run; exact h4
          | true =>
            simp only [↓reduceIte] at run
            obtain ⟨⟨_, s5⟩, howe, run⟩ := Library.bind_ok_inv run
            cases Result.ok_injective run
            unfold Link.owe_up at howe
            have hk := LinkEffect.queue_up_keeps_parts StackEffect.Tx.linkMem howe
            have h5 : LinkRequest6Keeps s4 s' :=
              ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
                hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
                hk .addresses (by decide), hk .addressesLen (by decide),
                hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide),
                hk .arpDue (by decide)⟩
            exact h4.trans h5

theorem configure_loop2_keeps {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 at_ : Usize}
    {link : StackDriven.LinkState} {t : _}
    (run : Stack.configure_loop2 addrs6 now len6 link at_ = ok t) :
    LinkRequest6Keeps link (unpackLoop3 t) := by
  revert run
  refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ link at_ t, f link at_ = ok t → LinkRequest6Keeps link (unpackLoop3 t))
    (Loop.answers_admissible2 fun link _ t => LinkRequest6Keeps link (unpackLoop3 t))
    ?_ link at_ t
  intro rec ih link at_ t h
  dsimp only at h
  by_cases hlt : at_ < link.nd.own_len
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨b, _, h⟩ := Library.bind_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨at1, _, h⟩ := Library.bind_ok_inv h
      exact ih link at1 t h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      exact (request6_keeps hreq).trans (ih link1 at_ t h)
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h; exact .refl link

theorem configure_loop3_keeps {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok link') :
    LinkRequest6Keeps link link' := by
  revert run
  refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
    (motive := fun f => ∀ link j link', f link j = ok link' → LinkRequest6Keeps link link')
    (Loop.answers_admissible2 fun link _ link' => LinkRequest6Keeps link link')
    ?_ link j link'
  intro rec ih link j link' h
  dsimp only at h
  by_cases hlt : j < len6
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨slot, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨link1, requested, h⟩ := Library.bind_ok_inv h
    obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
    have keeps : LinkRequest6Keeps link link1 := by
      by_cases missing : slot = link.nd.own_len
      · simp only [missing, ↓reduceIte] at requested
        exact request6_keeps requested
      · simp only [missing, ↓reduceIte] at requested
        cases Result.ok_injective requested
        exact .refl link
    exact keeps.trans (ih link1 j1 link' h)
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h; exact .refl link

#print axioms configure_loop0_keeps
#print axioms configure_loop1_keeps
#print axioms set_ipv4_broadcasts_keeps
#print axioms request6_keeps
#print axioms configure_loop2_keeps
#print axioms configure_loop3_keeps

end StackGlue.Poll
