import CoreProofs.Lemmas.Loop.Admissible
import LinkLayer.Effect.Address4
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Schedule
import LinkLayer.Inv.State.Memory
import LinkLayer.Top.Broadcasts

/-! # What the setters keep of the link -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link

set_option autoImplicit false

open LinkLayerState

namespace LinkLayerForm

/-- Fields of `Link` unchanged across every stage of `Stack.configure`. -/
def LinkConfigStable (a b : ArrayLink) : Prop :=
  b.medium = a.medium ∧ b.now = a.now ∧
  b.deferred = a.deferred ∧ b.last_deferral = a.last_deferral ∧ b.prior_deferral = a.prior_deferral

theorem LinkConfigStable.refl (a : ArrayLink) : LinkConfigStable a a :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem LinkConfigStable.trans {a b c : ArrayLink}
    (h1 : LinkConfigStable a b) (h2 : LinkConfigStable b c) : LinkConfigStable a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Fields of `Link` unchanged across `discovery.Link.request` (IPv6 install/withdraw). -/
def LinkRequest6Keeps (a b : ArrayLink) : Prop :=
  LinkConfigStable a b ∧
  b.addresses = a.addresses ∧ b.addresses_len = a.addresses_len ∧
  b.ipv4_broadcasts = a.ipv4_broadcasts ∧ b.broadcasts_len = a.broadcasts_len ∧
  b.arp_due = a.arp_due

theorem LinkRequest6Keeps.refl (a : ArrayLink) : LinkRequest6Keeps a a :=
  ⟨.refl a, rfl, rfl, rfl, rfl, rfl⟩

theorem LinkRequest6Keeps.trans {a b c : ArrayLink}
    (h1 : LinkRequest6Keeps a b) (h2 : LinkRequest6Keeps b c) : LinkRequest6Keeps a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

/-- The link that `drop_owed_na`'s loop returns, field by field. -/
private def ofFields
    (t : Medium × Usize × U32 × (Array U8 6#usize) × (Array U32 4#usize) × Usize ×
      (Array U32 4#usize) × Usize × Usize × (Array Neighbour 8#usize) × Usize × NeighbourHint ×
      U64 × U64 × U64 × (nd.Nd memory.Arrays (Array U32 4#usize) (Array Neighbour 8#usize)
        (Array nd.Own 4#usize) (Array nd.Neighbour6 8#usize) (Array nd.Router6 2#usize)
        (Array nd.Dest6 8#usize) (Array Owed 8#usize) (Array OwedUp 32#usize)) ×
      (Array Owed 8#usize) × Usize × Usize × (Array OwedUp 32#usize) × Usize × Usize ×
      Usize × U64 × U64 × U64 × When × When × When) : ArrayLink :=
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

theorem link_address4_stable {s s' : ArrayLink}
    {rq : fictionet_interface_packets.Address4Request}
    (run : Link.address4 Mem s rq = ok s') :
    LinkConfigStable s s' ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.owed_up = s.owed_up ∧ s'.due = s.due := by
  have hk := LinkEffect.address4_keeps_parts Mem run
  refine ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
    hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
    hk .ndOwn (by decide), hk .ndOwnLen (by decide),
    hk .owedUp (by decide), hk .due (by decide)⟩

theorem set_ipv4_broadcasts_keeps {link link' : ArrayLink} {bs : Slice U32}
    (run : Link.set_ipv4_broadcasts Mem link bs = ok link') :
    LinkConfigStable link link' ∧
    link'.addresses = link.addresses ∧ link'.addresses_len = link.addresses_len ∧
    link'.nd = link.nd ∧ link'.owed = link.owed ∧ link'.owed_up = link.owed_up ∧
    link'.due = link.due := by
  rw [LinkLayerTop.set_ipv4_broadcasts_frame run]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def LinkRequest6Frame (a b : ArrayLink) : Prop :=
  LinkConfigStable a b ∧
  b.addresses = a.addresses ∧ b.addresses_len = a.addresses_len ∧
  b.ipv4_broadcasts = a.ipv4_broadcasts ∧ b.broadcasts_len = a.broadcasts_len ∧
  b.arp_due = a.arp_due ∧ b.broadcasts_capacity = a.broadcasts_capacity ∧ b.neighbours = a.neighbours

private theorem LinkRequest6Frame.refl (a : ArrayLink) : LinkRequest6Frame a a :=
  ⟨.refl a, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem LinkRequest6Frame.trans {a b c : ArrayLink}
    (h1 : LinkRequest6Frame a b) (h2 : LinkRequest6Frame b c) : LinkRequest6Frame a c :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
    h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2⟩

private theorem drop_owed_na_keeps {s s' : ArrayLink} {addr : U128}
    (run : discovery.Link.drop_owed_na Mem s addr = ok s') :
    LinkRequest6Frame s s' := by
  unfold discovery.Link.drop_owed_na at run
  obtain ⟨sl, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨t, hloop, run⟩ := Library.bind_ok_inv run
  have hs' : s' = ofFields t := by
    cases t; exact (Result.ok_injective run).symm
  rw [hs']
  clear hs' run
  revert hloop
  refine discovery.Link.drop_owed_na_loop.fixpoint_induct Mem addr (Slice.len sl)
    (motive := fun f => ∀ cur k t, f cur k = ok t → LinkRequest6Frame cur (ofFields t))
    (Loop.answers_admissible2 fun cur _ t => LinkRequest6Frame cur (ofFields t))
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
      have hk := LinkEffect.pop_owed_keeps_parts Mem hpop
      have hstep : LinkRequest6Frame cur cur1 :=
        ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
          hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
          hk .addresses (by decide), hk .addressesLen (by decide),
          hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide),
          hk .arpDue (by decide),
          hk .broadcastsCapacity (by decide), hk .neighbours (by decide)⟩
      exact hstep.trans (ih cur1 k t h)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k1, _, h⟩ := Library.bind_ok_inv h
      exact ih cur k1 t h
  · simp only [hlt, ↓reduceIte, ok.injEq] at h
    subst h
    exact .refl cur

private theorem withdraw_own_keeps {s s' : ArrayLink} {addr : U128}
    (run : discovery.Link.withdraw_own Mem s addr = ok s') :
    LinkRequest6Frame s s' := by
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

private theorem schedule_keeps_req6 {s s' : ArrayLink} {t : U64}
    (run : Link.schedule Mem s t = ok s') :
    LinkRequest6Frame s s' := by
  have hk := LinkEffect.schedule_keeps_parts Mem run
  exact ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
    hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
    hk .addresses (by decide), hk .addressesLen (by decide),
    hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide), hk .arpDue (by decide),
          hk .broadcastsCapacity (by decide), hk .neighbours (by decide)⟩

private theorem new_own_keeps {s s' : ArrayLink} {now : U64} {addr : U128}
    {anycast : Bool} {own : nd.Own}
    (run : discovery.Link.new_own Mem s now addr anycast = ok (own, s')) :
    LinkRequest6Frame s s' := by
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
    simpa [LinkRequest6Frame, LinkConfigStable, hmEq] using hs1
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    simp [LinkRequest6Frame, LinkConfigStable, hmEq]

private theorem request6_frame {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem s now rq = ok s') :
    LinkRequest6Frame s s' := by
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
        have h1 : LinkRequest6Frame s s1 := by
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
          have h3 : LinkRequest6Frame s2 s3 := by
            split at hs3
            · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
              simpa [LinkRequest6Frame, LinkConfigStable, hmEq] using schedule_keeps_req6 hs3
            · cases Result.ok_injective hs3
              simp [LinkRequest6Frame, LinkConfigStable, hmEq]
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
            obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            obtain ⟨⟨_, s5⟩, howe, run⟩ := Library.bind_ok_inv run
            cases Result.ok_injective run
            unfold Link.owe_up at howe
            have hk := LinkEffect.queue_up_keeps_parts Mem howe
            have h5 : LinkRequest6Frame s4 s' :=
              ⟨⟨hk .medium (by decide), hk .now (by decide), hk .deferred (by decide),
                hk .lastDeferral (by decide), hk .priorDeferral (by decide)⟩,
                hk .addresses (by decide), hk .addressesLen (by decide),
                hk .ipv4Broadcasts (by decide), hk .broadcastsLen (by decide),
                hk .arpDue (by decide),
          hk .broadcastsCapacity (by decide), hk .neighbours (by decide)⟩
            exact h4.trans h5

theorem request6_keeps {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem s now rq = ok s') :
    LinkRequest6Keeps s s' := by
  obtain ⟨stable, addresses, used, broadcasts, length, due, _, _⟩ := request6_frame run
  exact ⟨stable, addresses, used, broadcasts, length, due⟩

theorem request6_keeps_broadcasts_capacity {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem s now rq = ok s') :
    s'.broadcasts_capacity = s.broadcasts_capacity := by
  obtain ⟨_, _, _, _, _, _, capacity, _⟩ := request6_frame run
  exact capacity

/-- An IPv6 request keeps the actual IPv4 neighbour rows. -/
theorem request6_keeps_arp_rows {s s' : ArrayLink} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request Mem s now rq = ok s') : s'.neighbours = s.neighbours := by
  obtain ⟨_, _, _, _, _, _, _, rows⟩ := request6_frame run
  exact rows

end LinkLayerForm
