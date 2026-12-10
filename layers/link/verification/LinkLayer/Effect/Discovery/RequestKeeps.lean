import FictionetLayerLink
import Library
import CoreProofs.Lemmas.Loop.Admissible
import LinkLayer.Record.SameTactic

/-! # `Link::request`: the parts it changes

`Link::request` installs or withdraws an IPv6 address of the interface
(RFC 4862 section 5.4). It changes the queued Neighbor Advertisements
(`drop_owed_na`), the address table (`withdraw_own`, the new address), the
timer, the random streams and, on the first install on Ethernet, the Router
Solicitation state, and on an address assigned at once the upward queue
(`owe_up`). It keeps every other part: the medium, the device MTU, the
routers, `DupAddrDetectTransmits`, the upward queue's start and room.

Besides the frame (`request_keeps_parts`):

* with IPv6 disabled (device MTU below 1280) an install changes nothing
  and a withdrawal never grows the address table (`request_disabled_own_len`);
* the upward queue is as it was, or `owe_up` of an `Address(Assigned _)`
  report on a link with the same queue (`request_up`);
* on Ethernet with `DupAddrDetectTransmits` nonzero a unicast install
  tests the address and owes nothing up (`request_tested_up`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkEffect

variable {M A N O N6 R6 D6 Ow OU : Type}

/-- The fields of a link, as the link's loops answer them. -/
def linkFields (l : Link M A N O N6 R6 D6 Ow OU) :=
  (l.medium, l.receive_limit, l.device_mtu, l.address, l.addresses, l.addresses_len,
    l.ipv4_broadcasts, l.broadcasts_capacity, l.broadcasts_len, l.neighbours, l.neighbours_used,
    l.neighbour_hint, l.keep_ms, l.unreachable_ms, l.nd, l.owed, l.owed_start, l.owed_len,
    l.owed_up, l.owed_up_start, l.owed_up_len, l.upward_notices, l.now, l.due, l.arp_due,
    l.deferred, l.last_deferral, l.prior_deferral)

/-- The parts `request` may change. -/
abbrev requestParts : List LinkRecord.Part :=
  [.owed, .owedStart, .owedLen, .owedUp, .owedUpLen, .due, .ndOwn, .ndOwnLen, .ndGeneration,
    .ndRandom, .ndNonces, .ndEnabled, .ndEnabledAt, .ndSolicitations, .ndSolicitAt, .ndRsDelay,
    .ndLastRs]

private theorem pop_owed_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {off : Usize} {item : Owed}
    (run : Link.pop_owed mem s off = ok (item, s')) :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  unfold Link.pop_owed at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases (Prod.mk.inj (Library.ok_inj run)).2
  frame_same

private theorem drop_owed_na_loop_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (address : U128) (size : Usize) :
    ∀ (st : Link M A N O N6 R6 D6 Ow OU) (k : Usize) res,
      discovery.Link.drop_owed_na_loop mem st address size k = ok res →
      ∃ st', LinkRecord.Keeps [.owed, .owedStart, .owedLen] st st' ∧ res = linkFields st' := by
  apply discovery.Link.drop_owed_na_loop.fixpoint_induct
    (motive := fun f => ∀ (st : Link M A N O N6 R6 D6 Ow OU) (k : Usize) res, f st k = ok res →
      ∃ st', LinkRecord.Keeps [.owed, .owedStart, .owedLen] st st' ∧ res = linkFields st')
  · exact Loop.answers_admissible2 (fun (st : Link M A N O N6 R6 D6 Ow OU) (_ : Usize) res =>
      ∃ st', LinkRecord.Keeps [.owed, .owedStart, .owedLen] st st' ∧ res = linkFields st')
  · intro f ih st k res run
    dsimp only at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨⟨_, st1⟩, popped, run⟩ := Library.bind_ok_inv run
        try simp only [Std.uncurry_apply_pair] at run
        obtain ⟨st', kept, rfl⟩ := ih st1 k res run
        exact ⟨st', ((pop_owed_keeps mem popped).trans kept).mono, rfl⟩
      · obtain ⟨k1, -, run⟩ := Library.bind_ok_inv run
        exact ih st k1 res run
    · cases Library.ok_inj run
      exact ⟨st, LinkRecord.Keeps.refl _ _, rfl⟩

/-- `drop_owed_na` changes the queued frames alone. -/
theorem drop_owed_na_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U128}
    (run : discovery.Link.drop_owed_na mem s address = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s' := by
  unfold discovery.Link.drop_owed_na at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨res, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨st', kept, rfl⟩ := drop_owed_na_loop_keeps mem address _ s 0#usize res loop
  cases Library.ok_inj run
  exact kept

/-- `withdraw_own` changes the address table, its length, the generation
and the timer, and never grows the table. -/
theorem withdraw_own_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U128}
    (run : discovery.Link.withdraw_own mem s address = ok s') :
    LinkRecord.Keeps [.ndOwn, .ndOwnLen, .ndGeneration, .due] s s' ∧
      s'.nd.own_len.val ≤ s.nd.own_len.val := by
  unfold discovery.Link.withdraw_own at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    exact ⟨LinkRecord.Keeps.refl _ _, le_refl _⟩
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨i, hi, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    refine ⟨by frame_same, ?_⟩
    have := Library.sub_val hi
    show i.val ≤ s.nd.own_len.val
    omega

/-- `withdraw` changes the queued frames and the address table, and never
grows the table. -/
theorem withdraw_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {address : U128}
    (run : discovery.Link.withdraw mem s address = ok s') :
    LinkRecord.Keeps [.owed, .owedStart, .owedLen, .ndOwn, .ndOwnLen, .ndGeneration, .due] s s' ∧
      s'.nd.own_len.val ≤ s.nd.own_len.val := by
  unfold discovery.Link.withdraw at run
  obtain ⟨s1, dropped, run⟩ := Library.bind_ok_inv run
  have k1 := drop_owed_na_keeps mem dropped
  obtain ⟨k2, le⟩ := withdraw_own_keeps mem run
  have len1 : s1.nd.own_len = s.nd.own_len := k1 .ndOwnLen (by decide)
  exact ⟨(k1.trans k2).mono, by rw [← len1]; exact le⟩

/-- `schedule` changes the timer alone. -/
theorem schedule_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {at_ : U64}
    (run : Link.schedule mem s at_ = ok s') : LinkRecord.Keeps [.due] s s' := by
  unfold Link.schedule at run
  split at run <;> (cases Library.ok_inj run; frame_same)

/-- `owe_up` changes the upward queue's slots and length alone. -/
theorem owe_up_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp} {b : Bool}
    (run : Link.owe_up mem s item = ok (b, s')) : LinkRecord.Keeps [.owedUp, .owedUpLen] s s' := by
  unfold Link.owe_up Link.queue_up at run
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases (Prod.mk.inj (Library.ok_inj run)).2
    frame_same
  · cases (Prod.mk.inj (Library.ok_inj run)).2
    exact LinkRecord.Keeps.refl _ _

/-- `owe_up` on a full upward queue owes nothing and changes nothing. -/
theorem owe_up_full (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s : Link M A N O N6 R6 D6 Ow OU} {item : OwedUp}
    (full : ¬ s.owed_up_len.val < s.upward_notices.val) :
    Link.owe_up mem s item = ok (false, s) := by
  unfold Link.owe_up Link.queue_up
  rw [ite_eq_right (show ¬ s.owed_up_len < s.upward_notices from full)]

/-- `new_own` draws a nonce and schedules a test, or neither; on Ethernet
with `DupAddrDetectTransmits` nonzero a unicast address is tentative. -/
theorem new_own_keeps (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {address : U128} {anycast : Bool}
    {own : nd.Own} (run : discovery.Link.new_own mem s now address anycast = ok (own, s')) :
    LinkRecord.Keeps [.ndNonces, .due] s s' ∧
      (s.medium = .Ethernet → s.nd.dad_transmits ≠ 0#u8 → anycast = false →
        own.state = .Tentative) := by
  unfold discovery.Link.new_own at run
  obtain ⟨⟨m, eth⟩, hm, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  have hm' : m = s.medium ∧ (s.medium = .Ethernet → eth = true) := by
    revert hm
    cases s.medium <;> (intro hm; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hm); simp)
  obtain ⟨rfl, ethOf⟩ := hm'
  obtain ⟨dad, hdad, run⟩ := Library.bind_ok_inv run
  unfold nd.needs_dad at hdad
  cases Library.ok_inj hdad
  split at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, n⟩, drawn, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    unfold nd.Nd.draw_nonce at drawn
    obtain ⟨⟨_, _⟩, -, drawn⟩ := Library.bind_ok_inv drawn
    try simp only [Std.uncurry_apply_pair] at drawn
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj drawn)
    obtain ⟨s1, scheduled, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨LinkRecord.Keeps.mono (LinkRecord.Keeps.trans (cs₁ := [.ndNonces]) (by frame_same)
      (schedule_keeps mem scheduled)), fun _ _ _ => rfl⟩
  · rename_i untested
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    refine ⟨by frame_same, fun eth' dad' uni => ?_⟩
    exfalso
    apply untested
    simp [ethOf eth', dad', uni]

/-- The parts `install` may change. -/
structure InstallFacts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s s' : Link M A N O N6 R6 D6 Ow OU) (address : U128) (anycast : Bool) : Prop where
  keeps : LinkRecord.Keeps requestParts s s'
  disabled : s.device_mtu < nd.MIN_LINK_MTU → s' = s
  up : (s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len) ∨
    ∃ (m : Link M A N O N6 R6 D6 Ow OU) (b : Bool), m.owed_up = s.owed_up ∧
      m.owed_up_len = s.owed_up_len ∧ m.owed_up_start = s.owed_up_start ∧
      m.upward_notices = s.upward_notices ∧
      Link.owe_up mem m (.Address (.Assigned address)) = ok (b, s')
  tested : s.medium = .Ethernet → s.nd.dad_transmits ≠ 0#u8 → anycast = false →
    s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len

theorem install_facts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64} {address : U128} {anycast : Bool}
    (run : discovery.Link.install mem s now address anycast = ok s') :
    InstallFacts mem s s' address anycast := by
  unfold discovery.Link.install at run
  obtain ⟨dis, hdis, run⟩ := Library.bind_ok_inv run
  unfold Link.ipv6_disabled at hdis
  cases Library.ok_inj hdis
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    exact { keeps := LinkRecord.Keeps.refl _ _, disabled := fun _ => rfl, up := Or.inl ⟨rfl, rfl⟩,
            tested := fun _ _ _ => ⟨rfl, rfl⟩ }
  rename_i enabled6
  have notDis : ¬ s.device_mtu < nd.MIN_LINK_MTU := by
    intro lt
    apply enabled6
    simp [lt]
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨s1, dropped, run⟩ := Library.bind_ok_inv run
  have k1 : LinkRecord.Keeps [.owed, .owedStart, .owedLen] s s1 := by
    split at dropped
    · cases Library.ok_inj dropped
      exact LinkRecord.Keeps.refl _ _
    · exact drop_owed_na_keeps mem dropped
  obtain ⟨s2, withdrawn, run⟩ := Library.bind_ok_inv run
  have k2 := k1.trans (withdraw_own_keeps mem withdrawn).1
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
    exact { keeps := k2.mono, disabled := fun lt => absurd lt notDis,
            up := Or.inl ⟨k2 .owedUp (by decide), k2 .owedUpLen (by decide)⟩,
            tested := fun _ _ _ => ⟨k2 .owedUp (by decide), k2 .owedUpLen (by decide)⟩ }
  obtain ⟨⟨m, eth⟩, hm, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  have sameM : m = s2.medium := by
    revert hm
    cases s2.medium <;> (intro hm; exact (Prod.mk.inj (Library.ok_inj hm)).1.symm)
  subst sameM
  obtain ⟨⟨e, b2⟩, he, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  have sameE : e = s2.nd.enabled := by
    revert he
    cases s2.nd.enabled <;> (intro he; exact (Prod.mk.inj (Library.ok_inj he)).1.symm)
  subst sameE
  obtain ⟨s3, started, run⟩ := Library.bind_ok_inv run
  have k3 : LinkRecord.Keeps [.due, .ndRandom, .ndEnabled, .ndEnabledAt, .ndSolicitations,
      .ndSolicitAt, .ndRsDelay, .ndLastRs] s2 s3 := by
    split at started
    · obtain ⟨_, -, started⟩ := Library.bind_ok_inv started
      obtain ⟨⟨_, n⟩, drawn, started⟩ := Library.bind_ok_inv started
      try simp only [Std.uncurry_apply_pair] at started
      unfold nd.Nd.draw at drawn
      obtain ⟨⟨_, _⟩, -, drawn⟩ := Library.bind_ok_inv drawn
      try simp only [Std.uncurry_apply_pair] at drawn
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Library.ok_inj drawn)
      obtain ⟨_, -, started⟩ := Library.bind_ok_inv started
      obtain ⟨_, -, started⟩ := Library.bind_ok_inv started
      obtain ⟨_, -, started⟩ := Library.bind_ok_inv started
      exact LinkRecord.Keeps.mono (LinkRecord.Keeps.trans (cs₁ := [.ndRandom, .ndEnabled,
        .ndEnabledAt, .ndSolicitations, .ndSolicitAt, .ndRsDelay, .ndLastRs]) (by frame_same)
        (schedule_keeps mem started))
    · cases Library.ok_inj started
      frame_same
  obtain ⟨⟨own, s4⟩, owned, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  obtain ⟨k4, tentative⟩ := new_own_keeps mem owned
  have k04 := k2.trans (k3.trans k4)
  obtain ⟨⟨os, assigned⟩, hos, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  have assignedOf : assigned = true → own.state = .Assigned := by
    revert hos
    cases own.state <;> (intro hos; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hos); simp)
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
  try simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · rename_i isAssigned
    obtain ⟨⟨b, s5⟩, owed, run⟩ := Library.bind_ok_inv run
    try simp only [Std.uncurry_apply_pair] at run
    cases Library.ok_inj run
    refine { keeps := LinkRecord.Keeps.mono (k04.trans (LinkRecord.Keeps.trans
                (cs₁ := [.ndOwn, .ndOwnLen, .ndGeneration]) (by frame_same) (owe_up_keeps mem owed)))
             disabled := fun lt => absurd lt notDis
             up := Or.inr ⟨_, b, ?_, ?_, ?_, ?_, owed⟩
             tested := fun eth' dad' uni => ?_ }
    · exact k04 .owedUp (by decide)
    · exact k04 .owedUpLen (by decide)
    · exact k04 .owedUpStart (by decide)
    · exact k04 .upwardNotices (by decide)
    exfalso
    have k23 := k2.trans k3
    have med : s3.medium = .Ethernet := by rw [← eth']; exact k23 .medium (by decide)
    have dad : s3.nd.dad_transmits ≠ 0#u8 := by
      rw [k23 .ndDadTransmits (by decide)]; exact dad'
    have := assignedOf isAssigned
    rw [tentative med dad uni] at this
    cases this
  · have hs' := Library.ok_inj run
    have k45 : LinkRecord.Keeps [.ndOwn, .ndOwnLen, .ndGeneration] s4 s' := by
      rw [← hs']; frame_same
    have k := k04.trans k45
    exact { keeps := k.mono, disabled := fun lt => absurd lt notDis,
            up := Or.inl ⟨k .owedUp (by decide), k .owedUpLen (by decide)⟩,
            tested := fun _ _ _ => ⟨k .owedUp (by decide), k .owedUpLen (by decide)⟩ }

/-- What `request` changes, as `install` does it or as `withdraw` does. -/
structure RequestFacts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    (s s' : Link M A N O N6 R6 D6 Ow OU) (rq : fictionet_interface_packets.AddressRequest) :
    Prop where
  keeps : LinkRecord.Keeps requestParts s s'
  disabled : s.device_mtu < nd.MIN_LINK_MTU → s'.nd.own_len.val ≤ s.nd.own_len.val
  up : (s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len) ∨
    ∃ (m : Link M A N O N6 R6 D6 Ow OU) (b : Bool) (a : U128), m.owed_up = s.owed_up ∧
      m.owed_up_len = s.owed_up_len ∧ m.owed_up_start = s.owed_up_start ∧
      m.upward_notices = s.upward_notices ∧
      Link.owe_up mem m (.Address (.Assigned a)) = ok (b, s')
  tested : s.medium = .Ethernet → s.nd.dad_transmits ≠ 0#u8 →
    (∀ a pl vl, rq ≠ .Install a true pl vl) →
    s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len

theorem request_facts (mem : memory.Memory M A N O N6 R6 D6 Ow OU)
    {s s' : Link M A N O N6 R6 D6 Ow OU} {now : U64}
    {rq : fictionet_interface_packets.AddressRequest}
    (run : discovery.Link.request mem s now rq = ok s') : RequestFacts mem s s' rq := by
  unfold discovery.Link.request at run
  cases rq with
  | Install a anycast pl vl =>
    dsimp only at run
    split at run
    · cases Library.ok_inj run
      exact { keeps := LinkRecord.Keeps.refl _ _, disabled := fun _ => le_refl _,
              up := Or.inl ⟨rfl, rfl⟩, tested := fun _ _ _ => ⟨rfl, rfl⟩ }
    · have f := install_facts mem run
      refine { keeps := f.keeps, disabled := fun lt => ?_, up := ?_, tested := fun eth dad uni => ?_ }
      · have same := f.disabled lt
        subst same
        exact le_refl _
      · rcases f.up with same | ⟨m, b, h1, h2, h3, h4, h5⟩
        · exact Or.inl same
        · exact Or.inr ⟨m, b, a, h1, h2, h3, h4, h5⟩
      · refine f.tested eth dad ?_
        cases anycast
        · rfl
        · exact absurd rfl (uni a pl vl)
  | Withdraw a =>
    obtain ⟨k, le⟩ := withdraw_keeps mem run
    exact { keeps := k.mono, disabled := fun _ => le,
            up := Or.inl ⟨k .owedUp (by decide), k .owedUpLen (by decide)⟩,
            tested := fun _ _ _ => ⟨k .owedUp (by decide), k .owedUpLen (by decide)⟩ }

end LinkEffect
