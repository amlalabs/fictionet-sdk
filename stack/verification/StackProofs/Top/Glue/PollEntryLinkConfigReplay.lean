import StackProofs.Top.Glue.PollEntryLinkConfigPull
import StackProofs.Top.Glue.PollEntryRoutesReplay

/-! # Direct Link configuration replay, `LinkRoutesStep` discharge, and 4-layer hooks (Lane 10b part 2)

Builds on `PollEntryLinkConfigPull` (which transitively re-exports all Lane 10-Native
and Lane 10a modules plus actual `linkTakes.pull` report-path replay) and
`PollEntryRoutesReplay` (Lane 6) to:
1. Factor unchanged-clock direct Link configuration commands (`DirectLinkConfigCall`,
   `applyDirectLinkConfig`) and literally discharge `PollEntryRoutesSpec.LinkRoutesStep`
   for `LinkConfigRel c₀` (`directLinkConfig_linkRoutesStep`), alongside the exact
   clock-alignment predicate `LinkRoutesCall.clockAligned` (`applyLinkRoutesCall_step_when_clockAligned`)
   and the exact future-clock obstruction (`request6_future_clock_conflicts_stateInv`)
   for unguarded `LinkRoutesCall.request6 now (.Install ...)` when `link.now < now`.
2. Replay all five Link stages of native `Stack.configure` (`configure_loop0`,
   `configure_loop1`, `set_ipv4_broadcasts`, `configure_loop2`, `configure_loop3`)
   into `LinkConfigRel c₀`, proving the exact clock premise seen by each loop:
   `configure_loop0`, `configure_loop1`, `set_ipv4_broadcasts`, and `configure_loop3`
   require zero clock premise (native `discovery.Link.withdraw` ignores `now`), while
   `configure_loop2` requires `len6 = 0 ∨ now = link.now`.
3. Lift direct Link configuration and `Stack.configure`'s Link half across the nested
   four-layer chain invariant using `PollEntryRoutesSpec`'s combinators.

Scope note: `LinkConfigRel` targets the full IPv6-capable Ethernet Link model
(`LinkLayerTop.TopRel` / `StateInv`), where all three direct configuration operations
(`address4`, live-cache `set_ipv4_broadcasts`, `request6` with DAD) and pending `owed_up`
reports interact. `linkConfigRfc` itself is medium-independent; `DisabledV6Eth` and
`BareIp` retain private call specs in `layers/link/`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Unchanged-clock direct Link commands, clock alignment, and `LinkRoutesStep` -/

/-- Direct Link configuration commands executed at the unchanged native Link clock
(`link.now`). -/
inductive DirectLinkConfigCall where
  | address4 (request : fictionet_interface_packets.Address4Request)
  | setIpv4Broadcasts (broadcasts : Slice U32)
  | request6 (request : fictionet_interface_packets.AddressRequest)

/-- Execute one direct Link configuration command at the unchanged native Link clock. -/
def applyDirectLinkConfig (link : StackDriven.LinkState) :
    DirectLinkConfigCall → Result StackDriven.LinkState
  | .address4 rq => Link.address4 StackEffect.Tx.linkMem link rq
  | .setIpv4Broadcasts bs => Link.set_ipv4_broadcasts StackEffect.Tx.linkMem link bs
  | .request6 rq => discovery.Link.request StackEffect.Tx.linkMem link link.now rq

/-- Exact clock-alignment premise for `LinkRoutesCall`: `address4`, `setIpv4Broadcasts`,
and `request6 _ (.Withdraw _)` ignore `now` (zero clock premise); only
`request6 now (.Install ...)` requires `now = link.now`. -/
def LinkRoutesCall.clockAligned (link : StackDriven.LinkState) : LinkRoutesCall → Prop
  | .address4 _ => True
  | .setIpv4Broadcasts _ => True
  | .request6 _ (.Withdraw _) => True
  | .request6 now (.Install _ _ _ _) => now = link.now

/-- Forget the explicit clock argument of a `LinkRoutesCall`. -/
def LinkRoutesCall.toDirect : LinkRoutesCall → DirectLinkConfigCall
  | .address4 rq => .address4 rq
  | .setIpv4Broadcasts bs => .setIpv4Broadcasts bs
  | .request6 _ rq => .request6 rq

/-- Native `discovery.Link.request` on `.Withdraw` ignores its `now` argument. -/
theorem request6_withdraw_ignores_now (link : StackDriven.LinkState) (now₁ now₂ : U64) (addr : U128) :
    discovery.Link.request StackEffect.Tx.linkMem link now₁ (.Withdraw addr) =
      discovery.Link.request StackEffect.Tx.linkMem link now₂ (.Withdraw addr) :=
  rfl

/-- Every clock-aligned `LinkRoutesCall` executes identically to `applyDirectLinkConfig`. -/
theorem applyLinkRoutesCall_eq_applyDirectLinkConfig
    {link : StackDriven.LinkState} {lc : LinkRoutesCall}
    (hAligned : lc.clockAligned link) :
    applyLinkRoutesCall link lc = applyDirectLinkConfig link lc.toDirect := by
  cases lc with
  | address4 rq => rfl
  | setIpv4Broadcasts bs => rfl
  | request6 now rq =>
    cases rq with
    | Withdraw addr => rfl
    | Install addr anyc pref val =>
      change now = link.now at hAligned
      subst hAligned
      rfl

/-- Exact discharge of `PollEntryRoutesSpec.LinkRoutesStep` for `applyDirectLinkConfig`
and `LinkConfigRel c₀`: every unchanged-clock direct Link configuration step appends
only silent direct events to `g₁` and leaves Link-to-IP history `h₁` verbatim. -/
theorem directLinkConfig_linkRoutesStep (c₀ : _root_.Link.Calls.Config) :
    LinkRoutesStep applyDirectLinkConfig (LinkConfigRel c₀) := by
  intro link g₁ h₁ dc hrel
  cases dc with
  | address4 rq =>
    obtain ⟨link', hrun, hrel'⟩ := LinkConfigRel.address4_step hrel rq
    exact ⟨link', [.directAddress4 (readAddress4Request rq)], hrun, hrel'⟩
  | setIpv4Broadcasts bs =>
    obtain ⟨link', hrun, hrel'⟩ := LinkConfigRel.set_ipv4_broadcasts_step hrel bs
    exact ⟨link',
      [.directSetIpv4Broadcasts ((bs.val.take (min link.broadcasts_capacity.val 4)).map bytes4)],
      hrun, hrel'⟩
  | request6 rq =>
    obtain ⟨link', own', reports, hrun, hrel'⟩ := LinkConfigRel.request6_step hrel rq
    exact ⟨link', [.directRequest6 link.now.val (readAddressRequest rq) own' reports], hrun, hrel'⟩

/-- Clock-aligned `applyLinkRoutesCall` preserves `LinkConfigRel c₀`, leaves Link-to-IP
history `h₁` verbatim, and keeps `link.now` unchanged. -/
theorem applyLinkRoutesCall_step_when_clockAligned {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {lc : LinkRoutesCall} (hAligned : lc.clockAligned link)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ link' es₁, applyLinkRoutesCall link lc = ok link' ∧
      LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  obtain ⟨link', es₁, hrun, hrel'⟩ := directLinkConfig_linkRoutesStep c₀ link g₁ h₁ lc.toDirect hrel
  rw [← applyLinkRoutesCall_eq_applyDirectLinkConfig hAligned] at hrun
  obtain ⟨cs, body⟩ := hrel
  have hnow : link'.now = link.now :=
    (applyLinkRoutesCall_keeps_clock_and_reports body.inv.owed_up_start_lt
      (Nat.le_trans body.inv.upward_notices_le (by omega)) hrun).1
  exact ⟨link', es₁, hrun, hrel', hnow⟩

/-- Exact clock-mismatch obstruction for unguarded `applyLinkRoutesCall` on
`LinkRoutesCall.request6 reqNow (.Install addr false none none)` when
`s.now < reqNow < U64.max`: native `discovery.Link.new_own` stamps the fresh
tentative entry's `deadline := reqNow` while leaving `s'.now = s.now`, directly
violating `StateInv.own_dad_inv` (`OwnDadFacts.started_le` + `OwnDadFacts.unsent`). -/
theorem request6_future_clock_conflicts_stateInv
    {c : _root_.Link.Calls.Config} {s s' : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    {reqNow : U64} {addr : U128}
    (hinv : StateInv c s q)
    (hFuture : s.now.val < reqNow.val) (hLtMax : reqNow.val < U64.max)
    (hNz : addr ≠ 0#u128) (hLb : addr ≠ 1#u128) (hMc : addr.val / 2 ^ 120 ≠ 0xff)
    (hRoom : s.nd.own_len.val < 4)
    (hFresh : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → o.address ≠ addr)
    (hrun : applyLinkRoutesCall s (.request6 reqNow (.Install addr false none none)) = ok s') :
    ∀ c' q', ¬ StateInv c' s' q' := by
  intro c' q' hinv'
  have hnowEq : s'.now = s.now :=
    (applyLinkRoutesCall_keeps_clock_and_reports hinv.owed_up_start_lt
      (Nat.le_trans hinv.upward_notices_le (by omega)) hrun).1
  change discovery.Link.request StackEffect.Tx.linkMem s reqNow (.Install addr false none none) = ok s' at hrun
  unfold discovery.Link.request at hrun
  simp only [core.option.Option.is_some, Option.isSome, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hrun
  unfold discovery.Link.install at hrun
  have hdis_f : Link.ipv6_disabled StackEffect.Tx.linkMem s = ok false := by
    unfold Link.ipv6_disabled
    have h1280 : 1280 ≤ s.device_mtu.val := hinv.device_mtu_bounds.1
    have hnot : ¬ (s.device_mtu < nd.MIN_LINK_MTU) := by
      intro hlt; have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt
      simp [nd.MIN_LINK_MTU] at this; omega
    simp [hnot]
  obtain ⟨hmcExec, _⟩ := LinkLayerNdCore.is_multicast_spec addr
  rw [hdis_f, Std.bind_ok, hmcExec, Std.bind_ok] at hrun
  have hcondF : (false || decide (addr = 0#u128) || decide (addr = 1#u128) ||
      decide (addr.val / 2 ^ 120 = 0xff)) = false := by
    simp only [decide_eq_false hNz, decide_eq_false hLb, decide_eq_false hMc, Bool.or_self]
  rw [hcondF] at hrun
  simp only [Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨prev, hprev, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨keepNa, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨s1, hs1, hrun⟩ := Library.bind_ok_inv hrun
  have hs1Nd : s1.nd = s.nd ∧ s1.medium = s.medium := by
    cases keepNa with
    | true => simp only [↓reduceIte, ok.injEq] at hs1; subst hs1; exact ⟨rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs1
      obtain ⟨s1', hs1', hsub, -, -, -⟩ :=
        LinkLayerNdCore.drop_owed_na_spec s addr hinv.owed_start_lt hinv.owed_len_le
      cases Library.ok_inj (hs1.symm.trans hs1')
      exact ⟨by rw [hsub], by rw [hsub]⟩
  obtain ⟨s2, hs2, hrun⟩ := Library.bind_ok_inv hrun
  have hprevEq : prev = s.nd.own_len := by
    obtain ⟨idx, hpost⟩ := LinkLayerNdCore.own_place_spec s.nd addr hinv.own_len_le
    have hEq := Library.ok_inj (hprev.symm.trans hpost.run)
    rw [hEq]
    by_contra hne
    have hlt : idx.val < s.nd.own_len.val := by
      have hle := hpost.le
      have : idx.val ≠ s.nd.own_len.val := fun e => hne (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨o, ho, hoa⟩ := hpost.found hlt
    exact hFresh idx.val hlt o ho hoa
  have hs2Eq : s2 = s1 := by
    unfold discovery.Link.withdraw_own at hs2
    rw [hs1Nd.1, hprev, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hprevEq)] at hs2
    exact (Library.ok_inj hs2).symm
  subst s2
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcapVal : cap = 4#usize := by
    unfold nd.Nd.own_capacity at hcap
    rw [hs1Nd.1] at hcap
    simp only [array_as_ref_eq, Std.bind_ok, ok.injEq] at hcap
    subst hcap
    exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s.nd.own.property])
  have hneCap : s1.nd.own_len ≠ cap := by
    rw [hs1Nd.1, hcapVal]
    intro heq
    have := congrArg UScalar.val heq
    change s.nd.own_len.val = 4 at this
    omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hneCap)] at hrun
  obtain ⟨⟨m, eth⟩, hm, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨e, b2⟩, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨s3, hs3, hrun⟩ := Library.bind_ok_inv hrun
  have hmEth : m = .Ethernet := by
    have hsm : s1.medium = .Ethernet := hs1Nd.2.trans hinv.medium
    rw [hsm] at hm; exact (Prod.mk.inj (Library.ok_inj hm)).1.symm
  have hs3Props : s3.medium = .Ethernet ∧ s3.nd.dad_transmits = 1#u8 ∧ s3.nd.own_len = s.nd.own_len := by
    have hdad1 : s1.nd.dad_transmits = 1#u8 := by rw [hs1Nd.1]; exact hinv.dad_one
    have hlen1 : s1.nd.own_len = s.nd.own_len := by rw [hs1Nd.1]
    split at hs3
    · obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨⟨_, n⟩, hdraw, hs3⟩ := Library.bind_ok_inv hs3
      unfold nd.Nd.draw at hdraw
      obtain ⟨⟨_, _⟩, _, hdraw⟩ := Library.bind_ok_inv hdraw
      obtain ⟨-, rfl⟩ := Library.ok_pair_inj hdraw
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
      have hk := LinkEffect.schedule_keeps_parts StackEffect.Tx.linkMem hs3
      exact ⟨Eq.trans (hk .medium (by decide)) hmEth,
        Eq.trans (hk .ndDadTransmits (by decide)) hdad1,
        Eq.trans (hk .ndOwnLen (by decide)) hlen1⟩
    · cases Library.ok_inj hs3; exact ⟨hmEth, hdad1, hlen1⟩
  obtain ⟨⟨own, s4⟩, hnew, hrun⟩ := Library.bind_ok_inv hrun
  unfold discovery.Link.new_own at hnew
  rw [hs3Props.1, hs3Props.2.1] at hnew
  have hNeedsDad : nd.needs_dad 1#u8 false = ok true := by
    unfold nd.needs_dad; rfl
  simp only [Std.bind_ok, Std.uncurry_apply_pair, hNeedsDad, Bool.and_self, ↓reduceIte] at hnew
  obtain ⟨atVal, hatVal, hnew⟩ := Library.bind_ok_inv hnew
  obtain ⟨⟨nonce, nd1⟩, hnonce, hnew⟩ := Library.bind_ok_inv hnew
  unfold nd.Nd.draw_nonce at hnonce
  obtain ⟨⟨_, _⟩, _, hnonce⟩ := Library.bind_ok_inv hnonce
  obtain ⟨-, rfl⟩ := Library.ok_pair_inj hnonce
  obtain ⟨s4', hs4', hnew⟩ := Library.bind_ok_inv hnew
  obtain ⟨hownEq, rfl⟩ := Library.ok_pair_inj hnew
  have hatEq : atVal = reqNow := by
    unfold discovery.active_at at hatVal
    have hneMax : reqNow ≠ core.num.U64.MAX := by
      intro heq; have := congrArg UScalar.val heq
      rw [LinkLayerState.u64_max_val] at this; omega
    simp only [hneMax, ↓reduceIte, ok.injEq] at hatVal
    exact hatVal.symm
  have hs4OwnLen : s4'.nd.own_len = s.nd.own_len :=
    Eq.trans (LinkEffect.schedule_keeps_parts StackEffect.Tx.linkMem hs4' .ndOwnLen (by decide)) hs3Props.2.2
  obtain ⟨⟨os, assignedNow⟩, hass, hrun⟩ := Library.bind_ok_inv hrun
  have hOsAss : os = .Tentative ∧ assignedNow = false := by
    rw [← hownEq] at hass
    exact Prod.mk.inj (Library.ok_inj hass).symm
  obtain ⟨⟨places, asMutBack⟩, hmut, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨⟨_, idxMutBack⟩, hidxMut, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨newLen, hlenAdd, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨newGen, _, hrun⟩ := Library.bind_ok_inv hrun
  simp only [hOsAss.2, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrun
  subst hrun
  have hmutEq : places = s4'.nd.own.to_slice ∧ asMutBack = arrayMutBack s4'.nd.own := by
    simp only [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hmut
    exact ⟨hmut.1.symm, hmut.2.symm⟩
  obtain ⟨rfl, rfl⟩ := hmutEq
  have hlenVal : newLen.val = s.nd.own_len.val + 1 := by
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := s4'.nd.own_len) (y := 1#usize) (by rw [hs4OwnLen]; scalar_tac))
    rw [hv, ok.injEq] at hlenAdd
    subst hlenAdd
    rw [hs4OwnLen] at hvv
    simpa using hvv
  have hOwnStateEq : { own with state := os } = own := by
    rw [hOsAss.1, ← hownEq]
  have hownAt : (arrayMutBack s4'.nd.own (idxMutBack { own with state := os })).val[s.nd.own_len.val]? = some own := by
    have hlt4 : s4'.nd.own_len.val < s4'.nd.own.to_slice.val.length := by
      simp [Array.val_to_slice, s4'.nd.own.property, hs4OwnLen]; omega
    obtain ⟨p1, hp1, -, hp1Back⟩ := LinkStationSend.ok_of_spec
      (Slice.index_mut_usize_spec s4'.nd.own.to_slice s4'.nd.own_len hlt4)
    have hPairEq := Library.ok_inj (hidxMut.symm.trans hp1)
    have hBackEq : idxMutBack = p1.2 := congrArg Prod.snd hPairEq
    rw [hOwnStateEq, hBackEq]
    have hSetVal : (p1.2 own).val = s4'.nd.own.val.set s4'.nd.own_len.val own := by
      rw [hp1Back]; simp [Slice.set, Slice.setAtNat, Array.val_to_slice]
    have hValEq : (arrayMutBack s4'.nd.own (p1.2 own)).val = s4'.nd.own.val.set s4'.nd.own_len.val own := by
      rw [arrayMutBack_val _ _ (by rw [hSetVal]; simp), hSetVal]
    rw [hValEq, hs4OwnLen, List.getElem?_set_self (by simpa [s4'.nd.own.property] using hRoom)]
  have hdad := hinv'.own_dad_inv s.nd.own_len.val (by change s.nd.own_len.val < newLen.val; omega) own
    hownAt (by rw [← hownEq])
  have hsent0 : own.dad.sent.val = 0 := by rw [← hownEq]; simp [nd.NO_OWN]
  have hrefNever : own.refused = .Never := by rw [← hownEq]; simp [nd.NO_OWN]
  have hdlEq : own.deadline.val = reqNow.val := by rw [← hownEq, hatEq]
  have hunsent := (hdad.unsent hsent0).2
  have hstartedLe : q'.nd.started (ip6Of own.address) ≤ s.now.val := by
    have := hdad.started_le
    rwa [hnowEq] at this
  have hmax : max (q'.nd.started (ip6Of own.address)) (ownRetryAt own s4'.nd.retrans_ms) =
      q'.nd.started (ip6Of own.address) := by
    simp [ownRetryAt, hrefNever]
  rw [hdlEq, hmax] at hunsent
  unfold activeAt at hunsent
  omega

/-! ## Section 2: Native `Stack.configure` Link-loop replay into `LinkConfigRel` -/

/-- Replay `Stack.configure_loop0` (repeated `Link.address4 (.Withdraw held)`)
into `LinkConfigRel c₀` with zero clock premise and unchanged Link-to-IP `h₁`. -/
theorem configure_loop0_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop0 link = ok t)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop0 t).now = link.now := by
  have hMain : ∀ link t, Stack.configure_loop0 link = ok t →
      ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
        ∃ es₁, LinkConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now := by
    refine Stack.configure_loop0.fixpoint_induct
      (motive := fun f => ∀ link t, f link = ok t →
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      (Loop.answers_admissible1 fun link t =>
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ (unpackLoop0 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop0 t).now = link.now)
      ?_
    intro rec ih link t h g₁ hrel
    dsimp only at h
    by_cases hpos : link.addresses_len > 0#usize
    · simp only [hpos, ↓reduceIte] at h
      obtain ⟨held, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hrel1⟩ := LinkConfigRel.address4_step hrel (.Withdraw held)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      have hnow1 : link1.now = link.now := (link_address4_native_frame ha4).2.1
      obtain ⟨es2, hrel2, hnow2⟩ := ih link1 t h _ hrel1
      refine ⟨[.directAddress4 (readAddress4Request (.Withdraw held))] ++ es2, ?_, hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hpos, ↓reduceIte, ok.injEq] at h
      subst h
      have hEq : unpackLoop0 (link.medium, link.receive_limit, link.device_mtu, link.address,
          link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
          link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
          link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd, link.owed,
          link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
          link.upward_notices, link.now, link.due, link.arp_due, link.deferred,
          link.last_deferral, link.prior_deferral) = link := by
        cases link; rfl
      exact ⟨[], by rw [hEq]; simpa using hrel, by rw [hEq]⟩
  exact hMain link t run g₁ hrel

/-- Replay the Link half of `Stack.configure_loop1` (repeated `Link.address4 (.Install ...)`)
into `LinkConfigRel c₀` with zero clock premise and unchanged Link-to-IP `h₁`. -/
theorem configure_loop1_preserves_linkConfigRel {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {addrs4 : Array Cidr4 8#usize} {len4 : Usize}
    {host host' : StackHost R MB} {link link' : StackDriven.LinkState}
    {bcasts bcasts' : Array U32 4#usize} {cnt cnt' i : Usize}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop1 addrs4 len4 host link bcasts cnt i =
      ok (host', link', bcasts', cnt'))
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
      (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
      Stack.configure_loop1 addrs4 len4 host link bcasts cnt i = ok r →
      ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
        ∃ es₁, LinkConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now := by
    refine Stack.configure_loop1.fixpoint_induct addrs4 len4
      (motive := fun f => ∀ (host : StackHost R MB) (link : StackDriven.LinkState) bcasts cnt i
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize),
        f host link bcasts cnt i = ok r →
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      (Loop.answers_admissible5 fun (_ : StackHost R MB) (link : StackDriven.LinkState) _ _ _
        (r : StackHost R MB × StackDriven.LinkState × Array U32 4#usize × Usize) =>
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ r.2.1 (g₁ ++ es₁) h₁ ∧ r.2.1.now = link.now)
      ?_
    intro rec ih host link bcasts cnt i r h g₁ hrel
    dsimp only at h
    by_cases hlt : i < len4
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨added, host1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨host2, bcasts1, cnt1, cidr1⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, ha4, h⟩ := Library.bind_ok_inv h
      obtain ⟨i1, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1', hrun1, hrel1⟩ := LinkConfigRel.address4_step hrel (.Install cidr1.address)
      cases Library.ok_inj (ha4.symm.trans hrun1)
      have hnow1 : link1.now = link.now := (link_address4_native_frame ha4).2.1
      obtain ⟨es2, hrel2, hnow2⟩ := ih host2 link1 bcasts1 cnt1 i1 r h _ hrel1
      refine ⟨[.directAddress4 (readAddress4Request (.Install cidr1.address))] ++ es2, ?_,
        hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain host link bcasts cnt i (host', link', bcasts', cnt') run g₁ hrel

/-- Replay `Stack.configure_loop2` (repeated `discovery.Link.request now (.Install ...)`)
into `LinkConfigRel c₀` under its exact clock premise `len6.val ≤ j.val ∨ now = link.now`
(zero clock premise when `len6 = 0#usize`). -/
theorem configure_loop2_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link link' : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop2 addrs6 now len6 link j = ok link')
    (hClock : len6.val ≤ j.val ∨ now = link.now)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
  have hMain : ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
      Stack.configure_loop2 addrs6 now len6 link j = ok link' →
      (len6.val ≤ j.val ∨ now = link.now) →
      ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
        ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now := by
    refine Stack.configure_loop2.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState),
        f link j = ok link' → (len6.val ≤ j.val ∨ now = link.now) →
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now)
      (Loop.answers_admissible2 fun (link : StackDriven.LinkState) (j : Usize) (link' : StackDriven.LinkState) =>
        (len6.val ≤ j.val ∨ now = link.now) →
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ link' (g₁ ++ es₁) h₁ ∧ link'.now = link.now)
      ?_
    intro rec ih link j link' h hClk g₁ hrel
    dsimp only at h
    by_cases hlt : j < len6
    · simp only [hlt, ↓reduceIte] at h
      have hNowEq : now = link.now := by
        rcases hClk with hge | heq
        · have : j.val < len6.val := hlt; omega
        · exact heq
      obtain ⟨cidr, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
      obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
      rw [hNowEq] at hreq
      obtain ⟨link1', own', reports, hrun1, hrel1⟩ :=
        LinkConfigRel.request6_step hrel (.Install cidr.address false none none)
      cases Library.ok_inj (hreq.symm.trans hrun1)
      have hnow1 : link1.now = link.now := (request6_keeps hreq).1.2.1
      obtain ⟨es2, hrel2, hnow2⟩ := ih link1 j1 link' h (Or.inr (hNowEq.trans hnow1.symm)) _ hrel1
      refine ⟨[.directRequest6 link.now.val (readAddressRequest (.Install cidr.address false none none))
          own' reports] ++ es2, ?_, hnow2.trans hnow1⟩
      simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨[], by simpa using hrel, rfl⟩
  exact hMain link j link' run hClock g₁ hrel

/-- Replay `Stack.configure_loop3` (repeated `discovery.Link.request now (.Withdraw ...)`)
into `LinkConfigRel c₀` with zero clock premise (native `discovery.Link.withdraw`
ignores `now`) and unchanged Link-to-IP `h₁`. -/
theorem configure_loop3_preserves_linkConfigRel {c₀ : _root_.Link.Calls.Config}
    {addrs6 : Array Cidr6 8#usize} {now : U64} {len6 j : Usize}
    {link : StackDriven.LinkState} {t : _} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (run : Stack.configure_loop3 addrs6 now len6 link j = ok t)
    (hrel : LinkConfigRel c₀ link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧
      (unpackLoop3 t).now = link.now := by
  have hMain : ∀ link j t, Stack.configure_loop3 addrs6 now len6 link j = ok t →
      ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
        ∃ es₁, LinkConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now := by
    refine Stack.configure_loop3.fixpoint_induct addrs6 now len6
      (motive := fun f => ∀ link j t, f link j = ok t →
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now)
      (Loop.answers_admissible2 fun link _ t =>
        ∀ g₁, LinkConfigRel c₀ link g₁ h₁ →
          ∃ es₁, LinkConfigRel c₀ (unpackLoop3 t) (g₁ ++ es₁) h₁ ∧ (unpackLoop3 t).now = link.now)
      ?_
    intro rec ih link j t h g₁ hrel
    dsimp only at h
    by_cases hlt : j < link.nd.own_len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨own, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨kept, _, h⟩ := Library.bind_ok_inv h
      cases kept with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨j1, _, h⟩ := Library.bind_ok_inv h
        exact ih link j1 t h g₁ hrel
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨link1, hreq, h⟩ := Library.bind_ok_inv h
        rw [request6_withdraw_ignores_now link now link.now own.address] at hreq
        obtain ⟨link1', own', reports, hrun1, hrel1⟩ :=
          LinkConfigRel.request6_step hrel (.Withdraw own.address)
        cases Library.ok_inj (hreq.symm.trans hrun1)
        have hnow1 : link1.now = link.now := (request6_keeps hreq).1.2.1
        obtain ⟨es2, hrel2, hnow2⟩ := ih link1 j t h _ hrel1
        refine ⟨[.directRequest6 link.now.val (readAddressRequest (.Withdraw own.address))
            own' reports] ++ es2, ?_, hnow2.trans hnow1⟩
        simpa [List.append_assoc] using hrel2
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      have hEq : unpackLoop3 (link.medium, link.receive_limit, link.device_mtu, link.address,
          link.addresses, link.addresses_len, link.ipv4_broadcasts, link.broadcasts_capacity,
          link.broadcasts_len, link.neighbours, link.neighbours_used, link.neighbour_hint,
          link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd.own, link.nd.own_len,
          link.nd.cache, link.nd.routers, link.nd.base_reachable_ms, link.nd.reachable_ms,
          link.nd.retrans_ms, link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
          link.nd.solicitations, link.nd.solicit_at, link.nd.random, link.nd.nonces,
          link.nd.generation, link.nd.router_told, link.nd.router_next, link.nd.dests,
          link.nd.enabled, link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs,
          link.nd.ns_unheld, link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
          link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now,
          link.due, link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) = link := by
        cases link with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          cases nd; rfl
      exact ⟨[], by rw [hEq]; simpa using hrel, by rw [hEq]⟩
  exact hMain link j t run g₁ hrel

/-- Replay the full 5-stage Link half of native `Stack.configure` into `LinkConfigRel c₀`
under the exact weakest clock premise `addrs6Len = 0#usize ∨ self.last_now = self.link.now`:
pure IPv4 address/broadcast reconfigurations (`addrs6Len = 0#usize`) require zero clock
premise, and IPv6 installations require `self.last_now = self.link.now`. Leaves
Link-to-IP history `h₁`, `link.now`, and `link.medium` unchanged. -/
theorem stack_configure_link_preserves_linkConfigRel {R MB : Usize}
    {c₀ : _root_.Link.Calls.Config}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hClock : addrs6Len = 0#usize ∨ self.last_now = self.link.now)
    (hrel : LinkConfigRel c₀ self.link g₁ h₁) :
    ∃ es₁, LinkConfigRel c₀ out.link (g₁ ++ es₁) h₁ ∧
      out.link.now = self.link.now ∧ out.link.medium = self.link.medium := by
  obtain ⟨⟨steps⟩, hLinkStable, -, -, -⟩ := stack_configure_factor hcfg
  rcases steps with ⟨_, len6, _, _, link0, _, link1, _, _, bcastSlice, link2, link3, link4, _, _, _, _,
    _, hLen6, _, _, _, hLoop0Step, hLoop1, _, hBcast, hLoop2, hLoop3Step, _, _, _, _, _, hLinkEq, _⟩
  rcases hLoop0Step with ⟨t0, hLoop0, hLink0Eq⟩
  rcases hLoop3Step with ⟨t3, hLoop3, hLink4Eq⟩
  obtain ⟨es0, hrel0, hnow0⟩ := configure_loop0_preserves_linkConfigRel hLoop0 hrel
  rw [← hLink0Eq] at hrel0 hnow0
  obtain ⟨es1, hrel1, hnow1⟩ := configure_loop1_preserves_linkConfigRel hLoop1 hrel0
  obtain ⟨link2', hBcast', hrel2⟩ := LinkConfigRel.set_ipv4_broadcasts_step hrel1 bcastSlice
  cases Library.ok_inj (hBcast.symm.trans hBcast')
  have hnow2 : link2.now = link1.now := (link_set_ipv4_broadcasts_keeps_parts hBcast).2.1
  have hClock2 : len6.val ≤ (0#usize : Usize).val ∨ self.last_now = link2.now := by
    rcases hClock with rfl | hEq
    · left
      unfold address_count at hLen6
      obtain ⟨m, _, hLen6⟩ := Library.bind_ok_inv hLen6
      by_cases hlt : 0#usize < m
      · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6; exact le_refl 0
      · simp only [hlt, ↓reduceIte, ok.injEq] at hLen6; subst hLen6
        have : ¬ (0 < m.val) := hlt; omega
    · right
      rw [hnow2, hnow1, hnow0]; exact hEq
  obtain ⟨es3, hrel3, hnow3⟩ := configure_loop2_preserves_linkConfigRel hLoop2 hClock2 hrel2
  obtain ⟨es4, hrel4, hnow4⟩ := configure_loop3_preserves_linkConfigRel hLoop3 hrel3
  rw [← hLink4Eq] at hrel4 hnow4
  refine ⟨es0 ++ es1 ++
      [.directSetIpv4Broadcasts ((bcastSlice.val.take (min link1.broadcasts_capacity.val 4)).map bytes4)] ++
      es3 ++ es4, ?_, ?_, hLinkStable.1⟩
  · rw [hLinkEq]; simpa [List.append_assoc] using hrel4
  · rw [hLinkEq]; exact hnow4.trans (hnow3.trans (hnow2.trans (hnow1.trans hnow0)))

/-! ## Section 3: Nested four-layer chain history hooks (via `PollEntryRoutesSpec`) -/

section ChainHooks

variable {L₂ U Ab' Ab'' Rq₂ Rq₃ Ur₂ Ur₃ Q₂ A₂ Q₃ A₃ KL₂ KNet KU : Type}
  {up : layer.Takes L₂ (fictionet_interface_packets.ToIp (Slice U8)) Ab'
    fictionet_interface_packets.Taken Ur₂ Rq₂ (fictionet_interface_packets.Frame U32)
    fictionet_interface_datagrams.SendRefusal KL₂}
  {netTakes : layer.Takes
    (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal)
    (fictionet_interface_frames.Wire (Slice U8)) Ab' fictionet_interface_frames.Device
    Ur₂ Rq₂ fictionet_interface_frames.Device fictionet_interface_datagrams.SendRefusal KNet}
  {transTakes : layer.Takes U Ab' Ab'' Ur₂ Ur₃ Rq₃ Rq₂
    fictionet_interface_datagrams.SendRefusal KU}
  {I₂ : L₂ → List (Ev (fictionet_interface_packets.ToIp (Slice U8)) Ab' Rq₂ Ur₂
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken Q₂ A₂
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {upperInv : U → List (Ev Ab' Ab'' Rq₃ Ur₃ Rq₂ Ur₂ Q₃ A₃
    fictionet_interface_datagrams.SendRefusal) → Prop}
  {ci : Q₂ → Bool} {ai : A₂ → Bool}

/-- Lift one `DirectLinkConfigCall` across the inner `Link + IP` `ChainInv`, leaving
`H_inner` unchanged. -/
theorem chain_inner_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_inner : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂
      net H_inner)
    (hrun : applyDirectLinkConfig net.lower dc = ok link') :
    ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂
      { net with lower := link' } H_inner := by
  refine chain_inner_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := directLinkConfig_linkRoutesStep c₀ net.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift one `DirectLinkConfigCall` across `Unlessoned (ChainInv Link IP)`, leaving `H_u` unchanged. -/
theorem unlessoned_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {net : layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
      fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_u : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab' Rq₂ Ur₂
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₂ A₂
      fictionet_interface_datagrams.SendRefusal)}
    (inv : Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂)
      net H_u)
    (hrun : applyDirectLinkConfig net.lower dc = ok link') :
    Unlessoned ci ai
      (ChainInv StackDriven.Prepare.linkTakes up (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂)
      { net with lower := link' } H_u := by
  refine unlessoned_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ := directLinkConfig_linkRoutesStep c₀ net.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift one `DirectLinkConfigCall` across the full nested four-layer `ChainInv`, leaving
`H_outer` unchanged. -/
theorem chain_outer_directLinkConfig_step {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {link' : StackDriven.LinkState} {dc : DirectLinkConfigCall}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hrun : applyDirectLinkConfig state.lower.lower dc = ok link') :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := link' } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  obtain ⟨link'', es₁, hrun', hrel'⟩ :=
    directLinkConfig_linkRoutesStep c₀ state.lower.lower g₁ h₁ dc hrel
  cases Library.ok_inj (hrun.symm.trans hrun')
  exact ⟨g₁ ++ es₁, hrel'⟩

/-- Lift the full 5-stage Link half of native `Stack.configure` across the nested four-layer
`ChainInv` under its exact weakest clock premise (`addrs6Len = 0#usize ∨ self.last_now = self.link.now`),
leaving `H_outer` unchanged. -/
theorem chain_outer_stack_configure_link_step {R MB : Usize} {c₀ : _root_.Link.Calls.Config}
    {state : layer.Chain
      (layer.Chain StackDriven.LinkState L₂ Rq₂ (fictionet_interface_packets.Frame U32)
        fictionet_interface_datagrams.SendRefusal)
      U Rq₃ Rq₂ fictionet_interface_datagrams.SendRefusal}
    {self out : Stack R MB} {addrs4 : Array Cidr4 8#usize} {addrs4Len : Usize}
    {addrs6 : Array Cidr6 8#usize} {addrs6Len : Usize} {routing : Routing}
    {H_outer : List (Ev (fictionet_interface_frames.Wire (Slice U8)) Ab'' Rq₃ Ur₃
      fictionet_interface_frames.Device fictionet_interface_frames.Device Q₃ A₃
      fictionet_interface_datagrams.SendRefusal)}
    (hLinkEq : state.lower.lower = self.link)
    (inv : ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv state H_outer)
    (hcfg : Stack.configure self addrs4 addrs4Len addrs6 addrs6Len routing = ok (true, out))
    (hClock : addrs6Len = 0#usize ∨ self.last_now = self.link.now) :
    ChainInv netTakes transTakes
      (Unlessoned ci ai (ChainInv StackDriven.Prepare.linkTakes up
        (fun s h => ∃ g, LinkConfigRel c₀ s g h) I₂))
      upperInv { state with lower := { state.lower with lower := out.link } } H_outer := by
  refine chain_outer_link_routes_step inv ?_
  rintro h₁ ⟨g₁, hrel⟩
  rw [hLinkEq] at hrel
  obtain ⟨es₁, hrel', _, _⟩ := stack_configure_link_preserves_linkConfigRel hcfg hClock hrel
  exact ⟨g₁ ++ es₁, hrel'⟩

end ChainHooks

#print axioms request6_withdraw_ignores_now
#print axioms applyLinkRoutesCall_eq_applyDirectLinkConfig
#print axioms directLinkConfig_linkRoutesStep
#print axioms applyLinkRoutesCall_step_when_clockAligned
#print axioms request6_future_clock_conflicts_stateInv
#print axioms configure_loop0_preserves_linkConfigRel
#print axioms configure_loop1_preserves_linkConfigRel
#print axioms configure_loop2_preserves_linkConfigRel
#print axioms configure_loop3_preserves_linkConfigRel
#print axioms stack_configure_link_preserves_linkConfigRel
#print axioms chain_inner_directLinkConfig_step
#print axioms unlessoned_directLinkConfig_step
#print axioms chain_outer_directLinkConfig_step
#print axioms chain_outer_stack_configure_link_step

end StackGlue.Poll
