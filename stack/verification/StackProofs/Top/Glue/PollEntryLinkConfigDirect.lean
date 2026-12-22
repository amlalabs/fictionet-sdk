import StackProofs.Top.Glue.PollEntryLinkConfigPull
import StackProofs.Top.Glue.PollEntryRoutesSpec

/-! # Direct Link configuration calls at the Link's own clock

The direct Link commands (`DirectLinkConfigCall`, `applyDirectLinkConfig`) keep
`LinkConfigRel`; a `LinkRoutesCall` does the same where its clock is the Link's
(`LinkRoutesCall.clockAligned`). An install at a later clock leaves `StateInv`
(`request6_future_clock_conflicts_stateInv`); `LinkClockRel` covers it. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Unchanged-clock direct Link commands, clock alignment, and `LinkRoutesStep` -/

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

#print axioms request6_withdraw_ignores_now
#print axioms applyLinkRoutesCall_eq_applyDirectLinkConfig
#print axioms directLinkConfig_linkRoutesStep
#print axioms applyLinkRoutesCall_step_when_clockAligned
#print axioms request6_future_clock_conflicts_stateInv

end StackGlue.Poll
