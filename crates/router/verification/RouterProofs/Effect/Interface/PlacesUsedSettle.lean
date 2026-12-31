import RouterProofs.Effect.Interface.PlacesInv

/-! # Router `RouterLink` port-level invariant preservation, `Used::unanswered` frame, and settling

Proves the unconditional `Used::unanswered` device/metadata frame lemma,
`PlacesLinkInv` preservation across `Used::unanswered`, `Used::set_ip_addrs`,
and `Port::new`, and `PlacesLinkSettled` lemmas for `Link::wake`,
`Link::deferred`, `Link::pull`, and `Link::prepare`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- Unconditional frame lemma for `Used::unanswered_loop`: every field of `self` other than
`link` is preserved. -/
theorem used_unanswered_loop_frame {D : Type _} (now : U64) :
    ∀ self : interface.Used D,
      Counted.OkThen (interface.Used.unanswered_loop now self)
        (fun r => r.2.1 = self.device ∧ r.2.2.2.1 = self.device_mtu ∧
          r.2.2.2.2.1 = self.own ∧ r.2.2.2.2.2.1 = self.limit ∧
          r.2.2.2.2.2.2.1 = self.counts ∧ r.2.2.2.2.2.2.2.1 = self.waiting ∧
          r.2.2.2.2.2.2.2.2.1 = self.wake ∧ r.2.2.2.2.2.2.2.2.2.1 = self.is_blocked ∧
          r.2.2.2.2.2.2.2.2.2.2 = self.has_more) := by
  apply interface.Used.unanswered_loop.fixpoint_induct
    (motive := fun f => ∀ self : interface.Used D,
      Counted.OkThen (f self)
        (fun r => r.2.1 = self.device ∧ r.2.2.2.1 = self.device_mtu ∧
          r.2.2.2.2.1 = self.own ∧ r.2.2.2.2.2.1 = self.limit ∧
          r.2.2.2.2.2.2.1 = self.counts ∧ r.2.2.2.2.2.2.2.1 = self.waiting ∧
          r.2.2.2.2.2.2.2.2.1 = self.wake ∧ r.2.2.2.2.2.2.2.2.2.1 = self.is_blocked ∧
          r.2.2.2.2.2.2.2.2.2.2 = self.has_more))
  · apply Lean.Order.admissible_pi; intro
    apply Counted.okThen_func_admissible
  · intro _ ih self
    rw [Counted.okThen_iff]
    intro r hrun
    dsimp only at hrun
    obtain ⟨⟨p, l⟩, _, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    cases p with
    | Taken =>
      obtain rfl := Library.ok_inj hrun
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Nothing =>
      obtain rfl := Library.ok_inj hrun
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | Up report =>
      cases report with
      | Unreachable _ =>
        obtain rfl := Library.ok_inj hrun
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | Packet _ | Address _ | Parameters _ =>
        exact (Counted.okThen_iff _ _).mp (ih { self with link := l }) r hrun

/-- Unconditional frame lemma for `Used::unanswered`: only `self.link` changes (in particular
`after.device = self.device`). -/
theorem used_unanswered_frame {D : Type _} (self : interface.Used D) (now : U64)
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    {after : interface.Used D}
    (h : interface.Used.unanswered self now = ok (o, after)) :
    after = { self with link := after.link } := by
  unfold interface.Used.unanswered at h
  obtain ⟨r, hloop, hok⟩ := Library.bind_ok_inv h
  have hfr := (Counted.okThen_iff _ _).mp (used_unanswered_loop_frame now self) r hloop
  rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only [Std.uncurry_apply_pair] at hok
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
  rcases hfr with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- `Used::unanswered_loop` preserves `PlacesLinkInv` given `Link::pull` preservation. -/
theorem used_unanswered_loop_inv {D : Type _} (now : U64)
    (hpull : ∀ l p l', PlacesLinkInv l →
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (p, l') → PlacesLinkInv l') :
    ∀ self : interface.Used D,
      Counted.OkThen (interface.Used.unanswered_loop now self)
        (fun r => PlacesLinkInv self.link → PlacesLinkInv r.2.2.1) := by
  apply interface.Used.unanswered_loop.fixpoint_induct
    (motive := fun f => ∀ self : interface.Used D,
      Counted.OkThen (f self) (fun r => PlacesLinkInv self.link → PlacesLinkInv r.2.2.1))
  · apply Lean.Order.admissible_pi; intro
    apply Counted.okThen_func_admissible
  · intro _ ih self
    rw [Counted.okThen_iff]
    intro r hrun hinv
    dsimp only at hrun
    obtain ⟨⟨p, l⟩, hp, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    have hl := hpull self.link p l hinv hp
    cases p with
    | Taken | Nothing =>
      obtain rfl := Library.ok_inj hrun
      exact hl
    | Up report =>
      cases report with
      | Unreachable _ =>
        obtain rfl := Library.ok_inj hrun
        exact hl
      | Packet _ | Address _ | Parameters _ =>
        exact (Counted.okThen_iff _ _).mp (ih { self with link := l }) r hrun hl

/-- `Used::unanswered` preserves `PlacesLinkInv` given `Link::pull` preservation. -/
theorem used_unanswered_inv {D : Type _} {self after : interface.Used D} {now : U64}
    {o : Option (fictionet_core.addresses.Address × fictionet_interface_packets.UnreachableReason)}
    (hinv : PlacesLinkInv self.link)
    (hpull : ∀ l p l', PlacesLinkInv l →
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (p, l') → PlacesLinkInv l')
    (h : interface.Used.unanswered self now = ok (o, after)) :
    PlacesLinkInv after.link := by
  unfold interface.Used.unanswered at h
  obtain ⟨r, hloop, hok⟩ := Library.bind_ok_inv h
  have hl := (Counted.okThen_iff _ _).mp (used_unanswered_loop_inv now hpull self) r hloop hinv
  rcases r with ⟨_, _, _, _, _, _, _, _, _, _, _⟩
  simp only [Std.uncurry_apply_pair] at hok
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok
  exact hl

/-- `Used::set_ip_addrs` preserves `PlacesLinkInv` given `Link::call` preservation. -/
theorem used_set_ip_addrs_inv {D : Type _} {self after : interface.Used D} {now : U64}
    {cidrs : Slice fictionet_core.addresses.Cidr} {ok_ : Bool}
    (hinv : PlacesLinkInv self.link)
    (hcall : ∀ l call ans l', PlacesLinkInv l →
      Link.call Places.placesMem l now call = ok (ans, l') → PlacesLinkInv l')
    (h : interface.Used.set_ip_addrs self now cidrs = ok (ok_, after)) :
    PlacesLinkInv after.link := by
  have hwd : ∀ (u u' : interface.Used D) a, PlacesLinkInv u.link →
      interface.Used.withdraw u now a = ok u' → PlacesLinkInv u'.link := by
    intro u u' a hu hrun
    unfold interface.Used.withdraw at hrun
    obtain ⟨call, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨ans, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    exact hcall u.link call ans l hu hc
  have hins : ∀ (u u' : interface.Used D) a b, PlacesLinkInv u.link →
      interface.Used.install u now a b = ok u' → PlacesLinkInv u'.link := by
    intro u u' a b hu hrun
    unfold interface.Used.install at hrun
    obtain ⟨call, _, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨⟨ans, l⟩, hc, hrun⟩ := Library.bind_ok_inv hrun
    simp only [Std.uncurry_apply_pair] at hrun
    obtain rfl := Library.ok_inj hrun
    exact hcall u.link call ans l hu hc
  have hrep0 : ∀ (old new : Slice fictionet_core.addresses.Cidr)
      (u : interface.Used D) (at_ : Usize),
      Counted.OkThen (interface.Used.replace_loop0 u now old new at_)
        (fun u' => PlacesLinkInv u.link → PlacesLinkInv u'.link) := by
    intro old new
    apply interface.Used.replace_loop0.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        Counted.OkThen (f u at_) (fun u' => PlacesLinkInv u.link → PlacesLinkInv u'.link))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [Counted.okThen_iff]
      intro u' hrun hu
      dsimp only at hrun
      split at hrun
      · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have hu1_inv : PlacesLinkInv u1.link := by
          split at hu1
          · obtain rfl := Library.ok_inj hu1; exact hu
          · exact hwd u u1 addr hu hu1
        have hu2_inv : PlacesLinkInv u2.link := by
          cases o with
          | none => obtain rfl := Library.ok_inj hu2; exact hu1_inv
          | some anycast =>
            obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
            split at hu2
            · obtain rfl := Library.ok_inj hu2; exact hu1_inv
            · obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
              split at hu2
              · obtain rfl := Library.ok_inj hu2; exact hu1_inv
              · exact hwd u1 u2 anycast hu1_inv hu2
        exact (Counted.okThen_iff _ _).mp (ih u2 at1) u' hrun hu2_inv
      · obtain rfl := Library.ok_inj hrun; exact hu
  have hrep1 : ∀ (old new : Slice fictionet_core.addresses.Cidr)
      (u : interface.Used D) (at_ : Usize),
      Counted.OkThen (interface.Used.replace_loop1 u now old new at_)
        (fun u' => PlacesLinkInv u.link → PlacesLinkInv u'.link) := by
    intro old new
    apply interface.Used.replace_loop1.fixpoint_induct
      (motive := fun f => ∀ (u : interface.Used D) (at_ : Usize),
        Counted.OkThen (f u at_) (fun u' => PlacesLinkInv u.link → PlacesLinkInv u'.link))
    · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
      apply Counted.okThen_func_admissible
    · intro _ ih u at_
      rw [Counted.okThen_iff]
      intro u' hrun hu
      dsimp only at hrun
      split at hrun
      · obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨addr, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u1, hu1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨o, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨u2, hu2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨at1, _, hrun⟩ := Library.bind_ok_inv hrun
        have hu1_inv : PlacesLinkInv u1.link := by
          split at hu1
          · exact hins u u1 addr false hu hu1
          · obtain rfl := Library.ok_inj hu1; exact hu
        have hu2_inv : PlacesLinkInv u2.link := by
          cases o with
          | none => obtain rfl := Library.ok_inj hu2; exact hu1_inv
          | some anycast =>
            obtain ⟨_, _, hu2⟩ := Library.bind_ok_inv hu2
            split at hu2
            · obtain rfl := Library.ok_inj hu2; exact hu1_inv
            · exact hins u1 u2 anycast true hu1_inv hu2
        exact (Counted.okThen_iff _ _).mp (ih u2 at1) u' hrun hu2_inv
      · obtain rfl := Library.ok_inj hrun; exact hu
  unfold interface.Used.set_ip_addrs at h
  obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
  cases o with
  | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hinv
  | some _ =>
    obtain ⟨⟨_, _, _, _⟩, _, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    split at h
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hinv
    · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨u1, hrep, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, hbcast, h⟩ := Library.bind_ok_inv h
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
        have hu1 : PlacesLinkInv u1.link := by
          unfold interface.Used.replace at hrep
          obtain ⟨old, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨new, _, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r1, hr1, hrep⟩ := Library.bind_ok_inv hrep
          obtain ⟨r2, hr2, hrep⟩ := Library.bind_ok_inv hrep
          obtain rfl := Library.ok_inj hrep
          exact (Counted.okThen_iff _ _).mp (hrep1 old new r1 0#usize) r2 hr2
            ((Counted.okThen_iff _ _).mp (hrep0 old new self 0#usize) r1 hr1 hinv)
        unfold interface.Used.answer_broadcasts at hbcast
        obtain ⟨⟨_, _⟩, _, hbcast⟩ := Library.bind_ok_inv hbcast
        simp only [Std.uncurry_apply_pair] at hbcast
        obtain ⟨_, _, hbcast⟩ := Library.bind_ok_inv hbcast
        obtain ⟨_, hl', hbcast⟩ := Library.bind_ok_inv hbcast
        obtain rfl := Library.ok_inj hbcast
        exact places_set_ipv4_broadcasts_inv hu1 hl'
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj h; exact hinv

/-- `Port::new` establishes `PlacesLinkInv` on every constructed port, given `Link::call`
preservation at `now = 0`. -/
theorem port_new_inv {D : Type _} (driver : fictionet_stack.device.Device D) (device : D)
    (hw : fictionet_net.address.HardwareAddress) (secrets : interface.LinkSecrets)
    (ip_addrs : Slice fictionet_core.addresses.Cidr) {port : interface.Port D}
    (hcall : ∀ l call ans l', PlacesLinkInv l →
      Link.call Places.placesMem l 0#u64 call = ok (ans, l') → PlacesLinkInv l')
    (h : interface.Port.new driver device hw secrets ip_addrs = ok (.Ok port)) :
    ∃ used, port.used = some used ∧ PlacesLinkInv used.link := by
  unfold interface.Port.new at h
  obtain ⟨caps, _, h⟩ := Library.bind_ok_inv h
  cases hmed : caps.medium with
  | Ethernet =>
    rw [hmed] at h; dsimp only at h
    cases hw with
    | Ip => obtain hbad := Library.ok_inj h; cases hbad
    | Ethernet a =>
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨r, _, h⟩ := Library.bind_ok_inv h
        cases r with
        | Err _ => cases Library.ok_inj h
        | Ok mtu =>
          obtain ⟨_, hcfg, h⟩ := Library.bind_ok_inv h
          rw [Places.places_config_ok] at hcfg
          obtain rfl := Library.ok_inj hcfg
          obtain ⟨arenas, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨sources, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨made, hmade, h⟩ := Library.bind_ok_inv h
          cases made with
          | none => obtain hbad := Library.ok_inj h; cases hbad
          | some link1 =>
            have hlinv := (places_link_new_inv arenas .Ethernet a sources mtu hmade).1
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨⟨_, used⟩, hset, h⟩ := Library.bind_ok_inv h
            simp only [Std.uncurry_apply_pair] at h
            split at h
            · obtain hok := Library.ok_inj h
              cases hok
              exact ⟨used, rfl, used_set_ip_addrs_inv hlinv hcall hset⟩
            · obtain hbad := Library.ok_inj h; cases hbad
      · obtain hbad := Library.ok_inj h; cases hbad
  | Ip =>
    rw [hmed] at h; dsimp only at h
    cases hw with
    | Ethernet _ => obtain hbad := Library.ok_inj h; cases hbad
    | Ip =>
      dsimp only at h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨r, _, h⟩ := Library.bind_ok_inv h
        cases r with
        | Err _ => cases Library.ok_inj h
        | Ok mtu =>
          obtain ⟨_, hcfg, h⟩ := Library.bind_ok_inv h
          rw [Places.places_config_ok] at hcfg
          obtain rfl := Library.ok_inj hcfg
          obtain ⟨arenas, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨sources, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨made, hmade, h⟩ := Library.bind_ok_inv h
          cases made with
          | none => obtain hbad := Library.ok_inj h; cases hbad
          | some link1 =>
            have hlinv := (places_link_new_inv arenas .Ip (Array.repeat 6#usize 0#u8) sources mtu hmade).1
            obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
            obtain ⟨⟨_, used⟩, hset, h⟩ := Library.bind_ok_inv h
            simp only [Std.uncurry_apply_pair] at h
            split at h
            · obtain hok := Library.ok_inj h
              cases hok
              exact ⟨used, rfl, used_set_ip_addrs_inv hlinv hcall hset⟩
            · obtain hbad := Library.ok_inj h; cases hbad
      · obtain hbad := Library.ok_inj h; cases hbad

/-- A settled `RouterLink` link asks to wake strictly after `ms`. -/
theorem places_wake_gt_of_settled {ms : Nat} {s : PlacesLink} (hs : PlacesLinkSettled ms s) :
    ∃ w, Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Places.placesMem s =
      ok w ∧ ms < w.val := by
  obtain ⟨w, hw, run⟩ := LinkEffect.wake_effect Places.placesMem s
  refine ⟨w, hw, ?_⟩
  cases run with
  | held _ wd =>
    cases wd with
    | up hup =>
      have : s.owed_up_len.val > 0 := by scalar_tac
      have := hs.owed_up_zero
      omega
    | next _ _ hval =>
      have := hs.now_eq
      have := hs.now_lt_max
      omega
    | timer _ hnow =>
      simp only [LinkEffect.owedNow, not_or] at hnow
      have harp : s.now.val < s.arp_due.val := by
        have := hnow.2.1; scalar_tac
      have hdue : s.now.val < s.due.val := by
        have := hnow.2.2; scalar_tac
      have := hs.now_eq
      split <;> omega
  | plain hdef =>
    rcases hs.ready_or_deferred with htrue | ⟨howed, harp, hdue⟩
    · rw [hdef] at htrue; cases htrue
    · have hcond : ¬ (((s.owed_len > 0#usize) || (s.owed_up_len > 0#usize)) = true) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
        exact ⟨by scalar_tac, by have := hs.owed_up_zero; scalar_tac⟩
      unfold LinkEffect.plainWake
      rw [ite_eq_right hcond]
      split <;> omega

/-- Calling `Link::deferred` on a link with `owed_up_len = 0` settles it at `advancedNow s.now now`. -/
theorem places_deferred_settled {s s' : PlacesLink} {now : U64} {ms : Nat}
    (hup : s.owed_up_len.val = 0)
    (hms : (LinkEffect.advancedNow s.now now).val = ms)
    (hlt : ms < U64.max - 1)
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Places.placesMem s now =
      ok s') :
    PlacesLinkSettled ms s' := by
  rw [LinkEffect.deferred_eq] at h
  obtain rfl := Library.ok_inj h
  exact {
    now_eq := hms
    now_lt_max := hlt
    owed_up_zero := hup
    ready_or_deferred := Or.inl (by simp [LinkEffect.markDeferred, LinkEffect.deferredAt])
  }

/-- Whenever `Link::pull` returns `Nothing`, `owed_up_len = 0`. -/
theorem places_pull_nothing_owed_up_zero {s s' : PlacesLink} {now : U64}
    (h : Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      Places.placesMem s now = ok (.Nothing, s')) :
    s'.owed_up_len.val = 0 := by
  by_cases hq : LinkEffect.Quiet s now
  · rw [places_pull_quiet s now hq] at h
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj h
    simp only [LinkEffect.Quiet, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact congrArg UScalar.val hq.1.1
  · rw [LinkEffect.pull_busy Places.placesMem hq] at h
    cases (LinkEffect.pull_owed_effect Places.placesMem s now .Nothing s').mp h with
    | nothing _ hemp => exact congrArg UScalar.val hemp

/-- Whenever `Link::prepare` returns `none` with `owed_up_len = 0` and clock `ms < U64.max - 1`,
`s'` is settled at `ms` once `nd_ready_len = 0` implies `ms < next_due` and `request_header = none`
implies `ms < arp_due`. -/
theorem places_prepare_none_settled {s s' : PlacesLink} {now : U64} {ms : Nat}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Places.placesMem s now =
      ok (none, s'))
    (hnow : s'.now.val = ms) (hlt : ms < U64.max - 1) (hup : s'.owed_up_len.val = 0)
    (hadv_eq : ∀ s1 s2 s3, LinkEffect.PrepareSettle Places.placesMem s now s1 s2 s3 →
      s1.now.val = ms ∧ s3.now.val = ms)
    (hnd_due : ∀ l len due, l.now.val = ms →
      discovery.Link.nd_ready_len Places.placesMem l l.now = ok len → ¬ (len > 0#usize) →
      discovery.Link.next_due Places.placesMem l = ok due → ms < due.val)
    (harp_due : ∀ l l', l.now.val = ms →
      Link.request_header Places.placesMem l = ok (none, l') → ms < l'.arp_due.val) :
    PlacesLinkSettled ms s' := by
  refine ⟨hnow, hlt, hup, ?_⟩
  cases LinkEffect.prepare_to_run Places.placesMem s now none s' h with
  | held _ hdef hheld =>
    left
    cases hheld <;> exact hdef
  | @due s1 _ s3 _ _ due _ hs _ howed _ hnd hlen hdue harp =>
    right
    obtain ⟨hs1, hs3⟩ := hadv_eq s1 _ s3 hs
    have hs1eq : s1.now = s3.now := UScalar.eq_of_val_eq (hs1.trans hs3.symm)
    have hdue_gt : ms < due.val := hnd_due s3 _ due hs3 (by rw [← hs1eq]; exact hnd) hlen hdue
    cases harp with
    | quiet hlt_arp =>
      refine ⟨congrArg UScalar.val howed, ?_, hdue_gt⟩
      have hlt_a : s1.now.val < s3.arp_due.val := by scalar_tac
      dsimp only
      omega
    | request _ hreq =>
      have hfr := (LinkEffect.request_header_effect Places.placesMem { s3 with due := due } none s').mp hreq
      have hdue_keep : s'.due = due := by
        cases hfr with
        | early => rfl
        | scanned _ hfail hscan =>
          have h1 := congrArg Link.due hscan.frame
          have h2 := congrArg Link.due (LinkEffect.fail_due_arp_frame Places.placesMem hfail)
          dsimp only at h1 h2
          exact h1.trans h2
      refine ⟨?_, harp_due { s3 with due := due } s' hs3 hreq, by rw [hdue_keep]; exact hdue_gt⟩
      cases hfr with
      | early => exact congrArg UScalar.val howed
      | scanned _ hfail hscan =>
        have h1 := congrArg Link.owed_len hscan.frame
        have h2 := congrArg Link.owed_len (LinkEffect.fail_due_arp_frame Places.placesMem hfail)
        dsimp only at h1 h2
        rw [h1, h2]; exact congrArg UScalar.val howed
  | @idle s1 _ s3 _ _ hs _ howed hndue harp =>
    right
    obtain ⟨hs1, hs3⟩ := hadv_eq s1 _ s3 hs
    have hdue_gt : ms < s3.due.val := by
      have hlt_d : s1.now.val < s3.due.val := by scalar_tac
      omega
    cases harp with
    | quiet hlt_arp =>
      refine ⟨congrArg UScalar.val howed, ?_, hdue_gt⟩
      have hlt_a : s1.now.val < s'.arp_due.val := by scalar_tac
      omega
    | request _ hreq =>
      have hfr := (LinkEffect.request_header_effect Places.placesMem s3 none s').mp hreq
      have hdue_keep : s'.due = s3.due := by
        cases hfr with
        | early => rfl
        | scanned _ hfail hscan =>
          have h1 := congrArg Link.due hscan.frame
          have h2 := congrArg Link.due (LinkEffect.fail_due_arp_frame Places.placesMem hfail)
          dsimp only at h1 h2
          exact h1.trans h2
      refine ⟨?_, harp_due s3 s' hs3 hreq, by rw [hdue_keep]; exact hdue_gt⟩
      cases hfr with
      | early => exact congrArg UScalar.val howed
      | scanned _ hfail hscan =>
        have h1 := congrArg Link.owed_len hscan.frame
        have h2 := congrArg Link.owed_len (LinkEffect.fail_due_arp_frame Places.placesMem hfail)
        dsimp only at h1 h2
        rw [h1, h2]; exact congrArg UScalar.val howed

end RouterProofs.Effect.Interface
