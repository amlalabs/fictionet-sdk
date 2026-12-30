import RouterProofs.Effect.Interface.AddressScans
import RouterProofs.Effect.Interface.PlacesLink
import RouterProofs.Effect.Places.Config
import RouterAcceptance.Answers
import FictionetRouter.Groups.interface_Used_source_for
import FictionetRouter.Groups.interface_source_for
import FictionetRouter.Groups.interface_Used_neighbor
import FictionetRouter.Groups.interface_Used_may_ask
import FictionetRouter.Groups.interface_Used_no_source6
import FictionetRouter.Groups.interface_Used_withdraw
import FictionetRouter.Groups.interface_Used_install
import FictionetRouter.Groups.interface_Used_replace_loop0
import FictionetRouter.Groups.interface_Used_answer_broadcasts_loop
import FictionetRouter.Groups.interface_Used_unanswered_loop
import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import IpLayer.Top.Routes.SelectSource4Loop
import IpLayer.Top.Routes.SelectSource6Loop
import IpLayer.Lemmas.Host.IsDirect4Loop
import CidrFacts
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Effect lemmas for source selection, address updates, and timers in `interface`

Totality and frame lemmas for `Used::source_for`, `interface::source_for`,
`Used::neighbor`, `Used::may_ask`, `Used::withdraw`, `Used::install`,
`Used::replace`, `Used::answer_broadcasts`, and `Used::unanswered`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- `Used::source_for` always returns. -/
theorem used_source_for_ok {D : Type _} (self : interface.Used D)
    (to_ : fictionet_core.addresses.Address) :
    ∃ r, interface.Used.source_for self to_ = ok r := by
  unfold interface.Used.source_for
  obtain ⟨v4, n4, v6, n6, hsplit, _⟩ := IpGiven.given_addrs_split_spec self.own
  simp only [hsplit, Std.bind_ok, Std.uncurry_apply_pair]
  cases to_ with
  | V4 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨res, hres, _⟩ :=
      IpLayerRoutes.select_source4_rfc (Array.to_slice v4) n4 (core.num.U32.from_be_bytes a)
    simp only [hres, Std.bind_ok]
    cases res with
    | none => exact ⟨none, rfl⟩
    | some own =>
      unfold fictionet_core.addresses.Address.v4
      simp only [lift, Std.bind_ok]
      exact ⟨_, rfl⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨res, hres, _⟩ :=
      IpLayerRoutes.select_source6_rfc (Array.to_slice v6) n6 (core.num.U128.from_be_bytes a)
    simp only [hres, Std.bind_ok]
    cases res with
    | none => exact ⟨none, rfl⟩
    | some own =>
      unfold fictionet_core.addresses.Address.v6
      simp only [lift, Std.bind_ok]
      exact ⟨_, rfl⟩

/-- `interface::source_for` always returns. -/
theorem source_for_ok {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (to_ : fictionet_core.addresses.Address) :
    ∃ r, interface.source_for ports port to_ = ok r := by
  unfold interface.source_for
  rw [at_ok]
  simp only [Std.bind_ok]
  cases (ports.val[port.val]?).bind (·.used) with
  | none => exact ⟨none, rfl⟩
  | some used => exact used_source_for_ok used to_

/-- `Used::neighbor` always returns given `nd::Nd::resolved` totality on `RouterLink`. -/
theorem used_neighbor_ok {D : Type _} (self : interface.Used D)
    (address : fictionet_core.addresses.Address)
    (hres : ∀ a : U128, ∃ hw,
      fictionet_layer_link.nd.Nd.resolved Places.placesMem self.link.nd a = ok hw) :
    ∃ n, interface.Used.neighbor self address = ok n ∧ n.address = address := by
  unfold interface.Used.neighbor
  cases address with
  | V4 a => exact ⟨⟨.V4 a, none⟩, rfl, rfl⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨hw, hhw⟩ := hres (core.num.U128.from_be_bytes a)
    exact ⟨⟨.V6 a, hw⟩, by simp only [hhw, Std.bind_ok], rfl⟩

/-- `Used::may_ask` always returns given `nd::Nd::assigned_source` totality on `RouterLink`. -/
theorem used_may_ask_ok {D : Type _} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address)
    (has : ∃ src, fictionet_layer_link.nd.Nd.assigned_source Places.placesMem self.link.nd = ok src) :
    ∃ b, interface.Used.may_ask self hop = ok b := by
  unfold interface.Used.may_ask
  cases hop with
  | V4 a =>
    obtain ⟨o, ho⟩ := used_source_for_ok self (.V4 a)
    exact ⟨core.option.Option.is_some o, by simp only [ho, Std.bind_ok]⟩
  | V6 _ =>
    obtain ⟨src, hsrc⟩ := has
    exact ⟨src != 0#u128, by simp only [hsrc, Std.bind_ok]⟩

/-- `Used::no_source6` always returns given `nd::Nd::assigned_source` and `nd::Nd::has_tentative`
totality on `RouterLink`. -/
theorem used_no_source6_ok {D : Type _} (self : interface.Used D)
    (has : ∃ src, fictionet_layer_link.nd.Nd.assigned_source Places.placesMem self.link.nd = ok src)
    (htent : ∃ t, fictionet_layer_link.nd.Nd.has_tentative Places.placesMem self.link.nd = ok t) :
    ∃ b, interface.Used.no_source6 self = ok b := by
  unfold interface.Used.no_source6
  obtain ⟨src, hsrc⟩ := has
  obtain ⟨t, ht⟩ := htent
  exact ⟨(decide (src = 0#u128)) && (!t), by cases t <;> simp [hsrc, ht]⟩

/-- `Used::withdraw` updates only `self.link`, given `Link::call` totality on `RouterLink`. -/
theorem used_withdraw_ok {D : Type _} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address)
    (hcall : ∀ call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem self.link now call = ok (ans, l')) :
    ∃ l', interface.Used.withdraw self now address = ok { self with link := l' } := by
  unfold interface.Used.withdraw
  cases address with
  | V4 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨_, l', hl⟩ := hcall (.Address4 (.Withdraw (core.num.U32.from_be_bytes a)))
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair]⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨_, l', hl⟩ := hcall (.Address (.Withdraw (core.num.U128.from_be_bytes a)))
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- `Used::install` updates only `self.link`, given `Link::call` totality on `RouterLink`. -/
theorem used_install_ok {D : Type _} (self : interface.Used D) (now : U64)
    (address : fictionet_core.addresses.Address) (anycast : Bool)
    (hcall : ∀ call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem self.link now call = ok (ans, l')) :
    ∃ l', interface.Used.install self now address anycast = ok { self with link := l' } := by
  unfold interface.Used.install
  cases address with
  | V4 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨_, l', hl⟩ := hcall (.Address4 (.Install (core.num.U32.from_be_bytes a)))
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair]⟩
  | V6 a =>
    simp only [lift, Std.bind_ok]
    obtain ⟨_, l', hl⟩ :=
      hcall (.Address (.Install (core.num.U128.from_be_bytes a) anycast none none))
    exact ⟨l', by simp only [hl, Std.bind_ok, Std.uncurry_apply_pair]⟩

/-- `Used::replace_loop0` preserves every field of `self` other than `link`. -/
theorem used_replace_loop0_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hcall : ∀ (l : PlacesLink) call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem l now call = ok (ans, l')) :
    ∃ l', interface.Used.replace_loop0 self now old new at_ = ok { self with link := l' } := by
  generalize hrem : (Slice.len old).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.replace_loop0]
    by_cases hlt : at_ < Slice.len old
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < old.length := by scalar_tac
      have hidx : Slice.index_usize old at_ = ok old.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := listed_ok hk new (old.val[at_.val]).address
      simp only [hidx, CidrFacts.address_eq, Std.bind_ok, hb]
      obtain ⟨l1, hl1⟩ : ∃ l1,
          (if b then ok self else interface.Used.withdraw self now (old.val[at_.val]).address) =
            ok { self with link := l1 } := by
        cases b with
        | true => exact ⟨self.link, rfl⟩
        | false => exact used_withdraw_ok self now _ (hcall self.link)
      simp only [hl1, Std.bind_ok]
      obtain ⟨o, ho⟩ := hk.anycast_of old.val[at_.val]
      simp only [ho, Std.bind_ok]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len old) (by scalar_tac)
      cases o with
      | none =>
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) { self with link := l1 } nxt rfl
      | some anycast =>
        obtain ⟨b1, hb1⟩ := listed_ok hk old anycast
        simp only [hb1, Std.bind_ok]
        cases b1 with
        | true =>
          simp only [↓reduceIte, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l1 } nxt rfl
        | false =>
          obtain ⟨b2, hb2⟩ := lists_anycast_ok hk new anycast
          simp only [Bool.false_eq_true, ↓reduceIte, hb2, Std.bind_ok]
          cases b2 with
          | true =>
            simp only [↓reduceIte, hnxt, Std.bind_ok]
            exact ih _ (by scalar_tac) { self with link := l1 } nxt rfl
          | false =>
            obtain ⟨l2, hl2⟩ := used_withdraw_ok { self with link := l1 } now anycast (hcall l1)
            simp only [Bool.false_eq_true, ↓reduceIte, hl2, hnxt, Std.bind_ok]
            exact ih _ (by scalar_tac) { self with link := l2 } nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨self.link, rfl⟩

/-- `Used::replace_loop1` preserves every field of `self` other than `link`. -/
theorem used_replace_loop1_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D) (now : U64)
    (old new : Slice fictionet_core.addresses.Cidr) (at_ : Usize)
    (hcall : ∀ (l : PlacesLink) call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem l now call = ok (ans, l')) :
    ∃ l', interface.Used.replace_loop1 self now old new at_ = ok { self with link := l' } := by
  generalize hrem : (Slice.len new).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing self at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.replace_loop1]
    by_cases hlt : at_ < Slice.len new
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < new.length := by scalar_tac
      have hidx : Slice.index_usize new at_ = ok new.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := listed_ok hk old (new.val[at_.val]).address
      have hpref : ∃ s, core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_core.addresses.Cidr)
          new { «end» := at_ } = ok s := by
        have hle : at_.val ≤ new.length := by scalar_tac
        simp only [core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index, hle, ↓reduceIte]
        exact ⟨_, rfl⟩
      obtain ⟨s, hs⟩ := hpref
      obtain ⟨b1, hb1⟩ := listed_ok hk s (new.val[at_.val]).address
      simp only [hidx, CidrFacts.address_eq, Std.bind_ok, hb, hs, hb1]
      obtain ⟨l1, hl1⟩ : ∃ l1,
          (if (¬ b) && (¬ b1) then interface.Used.install self now (new.val[at_.val]).address false
           else ok self) = ok { self with link := l1 } := by
        split
        · exact used_install_ok self now _ false (hcall self.link)
        · exact ⟨self.link, rfl⟩
      simp only [hl1, Std.bind_ok]
      obtain ⟨o, ho⟩ := hk.anycast_of new.val[at_.val]
      simp only [ho, Std.bind_ok]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len new) (by scalar_tac)
      cases o with
      | none =>
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) { self with link := l1 } nxt rfl
      | some anycast =>
        obtain ⟨b2, hb2⟩ := listed_ok hk new anycast
        simp only [hb2, Std.bind_ok]
        cases b2 with
        | true =>
          simp only [↓reduceIte, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l1 } nxt rfl
        | false =>
          obtain ⟨l2, hl2⟩ := used_install_ok { self with link := l1 } now anycast true (hcall l1)
          simp only [Bool.false_eq_true, ↓reduceIte, hl2, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) { self with link := l2 } nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨self.link, rfl⟩

/-- `Used::replace` updates only `self.link` and sets `self.own := own`. -/
theorem used_replace_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D) (now : U64)
    (own : fictionet_layer_ip.given.GivenAddrs)
    (hcall : ∀ (l : PlacesLink) call, ∃ ans l',
      fictionet_layer_link.Link.call Places.placesMem l now call = ok (ans, l')) :
    ∃ l', interface.Used.replace self now own = ok { self with link := l', own } := by
  unfold interface.Used.replace
  obtain ⟨old, hold, _⟩ := IpGiven.given_addrs_as_slice self.own
  obtain ⟨new, hnew, _⟩ := IpGiven.given_addrs_as_slice own
  obtain ⟨l1, hl1⟩ := used_replace_loop0_ok hk self now old new 0#usize hcall
  obtain ⟨l2, hl2⟩ := used_replace_loop1_ok hk { self with link := l1 } now old new 0#usize hcall
  refine ⟨l2, ?_⟩
  simp only [hold, hnew, hl1, hl2, Std.bind_ok]

/-- `Used::answer_broadcasts_loop` returns a broadcast array and a count at most 4. -/
theorem used_answer_broadcasts_loop_ok (v4 : Slice fictionet_layer_ip.Cidr4)
    (broadcasts : Std.Array U32 4#usize) (count at_ : Usize) (hc : count.val ≤ 4) :
    ∃ b' c', interface.Used.answer_broadcasts_loop v4 broadcasts count at_ = ok (b', c') ∧
      c'.val ≤ 4 := by
  generalize hrem : (Slice.len v4).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing broadcasts count at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.answer_broadcasts_loop]
    simp only [lift, Std.bind_ok]
    by_cases hcond : at_ < Slice.len v4 && count < Slice.len (Array.to_slice broadcasts)
    · simp only [hcond, ↓reduceIte]
      have hlt : at_.val < v4.length := by scalar_tac
      have hclt : count.val < 4 := by
        have : count.val < (Slice.len (Array.to_slice broadcasts)).val := by scalar_tac
        simpa [Slice.len_val, Slice.length, Array.val_to_slice, broadcasts.property] using this
      have hidx : Slice.index_usize v4 at_ = ok v4.val[at_.val] := by
        simp [Slice.index_usize, hlt]
      simp only [hidx, Std.bind_ok]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len v4) hlt
      by_cases hp : (v4.val[at_.val]).prefix < 31#u8
      · simp only [hp, ↓reduceIte]
        obtain ⟨m, hm, _⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec (v4.val[at_.val]).prefix)
        obtain ⟨a, ha⟩ : ∃ a, Array.update broadcasts count
            ((v4.val[at_.val]).address ||| ~~~m) = ok a := by
          simp [Array.update, hclt]
        obtain ⟨c2, hc2, hc2v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := count) (y := 1#usize) (by scalar_tac))
        simp only [hm, ha, hc2, hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) a c2 nxt (by scalar_tac) rfl
      · simp only [hp, ↓reduceIte, hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) broadcasts count nxt hc rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨broadcasts, count, rfl, hc⟩

/-- `Used::answer_broadcasts` updates only `self.link`, given `Link::set_ipv4_broadcasts` totality. -/
theorem used_answer_broadcasts_ok {D : Type _} (self : interface.Used D)
    (v4 : Slice fictionet_layer_ip.Cidr4)
    (hbcast : ∀ s : Slice U32, s.length ≤ 4 → ∃ l',
      fictionet_layer_link.Link.set_ipv4_broadcasts Places.placesMem self.link s = ok l') :
    ∃ l', interface.Used.answer_broadcasts self v4 = ok { self with link := l' } := by
  unfold interface.Used.answer_broadcasts
  obtain ⟨b1, cnt, hloop, hcnt⟩ :=
    used_answer_broadcasts_loop_ok v4 (Array.repeat 4#usize 0#u32) 0#usize 0#usize (by decide)
  have hs : ∃ s, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice U32)) b1 { «end» := cnt } = ok s ∧
      s.length ≤ 4 := by
    have hl : cnt.val ≤ b1.to_slice.length := by simp [b1.property]; omega
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq,
      exists_eq_left']
    simp [Slice.length, Array.to_slice, List.slice, b1.property]
  obtain ⟨s, hs, hslen⟩ := hs
  obtain ⟨l', hl'⟩ := hbcast s hslen
  refine ⟨l', ?_⟩
  simp only [hloop, hs, hl', Std.bind_ok, Std.uncurry_apply_pair]

/-- `Used::unanswered_loop` terminates given `Link::pull` totality and a strictly decreasing rank
on non-unreachable upward pulls. -/
theorem used_unanswered_loop_ok {D : Type _} (now : U64) (self : interface.Used D)
    (rank : PlacesLink → Nat)
    (hpull : ∀ l : PlacesLink, ∃ p l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (p, l'))
    (hdec : ∀ l report l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (.Up report, l') →
      (∀ au, report ≠ .Unreachable au) → rank l' < rank l) :
    ∃ o l', interface.Used.unanswered_loop now self =
      ok (o, self.device, l', self.device_mtu, self.own, self.limit, self.counts,
        self.waiting, self.wake, self.is_blocked, self.has_more) := by
  generalize hk : rank self.link = k
  induction k using Nat.strong_induction_on generalizing self with
  | _ k ih =>
    subst hk
    rw [interface.Used.unanswered_loop]
    obtain ⟨p, l, hp⟩ := hpull self.link
    simp only [hp, Std.bind_ok]
    cases p with
    | Up report =>
      cases report with
      | Unreachable au => exact ⟨some (au.next_hop, au.reason), l, rfl⟩
      | Packet _ =>
        exact ih (rank l) (hdec self.link _ l hp (fun _ h => by cases h)) { self with link := l } rfl
      | Address _ =>
        exact ih (rank l) (hdec self.link _ l hp (fun _ h => by cases h)) { self with link := l } rfl
      | Parameters _ =>
        exact ih (rank l) (hdec self.link _ l hp (fun _ h => by cases h)) { self with link := l } rfl
    | Taken => exact ⟨none, l, rfl⟩
    | Nothing => exact ⟨none, l, rfl⟩

/-- `Used::unanswered` terminates and updates only `self.link`. -/
theorem used_unanswered_ok {D : Type _} (self : interface.Used D) (now : U64)
    (rank : PlacesLink → Nat)
    (hpull : ∀ l : PlacesLink, ∃ p l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (p, l'))
    (hdec : ∀ l report l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
        Places.placesMem l now = ok (.Up report, l') →
      (∀ au, report ≠ .Unreachable au) → rank l' < rank l) :
    ∃ o l', interface.Used.unanswered self now = ok (o, { self with link := l' }) := by
  unfold interface.Used.unanswered
  obtain ⟨o, l', hloop⟩ := used_unanswered_loop_ok now self rank hpull hdec
  exact ⟨o, l', by simp only [hloop, Std.bind_ok]; rfl⟩

end RouterProofs.Effect.Interface
