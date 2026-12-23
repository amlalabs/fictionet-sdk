import StackProofs.Top.Glue.PollConfigureBareIpLink
import StackProofs.Top.Glue.PollConfigureDisabledV6Link
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollConfigureLinkHeld
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureAddress4
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureBroadcasts
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureRequest

/-! # The Link half of `configure` returns, on each medium

Its loops end because each withdrawal takes one address out of Link's table. `LinkRequestsRun`
holds what they ask of Link: every address request returns and leaves a Link that takes the
next one. Ethernet with IPv6, Ethernet without it, and a bare IP link each have it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip (Cidr4 Cidr6)
open StackEffect.Tx (linkMem)

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- The requests of a configuration at `now` return, on every Link with `Takes`. -/
structure LinkRequestsRun (now : U64) (Takes : StackDriven.LinkState → Prop) : Prop where
  address4 : ∀ {link} (request : fictionet_interface_packets.Address4Request), Takes link →
    ∃ next, fictionet_layer_link.Link.address4 linkMem link request = ok next ∧ Takes next
  broadcasts : ∀ {link} (addresses : Slice U32), Takes link →
    ∃ next, fictionet_layer_link.Link.set_ipv4_broadcasts linkMem link addresses = ok next ∧ Takes next
  request : ∀ {link} (request : fictionet_interface_packets.AddressRequest), Takes link →
    ∃ next, fictionet_layer_link.discovery.Link.request linkMem link now request = ok next ∧ Takes next
  rows4 : ∀ {link}, Takes link → link.addresses_len.val ≤ 4
  own : ∀ {link}, Takes link →
    link.nd.own_len.val ≤ 4 ∧ ((heldOwn link).map fictionet_layer_link.nd.Own.address).Nodup

variable {now : U64} {Takes : StackDriven.LinkState → Prop}

/-- Withdrawing the first held IPv4 address shortens the table. -/
private theorem withdraw_first_shortens {link next : StackDriven.LinkState} {address : U32}
    (some_ : 0 < link.addresses_len.val) (held : Array.index_usize link.addresses 0#usize = ok address)
    (run : fictionet_layer_link.Link.address4 linkMem link (.Withdraw address) = ok next) :
    next.addresses_len.val < link.addresses_len.val := by
  have read : Slice.index_usize link.addresses.to_slice 0#usize = ok address := by
    obtain ⟨a, ha, av⟩ := Library.ok_of_spec (Array.index_usize_spec link.addresses 0#usize (by scalar_tac))
    obtain ⟨b, hb, bv⟩ := Library.ok_of_spec (Slice.index_usize_spec link.addresses.to_slice 0#usize (by
      simp [Slice.length, Array.val_to_slice, link.addresses.property]))
    have same : a = b := by rw [av, bv]; simp only [Array.val_to_slice]
    rw [ha] at held
    rw [hb, ← same, Library.ok_inj held]
  have first : fictionet_layer_link.Link.place4 linkMem link address = ok 0#usize := by
    unfold fictionet_layer_link.Link.place4
    rw [show linkMem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref link.addresses = ok link.addresses.to_slice from rfl,
      Std.bind_ok, fictionet_layer_link.Link.place4_loop, ite_eq_left (by scalar_tac), read, Std.bind_ok,
      ite_eq_left rfl]
  change fictionet_layer_link.Link.withdraw4 linkMem link address = ok next at run
  unfold fictionet_layer_link.Link.withdraw4 at run
  rw [first, Std.bind_ok, ite_eq_right (by scalar_tac)] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨len, count, run⟩ := Library.bind_ok_inv run
  iterate 2 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  obtain ⟨len', sub, value⟩ := Library.ok_of_spec (Usize.sub_spec (x := link.addresses_len) (y := 1#usize)
    (by scalar_tac))
  obtain rfl := Library.ok_inj (count.symm.trans sub)
  change len.val < link.addresses_len.val
  scalar_tac

theorem LinkRequestsRun.clear4 (runs : LinkRequestsRun now Takes) :
    ∀ (left : Nat) {link : StackDriven.LinkState}, link.addresses_len.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop0 link = ok out ∧ Takes (unpackLoop0 out) := by
  intro left
  induction left with
  | zero =>
    intro link bound takes
    rw [Stack.configure_loop0.eq_def, ite_eq_right (by
      intro more; change (0#usize : Usize).val < link.addresses_len.val at more; simp at more; omega)]
    exact ⟨_, rfl, takes⟩
  | succ left ih =>
    intro link bound takes
    have fits := runs.rows4 takes
    rw [Stack.configure_loop0.eq_def]
    split
    · rename_i more
      have more : 0 < link.addresses_len.val := by
        change (0#usize : Usize).val < link.addresses_len.val at more; simpa using more
      obtain ⟨held, read, _⟩ := Library.ok_of_spec (Array.index_usize_spec link.addresses 0#usize (by scalar_tac))
      obtain ⟨next, withdraws, takes⟩ := runs.address4 (.Withdraw held) takes
      have shorter := withdraw_first_shortens more read withdraws
      obtain ⟨out, rest, after⟩ := ih (by omega) takes
      exact ⟨out, by simp only [read, withdraws, rest, Std.bind_ok], after⟩
    · exact ⟨_, rfl, takes⟩

private theorem contains_addr6_returns (asked : Array Cidr6 8#usize) (limit : Usize) (address : U128) :
    ∃ found, contains_addr6 asked limit address = ok found := by
  have loop : ∀ (left : Nat) (seen : Bool) (limit at_ : Usize), limit.val ≤ 8 → limit.val - at_.val ≤ left →
      ∃ found, contains_addr6_loop asked address limit seen at_ = ok found := by
    intro left
    induction left with
    | zero =>
      intro seen limit at_ _ bound
      rw [contains_addr6_loop.eq_def, ite_eq_right (by intro more; change at_.val < limit.val at more; omega)]
      exact ⟨_, rfl⟩
    | succ left ih =>
      intro seen limit at_ fits bound
      rw [contains_addr6_loop.eq_def]
      split
      · rename_i more
        have more : at_.val < limit.val := more
        obtain ⟨cidr, read, _⟩ := Library.ok_of_spec (Array.index_usize_spec asked at_ (by scalar_tac))
        obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        have closer : limit.val - next.val ≤ left := by rw [sum]; change limit.val - (at_.val + 1) ≤ left; omega
        simp only [read, adds, Std.bind_ok]
        split <;> simpa only [Std.bind_ok] using ih _ limit next fits closer
      · exact ⟨_, rfl⟩
  unfold contains_addr6
  rw [StackEffect.iface_max_addr_count_eq, Std.bind_ok]
  split
  · rename_i less
    have less : limit.val < 8 := less
    simpa only [Std.bind_ok] using loop _ false limit 0#usize (by omega) (Nat.le_refl _)
  · simpa only [Std.bind_ok] using loop _ false 8#usize 0#usize (by simp) (Nat.le_refl _)

theorem LinkRequestsRun.withdraw6 (runs : LinkRequestsRun now Takes) (asked : Array Cidr6 8#usize) (limit : Usize) :
    ∀ (left : Nat) {link : StackDriven.LinkState} (at_ : Usize), link.nd.own_len.val - at_.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop2 asked now limit link at_ = ok out ∧ Takes (unpackLoop3 out) := by
  intro left
  induction left with
  | zero =>
    intro link at_ bound takes
    rw [Stack.configure_loop2.eq_def, ite_eq_right (by
      intro more; change at_.val < link.nd.own_len.val at more; omega)]
    exact ⟨_, rfl, takes⟩
  | succ left ih =>
    intro link at_ bound takes
    rw [Stack.configure_loop2.eq_def]
    split
    · rename_i more
      have more : at_.val < link.nd.own_len.val := more
      obtain ⟨small, distinct⟩ := runs.own takes
      obtain ⟨own, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec link.nd.own at_ (by scalar_tac))
      obtain ⟨wanted, asks⟩ := contains_addr6_returns asked limit own.address
      simp only [read, asks, Std.bind_ok]
      split
      · obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        obtain ⟨out, rest, after⟩ := ih next (by rw [sum]; change link.nd.own_len.val - (at_.val + 1) ≤ left; omega) takes
        exact ⟨out, by simp only [adds, rest, Std.bind_ok], after⟩
      · obtain ⟨next, withdraws, after⟩ := runs.request (.Withdraw own.address) takes
        have shorter : next.nd.own_len.val < link.nd.own_len.val := by
          obtain ⟨rows, _⟩ := request_withdraw_heldOwn small distinct withdraws
          have inside : own ∈ heldOwn link := by
            refine List.mem_iff_getElem?.mpr ⟨at_.val, ?_⟩
            rw [heldOwn, List.getElem?_take_of_lt more]
            exact index_usize_read read
          have fewer : (heldOwn next).length < (heldOwn link).length := by
            rw [rows]
            exact List.length_filter_lt_length_iff_exists.mpr ⟨own, inside, by simp⟩
          have size : ∀ l : StackDriven.LinkState, l.nd.own_len.val ≤ 4 → (heldOwn l).length = l.nd.own_len.val := by
            intro l fits
            rw [heldOwn, List.length_take, show l.nd.own.val.length = 4 from l.nd.own.property]
            omega
          rw [size link small, size next (runs.own after).1] at fewer
          exact fewer
        obtain ⟨out, rest, last⟩ := ih at_ (by omega) after
        exact ⟨out, by simp only [withdraws, rest, Std.bind_ok], last⟩
    · exact ⟨_, rfl, takes⟩

theorem LinkRequestsRun.install6 (runs : LinkRequestsRun now Takes) (asked : Array Cidr6 8#usize) {limit : Usize}
    (fits : limit.val ≤ 8) :
    ∀ (left : Nat) {link : StackDriven.LinkState} (at_ : Usize), limit.val - at_.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop3 asked now limit link at_ = ok out ∧ Takes out := by
  intro left
  induction left with
  | zero =>
    intro link at_ bound takes
    rw [Stack.configure_loop3.eq_def, ite_eq_right (by intro more; change at_.val < limit.val at more; omega)]
    exact ⟨_, rfl, takes⟩
  | succ left ih =>
    intro link at_ bound takes
    rw [Stack.configure_loop3.eq_def]
    split
    · rename_i more
      have more : at_.val < limit.val := more
      obtain ⟨cidr, read, _⟩ := Library.ok_of_spec (Array.index_usize_spec asked at_ (by scalar_tac))
      obtain ⟨place, found⟩ := LinkLayerNdCore.own_place_spec link.nd cidr.address (runs.own takes).1
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have closer : limit.val - next.val ≤ left := by rw [sum]; change limit.val - (at_.val + 1) ≤ left; omega
      simp only [read, found.run, adds, Std.bind_ok]
      split
      · obtain ⟨installed, installs, after⟩ := runs.request (.Install cidr.address false none none) takes
        simp only [installs, Std.bind_ok]
        exact ih next closer after
      · simpa only [Std.bind_ok] using ih next closer takes
    · exact ⟨_, rfl, takes⟩

/-! ## The receive limit

The configuration does not read it, so the laws of a Link without one are those of this Link. -/

theorem LinkRequestsRun.any_receive_limit (runs : LinkRequestsRun now Takes) :
    LinkRequestsRun now fun link => Takes (unboundedReceive link) where
  address4 := fun {link} request takes => by
    obtain ⟨next, run, after⟩ := runs.address4 request takes
    exact ⟨ReceiveLimit.withLimit link.receive_limit next,
      (ReceiveLimit.address4_kept linkMem request run).1 link.receive_limit, by
        have same := (ReceiveLimit.address4_kept linkMem request run).2
        rw [← same] at after; exact after⟩
  broadcasts := fun {link} addresses takes => by
    obtain ⟨next, run, after⟩ := runs.broadcasts addresses takes
    exact ⟨ReceiveLimit.withLimit link.receive_limit next,
      (ReceiveLimit.set_ipv4_broadcasts_kept linkMem addresses run).1 link.receive_limit, by
        have same := (ReceiveLimit.set_ipv4_broadcasts_kept linkMem addresses run).2
        rw [← same] at after; exact after⟩
  request := fun {link} request takes => by
    obtain ⟨next, run, after⟩ := runs.request request takes
    exact ⟨ReceiveLimit.withLimit link.receive_limit next,
      (ReceiveLimit.request_kept linkMem now request run).1 link.receive_limit, by
        have same := (ReceiveLimit.request_kept linkMem now request run).2
        rw [← same] at after; exact after⟩
  rows4 := fun {link} takes => runs.rows4 (link := unboundedReceive link) takes
  own := fun {link} takes => runs.own (link := unboundedReceive link) takes

/-! ## The three media -/

theorem linkRequestsRun_ethernet (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun now fun link => ∃ target l h, target.val ≤ now.val ∧
      LinkClockRel c₀ link target l h ∧ LinkLayerArp.EmptySpaced link where
  address4 := fun request ⟨target, _, _, early, rel, spaced⟩ =>
    let ⟨next, run, _, after⟩ := rel.address4_step request
    ⟨next, run, target, _, _, early, after, spaced.address4 run⟩
  broadcasts := fun addresses ⟨target, _, _, early, rel, spaced⟩ =>
    let ⟨next, run, _, after⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    ⟨next, run, target, _, _, early, after, spaced.set_ipv4_broadcasts run⟩
  request := fun request ⟨_, _, _, early, rel, spaced⟩ =>
    let ⟨next, _, _, _, run, _, _, after⟩ := rel.request6_step early request
    ⟨next, run, now, _, _, Nat.le_refl _, after, spaced.request run⟩
  rows4 := fun ⟨_, _, _, _, ⟨_, body⟩, _⟩ => body.at_target.inv.addrs4_len
  own := fun ⟨_, _, _, _, rel, _⟩ => rel.rows_fit

theorem linkRequestsRun_noIpv6 (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun now fun link => ∃ target l h,
      DisabledV6EthClockRel c₀ link target l h ∧ LinkLayerArp.EmptySpaced link where
  address4 := fun request ⟨target, _, _, rel, spaced⟩ =>
    let ⟨next, run, after, _⟩ := rel.address4_step request
    ⟨next, run, target, _, _, after, spaced.address4 run⟩
  broadcasts := fun addresses ⟨target, _, _, rel, spaced⟩ =>
    let ⟨next, run, after, _⟩ := rel.set_ipv4_broadcasts_step (fun _ => spaced) addresses
    ⟨next, run, target, _, _, after, spaced.set_ipv4_broadcasts run⟩
  request := fun request ⟨target, l, h, rel, spaced⟩ => ⟨_, rel.request6_run now request, target, l, h, rel, spaced⟩
  rows4 := fun ⟨_, _, _, rel, _⟩ => let ⟨_, body⟩ := rel.at_target; body.inv.shadow.addrs4_len
  own := fun ⟨_, _, _, rel, _⟩ => rel.at_target.rows_fit

theorem linkRequestsRun_bareIp (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun now fun link => ∃ l h, BareIpConfigRel c₀ link l h where
  address4 := fun request ⟨_, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.address4_step request
    ⟨next, run, _, _, after⟩
  broadcasts := fun addresses ⟨_, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.set_ipv4_broadcasts_step addresses
    ⟨next, run, _, _, after⟩
  request := fun request ⟨_, _, rel⟩ =>
    let ⟨next, _, _, run, after, _⟩ := rel.request6_step now request
    ⟨next, run, _, _, after⟩
  rows4 := fun ⟨_, _, _, body⟩ => body.inv.addrs4_len
  own := fun ⟨_, _, rel⟩ => rel.rows_fit

#print axioms LinkRequestsRun.any_receive_limit
#print axioms linkRequestsRun_ethernet
#print axioms linkRequestsRun_noIpv6
#print axioms linkRequestsRun_bareIp
#print axioms LinkRequestsRun.clear4
#print axioms LinkRequestsRun.withdraw6
#print axioms LinkRequestsRun.install6

end StackGlue.Poll
