import StackProofs.Effect.Stack.ConfigureLoops
import LinkLayer.Top.Address4
import StackProofs.Top.Glue.PollConfigureAsked4
import StackProofs.Top.Glue.PollConfigureBareIpLink
import StackProofs.Top.Glue.PollConfigureDisabledV6Link
import StackProofs.Top.Glue.PollConfigureLinkClockRel
import StackProofs.Top.Glue.PollConfigureLinkHeld
import StackProofs.Top.Glue.PollEntryDisabledV6LinkClock
import StackProofs.Top.Glue.PollNetTraceReceiveLimitConfigureCourse
import LinkLayer.Top.Form.Addresses6
import LinkLayer.Top.Form.DeviceMtu
import LinkLayer.Top.HasIpv4Broadcasts

/-! # The Link half of `configure` returns, on each medium

Its loops end because each withdrawal takes one address out of Link's table. `LinkRequestsRun`
holds what they ask of Link: every address request returns and leaves a Link that takes the
next one. Ethernet with IPv6, Ethernet without it, and a bare IP link each have it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open fictionet_layer_ip (Cidr4 Cidr6)

set_option autoImplicit false

open LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- The requests of a configuration at `now` return, on every Link with `Takes`. -/
structure LinkRequestsRun (now : U64) (Takes : lm.State → Prop) : Prop where
  address4 : ∀ {link} (request : fictionet_interface_packets.Address4Request), Takes link →
    ∃ next, fictionet_layer_link.Link.address4 lm.mem link request = ok next ∧ Takes next
  broadcasts : ∀ {link} (addresses : Slice U32), Takes link →
    ∃ next, fictionet_layer_link.Link.set_ipv4_broadcasts lm.mem link addresses = ok next ∧ Takes next
  request : ∀ {link} (request : fictionet_interface_packets.AddressRequest), Takes link →
    ∃ next, fictionet_layer_link.discovery.Link.request lm.mem link now request = ok next ∧ Takes next
  rows4 : ∀ {link}, Takes link → link.addresses_len.val ≤ 4
  rows6 : ∀ {link}, Takes link → Addresses6Fit link

variable {now : U64} {Takes : lm.State → Prop}

theorem LinkRequestsRun.withdraw4 {im : IpMemory} (runs : LinkRequestsRun now Takes) (asked : Array Cidr4 8#usize) (limit : Usize) :
    ∀ (left : Nat) {link : lm.State} (at_ : Usize), link.addresses_len.val - at_.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop0 lm.mem im.mem asked limit link at_ = ok out ∧ Takes (unpackLoop0 out) := by
  intro left
  induction left with
  | zero =>
    intro link at_ bound takes
    rw [StackEffect.configure_loop0_eq, ite_eq_right (by
      intro more; change at_.val < link.addresses_len.val at more; omega)]
    exact ⟨_, rfl, takes⟩
  | succ left ih =>
    intro link at_ bound takes
    rw [StackEffect.configure_loop0_eq]
    split
    · rename_i more
      have more : at_.val < link.addresses_len.val := more
      have small := runs.rows4 takes
      obtain ⟨held, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec link.addresses at_ (by scalar_tac))
      obtain ⟨wanted, asks, -⟩ := contains_addr4_answers asked limit held
      simp only [read, asks, Std.bind_ok]
      split
      · obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        obtain ⟨out, rest, after⟩ := ih next (by rw [sum]; change link.addresses_len.val - (at_.val + 1) ≤ left; omega) takes
        exact ⟨out, by simp only [adds, rest, Std.bind_ok], after⟩
      · obtain ⟨next, withdraws, after⟩ := runs.address4 (.Withdraw held) takes
        have inside : held ∈ link.addresses.val.take link.addresses_len.val := by
          refine List.mem_iff_getElem?.mpr ⟨at_.val, ?_⟩
          rw [List.getElem?_take_of_lt more]
          exact index_usize_read read
        have shorter := (LinkAddress4.withdraw_shortens inside withdraws).1
        obtain ⟨out, rest, last⟩ := ih at_ (by omega) after
        exact ⟨out, by simp only [withdraws, rest, Std.bind_ok], last⟩
    · exact ⟨_, rfl, takes⟩

/-- The broadcasts of a configuration are set, or Link holds them already. -/
theorem LinkRequestsRun.settle_broadcasts (runs : LinkRequestsRun now Takes) {link : lm.State}
    (addresses : Slice U32) (takes : Takes link) : ∃ same next,
      fictionet_layer_link.Link.has_ipv4_broadcasts lm.mem link addresses = ok same ∧
      (if same then ok link else fictionet_layer_link.Link.set_ipv4_broadcasts lm.mem link addresses) = ok next ∧
      Takes next := by
  obtain ⟨same, asks, _⟩ := LinkLayerTop.has_ipv4_broadcasts_answers link addresses
  cases same with
  | true => exact ⟨true, link, asks, rfl, takes⟩
  | false =>
    obtain ⟨next, sets, after⟩ := runs.broadcasts addresses takes
    exact ⟨false, next, asks, sets, after⟩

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
    ∀ (left : Nat) {link : lm.State} (at_ : Usize), link.nd.own_len.val - at_.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop2 lm.mem asked now limit link at_ = ok out ∧ Takes (unpackLoop3 out) := by
  intro left
  induction left with
  | zero =>
    intro link at_ bound takes
    rw [StackEffect.configure_loop2_eq, ite_eq_right (by
      intro more; change at_.val < link.nd.own_len.val at more; omega)]
    exact ⟨_, rfl, takes⟩
  | succ left ih =>
    intro link at_ bound takes
    rw [StackEffect.configure_loop2_eq]
    split
    · rename_i more
      have more : at_.val < link.nd.own_len.val := more
      obtain ⟨small, distinct⟩ := runs.rows6 takes
      obtain ⟨own, read, value⟩ := Library.ok_of_spec (Array.index_usize_spec link.nd.own at_ (by scalar_tac))
      obtain ⟨wanted, asks⟩ := contains_addr6_returns asked limit own.address
      simp only [read, asks, Std.bind_ok]
      split
      · obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        obtain ⟨out, rest, after⟩ := ih next (by rw [sum]; change link.nd.own_len.val - (at_.val + 1) ≤ left; omega) takes
        exact ⟨out, by simp only [adds, rest, Std.bind_ok], after⟩
      · obtain ⟨next, withdraws, after⟩ := runs.request (.Withdraw own.address) takes
        have shorter : next.nd.own_len.val < link.nd.own_len.val := by
          obtain ⟨rows, _⟩ := LinkAddress6.withdraw_held small distinct withdraws
          have inside : own ∈ LinkAddress6.held6 link := by
            refine List.mem_iff_getElem?.mpr ⟨at_.val, ?_⟩
            rw [LinkAddress6.held6, List.getElem?_take_of_lt more]
            exact index_usize_read read
          have fewer : (LinkAddress6.held6 next).length < (LinkAddress6.held6 link).length := by
            rw [rows]
            exact List.length_filter_lt_length_iff_exists.mpr ⟨own, inside, by simp⟩
          have size : ∀ l : lm.State, l.nd.own_len.val ≤ 4 → (LinkAddress6.held6 l).length = l.nd.own_len.val := by
            intro l fits
            rw [LinkAddress6.held6, List.length_take, show l.nd.own.val.length = 4 from l.nd.own.property]
            omega
          rw [size link small, size next (runs.rows6 after).few] at fewer
          exact fewer
        obtain ⟨out, rest, last⟩ := ih at_ (by omega) after
        exact ⟨out, by simp only [withdraws, rest, Std.bind_ok], last⟩
    · exact ⟨_, rfl, takes⟩

theorem LinkRequestsRun.install6 (runs : LinkRequestsRun now Takes) (asked : Array Cidr6 8#usize) {limit : Usize}
    (fits : limit.val ≤ 8) :
    ∀ (left : Nat) {link : lm.State} (at_ : Usize), limit.val - at_.val ≤ left →
      Takes link → ∃ out, Stack.configure_loop3 lm.mem asked now limit link at_ = ok out ∧ Takes out := by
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
      obtain ⟨place, found⟩ := (runs.rows6 takes).own_place_answers cidr.address
      obtain ⟨next, adds, sum⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
      have closer : limit.val - next.val ≤ left := by rw [sum]; change limit.val - (at_.val + 1) ≤ left; omega
      simp only [read, found, adds, Std.bind_ok]
      split
      · obtain ⟨installed, installs, after⟩ := runs.request (.Install cidr.address false none none) takes
        simp only [installs, Std.bind_ok]
        exact ih next closer after
      · simpa only [Std.bind_ok] using ih next closer takes
    · exact ⟨_, rfl, takes⟩

/-! ## The receive limit

The configuration does not read it, so the laws of a Link without one are those of this Link. -/

private theorem ConfigureLinkCall.at_any_limit (now : U64) (call : ConfigureLinkCall) {link : lm.State}
    (ran : ∃ next, call.run now (LinkLayerTop.limited core.num.Usize.MAX link) = ok next ∧ Takes next) :
    ∃ next, call.run now link = ok next ∧ Takes (LinkLayerTop.limited core.num.Usize.MAX next) := by
  obtain ⟨next, run, after⟩ := ran
  have kept : next.receive_limit = core.num.Usize.MAX := (unbounded run).2.trans
    (Library.ok_inj (LinkLayerTop.limited_receive_limit _ _ lm.mem))
  have back := any_limit link.receive_limit run
  rw [LinkLayerTop.limited_limited, LinkLayerTop.limited_same (LinkLayerTop.receive_limit_eq lm.mem link)] at back
  refine ⟨_, back, ?_⟩
  rw [LinkLayerTop.limited_limited,
    LinkLayerTop.limited_same ((LinkLayerTop.receive_limit_eq lm.mem next).trans (congrArg ok kept))]
  exact after

theorem LinkRequestsRun.any_receive_limit (runs : LinkRequestsRun now Takes) :
    LinkRequestsRun (lm := lm) now fun link => Takes (LinkLayerTop.limited core.num.Usize.MAX link) where
  address4 request takes := ConfigureLinkCall.at_any_limit now (.address4 request) (runs.address4 request takes)
  broadcasts addresses takes := ConfigureLinkCall.at_any_limit now (.broadcasts addresses) (runs.broadcasts addresses takes)
  request request takes := ConfigureLinkCall.at_any_limit now (.request request) (runs.request request takes)
  rows4 takes := by simpa using runs.rows4 takes
  rows6 takes :=
    have fit := runs.rows6 takes
    ⟨by simpa using fit.few, by simpa using fit.once⟩

/-! ## The three media -/

theorem linkRequestsRun_ethernet (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun (lm := lm) now fun link => ∃ target l h, target.val ≤ now.val ∧
      LinkClockRel c₀ link target l h where
  address4 := fun request ⟨target, _, _, early, rel⟩ =>
    let ⟨next, run, _, after⟩ := rel.address4_step request
    ⟨next, run, target, _, _, early, after⟩
  broadcasts := fun addresses ⟨target, _, _, early, rel⟩ =>
    let ⟨next, run, _, after⟩ := rel.set_ipv4_broadcasts_step addresses
    ⟨next, run, target, _, _, early, after⟩
  request := fun request ⟨_, _, _, early, rel⟩ =>
    let ⟨next, _, _, _, _, run, _, _, _, after⟩ := rel.request6_step early request
    ⟨next, run, now, _, _, Nat.le_refl _, after⟩
  rows4 := fun {link} ⟨target, _, _, _, ⟨_, body⟩⟩ =>
    LinkConfigRel.addresses_few (s := { link with now := target }) ⟨_, body.at_target⟩
  rows6 := fun ⟨_, _, _, _, rel⟩ => rel.addresses6_fit

theorem linkRequestsRun_noIpv6 (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun (lm := lm) now fun link => ∃ target l h,
      DisabledV6EthClockRel c₀ link target l h where
  address4 := fun request ⟨target, _, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.address4_step request
    ⟨next, run, target, _, _, after⟩
  broadcasts := fun addresses ⟨target, _, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.set_ipv4_broadcasts_step addresses
    ⟨next, run, target, _, _, after⟩
  request := fun request ⟨target, l, h, rel⟩ => ⟨_, rel.request6_run now request, target, l, h, rel⟩
  rows4 := fun ⟨_, _, _, rel⟩ => rel.at_target.addresses_few
  rows6 := fun ⟨_, _, _, rel⟩ =>
    have fit := rel.at_target.addresses6_fit
    ⟨fit.few, fit.once⟩

theorem linkRequestsRun_bareIpLog {ahead : Prop} (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun (lm := lm) now fun link => ∃ l h, BareIpLogRel ahead c₀ link l h where
  address4 := fun request ⟨_, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.address4_step request
    ⟨next, run, _, _, after⟩
  broadcasts := fun addresses ⟨_, _, rel⟩ =>
    let ⟨next, run, after, _⟩ := rel.set_ipv4_broadcasts_step addresses
    ⟨next, run, _, _, after⟩
  request := fun request ⟨_, _, rel⟩ =>
    let ⟨next, _, _, run, after, _⟩ := rel.request6_step now request
    ⟨next, run, _, _, after⟩
  rows4 := fun ⟨_, _, rel⟩ => rel.addresses_few
  rows6 := fun ⟨_, _, rel⟩ => rel.addresses6_fit

theorem linkRequestsRun_bareIp (c₀ : _root_.Link.Calls.Config) (now : U64) :
    LinkRequestsRun (lm := lm) now fun link => ∃ l h, BareIpConfigRel c₀ link l h :=
  linkRequestsRun_bareIpLog c₀ now

end StackGlue.Poll
