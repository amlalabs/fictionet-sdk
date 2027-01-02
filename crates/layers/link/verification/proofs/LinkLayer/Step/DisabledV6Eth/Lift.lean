import LinkLayer.Lemmas.ShortFrame
import LinkLayer.Step.DisabledV6Eth.Output

/-! # What the link at 1500 octets did, the link with IPv6 disabled did too

While Neighbor Discovery is still, both send and hear the same ARP. `DisabledV6EthInv.lift` takes the events of the reading at
1500 octets over to the reading of the link itself. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s t u : lm.State}
  {q r : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev} {down : List _root_.Link.Calls.Down}

/-- From the reading's state `q`, events at `clock` that take `below` and hand `down` lead to the link `t` and the state `r`. -/
structure DisabledRan (c : _root_.Link.Calls.Config) (clock : Nat) (q : _root_.Link.Calls.State)
    (below : List _root_.Link.Calls.Below) (down : List _root_.Link.Calls.Down) (t : lm.State)
    (es : List _root_.Link.Calls.Ev) (r : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es r
  below : es.flatMap (_root_.Link.Calls.rfc c).below = below
  above : es.flatMap (_root_.Link.Calls.rfc c).above = []
  up : es.flatMap (_root_.Link.Calls.rfc c).up = []
  down : es.flatMap (_root_.Link.Calls.rfc c).down = down
  times : ∀ e ∈ es, (_root_.Link.Calls.rfc c).time e = none ∨ (_root_.Link.Calls.rfc c).time e = some clock
  inv : DisabledV6EthInv c t r

/-- An event hands down one frame at most. -/
private theorem down_one (e : _root_.Link.Calls.Ev) : ((_root_.Link.Calls.rfc c).down e).length ≤ 1 := by
  cases e with
  | station e => cases e <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]
  | _ => simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]

private theorem down_short (is : es.flatMap (_root_.Link.Calls.rfc c).down = down)
    (short : ∀ d ∈ down, ∃ w, d = .frame w ∧ w.length = 60) :
    ∀ e ∈ es, (_root_.Link.Calls.rfc c).down e = [] ∨ ∃ w, (_root_.Link.Calls.rfc c).down e = [.frame w] ∧ w.length = 60 := by
  intro e there
  cases sent : (_root_.Link.Calls.rfc c).down e with
  | nil => exact .inl rfl
  | cons d rest =>
    have one := down_one (c := c) e
    rw [sent, List.length_cons] at one
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (Nat.le_of_succ_le_succ one))
    obtain ⟨w, rfl, size⟩ := short d (is ▸ List.mem_flatMap.mpr ⟨e, there, sent ▸ List.mem_cons_self⟩)
    exact .inr ⟨w, rfl, size⟩

/-- Neighbor Discovery stays empty while its part of the reading stays but for the notices. -/
private theorem NdEmpty.next (empty : NdEmpty s q) (still : NdStill t) (nd : t.nd = s.nd) {up : List _root_.Link.Calls.Up}
    (same : r.nd = { q.nd with owedUp := up }) (dups : r.dups = []) : NdEmpty t r where
  due_max := still.due_max
  own_len_zero := nd ▸ empty.own_len_zero
  cache_empty := nd ▸ empty.cache_empty
  routers_empty := nd ▸ empty.routers_empty
  router_told_zero := nd ▸ empty.router_told_zero
  router_next_zero := nd ▸ empty.router_next_zero
  enabled_no := nd ▸ empty.enabled_no
  solicit_at_max := nd ▸ empty.solicit_at_max
  owed_no_nd := still.owed_no_nd
  q_own_nil := by rw [same]; exact empty.q_own_nil
  q_dups_nil := dups
  q_cache_none := by rw [same]; exact empty.q_cache_none
  q_routers_none := by rw [same]; exact empty.q_routers_none
  q_owedNa_nil := by rw [same]; exact empty.q_owedNa_nil
  q_owedNs_nil := by rw [same]; exact empty.q_owedNs_nil
  q_enabled_none := by rw [same]; exact empty.q_enabled_none
  q_rs_nil := by rw [same]; exact empty.q_rs_nil

/-- The notices that `GoesOn` tells of are of IPv4 neighbors. -/
private theorem GoesOn.notices {c' : _root_.Link.Calls.Config} (goes : GoesOn s t) (before : StateInv c' s q)
    (after : StateInv c' t r) :
    ∀ u ∈ r.nd.owedUp.drop q.nd.owedUp.length, ∃ nh silent, u = .unreachable nh silent ∧ nh.length = 4 := by
  obtain ⟨failed, ring⟩ := goes.told
  unfold upRing at ring
  rw [after.owed_up_eq, before.owed_up_eq, ring, List.map_append, List.drop_left]
  intro u there
  obtain ⟨_, notice, rfl⟩ := List.mem_map.mp there
  obtain ⟨address, -, rfl⟩ := List.mem_map.mp notice
  exact ⟨bytes4 address, _, rfl, by simp [bytes4]⟩

theorem shadow_of_goesOn (goes : GoesOn (shadowLink s) u) : shadowLink u = u := by
  have mtu : u.device_mtu = 1500#u32 := goes.device_mtu
  have same : u.nd.link_mtu = u.device_mtu := by rw [goes.nd, mtu]; rfl
  have self := withMtu_self same
  rwa [mtu] at self

/-- **The events at 1500 octets are events of the link itself.** -/
theorem DisabledV6EthInv.lift (inv : DisabledV6EthInv c s q) (goes : GoesOn (shadowLink s) u)
    (runs : Machines.Rfc.Runs (fun x => x = shadowState q) (_root_.Link.Calls.Step (shadowCfg c)) es r)
    (below : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).below = [])
    (above : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).above = [])
    (up : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).up = [])
    (sent : es.flatMap (_root_.Link.Calls.rfc (shadowCfg c)).down = down)
    (short : ∀ d ∈ down, ∃ w, d = .frame w ∧ w.length = 60)
    (times : ∀ e ∈ es, (_root_.Link.Calls.rfc (shadowCfg c)).time e = none ∨
      (_root_.Link.Calls.rfc (shadowCfg c)).time e = some s.now.val)
    (after : StateInv (shadowCfg c) u r) (cap : ResolutionCapacity u) :
    ∃ es' r', DisabledRan c s.now.val q [] down (withMtu s.device_mtu u) es' r' := by
  let t := withMtu s.device_mtu u
  have back : shadowLink t = u := shadow_of_goesOn goes
  have nd : t.nd = s.nd := by
    change { u.nd with link_mtu := s.device_mtu } = _
    rw [goes.nd]
    exact congrArg (fun mtu => { s.nd with link_mtu := mtu }) inv.s_link_mtu.symm
  have still : NdStill t := goes.still.mtu _
  obtain ⟨es1, runs1, below1, above1, up1, down1, times1⟩ :=
    project_arp_runs (c := c) inv.shadow.bareIp_false inv.q_ipv6_disabled inv.q_missed_false above up
      (fun e there => .inl (List.flatMap_eq_nil_iff.mp below e there)) (down_short sent short)
      (goes.notices (q := shadowState q) inv.shadow after) runs
  let mid : _root_.Link.Calls.State := { r with nd := { q.nd with owedUp := r.nd.owedUp } }
  have dups : mid.dups = [] := by
    by_contra some_
    obtain ⟨⟨address, d⟩, there⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨_, there, -⟩ := (after.dups_mem address).mp ⟨d, there⟩
    have none_ : u.nd.own_len = 0#usize := by rw [goes.nd]; exact inv.nd_empty.own_len_zero
    simp [none_] at there
  have empty : NdEmpty t mid := NdEmpty.next inv.nd_empty still nd rfl dups
  have shadow : StateInv (shadowCfg c) (shadowLink t) (shadowState mid) := by
    rw [back, show shadowState mid = { r with nd := { (shadowState q).nd with owedUp := r.nd.owedUp } } from rfl]
    exact stateInv_replace_nd inv.shadow after goes.nd goes.clock goes.still.owed_no_nd inv.nd_empty.q_owedNa_nil
      (LinkLayerProgress.runs_keeps_deferrals runs (LinkLayerProgress.no_deferred_of_flatMap_below below (by simp)))
  obtain ⟨es2, r', runs2, silent, -, fresh, shadow', nd', dups', -⟩ :=
    disabled_flush_arp shadow inv.q_ipv6_disabled inv.q_missed_false inv.q_link_mtu empty
  have empty' : NdEmpty t r' := NdEmpty.next inv.nd_empty still nd nd' (dups'.trans dups)
  have clock : mid.arp.clock = s.now.val := by
    rw [show mid.arp.clock = _ from after.clock_eq, goes.clock]; rfl
  refine ⟨es1 ++ es2, r', runs_append runs1 runs2, ?_, ?_, ?_, ?_, fun e there => ?_,
    mk_disabled_inv inv rfl nd (still.due_max.trans inv.nd_empty.due_max.symm) still.now_lt_max still.owed_no_nd
      (by rw [nd']; exact inv.q_link_mtu) (by rw [nd']; exact inv.q_ipv6_disabled) (by rw [nd']; exact inv.q_missed_false)
      empty'.q_own_nil empty'.q_dups_nil empty'.q_cache_none empty'.q_routers_none empty'.q_owedNa_nil empty'.q_owedNs_nil
      empty'.q_enabled_none empty'.q_rs_nil shadow' (back.symm ▸ cap) fresh⟩
  · rw [List.flatMap_append, below1, below, List.flatMap_eq_nil_iff.mpr fun e there => (silent e there).below_nil]; rfl
  · rw [List.flatMap_append, above1, List.flatMap_eq_nil_iff.mpr fun e there => (silent e there).above_nil]; rfl
  · rw [List.flatMap_append, up1, List.flatMap_eq_nil_iff.mpr fun e there => (silent e there).up_nil]; rfl
  · rw [List.flatMap_append, down1, sent, List.flatMap_eq_nil_iff.mpr fun e there => (silent e there).down_nil, List.append_nil]
  · rcases List.mem_append.mp there with there | there
    · obtain ⟨e', there', same, -⟩ := times1 e there
      rw [same]
      exact times e' there'
    · exact .inr (clock ▸ (silent e there).time_eq)

end LinkLayerDisabledV6Eth
