import FictionetLayerLink
import Link.Facts.NdHost
import LinkLayer.Effect.Nd.Soliciting
import LinkLayer.Effect.Nd.InState
import LinkLayer.Effect.Nd.Same
import LinkLayer.Effect.Nd.RetransTimeout
import LinkLayer.Effect.Nd.NudStep
import LinkLayer.Effect.Constants
import LinkWire.Constants

/-! # The link's Neighbor Discovery against RFC 4861 and RFC 4862

The link layer keeps a host's Neighbor Cache and tests its addresses
(`crates/layers/link/src/nd.rs`). Each rule that changes one cache entry, the
advertisement that answers a solicitation, and each step of a duplicate
address test is a function of its own, called by the layer's receive, send
and timer paths (`discovery.rs`). Each theorem here says the translated
function computes exactly what `rfc/link`'s `LinkNdHost` (`Link.Nd.Host`)
says, for every input, read through the same maps:

* an IPv6 address `u128` is the address of its 16 octets big-endian
  (`addr⟦·⟧`, as `crates/protocols/link` reads them);
* a link-layer address is its 6 octets (`mac⟦·⟧`);
* an entry is its state, its link-layer address (none while INCOMPLETE)
  and its `IsRouter` flag (`entry⟦·⟧`); the actions are the list of what
  the step makes the node do (`actions⟦·⟧`).

The theorems:

* `ns_learn_rfc`: RFC 4861 section 7.2.3, `Host.nsLearn`.
* `na_update_rfc`: section 7.2.5, `Host.naUpdate`, with the actions.
* `ra_learn_rfc`: section 6.3.4, `Host.raLearn`.
* `nud_step_rfc`: sections 7.2.2, 7.3.1 and 7.3.3 (Appendix C),
  `Host.nudStep`, with the actions.
* `na_reply_rfc`: section 7.2.4, `Host.naReply`.
* `needs_dad_rfc`, `dad_on_ns_rfc`, `dad_done_rfc`: RFC 4862 sections 5.4,
  5.4.3 and 5.4.5, `Host.NeedsDad`, `Host.dadOnNs`, `Host.dadDone`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkNdHostRfc

/-- `addr⟦x⟧`: the IPv6 address whose 16 octets are `x` big-endian. -/
local syntax "addr⟦" term "⟧" : term

local macro_rules
  | `(addr⟦$x⟧) => `(Link.Nd.ip6At ((Wire.beBytes 16 ($x).val).map Link.ofWire) 0)

/-- `mac⟦m⟧`: the link-layer address of the six octets `m`. -/
local syntax "mac⟦" term "⟧" : term

local macro_rules
  | `(mac⟦$m⟧) =>
    `((Vector.ofFn fun i : Fin 6 => Link.ofWire (($m).val.getD i.val 0#u8) : Link.Eth.Mac))

/-- `reach⟦r⟧`: the reachability state. -/
local syntax "reach⟦" term "⟧" : term

local macro_rules
  | `(reach⟦$r⟧) => `((match ($r) with
      | nd.Reach.Incomplete => Link.Nd.Host.Reach.incomplete
      | nd.Reach.Reachable => Link.Nd.Host.Reach.reachable
      | nd.Reach.Stale => Link.Nd.Host.Reach.stale
      | nd.Reach.Delay => Link.Nd.Host.Reach.delay
      | nd.Reach.Probe => Link.Nd.Host.Reach.probe : Link.Nd.Host.Reach))

/-- `entry⟦e⟧`: the Neighbor Cache entry, if any. -/
local syntax "entry⟦" term "⟧" : term

local macro_rules
  | `(entry⟦$e⟧) => `((Option.map (fun en : nd.Entry =>
      ({ reach := reach⟦en.reach⟧
         linkAddr := (match en.reach with
           | nd.Reach.Incomplete => none
           | _ => some mac⟦en.link⟧)
         isRouter := (match en.router with
           | nd.IsRouter.No => false
           | nd.IsRouter.Yes => true) } : Link.Nd.Host.Entry)) $e))

/-- `actions⟦a⟧`: what a step makes the node do, in the spec's order. -/
local syntax "actions⟦" term "⟧" : term

local macro_rules
  | `(actions⟦$a⟧) => `(((match ($a).routers with
        | nd.Routers.Remove => [Link.Nd.Host.Action.removeRouter]
        | nd.Routers.Keep => []) ++
      (match ($a).solicit with
        | nd.Solicit.Multicast => [Link.Nd.Host.Action.multicastNs]
        | nd.Solicit.Unicast => [Link.Nd.Host.Action.unicastNs]
        | nd.Solicit.Nothing => []) ++
      (match ($a).queued with
        | nd.Queued.Send => [Link.Nd.Host.Action.sendQueued]
        | nd.Queued.Unreachable => [Link.Nd.Host.Action.addressUnreachable]
        | nd.Queued.Keep => []) : List Link.Nd.Host.Action))

/-- `verdict⟦v⟧`: a test's verdict. -/
local syntax "verdict⟦" term "⟧" : term

local macro_rules
  | `(verdict⟦$v⟧) => `((match ($v) with
      | nd.Verdict.Pending => Link.Nd.Host.DadVerdict.pending
      | nd.Verdict.Duplicate => Link.Nd.Host.DadVerdict.duplicate
      | nd.Verdict.Unique => Link.Nd.Host.DadVerdict.unique : Link.Nd.Host.DadVerdict))

/-! ## Addresses -/

theorem ofWire_inj {a b : Wire.Byte} (h : Link.ofWire a = Link.ofWire b) : a = b := by
  unfold Link.ofWire at h
  have hb : a.bv = b.bv := by
    have := congrArg UInt8.toBitVec h
    simpa using this
  cases a; cases b; simp_all

theorem addr_get (x j : Nat) (hj : j < 16) :
    (Link.Nd.ip6At ((Wire.beBytes 16 x).map Link.ofWire) 0)[j] =
      Link.ofWire (Wire.byte (x / 256 ^ (15 - j))) := by
  unfold Link.Nd.ip6At
  have h := Wire.beBytes_getElem? 16 x j hj
  simp only [Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_map, Nat.zero_add, h,
    Option.map_some, Option.getD_some]

theorem addr_eq_unspecified (x : U128) :
    addr⟦x⟧ = Link.Nd.unspecified ↔ x = 0#u128 := by
  constructor
  · intro h
    have hb : ∀ j, j < 16 → Wire.byte (x.val / 256 ^ (15 - j)) = Wire.byte 0 := by
      intro j hj
      have := congrArg (fun v : Link.Nd.Ip6 => v[j]) h
      simp only [addr_get x.val j hj, Link.Nd.unspecified, Vector.getElem_replicate] at this
      apply ofWire_inj
      rw [this]
      decide
    have hl : Wire.beBytes 16 x.val = Wire.beBytes 16 0 := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < 16
      · rw [Wire.beBytes_getElem? 16 _ i hi, Wire.beBytes_getElem? 16 _ i hi, hb i hi]
        simp
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    have hn := congrArg Wire.beNat hl
    rw [Wire.beNat_beBytes, Wire.beNat_beBytes] at hn
    have hlt : x.val < 256 ^ 16 := by
      have := x.hBounds
      simpa using this
    rw [Nat.mod_eq_of_lt hlt] at hn
    apply UScalar.eq_of_val_eq
    simpa using hn
  · intro h
    subst h
    decide

theorem addr_zero : addr⟦(0#u128 : U128)⟧ = Link.Nd.unspecified := by decide

theorem addr_zero_nat :
    Link.Nd.ip6At ((Wire.beBytes 16 0).map Link.ofWire) 0 = Link.Nd.unspecified := by decide

theorem addr_all_nodes : addr⟦nd.ALL_NODES⟧ = Link.Nd.allNodes := by
  simp only [LinkEffect.all_nodes_eq, LinkWire.all_nodes_eq]
  decide

theorem byte_255 : ∀ y : Fin 256,
    (Link.ofWire (Wire.byte y.val) == 255) = decide (y.val = 255) := by
  decide +kernel

theorem byte_top (x : Nat) (hlt : x < 2 ^ 128) :
    (Link.ofWire (Wire.byte (x / 256 ^ (15 - 0))) == 255) = decide (x >>> 120 = 255) := by
  have h1 : x / 256 ^ (15 - 0) = x >>> 120 := by
    rw [Nat.shiftRight_eq_div_pow]; norm_num
  have h2 : x >>> 120 < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply Nat.div_lt_of_lt_mul
    calc x < 2 ^ 128 := hlt
      _ = 2 ^ 120 * 256 := by norm_num
  rw [h1]
  exact byte_255 ⟨x >>> 120, h2⟩

theorem is_multicast_spec (x : U128) :
    nd.is_multicast x ⦃ b => b = Link.Nd.isMulticast addr⟦x⟧ ⦄ := by
  unfold nd.is_multicast Link.Nd.isMulticast
  have hlt : x.val < 2 ^ 128 := by simpa using x.hBounds
  rw [addr_get x.val 0 (by decide)]
  step*
  rw [byte_top x.val hlt]
  apply decide_eq_decide.mpr
  constructor
  · intro h; rw [← i_post, h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; rw [i_post, h]; rfl

/-! ## Link-layer addresses -/

theorem mac_eq_iff (a b : Array U8 6#usize) :
    mac⟦a⟧ = mac⟦b⟧ ↔
      a.val[0]! = b.val[0]! ∧ a.val[1]! = b.val[1]! ∧ a.val[2]! = b.val[2]! ∧
        a.val[3]! = b.val[3]! ∧ a.val[4]! = b.val[4]! ∧ a.val[5]! = b.val[5]! := by
  have ha : a.val.length = 6 := by simp
  have hb : b.val.length = 6 := by simp
  have get : ∀ (c : Array U8 6#usize) (k : Nat), c.val.length = 6 → k < 6 →
      c.val.getD k 0#u8 = c.val[k]! := by
    intro c k hc hk
    rw [List.getD_eq_getElem?_getD, getElem!_def]
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  constructor
  · intro h
    have e : ∀ k (hk : k < 6), a.val[k]! = b.val[k]! := by
      intro k hk
      have := congrArg (fun v : Link.Eth.Mac => v[k]) h
      simp only [Vector.getElem_ofFn] at this
      rw [← get a k ha hk, ← get b k hb hk]
      exact ofWire_inj this
    exact ⟨e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide),
      e 4 (by decide), e 5 (by decide)⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    apply Vector.ext
    intro k hk
    simp only [Vector.getElem_ofFn]
    rw [get a k ha hk, get b k hb hk]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h0, h1, h2, h3, h4, h5]

theorem same_link_spec (a b : Array U8 6#usize) :
    nd.same_link a b ⦃ r => r = decide (mac⟦a⟧ = mac⟦b⟧) ⦄ := by
  unfold nd.same_link
  step*
  have ha : a.val.length = 6 := by simp
  have hb : b.val.length = 6 := by simp
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  rw [mac_eq_iff]
  subst_vars
  simp only [getElem!_def, List.getElem?_eq_getElem (show 0 < a.val.length by omega),
    List.getElem?_eq_getElem (show 0 < b.val.length by omega),
    List.getElem?_eq_getElem (show 1 < a.val.length by omega),
    List.getElem?_eq_getElem (show 1 < b.val.length by omega),
    List.getElem?_eq_getElem (show 2 < a.val.length by omega),
    List.getElem?_eq_getElem (show 2 < b.val.length by omega),
    List.getElem?_eq_getElem (show 3 < a.val.length by omega),
    List.getElem?_eq_getElem (show 3 < b.val.length by omega),
    List.getElem?_eq_getElem (show 4 < a.val.length by omega),
    List.getElem?_eq_getElem (show 4 < b.val.length by omega),
    List.getElem?_eq_getElem (show 5 < a.val.length by omega),
    List.getElem?_eq_getElem (show 5 < b.val.length by omega)]
  tauto

attribute [local step] same_link_spec is_multicast_spec

theorem holds_spec (en : nd.Entry) (link : Array U8 6#usize) :
    nd.holds en link ⦃ b => b = decide ((match en.reach with
      | nd.Reach.Incomplete => none
      | _ => some mac⟦en.link⟧) = some mac⟦link⟧) ⦄ := by
  unfold nd.holds
  cases h : en.reach <;> step* <;> simp_all

attribute [local step] holds_spec

/-! ## Receipt of Neighbor Solicitations (RFC 4861 section 7.2.3) -/

/-- A valid solicitation from `source` with Source Link-Layer Address
`slla`: the entry for `source` becomes what RFC 4861 section 7.2.3 says
(`Link.Nd.Host.nsLearn`). -/
theorem ns_learn_rfc (source : U128) (slla : Option (Array U8 6#usize)) (e : Option nd.Entry) :
    nd.ns_learn source slla e ⦃ r =>
      entry⟦r⟧ = Link.Nd.Host.nsLearn addr⟦source⟧ (slla.map fun m => mac⟦m⟧) entry⟦e⟧ ⦄ := by
  unfold nd.ns_learn Link.Nd.Host.nsLearn
  by_cases h : source = 0#u128
  · subst h
    simp [addr_zero_nat]
  · have h' : ¬ addr⟦source⟧ = Link.Nd.unspecified := by rwa [addr_eq_unspecified]
    simp only [h, h', ite_false]
    rcases slla with _ | m
    · simp
    · rcases e with _ | en
      · simp
      · step*
        all_goals (subst_vars; rcases hr : en.reach <;> simp_all)

/-! ## Router Advertisements (RFC 4861 section 6.3.4) -/

/-- A valid Router Advertisement with Source Link-Layer Address `slla`:
the entry for its source becomes what section 6.3.4 says
(`Link.Nd.Host.raLearn`). -/
theorem ra_learn_rfc (slla : Option (Array U8 6#usize)) (e : Option nd.Entry) :
    nd.ra_learn slla e ⦃ r =>
      entry⟦r⟧ = Link.Nd.Host.raLearn (slla.map fun m => mac⟦m⟧) entry⟦e⟧ ⦄ := by
  unfold nd.ra_learn Link.Nd.Host.raLearn
  rcases e with _ | en <;> rcases slla with _ | m
  · simp
  · simp
  · simp
  · step*
    all_goals (subst_vars; rcases hr : en.reach <;> simp_all)

/-! ## Receipt of Neighbor Advertisements (RFC 4861 section 7.2.5) -/

theorem index6 (a : Array U8 6#usize) (k : Usize) (hk : k.val < 6) :
    a.index_usize k = ok (a.val[k.val]'(by simp; omega)) := by
  unfold Array.index_usize
  simp only [Array.getElem?_Usize_eq]
  rw [List.getElem?_eq_getElem (by simp; omega)]

theorem same_link_eq (a b : Array U8 6#usize) :
    nd.same_link a b = ok (decide (mac⟦a⟧ = mac⟦b⟧)) := by
  unfold nd.same_link
  rw [index6 a 0#usize (by decide), index6 b 0#usize (by decide), index6 a 1#usize (by decide), index6 b 1#usize (by decide), index6 a 2#usize (by decide), index6 b 2#usize (by decide), index6 a 3#usize (by decide), index6 b 3#usize (by decide), index6 a 4#usize (by decide), index6 b 4#usize (by decide), index6 a 5#usize (by decide), index6 b 5#usize (by decide)]
  simp only [Std.bind_ok]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff]
  rw [mac_eq_iff]
  have ha : a.val.length = 6 := by simp
  have hb : b.val.length = 6 := by simp
  simp only [getElem!_def, List.getElem?_eq_getElem (show 0 < a.val.length by omega),
    List.getElem?_eq_getElem (show 0 < b.val.length by omega),
    List.getElem?_eq_getElem (show 1 < a.val.length by omega),
    List.getElem?_eq_getElem (show 1 < b.val.length by omega),
    List.getElem?_eq_getElem (show 2 < a.val.length by omega),
    List.getElem?_eq_getElem (show 2 < b.val.length by omega),
    List.getElem?_eq_getElem (show 3 < a.val.length by omega),
    List.getElem?_eq_getElem (show 3 < b.val.length by omega),
    List.getElem?_eq_getElem (show 4 < a.val.length by omega),
    List.getElem?_eq_getElem (show 4 < b.val.length by omega),
    List.getElem?_eq_getElem (show 5 < a.val.length by omega),
    List.getElem?_eq_getElem (show 5 < b.val.length by omega)]
  simp

theorem na_update_incomplete (router solicited overrides : Bool)
    (tlla : Option (Array U8 6#usize)) (en : nd.Entry) (hr : en.reach = nd.Reach.Incomplete) :
    nd.na_update router solicited overrides tlla (some en) ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦some en⟧ ⦄ := by
  unfold nd.na_update Link.Nd.Host.naUpdate nd.na_incomplete nd.na_complete nd.router_of
  rcases tlla with _ | m
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, LinkEffect.no_actions_eq]
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, same_link_eq, LinkEffect.no_actions_eq]

theorem na_update_reachable (router solicited overrides : Bool)
    (tlla : Option (Array U8 6#usize)) (en : nd.Entry) (hr : en.reach = nd.Reach.Reachable) :
    nd.na_update router solicited overrides tlla (some en) ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦some en⟧ ⦄ := by
  unfold nd.na_update Link.Nd.Host.naUpdate nd.na_incomplete nd.na_complete nd.router_of
  rcases tlla with _ | m
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, LinkEffect.no_actions_eq]
  · by_cases hm : mac⟦m⟧ = mac⟦en.link⟧ <;>
      rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, same_link_eq, LinkEffect.no_actions_eq] <;> simp_all

theorem na_update_stale (router solicited overrides : Bool)
    (tlla : Option (Array U8 6#usize)) (en : nd.Entry) (hr : en.reach = nd.Reach.Stale) :
    nd.na_update router solicited overrides tlla (some en) ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦some en⟧ ⦄ := by
  unfold nd.na_update Link.Nd.Host.naUpdate nd.na_incomplete nd.na_complete nd.router_of
  rcases tlla with _ | m
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, LinkEffect.no_actions_eq]
  · by_cases hm : mac⟦m⟧ = mac⟦en.link⟧ <;>
      rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, same_link_eq, LinkEffect.no_actions_eq] <;> simp_all

theorem na_update_delay (router solicited overrides : Bool)
    (tlla : Option (Array U8 6#usize)) (en : nd.Entry) (hr : en.reach = nd.Reach.Delay) :
    nd.na_update router solicited overrides tlla (some en) ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦some en⟧ ⦄ := by
  unfold nd.na_update Link.Nd.Host.naUpdate nd.na_incomplete nd.na_complete nd.router_of
  rcases tlla with _ | m
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, LinkEffect.no_actions_eq]
  · by_cases hm : mac⟦m⟧ = mac⟦en.link⟧ <;>
      rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, same_link_eq, LinkEffect.no_actions_eq] <;> simp_all

theorem na_update_probe (router solicited overrides : Bool)
    (tlla : Option (Array U8 6#usize)) (en : nd.Entry) (hr : en.reach = nd.Reach.Probe) :
    nd.na_update router solicited overrides tlla (some en) ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦some en⟧ ⦄ := by
  unfold nd.na_update Link.Nd.Host.naUpdate nd.na_incomplete nd.na_complete nd.router_of
  rcases tlla with _ | m
  · rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, LinkEffect.no_actions_eq]
  · by_cases hm : mac⟦m⟧ = mac⟦en.link⟧ <;>
      rcases hi : en.router <;> cases router <;> cases solicited <;> cases overrides <;>
      simp [hr, hi, same_link_eq, LinkEffect.no_actions_eq] <;> simp_all

/-- A valid Neighbor Advertisement with flags R, S and O and Target
Link-Layer Address `tlla`: the target's entry, and what the node does,
are what section 7.2.5 says (`Link.Nd.Host.naUpdate`). -/
theorem na_update_rfc (router solicited overrides : Bool) (tlla : Option (Array U8 6#usize))
    (e : Option nd.Entry) :
    nd.na_update router solicited overrides tlla e ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.naUpdate router solicited overrides (tlla.map fun m => mac⟦m⟧) entry⟦e⟧ ⦄ := by
  rcases e with _ | en
  · unfold nd.na_update Link.Nd.Host.naUpdate
    simp [LinkEffect.no_actions_eq]
  · rcases hr : en.reach
    · exact na_update_incomplete router solicited overrides tlla en hr
    · exact na_update_reachable router solicited overrides tlla en hr
    · exact na_update_stale router solicited overrides tlla en hr
    · exact na_update_delay router solicited overrides tlla en hr
    · exact na_update_probe router solicited overrides tlla en hr

/-! ## Neighbor Unreachability Detection (RFC 4861 sections 7.2.2 and 7.3.3) -/

/-- Each event of address resolution and unreachability detection: the
entry, and what the node does, are what Appendix C summarises
(`Link.Nd.Host.nudStep`). -/
theorem nud_step_rfc (e : Option nd.Entry) (ev : nd.Event) :
    nd.nud_step e ev ⦃ r =>
      (entry⟦r.1⟧, actions⟦r.2⟧) =
        Link.Nd.Host.nudStep entry⟦e⟧ (match ev with
          | nd.Event.Send router => Link.Nd.Host.Event.send (match router with
            | nd.IsRouter.No => false
            | nd.IsRouter.Yes => true)
          | nd.Event.UpperConfirm => Link.Nd.Host.Event.upperConfirm
          | nd.Event.ReachableTimeout => Link.Nd.Host.Event.reachableTimeout
          | nd.Event.DelayTimeout => Link.Nd.Host.Event.delayTimeout
          | nd.Event.RetransTimeout sent => Link.Nd.Host.Event.retransTimeout sent.val
          | nd.Event.LinkFailure => Link.Nd.Host.Event.linkFailure) ⦄ := by
  obtain ⟨r, hr⟩ := LinkEffect.nud_step_total e ev
  rw [hr]
  have run := (LinkEffect.nud_step_effect e ev r).mp hr
  clear hr
  cases run with
  | @create router a solicit =>
    rw [LinkEffect.soliciting_eq, ok.injEq] at solicit
    subst solicit
    rcases router <;> simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @absent ev notSend =>
    rcases ev with router | _ | _ | _ | sent | _
    · exact absurd rfl (notSend router)
    all_goals simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @sendDelay en router e1 stale enter =>
    rw [LinkEffect.in_state_eq, ok.injEq] at enter
    subst enter
    rcases router <;> simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq, stale]
  | @sendSame en router r notStale same =>
    rw [LinkEffect.same_eq, ok.injEq] at same
    subst same
    rcases router <;> rcases hrc : en.reach <;>
      simp_all [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @confirmSame en r incomplete same =>
    rw [LinkEffect.same_eq, ok.injEq] at same
    subst same
    simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq, incomplete]
  | @confirmReachable en e1 notIncomplete enter =>
    rw [LinkEffect.in_state_eq, ok.injEq] at enter
    subst enter
    rcases hrc : en.reach <;> simp_all [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @reachableStale en e1 reachable enter =>
    rw [LinkEffect.in_state_eq, ok.injEq] at enter
    subst enter
    simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq, reachable]
  | @reachableSame en r notReachable same =>
    rw [LinkEffect.same_eq, ok.injEq] at same
    subst same
    rcases hrc : en.reach <;> simp_all [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @delayProbe en e1 a delay enter solicit =>
    rw [LinkEffect.in_state_eq, ok.injEq] at enter
    subst enter
    rw [LinkEffect.soliciting_eq, ok.injEq] at solicit
    subst solicit
    simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq, delay]
  | @delaySame en r notDelay same =>
    rw [LinkEffect.same_eq, ok.injEq] at same
    subst same
    rcases hrc : en.reach <;> simp_all [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]
  | @retrans en sent r retrans =>
    cases (LinkEffect.retrans_timeout_effect en sent r).mp retrans with
    | @incompleteResend a incomplete below solicit =>
      rw [LinkEffect.soliciting_eq, ok.injEq] at solicit
      subst solicit
      have below3 : sent.val < 3 := by simpa [LinkEffect.max_multicast_solicit_eq] using below
      simp [Link.Nd.Host.nudStep, Link.Nd.Host.maxMulticastSolicit, LinkEffect.no_actions_eq,
        incomplete, below3]
    | incompleteUnreachable incomplete spent =>
      have spent3 : ¬ sent.val < 3 := fun h => spent (by simpa [LinkEffect.max_multicast_solicit_eq] using h)
      simp [Link.Nd.Host.nudStep, Link.Nd.Host.maxMulticastSolicit, LinkEffect.no_actions_eq,
        incomplete, spent3]
    | idle idle =>
      rcases idle with reach | reach | reach <;>
        simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq, reach]
    | @probeResend a probe below solicit =>
      rw [LinkEffect.soliciting_eq, ok.injEq] at solicit
      subst solicit
      have below3 : sent.val < 3 := by simpa [LinkEffect.max_unicast_solicit_eq] using below
      simp [Link.Nd.Host.nudStep, Link.Nd.Host.maxUnicastSolicit, LinkEffect.no_actions_eq,
        probe, below3]
    | probeUnreachable probe spent =>
      have spent3 : ¬ sent.val < 3 := fun h => spent (by simpa [LinkEffect.max_unicast_solicit_eq] using h)
      simp [Link.Nd.Host.nudStep, Link.Nd.Host.maxUnicastSolicit, LinkEffect.no_actions_eq,
        probe, spent3]
  | linkFailure =>
    simp [Link.Nd.Host.nudStep, LinkEffect.no_actions_eq]

/-! ## Sending solicited Neighbor Advertisements (RFC 4861 section 7.2.4) -/

/-- The advertisement answering a valid solicitation from `source` to
`destination` for `target`: what section 7.2.4 says (`Link.Nd.Host.naReply`),
read field by field. -/
theorem na_reply_rfc (router : Bool) (link : Array U8 6#usize) (source destination target : U128)
    (anycast proxied incl : Bool) :
    nd.na_reply router link source destination target anycast proxied incl ⦃ r =>
      ({ destination := addr⟦r.destination⟧
         router := r.router
         solicited := r.solicited
         override := r.overrides
         target := addr⟦r.target⟧
         tlla := r.tlla.map fun m => mac⟦m⟧ } : Link.Nd.Host.Reply) =
        Link.Nd.Host.naReply router mac⟦link⟧ addr⟦source⟧ addr⟦destination⟧ addr⟦target⟧
          anycast proxied incl ⦄ := by
  unfold nd.na_reply Link.Nd.Host.naReply
  step*
  by_cases hs : source = 0#u128
  · have hu : addr⟦source⟧ = Link.Nd.unspecified := (addr_eq_unspecified source).mpr hs
    subst hs
    cases hm : Link.Nd.isMulticast addr⟦destination⟧ <;> cases incl <;> cases anycast <;>
      cases proxied <;> simp_all [addr_all_nodes]
  · have hu : ¬ addr⟦source⟧ = Link.Nd.unspecified := by rwa [addr_eq_unspecified]
    cases hm : Link.Nd.isMulticast addr⟦destination⟧ <;> cases incl <;> cases anycast <;>
      cases proxied <;> simp_all

/-! ## Duplicate Address Detection (RFC 4862 section 5.4) -/

/-- Whether an address is tested: RFC 4862 section 5.4
(`Link.Nd.Host.NeedsDad`). -/
theorem needs_dad_rfc (transmits : U8) (anycast : Bool) :
    nd.needs_dad transmits anycast ⦃ b =>
      b = Link.Nd.Host.NeedsDad transmits.val anycast ⦄ := by
  unfold nd.needs_dad Link.Nd.Host.NeedsDad
  simp only [Std.WP.spec_ok]
  by_cases h : transmits.val = 0
  · have e : transmits = 0#u8 := UScalar.eq_of_val_eq (by simpa using h)
    subst e
    cases anycast <;> decide
  · have e : transmits ≠ 0#u8 := fun e => h (by simp [e])
    have l : (transmits != 0#u8) = true := bne_iff_ne.mpr e
    have r : (transmits.val != 0) = true := bne_iff_ne.mpr h
    cases anycast <;> simp only [l, r] <;> decide

/-- A valid solicitation for the tentative address from `source` with received
six-octet nonce `nonce` (`0` for absent), while this test drew `ours` (`0` for
absent) and sent `d.sent` solicitations: the verdict matches
`Link.Nd.Host.dadOnNsNonce`. -/
theorem dad_on_ns_rfc (source : U128) (nonce ours : U64) (d : nd.Dad) :
    nd.dad_on_ns source nonce ours d ⦃ v =>
      verdict⟦v⟧ =
      Link.Nd.Host.dadOnNsNonce addr⟦source⟧
        (if nonce = 0#u64 then none else some nonce.val)
        (if ours = 0#u64 then none else some ours.val)
        d.sent.val ⦄ := by
  unfold nd.dad_on_ns Link.Nd.Host.dadOnNsNonce
  by_cases hs : source = 0#u128
  · have hu : addr⟦source⟧ = Link.Nd.unspecified := (addr_eq_unspecified source).mpr hs
    subst hs
    simp only [hu, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hn : nonce = 0#u64
    · subst hn; simp
    · by_cases ho : ours = 0#u64
      · subst ho; simp [hn]
      · simp only [hn, ho, ↓reduceIte]
        have hnv : nonce.val ≠ 0 := fun h => hn (UScalar.eq_of_val_eq h)
        by_cases hsent : d.sent = 0#u32
        · simp [hsent]
        · have hsv : d.sent.val ≠ 0 := fun h => hsent (UScalar.eq_of_val_eq h)
          by_cases heq : nonce = ours
          · subst heq; simp [hsent, hn, hsv, hnv]
          · have hveq : nonce.val ≠ ours.val := fun h => heq (UScalar.eq_of_val_eq h)
            simp [heq, hsv, hnv, hveq]
  · have hu : ¬ addr⟦source⟧ = Link.Nd.unspecified := by rwa [addr_eq_unspecified]
    simp_all

/-- The test's end: RFC 4862 section 5.4 (`Link.Nd.Host.dadDone`). -/
theorem dad_done_rfc (transmits : U32) (retrans last now : U64) (d : nd.Dad) :
    nd.dad_done transmits retrans last now d ⦃ v =>
      verdict⟦v⟧ = Link.Nd.Host.dadDone transmits.val retrans.val last.val now.val
        { sent := d.sent.val, received := 0 } ⦄ := by
  unfold nd.dad_done Link.Nd.Host.dadDone
  step*
  all_goals (simp_all; scalar_tac)

/-- The native DAD timer assigns the address exactly when its last probe
has waited the retransmission interval. -/
theorem dad_done_once (retrans last now : U64) (d : nd.Dad) :
    ∃ v, nd.dad_done 1#u32 retrans last now d = ok v ∧
      (v = .Unique ↔ d.sent.val = 1 ∧ last.val + retrans.val ≤ now.val) := by
  have verdict := dad_done_rfc 1#u32 retrans last now d
  generalize nd.dad_done 1#u32 retrans last now d = answer at verdict ⊢
  cases answer with
  | ret v =>
    rw [Std.WP.spec_ok] at verdict
    dsimp only [Link.Nd.Host.dadDone] at verdict
    rw [show (1#u32).val = 1 from rfl] at verdict
    refine ⟨v, rfl, ?_⟩
    by_cases ready : d.sent.val = 1 ∧ last.val + retrans.val ≤ now.val <;>
      cases v <;> simp [ready] at verdict ⊢
  | _ => simp at verdict

end LinkNdHostRfc
