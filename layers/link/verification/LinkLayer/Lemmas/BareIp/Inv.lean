import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Cache
import LinkLayer.Lemmas.Arp.Held
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Record.Clause.Own
import LinkLayer.Record.Clause.Station

/-! # Bare IP (`Medium::Ip`) refinement of `Link<Arrays>` against `Link.Calls.rfc`

When `Link::new` is called with `Medium::Ip`, Ethernet framing, ARP, and IPv6
Neighbor Discovery are bypassed:
* `arrive` inspects the IP version nibble and hands IPv4/IPv6 packets straight up.
* `header` checks `request.bytes ≤ mtu` (1500) and answers `Now { len := 0, least := 0 }`.
* `wrap` leaves the packet untouched and emits `Ev.bareIpOut`.
* `want`, `prepare`, and `wake` (when `owed_up_len = 0`) are quiescent; `call`
  installs/withdraws IPv4 and IPv6 addresses (assigning IPv6 addresses immediately
  without DAD, queuing `AddressReport::Assigned` into `owed_up` for `pull`).

This file: `BareIpInv`, `BareIpRel`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerBareIp

/-! ## Section 0: Small local array & memory helpers -/

theorem bare_own_ref (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref a = ok a.to_slice := rfl

theorem bare_own_mut (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

theorem bare_cache_ref (a : Std.Array nd.Neighbour6 8#usize) :
    Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref a = ok a.to_slice := rfl

private theorem bare_routers_ref (a : Std.Array nd.Router6 2#usize) :
    Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref a = ok a.to_slice := rfl

theorem bare_addrs_ref (a : Std.Array U32 4#usize) :
    Mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref a = ok a.to_slice := rfl

theorem bare_owed_ref (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref a = ok a.to_slice := rfl

theorem bare_arrayMutBack_self {T : Type} {n : Usize} (a : Std.Array T n) :
    arrayMutBack a a.to_slice = a := by
  rw [Std.Array.eq_iff]
  exact (arrayMutBack_val a a.to_slice (by simp [Array.val_to_slice, a.property])).trans
    (Array.val_to_slice a)

theorem bare_usize_add1_bound {i : Usize} (hi : i.val ≤ 16) :
    i.val + (1#usize).val ≤ Usize.max := by
  scalar_tac


theorem bare_addrs4_pair_inj {a b : U32}
    (h : (_root_.Link.Eth.etherTypeIPv4, bytes4 a) = (_root_.Link.Eth.etherTypeIPv4, bytes4 b)) :
    a = b :=
  bytes4_inj (Prod.mk.inj h).2

private theorem bare_forall₂_append {α β : Type} {R : α → β → Prop} {a₁ a₂ : List α} {b₁ b₂ : List β}
    (h₁ : List.Forall₂ R a₁ b₁) (h₂ : List.Forall₂ R a₂ b₂) :
    List.Forall₂ R (a₁ ++ a₂) (b₁ ++ b₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | cons hab _ ih => exact .cons hab ih

/-! ## Section 1: Invariant and relation -/

/-- State invariant for a `Link<Arrays>` running on `Medium.Ip` (`c.bareIp = true`). -/
structure BareIpInv (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (q : _root_.Link.Calls.State) : Prop where
  bareIp_true : c.bareIp = true
  transmits_zero : c.transmits = 0
  maxAddrs4_eq : c.maxAddrs4 = some 4
  maxAddrs6_eq : c.maxAddrs6 = some 4
  maxOwedUp_eq : c.maxOwedUp = some 16
  supportsLifetimes_eq : c.supportsLifetimes = false
  medium : s.medium = .Ip
  clock_eq : q.arp.clock = s.now.val
  arp_table_nil : q.arp.table = []
  arp_owed_nil : q.arp.owed = []
  arp_asked_nil : q.arp.asked = []
  addrs4_len : s.addresses_len.val ≤ 4
  addrs4_nodup : (s.addresses.val.take s.addresses_len.val).Nodup
  addrs4_eq : q.addrs4 = (s.addresses.val.take s.addresses_len.val).map
    fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a)
  nb_empty : ∀ n ∈ s.neighbours.val, n.kept = .Empty ∧ n.want = .No ∧ n.asked = .Never
  unheld_never : s.unheld_since = .Never
  arp_due_max : s.arp_due = core.num.U64.MAX
  keep_ms_pos : 0 < s.keep_ms.val
  nd_cache_none : ∀ a, q.nd.cache a = none
  nd_routers_none : ∀ a, q.nd.routers a = none
  nd_dest_none : ∀ a, q.nd.dest a = none
  nd_owedNa_nil : q.nd.owedNa = []
  nd_owedNs_nil : q.nd.owedNs = []
  nd_enabled_none : q.nd.enabled = none
  nd_rs_nil : q.nd.rs = []
  nd_ipv6_enabled : q.nd.ipv6Disabled = false
  nd_not_missed : q.nd.missedDeadline = false
  dups_nil : q.dups = []
  vars_mtu : q.nd.vars.linkMtu = 1500
  vars_hop : q.nd.vars.curHopLimit = 0
  s_mtu : s.nd.link_mtu = 1500#u32
  s_hop : s.nd.cur_hop_limit = 0#u8
  s_retrans_pos : 0 < s.nd.retrans_ms.val
  own_len_le : s.nd.own_len.val ≤ 4
  own_nodup : ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).Nodup
  own_assigned : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o →
    o.address ≠ 0#u128 ∧ o.address ≠ 1#u128 ∧ o.address.val / 2 ^ 120 ≠ 0xff ∧
    o.state = .Assigned ∧ o.deadline = core.num.U64.MAX
  own_eq : q.nd.own = (s.nd.own.val.take s.nd.own_len.val).map fun o =>
    ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
  cache_empty : ∀ n ∈ s.nd.cache.val, n.address = 0#u128
  routers_empty : ∀ r ∈ s.nd.routers.val, r.address = 0#u128
  enabled_no : s.nd.enabled = .No
  solicit_at_max : s.nd.solicit_at = core.num.U64.MAX
  solicitations_zero : s.nd.solicitations = 0#u8
  due_max : s.due = core.num.U64.MAX
  owed_start_lt : s.owed_start.val < 8
  owed_len_zero : s.owed_len = 0#usize
  owed_up_start_lt : s.owed_up_start.val < 32
  owed_up_len_le : s.owed_up_len.val ≤ 16
  owed_up_eq : q.nd.owedUp = (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 32).map readOwedUp

/-- Top-level relation for `Medium.Ip`: `Runs` + `Kept` + `BareIpInv`. -/
def BareIpRel (c : _root_.Link.Calls.Config) (s : ArrayLink)
    (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h ∧
    BareIpInv c s q

/-! ## Section 2: General RFC helpers for bare IP -/

theorem bare_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (t : Nat) :
    ¬ q.nd.Overdue c t := by
  rintro ⟨-, h1 | h2 | h3 | h4 | h5⟩
  · obtain ⟨a, d, htest, -⟩ := h1
    unfold _root_.Link.Calls.NdState.test at htest
    rw [inv.own_eq, List.findSome?_map] at htest
    rw [List.findSome?_eq_none_iff.mpr (by intro o _; simp [Function.comp_def])] at htest
    cases htest
  · obtain ⟨a, en, hca, -⟩ := h2
    rw [inv.nd_cache_none a] at hca; cases hca
  · obtain ⟨a, act, hmem, -⟩ := h3
    rw [inv.nd_owedNs_nil] at hmem; cases hmem
  · obtain ⟨sol, hsol, -⟩ := h4
    rw [inv.nd_owedNa_nil] at hsol; cases hsol
  · obtain ⟨a, d, hrt, -⟩ := h5
    rw [inv.nd_routers_none a] at hrt; cases hrt

theorem bare_done_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    _root_.Link.Calls.Done c q ↔ q.nd.owedUp = [] := by
  unfold _root_.Link.Calls.Done _root_.Link.Station.Done
  rw [inv.arp_owed_nil, inv.arp_table_nil, inv.nd_ipv6_enabled, inv.nd_not_missed,
    inv.nd_owedNa_nil, inv.nd_owedNs_nil]
  constructor
  · intro h; exact h.2.1
  · intro hup
    refine ⟨⟨rfl, fun _ hc => by cases hc⟩, hup, rfl, fun _ => ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro o ho d
      rw [inv.own_eq, List.mem_map] at ho
      obtain ⟨x, -, rfl⟩ := ho; simp
    · intro a en hca; rw [inv.nd_cache_none a] at hca; cases hca
    · intro a; exact inv.nd_routers_none a
    · unfold _root_.Link.Nd.Host.Ages
      rw [inv.own_eq]
      generalize s.nd.own.val.take s.nd.own_len.val = xs
      induction xs with
      | nil => exact ⟨rfl, rfl⟩
      | cons x xs ih =>
        simp only [List.map_cons, List.filterMap_cons]
        exact ⟨congrArg (List.cons _) ih.1, ih.2⟩

private theorem bare_drain_owedUp {c : _root_.Link.Calls.Config} :
    ∀ (us : List _root_.Link.Calls.Up) (q : _root_.Link.Calls.State),
      q.nd.owedUp = us →
      ∃ q',
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) (us.map .up) q' ∧
        q' = { q with nd := { q.nd with owedUp := [] } } := by
  intro us
  induction us with
  | nil =>
    intro q hup
    refine ⟨q, .nil rfl, ?_⟩
    cases q with | mk arp addrs4 dups nd =>
      cases nd; dsimp only at hup; subst hup; rfl
  | cons u rest ih =>
    intro q hup
    let q1 : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
    have hstep : _root_.Link.Calls.Step c q (.up u) q1 :=
      ⟨[], rest, by simpa using hup, rfl⟩
    obtain ⟨q', hrun', hq'⟩ := ih q1 rfl
    refine ⟨q', ?_, by rw [hq']⟩
    have h1 : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ([.up u] ++ rest.map .up) q' :=
      LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep) hrun'
    simpa using h1

theorem bare_recoverable_any {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : BareIpInv c s q) (t : Nat) :
    (_root_.Link.Calls.rfc c).Recoverable l t := by
  obtain ⟨q', hrun', hq'⟩ := bare_drain_owedUp q.nd.owedUp q rfl
  refine ⟨q.nd.owedUp.map .up, ?_, ?_, ?_⟩
  · intro e he; rw [List.mem_map] at he; obtain ⟨u, -, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  · intro e he t' ht'; rw [List.mem_map] at he; obtain ⟨u, -, rfl⟩ := he
    cases ht'
  · refine ⟨q', LinkLayerState.runs_append hrun hrun', ?_⟩
    have inv' : BareIpInv c { s with owed_up_len := 0#usize } q' :=
      { inv with
        clock_eq := by rw [hq']; exact inv.clock_eq
        arp_table_nil := by rw [hq']; exact inv.arp_table_nil
        arp_owed_nil := by rw [hq']; exact inv.arp_owed_nil
        arp_asked_nil := by rw [hq']; exact inv.arp_asked_nil
        addrs4_eq := by rw [hq']; exact inv.addrs4_eq
        nd_cache_none := by rw [hq']; exact inv.nd_cache_none
        nd_routers_none := by rw [hq']; exact inv.nd_routers_none
        nd_dest_none := by rw [hq']; exact inv.nd_dest_none
        nd_owedNa_nil := by rw [hq']; exact inv.nd_owedNa_nil
        nd_owedNs_nil := by rw [hq']; exact inv.nd_owedNs_nil
        nd_enabled_none := by rw [hq']; exact inv.nd_enabled_none
        nd_rs_nil := by rw [hq']; exact inv.nd_rs_nil
        nd_ipv6_enabled := by rw [hq']; exact inv.nd_ipv6_enabled
        nd_not_missed := by rw [hq']; exact inv.nd_not_missed
        dups_nil := by rw [hq']; exact inv.dups_nil
        vars_mtu := by rw [hq']; exact inv.vars_mtu
        vars_hop := by rw [hq']; exact inv.vars_hop
        own_eq := by rw [hq']; exact inv.own_eq
        owed_up_len_le := by change (0#usize).val ≤ 16; decide
        owed_up_eq := by rw [hq']; simp [ringElems] }
    exact (bare_done_iff inv').mpr (by rw [hq'])

theorem bare_onTime {c : _root_.Link.Calls.Config} {s' : ArrayLink}
    {l es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (hrun' : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) (l ++ es) q')
    (inv' : BareIpInv c s' q') (t1 t2 : Nat) :
    Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es t1 t2 :=
  fun _ => bare_recoverable_any hrun' inv' t1

private theorem bare_station_step_clock {sc : _root_.Link.Station.Config}
    {q q' : _root_.Link.Station.State} {se : _root_.Link.Station.Ev}
    (hs : _root_.Link.Station.Step sc q se q') :
    match (_root_.Link.Station.rfc sc).time se with
    | none => q'.clock = q.clock
    | some t => q.clock ≤ t ∧ q'.clock = t := by
  cases se with
  | bad _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | ip _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arp _ _ t _ _ =>
    replace hs := LinkStationStep.arp_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact ⟨hle, rfl⟩
  | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | reply _ _ => replace hs := LinkStationStep.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; obtain rfl := hs.next; rfl
  | send _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | request t _ _ _ _ =>
    replace hs := LinkStationStep.request_iff.mp hs
    have hle := hs.clock_le
    obtain rfl := hs.next
    exact ⟨hle, rfl⟩
  | flush t _ _ =>
    obtain ⟨hle, -, -, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | taken => subst hs; rfl
  | holdBack => obtain ⟨-, rfl⟩ := hs; rfl
  | forget _ _ => obtain ⟨-, -, rfl⟩ := hs; rfl

private theorem bare_step_clock {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (hs : _root_.Link.Calls.Step c q e q') :
    match (_root_.Link.Calls.rfc c).time e with
    | none => q'.arp.clock = q.arp.clock
    | some t => q.arp.clock ≤ t ∧ q'.arp.clock = t := by
  cases e with
  | station se =>
    replace hs := LinkStep.station_iff.mp hs
    obtain ⟨arp', m, hs⟩ := hs
    have hst := hs.station
    obtain rfl := hs.next
    have hc := bare_station_step_clock hst
    cases se <;> exact hc
  | ipv6DisabledDrop _ _ => replace hs := LinkStep.ipv6DisabledDrop_iff.mp hs; obtain rfl := hs.next; rfl
  | tick t => obtain ⟨hle, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nd _ _ t _ _ out _ =>
    replace hs := LinkStep.nd_iff.mp hs
    obtain ⟨_, hs⟩ := hs
    have hle := hs.clock_le
    have hrest := hs.outcome
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ => replace hs := LinkStep.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dropUnresolvedNa t _ => replace hs := LinkStep.dropUnresolvedNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | expireUnresolvedAnycastNa t _ => replace hs := LinkStep.expireUnresolvedAnycastNa_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | ns t _ _ _ _ _ _ _ => replace hs := LinkStep.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | nsUnsendable t _ _ => replace hs := LinkStep.nsUnsendable_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dadNs t _ _ _ _ _ _ => replace hs := LinkStep.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | dadEnd t _ => replace hs := LinkStep.dadEnd_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | rs t _ _ _ _ _ => replace hs := LinkStep.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | nud t _ _ => replace hs := LinkStep.nud_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | resolve t _ => replace hs := LinkStep.resolve_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | send6 t f hop _ _ =>
    replace hs := LinkStep.send6_iff.mp hs
    obtain ⟨_, hs⟩ := hs
    have hle := hs.clock_le
    have hrest := hs.next
    change q.arp.clock ≤ t ∧ q'.arp.clock = t
    by_cases hmc : _root_.Link.Nd.isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest
      refine ⟨hle, ?_⟩; dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest
      refine ⟨hle, ?_⟩; dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
  | collect t _ => replace hs := LinkStep.collect_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | collectDest _ => subst hs; rfl
  | collectRouter t _ => replace hs := LinkStep.collectRouter_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | routerExpires t _ => replace hs := LinkStep.routerExpires_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | age t _ _ => replace hs := LinkStep.age_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | address4 rq =>
    cases rq with
    | install a =>
      subst hs; change (if _ then _ else _ : _root_.Link.Calls.State).arp.clock = q.arp.clock
      split <;> rfl
    | withdraw _ => subst hs; rfl
  | request t _ _ _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact ⟨hle, rfl⟩
  | confirm t _ =>
    obtain ⟨hle, _, -, hrest⟩ := hs
    rcases hrest with ⟨_, -, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨hle, rfl⟩
  | queryReport _ _ | queryParameters _ | sendRefused _ _ _ =>
    obtain ⟨-, rfl⟩ := hs; rfl
  | deviceRefusedSend _ _ _ => subst hs; rfl
  | deviceRefusedOwn _ dropped =>
    cases dropped with
    | keep => subst hs; rfl
    | reply _ _ => replace hs := LinkStepOwn.reply_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hst := hs.station; obtain rfl := hs.next; exact bare_station_step_clock hst
    | request _ _ _ _ _ => replace hs := LinkStepOwn.request_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hst := hs.station; obtain rfl := hs.next; exact bare_station_step_clock hst
    | na _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.na_iff.mp hs; obtain ⟨_, _, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | ns _ _ _ _ _ _ _ _ => replace hs := LinkStepOwn.ns_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | dadNs _ _ => replace hs := LinkStepOwn.dadNs_iff.mp hs; obtain ⟨_, _, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
    | rs _ _ _ _ _ _ => replace hs := LinkStepOwn.rs_iff.mp hs; obtain ⟨_, hs⟩ := hs; have hle := hs.clock_le; obtain rfl := hs.next; exact ⟨hle, rfl⟩
  | arpResolutionFailed _ => replace hs := LinkStep.arpResolutionFailed_iff.mp hs; obtain rfl := hs.next; rfl
  | up _ => obtain ⟨_, _, -, rfl⟩ := hs; rfl
  | bareIpIn _ _ | bareIpOut _ => obtain ⟨-, rfl, -⟩ := hs; rfl

private theorem bare_runs_clock_eq_latest {c : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q) :
    q.arp.clock = (_root_.Link.Calls.rfc c).latest l := by
  induction hrun with
  | nil h => subst h; rfl
  | snoc _ hstep ih =>
    rw [Machines.Calls.latest_append]
    have hc := bare_step_clock hstep
    cases ht : (_root_.Link.Calls.rfc c).time _ with
    | none =>
      rw [ht] at hc; simp only [Machines.Rfc.latest, ht, Option.getD_none, Nat.max_zero]; omega
    | some t =>
      rw [ht] at hc; simp only [Machines.Rfc.latest, ht, Option.getD_some, Nat.max_zero]; omega

theorem bare_clock_eq_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : BareIpInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val (min now.val (U64.max - 1)) := by
  simp only [Machines.Rfc.clock, Machines.callTime, ← bare_runs_clock_eq_latest hrun, inv.clock_eq]; omega

theorem bare_kept_extend {c : _root_.Link.Calls.Config}
    {l es : List _root_.Link.Calls.Ev} {q q' : _root_.Link.Calls.State}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (hstep : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below =
      Machines.Calls.tookBelow _root_.Link.Calls.linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc c).above =
      Machines.Calls.tookAbove _root_.Link.Calls.linkReading h xs)
    (hu : List.Forall₂ _root_.Link.Calls.linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc c).up))
    (hd : List.Forall₂ _root_.Link.Calls.linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc c).down)) :
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading (l ++ es) (h ++ xs) := by
  refine
    { allowed := ⟨q', LinkLayerState.runs_append hrun hstep⟩
      below := by
        rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, hkept.below, hb]
      above := by
        rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, hkept.above, ha]
      up := by
        simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
        exact bare_forall₂_append hkept.up hu
      down := by
        simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
        exact bare_forall₂_append hkept.down hd }

theorem bare_tick {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) :
    let now1 : U64 := if callNow now > s.now then callNow now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    Link.advance Mem s now = ok s1 ∧
    now1.val = max s.now.val (min now.val (U64.max - 1)) ∧
    _root_.Link.Calls.Step c q (.tick now1.val) q1 ∧
    BareIpInv c s1 q1 := by
  intro now1 s1 q1
  have hnow1 : now1.val = max s.now.val (min now.val (U64.max - 1)) := advance_now_val s now
  have hle : s.now.val ≤ now1.val := by rw [hnow1]; exact le_max_left _ _
  have hmiss : _root_.Link.Calls.missedAt c q.nd now1.val false := by
    simp [_root_.Link.Calls.missedAt, inv.nd_not_missed, bare_not_overdue inv now1.val]
  have hstep : _root_.Link.Calls.Step c q (.tick now1.val) q1 :=
    ⟨by rw [inv.clock_eq]; exact hle, false, hmiss, by
      dsimp only [q1, _root_.Link.Calls.State.at]
      have hm := inv.nd_not_missed
      cases q with | mk arp addrs4 dups nd =>
        cases nd; dsimp only at hm; subst hm; rfl⟩
  have hadv : Link.advance Mem s now = ok s1 :=
    LinkLayerState.advance_spec s now
  refine ⟨hadv, hnow1, hstep, { inv with clock_eq := rfl }⟩

/-! ## Section 3: Pure execution specs on bare IP states -/

private theorem bare_ready_owed_zero {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    discovery.Link.ready_owed_offset Mem s = ok 0#usize := by
  obtain ⟨r, ready_owed_offset_post⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s inv.owed_start_lt (by rw [inv.owed_len_zero]; decide)
  have hr := ready_owed_offset_post.off_run
  have hle := ready_owed_offset_post.le
  have h0 : r = 0#usize := UScalar.eq_of_val_eq (by
    rw [inv.owed_len_zero] at hle
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v] at hle; omega)
  rwa [h0] at hr

theorem bare_next_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    discovery.Link.next_due Mem s = ok core.num.U64.MAX := by
  obtain ⟨d, hd, -, hwit⟩ := LinkLayerNdCore.next_due_spec s inv.own_len_le
  have hd_eq : d = core.num.U64.MAX := by
    rcases hwit with rfl | ⟨i, hi, o, ho, hst, -⟩ | ⟨n, hn, hnz, -⟩ | ⟨r, hr, hrz, -⟩
    · exact inv.solicit_at_max
    · have := (inv.own_assigned i hi o ho).2.2.2.1; rw [this] at hst; cases hst
    · exact absurd (inv.cache_empty n hn) hnz
    · exact absurd (inv.routers_empty r hr) hrz
  rwa [hd_eq] at hd

theorem bare_timers_noop {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    discovery.Link.timers Mem s s.now = ok s := by
  have hl0 : ∀ (k : Nat) (i : Usize), i.val ≤ s.nd.own_len.val → s.nd.own_len.val - i.val = k →
      discovery.Link.timers_loop0 Mem s s.now i = ok
        (s.medium, s.address, s.addresses, s.addresses_len, s.ipv4_broadcasts, s.neighbours, s.keep_ms,
         s.nd.own, s.nd.own_len, s.nd.cache, s.nd.routers, s.nd.base_reachable_ms,
         s.nd.reachable_ms, s.nd.retrans_ms, s.nd.cur_hop_limit, s.nd.link_mtu,
         s.nd.dad_transmits, s.nd.loopback, s.nd.solicitations, s.nd.solicit_at,
         s.nd.seed, s.nd.generation, s.nd.dests, s.nd.enabled, s.nd.enabled_at,
         s.nd.rs_delay, s.nd.last_rs, s.nd.ns_unheld, s.nd.dest_next,
         s.owed, s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
         s.now, s.due, s.unheld_since, s.arp_due) := by
    intro k; induction k with
    | zero =>
      intro i hi hm
      rw [discovery.Link.timers_loop0, ite_eq_right (fun h => by have : i.val < s.nd.own_len.val := h; omega)]
    | succ k ih =>
      intro i hi hm
      have hlt : i < s.nd.own_len := show i.val < s.nd.own_len.val by omega
      have hi4 : i.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.own.to_slice i (by simp [Slice.length, Array.val_to_slice, s.nd.own.property]; exact hi4))
      have ho_get : s.nd.own.val[i.val]? = some o := by
        rw [List.getElem?_eq_getElem (by rw [s.nd.own.property]; exact hi4)]; simp only [Array.val_to_slice] at hov; rw [hov]
      have hst : o.state = .Assigned := (inv.own_assigned i.val (by omega) o ho_get).2.2.2.1
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (bare_usize_add1_bound (by omega)))
      have hi1e : i1.val = i.val + 1 := by simpa using hi1v
      rw [discovery.Link.timers_loop0, ite_eq_left hlt, bare_own_ref, Std.bind_ok, ho, Std.bind_ok]
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hi1]
      exact ih i1 (by omega) (by omega)
  have hl1 : ∀ (k : Nat) (i : Usize), i.val ≤ 8 → 8 - i.val = k →
      discovery.Link.timers_loop1 Mem s s.now i = ok
        (s.medium, s.address, s.addresses, s.addresses_len, s.ipv4_broadcasts, s.neighbours, s.keep_ms,
         s.nd, s.owed, s.owed_start, s.owed_len, s.owed_up, s.owed_up_start, s.owed_up_len,
         s.now, s.due, s.unheld_since, s.arp_due) := by
    intro k; induction k with
    | zero =>
      intro i hi hm
      rw [discovery.Link.timers_loop1, LinkLayerNdCore.cache_len_eq, Std.bind_ok,
        ite_eq_right (fun h => by have : i.val < 8 := h; omega)]
    | succ k ih =>
      intro i hi hm
      have hlt : i < 8#usize := show i.val < 8 by omega
      obtain ⟨n, hn, hnv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.cache.to_slice i (by simp [Slice.length, Array.val_to_slice, s.nd.cache.property]; omega))
      have hn_mem : n ∈ s.nd.cache.val := by
        have h : s.nd.cache.val[i.val]? = some n := by
          rw [List.getElem?_eq_getElem (by rw [s.nd.cache.property]; omega)]; simp only [Array.val_to_slice] at hnv; rw [hnv]
        exact List.mem_of_getElem? h
      have hnz : n.address = 0#u128 := inv.cache_empty n hn_mem
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (bare_usize_add1_bound (by omega)))
      have hi1e : i1.val = i.val + 1 := by simpa using hi1v
      rw [discovery.Link.timers_loop1, LinkLayerNdCore.cache_len_eq, Std.bind_ok, ite_eq_left hlt,
        bare_cache_ref, Std.bind_ok, hn, Std.bind_ok]
      simp only [hnz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hi1]
      exact ih i1 (by omega) (by omega)
  have hl2 : ∀ (k : Nat) (i : Usize), i.val ≤ 2 → 2 - i.val = k →
      discovery.Link.timers_loop2 Mem s.nd s.now i = ok s.nd := by
    intro k; induction k with
    | zero =>
      intro i hi hm
      rw [discovery.Link.timers_loop2, LinkLayerNdCore.routers_len_eq, Std.bind_ok,
        ite_eq_right (fun h => by have : i.val < 2 := h; omega)]
    | succ k ih =>
      intro i hi hm
      have hlt : i < 2#usize := show i.val < 2 by omega
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.routers.to_slice i (by simp [Slice.length, Array.val_to_slice, s.nd.routers.property]; omega))
      have hr_mem : r ∈ s.nd.routers.val := by
        have h : s.nd.routers.val[i.val]? = some r := by
          rw [List.getElem?_eq_getElem (by rw [s.nd.routers.property]; omega)]; simp only [Array.val_to_slice] at hrv; rw [hrv]
        exact List.mem_of_getElem? h
      have hrz : r.address = 0#u128 := inv.routers_empty r hr_mem
      obtain ⟨i1, hi1, hi1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (bare_usize_add1_bound (by omega)))
      have hi1e : i1.val = i.val + 1 := by simpa using hi1v
      rw [discovery.Link.timers_loop2, LinkLayerNdCore.routers_len_eq, Std.bind_ok, ite_eq_left hlt,
        bare_routers_ref, Std.bind_ok, hr, Std.bind_ok, LinkLayerState.elapsed_spec, Std.bind_ok]
      simp only [hrz, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hi1]
      exact ih i1 (by omega) (by omega)
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hs_re : ({
    medium := s.medium, address := s.address, addresses := s.addresses, addresses_len := s.addresses_len,
    ipv4_broadcasts := s.ipv4_broadcasts, neighbours := s.neighbours, keep_ms := s.keep_ms,
    nd := {
      own := s.nd.own, own_len := s.nd.own_len, cache := s.nd.cache, routers := s.nd.routers,
      base_reachable_ms := s.nd.base_reachable_ms, reachable_ms := s.nd.reachable_ms,
      retrans_ms := s.nd.retrans_ms, cur_hop_limit := s.nd.cur_hop_limit,
      link_mtu := s.nd.link_mtu, dad_transmits := s.nd.dad_transmits,
      loopback := s.nd.loopback, solicitations := s.nd.solicitations,
      solicit_at := s.nd.solicit_at, seed := s.nd.seed, generation := s.nd.generation,
      dests := s.nd.dests, enabled := s.nd.enabled, enabled_at := s.nd.enabled_at,
      rs_delay := s.nd.rs_delay, last_rs := s.nd.last_rs, ns_unheld := s.nd.ns_unheld,
      dest_next := s.nd.dest_next },
    owed := s.owed, owed_start := s.owed_start, owed_len := s.owed_len,
    owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
    now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due } : ArrayLink) = s := by
    cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
  have hsol_max : s.nd.solicit_at = core.num.U64.MAX := inv.solicit_at_max
  have hnd_re : { s.nd with solicit_at := core.num.U64.MAX } = s.nd := by
    cases s with | mk _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
      cases nd0; simp only at hsol_max; subst hsol_max; rfl
  have hs_due_re : { s with due := core.num.U64.MAX } = s := by
    have hd := inv.due_max; cases s; simp only at hd; subst hd; rfl
  unfold discovery.Link.timers
  rw [hl0 s.nd.own_len.val 0#usize (Nat.zero_le _) (by simp), Std.bind_ok]
  simp only [uncurry_apply_pair]
  rw [hs_re, hl1 8 0#usize (by decide) rfl, Std.bind_ok]
  simp only [uncurry_apply_pair]
  rw [hl2 2 0#usize (by decide) rfl, Std.bind_ok, h1001, Std.bind_ok,
    LinkLayerState.elapsed_spec, Std.bind_ok]
  have hsol_ite : (if ((s.nd.solicit_at ≤ s.now) && (s.nd.solicitations = 0#u8)) &&
      decide (s.nd.enabled_at.val + (1001#u64).val ≤ s.now.val)
      then ok core.num.U64.MAX else ok s.nd.solicit_at) = ok core.num.U64.MAX := by
    rw [hsol_max]; split_ifs <;> rfl
  rw [hsol_ite, Std.bind_ok, hnd_re]
  have hre2 : ({
    medium := s.medium, address := s.address, addresses := s.addresses, addresses_len := s.addresses_len,
    ipv4_broadcasts := s.ipv4_broadcasts, neighbours := s.neighbours, keep_ms := s.keep_ms, nd := s.nd, owed := s.owed, owed_start := s.owed_start,
    owed_len := s.owed_len, owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
    now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due } : ArrayLink) = s := by
    cases s; rfl
  rw [hre2, bare_next_due_max inv, Std.bind_ok]
  exact congrArg ok hs_due_re

private theorem bare_nd_ready_len_zero {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    discovery.Link.nd_ready_len Mem s s.now = ok 0#usize := by
  obtain ⟨len, dad, ns, src, rs, nd_ready_len_post⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  have hdad := nd_ready_len_post.dad_run
  have hns := nd_ready_len_post.ns_run
  have hsrc := nd_ready_len_post.assigned
  have hrs := nd_ready_len_post.rs_run
  have hrl := nd_ready_len_post.len_run
  have hiff0 := nd_ready_len_post.len_zero_iff
  have hdad_eq : dad = s.nd.own_len := by
    obtain ⟨d', ready_dad_post⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
    have hd' := ready_dad_post.run
    have hle := ready_dad_post.le
    have hlt_d := ready_dad_post.found
    rw [hdad, ok.injEq] at hd'; subst hd'
    apply UScalar.eq_of_val_eq; by_contra hne
    have hlt : dad.val < s.nd.own_len.val := by omega
    obtain ⟨o, ho, hst, -, -⟩ := hlt_d hlt
    have := (inv.own_assigned dad.val hlt o ho).2.2.2.1; rw [this] at hst; cases hst
  have hns_eq : ns = 8#usize := by
    obtain ⟨ns', src', ready_ns_post⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
    have hsrc' := ready_ns_post.assigned
    have hns' := ready_ns_post.run
    have hle := ready_ns_post.idx_le
    have hlt_ns := ready_ns_post.found
    rw [hns, ok.injEq] at hns'; subst hns'
    apply UScalar.eq_of_val_eq; by_contra hne
    have h8v : (8#usize).val = 8 := rfl
    have hlt : ns.val < 8 := by omega
    obtain ⟨-, n, hn_get, hnz, -⟩ := hlt_ns hlt
    exact hnz (inv.cache_empty n (List.mem_of_getElem? hn_get))
  have hrs_f : rs = false := by
    obtain ⟨rs', hrs', hiff⟩ := LinkLayerNdWire.ready_rs_spec s s.now
    rw [hrs, ok.injEq] at hrs'; subst hrs'
    cases h : rs with
    | false => rfl
    | true =>
      have hcond := hiff.mp h
      exact absurd inv.solicit_at_max hcond.1
  have hlen0 := hiff0.mpr ⟨congrArg UScalar.val hdad_eq, congrArg UScalar.val hns_eq, hrs_f⟩
  have : len = 0#usize := UScalar.eq_of_val_eq hlen0
  rwa [this] at hrl

theorem bare_next_arp_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    Link.next_arp Mem s = ok core.num.U64.MAX := by
  obtain ⟨res, hres, hz, hpos⟩ := LinkLayerArp.next_arp_spec s
  have hmax : res.val = U64.max := by
    by_cases h0 : s.addresses_len.val = 0
    · exact hz h0
    · rcases (hpos (by omega)).2 with h | ⟨n, hn, hku, -, -⟩
      · exact h
      · have := (inv.nb_empty n hn).1; rw [this] at hku; cases hku
  have heq : res = core.num.U64.MAX := UScalar.eq_of_val_eq (hmax.trans u64_max_val.symm)
  rwa [heq] at hres

private theorem bare_request_header_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    Link.request_header Mem s = ok (none, s) := by
  obtain ⟨w, wanted_post⟩ := LinkLayerArp.wanted_spec s s.now
  have hw := wanted_post.run
  have hwle := wanted_post.idx_le
  have hwlt := wanted_post.found
  have hw8 : w = 8#usize := by
    apply UScalar.eq_of_val_eq; by_contra hne
    have h8v : (8#usize).val = 8 := rfl
    have hlt : w.val < 8 := by omega
    obtain ⟨-, -, n, hn_get, hku, -, -⟩ := hwlt hlt
    have := (inv.nb_empty n (List.mem_of_getElem? hn_get)).1; rw [this] at hku; cases hku
  rw [hw8] at hw
  obtain ⟨fp, hfp, hfple, -, hfpeq⟩ := LinkLayerArp.free_place_spec s s.now
  have hfp_ne8 (atEnd : s.now = core.num.U64.MAX) : fp ≠ 8#usize := by
    intro h8
    have h8v : fp.val = 8 := by rw [h8]; rfl
    have hall := hfpeq h8v
    have hlen8 : s.neighbours.val.length = 8 := s.neighbours.property
    have hne : s.neighbours.val ≠ [] := by intro he; rw [he] at hlen8; simp at hlen8
    obtain ⟨n0, hn0⟩ := List.exists_mem_of_ne_nil s.neighbours.val hne
    obtain ⟨hk, -, asked⟩ := inv.nb_empty n0 hn0
    apply (hall n0 hn0).2
    refine ⟨?_, ?_, ?_⟩
    · intro hold
      rw [hk] at hold
      cases hold
    · rw [atEnd, u64_max_val]
      scalar_tac
    · rw [asked]
      trivial
  have hunh_f : Link.unheld_live Mem s s.now = ok false := by
    rw [LinkLayerArp.unheld_live_spec, inv.unheld_never]
  obtain ⟨m1, hm1, -⟩ := LinkStationSend.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by rw [u64_max_val, u64_max_nat]; decide))
  unfold Link.request_header
  by_cases hlt : s.now < s.arp_due
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt, fail_due_arp_empty s s.now (fun n member => (inv.nb_empty n member).1),
      Std.bind_ok, hw, Std.bind_ok, LinkLayerArp.neighbours_len_eq, Std.bind_ok,
      ite_eq_left rfl, bare_next_arp_max inv, Std.bind_ok, hunh_f, Std.bind_ok]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hm1, hfp]
    have endClock : s.now = core.num.U64.MAX := by
      apply UScalar.eq_of_val_eq
      rw [inv.arp_due_max] at hlt
      have le : core.num.U64.MAX.val ≤ s.now.val := Nat.le_of_not_gt hlt
      rw [u64_max_val] at le ⊢
      scalar_tac
    simp only [decide_eq_false (hfp_ne8 endClock), Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have hs_eq : { s with arp_due := core.num.U64.MAX } = s := by
      have ha := inv.arp_due_max; cases s; simp only at ha; subst ha; rfl
    rw [hs_eq]

theorem bare_prepare_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (now : U64) :
    let s1 : ArrayLink := { s with now := if callNow now > s.now then callNow now else s.now }
    linkLayer.prepare s now = ok (none, s1) := by
  intro s1
  obtain ⟨hadv, -, -, inv1⟩ := bare_tick inv now
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare
  rw [hadv, Std.bind_ok]
  have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
    split_ifs
    · exact bare_timers_noop inv1
    · rfl
  have hpr : (if s1.owed_len > 0#usize then discovery.Link.prune_owed Mem s1 s1.now else ok s1) = ok s1 := by
    rw [inv1.owed_len_zero]; simp
  rw [htm, Std.bind_ok, hpr, Std.bind_ok, bare_ready_owed_zero inv1, Std.bind_ok,
    ite_eq_left inv1.owed_len_zero.symm]
  by_cases hge : s1.now ≥ s1.due
  · rw [ite_eq_left hge, bare_nd_ready_len_zero inv1, Std.bind_ok, ite_eq_right (show ¬ (0#usize > 0#usize) by decide),
      bare_next_due_max inv1, Std.bind_ok]
    have hs1_due : { s1 with due := core.num.U64.MAX } = s1 := by
      have hd := inv1.due_max
      dsimp only [s1] at hd ⊢
      cases s; simp only at hd; subst hd; rfl
    dsimp only [s1] at hs1_due ⊢
    rw [hs1_due]
    by_cases ha : s1.now < s1.arp_due
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]; exact bare_request_header_none inv1
  · rw [ite_eq_right hge]
    by_cases ha : s1.now < s1.arp_due
    · rw [ite_eq_left ha]
    · rw [ite_eq_right ha]; exact bare_request_header_none inv1

theorem bare_wake_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    linkLayer.wake s = ok (if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  rw [bare_ready_owed_zero inv, Std.bind_ok, inv.owed_len_zero, inv.arp_due_max, inv.due_max]
  simp only [show ¬ (0#usize < 0#usize) by decide, decide_false, Bool.false_or,
    show ¬ (core.num.U64.MAX < core.num.U64.MAX) by decide, ↓reduceIte]
  by_cases h : s.owed_up_len > 0#usize <;> simp [h]

end LinkLayerBareIp
