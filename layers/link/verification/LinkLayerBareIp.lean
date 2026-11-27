import LinkLayerState
import LinkLayerArp
import LinkLayerNdCore
import LinkLayerNdWire
import LinkLayerProgress
import LinkStationSend
import RfcFormLinkCalls
import RfcFormLinkReading
import LayerRfc

/-! # Bare IP (`Medium::Ip`) refinement of `Link<Arrays>` against `Link.Calls.rfc`

When `Link::new` is called with `Medium::Ip`, Ethernet framing, ARP, and IPv6
Neighbor Discovery are bypassed:
* `arrive` inspects the IP version nibble and hands IPv4/IPv6 packets straight up.
* `header` checks `request.bytes ≤ mtu` (1500) and answers `Now { len := 0, least := 0 }`.
* `wrap` leaves the packet untouched and emits `Ev.bareIpOut`.
* `want`, `prepare`, and `wake` (when `owed_up_len = 0`) are quiescent; `call`
  installs/withdraws IPv4 and IPv6 addresses (assigning IPv6 addresses immediately
  without DAD, queuing `AddressReport::Assigned` into `owed_up` for `pull`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace LinkLayerBareIp

/-! ## Section 0: Small local array & memory helpers -/

private theorem bare_own_ref (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref a = ok a.to_slice := rfl

private theorem bare_own_mut (a : Std.Array nd.Own 4#usize) :
    Mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

private theorem bare_cache_ref (a : Std.Array nd.Neighbour6 8#usize) :
    Mem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref a = ok a.to_slice := rfl

private theorem bare_routers_ref (a : Std.Array nd.Router6 2#usize) :
    Mem.coreconvertAsRefSelf_Routers6SliceRouter6Inst.as_ref a = ok a.to_slice := rfl

private theorem bare_addrs_ref (a : Std.Array U32 4#usize) :
    Mem.coreconvertAsRefSelf_AddressesSliceU32Inst.as_ref a = ok a.to_slice := rfl

private theorem bare_addrs_mut (a : Std.Array U32 4#usize) :
    Mem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut a = ok (a.to_slice, arrayMutBack a) := rfl

private theorem bare_owed_ref (a : Std.Array Owed 8#usize) :
    Mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref a = ok a.to_slice := rfl

private theorem bare_arrayMutBack_self {T : Type} {n : Usize} (a : Std.Array T n) :
    arrayMutBack a a.to_slice = a := by
  rw [Std.Array.eq_iff]
  exact (arrayMutBack_val a a.to_slice (by simp [Array.val_to_slice, a.property])).trans
    (Array.val_to_slice a)

private theorem bare_usize_add1_bound {i : Usize} (hi : i.val ≤ 16) :
    i.val + (1#usize).val ≤ Usize.max := by
  scalar_tac


private theorem bare_addrs4_pair_inj {a b : U32}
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
  owed_up_start_lt : s.owed_up_start.val < 16
  owed_up_len_le : s.owed_up_len.val ≤ 16
  owed_up_eq : q.nd.owedUp = (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val 16).map readOwedUp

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

private theorem bare_not_overdue {c : _root_.Link.Calls.Config} {s : ArrayLink}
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

private theorem bare_done_iff {c : _root_.Link.Calls.Config} {s : ArrayLink}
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

private theorem bare_recoverable_any {c : _root_.Link.Calls.Config} {s : ArrayLink}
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

private theorem bare_onTime {c : _root_.Link.Calls.Config} {s' : ArrayLink}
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
    obtain ⟨-, -, -, -, hle, -, rfl⟩ := hs
    exact ⟨hle, rfl⟩
  | arpBad _ _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | arpIgnored _ _ => obtain ⟨-, -, -, rfl⟩ := hs; rfl
  | reply _ _ => obtain ⟨_, _, -, -, rfl⟩ := hs; rfl
  | send _ _ => obtain ⟨-, rfl⟩ := hs; rfl
  | request t _ _ _ _ =>
    obtain ⟨hle, -, -, -, -, rfl⟩ := hs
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
    obtain ⟨arp', m, hst, -, rfl, -⟩ := hs
    have hc := bare_station_step_clock hst
    cases se <;> exact hc
  | ipv6DisabledDrop _ _ => obtain ⟨-, -, -, -, rfl⟩ := hs; rfl
  | tick t => obtain ⟨hle, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nd _ _ t _ _ out _ =>
    obtain ⟨hle, -, -, -, -, _, -, hrest⟩ := hs
    cases out with
    | discard => obtain ⟨-, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | accept _ _ => obtain ⟨_, -, -, rfl⟩ := hrest; exact ⟨hle, rfl⟩
    | routerRedirect => cases hrest
  | na t _ _ _ _ _ _ _ => obtain ⟨hle, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dropUnresolvedNa t _ => obtain ⟨hle, -, _, _, _, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | expireUnresolvedAnycastNa t _ => obtain ⟨hle, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | ns t _ _ _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nsUnsendable t _ _ => obtain ⟨hle, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadNs t _ _ _ _ _ _ => obtain ⟨hle, -, -, _, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | dadEnd t _ => obtain ⟨hle, _, -, -, _, _, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | rs t _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | nud t _ _ => obtain ⟨hle, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | resolve t _ => obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | send6 t f hop _ _ =>
    obtain ⟨hle, -, -, -, -, -, -, -, _, -, hrest⟩ := hs
    change q.arp.clock ≤ t ∧ q'.arp.clock = t
    by_cases hmc : _root_.Link.Nd.isMulticast hop = true
    · simp only [hmc, ↓reduceIte] at hrest; subst hrest
      refine ⟨hle, ?_⟩; dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
    · simp only [hmc, Bool.false_eq_true, ↓reduceIte] at hrest
      obtain ⟨_, _, -, -, -, -, rfl⟩ := hrest
      refine ⟨hle, ?_⟩; dsimp only [_root_.Link.Calls.State.at]; split <;> rfl
  | collect t _ => obtain ⟨hle, _, _, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | collectDest _ => subst hs; rfl
  | collectRouter t _ => obtain ⟨hle, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | routerExpires t _ => obtain ⟨hle, _, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | age t _ _ => obtain ⟨hle, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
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
    | reply _ _ => obtain ⟨_, _, hst, -, rfl, -⟩ := hs; exact bare_station_step_clock hst
    | request _ _ _ _ _ => obtain ⟨_, _, hst, -, rfl, -⟩ := hs; exact bare_station_step_clock hst
    | na _ _ _ _ _ _ _ _ => obtain ⟨hle, -, -, _, _, _, -, -, -, -, -, -, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | ns _ _ _ _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | dadNs _ _ => obtain ⟨hle, -, -, _, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
    | rs _ _ _ _ _ _ => obtain ⟨hle, -, -, -, -, -, _, -, rfl⟩ := hs; exact ⟨hle, rfl⟩
  | arpResolutionFailed _ => obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := hs; rfl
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

private theorem bare_clock_eq_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q)
    (inv : BareIpInv c s q) (now : U64) :
    (_root_.Link.Calls.rfc c).clock l now = max s.now.val now.val := by
  simp only [Machines.Rfc.clock, ← bare_runs_clock_eq_latest hrun, inv.clock_eq]; omega

private theorem bare_kept_extend {c : _root_.Link.Calls.Config}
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

private theorem bare_tick {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64) :
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    Link.advance Mem s now = ok s1 ∧
    now1.val = max s.now.val now.val ∧
    _root_.Link.Calls.Step c q (.tick now1.val) q1 ∧
    BareIpInv c s1 q1 := by
  intro now1 s1 q1
  have hnow1 : now1.val = max s.now.val now.val := by
    dsimp only [now1]; split_ifs with h
    · have : s.now.val < now.val := h; omega
    · have : ¬ (s.now.val < now.val) := h; omega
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
  obtain ⟨r, hr, hle, -, -⟩ :=
    LinkLayerProgress.ready_owed_offset_spec s inv.owed_start_lt (by rw [inv.owed_len_zero]; decide)
  have h0 : r = 0#usize := UScalar.eq_of_val_eq (by
    rw [inv.owed_len_zero] at hle
    have h0v : (0#usize).val = 0 := rfl
    rw [h0v] at hle; omega)
  rwa [h0] at hr

private theorem bare_next_due_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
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

private theorem bare_timers_noop {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
  obtain ⟨len, dad, ns, src, rs, hdad, hns, hsrc, hrs, hrl, -, -, -, -, -, hiff0⟩ :=
    LinkLayerNdWire.nd_ready_len_spec s s.now inv.own_len_le
  have hdad_eq : dad = s.nd.own_len := by
    obtain ⟨d', hd', hle, hlt_d, -⟩ := LinkLayerNdWire.ready_dad_spec s s.now inv.own_len_le
    rw [hdad, ok.injEq] at hd'; subst hd'
    apply UScalar.eq_of_val_eq; by_contra hne
    have hlt : dad.val < s.nd.own_len.val := by omega
    obtain ⟨o, ho, hst, -, -⟩ := hlt_d hlt
    have := (inv.own_assigned dad.val hlt o ho).2.2.2.1; rw [this] at hst; cases hst
  have hns_eq : ns = 8#usize := by
    obtain ⟨ns', src', hsrc', hns', hle, hlt_ns, -⟩ := LinkLayerNdWire.ready_ns_spec s s.now inv.own_len_le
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

private theorem bare_next_arp_max {c : _root_.Link.Calls.Config} {s : ArrayLink}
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
  obtain ⟨w, hw, hwle, hwlt, -⟩ := LinkLayerArp.wanted_spec s s.now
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

private theorem bare_prepare_none {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (now : U64) :
    let s1 : ArrayLink := { s with now := if now > s.now then now else s.now }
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

private theorem bare_wake_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) :
    linkLayer.wake s = ok (if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX) := by
  change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake Mem s = _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wake
  rw [bare_ready_owed_zero inv, Std.bind_ok, inv.owed_len_zero, inv.arp_due_max, inv.due_max]
  simp only [show ¬ (0#usize < 0#usize) by decide, decide_false, Bool.false_or,
    show ¬ (core.num.U64.MAX < core.num.U64.MAX) by decide, ↓reduceIte]
  by_cases h : s.owed_up_len > 0#usize <;> simp [h]

/-! ## Section 4: `MeetsRfc` obligations for bare IP -/

private theorem bare_arrive {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (below : fictionet_interface_frames.Wire (Slice U8)) (hrel : BareIpRel c s l h) :
    ∃ a s', linkTakes.arrive s now below = ok (a, s') ∧
      Machines.Calls.Hands (fun _ _ => True) below a ∧
      ((∃ es, BareIpRel c s' (l ++ es) (h ++ .below below :: Machines.Calls.answer a) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
        (a = .Held → Machines.Calls.HeldThen linkTakes (_root_.Link.Calls.rfc c)
          (fun _ _ => True) (BareIpRel c) s' (l ++ es) (h ++ [.below below]) now) ∧
        ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
          BareIpRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)
            ((_root_.Link.Calls.rfc c).clock (l ++ es) now)) ∨
       (a = .Done ∧ Machines.Calls.OwesPrepare linkTakes s now ∧
        (_root_.Link.Calls.rfc c).controlOnly l (_root_.Link.Calls.linkReading.below (Machines.Calls.downs h) (.record below)) ∧
        ∃ es, BareIpRel c s' (l ++ es) (h ++ [.offered below]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now))) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have harr_eq : linkTakes.arrive s now below = (do let a ← arrive_ip below.bytes; ok (a, s)) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive Mem s now below = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
    have hm := inv.medium
    have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    simp [hm, hs_ip]
  let raw := below.bytes.val.map _root_.Link.ofWire
  have href_helper : ∀ (a : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device)
      (es : List _root_.Link.Calls.Ev),
      BareIpRel c s (l ++ es) (h ++ .below below :: Machines.Calls.answer a) →
      ∀ x, a = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s now why = ok s'' ∧
        BareIpRel c s'' (l ++ es ++ es') (h ++ .below below :: Machines.Calls.answer a ++ [.above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
    intro a es hrel' x ha why _
    subst ha
    obtain ⟨q', hrun', hkept', inv'⟩ := hrel'
    have hst : _root_.Link.Calls.Step c q' (.station .taken) q' :=
      ⟨q'.arp, q'.nd.missedDeadline, rfl, rfl, by cases q'; rfl, (fun _ _ _ hc => by cases hc), Or.inl rfl⟩
    have hrun'' := LinkLayerState.runs_append hrun' (LinkLayerProgress.runs_single_step hst)
    have hkept'' : Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading
        (l ++ es ++ [.station .taken])
        ((h ++ .below below :: Machines.Calls.answer (.Up x)) ++ [.above (.refusal why)]) :=
      bare_kept_extend hrun' (LinkLayerProgress.runs_single_step hst) hkept'
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
    rw [List.append_assoc] at hkept''
    exact ⟨s, [.station .taken], rfl, ⟨q', hrun'', by simpa [List.append_assoc] using hkept'', inv'⟩,
      fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun'' inv' _ _⟩
  unfold arrive_ip at harr_eq
  cases hbytes : below.bytes.val with
  | nil =>
    have hemp : core.slice.Slice.is_empty below.bytes = ok true := by
      simp [core.slice.Slice.is_empty, Slice.len, Slice.length, hbytes]
    rw [hemp, Std.bind_ok, ite_eq_left rfl, Std.bind_ok] at harr_eq
    have hst : _root_.Link.Calls.Step c q (.bareIpIn raw none) q := ⟨inv.bareIp_true, rfl, by simp [raw, hbytes]⟩
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
    have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept (xs := [.below below])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    have hrel' : BareIpRel c s (l ++ [.bareIpIn raw none]) (h ++ .below below :: Machines.Calls.answer .Done) :=
      ⟨q, hrun', hkept', inv⟩
    exact ⟨.Done, s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw none], hrel',
      fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper .Done _ hrel'⟩⟩
  | cons b0 rest =>
    have hne : core.slice.Slice.is_empty below.bytes = ok false := by
      simp [core.slice.Slice.is_empty, Slice.len, Slice.length, hbytes]
    have hidx0 : Slice.index_usize below.bytes 0#usize = ok b0 := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, hbytes]
    obtain ⟨v, hshr, hvv⟩ := LinkStationSend.ok_of_spec (U8.ShiftRight_IScalar_spec (x := b0) (y := 4#i32) (by decide) (by decide))
    have hv_val : v.val = b0.val / 16 := by simpa [Nat.shiftRight_eq_div_pow] using hvv.1
    rw [hne, Std.bind_ok, ite_eq_right (show ¬ (false = true) by decide), hidx0, Std.bind_ok, hshr, Std.bind_ok] at harr_eq
    have hb0_of : (_root_.Link.ofWire b0).toNat = b0.val := by
      simp [_root_.Link.ofWire, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show b0.val < 256 by have := b0.hBounds; simp [UScalarTy.numBits] at *; omega)]
    by_cases hv4 : b0.val / 16 = 4
    · split at harr_eq
      · simp only [input_of, IPV4, IPV6, Std.bind_ok, ↓reduceIte] at harr_eq
        have hst : _root_.Link.Calls.Step c q (.bareIpIn raw (some (.ipv4 raw .unicast))) q :=
          ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4]⟩
        have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
        have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
          (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv4 below.bytes .Unicast))))
          (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
          (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        have hrel' : BareIpRel c s (l ++ [.bareIpIn raw (some (.ipv4 raw .unicast))])
            (h ++ .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv4 below.bytes .Unicast)))) :=
          ⟨q, hrun', hkept', inv⟩
        exact ⟨.Up (.Packet (.Ipv4 below.bytes .Unicast)), s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw (some (.ipv4 raw .unicast))], hrel',
          fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper _ _ hrel'⟩⟩
      · change 6 = b0.val / 16 at hv_val; omega
      · rename_i hne4 _; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv4]; rfl)) hne4
    · by_cases hv6 : b0.val / 16 = 6
      · split at harr_eq
        · change 4 = b0.val / 16 at hv_val; omega
        · simp only [input_of, IPV4, IPV6, Std.bind_ok, show ¬ (0x86dd#u16 = 0x0800#u16) by decide,
            not_true_eq_false, decide_false, ↓reduceIte] at harr_eq
          have hst : _root_.Link.Calls.Step c q (.bareIpIn raw (some (.ipv6 raw false))) q :=
            ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4, hv6]⟩
          have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
          have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
            (xs := .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv6 below.bytes false))))
            (by simp [Machines.Calls.answer, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
            (by simp [Machines.Calls.answer, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.answer, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
            (by simp [Machines.Calls.answer, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          have hrel' : BareIpRel c s (l ++ [.bareIpIn raw (some (.ipv6 raw false))])
              (h ++ .below below :: Machines.Calls.answer (.Up (.Packet (.Ipv6 below.bytes false)))) :=
            ⟨q, hrun', hkept', inv⟩
          exact ⟨.Up (.Packet (.Ipv6 below.bytes false)), s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw (some (.ipv6 raw false))], hrel',
            fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
            bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper _ _ hrel'⟩⟩
        · rename_i _ hne6; exact absurd (UScalar.eq_of_val_eq (by rw [hv_val, hv6]; rfl)) hne6
      · split at harr_eq
        · exact absurd (by change 4 = b0.val / 16 at hv_val; omega) hv4
        · exact absurd (by change 6 = b0.val / 16 at hv_val; omega) hv6
        · rw [Std.bind_ok] at harr_eq
          have hst : _root_.Link.Calls.Step c q (.bareIpIn raw none) q :=
            ⟨inv.bareIp_true, rfl, by simp [raw, hbytes, hb0_of, hv4, hv6]⟩
          have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
          have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept (xs := [.below below])
            (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, raw])
            (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
            (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
          have hrel' : BareIpRel c s (l ++ [.bareIpIn raw none]) (h ++ .below below :: Machines.Calls.answer .Done) :=
            ⟨q, hrun', hkept', inv⟩
          exact ⟨.Done, s, harr_eq, trivial, Or.inl ⟨[.bareIpIn raw none], hrel',
            fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
            bare_onTime hrun' inv _ _, (fun hc => by cases hc), href_helper .Done _ hrel'⟩⟩

private theorem bare_pull {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (hrel : BareIpRel c s l h) :
    ∃ p s' es, linkTakes.pull s now = ok (p, s') ∧
      BareIpRel c s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) ∧
      ∀ x, p = .Up x → ∀ why, True → ∃ s'' es', linkTakes.refused s' now why = ok s'' ∧
        BareIpRel c s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock (l ++ es) now) es' ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) (l ++ es) es'
          ((_root_.Link.Calls.rfc c).clock (l ++ es) now) ((_root_.Link.Calls.rfc c).clock (l ++ es) now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  change ∃ p s' es, fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = ok (p, s') ∧ _
  unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
  by_cases hfast : (s.owed_up_len = 0#usize) && (now < s.due)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hfast)]
    exact ⟨.Nothing, s, [], rfl, ⟨q, by simpa using hrun, by simpa [Machines.Calls.pulled] using hkept, inv⟩,
      (fun _ hc => by cases hc), bare_onTime (es := []) (by simpa using hrun) inv _ _, (fun _ hc => by cases hc)⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hfast)]
    unfold Link.pull_owed
    obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    change now1.val = max s.now.val now.val at hnow1
    change BareIpInv c s1 q1 at inv1
    have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs; exact bare_timers_noop inv1; rfl
    have arp : (if s1.now ≥ s1.arp_due then Link.fail_due_arp Mem s1 s1.now else ok s1) = ok s1 := by
      split_ifs
      · exact fail_due_arp_empty s1 s1.now (fun n member => (inv1.nb_empty n member).1)
      · rfl
    rw [hadv, Std.bind_ok, htm, Std.bind_ok, arp, Std.bind_ok]
    have hclk_eq := bare_clock_eq_max hrun inv now
    by_cases h0 : s1.owed_up_len = 0#usize
    · rw [ite_eq_left h0]
      have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
      have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Nothing, s1, [.tick now1.val], rfl, ⟨q1, hrun1, hkept1, inv1⟩,
        fun e he => by rw [hclk_eq]; simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun1 inv1 _ _, fun _ hc => by cases hc⟩
    · rw [ite_eq_right h0]
      have hpos : 0 < s1.owed_up_len.val := by
        have : s1.owed_up_len.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq e); omega
      obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
        (Std.Array.index_usize_spec s1.owed_up s1.owed_up_start (by simpa [s1.owed_up.property] using inv1.owed_up_start_lt))
      obtain ⟨st1, hst1, hst1v⟩ := LinkLayerState.after_spec s1.owed_up_start OWED_UP
        (by simp [OWED_UP]; exact inv1.owed_up_start_lt) (by simp [OWED_UP]; scalar_tac)
      have hst1_mod : st1.val = (s1.owed_up_start.val + 1) % 16 := by
        simpa [OWED_UP] using hst1v
      obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
        (Usize.sub_spec (x := s1.owed_up_len) (y := 1#usize) (by scalar_tac))
      have hlen1_val : len1.val + 1 = s1.owed_up_len.val := by
        have : (1#usize).val = 1 := rfl; omega
      have hring_cons : ringElems s1.owed_up.val s1.owed_up_start.val s1.owed_up_len.val 16 =
          item :: ringElems s1.owed_up.val st1.val len1.val 16 := by
        have hitem_getD : s1.owed_up.val.getD (s1.owed_up_start.val % 16) default = item := by
          rw [Nat.mod_eq_of_lt inv1.owed_up_start_lt, LinkStationSend.getD_eq _ _ _ (by rw [s1.owed_up.property]; exact inv1.owed_up_start_lt)]
          exact hitemv.symm
        unfold ringElems
        rw [show s1.owed_up_len.val = len1.val + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero, hitem_getD, List.cons.injEq, true_and]
        apply List.map_congr_left
        intro j _; simp only [Function.comp_def, hst1_mod]
        congr 1; omega
      let s2 : ArrayLink := { s1 with owed_up_start := st1, owed_up_len := len1 }
      let q2 : _root_.Link.Calls.State :=
        { q1 with nd := { q1.nd with owedUp := (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 16).map readOwedUp } }
      have hstep_up : _root_.Link.Calls.Step c q1 (.up (readOwedUp item)) q2 :=
        ⟨[], (ringElems s2.owed_up.val s2.owed_up_start.val s2.owed_up_len.val 16).map readOwedUp,
          by rw [inv1.owed_up_eq, hring_cons]; rfl, rfl⟩
      have inv2 : BareIpInv c s2 q2 :=
        { inv1 with
          owed_up_start_lt := by change st1.val < 16; rw [hst1_mod]; exact Nat.mod_lt _ (by decide)
          owed_up_len_le := by change len1.val ≤ 16; have := inv1.owed_up_len_le; omega
          owed_up_eq := rfl }
      have hrun2 := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hstep_up))
      let toIp := queuedNotice item
      have hexec : (do
          let item0 ← Std.Array.index_usize s1.owed_up s1.owed_up_start
          let i1 ← after s1.owed_up_start OWED_UP
          let i2 ← s1.owed_up_len - 1#usize
          match item0 with
          | .Address rep => ok (fictionet_core.layer.Pulled.Up (.Address rep), { s1 with owed_up_start := i1, owed_up_len := i2 })
          | .Parameters par => ok (fictionet_core.layer.Pulled.Up (.Parameters par), { s1 with owed_up_start := i1, owed_up_len := i2 })
          | .Unreachable hop => do
              let a ← lift (core.num.U128.to_be_bytes hop)
              let s_e ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
              ok (fictionet_core.layer.Pulled.Up (.Unreachable { next_hop := .V6 a, packet := s_e }), { s1 with owed_up_start := i1, owed_up_len := i2 })
          | .Unreachable4 hop => do
              let a ← lift (core.num.U32.to_be_bytes hop)
              let s_e ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET ()
              ok (fictionet_core.layer.Pulled.Up (.Unreachable { next_hop := .V4 a, packet := s_e }), { s1 with owed_up_start := i1, owed_up_len := i2 })) =
          ok (fictionet_core.layer.Pulled.Up toIp, s2) := by
        rw [hitem, Std.bind_ok, hst1, Std.bind_ok, hlen1, Std.bind_ok]
        have empty : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) EMPTY_PACKET () =
            ok EMPTY_PACKET.to_slice := rfl
        cases item <;> simp [toIp, queuedNotice, s2, lift, Std.bind_ok, empty]
      have hread_eq : _root_.Link.Calls.linkReading.up (.record toIp) (readOwedUp item) := by
        cases item with
        | Address rep => cases rep <;> rfl
        | Parameters par => rfl
        | Unreachable hop =>
          simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf,
            LinkLayerNdWire.to_be_bytes16_eq]
        | Unreachable4 hop =>
          simp [toIp, queuedNotice, readOwedUp, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressOf,
            LinkLayerArp.to_be_bytes4_eq]
      have hkept2 := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hstep_up)) hkept
        (xs := Machines.Calls.pulled (.Up toIp))
        (by simp [Machines.Calls.pulled, Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.pulled, Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hread_eq])
        (by simp [Machines.Calls.pulled, Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      refine ⟨.Up toIp, s2, [.tick now1.val, .up (readOwedUp item)], hexec, ⟨q2, hrun2, hkept2, inv2⟩,
        fun e he => by
          rw [hclk_eq]; simp at he; rcases he with rfl | rfl
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1]
          · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun2 inv2 _ _, ?_⟩
      intro x hx why _; cases hx
      have hst_t : _root_.Link.Calls.Step c q2 (.station .taken) q2 :=
        ⟨q2.arp, q2.nd.missedDeadline, rfl, rfl, by cases q2; rfl, (fun _ _ _ hc => by cases hc), Or.inl rfl⟩
      have hrun3 := LinkLayerState.runs_append hrun2 (LinkLayerProgress.runs_single_step hst_t)
      have hkept3 := bare_kept_extend hrun2 (LinkLayerProgress.runs_single_step hst_t) hkept2 (xs := [.above (.refusal why)])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps])
      exact ⟨s2, [.station .taken], rfl, ⟨q2, hrun3, by rw [Machines.Calls.pulled] at hkept3; simp only [List.append_assoc, List.cons_append, List.nil_append] at hkept3 ⊢; exact hkept3, inv2⟩,
        fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, _root_.Link.Station.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun3 inv2 _ _⟩

private theorem bare_header {c : _root_.Link.Calls.Config} {s l h}
    (rq : fictionet_interface_packets.Frame U32) (hrel : BareIpRel c s l h) :
    ∃ o, linkLayer.header s rq = ok o ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ _root_.Link.Calls.linkMaxFrame ∧ hd.least.val ≤ _root_.Link.Calls.linkMaxFrame ∧
        (∀ (now : U64) (out : Slice U8), hd.len.val ≤ out.length →
          _root_.Link.Calls.linkSized rq (out.length - hd.len.val) →
          ∃ s' out' es, linkLayer.wrap s now rq out = ok (s', out') ∧
            out'.length = out.length ∧
            out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            _root_.Link.Calls.linkSizedDown hd.requested (Machines.Calls.pad hd.least.val out'.val).length ∧
            BareIpRel c s' (l ++ es) (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (Machines.Calls.pad hd.least.val out'.val))]) ∧
            (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
            Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
              ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
        ∀ (now : U64) (f : fictionet_interface_datagrams.SendRefusal), ∃ es,
          BareIpRel c s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never f)]) ∧
          (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
          Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
            ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) ∧
      (o = .Later → ∀ (now : U64) s', linkLayer.want s now rq = ok s' →
        ((∃ s₀, linkLayer.prepare s₀ now = ok (none, s)) ∨ linkLayer.header s' rq = ok .Later) →
        Machines.Calls.Busy linkTakes s' now ∧ ∀ s'', linkLayer.prepare s' now = ok (none, s'') →
          ∃ w, linkLayer.wake s'' = ok w ∧ w.val ≠ U64.max) ∧
      (∀ f, o = .Never f → ∀ now : U64, ∃ es,
        BareIpRel c s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
        (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
        Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
          ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now)) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  have hhdr_unfold : linkLayer.header s rq =
      (if rq.bytes > 1500#u32 then ok (.Never .TooLarge)
       else ok (.Now { len := 0#usize, requested := (), least := 0#usize })) := by
    change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s rq = _
    unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header
    cases hnh : rq.next_hop <;> simp [MTU, inv.s_mtu, inv.medium]
  by_cases hbig : rq.bytes > 1500#u32
  · rw [ite_eq_left hbig] at hhdr_unfold
    refine ⟨.Never .TooLarge, hhdr_unfold, (fun _ hc => by cases hc), (fun hc => by cases hc), ?_⟩
    intro f hf now; cases hf
    have href : _root_.Link.Calls.SendRefusable c.station.timeout q (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge := by
      left; refine ⟨rfl, ?_⟩
      cases hnh : rq.next_hop with
      | V4 b => left; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by simpa [_root_.Link.Eth.maxClientData] using hbig⟩
      | V6 b => right; exact ⟨by simp [_root_.Link.Calls.linkAddressOf, b.property], by rw [inv.vars_mtu]; exact hbig⟩
    let ev := _root_.Link.Calls.Ev.sendRefused (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val .tooLarge
    have hst : _root_.Link.Calls.Step c q ev q := ⟨href, rfl⟩
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
    have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
      (xs := [.above (.request rq), .up (.never .TooLarge)])
      (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkSendRefusalOf])
      (by simp [Machines.Calls.downs, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
      fun e he => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
      bare_onTime hrun' inv _ _⟩
  · rw [ite_eq_right hbig] at hhdr_unfold
    have hle1500 : rq.bytes.val ≤ 1500 := by have : ¬ (1500 < rq.bytes.val) := hbig; omega
    refine ⟨.Now { len := 0#usize, requested := (), least := 0#usize }, hhdr_unfold, ?_, (fun hc => by cases hc), (fun _ hc => by cases hc)⟩
    intro hd hhd; cases hhd
    refine ⟨by simp [_root_.Link.Calls.linkMaxFrame], by simp [_root_.Link.Calls.linkMaxFrame], ?_, ?_⟩
    · intro now out _ hsz
      have hlen_out : out.val.length = rq.bytes.val := by
        simpa [_root_.Link.Calls.linkSized, Slice.length] using hsz
      have hwrap : linkLayer.wrap s now rq out = ok (s, out) := by
        change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now rq out = _
        unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap
        have hm := inv.medium
        have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
        simp [hm, hs_ip]
      let f : _root_.StackBoundary.Frame :=
        ⟨_root_.Link.Calls.linkAddressOf rq.next_hop, out.val.map _root_.Link.ofWire, rq.tos.val⟩
      have hst : _root_.Link.Calls.Step c q (.bareIpOut f) q := by
        refine ⟨inv.bareIp_true, rfl, ?_⟩
        cases hnh : rq.next_hop with
        | V4 b => left; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], by simp [f, _root_.Link.Eth.maxClientData, hlen_out]; omega⟩
        | V6 b => right; exact ⟨by simp [f, _root_.Link.Calls.linkAddressOf, hnh, b.property], by simp [f, inv.vars_mtu, hlen_out]; omega⟩
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
      have hpad0 : Machines.Calls.pad 0 out.val = out.val := by simp [Machines.Calls.pad]
      have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
        (xs := [.above (.unit rq (out.val.drop 0)), .down (.unit () (Machines.Calls.pad 0 out.val))])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, f, hpad0])
      exact ⟨s, out, [.bareIpOut f], hwrap, rfl, rfl,
        by simp [_root_.Link.Calls.linkSizedDown, _root_.Link.Calls.linkMaxFrame, hpad0, hlen_out]; omega,
        ⟨q, hrun', hkept', inv⟩,
        fun e he => by simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun' inv _ _⟩
    · intro now f
      let ev := _root_.Link.Calls.Ev.deviceRefusedSend (_root_.Link.Calls.linkAddressOf rq.next_hop) rq.bytes.val (_root_.Link.Calls.linkSendRefusalOf f)
      have hst : _root_.Link.Calls.Step c q ev q := rfl
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hst)
      have hkept' := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hst) hkept
        (xs := [.above (.request rq), .down (.request ()), .unsent f, .up (.never f)])
        (by simp [Machines.Calls.tookBelow, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.tookAbove, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      exact ⟨[ev], ⟨q, hrun', hkept', inv⟩,
        fun e he => by simp at he; subst he; simp [ev, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
        bare_onTime hrun' inv _ _⟩

/-! ## Section 5: `call` on bare IP -/

private theorem bare_address4_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q)
    (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q', Link.address4 Mem s rq = ok s' ∧
      _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q' ∧
      BareIpInv c s' q' := by
  cases rq with
  | Install addr =>
    have hours : ∃ b, Link.ours Mem s addr = ok b ∧ (b = true ↔ addr ∈ s.addresses.val.take s.addresses_len.val) := by
      have hloop : ∀ (k : Nat) (at' : Usize), at'.val ≤ s.addresses_len.val → s.addresses_len.val - at'.val = k →
          ∃ b, Link.ours_loop s.addresses_len addr s.addresses.to_slice at' = ok b ∧
            (b = true ↔ ∃ j, at'.val ≤ j ∧ j < s.addresses_len.val ∧ s.addresses.val[j]? = some addr) := by
        intro k; induction k with
        | zero =>
          intro at' hat hm
          refine ⟨false, ?_, by constructor <;> intro h; cases h; rcases h with ⟨j, h1, h2, -⟩; omega⟩
          rw [Link.ours_loop, ite_eq_right (fun h => by have : at'.val < s.addresses_len.val := h; omega)]
        | succ k ih =>
          intro at' hat hm
          have hlt : at' < s.addresses_len := show at'.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨a0, ha0, ha0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hat4))
          have ha0_get : s.addresses.val[at'.val]? = some a0 := by
            rw [List.getElem?_eq_getElem (by rw [s.addresses.property]; exact hat4)]; simp only [Array.val_to_slice] at ha0v; rw [ha0v]
          obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
          have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
          by_cases heq : a0 = addr
          · refine ⟨true, ?_, ⟨fun _ => ⟨at'.val, le_refl _, by omega, heq ▸ ha0_get⟩, fun _ => rfl⟩⟩
            rw [Link.ours_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_left heq]
          · obtain ⟨b, hb, hiff⟩ := ih at1 (by omega) (by omega)
            refine ⟨b, ?_, ?_⟩
            · rw [Link.ours_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_right heq, hat1, Std.bind_ok]; exact hb
            · constructor
              · intro hbt; obtain ⟨j, hj1, hj2, hjg⟩ := hiff.mp hbt; exact ⟨j, by omega, hj2, hjg⟩
              · rintro ⟨j, hj1, hj2, hjg⟩; apply hiff.mpr
                by_cases hja : j = at'.val
                · subst hja; rw [ha0_get, Option.some.injEq] at hjg; exact absurd hjg heq
                · exact ⟨j, by omega, hj2, hjg⟩
      unfold Link.ours
      obtain ⟨b, hb, hiff⟩ := hloop s.addresses_len.val 0#usize (Nat.zero_le _) (by simp)
      refine ⟨b, by rw [bare_addrs_ref, Std.bind_ok]; exact hb, hiff.trans ?_⟩
      constructor
      · rintro ⟨j, -, hj, hjg⟩
        have h1 : (s.addresses.val.take s.addresses_len.val)[j]? = some addr := by
          rw [List.getElem?_take_of_lt hj]; exact hjg
        exact List.mem_of_getElem? h1
      · intro hmem
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
        have hj_lt : j < s.addresses_len.val := by rw [List.length_take, s.addresses.property] at hj; omega
        have h1 := List.getElem?_eq_getElem hj
        rw [List.getElem?_take_of_lt hj_lt, hget] at h1
        exact ⟨j, Nat.zero_le _, hj_lt, h1⟩
    obtain ⟨b, hb, hb_iff⟩ := hours
    have hmem_iff : ((_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∈ q.addrs4) ↔ (b = true) := by
      rw [inv.addrs4_eq, List.mem_map, hb_iff]
      constructor
      · rintro ⟨x, hx, heq⟩; have := bare_addrs4_pair_inj heq; rwa [← this]
      · intro h; exact ⟨addr, h, rfl⟩
    unfold Link.address4; dsimp only
    rw [hb, Std.bind_ok]
    by_cases hbt : b = true
    · rw [ite_eq_left hbt]
      have hmem : (_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∈ q.addrs4 := hmem_iff.mpr hbt
      have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q := by
        simp [_root_.Link.Calls.Step, hmem]
      exact ⟨s, q, rfl, hst, inv⟩
    · have hbf : b = false := by cases b <;> simp at hbt ⊢
      rw [hbf, ite_eq_right (show ¬ (false = true) by decide)]
      have hnmem : (_root_.Link.Eth.etherTypeIPv4, bytes4 addr) ∉ q.addrs4 := fun h => hbt (hmem_iff.mp h)
      have hlen4 : Slice.len s.addresses.to_slice = 4#usize :=
        UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s.addresses.property])
      rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]; rw [hlen4]
      by_cases hlt4 : s.addresses_len < 4#usize
      · have hlt4n : s.addresses_len.val < 4 := hlt4
        rw [ite_eq_left hlt4]
        obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
          (Slice.update_spec s.addresses.to_slice s.addresses_len addr (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hlt4n))
        obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s.addresses_len) (y := 1#usize) (bare_usize_add1_bound (by omega)))
        have hl1e : l1.val = s.addresses_len.val + 1 := by simpa using hl1v
        let arr1 : Std.Array U32 4#usize := arrayMutBack s.addresses sl1
        have harr1_val : arr1.val = s.addresses.val.set s.addresses_len.val addr := by
          have hb1 : sl1.val = s.addresses.val.set s.addresses_len.val addr := by rw [hsl1v, slice_set_val, Array.val_to_slice]
          exact (arrayMutBack_val s.addresses sl1 (by rw [hb1, List.length_set, s.addresses.property])).trans hb1
        have htake1 : arr1.val.take l1.val = s.addresses.val.take s.addresses_len.val ++ [addr] := by
          rw [hl1e, harr1_val]
          apply List.ext_getElem
          · simp [List.length_take, s.addresses.property]; omega
          · intro j hj1 hj2
            have hj_le : j ≤ s.addresses_len.val := by simp [List.length_take, s.addresses.property] at hj1; omega
            by_cases hjeq : j = s.addresses_len.val
            · subst hjeq; simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, List.length_take, s.addresses.property, Nat.min_eq_left (Nat.le_of_lt hlt4n)]
            · have hjlt : j < s.addresses_len.val := by omega
              simp [List.getElem_take, List.getElem_set_ne (Ne.symm hjeq), List.getElem_append_left, List.length_take, s.addresses.property, Nat.min_eq_left (Nat.le_of_lt hlt4n), hjlt]
        let s_mid : ArrayLink := { s with addresses := arr1, addresses_len := l1 }
        let q' : _root_.Link.Calls.State := { q with addrs4 := q.addrs4 ++ [(_root_.Link.Eth.etherTypeIPv4, bytes4 addr)] }
        have inv_mid : BareIpInv c s_mid q' :=
          { inv with
            addrs4_len := by change l1.val ≤ 4; omega
            addrs4_nodup := by
              change (arr1.val.take l1.val).Nodup; rw [htake1, List.nodup_append]
              refine ⟨inv.addrs4_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
              simp at hy; subst hy; intro heq; subst heq; exact hbt (hb_iff.mpr hx)
            addrs4_eq := by
              change q.addrs4 ++ [(_root_.Link.Eth.etherTypeIPv4, bytes4 addr)] = (arr1.val.take l1.val).map _
              rw [htake1, List.map_append, inv.addrs4_eq]; rfl }
        have hna := bare_next_arp_max inv_mid
        have hs_re : { s_mid with arp_due := core.num.U64.MAX } = s_mid := by
          dsimp only [s_mid]; have ha := inv.arp_due_max; cases s; simp only at ha; subst ha; rfl
        have hlen_lt : q.addrs4.length < 4 := by
          rw [inv.addrs4_eq, List.length_map, List.length_take, s.addresses.property]; omega
        have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q' := by
          simp [_root_.Link.Calls.Step, bytes4_length, hnmem, inv.maxAddrs4_eq, show ¬ (4 ≤ q.addrs4.length) by omega, q']
        refine ⟨s_mid, q', ?_, hst, inv_mid⟩
        rw [hsl1, Std.bind_ok, hl1, Std.bind_ok]
        change (do let i ← Link.next_arp Mem s_mid; ok { s_mid with arp_due := i }) = ok s_mid
        rw [hna, Std.bind_ok, hs_re]
      · rw [ite_eq_right hlt4, bare_arrayMutBack_self]
        have hs_eq : { s with addresses := s.addresses } = s := by cases s; rfl
        rw [hs_eq]
        have hge4 : 4 ≤ q.addrs4.length := by
          have := inv.addrs4_len
          have h4 : s.addresses_len.val = 4 := by have : ¬ (s.addresses_len.val < 4) := hlt4; omega
          rw [inv.addrs4_eq, List.length_map, List.length_take, s.addresses.property, h4]; decide
        have hst : _root_.Link.Calls.Step c q (.address4 (.install (bytes4 addr))) q := by
          simp [_root_.Link.Calls.Step, hnmem, inv.maxAddrs4_eq, hge4]
        exact ⟨s, q, rfl, hst, inv⟩
  | Withdraw addr =>
    have hplace : ∃ p, Link.place4 Mem s addr = ok p ∧ p.val ≤ s.addresses_len.val ∧
        (p.val < s.addresses_len.val → s.addresses.val[p.val]? = some addr) ∧
        (p.val = s.addresses_len.val → addr ∉ s.addresses.val.take s.addresses_len.val) := by
      have hloop : ∀ (k : Nat) (at' : Usize), at'.val ≤ s.addresses_len.val → s.addresses_len.val - at'.val = k →
          (∀ j < at'.val, s.addresses.val[j]? ≠ some addr) →
          ∃ p, Link.place4_loop s.addresses_len addr s.addresses.to_slice at' = ok p ∧ p.val ≤ s.addresses_len.val ∧
            (p.val < s.addresses_len.val → s.addresses.val[p.val]? = some addr) ∧
            (p.val = s.addresses_len.val → addr ∉ s.addresses.val.take s.addresses_len.val) := by
        intro k; induction k with
        | zero =>
          intro at' hat hm hprev
          refine ⟨s.addresses_len, ?_, le_refl _, fun h => by omega, fun _ hmem => ?_⟩
          · rw [Link.place4_loop, ite_eq_right (fun h => by have : at'.val < s.addresses_len.val := h; omega)]
          · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
            have hj_lt : j < s.addresses_len.val := by rw [List.length_take, s.addresses.property] at hj; omega
            have h1 := List.getElem?_eq_getElem hj
            rw [List.getElem?_take_of_lt hj_lt, hget] at h1
            exact hprev j (by omega) h1
        | succ k ih =>
          intro at' hat hm hprev
          have hlt : at' < s.addresses_len := show at'.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨a0, ha0, ha0v⟩ := LinkStationSend.ok_of_spec
            (Slice.index_usize_spec s.addresses.to_slice at' (by simp [Slice.length, Array.val_to_slice, s.addresses.property]; exact hat4))
          have ha0_get : s.addresses.val[at'.val]? = some a0 := by
            rw [List.getElem?_eq_getElem (by rw [s.addresses.property]; exact hat4)]; simp only [Array.val_to_slice] at ha0v; rw [ha0v]
          obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
          have hat1e : at1.val = at'.val + 1 := by simpa using hat1v
          by_cases heq : a0 = addr
          · refine ⟨at', ?_, by omega, fun _ => heq ▸ ha0_get, fun h => by omega⟩
            rw [Link.place4_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_left heq]
          · obtain ⟨p, hp, hp1, hp2, hp3⟩ := ih at1 (by omega) (by omega) (fun j hj => by
              by_cases hja : j = at'.val
              · subst hja; rw [ha0_get]; intro h; exact heq (Option.some.inj h)
              · exact hprev j (by omega))
            refine ⟨p, ?_, hp1, hp2, hp3⟩
            rw [Link.place4_loop, ite_eq_left hlt, ha0, Std.bind_ok, ite_eq_right heq, hat1, Std.bind_ok]; exact hp
      unfold Link.place4
      obtain ⟨p, hp, hp1, hp2, hp3⟩ := hloop s.addresses_len.val 0#usize (Nat.zero_le _) (by simp)
        (fun j hj => by change j < 0 at hj; omega)
      exact ⟨p, by rw [bare_addrs_ref, Std.bind_ok]; exact hp, hp1, hp2, hp3⟩
    unfold Link.address4 Link.withdraw4; dsimp only
    obtain ⟨p, hp, hple, hplt, hpeq⟩ := hplace
    rw [hp, Std.bind_ok]
    by_cases heq : p = s.addresses_len
    · rw [ite_eq_left heq]
      have hnmem : addr ∉ s.addresses.val.take s.addresses_len.val := hpeq (by rw [heq])
      have hflt : q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = q.addrs4 := by
        rw [List.filter_eq_self]; intro x hx; rw [inv.addrs4_eq, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx; simp [bne_iff_ne]; intro heq'; exact hnmem (bytes4_inj heq' ▸ hy)
      have hst : _root_.Link.Calls.Step c q (.address4 (.withdraw (bytes4 addr))) q := by
        simp [_root_.Link.Calls.Step, hflt]
      exact ⟨s, q, rfl, hst, inv⟩
    · rw [ite_eq_right heq]
      have hplt_v : p.val < s.addresses_len.val := by have : p.val ≠ s.addresses_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      have hget_p := hplt hplt_v
      have hshift : ∀ (k : Nat) (sl : Slice U32) (at' : Usize),
          sl.val.length = 4 → at'.val < s.addresses_len.val → s.addresses_len.val - 1 - at'.val = k →
          ∃ sl', Link.withdraw4_loop s.addresses_len at' sl = ok sl' ∧
            sl'.val.length = 4 ∧
            sl'.val.take (s.addresses_len.val - 1) =
              sl.val.take at'.val ++ (sl.val.drop (at'.val + 1)).take (s.addresses_len.val - 1 - at'.val) := by
        intro k; induction k with
        | zero =>
          intro sl at' hsl hat hm
          have hge : ¬ (at'.val + 1 < s.addresses_len.val) := by omega
          obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by have := inv.addrs4_len; omega)))
          have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
          have h1 : at'.val = s.addresses_len.val - 1 := by omega
          refine ⟨sl, ?_, hsl, by rw [h1, Nat.sub_self]; simp⟩
          rw [Link.withdraw4_loop, ha1, Std.bind_ok, ite_eq_right (fun h => hge (by have : a1.val < s.addresses_len.val := h; omega))]
        | succ k ih =>
          intro sl at' hsl hat hm
          obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by have := inv.addrs4_len; omega)))
          have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
          have hlt1 : a1 < s.addresses_len := show a1.val < s.addresses_len.val by omega
          have hat4 : at'.val < 4 := by have := inv.addrs4_len; omega
          have ha14 : a1.val < 4 := by have := inv.addrs4_len; omega
          obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec sl a1 (by simp [Slice.length, hsl]; exact ha14))
          obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec sl at' v (by simp [Slice.length, hsl]; exact hat4))
          have hsl1_val : sl1.val = sl.val.set at'.val (sl.val[at'.val + 1]'(by omega)) := by
            rw [hsl1v, slice_set_val, hvv]; congr 1; simp [ha1e]
          obtain ⟨sl', hsl', hsl'_len, hsl'_take⟩ := ih sl1 a1 (by rw [hsl1_val, List.length_set, hsl]) (by omega) (by omega)
          refine ⟨sl', ?_, hsl'_len, ?_⟩
          · rw [Link.withdraw4_loop, ha1, Std.bind_ok, ite_eq_left hlt1, hv, Std.bind_ok, hsl1, Std.bind_ok]
            exact hsl'
          · rw [hsl'_take, hsl1_val, ha1e]
            apply List.ext_getElem
            · simp [List.length_take, List.length_drop, hsl]; have := inv.addrs4_len; omega
            · intro j hj1 hj2
              have hlen_l : ((sl.val.set at'.val (sl.val[at'.val + 1]'(by omega))).take (at'.val + 1)).length = at'.val + 1 := by
                rw [List.length_take, List.length_set, hsl]; omega
              by_cases hjlt : j < at'.val
              · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [List.length_take, hsl]; omega)]
                simp [List.getElem_take, List.getElem_set_ne (Ne.symm (Nat.ne_of_lt hjlt))]
              · by_cases hjeq : j = at'.val
                · subst hjeq
                  rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp [List.length_take, hsl])]
                  simp [List.getElem_take, List.getElem_set_self, List.length_take, hsl, Nat.min_eq_left (Nat.le_of_lt hat4)]
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [List.length_take, hsl]; omega)]
                  simp [List.getElem_take, List.getElem_drop, List.length_take, List.length_set, hsl,
                    Nat.min_eq_left (Nat.le_of_lt hat4), Nat.min_eq_left (show at'.val + 1 ≤ 4 by omega)]
                  rw [List.getElem_set_ne (by omega)]
                  congr 1; omega
      obtain ⟨sl', hsl', hsl'_len, hsl'_take⟩ := hshift (s.addresses_len.val - 1 - p.val) s.addresses.to_slice p
        (by simp [Array.val_to_slice, s.addresses.property]) hplt_v rfl
      obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.addresses_len) (y := 1#usize) (by scalar_tac))
      have hl1e : l1.val = s.addresses_len.val - 1 := by have : (1#usize).val = 1 := rfl; omega
      obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec sl' l1 0#u32 (by simp [Slice.length, hsl'_len]; have := inv.addrs4_len; omega))
      let arr2 : Std.Array U32 4#usize := arrayMutBack s.addresses sl2
      have harr2_val : arr2.val = sl'.val.set l1.val 0#u32 := by
        have hb : sl2.val = sl'.val.set l1.val 0#u32 := by rw [hsl2v, slice_set_val]
        exact (arrayMutBack_val s.addresses sl2 (by rw [hb, List.length_set, hsl'_len]; rfl)).trans hb
      have hs4 : s.addresses.val.length = 4 := s.addresses.property
      have htake2 : arr2.val.take l1.val = (s.addresses.val.take s.addresses_len.val).filter (· != addr) := by
        have htake_sl' : arr2.val.take l1.val = sl'.val.take (s.addresses_len.val - 1) := by
          rw [harr2_val, hl1e]
          apply List.ext_getElem (by simp [List.length_take, hsl'_len])
          intro j hj1 hj2
          have hj_lt : j < s.addresses_len.val - 1 := by
            simp [List.length_take, hsl'_len] at hj1; omega
          simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hj_lt)]
        rw [htake_sl', hsl'_take]
        have hsplit : s.addresses.val.take s.addresses_len.val =
            s.addresses.val.take p.val ++ addr :: (s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val) := by
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop, hs4]; have := inv.addrs4_len; omega
          · intro j hj1 hj2
            have hp_len : (s.addresses.val.take p.val).length = p.val := by
              rw [List.length_take, hs4]; have := inv.addrs4_len; omega
            by_cases hjlt : j < p.val
            · rw [List.getElem_append_left (by omega)]; simp [List.getElem_take]
            · by_cases hjeq : j = p.val
              · subst hjeq; rw [List.getElem_append_right (by omega)]; simp [hp_len, List.getElem_take]
                have h1 := List.getElem?_eq_getElem (show p.val < s.addresses.val.length by rw [hs4]; have := inv.addrs4_len; omega)
                rw [hget_p] at h1; exact (Option.some.inj h1).symm
              · rw [List.getElem_append_right (by omega)]
                have hdiff_pos : 0 < j - (s.addresses.val.take p.val).length := by omega
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdiff_pos)
                simp only [hm, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
                congr 1; omega
        have hnd := inv.addrs4_nodup
        rw [hsplit, List.nodup_append, List.nodup_cons] at hnd
        rw [hsplit, List.filter_append, List.filter_cons, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hf1 : (s.addresses.val.take p.val).filter (· != addr) = s.addresses.val.take p.val := by
          rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
          intro heq'; have heq'' : x = addr := UScalar.eq_of_val_eq heq'; subst heq''
          exact hnd.2.2 _ hx _ (List.mem_cons_self ..) rfl
        have hf2 : ((s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val)).filter (· != addr) =
            (s.addresses.val.drop (p.val + 1)).take (s.addresses_len.val - 1 - p.val) := by
          rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
          intro heq'; have heq'' : x = addr := UScalar.eq_of_val_eq heq'; subst heq''
          exact hnd.2.1.1 hx
        simp [Array.val_to_slice, hf1, hf2]
      let s_mid : ArrayLink := { s with addresses := arr2, addresses_len := l1 }
      let q' : _root_.Link.Calls.State :=
        { q with addrs4 := q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) }
      have inv_mid : BareIpInv c s_mid q' :=
        { inv with
          addrs4_len := by change l1.val ≤ 4; have := inv.addrs4_len; omega
          addrs4_nodup := by change (arr2.val.take l1.val).Nodup; rw [htake2]; exact inv.addrs4_nodup.filter _
          addrs4_eq := by
            change q.addrs4.filter (· != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = (arr2.val.take l1.val).map _
            rw [htake2, inv.addrs4_eq, List.filter_map]
            congr 1; apply List.filter_congr; intro x _
            show ((_root_.Link.Eth.etherTypeIPv4, bytes4 x) != (_root_.Link.Eth.etherTypeIPv4, bytes4 addr)) = (x != addr)
            by_cases hx : x = addr
            · subst hx; simp
            · have hne : bytes4 x ≠ bytes4 addr := fun h => hx (bytes4_inj h)
              simp [bne, hx, hne] }
      have hna := bare_next_arp_max inv_mid
      have hs_re : { s_mid with arp_due := core.num.U64.MAX } = s_mid := by
        dsimp only [s_mid]; have ha := inv.arp_due_max; cases s; simp only at ha; subst ha; rfl
      refine ⟨s_mid, q', ?_, rfl, inv_mid⟩
      rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]
      rw [hsl', Std.bind_ok, hl1, Std.bind_ok, hsl2, Std.bind_ok]
      change (do let i ← Link.next_arp Mem s_mid; ok { s_mid with arp_due := i }) = ok s_mid
      rw [hna, Std.bind_ok, hs_re]

private theorem bare_drop_owed_na_noop {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (addr : U128) :
    discovery.Link.drop_owed_na Mem s addr = ok s := by
  unfold discovery.Link.drop_owed_na
  have hlen8 : Slice.len s.owed.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s.owed.property])
  rw [bare_owed_ref, Std.bind_ok]; dsimp only; rw [hlen8]
  rw [discovery.Link.drop_owed_na_loop, inv.owed_len_zero, ite_eq_right (show ¬ (0#usize < 0#usize) by decide), Std.bind_ok]
  have hs_mk : ({
    medium := s.medium, address := s.address, addresses := s.addresses, addresses_len := s.addresses_len,
    neighbours := s.neighbours, keep_ms := s.keep_ms, nd := s.nd, owed := s.owed, owed_start := s.owed_start,
    owed_len := 0#usize, owed_up := s.owed_up, owed_up_start := s.owed_up_start, owed_up_len := s.owed_up_len,
    now := s.now, due := s.due, unheld_since := s.unheld_since, arp_due := s.arp_due } : ArrayLink) = s := by
    have h0 := inv.owed_len_zero; cases s; simp only at h0; subst h0; rfl
  exact congrArg ok hs_mk

private theorem bare_withdraw_own_loop_spec (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      at'.val < own_len.val → own_len.val - 1 - at'.val = k →
      ∃ arr', discovery.Link.withdraw_own_loop Mem arr own_len at' = ok arr' ∧
        arr'.val.take (own_len.val - 1) =
          arr.val.take at'.val ++ (arr.val.drop (at'.val + 1)).take (own_len.val - 1 - at'.val) := by
  intro k; induction k with
  | zero =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have h1 : at'.val = own_len.val - 1 := by omega
    refine ⟨arr, ?_, by rw [h1, Nat.sub_self]; simp⟩
    rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok, ite_eq_right (fun h => by have : a1.val < own_len.val := h; omega)]
  | succ k ih =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have hlt1 : a1 < own_len := show a1.val < own_len.val by omega
    have hat4 : at'.val < 4 := by omega
    have ha14 : a1.val < 4 := by omega
    have harr4 : arr.val.length = 4 := arr.property
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec arr.to_slice a1 (by simp [Slice.length, Array.val_to_slice, harr4]; exact ha14))
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec arr.to_slice at' v (by simp [Slice.length, Array.val_to_slice, harr4]; exact hat4))
    let arr1 : Std.Array nd.Own 4#usize := arrayMutBack arr sl1
    have harr1_val : arr1.val = arr.val.set at'.val (arr.val[at'.val + 1]'(by omega)) := by
      have hb : sl1.val = arr.val.set at'.val v := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      have hve : v = arr.val[at'.val + 1]'(by omega) := by
        simp only [Array.val_to_slice] at hvv; rw [hvv]; congr 1
      rw [hve] at hb
      exact (arrayMutBack_val arr sl1 (by rw [hb, List.length_set, harr4]; rfl)).trans hb
    obtain ⟨arr', harr', harr'_take⟩ := ih arr1 a1 (by omega) (by omega)
    refine ⟨arr', ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok, ite_eq_left hlt1,
        bare_own_ref, Std.bind_ok, hv, Std.bind_ok, bare_own_mut, Std.bind_ok]
      simp only [uncurry_apply_pair]
      rw [hsl1, Std.bind_ok]
      exact harr'
    · rw [harr'_take, harr1_val, ha1e]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, harr4]; omega
      · intro j hj1 hj2
        have hlen_l : ((arr.val.set at'.val (arr.val[at'.val + 1]'(by omega))).take (at'.val + 1)).length = at'.val + 1 := by
          rw [List.length_take, List.length_set, harr4]; omega
        by_cases hjlt : j < at'.val
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [List.length_take, harr4]; omega)]
          simp [List.getElem_take, List.getElem_set_ne (Ne.symm (Nat.ne_of_lt hjlt))]
        · by_cases hjeq : j = at'.val
          · subst hjeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp [List.length_take, harr4])]
            simp [List.getElem_take, List.getElem_set_self, List.length_take, harr4, Nat.min_eq_left (Nat.le_of_lt hat4)]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [List.length_take, harr4]; omega)]
            simp [List.getElem_take, List.getElem_drop, List.length_take, List.length_set, harr4,
              Nat.min_eq_left (Nat.le_of_lt hat4), Nat.min_eq_left (show at'.val + 1 ≤ 4 by omega)]
            rw [List.getElem_set_ne (by omega)]
            congr 1; omega

private theorem bare_own_filter_map (xs : List nd.Own) (addr : U128) :
    (xs.map fun o => (⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)).filter
      (fun o => o.address != ip6Of addr) =
    (xs.filter (fun o => o.address != addr)).map
      fun o => ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hx : x.address = addr
    · subst hx; simp [ih]
    · have hne : ip6Of x.address ≠ ip6Of addr := fun h => hx (ip6Of_inj h)
      simp [bne_iff_ne, hx, hne, ih]

private theorem bare_withdraw_own_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (addr : U128) :
    ∃ s', discovery.Link.withdraw_own Mem s addr = ok s' ∧
      s' = { s with nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }, due := core.num.U64.MAX } ∧
      s'.nd.own_len.val ≤ s.nd.own_len.val ∧
      s'.nd.own.val.take s'.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) ∧
      BareIpInv c s' { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } := by
  obtain ⟨pl, hpl, hple, hprev_ne, hplt⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
  unfold discovery.Link.withdraw_own
  rw [hpl, Std.bind_ok]
  by_cases heq : pl = s.nd.own_len
  · rw [ite_eq_left heq]
    have hnmem : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ addr := by
      intro o ho; obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, s.nd.own.property] at hj; omega
      have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
      intro ha; exact hprev_ne j (by rw [heq]; exact hj_lt) (by simp [h1, ha])
    have hflt_s : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne, hnmem o ho]
    have hflt_q : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
      rw [List.filter_eq_self]; intro o ho; rw [inv.own_eq, List.mem_map] at ho
      obtain ⟨x, hx, rfl⟩ := ho; simp [bne_iff_ne]; intro heq'; exact hnmem x hx (ip6Of_inj heq')
    have hs_due : { s with nd := { s.nd with own := s.nd.own, own_len := s.nd.own_len, generation := s.nd.generation }, due := core.num.U64.MAX } = s := by
      have hd := inv.due_max; cases s with | mk _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ => cases nd0; simp only at hd; subst hd; rfl
    exact ⟨s, rfl, hs_due.symm, le_refl _, hflt_s.symm, by
      have hqe : { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } = q := by
        rw [hflt_q]
      rw [hqe]; exact inv⟩
  · rw [ite_eq_right heq]
    have hplt_v : pl.val < s.nd.own_len.val := by have : pl.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
    obtain ⟨op, hop_get, hop_addr⟩ := hplt hplt_v
    obtain ⟨arr', harr', harr'_take⟩ :=
      bare_withdraw_own_loop_spec s.nd.own_len inv.own_len_le (s.nd.own_len.val - 1 - pl.val) s.nd.own pl hplt_v rfl
    obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by scalar_tac))
    have hl1e : l1.val = s.nd.own_len.val - 1 := by have : (1#usize).val = 1 := rfl; omega
    have harr'4 : arr'.val.length = 4 := arr'.property
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec (Slice.update_spec arr'.to_slice l1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, harr'4]; have := inv.own_len_le; omega))
    let arr2 : Std.Array nd.Own 4#usize := arrayMutBack arr' sl2
    have harr2_val : arr2.val = arr'.val.set l1.val nd.NO_OWN := by
      have hb : sl2.val = arr'.val.set l1.val nd.NO_OWN := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val arr' sl2 (by rw [hb, List.length_set, harr'4]; rfl)).trans hb
    have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have htake2 : arr2.val.take l1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) := by
      have htake_a : arr2.val.take l1.val = arr'.val.take (s.nd.own_len.val - 1) := by
        rw [harr2_val, hl1e]
        apply List.ext_getElem (by simp [List.length_take, harr'4])
        intro j hj1 hj2
        have hj_lt : j < s.nd.own_len.val - 1 := by simp [List.length_take, harr'4] at hj1; omega
        simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hj_lt)]
      rw [htake_a, harr'_take]
      have hsplit : s.nd.own.val.take s.nd.own_len.val =
          s.nd.own.val.take pl.val ++ op :: (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hsown4]; have := inv.own_len_le; omega
        · intro j hj1 hj2
          have hp_len : (s.nd.own.val.take pl.val).length = pl.val := by
            rw [List.length_take, hsown4]; have := inv.own_len_le; omega
          by_cases hjlt : j < pl.val
          · rw [List.getElem_append_left (by omega)]; simp [List.getElem_take]
          · by_cases hjeq : j = pl.val
            · subst hjeq; rw [List.getElem_append_right (by omega)]; simp [hp_len, List.getElem_take]
              have h1 := List.getElem?_eq_getElem (show pl.val < s.nd.own.val.length by rw [hsown4]; have := inv.own_len_le; omega)
              rw [hop_get] at h1; exact (Option.some.inj h1).symm
            · rw [List.getElem_append_right (by omega)]
              have hjgt : pl.val < j := by omega
              have hdiff_pos : 0 < j - (s.nd.own.val.take pl.val).length := by omega
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdiff_pos)
              simp only [hm, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
              congr 1; omega
      have hnd := inv.own_nodup
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      rw [hsplit, List.filter_append, List.filter_cons, hop_addr, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf1 : (s.nd.own.val.take pl.val).filter (fun o => o.address != addr) = s.nd.own.val.take pl.val := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) (heq''.trans hop_addr.symm)
      have hf2 : ((s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val)).filter (fun o => o.address != addr) =
          (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.1.1 (by rw [hop_addr, ← heq'']; exact List.mem_map_of_mem hx)
      rw [hf1, hf2]
    let s_mid : ArrayLink :=
      { s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }, due := core.num.U64.MAX }
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } }
    have hmap_flt : (arr2.val.take l1.val).map (·.address) =
        ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).filter (· != addr) := by
      rw [htake2, List.filter_map]; rfl
    have inv_mid : BareIpInv c s_mid q' :=
      { inv with
        due_max := rfl
        own_len_le := by change l1.val ≤ 4; have := inv.own_len_le; omega
        own_nodup := by
          change ((arr2.val.take l1.val).map (·.address)).Nodup
          rw [hmap_flt]; exact inv.own_nodup.filter _
        own_assigned := by
          intro i hi o ho
          have hmem : o ∈ arr2.val.take l1.val := by
            have h1 : (arr2.val.take l1.val)[i]? = some o := by rw [List.getElem?_take_of_lt hi]; exact ho
            exact List.mem_of_getElem? h1
          rw [htake2] at hmem
          have hmem0 := (List.mem_filter.mp hmem).1
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem0
          have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, hsown4] at hj; omega
          have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
          exact inv.own_assigned j hj_lt o h1
        own_eq := by
          change q.nd.own.filter (fun o => o.address != ip6Of addr) = (arr2.val.take l1.val).map _
          rw [htake2, inv.own_eq]
          exact bare_own_filter_map _ addr }
    have hnd_max := bare_next_due_max inv_mid
    refine ⟨s_mid, ?_, rfl, by change l1.val ≤ s.nd.own_len.val; omega, htake2, inv_mid⟩
    rw [harr', Std.bind_ok, hl1, Std.bind_ok, bare_own_mut, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hsl2, Std.bind_ok, lift, Std.bind_ok]
    have hs_mid_eq : ({ s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } } : ArrayLink) = s_mid := by
      have hd := inv.due_max; dsimp only [s_mid]; cases s; simp only at hd; subst hd; rfl
    rw [hs_mid_eq, hnd_max, Std.bind_ok]

private theorem bare_request_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reps q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest rq) own' reps) q' ∧
      BareIpInv c s' q' := by
  have hmiss : _root_.Link.Calls.missedAt c q.nd s.now.val false := by
    simp [_root_.Link.Calls.missedAt, inv.nd_not_missed, bare_not_overdue inv s.now.val]
  have hqat : q.at s.now.val = q := state_at_self q s.now.val inv.clock_eq
  cases rq with
  | Withdraw addr =>
    unfold discovery.Link.request discovery.Link.withdraw; dsimp only
    rw [bare_drop_owed_na_noop inv addr, Std.bind_ok]
    obtain ⟨s', hw, -, -, -, inv'⟩ := bare_withdraw_own_spec inv addr
    rw [hw]
    let own' := q.nd.own.filter (fun o => o.address != ip6Of addr)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with own := own' } }
    have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (readAddressRequest (.Withdraw addr)) own' [] := by
      left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, rfl, rfl⟩
    have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Withdraw addr)) own' []) q' := by
      refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, trivial, ?_⟩⟩
      simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa]
    exact ⟨s', own', [], q', rfl, hst, inv'⟩
  | Install addr anyc pref val =>
    unfold discovery.Link.request; dsimp only
    by_cases hlife : pref.isSome ∨ val.isSome
    · have hcond : (core.option.Option.is_some pref || core.option.Option.is_some val) = true := by
        rcases hlife with h | h <;> cases pref <;> cases val <;> simp at h ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc pref val)) q.nd.own []) q := by
        refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inl ⟨inv.supportsLifetimes_eq, ?_⟩), rfl, rfl, ?_⟩⟩
        · rcases hlife with h | h <;> [exact Or.inl (by cases pref <;> simp at h ⊢); exact Or.inr (by cases val <;> simp at h ⊢)]
        · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
      exact ⟨s, q.nd.own, [], q, rfl, hst, inv⟩
    · have hnp : pref = none := by cases pref with | none => rfl | some _ => exfalso; exact hlife (Or.inl rfl)
      have hnv : val = none := by cases val with | none => rfl | some _ => exfalso; exact hlife (Or.inr rfl)
      subst hnp hnv
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold discovery.Link.install
      obtain ⟨hmcast_eq, -⟩ := LinkLayerNdCore.is_multicast_spec addr
      rw [hmcast_eq, Std.bind_ok]
      by_cases hbad : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
      · have hb_t : ((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true := by
          rcases hbad with rfl | rfl | hm'
          · simp
          · simp
          · simp only [hm', decide_true, Bool.or_true]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb_t)]
        have hnvalid : ¬ ∃ a : _root_.Link.Nd.Ip6, a.toList = bytes16 addr ∧
            _root_.Link.Nd.isUnspecified a = false ∧ _root_.Link.Nd.isLoopback a = false ∧ _root_.Link.Nd.isMulticast a = false := by
          rintro ⟨a, ha, hu, hl, hm⟩
          have ha_eq : a = ip6Of addr := Vector.ext fun i hi => by
            have := congrArg (fun l => l[i]?) (ha.trans (LinkLayerState.ip6Of_toList addr).symm)
            simpa [Vector.getElem?_toList, hi] using this
          subst ha_eq
          rcases hbad with rfl | rfl | hm'
          · rw [(LinkLayerNdCore.isUnspecified_ip6Of_iff 0#u128).mpr rfl] at hu; cases hu
          · rw [(LinkLayerNdCore.isLoopback_ip6Of_iff 1#u128).mpr rfl] at hl; cases hl
          · have := (LinkLayerNdCore.isMulticast_ip6Of_iff addr).mpr hm'; rw [this] at hm; cases hm
        have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
          refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inl hnvalid, rfl, rfl, ?_⟩⟩
          rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
        exact ⟨s, q.nd.own, [], q, rfl, hst, inv⟩
      · have hnz : addr ≠ 0#u128 := fun h => hbad (Or.inl h)
        have hne1 : addr ≠ 1#u128 := fun h => hbad (Or.inr (Or.inl h))
        have hnm : addr.val / 2 ^ 120 ≠ 0xff := fun h => hbad (Or.inr (Or.inr h))
        have hb_f : ¬ (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true) := by
          rw [decide_eq_false hnz, decide_eq_false hne1, decide_eq_false hnm]; decide
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb_f)]
        obtain ⟨prev, hprev, -, -, -⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
        rw [hprev, Std.bind_ok]
        have hdrop_any : ∀ b : Bool, (if b = true then ok s else discovery.Link.drop_owed_na Mem s addr) = ok s := by
          intro b; cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact bare_drop_owed_na_noop inv addr
          · rfl
        simp only [hdrop_any, Std.bind_ok]
        have hbind_const : ∀ {α β : Type} (r : Result α) (y : Result β), (∃ a, r = ok a) → (do let _ ← r; y) = y := by
          rintro _ _ r y ⟨a, rfl⟩; rw [Std.bind_ok]
        rw [hbind_const _ _ (by
          by_cases hlt : prev < s.nd.own_len
          · rw [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok]
            obtain ⟨old, hold, -⟩ := LinkStationSend.ok_of_spec
              (Slice.index_usize_spec s.nd.own.to_slice prev (by
                have hlt_v : prev.val < s.nd.own_len.val := hlt
                have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
                simp [Slice.length, Array.val_to_slice, hsown4]; have := inv.own_len_le; omega))
            rw [hold, Std.bind_ok]; cases old.state <;> simp only [Std.bind_ok] <;> exact ⟨_, rfl⟩
          · rw [ite_eq_right hlt]; exact ⟨false, rfl⟩)]
        obtain ⟨s1, hw1, hs1_eq, hs1_len_le, hs1_take, inv1⟩ := bare_withdraw_own_spec inv addr
        rw [hw1, Std.bind_ok]
        have hcap4 : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
          unfold nd.Nd.own_capacity; rw [bare_own_ref, Std.bind_ok]
          congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s1.nd.own.property])
        rw [hcap4, Std.bind_ok]
        have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
        have hs1own4 : s1.nd.own.val.length = 4 := s1.nd.own.property
        by_cases hfull : s1.nd.own_len = 4#usize
        · rw [ite_eq_left hfull]
          have hs_len4 : s.nd.own_len.val = 4 := by
            have := inv.own_len_le
            have h1 : s1.nd.own_len.val = 4 := by rw [hfull]; rfl
            omega
          have hnot_in : ¬ (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true := by
            intro hany; rw [inv.own_eq, List.any_map, List.any_eq_true] at hany
            obtain ⟨x, hx, hxp⟩ := hany
            have hxp' : (ip6Of x.address).toList = bytes16 addr := by simpa [Function.comp_def] using hxp
            rw [LinkLayerState.ip6Of_toList] at hxp'
            have hxa : x.address = addr := bytes16_inj hxp'
            have hlt_len : (s1.nd.own.val.take s1.nd.own_len.val).length < (s.nd.own.val.take s.nd.own_len.val).length := by
              rw [hs1_take]; exact List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hxa]⟩
            simp [List.length_take, hs1own4, hsown4, hfull, hs_len4] at hlt_len
          have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
            refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inr ⟨?_, ?_, ?_⟩), rfl, rfl, ?_⟩⟩
            · simp [inv.maxAddrs6_eq, inv.dups_nil, inv.own_eq, List.length_take, hsown4, hs_len4]
            · cases h : (q.nd.own.any fun o => o.address.toList == bytes16 addr) <;> [rfl; exact absurd h hnot_in]
            · simp [inv.dups_nil]
            · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
          have hs1_inv : BareIpInv c s1 q := by
            have hfq : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
              rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne]; intro heq
              apply hnot_in; rw [List.any_eq_true]; exact ⟨o, ho, by simp [heq, LinkLayerState.ip6Of_toList]⟩
            simpa [hfq] using inv1
          exact ⟨s1, q.nd.own, [], q, rfl, hst, hs1_inv⟩
        · rw [ite_eq_right hfull]
          have hs1_lt4 : s1.nd.own_len.val < 4 := by have := inv1.own_len_le; have : s1.nd.own_len.val ≠ 4 := fun e => hfull (UScalar.eq_of_val_eq e); omega
          have hm1 : s1.medium = .Ip := inv1.medium
          have hen1 : s1.nd.enabled = .No := inv1.enabled_no
          have hs1_re : ({
              medium := .Ip, address := s1.address, addresses := s1.addresses, addresses_len := s1.addresses_len,
              neighbours := s1.neighbours, keep_ms := s1.keep_ms,
              nd := {
                own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
                base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
                retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
                link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
                loopback := s1.nd.loopback, solicitations := s1.nd.solicitations,
                solicit_at := s1.nd.solicit_at, seed := s1.nd.seed, generation := s1.nd.generation,
                dests := s1.nd.dests, enabled := .No, enabled_at := s1.nd.enabled_at,
                rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
                dest_next := s1.nd.dest_next },
              owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
              owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
              now := s1.now, due := s1.due, unheld_since := s1.unheld_since, arp_due := s1.arp_due } : ArrayLink) = s1 := by
            cases s1 with | mk m _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ =>
              cases nd0; simp only at hm1 hen1; subst hm1 hen1; rfl
          simp only [hm1, hen1, Std.bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs1_re]
          have hnew_own : discovery.Link.new_own Mem s1 s.now addr anyc =
              ok ({ nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }, s1) := by
            unfold discovery.Link.new_own
            obtain ⟨b_nd, hb_nd⟩ : ∃ b, nd.needs_dad s1.nd.dad_transmits anyc = ok b := by
              unfold nd.needs_dad; exact ⟨_, rfl⟩
            have hs1_m : { s1 with medium := .Ip } = s1 := by cases s1; simp only at hm1; subst hm1; rfl
            simp [hm1, hb_nd, hs1_m]
          rw [hnew_own, Std.bind_ok]
          simp only [uncurry_apply_pair, Std.bind_ok]
          let newOwn : nd.Own := { nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }
          obtain ⟨⟨_, ho_back⟩, ho_mut, -, ho_back_val⟩ := LinkStationSend.ok_of_spec
            (Slice.index_mut_usize_spec s1.nd.own.to_slice s1.nd.own_len
              (by simp [Slice.length, Array.val_to_slice, hs1own4]; exact hs1_lt4))
          obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := s1.nd.own_len) (y := 1#usize) (bare_usize_add1_bound (by omega)))
          have hl1e : l1.val = s1.nd.own_len.val + 1 := by simpa using hl1v
          let sl1 : Slice nd.Own := ho_back newOwn
          let arr1 : Std.Array nd.Own 4#usize := arrayMutBack s1.nd.own sl1
          have harr1_val : arr1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
            have hb : sl1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
              rw [show sl1 = s1.nd.own.to_slice.set s1.nd.own_len newOwn from congrFun ho_back_val newOwn,
                slice_set_val, Array.val_to_slice]
            exact (arrayMutBack_val s1.nd.own sl1 (by rw [hb, List.length_set, hs1own4]; rfl)).trans hb
          have htake1 : arr1.val.take l1.val = s1.nd.own.val.take s1.nd.own_len.val ++ [newOwn] := by
            rw [hl1e, harr1_val]
            apply List.ext_getElem
            · simp [List.length_take, hs1own4]; omega
            · intro j hj1 hj2
              have hj_le : j ≤ s1.nd.own_len.val := by simp [List.length_take, hs1own4] at hj1; omega
              by_cases hjeq : j = s1.nd.own_len.val
              · subst hjeq; simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4)]
              · have hjlt : j < s1.nd.own_len.val := by omega
                simp [List.getElem_take, List.getElem_set_ne (Ne.symm hjeq), List.getElem_append_left, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4), hjlt]
          let s2 : ArrayLink := { s1 with nd := { s1.nd with own := arr1, own_len := l1, generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 } }
          obtain ⟨_, s3, howe, hs3_st, hs3_le, -, hs3_eq, hs3_ring⟩ :=
            LinkLayerNdCore.owe_up_any_spec s2 (.Address (.Assigned addr)) inv1.owed_up_start_lt inv1.owed_up_len_le
          have hvalid : _root_.Link.Nd.isUnspecified (ip6Of addr) = false ∧
              _root_.Link.Nd.isLoopback (ip6Of addr) = false ∧
              _root_.Link.Nd.isMulticast (ip6Of addr) = false :=
            ⟨by cases h : _root_.Link.Nd.isUnspecified (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isUnspecified_ip6Of_iff addr).mp h) hnz,
             by cases h : _root_.Link.Nd.isLoopback (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isLoopback_ip6Of_iff addr).mp h) hne1,
             by cases h : _root_.Link.Nd.isMulticast (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isMulticast_ip6Of_iff addr).mp h) hnm⟩
          let own' : List _root_.Link.Nd.Host.OwnAddress :=
            q.nd.own.filter (fun o => o.address != ip6Of addr) ++ [⟨ip6Of addr, anyc, .assigned false, none, none⟩]
          let rep : _root_.StackBoundary.AddressReport := .assigned (bytes16 addr)
          let q' : _root_.Link.Calls.State :=
            { q with nd := { q.nd with
                own := own'
                owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep]
                started := fun x => if x.toList = bytes16 addr then s.now.val else q.nd.started x
                dadTimes := fun x => if x.toList = bytes16 addr then [] else q.nd.dadTimes x
                dadRefused := fun x => if x.toList = bytes16 addr then none else q.nd.dadRefused x } }
          have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
              (readAddressRequest (.Install addr anyc none none)) own' [rep] := by
            left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid.1, hvalid.2.1, hvalid.2.2, ?_⟩
            simp [inv.transmits_zero, _root_.Link.Nd.Host.NeedsDad, _root_.Link.Nd.Host.without,
              _root_.Link.Nd.expiration, _root_.Link.Nd.Host.lifetimeOf, own', rep]
          have hcap_ok : c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
              (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true ∨
              (q.dups.any fun d => d.1.toList == bytes16 addr) = true := by
            by_cases hin : (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true
            · exact Or.inr (Or.inl hin)
            · left; simp only [inv.maxAddrs6_eq, inv.dups_nil, List.map_nil, List.eraseDups_nil, List.length_nil, Nat.add_zero, Option.any_some, decide_eq_false_iff_not]
              have hflt_eq : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) = s.nd.own.val.take s.nd.own_len.val := by
                rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]; intro heq
                have heq' : x.address = addr := UScalar.eq_of_val_eq heq
                apply hin; rw [inv.own_eq, List.any_map, List.any_eq_true]; exact ⟨x, hx, by simp [heq', LinkLayerState.ip6Of_toList]⟩
              have hlen_eq : s1.nd.own_len.val = s.nd.own_len.val := by
                have := congrArg List.length hs1_take
                rw [hflt_eq, List.length_take, List.length_take, hs1own4, hsown4] at this
                have := inv1.own_len_le; have := inv.own_len_le; omega
              rw [inv.own_eq, List.length_map, List.length_take, hsown4]; omega
          have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) own' [rep]) q' := by
            refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, ⟨⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid⟩, Or.inr ⟨rfl, rfl⟩, hcap_ok⟩, ?_⟩⟩
            simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_enabled_none, inv.bareIp_true,
              inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa, _root_.Link.Calls.pushOwedUp]
          have inv3 : BareIpInv c s3 q' := by
            rw [hs3_eq]
            exact
              { inv1 with
                own_len_le := by change l1.val ≤ 4; omega
                own_nodup := by
                  change ((arr1.val.take l1.val).map (·.address)).Nodup
                  rw [htake1, List.map_append, List.map_singleton, List.nodup_append]
                  refine ⟨inv1.own_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
                  simp at hy; subst hy; rw [hs1_take, List.mem_map] at hx
                  obtain ⟨o, ho, rfl⟩ := hx
                  have hne := (List.mem_filter.mp ho).2
                  intro heq; rw [heq] at hne; simp [newOwn] at hne
                own_assigned := by
                  intro i hi o ho
                  have hmem : o ∈ arr1.val.take l1.val := List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact ho)
                  rw [htake1, List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with h1 | rfl
                  · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
                    have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, hs1own4] at hj; omega
                    exact inv1.own_assigned j hj_lt o (by have h := List.getElem?_eq_getElem hj; rwa [List.getElem?_take_of_lt hj_lt, hget] at h)
                  · exact ⟨hnz, hne1, hnm, rfl, by simp [newOwn, nd.NO_OWN]⟩
                own_eq := by
                  change own' = (arr1.val.take l1.val).map _
                  rw [htake1, List.map_append, List.map_singleton, ← inv1.own_eq]
                owed_up_start_lt := inv1.owed_up_start_lt
                owed_up_len_le := hs3_le
                owed_up_eq := by
                  change _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep] =
                    (ringElems s3.owed_up.val s2.owed_up_start.val s3.owed_up_len.val 16).map readOwedUp
                  rw [← hs3_st, hs3_ring, inv.maxOwedUp_eq]; dsimp only [s2]
                  rw [← inv1.owed_up_eq]; rfl }
          refine ⟨s3, own', [rep], q', ?_, hst, inv3⟩
          rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]
          rw [ho_mut, Std.bind_ok]; simp only [uncurry_apply_pair]
          rw [hl1, Std.bind_ok, lift, Std.bind_ok]
          simp only [↓reduceIte]
          change (do let (_, self5) ← Link.owe_up Mem s2 (.Address (.Assigned addr)); ok self5) = ok s3
          rw [howe, Std.bind_ok]; simp only [uncurry_apply_pair]

private theorem bare_call {c : _root_.Link.Calls.Config} {s l h} (now : U64)
    (call : fictionet_interface_packets.LinkCall) (hrel : BareIpRel c s l h) :
    ∃ x s' es, linkApi.call s now call = ok (x, s') ∧
      BareIpRel c s' (l ++ es) (h ++ [.above (.call call), .up (.answer x)]) ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  obtain ⟨q, hrun, hkept, inv⟩ := hrel
  obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
  let now1 : U64 := if now > s.now then now else s.now
  let s1 : ArrayLink := { s with now := now1 }
  let q1 : _root_.Link.Calls.State := q.at now1.val
  change now1.val = max s.now.val now.val at hnow1
  change BareIpInv c s1 q1 at inv1
  have hclk_eq := bare_clock_eq_max hrun inv now
  change ∃ x s' es, Link.call Mem s now call = ok (x, s') ∧ _
  unfold Link.call
  rw [hadv, Std.bind_ok]
  cases call with
  | Address4 rq =>
    dsimp only
    obtain ⟨s', q', ha4, hst, inv'⟩ := bare_address4_spec inv1 rq
    rw [ha4, Std.bind_ok]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .address4 (readAddress4Request rq)]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Address4 rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddress4Request, bytes4, _root_.Link.Calls.linkBytes4])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', es, rfl, ⟨q', hrun', hkept', inv'⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv' _ _⟩
  | Address rq =>
    dsimp only
    obtain ⟨s', own', reps, q', hrq, hst, inv'⟩ := bare_request_spec inv1 rq
    rw [hrq, Std.bind_ok]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .request now1.val (readAddressRequest rq) own' reps]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Address rq)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by cases rq <;> simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readAddressRequest, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s', es, rfl, ⟨q', hrun', hkept', inv'⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv' _ _⟩
  | Confirm cf =>
    dsimp only
    have hcf : discovery.Link.confirm6 Mem s1 s1.now cf = ok s1 := by
      obtain ⟨pl, hpl, hple, -, hplt, -⟩ := LinkLayerNdCore.place_spec s1.nd cf.neighbor
      have hpl8 : pl = 8#usize := by
        apply UScalar.eq_of_val_eq; by_contra hne
        have h8v : (8#usize).val = 8 := rfl
        have hlt : pl.val < 8 := by omega
        obtain ⟨hnz, nb, hnb_get, hnb_addr⟩ := hplt hlt
        rw [← hnb_addr] at hnz
        exact hnz (inv1.cache_empty nb (List.mem_of_getElem? hnb_get))
      rw [hpl8] at hpl
      have hentry : nd.Nd.entry Mem s1.nd cf.neighbor = ok none := by
        unfold nd.Nd.entry
        rw [hpl, Std.bind_ok, bare_cache_ref, Std.bind_ok]
        have hlen8 : s1.nd.cache.to_slice.len = 8#usize :=
          UScalar.eq_of_val_eq (by simp [Slice.len, Slice.length, Array.val_to_slice, s1.nd.cache.property])
        simp [hlen8]
      unfold discovery.Link.confirm6
      rw [hentry, Std.bind_ok]
      have hnud : nd.nud_step none nd.Event.UpperConfirm = ok (none, nd.NO_ACTIONS) := by
        unfold nd.nud_step; rfl
      rw [hnud, Std.bind_ok]
      change discovery.Link.apply6 Mem s1 s1.now cf.neighbor none nd.NO_ACTIONS discovery.Confirmed.Yes = ok s1
      unfold discovery.Link.apply6
      simp only [nd.NO_ACTIONS, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hpl, LinkLayerNdCore.cache_len_eq,
        show ¬ (8#usize < 8#usize) by decide]
    rw [hcf, Std.bind_ok]
    have hmiss : _root_.Link.Calls.missedAt c q1.nd now1.val false := by
      simp [_root_.Link.Calls.missedAt, inv1.nd_not_missed, bare_not_overdue inv1 now1.val]
    have hq1_at : q1.at now1.val = q1 := state_at_self q1 now1.val inv1.clock_eq
    have hst : _root_.Link.Calls.Step c q1 (.confirm now1.val (readConfirm cf)) q1 := by
      refine ⟨by rw [inv1.clock_eq], false, hmiss, Or.inl ⟨ip6Of cf.neighbor, LinkLayerState.ip6Of_toList cf.neighbor, ?_⟩⟩
      have hcache := inv1.nd_cache_none (ip6Of cf.neighbor)
      have hnud_none : _root_.Link.Nd.Host.nudStep (q1.nd.cache (ip6Of cf.neighbor))
          (_root_.Link.Nd.Host.Confirm.event (readConfirm cf)) = (none, []) := by
        rw [hcache]; rfl
      have hact_nil : ∀ (n : _root_.Link.Calls.NdState) (a : _root_.Link.Nd.Ip6), n.act a [] = n := by
        intro n a; unfold _root_.Link.Calls.NdState.act
        simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.map_nil, List.append_nil, _root_.Link.Calls.pushOwedUp_nil]
      simp only [hnud_none, Option.any_none, hact_nil, hq1_at]
      have hset : { q1.nd.setEntry now1.val (ip6Of cf.neighbor) none false with missedDeadline := false } = q1.nd := by
        have hm := inv1.nd_not_missed
        have hns := inv1.nd_owedNs_nil
        unfold _root_.Link.Calls.NdState.setEntry
        simp only [hcache, Option.map_none, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, and_false, ↓reduceIte, hns, List.filter_nil]
        cases hnd : q1.nd
        simp only [hnd] at hcache hm hns
        subst hm hns
        congr 1
        funext x; split_ifs with hx
        · rw [hx, hcache]
        · rfl
      rw [hset]
    let es := [_root_.Link.Calls.Ev.tick now1.val, .confirm now1.val (readConfirm cf)]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call (.Confirm cf)), .up (.answer .Done)])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, readConfirm, bytes16, _root_.Link.Calls.linkBytes16])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Done, s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv1 _ _⟩
  | Report addr =>
    dsimp only
    unfold discovery.Link.report
    obtain ⟨pl, hpl, hple, hprev_ne, hplt⟩ := LinkLayerNdCore.own_place_spec s1.nd addr inv1.own_len_le
    rw [hpl, Std.bind_ok]
    by_cases heq : pl = s1.nd.own_len
    · rw [ite_eq_left heq, Std.bind_ok]
      have hrep_none : q1.reportOf (ip6Of addr).toList = none := by
        unfold _root_.Link.Calls.State.reportOf
        rw [inv1.dups_nil, inv1.own_eq, List.any_map]
        split_ifs with h
        · exfalso; rw [List.any_eq_true] at h
          obtain ⟨o, ho, hpred⟩ := h
          simp only [Function.comp_def, Bool.and_true, beq_iff_eq] at hpred
          rw [LinkLayerState.ip6Of_toList, LinkLayerState.ip6Of_toList] at hpred
          have ho_addr : o.address = addr := bytes16_inj hpred
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
          have hs1own4 : s1.nd.own.val.length = 4 := s1.nd.own.property
          have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, hs1own4] at hj; omega
          have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
          exact hprev_ne j (by rw [heq]; exact hj_lt) (by simp [h1, ho_addr])
        · rfl
      have hst : _root_.Link.Calls.Step c q1 (.queryReport (ip6Of addr).toList none) q1 := ⟨hrep_none.symm, rfl⟩
      let es := [_root_.Link.Calls.Ev.tick now1.val, .queryReport (ip6Of addr).toList none]
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
      have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
        (xs := [.above (.call (.Report addr)), .up (.answer .Unreported)])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Unreported, s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
        fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun' inv1 _ _⟩
    · rw [ite_eq_right heq]
      have hplt_v : pl.val < s1.nd.own_len.val := by have : pl.val ≠ s1.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
      obtain ⟨op, hop_get, hop_addr⟩ := hplt hplt_v
      have hpl4 : pl.val < 4 := by have := inv1.own_len_le; omega
      obtain ⟨o0, ho0, ho0v⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s1.nd.own.to_slice pl (by simp [Slice.length, Array.val_to_slice, s1.nd.own.property]; exact hpl4))
      have ho0_eq : o0 = op := by
        have h1 := List.getElem?_eq_getElem (show pl.val < s1.nd.own.val.length by rw [s1.nd.own.property]; exact hpl4)
        rw [hop_get] at h1; simp only [Array.val_to_slice] at ho0v; rw [ho0v]; exact Option.some.inj h1.symm
      subst ho0_eq
      have hst_ass := (inv1.own_assigned pl.val hplt_v o0 hop_get).2.2.2.1
      rw [bare_own_ref, Std.bind_ok, ho0, Std.bind_ok, hst_ass, Std.bind_ok]
      have hrep_some : q1.reportOf (ip6Of addr).toList = some (.assigned (ip6Of addr).toList) := by
        unfold _root_.Link.Calls.State.reportOf
        rw [inv1.own_eq, List.any_map]
        rw [ite_eq_left (by
          rw [List.any_eq_true]
          exact ⟨o0, List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hplt_v]; exact hop_get), by simp [Function.comp_def, hop_addr]⟩)]
      have hst : _root_.Link.Calls.Step c q1 (.queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList))) q1 := ⟨hrep_some.symm, rfl⟩
      let es := [_root_.Link.Calls.Ev.tick now1.val, .queryReport (ip6Of addr).toList (some (.assigned (ip6Of addr).toList))]
      have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
      have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
        (xs := [.above (.call (.Report addr)), .up (.answer (.Reported (.Assigned addr)))])
        (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
        (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, _root_.Link.Calls.linkAddressReportOf, _root_.Link.Calls.linkBytes16, LinkLayerState.ip6Of_toList, bytes16])
        (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      exact ⟨.Reported (.Assigned addr), s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
        fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
        bare_onTime hrun' inv1 _ _⟩
  | Parameters =>
    dsimp only
    unfold discovery.Link.parameters
    rw [Std.bind_ok]
    let p : fictionet_interface_packets.LinkParameters := { link_mtu := s1.nd.link_mtu, cur_hop_limit := s1.nd.cur_hop_limit }
    have hp_eq : _root_.Link.Calls.linkParametersOf p = q1.nd.vars.parameters := by
      simp [p, _root_.Link.Calls.linkParametersOf, _root_.Link.Nd.Host.Variables.parameters, inv1.s_mtu, inv1.s_hop, inv1.vars_mtu, inv1.vars_hop]
    have hst : _root_.Link.Calls.Step c q1 (.queryParameters q1.nd.vars.parameters) q1 := ⟨rfl, rfl⟩
    let es := [_root_.Link.Calls.Ev.tick now1.val, .queryParameters q1.nd.vars.parameters]
    have hrun' := LinkLayerState.runs_append hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst))
    have hkept' := bare_kept_extend hrun (LinkLayerState.runs_append (LinkLayerProgress.runs_single_step hstep_t) (LinkLayerProgress.runs_single_step hst)) hkept
      (xs := [.above (.call .Parameters), .up (.answer (.Parameters p))])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading])
      (by simp [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, _root_.Link.Calls.linkReading, hp_eq])
      (by simp [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    exact ⟨.Parameters p, s1, es, rfl, ⟨q1, hrun', hkept', inv1⟩,
      fun e he => by rw [hclk_eq]; simp [es] at he; rcases he with rfl | rfl <;> simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      bare_onTime hrun' inv1 _ _⟩

/-! ## Section 6: Full Form 2 `MeetsRfc` theorem for `Medium.Ip` -/

theorem bare_ip_meets_rfc (c : _root_.Link.Calls.Config) :
    Machines.Calls.MeetsRfc linkTakes linkApi (_root_.Link.Calls.rfc c)
      _root_.Link.Calls.linkReading _root_.Link.Calls.linkMaxFrame
      (fun _ _ => True) (fun _ _ => True) (BareIpRel c)
      _root_.Link.Calls.linkSized _root_.Link.Calls.linkSizedDown where
  kept := fun ⟨_, _, hkept, _⟩ => hkept
  arrive := fun now b hrel => by
    obtain ⟨a, s', ha, hh, hdisj⟩ := bare_arrive now b hrel
    rcases hdisj with ⟨es, hr, hat, hon, hhe, hrf⟩ | h2
    · exact ⟨a, s', ha, hh, Or.inl ⟨es, fun _ => hr, hat, hon, hhe, hrf⟩⟩
    · exact ⟨a, s', ha, hh, Or.inr h2⟩
  call := fun now q _ hrel => bare_call now q hrel
  pull := fun now hrel => bare_pull now hrel
  header := fun rq hrel => bare_header rq hrel
  want := fun {s l h} now rq ⟨q, hrun, hkept, inv⟩ => by
    have hw : linkLayer.want s now rq = ok s := by
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now rq = _
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want
      have hm := inv.medium
      have hs_ip : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
      simp [hm, hs_ip]
    exact ⟨s, [], hw, ⟨q, by simpa using hrun, by simpa using hkept, inv⟩,
      (fun _ hc => by cases hc), bare_onTime (es := []) (by simpa using hrun) inv _ _⟩
  prepare := fun {s l h} now ⟨q, hrun, hkept, inv⟩ => by
    obtain ⟨hadv, hnow1, hstep_t, inv1⟩ := bare_tick inv now
    let now1 : U64 := if now > s.now then now else s.now
    let s1 : ArrayLink := { s with now := now1 }
    let q1 : _root_.Link.Calls.State := q.at now1.val
    change now1.val = max s.now.val now.val at hnow1
    change BareIpInv c s1 q1 at inv1
    have hclk_eq := bare_clock_eq_max hrun inv now
    have hrun1 := LinkLayerState.runs_append hrun (LinkLayerProgress.runs_single_step hstep_t)
    have hkept1 := bare_kept_extend hrun (LinkLayerProgress.runs_single_step hstep_t) hkept (xs := [])
      (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
      (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    refine ⟨none, s1, [.tick now1.val], bare_prepare_none inv now, ⟨q1, hrun1, by rw [List.append_nil] at hkept1; exact hkept1, inv1⟩,
      fun e he => by rw [hclk_eq]; simp at he; subst he; simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps, hnow1],
      (fun _ hc => by cases hc), fun _ => ⟨bare_onTime hrun1 inv1 _ _, fun hpull => ⟨fun _ _ _ h => h, ?_⟩⟩⟩
    intro w hw hw_max _
    rw [bare_wake_eq inv1, ok.injEq] at hw
    have hup0 : s1.owed_up_len = 0#usize := by
      by_contra hne
      have hpos : s1.owed_up_len > 0#usize := by have : s1.owed_up_len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq e); scalar_tac
      rw [ite_eq_left hpos] at hw; subst hw; have := u64_max_nat; simp at hw_max; omega
    exact ⟨q1, hrun1, (bare_done_iff inv1).mpr (by rw [inv1.owed_up_eq, hup0]; simp [ringElems])⟩
  unblocked := fun hrel => ⟨_, rfl, hrel⟩
  wake := fun {s l h} ⟨q, hrun, _, inv⟩ => by
    refine ⟨if s.owed_up_len > 0#usize then 0#u64 else core.num.U64.MAX, bare_wake_eq inv, ?_⟩
    intro _ t hnot
    exact absurd (bare_recoverable_any hrun inv t) hnot
  progress := by
    refine ⟨fun s => s.owed_up_len.val, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s l h now s' hrel hpull
      exfalso
      obtain ⟨q, -, -, inv⟩ := hrel
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
      split_ifs at hpull
      · simp at hpull
      · unfold Link.pull_owed at hpull
        obtain ⟨hadv, -, -, inv1⟩ := bare_tick inv now
        rw [hadv, Std.bind_ok] at hpull
        let s1 : ArrayLink := { s with now := if now > s.now then now else s.now }
        have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
          by_cases hge : s1.now ≥ s1.due
          · rw [ite_eq_left hge]; exact bare_timers_noop inv1
          · rw [ite_eq_right hge]
        rw [htm, Std.bind_ok] at hpull
        split_ifs at hpull
        · simp at hpull
        · obtain ⟨item, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          cases item <;> simp at hpull
          · obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
            obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
            simp at hpull
    · intro s l h now s' ⟨q, _, _, inv⟩ hpull
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem s now = _ at hpull
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
      split_ifs at hpull
      · simp only [ok.injEq, Prod.mk.injEq] at hpull; rw [← hpull.2]
      · unfold Link.pull_owed at hpull
        obtain ⟨hadv, -, -, inv1⟩ := bare_tick inv now
        rw [hadv, Std.bind_ok] at hpull
        let s1 : ArrayLink := { s with now := if now > s.now then now else s.now }
        have htm : (if s1.now ≥ s1.due then discovery.Link.timers Mem s1 s1.now else ok s1) = ok s1 := by
          by_cases hge : s1.now ≥ s1.due
          · rw [ite_eq_left hge]; exact bare_timers_noop inv1
          · rw [ite_eq_right hge]
        rw [htm, Std.bind_ok] at hpull
        split_ifs at hpull
        · simp only [ok.injEq, Prod.mk.injEq] at hpull; rw [← hpull.2]
        · obtain ⟨item, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
          cases item <;> simp at hpull
          · obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
            obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
            simp at hpull
    · intro s l h now s' ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep
      rw [← hprep.2]
    · intro s l h now s' s'' w ⟨q, _, _, inv⟩ hprep hpull hwake hw_ne _
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨-, rfl⟩ := hprep
      obtain ⟨-, -, -, inv1⟩ := bare_tick inv now
      rw [bare_wake_eq inv1, ok.injEq] at hwake
      have hpos : s.owed_up_len > 0#usize := by
        by_contra hle; rw [ite_eq_right hle] at hwake; subst hwake
        exact hw_ne u64_max_val
      exfalso
      change fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull Mem _ now = _ at hpull
      unfold fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
      have hne0 : s.owed_up_len ≠ 0#usize := fun e => by have : s.owed_up_len.val > 0 := hpos; rw [e] at this; exact absurd this (by decide)
      simp only [decide_eq_false hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpull
      unfold Link.pull_owed at hpull
      obtain ⟨hadv1, -, -, inv2⟩ := bare_tick inv1 now
      rw [hadv1, Std.bind_ok] at hpull
      let s2 : ArrayLink := { s with now := if now > (if now > s.now then now else s.now) then now else if now > s.now then now else s.now }
      have htm2 : (if s2.now ≥ s2.due then discovery.Link.timers Mem s2 s2.now else ok s2) = ok s2 := by
        by_cases hge : s2.now ≥ s2.due
        · rw [ite_eq_left hge]; exact bare_timers_noop inv2
        · rw [ite_eq_right hge]
      rw [htm2, Std.bind_ok, ite_eq_right hne0] at hpull
      obtain ⟨item, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
      obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
      obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
      cases item <;> simp at hpull
      · obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
        obtain ⟨_, -, hpull⟩ := LinkLayerReceive.bind_eq_ok_iff hpull
        simp at hpull
    · intro s l h now hd s' _ _ _ ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1
    · intro s l h now hd s' _ _ ⟨q, _, _, inv⟩ hprep
      rw [bare_prepare_none inv now, ok.injEq, Prod.mk.injEq] at hprep; cases hprep.1

/-- `Link.new` with `Medium.Ip` establishes `BareIpRel` at the initial state. -/
theorem new_ok_bare_ip_rel (config : memory.Config) (arenas : ArrayArenas)
    (address : Std.Array U8 6#usize) (seed : U64) (s₀ : ArrayLink)
    (hnew : fictionet_layer_link.Link.new Mem config arenas .Ip address seed = ok (some s₀)) :
    BareIpRel (_root_.Link.Calls.linkLayerConfig address seed true
      fictionet_layer_link.nd.sample_from KEEP_MS nd.REACHABLE_TIME_MS) s₀ [] [] := by
  obtain ⟨hmed, ha4l, host, hol, houst, houl, hnow, hdue, harpd, hunh, hkm,
    hownl, hmtu, hhop, hret, hen, hsol_at, hsols, hnb, hcache, hrtr⟩ :=
    new_ok_bare_ip config arenas address seed s₀ hnew
  refine ⟨_root_.Link.Calls.State.initial _, .nil rfl,
    ⟨⟨_, .nil rfl⟩, rfl, rfl, .nil, .nil⟩, ?_⟩
  exact
    { bareIp_true := rfl
      transmits_zero := rfl
      maxAddrs4_eq := rfl
      maxAddrs6_eq := rfl
      maxOwedUp_eq := rfl
      supportsLifetimes_eq := rfl
      medium := hmed
      clock_eq := by rw [hnow]; rfl
      arp_table_nil := rfl
      arp_owed_nil := rfl
      arp_asked_nil := rfl
      addrs4_len := by rw [ha4l]; decide
      addrs4_nodup := by rw [ha4l]; simp
      addrs4_eq := by rw [ha4l]; rfl
      nb_empty := fun n hn => by simp [hnb n hn, NO_NEIGHBOUR]
      unheld_never := hunh
      arp_due_max := harpd
      keep_ms_pos := by rw [hkm]; simp [KEEP_MS]
      nd_cache_none := fun _ => rfl
      nd_routers_none := fun _ => rfl
      nd_dest_none := fun _ => rfl
      nd_owedNa_nil := rfl
      nd_owedNs_nil := rfl
      nd_enabled_none := rfl
      nd_rs_nil := rfl
      nd_ipv6_enabled := rfl
      nd_not_missed := rfl
      dups_nil := rfl
      vars_mtu := rfl
      vars_hop := rfl
      s_mtu := hmtu
      s_hop := hhop
      s_retrans_pos := by rw [hret]; simp [nd.RETRANS_TIMER_MS]
      own_len_le := by rw [hownl]; decide
      own_nodup := by rw [hownl]; simp
      own_assigned := fun i hi => by rw [hownl] at hi; exact absurd hi (Nat.not_lt_zero _)
      own_eq := by rw [hownl]; rfl
      cache_empty := hcache
      routers_empty := hrtr
      enabled_no := hen
      solicit_at_max := hsol_at
      solicitations_zero := hsols
      due_max := hdue
      owed_start_lt := by rw [host]; decide
      owed_len_zero := hol
      owed_up_start_lt := by rw [houst]; decide
      owed_up_len_le := by rw [houl]; decide
      owed_up_eq := by rw [houl]; rfl }

end LinkLayerBareIp
