import RouterProofs.Contained.Ways.Find
import RouterProofs.Contained.Messages.MayReport
import RouterProofs.Contained.Messages.Encode4
import RouterProofs.Effect.Table.Report
import RouterProofs.Effect.Header.MayBeTold
import RouterProofs.Effect.Options.HasRoute
import CidrFacts
import RouterAcceptance.Contained
import FictionetRouter.Groups.table_is_same_hop
import FictionetRouter.Groups.table_leads_to
import FictionetRouter.Groups.table_Way
import FictionetRouter.Groups.table_are_sound_loop
import FictionetRouter.Groups.table_Table_find_expiry_loop
import RouterProofs.Contained.Packets.Kinds
import RouterProofs.Effect.Table.Clock
import RouterProofs.Effect.Table.IsLive
import RouterProofs.Effect.Table.FindExpiry
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Table error reporting and Redirect helpers bridged to `RouterAccept`

Connects `table.Table.{may_tell, redirect_source, teller, mtu_by, better_hop,
report}` to `RouterAccept.View.{MayTell, TellsError, TellsRedirect, Own,
Reaches}` and tracks the per-origin ICMP rate-limit invariant across both
emitted and dropped reports. -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Contained.Ways

/-! ## 1. Per-origin rate-limit invariant and metadata preservation -/

/-- A rate-limiter whose internal ghost history satisfies `LimitInv` and
contains every timestamp recorded in `past` as a sublist. -/
def LimitBound (lim : fictionet_layer_ip.icmp.Limit) (past : List Nat) : Prop :=
  ∃ hist, past.Sublist hist ∧ IpLayerQueue.LimitInv lim hist

/-- Per-origin ICMP rate-limit invariant for the table's host limiter and every
active port's limiter at time `now` against history `told`. -/
def TableLimitsInv {D : Type} (ports : List (interface.Port D))
    (hostLim : fictionet_layer_ip.icmp.Limit) (now : Instant)
    (told : List (rules.Origin × Nat)) : Prop :=
  (LimitBound hostLim (Messages.pastTimes .Host told) ∧
    hostLim.last.val / 100 ≤ msOf now / 100) ∧
  ∀ (p : Usize) (used : interface.Used D),
    (ports[p.val]?).bind (fun pt : interface.Port D => pt.used) = some used →
      LimitBound used.limit (Messages.pastTimes (.Port p) told) ∧
      used.limit.last.val / 100 ≤ msOf now / 100

private theorem toNat_div_1000 (x : Int) : x.toNat / 1000 = (x / 1000).toNat := by
  omega

private theorem addrOctets_eq_packets_r (a : fictionet_core.addresses.Address) :
    addrOctets a = Packets.addrOctets a := by
  cases a <;> rfl

private theorem filterMap_sublist_r {α β : Type} (f : α → Option β) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (l₁.filterMap f).Sublist (l₂.filterMap f) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih =>
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact ih
    | some b => exact .cons b ih
  | cons_cons a _ ih =>
    simp only [List.filterMap_cons]
    cases f a with
    | none => exact ih
    | some b => exact .cons_cons b ih

private theorem pastTimes_map_tagged_r (src : rules.Origin) (times : List Nat) :
    Messages.pastTimes src (times.map (src, ·)) = times := by
  induction times with
  | nil => rfl
  | cons t ts ih =>
    simp only [Messages.pastTimes, List.map_cons, List.filterMap_cons,
      Messages.originEq_self, ↓reduceIte]
    exact congrArg (t :: ·) ih

private theorem limitBound_take_spec {lim : fictionet_layer_ip.icmp.Limit}
    {src : rules.Origin} {told : List (rules.Origin × Nat)} {now : U64}
    (hb : LimitBound lim (Messages.pastTimes src told))
    (hmono : lim.last.val / 100 ≤ now.val / 100) :
    ∃ allowed lim',
      fictionet_layer_ip.icmp.Limit.take lim now = ok (allowed, lim') ∧
      lim'.last.val / 100 = now.val / 100 ∧
      LimitBound lim' (Messages.pastTimes src told) ∧
      (allowed = true →
        LimitBound lim' (Messages.pastTimes src (told ++ [(src, now.val)])) ∧
        ∀ times : List Nat, (times.map (src, ·)).Sublist (told ++ [(src, now.val)]) →
          FictionetSpec.Ip.Icmp6RateLimited 9 1 (times.map (· / 100))) := by
  obtain ⟨hist, hsub, hinv⟩ := hb
  obtain ⟨allowed, lim', hpost⟩ := IpLayerQueue.limit_take_spec lim hist now hinv hmono
  refine ⟨allowed, lim', hpost.run, hpost.last_tick, ?_, fun ht => ?_⟩
  · cases allowed with
    | false => exact ⟨hist, hsub, (hpost.allowed_false rfl).1⟩
    | true => exact ⟨hist ++ [now.val], hsub.trans (List.sublist_append_left _ _), (hpost.allowed_true rfl).1⟩
  · obtain ⟨hinv', hrl⟩ := hpost.allowed_true ht
    have hsub' : (Messages.pastTimes src (told ++ [(src, now.val)])).Sublist (hist ++ [now.val]) := by
      rw [Messages.pastTimes_append_same]
      exact hsub.append (List.Sublist.refl [now.val])
    refine ⟨⟨hist ++ [now.val], hsub', hinv'⟩, fun times htsub => ?_⟩
    have hfm : times.Sublist (Messages.pastTimes src (told ++ [(src, now.val)])) := by
      have h1 := filterMap_sublist_r
        (fun x : rules.Origin × Nat => if Messages.originEq x.1 src then some x.2 else none) htsub
      change (Messages.pastTimes src (times.map (src, ·))).Sublist
        (Messages.pastTimes src (told ++ [(src, now.val)])) at h1
      rw [pastTimes_map_tagged_r] at h1; exact h1
    exact Messages.icmp6RateLimited_sublist hrl ((hfm.trans hsub').map (· / 100))

private theorem at_mut_frame_ok {D : Type} (s : Slice (interface.Port D)) (p : Usize) :
    ∃ o at_back, interface.at_mut s p = ok (o, at_back) ∧ Table.AtMutFrame s p o at_back := by
  obtain ⟨o, back, hmut, hcur, hrest⟩ := Effect.Interface.at_mut_ok s p
  exact ⟨o, back, hmut,
    fun o' => (hrest o').1,
    fun o' j hj => (hrest o').2.2 j hj,
    fun o' => (hrest o').2.1,
    hcur⟩

/-! ## 2. `Table::may_tell`, `Table::redirect_source`, `Table::teller`, `Table::mtu_by` -/

section ReportHelpers

variable {Ports Routes D R : Type}
  {portRoom : room.Room Ports (interface.Port D)}
  {portsIn : Ports → List (interface.Port D)}
  {routeRoom : room.Room Routes RouteBy}
  {routesIn : Routes → List RouteBy}
  {v : View R}

theorem table_may_tell_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (htime : t.now = v.now)
    (hlim : TableLimitsInv (portsIn t.ports) t.limit v.now v.told)
    (from_ : rules.Origin) :
    ∃ (b : Bool) (t' : table.Table Ports Routes),
      table.Table.may_tell portRoom routeRoom t from_ = ok (b, t') ∧
      Table.PortsOnlyMeta (portsIn t.ports) (portsIn t'.ports) ∧
      t'.routes = t.routes ∧ t'.now = t.now ∧ t'.expiry = t.expiry ∧
      t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
      t'.identification = t.identification ∧
      TableLimitsInv (portsIn t'.ports) t'.limit v.now v.told ∧
      (b = true →
        TableLimitsInv (portsIn t'.ports) t'.limit v.now (v.told ++ [(from_, v.ms)]) ∧
        ∀ times : List Nat, (times.map (from_, ·)).Sublist (v.told ++ [(from_, v.ms)]) →
          FictionetSpec.Ip.Icmp6RateLimited 9 1 (times.map (· / 100))) := by
  obtain ⟨ms, hms, hmsv⟩ := Table.now_ms_spec portRoom routeRoom t
  have hms_eq : ms.val = v.ms := by
    rw [hmsv, htime, toNat_div_1000]; rfl
  unfold table.Table.may_tell; rw [hms, bind_ok]
  cases from_ with
  | Host =>
    obtain ⟨b, l', htake, hlast, hstay, hallow⟩ :=
      limitBound_take_spec (now := ms) hlim.1.1 (by rw [hms_eq]; exact hlim.1.2)
    refine ⟨b, { t with limit := l' }, (by simp only [htake, bind_ok, uncurry_apply_pair]),
      Table.portsOnlyMeta_refl _, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨⟨hstay, (by rw [hlast, hms_eq]; exact Nat.le_refl _)⟩, hlim.2⟩, fun hb => ?_⟩
    obtain ⟨hadv, hrate⟩ := hallow hb
    rw [hms_eq] at hadv hrate
    refine ⟨⟨⟨hadv, (by rw [hlast, hms_eq]; exact Nat.le_refl _)⟩, fun p used hu => ?_⟩, hrate⟩
    have hother := Messages.pastTimes_append_other (src := .Port p) (other := .Host)
      (fun h => by cases h) v.told v.ms
    rw [hother]; exact hlim.2 p used hu
  | Port port =>
    obtain ⟨s, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ :=
      Table.port_mut_frame hPorts routeRoom t port (fun s' => at_mut_frame_ok s' port)
    simp only [hpm, bind_ok, uncurry_apply_pair]
    cases o with
    | none =>
      obtain ⟨_, hlen, hne, heq⟩ := hback none
      have hmeta := Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)
      have hsame_used : ∀ q : Usize,
          ((portsIn (all_back (at_back none)))[q.val]?).bind (fun pt : interface.Port D => pt.used) =
          ((portsIn t.ports)[q.val]?).bind (fun pt : interface.Port D => pt.used) := by
        intro q
        by_cases hq : q.val = port.val
        · rw [hq, heq]
          cases hp : (portsIn t.ports)[port.val]? with
          | none => rfl
          | some pt =>
            rw [hp] at ho; cases hu : pt.used with
            | none => simp only [Option.map_some, Option.bind_some, hu]
            | some u => simp only [Option.bind_some, hu] at ho; cases ho
        · rw [hne q.val hq]
      refine ⟨false, { t with ports := all_back (at_back none) }, rfl,
        hmeta, rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨hlim.1, fun q u hu => hlim.2 q u (by rw [← hsame_used q]; exact hu)⟩, fun h => (by cases h)⟩
    | some used =>
      obtain ⟨hbl, hml⟩ := hlim.2 port used ho.symm
      obtain ⟨b, l', htake, hlast, hstay, hallow⟩ :=
        limitBound_take_spec (now := ms) hbl (by rw [hms_eq]; exact hml)
      obtain ⟨_, hlen, hne, heq⟩ := hback (some { used with limit := l' })
      have hmeta := Table.portsOnlyMeta_of_write ho hlen hne heq
        (Or.inr ⟨used, { used with limit := l' }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      have hslot_self : ∀ u,
          ((portsIn (all_back (at_back (some { used with limit := l' }))))[port.val]?).bind
            (fun pt : interface.Port D => pt.used) = some u → u = { used with limit := l' } := by
        intro u hu; rw [heq] at hu
        cases hp : (portsIn t.ports)[port.val]? with
        | none => rw [hp] at hu; cases hu
        | some pt =>
          rw [hp] at ho hu; cases hpu : pt.used with
          | none => simp only [hpu, Option.bind_some] at ho; cases ho
          | some u0 =>
            simp only [hpu, Option.map_some, Option.bind_some, Option.getD_some] at hu
            exact (Option.some.inj hu).symm
      refine ⟨b, { t with ports := all_back (at_back (some { used with limit := l' })) },
        (by simp only [htake, bind_ok, uncurry_apply_pair]),
        hmeta, rfl, rfl, rfl, rfl, rfl, rfl, ⟨hlim.1, fun q u hu => ?_⟩, fun hb => ?_⟩
      · by_cases hq : q.val = port.val
        · have hqp : q = port := UScalar.eq_of_val_eq hq
          subst hqp; obtain rfl := hslot_self u hu
          exact ⟨hstay, (by rw [hlast, hms_eq]; exact Nat.le_refl _)⟩
        · rw [hne q.val hq] at hu; exact hlim.2 q u hu
      · obtain ⟨hadv, hrate⟩ := hallow hb
        rw [hms_eq] at hadv hrate
        refine ⟨⟨?_, fun q u hu => ?_⟩, hrate⟩
        · rw [Messages.pastTimes_append_other (src := .Host) (other := .Port port)
            (fun h => by cases h) v.told v.ms]
          exact hlim.1
        · by_cases hq : q.val = port.val
          · have hqp : q = port := UScalar.eq_of_val_eq hq
            subst hqp; obtain rfl := hslot_self u hu
            exact ⟨hadv, (by rw [hlast, hms_eq]; exact Nat.le_refl _)⟩
          · have hne_orig : rules.Origin.Port port ≠ rules.Origin.Port q := fun heq_o =>
              hq (congrArg UScalar.val (rules.Origin.Port.inj heq_o).symm)
            rw [Messages.pastTimes_append_other hne_orig v.told v.ms]
            rw [hne q.val hq] at hu; exact hlim.2 q u hu

theorem table_redirect_source_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (from_ : rules.Origin) :
    ∃ o, table.Table.redirect_source portRoom routeRoom t from_ = ok o ∧
      ∀ a, o = some a →
        (addrOctets a).length = 16 ∧ LinkLocal (addrOctets a) ∧
        ∃ p, from_ = .Port p ∧ ∃ n, v.Has p.val (addrOctets a) n := by
  unfold table.Table.redirect_source
  cases from_ with
  | Host => exact ⟨none, rfl, fun _ h => (by cases h)⟩
  | Port port =>
    obtain ⟨o, ho, _, _⟩ := table_port_spec hPorts routeRoom t hrel port
    dsimp only; rw [ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl, fun _ h => (by cases h)⟩
    | some used =>
      obtain ⟨_, _, hsp, hport_eq⟩ := Table.port_spec hPorts routeRoom t port
      have hu : ((portsIn t.ports)[port.val]?).bind (fun pt : interface.Port D => pt.used) = some used := by
        rw [hport_eq, Effect.Interface.at_ok] at ho
        have hget := Library.ok_inj ho; rwa [hsp] at hget
      obtain ⟨o1, ho1, hsp1⟩ := interface_used_link_local_spec kindsSpec used
      refine ⟨o1, ho1, fun a ha => ?_⟩
      obtain ⟨h16, hll, gc, hgc, hga⟩ := hsp1 a ha
      exact ⟨h16, hll, port, rfl, gc.length.val,
        (portsAddrsRel_has_iff hrel port.val _ _).mpr ⟨used, hu, gc, hgc, (by rw [hga]), rfl⟩⟩

theorem table_teller_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (from_ : rules.Origin) (hop : rules.Hop) (to_ : fictionet_core.addresses.Address)
    (report : message.Report) :
    ∃ o, table.Table.teller portRoom routeRoom t from_ hop to_ report = ok o ∧
      ∀ a, o = some a →
        ((∀ n, report ≠ .Redirect n) → v.Own (addrOctets a) (addrOctets to_)) ∧
        (∀ n, report = .Redirect n → (addrOctets n.address).length = (addrOctets to_).length →
          v.Own (addrOctets a) (addrOctets to_) ∧ ((addrOctets to_).length = 16 → LinkLocal (addrOctets a))) := by
  unfold table.Table.teller
  have hsrc := table_source_towards_spec hPorts routeRoom t hrel hop to_
  cases report with
  | Redirect n =>
    dsimp only
    cases hna : n.address with
    | V4 _ =>
      obtain ⟨o, ho, hsp⟩ := hsrc
      refine ⟨o, ho, fun a ha => ⟨fun hnr => (hnr n rfl).elim, fun n' heq hlen => ?_⟩⟩
      obtain rfl := message.Report.Redirect.inj heq
      have h4 : (addrOctets n.address).length = 4 := by rw [hna, addrOctets_len]
      exact ⟨hsp a ha, fun h16 => (by omega)⟩
    | V6 _ =>
      obtain ⟨o, ho, hsp⟩ := table_redirect_source_spec (routeRoom := routeRoom) hPorts t hrel from_
      refine ⟨o, ho, fun a ha => ⟨fun hnr => (hnr n rfl).elim, fun n' heq hlen => ?_⟩⟩
      obtain rfl := message.Report.Redirect.inj heq
      obtain ⟨h16, hll, p, _, klen, hh⟩ := hsp a ha
      have h16n : (addrOctets n.address).length = 16 := by rw [hna, addrOctets_len]
      exact ⟨⟨(by omega), p.val, klen, hh⟩, fun _ => hll⟩
  | _ =>
    obtain ⟨o, ho, hsp⟩ := hsrc
    exact ⟨o, ho, fun a ha => ⟨fun _ => hsp a ha, fun _ h => (by cases h)⟩⟩

theorem table_mtu_by_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hlink : LinkMtuSpec (portsIn t.ports) v) (hop : rules.Hop) (most : Usize) :
    ∃ m : Usize, table.Table.mtu_by portRoom routeRoom t hop most = ok m ∧ m.val ≤ most.val := by
  unfold table.Table.mtu_by
  cases hop with
  | Host => exact ⟨most, rfl, Nat.le_refl _⟩
  | Port port addr =>
    obtain ⟨o, ho, hsome, _⟩ := table_port_spec hPorts routeRoom t hrel port
    dsimp only; rw [ho, bind_ok]
    cases o with
    | none => exact ⟨most, rfl, Nat.le_refl _⟩
    | some used =>
      obtain ⟨_, _, hsp, hport_eq⟩ := Table.port_spec hPorts routeRoom t port
      have hu : ((portsIn t.ports)[port.val]?).bind (fun pt : interface.Port D => pt.used) = some used := by
        rw [hport_eq, Effect.Interface.at_ok] at ho
        have hget := Library.ok_inj ho; rwa [hsp] at hget
      obtain ⟨set, hat, _⟩ := hsome used rfl
      obtain ⟨m, hm, _⟩ := hlink.mtu hu hat addr
      refine ⟨core.cmp.impls.OrdUsize.min most (UScalar.cast .Usize m),
        (by dsimp only; rw [hm, bind_ok, lift, bind_ok]), ?_⟩
      simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac

/-! ## 3. `Table::better_hop` -/

/-- Abstract link hardware-address and neighbor lookup contract for
`Table::better_hop`, keeping `Ways` independent of link arena layouts. -/
structure NeighborLookupSpec {D R : Type} (ports : List (interface.Port D)) (v : View R) : Prop where
  hardware_addr : ∀ {p : Nat} {used : interface.Used D} {set : PortSet},
    (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used → v.At p set →
    ∀ {inst}, ∃ o, fictionet_layer_link.Link.hardware_addr inst used.link = ok o
  neighbor : ∀ {p : Nat} {used : interface.Used D} {set : PortSet},
    (ports[p]?).bind (fun pt : interface.Port D => pt.used) = some used → v.At p set →
    ∀ (addr : fictionet_core.addresses.Address),
      ∃ n, interface.Used.neighbor used addr = ok n ∧
        n.address = addr ∧
        ∀ mac, n.hardware = some mac → v.Reaches p (addrOctets addr) mac.val

private theorem cidr_contains_true_same_len {c : fictionet_core.addresses.Cidr}
    {a : fictionet_core.addresses.Address}
    (h : fictionet_core.addresses.Cidr.contains c a = ok true) :
    (addrOctets c.address).length = (addrOctets a).length := by
  cases hc : c.address with
  | V4 _ => cases a with
    | V4 _ => rw [addrOctets_len, addrOctets_len]
    | V6 _ => unfold fictionet_core.addresses.Cidr.contains at h; rw [hc] at h; cases Library.ok_inj h
  | V6 _ => cases a with
    | V4 _ => unfold fictionet_core.addresses.Cidr.contains at h; rw [hc] at h; cases Library.ok_inj h
    | V6 _ => rw [addrOctets_len, addrOctets_len]

private theorem is_shared_true_same_len {D : Type} (used : interface.Used D)
    (a b : fictionet_core.addresses.Address)
    (h : interface.Used.is_shared used a b = ok true) :
    (addrOctets a).length = (addrOctets b).length := by
  unfold interface.Used.is_shared at h
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice used.own
  rw [hs, bind_ok] at h
  have hloop : ∀ (at_ : Usize), interface.Used.is_shared_loop a b s at_ = ok true →
      (addrOctets a).length = (addrOctets b).length := by
    intro at_; generalize hk : (Slice.len s).val - at_.val = k
    induction k using Nat.strong_induction_on generalizing at_ with
    | _ k ih =>
      subst hk; intro hl; rw [interface.Used.is_shared_loop] at hl
      by_cases hlt : at_ < Slice.len s
      · simp only [hlt, ↓reduceIte] at hl
        obtain ⟨gc, _, hl1⟩ := Library.bind_ok_inv hl
        obtain ⟨b1, hb1, hl2⟩ := Library.bind_ok_inv hl1
        obtain ⟨b2, hb2, hl3⟩ := Library.bind_ok_inv hl2
        by_cases hboth : b1 && b2
        · have hb1t : b1 = true := by simp only [Bool.and_eq_true] at hboth; exact hboth.1
          have hb2t : b2 = true := by simp only [Bool.and_eq_true] at hboth; exact hboth.2
          exact (cidr_contains_true_same_len (hb1t ▸ hb1)).symm.trans (cidr_contains_true_same_len (hb2t ▸ hb2))
        · simp only [hboth, Bool.false_eq_true, ↓reduceIte] at hl3
          obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len s) (by scalar_tac)
          rw [hnxt, bind_ok] at hl3
          exact ih _ (by scalar_tac) nxt rfl hl3
      · simp only [hlt, ↓reduceIte] at hl; cases Library.ok_inj hl
  exact hloop 0#usize h

theorem table_better_hop_spec (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (hrel : PortsAddrsRel (portsIn t.ports) v)
    (hnbr : NeighborLookupSpec (portsIn t.ports) v)
    {bytes : Slice U8} {seen : header.Seen} (hs : Packets.SeenSpec bytes seen)
    {k : Kept} {from_ : rules.Origin} (hsrc : k.source = from_)
    (hoct : k.octets = seen.octets.val) (hop : rules.Hop)
    (hsame : match hop with
      | .Host => True
      | .Port _ ip => (octetsOf ip).length = (addrOctets seen.source).length) :
    ∃ o, table.Table.better_hop portRoom routeRoom t from_ seen hop = ok o ∧
      ∀ better, o = some better →
        ∃ port, k.source = .Port port ∧ Out hop port.val (addrOctets better.address) ∧
          (addrOctets better.address).length = (source k.octets).length ∧
          ∀ mac, better.hardware = some mac → v.Reaches port.val (addrOctets better.address) mac.val := by
  unfold table.Table.better_hop
  cases from_ with
  | Host => exact ⟨none, rfl, fun _ h => (by cases h)⟩
  | Port arrival =>
    cases hop with
    | Host => exact ⟨none, rfl, fun _ h => (by cases h)⟩
    | Port port address =>
      dsimp only
      by_cases hne : arrival != port
      · exact ⟨none, (by rw [ite_eq_left hne]), fun _ h => (by cases h)⟩
      · rw [ite_eq_right hne]
        have heq_p : arrival = port := by
          by_contra hne'; exact hne (bne_iff_ne.mpr hne')
        obtain ⟨s, hall, hsp, _, _⟩ := Room.all_spec hPorts t.ports
        have hrel' : PortsAddrsRel s.val v := hsp.symm ▸ hrel
        obtain ⟨owns, howns, _⟩ := interface_owns_spec kindsSpec hrel' (.Port arrival) seen.source
        rw [hall, bind_ok, howns, bind_ok]
        cases owns with
        | true => exact ⟨none, rfl, fun _ h => (by cases h)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨o, ho, hsome, _⟩ := table_port_spec hPorts routeRoom t hrel port
          rw [ho, bind_ok]
          cases o with
          | none => exact ⟨none, rfl, fun _ h => (by cases h)⟩
          | some used =>
            obtain ⟨_, _, hsp2, hport_eq⟩ := Table.port_spec hPorts routeRoom t port
            have hu : ((portsIn t.ports)[port.val]?).bind (fun pt : interface.Port D => pt.used) = some used := by
              rw [hport_eq, Effect.Interface.at_ok] at ho
              have hget := Library.ok_inj ho; rwa [hsp2] at hget
            obtain ⟨set, hat, _⟩ := hsome used rfl
            have haddr_oct : addrOctets address = octetsOf address := by cases address <;> rfl
            have hsrc_eq : addrOctets seen.source = source k.octets := by
              rw [hoct, addrOctets_eq_packets_r]; exact hs.source_eq
            have hpick_nbr : ∀ {inst},
                ∃ res,
                  (do
                    let o1 ← fictionet_layer_link.Link.hardware_addr inst used.link
                    if core.option.Option.is_some o1 then
                      let n ← interface.Used.neighbor used address
                      ok (some n)
                    else ok none) = ok res ∧
                  ∀ better, res = some better →
                    ∃ port', k.source = .Port port' ∧ Out (.Port port address) port'.val (addrOctets better.address) ∧
                      (addrOctets better.address).length = (source k.octets).length ∧
                      ∀ mac, better.hardware = some mac → v.Reaches port'.val (addrOctets better.address) mac.val := by
              intro inst
              obtain ⟨o1, ho1⟩ := hnbr.hardware_addr hu hat (inst := inst)
              rw [ho1, bind_ok]
              by_cases hb : core.option.Option.is_some o1
              · obtain ⟨n, hn, hna, hreach⟩ := hnbr.neighbor hu hat address
                refine ⟨some n, (by rw [ite_eq_left hb, hn, bind_ok]), fun better hb' => ?_⟩
                obtain rfl := Option.some.inj hb'
                refine ⟨port, heq_p ▸ hsrc, ⟨port, address, rfl, rfl, hna ▸ haddr_oct.symm⟩, ?_, fun mac hmac => ?_⟩
                · rw [hna, haddr_oct, hsame, hsrc_eq]
                · exact hna ▸ hreach mac hmac
              · exact ⟨none, (by rw [ite_eq_right hb]), fun _ h => (by cases h)⟩
            dsimp only
            cases haddr_c : address with
            | V4 o4 =>
              obtain ⟨b1, hb1⟩ := Effect.Interface.used_is_shared_ok Effect.Interface.kindsTotal used seen.source (.V4 o4)
              dsimp only; rw [hb1, bind_ok]
              cases b1 with
              | false => exact ⟨none, rfl, fun _ h => (by cases h)⟩
              | true =>
                simp only [↓reduceIte]
                have hlen4 : (addrOctets seen.source).length = 4 :=
                  (is_shared_true_same_len used seen.source (.V4 o4) hb1).trans (addrOctets_len (.V4 o4))
                have hv4 : IsV4 seen.octets.val :=
                  hs.is_v4_iff.mpr ((congrArg List.length (addrOctets_eq_packets_r seen.source)).symm.trans hlen4)
                have h20 := RouterProofs.Effect.Header.validSeen_len_ge20 hs.valid
                have hhl_le : headerLength seen.octets.val ≤ seen.octets.length := by
                  have hw := hs.whole; simp only [Whole, hv4, ↓reduceIte] at hw; exact hw.2.1
                obtain ⟨hdr, hhdr, _, hhdr60, _⟩ :=
                  Library.ok_of_spec (Packets.header4_eq seen.octets (by omega) hv4 hhl_le)
                obtain ⟨b2, hb2⟩ := Effect.Options.has_route_total hdr (by scalar_tac)
                rw [hhdr, bind_ok, hb2, bind_ok]
                cases b2 with
                | true => exact ⟨none, rfl, fun _ h => (by cases h)⟩
                | false =>
                  simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
                  rw [← haddr_c]; exact hpick_nbr
            | V6 o6 =>
              obtain ⟨o1, ho1⟩ := Effect.Interface.used_network_of_ok Effect.Interface.kindsTotal used seen.source
              dsimp only; rw [ho1, bind_ok]
              by_cases hb1 : core.option.Option.is_some o1
              · rw [ite_eq_left hb1]
                obtain ⟨o2, ho2, _⟩ := interface_used_link_local_spec kindsSpec used
                rw [ho2, bind_ok]
                by_cases hb2 : core.option.Option.is_some o2
                · rw [ite_eq_left hb2]
                  obtain ⟨b3, hb3, _⟩ := kindsSpec.is_link_local (.V6 o6)
                  rw [hb3, bind_ok]
                  cases b3 with
                  | true =>
                    simp only [↓reduceIte]
                    rw [← haddr_c]; exact hpick_nbr
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨b4, hb4, _⟩ := kindsSpec.same (.V6 o6) seen.destination
                    rw [hb4, bind_ok]
                    cases b4 with
                    | false => exact ⟨none, rfl, fun _ h => (by cases h)⟩
                    | true =>
                      simp only [↓reduceIte]
                      rw [← haddr_c]; exact hpick_nbr
                · exact ⟨none, (by rw [ite_eq_right hb2]), fun _ h => (by cases h)⟩
              · exact ⟨none, (by rw [ite_eq_right hb1]), fun _ h => (by cases h)⟩

end ReportHelpers



/-! ## `table.is_same_hop`, `table.leads_to`, and `table.out_of` -/

/-! ## `table.is_live` and `RouterAccept.inForce` -/

/-- `table.is_live` returns the exact `RouterAccept.inForce` boolean. -/
theorem is_live_eq_inForce (r : RouteBy) (now : Instant) :
    table.is_live r.2 now = ok (inForce now r) := by
  rw [Table.is_live_eq]
  unfold inForce
  cases r.2.expires_at with
  | none => rfl
  | some _ => congr 1

/-! ## `table.are_sound` -/

/-- Exact unicast condition checked by `kinds.is_unicast`, expressed on address octets. -/
def IsUnicastOctets (o : Octets) : Prop :=
  (o.length = 4 ∧ Wire.beNat o / 2 ^ 24 ≠ 0 ∧ Wire.beNat o / 2 ^ 24 ≠ 127 ∧
    Wire.beNat o / 2 ^ 28 < 14 ∧ Wire.beNat o ≠ 2852061183) ∨
  (o.length = 16 ∧ 1 < Wire.beNat o ∧ Wire.beNat o / 2 ^ 120 ≠ 255)

/-! ## `table.Table.now_ms` and `table.Table.advance` -/

private theorem toNat_div_1000_eq_div_toNat (x : Int) : x.toNat / 1000 = (x / 1000).toNat := by
  omega

/-- `table.Table.now_ms` agrees exactly with `RouterAccept.msOf t.now`. -/
theorem now_ms_eq_msOf {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) :
    ∃ ms : U64, table.Table.now_ms portRoom routeRoom t = ok ms ∧ ms.val = msOf t.now := by
  obtain ⟨ms, hms, hval⟩ := Table.now_ms_spec portRoom routeRoom t
  refine ⟨ms, hms, ?_⟩
  rw [hval, toNat_div_1000_eq_div_toNat]
  rfl

/-- When `t.now = v.now`, `table.Table.now_ms` returns `v.ms`. -/
theorem now_ms_eq_view_ms {Ports Routes R D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (v : View R) (hnow : t.now = v.now) :
    ∃ ms : U64, table.Table.now_ms portRoom routeRoom t = ok ms ∧ ms.val = v.ms := by
  obtain ⟨ms, hms, hval⟩ := now_ms_eq_msOf portRoom routeRoom t
  exact ⟨ms, hms, by rw [hval, hnow]; rfl⟩

/-- When `t.now = v.now`, `table.Table.advance` advances `t.now` to `(v.at now).now` and
reports whether `t.expiry < (v.at now).now.micros`. -/
theorem advance_matches_at {Ports Routes R D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (t : table.Table Ports Routes) (v : View R) (now : Instant) (hnow : t.now = v.now) :
    table.Table.advance portRoom routeRoom t now =
      ok (decide (t.expiry < (v.at now).now.micros), { t with now := (v.at now).now }) := by
  have hs := Table.advance_spec portRoom routeRoom t now
  have hnext : (if now.micros > t.now.micros then now else t.now) = (v.at now).now := by
    unfold View.at
    rw [hnow]
    by_cases h : v.now.micros.val < now.micros.val
    · have h' : now.micros > v.now.micros := by scalar_tac
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ (now.micros > v.now.micros) := by scalar_tac
      simp only [h, h', ↓reduceIte]
  simpa only [hnext] using hs

/-! ## `table.Table.find_expiry` and `inForce` stability -/

/-- Exact specification of `table.Table.find_expiry_loop`: returns the minimum of `first`
and all live expiry timestamps from index `at_` onward. -/
theorem find_expiry_loop_exact (now : Instant) (routes : Slice RouteBy)
    (first : I64) (at_ : Usize) :
    ∃ next : I64,
      table.Table.find_expiry_loop now routes first at_ = ok next ∧
      next.val ≤ first.val ∧
      (∀ i, at_.val ≤ i → (hi : i < routes.length) →
        ∀ e : Instant, (routes.val[i]'hi).2.expires_at = some e →
          now.micros.val ≤ e.micros.val → next.val ≤ e.micros.val) ∧
      (next = first ∨ ∃ i, at_.val ≤ i ∧ ∃ (hi : i < routes.length) (e : Instant),
        (routes.val[i]'hi).2.expires_at = some e ∧ now.micros.val ≤ e.micros.val ∧ next = e.micros) := by
  generalize hk : routes.length - at_.val = k
  induction k generalizing first at_ with
  | zero =>
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
    refine ⟨first, ?_, Int.le_refl _, fun i hle hi => by omega, Or.inl rfl⟩
    rw [table.Table.find_expiry_loop]; simp only [hge, ↓reduceIte]
  | succ k ih =>
    have hlt_len : at_.val < routes.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt_len
    obtain ⟨⟨_, route⟩, hidx, hrval⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt_len)
    obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len routes) (by
      rw [Slice.len_val]; exact hlt_len)
    cases hexp : route.expires_at with
    | none =>
      obtain ⟨next, hrec, hleF, hmin, hwit⟩ := ih first at1 (by omega)
      refine ⟨next, ?_, hleF, ?_, ?_⟩
      · rw [table.Table.find_expiry_loop]
        simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp, hat1]
        exact hrec
      · intro i hle hi e he hlive
        by_cases heq : i = at_.val
        · subst heq; rw [← hrval] at he; dsimp only at he; rw [hexp] at he; cases he
        · exact hmin i (by omega) hi e he hlive
      · rcases hwit with rfl | ⟨i, hle, hi, e, he, hlive, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i, by omega, hi, e, he, hlive, rfl⟩
    | some end_ =>
      by_cases hlive : now.micros <= end_.micros
      · have hliveV : now.micros.val ≤ end_.micros.val := by scalar_tac
        by_cases hlt' : end_.micros < first
        · have hltV : end_.micros.val < first.val := by scalar_tac
          obtain ⟨next, hrec, hleE, hmin, hwit⟩ := ih end_.micros at1 (by omega)
          refine ⟨next, ?_, by omega, ?_, ?_⟩
          · rw [table.Table.find_expiry_loop]
            simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
              Table.is_live_eq, hlive, decide_true, StackTime.total_micros_eq, hlt', hat1]
            exact hrec
          · intro i hle hi e he hl
            by_cases heq : i = at_.val
            · subst heq; rw [← hrval] at he; dsimp only at he; rw [hexp] at he
              cases he; exact hleE
            · exact hmin i (by omega) hi e he hl
          · rcases hwit with rfl | ⟨i, hle, hi, e, he, hl, rfl⟩
            · exact Or.inr ⟨at_.val, Nat.le_refl _, hlt_len, end_,
                by rw [← hrval]; exact hexp, hliveV, rfl⟩
            · exact Or.inr ⟨i, by omega, hi, e, he, hl, rfl⟩
        · have hgeV : first.val ≤ end_.micros.val := by scalar_tac
          obtain ⟨next, hrec, hleF, hmin, hwit⟩ := ih first at1 (by omega)
          refine ⟨next, ?_, hleF, ?_, ?_⟩
          · rw [table.Table.find_expiry_loop]
            simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
              Table.is_live_eq, hlive, decide_true, StackTime.total_micros_eq, hlt', hat1]
            exact hrec
          · intro i hle hi e he hl
            by_cases heq : i = at_.val
            · subst heq; rw [← hrval] at he; dsimp only at he; rw [hexp] at he
              cases he; omega
            · exact hmin i (by omega) hi e he hl
          · rcases hwit with rfl | ⟨i, hle, hi, e, he, hl, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨i, by omega, hi, e, he, hl, rfl⟩
      · have hdeadV : ¬ (now.micros.val ≤ end_.micros.val) := by scalar_tac
        obtain ⟨next, hrec, hleF, hmin, hwit⟩ := ih first at1 (by omega)
        refine ⟨next, ?_, hleF, ?_, ?_⟩
        · rw [table.Table.find_expiry_loop]
          simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, hexp,
            Table.is_live_eq, hlive, decide_false, Bool.false_eq_true, hat1]
          exact hrec
        · intro i hle hi e he hl
          by_cases heq : i = at_.val
          · subst heq; rw [← hrval] at he; dsimp only at he; rw [hexp] at he
            cases he; exact absurd hl hdeadV
          · exact hmin i (by omega) hi e he hl
        · rcases hwit with rfl | ⟨i, hle, hi, e, he, hl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, hi, e, he, hl, rfl⟩

/-- `table.Table.find_expiry` sets `t.expiry` to the earliest live route expiry (or `I64.MAX`
when no route has a live expiry). -/
theorem find_expiry_exact {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    {routeRoom : room.Room Routes RouteBy}
    {routesIn : Routes → List RouteBy}
    (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) :
    ∃ first : I64,
      table.Table.find_expiry portRoom routeRoom t = ok { t with expiry := first } ∧
      (∀ r ∈ routesIn t.routes, ∀ e : Instant, r.2.expires_at = some e →
        inForce t.now r = true → first.val ≤ e.micros.val) ∧
      (first = core.num.I64.MAX ∨
        ∃ r ∈ routesIn t.routes, ∃ e : Instant,
          r.2.expires_at = some e ∧ inForce t.now r = true ∧ first = e.micros) := by
  obtain ⟨routes, hall, hval, _, _⟩ := Room.all_spec hRoutes t.routes
  obtain ⟨first, hloop, _, hmin, hwit⟩ := find_expiry_loop_exact t.now routes core.num.I64.MAX 0#usize
  refine ⟨first, ?_, ?_, ?_⟩
  · unfold table.Table.find_expiry
    rw [hall, bind_ok, hloop, bind_ok]
  · intro r hr e he hinf
    rw [← hval] at hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hle : t.now.micros.val ≤ e.micros.val := by
      unfold inForce at hinf; rw [he] at hinf; exact of_decide_eq_true hinf
    exact hmin i (Nat.zero_le _) hi e he hle
  · rcases hwit with rfl | ⟨i, _, hi, e, he, hle, rfl⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨routes.val[i]'hi, hval ▸ List.getElem_mem hi, e, he, ?_, rfl⟩
      unfold inForce; rw [he]; exact decide_eq_true hle

/-- Advancing the clock monotonically without passing the cached earliest live expiry `expiry`
preserves `inForce` for every route in `routes`. -/
theorem inForce_preserved_before_expiry {routes : List RouteBy} {now now' : Instant} {expiry : I64}
    (hmono : now.micros.val ≤ now'.micros.val)
    (hbefore : now'.micros.val ≤ expiry.val)
    (hmin : ∀ r ∈ routes, ∀ e : Instant, r.2.expires_at = some e →
      inForce now r = true → expiry.val ≤ e.micros.val) :
    ∀ r ∈ routes, inForce now' r = inForce now r := by
  intro r hr
  unfold inForce
  cases hexp : r.2.expires_at with
  | none => rfl
  | some e =>
    by_cases hlive : now.micros.val ≤ e.micros.val
    · have hinf : inForce now r = true := by unfold inForce; rw [hexp]; exact decide_eq_true hlive
      have he : expiry.val ≤ e.micros.val := hmin r hr e hexp hinf
      simp only [decide_eq_true (by omega : now'.micros.val ≤ e.micros.val),
        decide_eq_true hlive]
    · simp only [decide_eq_false (by omega : ¬ (now'.micros.val ≤ e.micros.val)),
        decide_eq_false hlive]

end RouterProofs.Contained.Ways
