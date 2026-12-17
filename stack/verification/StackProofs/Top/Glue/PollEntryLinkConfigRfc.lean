import StackProofs.Top.Glue.PollEntryLinkConfigNative
import StackProofs.Top.Glue.PollNetTraceLinkStationModel
import LinkLayer.Lemmas.Driven.Broadcasts
import LinkLayer.Top.Deps.Macros
import LinkLayer.Inv.State.Invariant
import LinkLayer.Lemmas.Progress.NsKind
import LinkLayer.Lemmas.Progress.OwnNodup

/-! # Evolving Link configuration RFC (`linkConfigRfc`, Lane 10a part 1)

Defines the minimal evolving Link RFC (`linkConfigRfc`) supporting direct
interface-driven Link configuration operations (`address4`, live IPv4 directed
broadcast updates, and `request6` at unchanged native clock) while tracking
effective station broadcasts per event and emitting zero fabricated Link-to-IP
answers. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop LinkDriven

set_option autoImplicit false

namespace StackGlue.Poll

/-- Link-to-IP boundary event history type matching `LinkLayerTop.TopRel`. -/
abbrev LinkCrossed :=
  List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    fictionet_interface_frames.Device
    fictionet_interface_frames.Device
    fictionet_interface_packets.LinkCall
    fictionet_interface_packets.LinkAnswer
    fictionet_interface_datagrams.SendRefusal)

/-- Decidable boolean equivalent of `_root_.Link.Station.Config.isIpv4Broadcast`. -/
def isIpv4BroadcastBool (sc : _root_.Link.Station.Config) (address : _root_.Link.Bytes) : Bool :=
  match address with
  | [_, _, _, last] =>
    address == [255, 255, 255, 255] || (last.toNat % 4 == 3 && sc.ipv4Broadcasts.contains address)
  | _ => false

theorem isIpv4BroadcastBool_eq_true_iff (sc : _root_.Link.Station.Config)
    (address : _root_.Link.Bytes) :
    isIpv4BroadcastBool sc address = true ↔ sc.isIpv4Broadcast address := by
  unfold isIpv4BroadcastBool _root_.Link.Station.Config.isIpv4Broadcast
  cases address with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil => simp
      | cons d rest =>
        cases rest with
        | nil => simp
        | cons last tail =>
          cases tail with
          | nil =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
              decide_eq_true_eq]
            constructor
            · rintro (h | ⟨hmod, hmem⟩)
              · exact Or.inl h
              · exact Or.inr ⟨a, b, d, last, rfl, hmod, hmem⟩
            · rintro (h | ⟨a', b', d', last', heq, hmod, hmem⟩)
              · exact Or.inl h
              · cases heq; exact Or.inr ⟨hmod, hmem⟩
          | cons _ _ => simp

/-- Under `ArpBroadcastsAgree`, native `Link.broadcast4` matches
`Station.Config.isIpv4Broadcast` (and `isIpv4BroadcastBool`) on every `U32`. -/
theorem broadcast4_iff_station_isIpv4Broadcast {s : StackDriven.LinkState}
    {sc : _root_.Link.Station.Config}
    (hagree : ArpBroadcastsAgree s sc) (address : U32) :
    Link.broadcast4 StackEffect.Tx.linkMem s address = ok (isIpv4BroadcastBool sc (bytes4 address)) := by
  obtain ⟨r, hr, hiff⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.broadcast4_spec StackEffect.Tx.linkMem s s.ipv4_broadcasts.to_slice rfl address)
  rw [hr]; congr 1
  apply Bool.eq_iff_iff.mpr
  rw [hiff, isIpv4BroadcastBool_eq_true_iff]
  simp only [Array.val_to_slice]
  have hbytes : bytes4 address =
      [_root_.Link.ofWire (Wire.byte (address.val / 256 ^ 3)),
       _root_.Link.ofWire (Wire.byte (address.val / 256 ^ 2)),
       _root_.Link.ofWire (Wire.byte (address.val / 256)),
       _root_.Link.ofWire (Wire.byte address.val)] := by
    simp [bytes4, Wire.beBytes]
  have hmask : (address &&& 3#u32).val = address.val % 4 := by
    rw [UScalar.val_and, show (3#u32).val = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hlow : (_root_.Link.ofWire (Wire.byte address.val)).toNat % 4 = 3 ↔
      (address &&& 3#u32) = 3#u32 := by
    rw [LinkStationSend.ofWire_toNat, Wire.byte_val]
    constructor
    · intro h; apply UScalar.eq_of_val_eq; rw [hmask]; change address.val % 4 = 3; omega
    · intro h; have hv := congrArg UScalar.val h; rw [hmask] at hv; change address.val % 4 = 3 at hv; omega
  have hmax : bytes4 address = [255, 255, 255, 255] ↔ address = core.num.U32.MAX := by
    rw [← show bytes4 core.num.U32.MAX = [255, 255, 255, 255] by decide]
    exact ⟨bytes4_inj, congrArg bytes4⟩
  unfold _root_.Link.Station.Config.isIpv4Broadcast
  constructor
  · rintro (rfl | ⟨h3, hmem⟩)
    · exact Or.inl (hmax.mpr rfl)
    · exact Or.inr ⟨_, _, _, _, hbytes, hlow.mpr h3, (hagree address h3).mpr hmem⟩
  · rintro (hlim | ⟨a, b, d, last, heq, hmod, hmem⟩)
    · exact Or.inl (hmax.mp hlim)
    · have hlast : last = _root_.Link.ofWire (Wire.byte address.val) := by
        rw [hbytes] at heq; cases heq; rfl
      have h3 : (address &&& 3#u32) = 3#u32 := hlow.mp (hlast ▸ hmod)
      exact Or.inr ⟨h3, (hagree address h3).mp hmem⟩

/-- Clear ARP attempt/cooldown tracking for addresses classified as IPv4
broadcasts under `c'`, matching the exact slots cleared by native
`Link.set_ipv4_broadcasts_loop1` while keeping `table`, `owed`, `clock`,
`addrs4`, `dups`, and `nd` (including `owedUp`) unchanged. -/
def filterBroadcastArp (c' : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) :
    _root_.Link.Calls.State :=
  { q with
    arp :=
      { q.arp with
        asked := q.arp.asked.filter (fun p => !isIpv4BroadcastBool c'.station p.1)
        unanswered := q.arp.unanswered.filter (fun p => !isIpv4BroadcastBool c'.station p.1) }
    failed4 := q.failed4.filter (fun p => !isIpv4BroadcastBool c'.station p.1) }

theorem filterBroadcastArp_eq_self {c' : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    (hAsked : ∀ p ∈ q.arp.asked, ¬ c'.station.isIpv4Broadcast p.1)
    (hUnans : ∀ p ∈ q.arp.unanswered, ¬ c'.station.isIpv4Broadcast p.1)
    (hFail : ∀ p ∈ q.failed4, ¬ c'.station.isIpv4Broadcast p.1) :
    filterBroadcastArp c' q = q := by
  have hF : ∀ (xs : List (_root_.Link.Bytes × Nat)),
      (∀ p ∈ xs, ¬ c'.station.isIpv4Broadcast p.1) →
      xs.filter (fun p => !isIpv4BroadcastBool c'.station p.1) = xs := by
    intro xs hxs; rw [List.filter_eq_self]
    intro p hp
    cases hb : isIpv4BroadcastBool c'.station p.1
    · rfl
    · exact absurd ((isIpv4BroadcastBool_eq_true_iff _ _).mp hb) (hxs p hp)
  cases q with | mk arp addrs4 dups nd failed4 =>
    cases arp with | mk table owed asked clock unanswered =>
      simp only [filterBroadcastArp]
      rw [hF asked hAsked, hF unanswered hUnans, hF failed4 hFail]

/-- Evolving Link RFC state: the settings that move, the live IPv4 directed
broadcast list and the station's address, with the `_root_.Link.Calls.State`. -/
structure LinkConfigState where
  broadcasts : List _root_.Link.Bytes
  address : LinkStationAddress
  state : _root_.Link.Calls.State

/-- Effective Link configuration at evolving state `cs`. -/
def effectiveConfig (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) :
    _root_.Link.Calls.Config :=
  withBroadcasts (withStation c₀ cs.address) cs.broadcasts

theorem withBroadcasts_self (c₀ : _root_.Link.Calls.Config) :
    withBroadcasts c₀ c₀.station.ipv4Broadcasts = c₀ := by
  cases c₀; simp [withBroadcasts]

theorem effectiveConfig_start (c₀ : _root_.Link.Calls.Config) (q : _root_.Link.Calls.State) :
    effectiveConfig c₀ ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ = c₀ :=
  withBroadcasts_self c₀

/-- Initial evolving Link state for base configuration `c₀`. -/
def linkConfigInit (c₀ : _root_.Link.Calls.Config) : LinkConfigState :=
  ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, _root_.Link.Calls.State.initial c₀⟩

/-- Events of the evolving Link RFC: normal `_root_.Link.Calls.Ev` steps under
the current settings, plus silent direct configuration operations (`address4`,
`set_ipv4_broadcasts`, `request6`, the station address setter, an ARP pair the
caller teaches) emitting zero Link-to-IP records. -/
inductive LinkConfigEv where
  | normal (ev : _root_.Link.Calls.Ev)
  | directAddress4 (rq : StackBoundary.Address4Request)
  | directSetIpv4Broadcasts (broadcasts : List _root_.Link.Bytes)
  | directRequest6 (t : Nat) (rq : StackBoundary.AddressRequest)
      (own' : List _root_.Link.Nd.Host.OwnAddress)
      (reports : List StackBoundary.AddressReport)
  | directSetAddress (address : LinkStationAddress)
  | directLearn4 (address : U32) (mac : Std.Array U8 6#usize) (clock : U64)

/-- Step relation of the evolving Link RFC: every `.normal` event runs under
`effectiveConfig c₀ cs`, preserving per-event station facts. -/
def LinkConfigStep (c₀ : _root_.Link.Calls.Config) (cs : LinkConfigState) :
    LinkConfigEv → LinkConfigState → Prop
  | .normal ev, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state ev cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directAddress4 rq, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.address4 rq) cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directSetIpv4Broadcasts bs, cs' =>
      cs' = { cs with broadcasts := bs, state := filterBroadcastArp (withBroadcasts c₀ bs) cs.state }
  | .directRequest6 t rq own' reports, cs' =>
      _root_.Link.Calls.Step (effectiveConfig c₀ cs) cs.state (.request t rq own' reports) cs'.state ∧
      cs'.broadcasts = cs.broadcasts ∧ cs'.address = cs.address
  | .directSetAddress address, cs' =>
      cs' = { cs with address, state := readdressed address.hw cs.state }
  | .directLearn4 address mac clock, cs' =>
      clock.val = cs.state.arp.clock ∧ cs' = { cs with state := taughtState cs.state address mac clock }

/-- Evolving Link `Machines.Rfc`: normal events keep exact `_root_.Link.Calls.rfc`
projections; direct configuration events emit zero Link-to-IP boundary items. -/
def linkConfigRfc (c₀ : _root_.Link.Calls.Config) :
    Machines.Rfc LinkConfigEv
      _root_.Link.Calls.Below _root_.Link.Calls.Up
      _root_.Link.Calls.Above _root_.Link.Calls.Down :=
  Machines.Rfc.ofSteps
    (fun cs => cs = linkConfigInit c₀)
    (LinkConfigStep c₀)
    (fun cs => _root_.Link.Calls.Done (effectiveConfig c₀ cs) cs.state)
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).below ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).above ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).up ev | _ => [])
    (fun | .normal ev => (_root_.Link.Calls.rfc c₀).down ev | _ => [])
    (fun
      | .normal ev => (_root_.Link.Calls.rfc c₀).time ev
      | .directRequest6 t _ _ _ => some t
      | _ => none)
    (controlOnly := fun _ b => (_root_.Link.Calls.rfc c₀).controlOnly [] b)
    (Defers := fun e => ∃ t, e = .normal (.deferred t))
    (Waits := fun d e => match d, e with
      | .normal d', .normal e' => (_root_.Link.Calls.rfc c₀).Waits d' e'
      | _, _ => False)

theorem linkConfigRuns_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {q : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = _root_.Link.Calls.State.initial c₀)
      (_root_.Link.Calls.Step c₀) l q) :
    Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (l.map LinkConfigEv.normal) ⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩ := by
  induction hrun with
  | nil h0 => subst h0; exact .nil rfl
  | snoc _ hstep ih =>
    rw [List.map_append, List.map_singleton]
    exact .snoc ih ⟨by simpa [effectiveConfig, withBroadcasts_self] using hstep, rfl, rfl⟩

theorem linkConfigRuns_append_normal {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q') :
    Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀)
      (l ++ es.map LinkConfigEv.normal) { cs with state := q' } := by
  induction hes with
  | nil h0 => subst h0; simpa using hrun
  | snoc _ hstep ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc]
    exact .snoc ih ⟨hstep, rfl, rfl⟩

theorem linkConfigKept_of_normal {c₀ : _root_.Link.Calls.Config}
    {l : List _root_.Link.Calls.Ev} {h : LinkCrossed}
    (hkept : Machines.Calls.Kept (_root_.Link.Calls.rfc c₀) linkReading l h) :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading (l.map LinkConfigEv.normal) h := by
  obtain ⟨q, hrun⟩ := hkept.allowed
  refine
    { allowed := ⟨⟨c₀.station.ipv4Broadcasts, .ofConfig c₀, q⟩, linkConfigRuns_of_normal hrun⟩
      below := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.below
      above := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, List.flatMap_map] using hkept.above
      up := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeUp, List.flatMap_map] using hkept.up
      down := by simpa [linkConfigRfc, Machines.Rfc.ofSteps, Machines.Rfc.madeDown, List.flatMap_map] using hkept.down }

theorem linkConfigKept_extend_normal {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {es : List _root_.Link.Calls.Ev}
    {cs : LinkConfigState} {q' : _root_.Link.Calls.State}
    {h xs : LinkCrossed}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs)
    (hes : Machines.Rfc.Runs (fun x => x = cs.state)
      (_root_.Link.Calls.Step (effectiveConfig c₀ cs)) es q')
    (hkept : Machines.Calls.Kept (linkConfigRfc c₀) linkReading l h)
    (hb : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).below =
      Machines.Calls.tookBelow linkReading h xs)
    (ha : es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).above =
      Machines.Calls.tookAbove linkReading h xs)
    (hu : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).up))
    (hd : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      (es.flatMap (_root_.Link.Calls.rfc (effectiveConfig c₀ cs)).down)) :
    Machines.Calls.Kept (linkConfigRfc c₀) linkReading
      (l ++ es.map LinkConfigEv.normal) (h ++ xs) := by
  have hb' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).below =
      Machines.Calls.tookBelow linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hb
  have ha' : (es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).above =
      Machines.Calls.tookAbove linkReading h xs := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using ha
  have hu' : List.Forall₂ linkReading.up (Machines.Calls.ups xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).up) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hu
  have hd' : List.Forall₂ linkReading.down (Machines.Calls.downs xs)
      ((es.map LinkConfigEv.normal).flatMap (linkConfigRfc c₀).down) := by
    simpa [linkConfigRfc, Machines.Rfc.ofSteps, _root_.Link.Calls.rfc, List.flatMap_map] using hd
  refine
    { allowed := ⟨{ cs with state := q' }, linkConfigRuns_append_normal hrun hes⟩
      below := by rw [List.flatMap_append, Machines.Calls.tookBelow_append, List.nil_append, hkept.below, hb']
      above := by rw [List.flatMap_append, Machines.Calls.tookAbove_append, List.nil_append, hkept.above, ha']
      up := by
        simp only [Machines.Calls.ups, Machines.Rfc.madeUp, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.up hu'
      down := by
        simp only [Machines.Calls.downs, Machines.Rfc.madeDown, List.filterMap_append, List.flatMap_append]
        exact forall₂_append hkept.down hd' }

theorem linkConfigRuns_clock_eq_latest {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    cs.state.arp.clock = (linkConfigRfc c₀).latest l := by
  induction hrun with
  | nil h0 => subst h0; rfl
  | @snoc log cs₁ cs₂ ev _ hstep ih =>
    rw [Machines.Calls.latest_append]
    cases ev with
    | normal e =>
      have hc := step_clock hstep.1
      have htime : (linkConfigRfc c₀).time (.normal e) =
          (_root_.Link.Calls.rfc (effectiveConfig c₀ cs₁)).time e := rfl
      cases ht : (_root_.Link.Calls.rfc (effectiveConfig c₀ cs₁)).time e with
      | none =>
        rw [ht] at hc
        simp only [Machines.Rfc.latest, htime, ht, Option.getD_none, Nat.max_zero]
        omega
      | some t =>
        rw [ht] at hc
        simp only [Machines.Rfc.latest, htime, ht, Option.getD_some, Nat.max_zero]
        omega
    | directAddress4 rq =>
      have hc : cs₂.state.arp.clock = cs₁.state.arp.clock := by
        have h := step_clock hstep.1
        simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using h
      have hlat : (linkConfigRfc c₀).latest [.directAddress4 rq] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directSetIpv4Broadcasts bs =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directSetIpv4Broadcasts bs] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directSetAddress address =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directSetAddress address] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directLearn4 address mac clock =>
      have hclk : cs₂.state.arp.clock = cs₁.state.arp.clock := by rw [hstep.2]; rfl
      have hlat : (linkConfigRfc c₀).latest [.directLearn4 address mac clock] = 0 := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega
    | directRequest6 t rq own' reports =>
      have hc : cs₁.state.arp.clock ≤ t ∧ cs₂.state.arp.clock = t := by
        have h := step_clock hstep.1
        simpa [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] using h
      have hlat : (linkConfigRfc c₀).latest [.directRequest6 t rq own' reports] = t := by
        simp [Machines.Rfc.latest, linkConfigRfc, Machines.Rfc.ofSteps]
      rw [hlat, ← ih]; omega

theorem linkConfigRuns_nsKind {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    LinkLayerProgress.NsKind cs.state.nd := by
  induction hrun with
  | nil h0 => subst h0; exact LinkLayerProgress.nsKind_nil rfl
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkLayerProgress.step_nsKind hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

theorem linkConfigRuns_ownNodup {c₀ : _root_.Link.Calls.Config}
    {l : List LinkConfigEv} {cs : LinkConfigState}
    (hrun : Machines.Rfc.Runs (fun x => x = linkConfigInit c₀) (LinkConfigStep c₀) l cs) :
    (cs.state.nd.own.map (·.address)).Nodup := by
  induction hrun with
  | nil h0 => subst h0; exact List.nodup_nil
  | @snoc _ _ _ ev _ hstep ih =>
    cases ev with
    | normal _ | directAddress4 _ | directRequest6 _ _ _ _ =>
      exact LinkLayerProgress.step_ownNodup hstep.1 ih
    | directSetIpv4Broadcasts _ | directSetAddress _ => rw [hstep]; exact ih
    | directLearn4 _ _ _ => rw [hstep.2]; exact ih

#print axioms isIpv4BroadcastBool_eq_true_iff
#print axioms broadcast4_iff_station_isIpv4Broadcast
#print axioms filterBroadcastArp_eq_self
#print axioms linkConfigRuns_of_normal
#print axioms linkConfigRuns_append_normal
#print axioms linkConfigKept_of_normal
#print axioms linkConfigKept_extend_normal
#print axioms linkConfigRuns_clock_eq_latest
#print axioms linkConfigRuns_nsKind
#print axioms linkConfigRuns_ownNodup

end StackGlue.Poll
