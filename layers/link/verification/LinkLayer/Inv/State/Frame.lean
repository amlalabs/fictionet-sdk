import LinkLayer.Inv.State.Frame.Conf
import LinkLayer.Inv.State.Frame.Arp
import LinkLayer.Inv.State.Frame.Owed
import LinkLayer.Inv.State.Frame.Own
import LinkLayer.Inv.State.Frame.Cache
import LinkLayer.Inv.State.Frame.Nd

/-! # Frame lemma for `StateInv`

`Fld` names every field of `LinkLayerState.StateInv`, by group: each group
(`ConfFld`, `ArpFld`, `OwedFld`, `OwnFld`, `CacheFld`, `NdFld`, one file each
under `Frame/`) collects fields that read the same parts. `inv_iff` checks in
both directions that the fields' `holds` are exactly `StateInv`.

`inv_frame`: a step names the native `Part`s and RFC-state `SpecPart`s it
changes and proves only the fields that read one of them; every other field
is carried from the old state. `inv_frame_groups` takes the touched fields
group by group. -/

open LinkLayerState LinkRecord

set_option autoImplicit false
open PartFrame

namespace LinkStateFrame

/-- One field of `StateInv`, by group. -/
inductive Fld where
  | conf (f : ConfFld)
  | arp (f : ArpFld)
  | owed (f : OwedFld)
  | own (f : OwnFld)
  | cache (f : CacheFld)
  | nd (f : NdFld)
  deriving DecidableEq, Repr

/-- Each field's exact statement in `StateInv`. -/
def Fld.holds : Fld → _root_.Link.Calls.Config → ArrayLink → _root_.Link.Calls.State → Prop
  | .conf f, c, s, q => f.holds c s q
  | .arp f, c, s, q => f.holds c s q
  | .owed f, c, s, q => f.holds c s q
  | .own f, c, s, q => f.holds c s q
  | .cache f, c, s, q => f.holds c s q
  | .nd f, c, s, q => f.holds c s q

/-- The `Part`s of the native record that each field reads. -/
def Fld.reads : Fld → List Part
  | .conf f => f.reads
  | .arp f => f.reads
  | .owed f => f.reads
  | .own f => f.reads
  | .cache f => f.reads
  | .nd f => f.reads

/-- The `SpecPart`s of the RFC state that each field reads. -/
def Fld.specReads : Fld → List SpecPart
  | .conf f => f.specReads
  | .arp f => f.specReads
  | .owed f => f.specReads
  | .own f => f.specReads
  | .cache f => f.specReads
  | .nd f => f.specReads

/-- Whether `f` reads a part in `changed` or `specChanged`. -/
def Fld.Touched (f : Fld) (changed : List Part) (specChanged : List SpecPart) : Bool :=
  touched f.reads f.specReads changed specChanged

theorem inv_iff (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State) :
    StateInv c s q ↔ ∀ f : Fld, f.holds c s q := by
  constructor
  · intro h f
    cases f with
    | conf f => exact ConfFld.ofInv h f
    | arp f => exact ArpFld.ofInv h f
    | owed f => exact OwedFld.ofInv h f
    | own f => exact OwnFld.ofInv h f
    | cache f => exact CacheFld.ofInv h f
    | nd f => exact NdFld.ofInv h f
  · intro h
    exact
      { medium := h (.conf .medium)
        device_mtu_eq := h (.conf .deviceMtuEq)
        station_device_mtu_eq := h (.conf .stationDeviceMtuEq)
        device_mtu_bounds := h (.conf .deviceMtuBounds)
        configured_mtu_bound := h (.conf .configuredMtuBound)
        station_hrd := h (.conf .stationHrd)
        station_hw := h (.conf .stationHw)
        station_mac := h (.conf .stationMac)
        station_active := h (.conf .stationActive)
        station_promisc := h (.conf .stationPromisc)
        station_timeout := h (.conf .stationTimeout)
        station_broadcasts := h (.conf .stationBroadcasts)
        keep_ms_eq := h (.conf .keepMsEq)
        unreachable_eq := h (.conf .unreachableEq)
        unreachable_pos := h (.conf .unreachablePos)
        transmits_eq := h (.conf .transmitsEq)
        dad_one := h (.conf .dadOne)
        enhancedDad_c := h (.conf .enhancedDadC)
        timerSlack_eq := h (.conf .timerSlackEq)
        bareIp_false := h (.conf .bareIpFalse)
        maxAddrs4_eq := h (.conf .maxAddrs4Eq)
        maxAddrs6_eq := h (.conf .maxAddrs6Eq)
        maxRouters_eq := h (.conf .maxRoutersEq)
        maxOwedUp_eq := h (.conf .maxOwedUpEq)
        upward_notices_le := h (.conf .upwardNoticesLe)
        maxResolutionOwedUp_eq := h (.conf .maxResolutionOwedUpEq)
        supportsLifetimes_eq := h (.conf .supportsLifetimesEq)
        answerOnlyKnownNs_eq := h (.conf .answerOnlyKnownNsEq)
        allowClaimEviction_eq := h (.conf .allowClaimEvictionEq)
        clock_eq := h (.arp .clockEq)
        addrs4_len := h (.arp .addrs4Len)
        addrs4_nodup := h (.arp .addrs4Nodup)
        addrs4_perm := h (.arp .addrs4Perm)
        nb_nodup := h (.arp .nbNodup)
        nb_unfailed := h (.arp .nbUnfailed)
        nb_resolved_in_table := h (.arp .nbResolvedInTable)
        table_pro := h (.arp .tablePro)
        table_nodup := h (.arp .tableNodup)
        asked_bound := h (.arp .askedBound)
        asked_spacing := h (.arp .askedSpacing)
        nb_asked_le := h (.arp .nbAskedLe)
        nb_empty_cleared := h (.arp .nbEmptyCleared)
        arp_due_bound := h (.arp .arpDueBound)
        nb_want_unicast := h (.arp .nbWantUnicast)
        nb_arp_unresolved_wanted := h (.arp .nbArpUnresolvedWanted)
        nb_arp_attempts := h (.arp .nbArpAttempts)
        nb_arp_counted := h (.arp .nbArpCounted)
        nb_hold_ends := h (.arp .nbHoldEnds)
        nb_arp_waiting := h (.arp .nbArpWaiting)
        nb_arp_cooldown := h (.arp .nbArpCooldown)
        nb_used_bound := h (.arp .nbUsedBound)
        nb_hint_valid := h (.arp .nbHintValid)
        owed_start_lt := h (.owed .owedStartLt)
        owed_len_le := h (.owed .owedLenLe)
        deferred_le := h (.owed .deferredLe)
        deferred_last := h (.owed .deferredLast)
        last_deferral_le := h (.owed .lastDeferralLe)
        prior_deferral_lt := h (.owed .priorDeferralLt)
        deferrals_rel := h (.owed .deferralsRel)
        deferred_now_fresh := h (.owed .deferredNowFresh)
        owed_arp_rel := h (.owed .owedArpRel)
        owed_nd_rel := h (.owed .owedNdRel)
        owed_up_start_lt := h (.owed .owedUpStartLt)
        owed_up_len_le := h (.owed .owedUpLenLe)
        owed_up_eq := h (.owed .owedUpEq)
        ipv6_enabled := h (.own .ipv6Enabled)
        own_len_le := h (.own .ownLenLe)
        own_nonzero := h (.own .ownNonzero)
        own_nodup := h (.own .ownNodup)
        own_eq := h (.own .ownEq)
        dups_mem := h (.own .dupsMem)
        dups_false := h (.own .dupsFalse)
        own_dad_inv := h (.own .ownDadInv)
        own_refused_inv := h (.own .ownRefusedInv)
        own_nonce_inv := h (.own .ownNonceInv)
        resolution_serial_eq := h (.cache .resolutionSerialEq)
        resolution_serial_nonzero := h (.cache .resolutionSerialNonzero)
        cache_tokens := h (.cache .cacheTokens)
        cache_nodup := h (.cache .cacheNodup)
        cache_nonmcast := h (.cache .cacheNonmcast)
        cache_eq := h (.cache .cacheEq)
        cache_fields := h (.cache .cacheFields)
        cache_failed := h (.cache .cacheFailed)
        nd_cooldown := h (.cache .ndCooldown)
        owedNs_perm := h (.cache .owedNsPerm)
        nsTimes_bound := h (.cache .nsTimesBound)
        ns_unheld_le := h (.cache .nsUnheldLe)
        ns_sourced := h (.cache .nsSourced)
        cache_spaced_le_since := h (.cache .cacheSpacedLeSince)
        retransChangedAt_le := h (.cache .retransChangedAtLe)
        routers_nodup := h (.nd .routersNodup)
        routers_eq := h (.nd .routersEq)
        routers_fields := h (.nd .routersFields)
        router_told := h (.nd .routerTold)
        router_places := h (.nd .routerPlaces)
        router_next := h (.nd .routerNext)
        dests_nodup := h (.nd .destsNodup)
        dests_nonmcast := h (.nd .destsNonmcast)
        dest_next_lt := h (.nd .destNextLt)
        dests_eq := h (.nd .destsEq)
        vars_eq := h (.nd .varsEq)
        mtu_bounds := h (.nd .mtuBounds)
        retrans_bounds := h (.nd .retransBounds)
        reachable_bounds := h (.nd .reachableBounds)
        enabled_eq := h (.nd .enabledEq)
        enabled_inv := h (.nd .enabledInv)
        rs_len := h (.nd .rsLen)
        rs_last := h (.nd .rsLast)
        rs_solicit_at := h (.nd .rsSolicitAt)
        rs_asked := h (.nd .rsAsked)
        due_bound := h (.nd .dueBoundFld)
        random := h (.nd .random)
        nonces := h (.nd .nonces) }

/-- A field holds after a step that keeps every part it reads. -/
theorem Fld.frame (f : Fld) {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (ha : LinkAgree f.reads s s') (hq : SpecAgree f.specReads q q')
    (h : f.holds c s q) : f.holds c s' q' := by
  cases f with
  | conf f => exact ConfFld.frame f (c := c) ha hq h
  | arp f => exact ArpFld.frame f (c := c) ha hq h
  | owed f => exact OwedFld.frame f (c := c) ha hq h
  | own f => exact OwnFld.frame f (c := c) ha hq h
  | cache f => exact CacheFld.frame f (c := c) ha hq h
  | nd f => exact NdFld.frame f (c := c) ha hq h

/-- Frame theorem for `StateInv`: a step that changes only the native parts
`changed` and the RFC-state parts `specChanged` keeps every field that reads
none of them. -/
theorem inv_frame {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (h : StateInv c s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (rest : ∀ f : Fld, f.Touched changed specChanged = true → f.holds c s' q') :
    StateInv c s' q' := by
  refine (inv_iff c s' q').2 fun f => ?_
  cases ht : f.Touched changed specChanged with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched_parts ht p hp))
      (fun p hp => specSame p (untouched_spec ht p hp)) ((inv_iff c s q).1 h f)

/-- `inv_frame` with the touched fields given group by group. -/
theorem inv_frame_groups {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State}
    (h : StateInv c s q) (changed : List Part) (specChanged : List SpecPart)
    (same : ∀ p, p ∉ changed → p.Same s s')
    (specSame : ∀ p, p ∉ specChanged → p.Same q q')
    (restConf : ∀ f : ConfFld, f.Touched changed specChanged = true → f.holds c s' q')
    (restArp : ∀ f : ArpFld, f.Touched changed specChanged = true → f.holds c s' q')
    (restOwed : ∀ f : OwedFld, f.Touched changed specChanged = true → f.holds c s' q')
    (restOwn : ∀ f : OwnFld, f.Touched changed specChanged = true → f.holds c s' q')
    (restCache : ∀ f : CacheFld, f.Touched changed specChanged = true → f.holds c s' q')
    (restNd : ∀ f : NdFld, f.Touched changed specChanged = true → f.holds c s' q') :
    StateInv c s' q' := by
  refine inv_frame h changed specChanged same specSame fun f hf => ?_
  cases f with
  | conf f => exact restConf f hf
  | arp f => exact restArp f hf
  | owed f => exact restOwed f hf
  | own f => exact restOwn f hf
  | cache f => exact restCache f hf
  | nd f => exact restNd f hf

end LinkStateFrame
