import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Effect

/-! # The host's readings after a size refusal's path reduction

A size refusal (`TooLarge(L)`, RFC 9293 section 3.7.1 MMS_S) that lowers a
connection's path limit adds IP's refusal `.sizeRefusal t L` and then
`.pathMtuReduced t L` to that connection's own log, then, when the SMSS fell,
the congestion record. `size_reduction_host_reads` extends `HostReads` over
those entries in any phase, as the ICMP path-reduction step does for `.icmp` +
`.pathMtuReduced` + `.congestion`, with IP's refusal in place of the ICMP
entry.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRecoverable
open TcpLayerTopDataOnTime (extendOwn)

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- The congestion record after the reduction, when there is one. -/
def sizeCongestionTail (t : Nat) (current : Option CongestionVars) : List (Entry Msg) :=
  current.toList.map (Entry.congestion t)

theorem sizeCongestionTail_neutral (t : Nat) (current : Option CongestionVars) :
    proj (sizeCongestionTail t current) = [] := by
  cases current <;> rfl

/-- The entries a size refusal's path reduction logs: IP's refusal, the
reduction, then the congestion record. -/
def sizeTagEntries (t limit : Nat) (current : Option CongestionVars) : List (Entry Msg) :=
  .sizeRefusal t limit :: .wire (.pathMtuReduced t limit) :: sizeCongestionTail t current

/-- The host-log tags of a size refusal's path reduction on the connection
`pair`: IP's refusal and the reduction, tagged with the pair as `toHostLog`
tags a `pathLimited` event, then the congestion record. -/
def sizeReductionHostTags (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat)
    (current : Option CongestionVars) : List (Tagged Msg) :=
  ⟨some pair, none, .entry (.sizeRefusal t limit)⟩ ::
  ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩ ::
    (sizeCongestionTail t current).map (fun entry => ⟨none, none, .entry entry⟩)

theorem sizeReductionHostTags_mem {pair : Lookup.Pair AddressesRoutes.Address} {t limit : Nat} {current : Option CongestionVars}
    {event : Tagged Msg} (member : event ∈ sizeReductionHostTags pair t limit current) :
    event = ⟨some pair, none, .entry (.sizeRefusal t limit)⟩ ∨
    event = ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩ ∨
      ∃ c, event = ⟨none, none, .entry (.congestion t c)⟩ := by
  cases current with
  | none =>
    simp only [sizeReductionHostTags, sizeCongestionTail, Option.toList_none, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second
    · exact Or.inl first
    · exact Or.inr (Or.inl second)
  | some c =>
    simp only [sizeReductionHostTags, sizeCongestionTail, Option.toList_some, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second | third
    · exact Or.inl first
    · exact Or.inr (Or.inl second)
    · exact Or.inr (Or.inr ⟨c, third⟩)

theorem sizeReductionHostTags_ev (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat)
    (current : Option CongestionVars) :
    (sizeReductionHostTags pair t limit current).map Tagged.ev =
      (sizeTagEntries t limit current).map Ev.entry := by
  cases current <;> rfl

theorem entries_map_entry (es : List (Entry Msg)) : entries (es.map Ev.entry) = es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [entries, ih]

theorem sizeReductionHostTags_entries (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat) (current : Option CongestionVars) :
    entries ((sizeReductionHostTags pair t limit current).map Tagged.ev) =
      sizeTagEntries t limit current := by
  rw [sizeReductionHostTags_ev, entries_map_entry]

theorem sizeTagEntries_snoc (t limit : Nat) (current : Option CongestionVars) :
    sizeTagEntries t limit current =
      [.sizeRefusal t limit] ++ [.wire (.pathMtuReduced t limit)] ++ sizeCongestionTail t current :=
  rfl

/-- The protocol events of the connection after the tags: the reduction is
appended, nothing else. -/
theorem sizeReduction_proj (log : List (Ev Msg)) (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat) (current : Option CongestionVars) :
    proj (entries (log ++ (sizeReductionHostTags pair t limit current).map Tagged.ev)) =
      proj (entries log) ++ [.pathMtuReduced t limit] := by
  rw [TcpLayerTopRecoverable.entries_append, sizeReductionHostTags_entries, sizeTagEntries_snoc,
    ← List.append_assoc, ← List.append_assoc, TcpLayerTopDataRfc.proj_append,
    sizeCongestionTail_neutral, List.append_nil, TcpLayerTopDataRfc.proj_append,
    TcpLayerTopDataRfc.proj_append]
  simp [proj, Entry.event?]

/-- The entries of a prefix of the tags: a prefix of `sizeTagEntries`. -/
theorem sizeTags_prefix_entries {pair : Lookup.Pair AddressesRoutes.Address} {t L : Nat}
    {current : Option CongestionVars} {ys : List (Tagged Msg)}
    (prefix_ : ys <+: sizeReductionHostTags pair t L current) :
    ∃ k, entries (ys.map Tagged.ev) = (sizeTagEntries t L current).take k := by
  refine ⟨ys.length, ?_⟩
  have same : ys = (sizeReductionHostTags pair t L current).take ys.length :=
    List.prefix_iff_eq_take.mp prefix_
  calc entries (ys.map Tagged.ev)
      = entries (((sizeReductionHostTags pair t L current).map Tagged.ev).take ys.length) := by
        conv => lhs; rw [same]
        rw [List.map_take]
    _ = (sizeTagEntries t L current).take ys.length := by
        rw [sizeReductionHostTags_ev, ← List.map_take, entries_map_entry]

theorem sizeCongestionTail_take_neutral (t : Nat) (current : Option CongestionVars) (k : Nat) :
    proj ((sizeCongestionTail t current).take k) = [] := by
  cases current with
  | none => cases k <;> rfl
  | some cv => cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

/-- A prefix of the entries a reduction logs has no protocol event or the
reduction alone. -/
theorem sizeTagEntries_take_proj (t L : Nat) (current : Option CongestionVars) (k : Nat) :
    proj ((sizeTagEntries t L current).take k) = [] ∨
      proj ((sizeTagEntries t L current).take k) = [.pathMtuReduced t L] := by
  rcases k with _ | _ | k
  · exact Or.inl rfl
  · exact Or.inl rfl
  · right
    change proj (.sizeRefusal t L :: .wire (.pathMtuReduced t L) ::
      (sizeCongestionTail t current).take k) = _
    have tail := sizeCongestionTail_take_neutral t current k
    unfold proj at tail ⊢
    rw [List.filterMap_cons, List.filterMap_cons, tail]
    rfl

theorem sizeTagEntries_take_lastCall {α : Type} (t L : Nat) (current : Option CongestionVars)
    (k : Nat) (f : UserCall → Option α) :
    lastCall ((sizeTagEntries t L current).take k) f = none := by
  rcases k with _ | _ | _ | k
  · rfl
  · rfl
  · rfl
  · cases current with
    | none => rfl
    | some cv => cases k <;> rfl

/-- A prefix of the tags leaves the record holding what it held. -/
theorem size_stateOf_prefix (pre : List (Inc Msg)) (c : Inc Msg) (t L : Nat)
    (current : Option CongestionVars) (aw : Option (Lookup.Awaits AddressesRoutes.Address))
    (ys : List (Tagged Msg)) (prefix_ : ys <+: sizeReductionHostTags c.pair t L current)
    (_nonempty : ys ≠ []) :
    stateOf (pre ++ [TcpLayerTopTimersTickReads.extendMany c (ys.map (·.ev))])
        (TcpLayerTopRecoverable.total pre + c.own.length + ys.length) aw =
      stateOf (pre ++ [c]) (TcpLayerTopRecoverable.total pre + c.own.length) aw := by
  obtain ⟨k, taken⟩ := sizeTags_prefix_entries prefix_
  let next := TcpLayerTopTimersTickReads.extendMany c (ys.map (·.ev))
  have length : TcpLayerTopRecoverable.total pre + c.own.length + ys.length =
      TcpLayerTopRecoverable.total pre + next.own.length := by
    simp [next, TcpLayerTopTimersTickReads.extendMany, Nat.add_assoc]
  change stateOf (pre ++ [next]) _ aw = _
  rw [length]
  unfold stateOf
  rw [TcpLayerTopRecoverable.current_last next pre, TcpLayerTopRecoverable.current_last c pre]
  have logRead : entries (next.carried ++ next.own) =
      entries (c.carried ++ c.own) ++ (sizeTagEntries t L current).take k := by
    change entries (c.carried ++ (c.own ++ ys.map (·.ev))) = _
    rw [← List.append_assoc, TcpLayerTopRecoverable.entries_append]
    change entries (c.carried ++ c.own) ++ entries (ys.map Tagged.ev) = _
    rw [taken]
  have endEq : ended (proj (entries (c.carried ++ c.own) ++ (sizeTagEntries t L current).take k)) =
      ended (proj (entries (c.carried ++ c.own))) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases sizeTagEntries_take_proj t L current k with none_ | one
    · rw [none_, List.append_nil]
    · rw [one]
      have fields := size_reduction_protocol_fields c.agreed (entries (c.carried ++ c.own))
        [] t L rfl
      rw [List.append_nil, TcpLayerTopDataRfc.proj_append] at fields
      exact fields.2.2.2.2.2.2.2.2.1
  have phaseEq : phase c.agreed
        (proj (entries (c.carried ++ c.own) ++ (sizeTagEntries t L current).take k)) =
      phase c.agreed (proj (entries (c.carried ++ c.own))) := by
    rw [TcpLayerTopDataRfc.proj_append]
    rcases sizeTagEntries_take_proj t L current k with none_ | one
    · rw [none_, List.append_nil]
    · rw [one]
      have fields := size_reduction_protocol_fields c.agreed (entries (c.carried ++ c.own))
        [] t L rfl
      rw [List.append_nil, TcpLayerTopDataRfc.proj_append] at fields
      exact fields.2.2.2.2.2.2.2.2.2.2.2
  have quietCalls {V : Type} (selector : UserCall → Option V) :
      lastCall (entries (next.carried ++ next.own)) selector =
        lastCall (entries (c.carried ++ c.own)) selector := by
    rw [logRead, lastCall_append, sizeTagEntries_take_lastCall]
    rfl
  have listensRead : listens (next.carried ++ next.own) = listens (c.carried ++ c.own) := by
    unfold listens
    rw [quietCalls]
  have activeRead : activeOpen (next.carried ++ next.own) = activeOpen (c.carried ++ c.own) := by
    unfold activeOpen
    rw [quietCalls]
  have agreedRead : next.agreed = c.agreed := rfl
  have pairRead : next.pair = c.pair := rfl
  dsimp only
  rw [logRead, endEq, agreedRead, phaseEq, listensRead, activeRead, pairRead]

/-- `HostReads` over a size refusal's path reduction of the live connection
`nm`, in any phase: its current incarnation `c` gains the reduction and the
congestion record, and is the same connection otherwise. The reduction and
its record are no user call and change no protocol state, so the record holds
what it held before them (`stateOf`) in every phase, including the first SYN
of an active OPEN (`Phase.start`). -/
theorem size_reduction_host_reads {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {init : List (Inc Msg)} {c : Inc Msg} (selected : cs nm = init ++ [c])
    (t limit : Nat) (current : Option CongestionVars)
    (logTime : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (notEnded : ended (proj (entries c.log)) = false)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (nextOk : (extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)).Ok
      (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (reopens : IncReopens (ownConfig cfgOf nm) secret tolPpm
      (init ++ [extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ (sizeReductionHostTags c.pair t limit current).map (HostEv.conn nm))
      (Function.update cs nm
        (init ++ [extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)]))
      cookies := by
  let tags := sizeReductionHostTags c.pair t limit current
  have sameInc : TcpLayerTopTimersTickReads.extendMany c (tags.map (·.ev)) =
      extendOwn c (tags.map Tagged.ev) := rfl
  have sameCs : TcpLayerTopTimersTickReads.csAppend cs nm init c (tags.map (·.ev)) =
      Function.update cs nm (init ++ [extendOwn c (tags.map Tagged.ev)]) := by
    funext n
    by_cases named : n = nm
    · subst n; simp [TcpLayerTopTimersTickReads.csAppend, sameInc]
    · simp [TcpLayerTopTimersTickReads.csAppend, named]
  rw [← sameCs]
  have logEq : entries (extendOwn c (tags.map Tagged.ev)).log =
      entries (c.log ++ tags.map Tagged.ev) := by
    change entries (c.carried ++ (c.own ++ tags.map Tagged.ev)) =
      entries ((c.carried ++ c.own) ++ tags.map Tagged.ev)
    rw [List.append_assoc]
  have q : proj (entries c.log ++ [.wire (.pathMtuReduced t limit)] ++ ([] : List (Entry Msg))) =
      proj (entries c.log) ++ [.pathMtuReduced t limit] := by
    rw [List.append_nil, TcpLayerTopDataRfc.proj_append]; rfl
  have fields := size_reduction_protocol_fields c.agreed (entries c.log) [] t limit rfl
  have record := hR.1 nm hnm
  have updated : TcpLayerTopTimersTickReads.csAppend cs nm init c (tags.map (·.ev)) nm =
      init ++ [TcpLayerTopTimersTickReads.extendMany c (tags.map (·.ev))] := by
    simp [TcpLayerTopTimersTickReads.csAppend]
  refine TcpLayerTopTimersTickReads.hostReads_append_entries hR hnm selected (t := t) tags logTime
    ?_ ?_ ?_ ?_ ?_ ?_ complete ?_ ?_ ?_ reopens
    (fun x hx en h => by rcases sizeReductionHostTags_mem hx with rfl | rfl | ⟨_, rfl⟩ <;> cases h)
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | rfl | ⟨_, rfl⟩
    · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
        ⟨fun _ _ _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim, trivial⟩⟩
    · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
        ⟨fun _ _ _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim, trivial⟩⟩
    · exact ⟨fun _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim,
        fun eq => Bool.noConfusion eq,
        ⟨fun _ _ _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim, trivial⟩⟩
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | rfl | ⟨_, rfl⟩ <;> rfl
  · intro event member _ _
    rcases sizeReductionHostTags_mem member with rfl | rfl | ⟨_, rfl⟩ <;> trivial
  · intro ended_
    exfalso
    have endRead : ended (proj (entries c.log) ++ [.pathMtuReduced t limit]) =
        ended (proj (entries c.log)) := by
      rw [← q]; exact fields.2.2.2.2.2.2.2.2.1
    change ended (proj (entries (extendOwn c (tags.map Tagged.ev)).log)) = true at ended_
    rw [logEq, sizeReduction_proj, endRead, notEnded] at ended_
    cases ended_
  · intro ys prefix_ nonempty p member
    rwa [size_stateOf_prefix init c t limit current _ ys prefix_ nonempty] at member
  · intro x member u
    rcases sizeReductionHostTags_mem member with rfl | rfl | ⟨_, rfl⟩ <;> intro h <;> cases h
  · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
    change (sndState c.agreed (proj (entries (extendOwn c (tags.map Tagged.ev)).log))).iss =
      (sndState c.agreed (proj (entries c.log))).iss
    rw [logEq, sizeReduction_proj, ← q]
    exact congrArg SndState.iss fields.1
  · refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := tags.map Tagged.ev)
      selected updated record rfl rfl rfl rfl rfl ?_ complete ?_ ?_ nextOk
    · intro rx more member
      rw [sizeReductionHostTags_entries] at member
      rcases List.mem_cons.mp member with same | member
      · cases same
      rcases List.mem_cons.mp member with same | rest
      · cases same
      · cases current with
        | none => cases rest
        | some cv =>
          simp only [sizeCongestionTail, Option.toList_some, List.map_cons, List.map_nil,
            List.mem_cons, List.not_mem_nil, or_false] at rest
          cases rest
    · intro i donor x stamp y outside found closes _
      rw [List.getElem?_append_right outside] at found
      obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
      obtain ⟨_, rfl⟩ := HostEv.conn.inj same
      rcases sizeReductionHostTags_mem present with rfl | rfl | ⟨_, rfl⟩ <;> cases closes
    · intro i n
      by_cases named : n = nm
      · subst n
        rw [updated, selected]
        apply TcpLayerTopTimersTickReads.current_key_extendMany
        have flat := congrArg List.length record.ownEvents
        rw [selected] at flat
        have length : (subLog nm L).length =
            TcpLayerTopRecoverable.total init + c.own.length := by
          simpa [TcpLayerTopRecoverable.total] using flat
        rw [← length]
        exact TcpLayerTopRecoverable.subLog_take_length_le nm L i
      · simp [TcpLayerTopTimersTickReads.csAppend, named]


end TcpLayerSizeRefusal
