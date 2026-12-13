import TcpLayer.Lemmas.Data.General.Go.Reads.Append
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Checks
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Effect

/-! # The host's readings after a size refusal's path reduction

A size refusal (`TooLarge(L)`, RFC 9293 section 3.7.1 MMS_S) that lowers a
connection's path limit adds `.pathMtuReduced t L` to that connection's own
log, then, when the SMSS fell, the congestion record. `size_reduction_host_reads`
extends `HostReads` over those entries, as the ICMP path-reduction step does
for `.icmp` + `.pathMtuReduced` + `.congestion`, without the ICMP entry.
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

/-- The host-log tags of a size refusal's path reduction on the connection
`pair`: the reduction, tagged with the pair as `toHostLog` tags a `pathLimited`
event, then the congestion record. -/
def sizeReductionHostTags (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat)
    (current : Option CongestionVars) : List (Tagged Msg) :=
  ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩ ::
    (sizeCongestionTail t current).map (fun entry => ⟨none, none, .entry entry⟩)

theorem sizeReductionHostTags_mem {pair : Lookup.Pair AddressesRoutes.Address} {t limit : Nat} {current : Option CongestionVars}
    {event : Tagged Msg} (member : event ∈ sizeReductionHostTags pair t limit current) :
    event = ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩ ∨
      ∃ c, event = ⟨none, none, .entry (.congestion t c)⟩ := by
  cases current with
  | none =>
    simp only [sizeReductionHostTags, sizeCongestionTail, Option.toList_none, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at member
    exact Or.inl member
  | some c =>
    simp only [sizeReductionHostTags, sizeCongestionTail, Option.toList_some, List.map_cons,
      List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with first | second
    · exact Or.inl first
    · exact Or.inr ⟨c, second⟩

theorem sizeReductionHostTags_entries (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat) (current : Option CongestionVars) :
    entries ((sizeReductionHostTags pair t limit current).map Tagged.ev) =
      .wire (.pathMtuReduced t limit) :: sizeCongestionTail t current := by
  cases current <;> rfl

/-- The protocol events of the connection after the tags: the reduction is
appended, nothing else. -/
theorem sizeReduction_proj (log : List (Ev Msg)) (pair : Lookup.Pair AddressesRoutes.Address) (t limit : Nat) (current : Option CongestionVars) :
    proj (entries (log ++ (sizeReductionHostTags pair t limit current).map Tagged.ev)) =
      proj (entries log) ++ [.pathMtuReduced t limit] := by
  rw [TcpLayerTopRecoverable.entries_append, sizeReductionHostTags_entries]
  rw [show (Entry.wire (.pathMtuReduced t limit) :: sizeCongestionTail t current : List (Entry Msg)) =
      [.wire (.pathMtuReduced t limit)] ++ sizeCongestionTail t current from rfl,
    ← List.append_assoc, TcpLayerTopDataRfc.proj_append, sizeCongestionTail_neutral,
    List.append_nil, TcpLayerTopDataRfc.proj_append]
  rfl

/-- `HostReads` over a size refusal's path reduction of the live connection
`nm`: its current incarnation `c` gains the reduction and the congestion
record, and is the same connection otherwise. -/
theorem size_reduction_host_reads {cookies : Option TcpProtoSpec.Cookie.Tag} {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Msg)} {cs : Nat → List (Inc Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {init : List (Inc Msg)} {c : Inc Msg} (selected : cs nm = init ++ [c])
    (t limit : Nat) (current : Option CongestionVars)
    (logTime : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (notEnded : ended (proj (entries c.log)) = false)
    (started : phase c.agreed (proj (entries c.log)) ≠ .start)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (nextOk : (extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)).Ok
      cfgOf secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (reopens : IncReopens cfgOf secret tolPpm
      (init ++ [extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)])) :
    HostReads cfgOf secret tolPpm cfg
      (L ++ (sizeReductionHostTags c.pair t limit current).map (HostEv.conn nm))
      (Function.update cs nm
        (init ++ [extendOwn c ((sizeReductionHostTags c.pair t limit current).map Tagged.ev)]))
      cookies := by
  let tags := sizeReductionHostTags c.pair t limit current
  have prefixLive (j : Nat) :
      ended (proj (entries (c.log ++ (tags.map Tagged.ev).take j))) = false ∧
        phase c.agreed (proj (entries (c.log ++ (tags.map Tagged.ev).take j))) ≠ .start := by
    have shape : (tags.map Tagged.ev).take j = [] ∨
        ∃ k, (tags.map Tagged.ev).take j =
          ((sizeReductionHostTags c.pair t limit current).map Tagged.ev).take (k + 1) := by
      cases j with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨k, rfl⟩
    rcases shape with empty | ⟨k, taken⟩
    · rw [empty, List.append_nil]
      exact ⟨notEnded, started⟩
    · have entriesTaken : entries ((tags.map Tagged.ev).take j) =
          .wire (.pathMtuReduced t limit) :: (sizeCongestionTail t current).take k := by
        rw [taken]
        cases current with
        | none => cases k <;> rfl
        | some cv => cases k with
          | zero => rfl
          | succ k => cases k <;> rfl
      have neutral : proj ((sizeCongestionTail t current).take k) = [] := by
        cases current with
        | none => cases k <;> rfl
        | some cv => cases k with
          | zero => rfl
          | succ k => cases k <;> rfl
      rw [TcpLayerTopRecoverable.entries_append, entriesTaken,
        show (Entry.wire (.pathMtuReduced t limit) :: (sizeCongestionTail t current).take k :
            List (Entry Msg)) =
          [.wire (.pathMtuReduced t limit)] ++ (sizeCongestionTail t current).take k from rfl,
        ← List.append_assoc]
      obtain ⟨_, _, _, _, _, _, _, _, endEq, _, _, phaseEq⟩ :=
        size_reduction_protocol_fields c.agreed (entries c.log)
          ((sizeCongestionTail t current).take k) t limit neutral
      exact ⟨endEq.trans notEnded, fun atStart => started (phaseEq.symm.trans atStart)⟩
  refine TcpLayerTopDataGeneralGoReadsAppend.hostReads_append_live hR
    (notRebuilt := fun x hx en h => by
      rcases sizeReductionHostTags_mem hx with rfl | ⟨_, rfl⟩ <;> cases h)
    hnm selected (t := t) (xs := tags) (by simp [tags, sizeReductionHostTags])
    logTime ?_ ?_ ?_ ?_ ?_ ?_ (fun j _ => prefixLive j) complete ?_ ?_ reopens
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | ⟨_, rfl⟩ <;> rfl
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | ⟨_, rfl⟩
    · exact ⟨fun _ eq => Option.some.inj eq.symm, fun _ => rfl,
        ⟨fun _ _ _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim, trivial⟩⟩
    · exact ⟨fun _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim,
        fun eq => Bool.noConfusion eq,
        ⟨fun _ _ _ eq => (TcpLayerTopHandshakeArriveIcmpEnd.emptyOptionNotSome eq).elim, trivial⟩⟩
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | ⟨_, rfl⟩ <;> rfl
  · intro event member
    rcases sizeReductionHostTags_mem member with rfl | ⟨_, rfl⟩ <;> rfl
  · intro first hfirst
    simp only [tags, sizeReductionHostTags, List.head?_cons, Option.some.injEq] at hfirst
    subst first
    trivial
  · intro event member _ _
    rcases sizeReductionHostTags_mem (List.mem_of_mem_tail member) with rfl | ⟨_, rfl⟩ <;> trivial
  · apply TcpLayerTopRecoverable.HandoffIssChange.of_eq
    have logEq : entries (extendOwn c (tags.map Tagged.ev)).log =
        entries (c.log ++ tags.map Tagged.ev) := by
      change entries (c.carried ++ (c.own ++ tags.map Tagged.ev)) =
        entries ((c.carried ++ c.own) ++ tags.map Tagged.ev)
      rw [List.append_assoc]
    change (sndState c.agreed (proj (entries (extendOwn c (tags.map Tagged.ev)).log))).iss =
      (sndState c.agreed (proj (entries c.log))).iss
    rw [logEq, sizeReduction_proj]
    have fields := size_reduction_protocol_fields c.agreed (entries c.log) [] t limit rfl
    have q : proj (entries c.log ++ [.wire (.pathMtuReduced t limit)] ++ ([] : List (Entry Msg))) =
        proj (entries c.log) ++ [.pathMtuReduced t limit] := by
      rw [List.append_nil, TcpLayerTopDataRfc.proj_append]; rfl
    rw [← q]
    exact congrArg SndState.iss fields.1
  · have record := hR.1 nm hnm
    have updated : Function.update cs nm
        (init ++ [extendOwn c (tags.map Tagged.ev)]) nm =
        init ++ [extendOwn c (tags.map Tagged.ev)] := Function.update_self _ _ _
    refine TcpLayerTopRecoverable.incOk_extendOwn_no_receive (evs := tags.map Tagged.ev)
      selected updated record rfl rfl rfl rfl rfl ?_
      complete ?_ ?_ nextOk
    · intro rx more member
      rw [sizeReductionHostTags_entries] at member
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
      rcases sizeReductionHostTags_mem present with rfl | ⟨_, rfl⟩ <;> cases closes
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
      · simp [named]

end TcpLayerSizeRefusal
