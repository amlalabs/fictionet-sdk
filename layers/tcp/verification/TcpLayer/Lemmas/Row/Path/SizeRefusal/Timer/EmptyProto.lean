import TcpLayer.Lemmas.Row.Path.SizeRefusal.Timer.ReadingPathLimit
import RfcFormTcpHeldReadingsBase
import RfcFormTcpUniqTags

/-! # The path limit a size refusal reads, when the current log has no protocol event

`lowersPath_reading_eq` covers a current log with protocol events. A live
connection log with none is, for a row that holds a TCB, an active OPEN
whose SYN has not gone yet. An active OPEN is its record's first event
(`OpenFirst`), so such a log is the record's only log
(`single_of_open_in_last`) and the record has no protocol event
(`noProtocol_of_single`). Every reading then reads the record as one log
holding all of it (`recReads_no_protocol`), so `lowersPath` reads the same
under every reading (`lowersPath_no_protocol_eq`,
`lowersPath_hostReads_eq_empty`).
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {Message : Type}

/-- A record with no protocol event: `lowersPath` reads the same under any
two readings. -/
theorem lowersPath_no_protocol_eq {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} (lcfg : LocalConfig)
    {cs₁ cs₂ : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (reads₁ : RecReads cfgOf secret tolPpm cfg (subLog nm pre) (cs₁ nm) s₁ h₁)
    (reads₂ : RecReads cfgOf secret tolPpm cfg (subLog nm pre) (cs₂ nm) s₂ h₂)
    (noProtocol : proj (entries ((subLog nm pre).map Tagged.ev)) = [])
    (pair : Lookup.Pair Address) (limit : Nat) :
    lowersPath lcfg cs₁ pre nm pair limit = lowersPath lcfg cs₂ pre nm pair limit := by
  obtain ⟨c, one₁, -, carried₁, own₁⟩ := Uniq.recReads_no_protocol reads₁ noProtocol
  obtain ⟨d, one₂, -, carried₂, own₂⟩ := Uniq.recReads_no_protocol reads₂ noProtocol
  have e₁ : current (cs₁ nm) (subLog nm pre).length = some (c, c.carried ++ c.own) := by
    rw [length_eq_own_sum reads₁]; exact current_total _ (by rw [one₁]; rfl)
  have e₂ : current (cs₂ nm) (subLog nm pre).length = some (d, d.carried ++ d.own) := by
    rw [length_eq_own_sum reads₂]; exact current_total _ (by rw [one₂]; rfl)
  unfold lowersPath
  rw [e₁, e₂, carried₁, carried₂, own₁, own₂]

/-- A reading with one log, which has no protocol event: the record has none. -/
theorem noProtocol_of_single {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)} {c : Inc Message}
    {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl [c] s h) (empty : c.proto = []) :
    proj (entries (tl.map Tagged.ev)) = [] := by
  rw [reads.ownEvents]
  have flat := Uniq.proj_entries_flatten [c]
  rw [flat]
  have split := Uniq.proto_eq_carried_append_pevs c
  rw [empty] at split
  have pe : Uniq.pevs c = [] := (List.append_eq_nil_iff.mp split.symm).2
  simp [pe]

/-- An event of a log after a reading's first sits at a position of the
record past the first log's own events. -/
private theorem later_own_index {tl : List (Tagged Message)} {c₀ : Inc Message}
    {rest : List (Inc Message)} (events : tl.map Tagged.ev = ((c₀ :: rest).map fun c => c.own).flatten)
    {z : Inc Message} (member : z ∈ rest) {e : Ev Message} (inOwn : e ∈ z.own) :
    ∃ i x, c₀.own.length ≤ i ∧ tl[i]? = some x ∧ x.ev = e := by
  have inRest : e ∈ (rest.map fun c => c.own).flatten :=
    List.mem_flatten.mpr ⟨z.own, List.mem_map.mpr ⟨z, member, rfl⟩, inOwn⟩
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp inRest
  have whole : (tl.map Tagged.ev)[c₀.own.length + j]? = some e := by
    rw [events, List.map_cons, List.flatten_cons, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left]
    exact atJ
  rw [List.getElem?_map] at whole
  cases atT : tl[c₀.own.length + j]? with
  | none => rw [atT] at whole; cases whole
  | some x =>
    rw [atT] at whole
    exact ⟨_, x, Nat.le_add_right _ _, atT, Option.some.inj whole⟩

/-- With OPEN calls first, a reading with more than one log has no OPEN
event among the own events of any log after its first. -/
theorem no_open_after_first {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)} {c₀ : Inc Message}
    {rest : List (Inc Message)} {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl (c₀ :: rest) s h)
    (openFirst : Uniq.OpenFirst tl) (passiveFirst : Uniq.PassiveFirst tl)
    (ownFirst : c₀.own ≠ [])
    {z : Inc Message} (member : z ∈ rest) {e : Ev Message} (inOwn : e ∈ z.own) :
    e.isOpen = false := by
  obtain ⟨i, x, past, atT, same⟩ := later_own_index reads.ownEvents member inOwn
  have positive : 0 < c₀.own.length := List.length_pos_of_ne_nil ownFirst
  cases hopen : e.isOpen with
  | false => rfl
  | true =>
    exfalso
    have zero : i = 0 := by
      obtain ⟨c, -, tag⟩ := reads.2.2.2.2.2.2.2.1 i x atT
      have fits := tag.2.2.2
      cases e with
      | entry en =>
        cases en with
        | user t call =>
          cases call with
          | openActive la b r =>
            cases hop : x.opens with
            | none => rw [hop, same] at fits; simp [OpensOk, Ev.openCall] at fits
            | some op => exact openFirst i x t la b r op atT same hop
          | openPassive la => exact passiveFirst i x t la atT same
          | _ => simp [Ev.isOpen] at hopen
        | _ => simp [Ev.isOpen] at hopen
      | _ => simp [Ev.isOpen] at hopen
    omega

/-- A reading whose last log owns an OPEN event has that log only. -/
theorem single_of_open_in_last {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)} {xs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl xs s h)
    (openFirst : Uniq.OpenFirst tl) (passiveFirst : Uniq.PassiveFirst tl)
    {c : Inc Message} (last : xs.getLast? = some c)
    {e : Ev Message} (inOwn : e ∈ c.own) (isOpen : e.isOpen = true) : xs = [c] := by
  obtain ⟨⟨c₀, rest, rfl, -, carried₀⟩, linked, -⟩ := reads
  cases rest with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at last
    rw [last]
  | cons d rest' =>
    exfalso
    have reads' := reads
    -- the first log is not the last, so it ended and owns protocol events
    have at0 : (c₀ :: d :: rest')[0]? = some c₀ := rfl
    have closed := Uniq.ended_of_lt_pred linked at0 (by simp)
    have protoNe := Uniq.proto_ne_nil_of_ended closed
    have ownFirst : c₀.own ≠ [] := by
      intro empty
      apply protoNe
      rw [Uniq.proto_eq_carried_append_pevs, carried₀]
      simp [Uniq.pevs, empty, entries, proj]
    have member : c ∈ d :: rest' := by
      have := List.mem_of_getLast? last
      rcases List.mem_cons.mp this with same | inside
      · -- the last of a list with two or more entries is not its head
        subst same
        have lastTail : (d :: rest').getLast? = some c := by
          rw [List.getLast?_cons_cons] at last; exact last
        exact List.mem_of_getLast? lastTail
      · exact inside
    have := no_open_after_first reads' openFirst passiveFirst ownFirst member inOwn
    rw [isOpen] at this
    cases this

/-- Every reading agrees on `lowersPath` with a reading whose current log
has not ended and either has protocol events or owns an OPEN event (an
active or passive OPEN whose first segment has not gone), given OPEN calls
first. -/
theorem lowersPath_hostReads_eq_any {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg pre cs cookies)
    (reads' : HostReads cfgOf secret tolPpm cfg pre cs' cookies)
    (named : nm ∈ names pre)
    (clean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    (openFirst : Uniq.OpenFirst (subLog nm pre)) (passiveFirst : Uniq.PassiveFirst (subLog nm pre))
    {c : Inc Message} (last : (cs nm).getLast? = some c)
    (live : ended c.proto = false)
    (started : c.proto ≠ [] ∨ ∃ e ∈ c.own, e.isOpen = true)
    (pair : Lookup.Pair Address) (limit : Nat) :
    lowersPath (cfgOf secret) cs pre nm pair limit =
      lowersPath (cfgOf secret) cs' pre nm pair limit := by
  by_cases busy : c.proto = []
  · obtain ⟨e, inOwn, isOpen⟩ := started.resolve_left (fun ne => ne busy)
    have one := single_of_open_in_last (reads.1 nm named) openFirst passiveFirst last inOwn isOpen
    have readsOne : RecReads cfgOf secret tolPpm cfg (subLog nm pre) [c] _ _ := by
      rw [← one]; exact reads.1 nm named
    exact lowersPath_no_protocol_eq _ (reads.1 nm named) (reads'.1 nm named)
      (noProtocol_of_single readsOne busy) pair limit
  · exact lowersPath_hostReads_eq reads reads' named clean listenClean last live busy pair limit

end TcpLayerSizeRefusal
