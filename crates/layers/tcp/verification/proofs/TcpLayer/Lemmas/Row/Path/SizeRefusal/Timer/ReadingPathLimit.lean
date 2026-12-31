import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import RfcFormTcpUniqProtoAlign

/-! # The path limit a size refusal reads is the same under every reading

`PathLimitOk` asks `sizeRefusalOk` under every reading `cs'` of the host log,
and `lowersPath` reads the connection's path limit from the reading's current
connection log. For a record whose current log, as one reading with clean
reopens and LISTEN starts reads it, has protocol events and has not ended,
every reading of the same record ends with a log whose protocol events are
the same up to the carried reopened SYN (`ProtoRel`, `recReads_proto_align_at`).
The path limit reads only path-MTU events, so it is the same, and so is
`lowersPath` (`lowersPath_reading_eq`, `lowersPath_hostReads_eq`).
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

variable {Message : Type}

/-- The current log at the record's full length is the last log, whole. -/
theorem current_total (xs : List (Inc Message)) {c : Inc Message}
    (last : xs.getLast? = some c) :
    current xs (xs.map fun d => d.own.length).sum = some (c, c.carried ++ c.own) := by
  induction xs with
  | nil => cases last
  | cons d rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at last
      subst last
      simp [current]
    | cons e rest' =>
      have last' : (e :: rest').getLast? = some c := by
        rw [List.getLast?_cons_cons] at last; exact last
      simp only [current, List.map_cons, List.sum_cons]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      exact ih last'

/-- The record's length is the sum of its logs' own lengths. -/
theorem length_eq_own_sum {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)} {xs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl xs s h) :
    tl.length = (xs.map fun d => d.own.length).sum := by
  have e := congrArg List.length reads.ownEvents
  simp only [List.length_map, List.length_flatten, List.map_map] at e
  rw [e]; rfl

/-- A path-MTU-blind difference: the path limit reads the same across `ProtoRel`. -/
theorem pathLimit_protoRel (cfg : LocalConfig) {p₁ p₂ : List Event}
    (h : Uniq.ProtoRel p₁ p₂) : pathLimit cfg p₁ = pathLimit cfg p₂ := by
  rcases h with rfl | ⟨y₁, y₂, tail, rfl, rfl, -⟩
  · rfl
  · simp [pathLimit, List.foldl_cons]

/-- A log that has not ended has no log after it. -/
theorem linked_drop_last {before : Option (Conn Message)} :
    ∀ (xs : List (Conn Message)) (k : Nat) (c d : Conn Message) (rest : List (Conn Message)),
      Linked before xs → xs.drop k = c :: d :: rest → ended c.proto = true
  | [], _, _, _, _, _, hd => by simp at hd
  | [_], 0, _, _, _, _, hd => by simp at hd
  | [_], _ + 1, _, _, _, _, hd => by simp at hd
  | x :: y :: zs, 0, c, d, rest, linked, hd => by
    simp only [List.drop_zero, List.cons.injEq] at hd
    obtain ⟨rfl, rfl, -⟩ := hd
    exact linked.1.1
  | x :: y :: zs, k + 1, c, d, rest, linked, hd => by
    simp only [List.drop_succ_cons] at hd
    exact linked_drop_last (before := some x) (y :: zs) k c d rest linked.2 hd

/-- Two readings of one record: when the first's last log has protocol
events and has not ended, the second's last log has the same protocol
events up to the carried reopened SYN. -/
theorem last_protoRel {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {tl : List (Tagged Message)}
    {xs₁ xs₂ : List (Inc Message)}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (reads₁ : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (reads₂ : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    (clean : Uniq.AllReopenClean xs₁) (listenClean : Uniq.AllListenStartClean xs₁)
    {c₁ : Inc Message} (last : xs₁.getLast? = some c₁)
    (live : ended c₁.proto = false) (busy : c₁.proto ≠ []) :
    ∃ c₂, xs₂.getLast? = some c₂ ∧ Uniq.ProtoRel c₁.proto c₂.proto := by
  have reads₂' : RecReads cfgOf secret tolPpm cfg (tl ++ []) xs₂ s₂ h₂ := by
    rw [List.append_nil]; exact reads₂
  have at₁ : xs₁[xs₁.length - 1]? = some c₁ := by
    rw [List.getLast?_eq_getElem?] at last; exact last
  rcases Uniq.recReads_proto_align_at reads₁ reads₂' clean listenClean _ c₁ at₁ with
    empty | ⟨c₂, rest₂, dropped, -, -, open₁⟩
  · exact absurd empty busy
  obtain ⟨p₂, ext, rel, proto₂, -, final⟩ := open₁ live
  obtain ⟨inExt, -⟩ := final last
  have extNil : ext = [] := by
    cases ext with
    | nil => rfl
    | cons e _ =>
      have := inExt e List.mem_cons_self
      simp [entries, proj] at this
  subst extNil
  rw [List.append_nil] at proto₂
  rw [← proto₂] at rel
  refine ⟨c₂, ?_, rel⟩
  cases rest₂ with
  | nil =>
    have := congrArg List.getLast? dropped
    rw [List.getLast?_drop] at this
    simp only [List.getLast?_singleton] at this
    split at this
    · simp at this
    · exact this
  | cons d rest =>
    exfalso
    have linked : Linked none (xs₂.map Inc.toConn) := reads₂.2.1
    have dropMap : (xs₂.map Inc.toConn).drop (xs₁.length - 1) =
        c₂.toConn :: d.toConn :: rest.map Inc.toConn := by
      rw [← List.map_drop, dropped]; rfl
    have endedTrue := linked_drop_last _ _ _ _ _ linked dropMap
    rw [Uniq.ended_protoRel rel] at live
    exact absurd endedTrue (by simp [live])

/-- `lowersPath` reads the same under two readings of the record, when the
first reading's current log has protocol events and has not ended. -/
theorem lowersPath_reading_eq {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} (config : HostForm.NamedConfig)
    {cs₁ cs₂ : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}
    (reads₁ : RecReads (ownConfig cfgOf nm) secret tolPpm cfg (subLog nm pre) (cs₁ nm) s₁ h₁)
    (reads₂ : RecReads (ownConfig cfgOf nm) secret tolPpm cfg (subLog nm pre) (cs₂ nm) s₂ h₂)
    (clean : Uniq.AllReopenClean (cs₁ nm)) (listenClean : Uniq.AllListenStartClean (cs₁ nm))
    {c₁ : Inc Message} (last : (cs₁ nm).getLast? = some c₁)
    (live : ended c₁.proto = false) (busy : c₁.proto ≠ [])
    (pair : Lookup.Pair Address) (limit : Nat) :
    lowersPath config cs₁ pre nm pair limit = lowersPath config cs₂ pre nm pair limit := by
  obtain ⟨c₂, last₂, rel⟩ := last_protoRel reads₁ reads₂ clean listenClean last live busy
  have e₁ : current (cs₁ nm) (subLog nm pre).length = some (c₁, c₁.carried ++ c₁.own) := by
    rw [length_eq_own_sum reads₁]; exact current_total _ last
  have e₂ : current (cs₂ nm) (subLog nm pre).length = some (c₂, c₂.carried ++ c₂.own) := by
    rw [length_eq_own_sum reads₂]; exact current_total _ last₂
  unfold lowersPath
  rw [e₁, e₂]
  dsimp only
  have p₁ : proj (entries (c₁.carried ++ c₁.own)) = c₁.proto := rfl
  have p₂ : proj (entries (c₂.carried ++ c₂.own)) = c₂.proto := rfl
  rw [p₁, p₂, pathLimit_protoRel _ rel]

/-- The same for two readings of the whole host log: every reading `cs'`
agrees with a reading `cs` whose record `nm` has clean reopens and LISTEN
starts and whose current log has protocol events and has not ended. -/
theorem lowersPath_hostReads_eq {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs cs' : Nat → List (Inc Message)} {pre : List (HostEv Message)} {nm : Nat}
    (reads : HostReads cfgOf secret tolPpm cfg pre cs cookies)
    (reads' : HostReads cfgOf secret tolPpm cfg pre cs' cookies)
    (named : nm ∈ names pre)
    (clean : Uniq.AllReopenClean (cs nm)) (listenClean : Uniq.AllListenStartClean (cs nm))
    {c : Inc Message} (last : (cs nm).getLast? = some c)
    (live : ended c.proto = false) (busy : c.proto ≠ [])
    (pair : Lookup.Pair Address) (limit : Nat) :
    lowersPath (cfgOf secret) cs pre nm pair limit =
      lowersPath (cfgOf secret) cs' pre nm pair limit :=
  lowersPath_reading_eq (cfgOf secret) (reads.1 nm named) (reads'.1 nm named) clean listenClean
    last live busy pair limit

end TcpLayerSizeRefusal
