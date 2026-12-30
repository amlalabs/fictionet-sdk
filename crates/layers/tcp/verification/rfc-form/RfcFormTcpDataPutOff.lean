import RfcFormTcpTimerRecords

/-! # Only a connection that has sent its SYN puts text off

The layer below puts off a segment, and `Entry.lowerDeferred` says whether it is the SYN. `TextPutOff` says of a record that
each entry of another segment comes after a SYN that went, with the end of no connection between them. So in every reading the
log of that entry has the SYN (`syn_before_text`). -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- The layer below put off a segment after the SYN. -/
def putsText {Message : Type} : Ev Message → Bool
  | .entry (.lowerDeferred _ _ false) => true
  | _ => false

theorem ofTimer_of_putsText {Message : Type} {e : Ev Message} (puts : putsText e = true) : ofTimer e = true := by
  unfold putsText at puts
  split at puts
  · rfl
  · cases puts

/-- A SYN went, and no event since has ended the connection. -/
def SynWent (p : List Event) : Prop :=
  ∃ front since x, p = front ++ since ∧ .sent x ∈ since ∧ x.seg.header.flags.syn = true ∧
    ∀ before e after, since = before ++ e :: after → (over (front ++ before ++ [e]) || reopens e) = false

/-- Every segment after the SYN that was put off is of a connection whose SYN went. -/
def TextPutOff {Message : Type} (tl : List (Tagged Message)) : Prop :=
  ∀ (k : Nat) (x : Tagged Message), tl[k]? = some x → putsText x.ev = true →
    SynWent (proj (entries ((tl.take k).map Tagged.ev)))

theorem TextPutOff.nil {Message : Type} : TextPutOff ([] : List (Tagged Message)) :=
  fun _ _ at_ => by simp at at_

/-- A connection whose SYN went may have some, before its next protocol event. -/
theorem TextPutOff.records {Message : Type} {tl more : List (Tagged Message)} (h : TextPutOff tl)
    (first : timerFirst more = true)
    (went : (more.any fun x => putsText x.ev) = true → SynWent (proj (entries (tl.map Tagged.ev)))) :
    TextPutOff (tl ++ more) := by
  intro k x at_ puts
  rcases Nat.lt_or_ge k tl.length with inside | past
  · rw [List.getElem?_append_left inside] at at_
    rw [List.take_append_of_le_length (Nat.le_of_lt inside)]
    exact h k x at_ puts
  · rw [List.getElem?_append_right past] at at_
    rw [List.take_append, List.take_of_length_le past, List.map_append, entries_append, proj_append,
      quiet_before first _ x at_ (ofTimer_of_putsText puts), List.append_nil]
    exact went (List.any_eq_true.mpr ⟨x, List.mem_of_getElem? at_, puts⟩)

/-- Other entries are free. -/
theorem TextPutOff.append {Message : Type} {tl more : List (Tagged Message)} (h : TextPutOff tl)
    (quiet : ∀ x ∈ more, ofTimer x.ev = false) : TextPutOff (tl ++ more) :=
  h.records (timerFirst_of_none (List.any_eq_false.mpr fun x here => by simp [quiet x here])) fun some_ => by
    obtain ⟨x, here, puts⟩ := List.any_eq_true.mp some_
    exact absurd ((quiet x here).symm.trans (ofTimer_of_putsText puts)) Bool.false_ne_true

section reading

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {zs : List (Inc Message)}
  {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}

/-- The record of a live log with a SYN of ours has a connection whose SYN went. -/
theorem synWent_of_live (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    {z : Inc Message} (last : zs.getLast? = some z) (live : ended z.proto = false) {x : Tx} (sent : .sent x ∈ z.proto)
    (syn : x.seg.header.flags.syn = true) : SynWent (proj (entries (tl.map Tagged.ev))) := by
  have atZ : zs[zs.length - 1]? = some z := by rwa [← List.getLast?_eq_getElem?]
  obtain ⟨_, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  have valid := ok.valid_trace
  rw [show proj (entries z.log) = _ from proto_split z] at valid
  rw [proto_split] at sent live
  refine ⟨((zs.take (zs.length - 1)).map pevs).flatten, pevs z, x, ?_, ?_, syn, fun before e after split => ?_⟩
  · rw [events_flatten reads]
    conv_lhs => rw [← List.take_of_length_le (show zs.length ≤ zs.length - 1 + 1 by omega), List.take_add_one, atZ]
    simp
  · refine (List.mem_append.mp sent).resolve_left fun carried => ?_
    rcases carried_events reads clean atZ with ⟨-, quiet⟩ | ⟨-, y, -, one⟩
    · rw [quiet] at carried; cases carried
    · rw [one] at carried; simp at carried
  · rw [← ended_in_log reads clean atZ split]
    rw [split, List.append_cons, ← List.append_assoc, ← List.append_assoc] at live valid
    cases after with
    | nil => rwa [List.append_nil] at live
    | cons => exact ended_prefix_false valid (List.cons_ne_nil _ _)

/-- The log of a segment after the SYN that was put off has the SYN before it. -/
theorem syn_before_text (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀) (clean : AllListenStartClean zs)
    (puts : TextPutOff tl) {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {front rest : List (Ev Message)}
    {e : Ev Message} (split : z.own = front ++ e :: rest) (text : putsText e = true) :
    ∃ x, .sent x ∈ proj (entries front) ∧ x.seg.header.flags.syn = true := by
  have inside := (List.getElem?_eq_some_iff.mp atZ).1
  let before := ((zs.take k).map fun c => c.own).flatten
  have log : tl.map Tagged.ev = (before ++ front) ++ e :: (rest ++ ((zs.drop (k + 1)).map fun c => c.own).flatten) := by
    rw [reads.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop k zs, List.drop_eq_getElem_cons inside,
      show zs[k] = z from Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans atZ)]
    simp [split, before, List.append_assoc]
  have at_ : (tl.map Tagged.ev)[(before ++ front).length]? = some e := by rw [log]; simp
  rw [List.getElem?_map] at at_
  obtain ⟨t, atT, rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨early, since, x, whole, went, syn, stays⟩ := puts _ t atT text
  rw [List.map_take, log, List.take_left, entries_append, proj_append, proj_entries_flatten] at whole
  rcases List.append_eq_append_iff.mp whole with ⟨more, -, here⟩ | ⟨more, there, here⟩
  · exact ⟨x, here ▸ List.mem_append_right _ went, syn⟩
  rcases List.eq_nil_or_concat more with rfl | ⟨most, last, is_⟩
  · exact ⟨x, by simpa [here] using went, syn⟩
  · rw [List.concat_eq_append] at is_
    subst is_
    exfalso
    cases k with
    | zero => simp at there
    | succ n =>
      obtain ⟨_, e, ended_, closed, -⟩ := over_of_ended reads clean (List.getElem?_eq_getElem (by omega)) atZ
      rw [ended_, ← List.append_assoc] at there
      obtain ⟨rfl, is_⟩ := List.append_inj' there rfl
      obtain rfl := List.singleton_inj.mp is_
      rw [stays most e (proj (entries front)) (by simp [here])] at closed
      cases closed

end reading

end Uniq
end HostCalls
end TcpProtoSpec
