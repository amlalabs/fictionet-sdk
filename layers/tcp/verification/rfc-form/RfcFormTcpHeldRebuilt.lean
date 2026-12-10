import RfcFormTcpHeldReadingsBase

/-! # Rebuilt events in a reading (RFC 4987 3.6)

A record that opens from a SYN cookie logs the <SYN> and <SYN,ACK> it
rebuilds as `Ev.rebuilt` events. In any connection log of a reading those
are segments received or sent, never a user call or another wire event.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- A rebuilt event in any connection log of a reading is a segment received
or sent: the record's own events meet `Ev.Ok`, and the only carried event
that is not the record's is an arrival logged as an entry. -/
theorem rebuilt_segment_of_reads {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {e : Entry Message}
    (member : Ev.rebuilt e ∈ z.log) :
    (∃ x m, e = .received x m) ∨ ∃ x m, e = .sent x m := by
  rcases events_of_tl reads k z atZ _ member with inTl | ⟨_, _, bad⟩
  · rw [reads.2.2.2.2.2.1] at inTl
    obtain ⟨own, inOwn, heard⟩ := List.mem_flatten.mp inTl
    obtain ⟨c, inReading, rfl⟩ := List.mem_map.mp inOwn
    obtain ⟨net, -, ok, -⟩ := reads.2.2.2.2.2.2.2.2 c inReading
    have evOk := ok _ heard
    cases e with
    | received x m => exact Or.inl ⟨x, m, rfl⟩
    | sent x m => exact Or.inr ⟨x, m, rfl⟩
    | _ => exact False.elim evOk
  · cases bad

/-- No connection log of a reading holds a rebuilt user call. -/
theorem rebuilt_call_not_mem {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {t : Nat} {c : UserCall} :
    Ev.rebuilt (.user t c) ∉ z.log := fun member => by
  rcases rebuilt_segment_of_reads reads atZ member with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- No connection log of a reading holds a rebuilt wire event. -/
theorem rebuilt_wire_not_mem {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {w : Event} :
    Ev.rebuilt (.wire w) ∉ z.log := fun member => by
  rcases rebuilt_segment_of_reads reads atZ member with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

/-- No connection log of a reading holds a rebuilt RTT-cleared entry. -/
theorem rebuilt_rttCleared_not_mem {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    {k : Nat} {z : Inc Message} (atZ : zs[k]? = some z) {t : Nat} :
    Ev.rebuilt (.rttCleared t) ∉ z.log := fun member => by
  rcases rebuilt_segment_of_reads reads atZ member with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem user_entry_mem {Message : Type} {l : List (Ev Message)} {t : Nat} {c : UserCall}
    (noRebuilt : Ev.rebuilt (.user t c) ∉ l)
    (h : Entry.user t c ∈ entries l) : Ev.entry (.user t c) ∈ l := by
  induction l with
  | nil => cases h
  | cons e rest ih =>
    have restNo : Ev.rebuilt (.user t c) ∉ rest := fun m => noRebuilt (List.mem_cons_of_mem _ m)
    cases e with
    | entry en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih restNo h)
    | dropped => exact List.mem_cons_of_mem _ (ih restNo h)
    | reset t' s e' =>
      rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_cons_of_mem _ (ih restNo h)
    | rebuilt en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h] at noRebuilt; exact absurd List.mem_cons_self noRebuilt
      · exact List.mem_cons_of_mem _ (ih restNo h)

theorem entry_mem {Message : Type} {l : List (Ev Message)} {e : Entry Message}
    (notReset : ∀ t s er, e ≠ .optionReset t s er) (notRebuilt : Ev.rebuilt e ∉ l)
    (h : e ∈ entries l) : Ev.entry e ∈ l := by
  induction l with
  | nil => cases h
  | cons x rest ih =>
    have restNo : Ev.rebuilt e ∉ rest := fun m => notRebuilt (List.mem_cons_of_mem _ m)
    cases x with
    | entry en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih restNo h)
    | dropped => exact List.mem_cons_of_mem _ (ih restNo h)
    | reset t' s' er =>
      rcases List.mem_cons.mp h with h | h
      · exact (notReset _ _ _ h).elim
      · exact List.mem_cons_of_mem _ (ih restNo h)
    | rebuilt en =>
      rcases List.mem_cons.mp h with h | h
      · rw [h] at notRebuilt; exact absurd List.mem_cons_self notRebuilt
      · exact List.mem_cons_of_mem _ (ih restNo h)

/-- A close in a connection's protocol log is a wire entry of its log. -/
theorem closed_mem {Message : Type} {l : List (Ev Message)} {t : Nat} {c : CloseCause}
    (notRebuilt : Ev.rebuilt (.wire (.closed t c)) ∉ l)
    (h : Event.closed t c ∈ proj (entries l)) : Ev.entry (.wire (.closed t c)) ∈ l := by
  obtain ⟨e, member, read⟩ := List.mem_filterMap.mp h
  cases e <;> simp [Entry.event?] at read
  case wire ev =>
    subst read
    exact entry_mem (fun _ _ _ h => by cases h) notRebuilt member
  case user t' call =>
    cases call <;> simp [Entry.event?] at read

end Uniq
end HostCalls
end TcpProtoSpec
