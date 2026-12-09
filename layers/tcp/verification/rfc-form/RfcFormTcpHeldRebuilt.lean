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

end Uniq
end HostCalls
end TcpProtoSpec
