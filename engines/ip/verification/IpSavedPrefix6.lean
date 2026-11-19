import IpReassemblyPrefix6
import IpReassembly6
import IpReassembly4

namespace IpSpec.Interface

open FictionetSpec.Ip

/-- The actual parsed fragment-zero packet retained for a later timeout. -/
def SavedPrefix6 (cfg : Config) (z : Zero) : Prop :=
  ∃ p limit fp field lm first,
    z = zero6of cfg p limit fp field lm ∧
    ParsedPrefix6 cfg p limit fp field first ∧ WellFormed6 p ∧
    limit = 40 + payloadLength6 p ∧ byteAt p field = 44 ∧ fp + 8 ≤ limit ∧
    payloadLength6 p ≤ 65535 ∧ fragOffset p fp = 0 ∧ fragMore p fp = true ∧
    fragNext p fp ≠ 0 ∧ Queueable cfg p limit fp

def SlotPrefixes6 (cfg : Config) (s : Machine) : Prop :=
  ∀ k r, (k, r) ∈ s.slots → (∃ src dst id, k = Key.v6 src dst id) →
    ∀ z, r.zero = some z → SavedPrefix6 cfg z

theorem slotPrefixes6_of_slots {cfg : Config} {s s' : Machine}
    (same : s'.slots = s.slots) (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg s' := by
  unfold SlotPrefixes6 at saved ⊢
  rw [same]
  exact saved

theorem slotPrefixes6_put_none {cfg : Config} {s : Machine}
    (k : Key) (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg (s.put k none) := by
  intro key r member ipv6 z present
  rcases Reassembly4.mem_put member with old | fresh
  · exact saved key r old.1 ipv6 z present
  · cases fresh.2

theorem slotPrefixes6_put_some {cfg : Config} {s : Machine}
    (k : Key) (r : Reassembly) (saved : SlotPrefixes6 cfg s)
    (fresh : (∃ src dst id, k = Key.v6 src dst id) →
      ∀ z, r.zero = some z → SavedPrefix6 cfg z) :
    SlotPrefixes6 cfg (s.put k (some r)) := by
  intro key value member ipv6 z present
  rcases Reassembly4.mem_put member with old | new
  · exact saved key value old.1 ipv6 z present
  · have same : r = value := Option.some.inj new.2
    subst value
    have keySame : key = k := new.1
    rw [keySame] at ipv6
    exact fresh ipv6 z present

theorem slotPrefixes6_put_abandon {cfg : Config} {s : Machine}
    (k : Key) (r : Reassembly) (saved : SlotPrefixes6 cfg s) :
    SlotPrefixes6 cfg (s.put k (some (abandon r))) := by
  apply slotPrefixes6_put_some k (abandon r) saved
  intro ipv6 z present
  cases present

theorem slotPrefixes6_put_v4 {cfg : Config} {s : Machine}
    (source destination : List UInt8) (protocol id : Nat) (r : Reassembly)
    (saved : SlotPrefixes6 cfg s) :
    SlotPrefixes6 cfg (s.put (.v4 source destination protocol id) (some r)) := by
  apply slotPrefixes6_put_some _ _ saved
  rintro ⟨src, dst, ident, impossible⟩
  cases impossible

theorem slotPrefixes6_tick {cfg : Config} {s : Machine} (now : Nat)
    (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg (s.tick cfg now) := by
  intro k r member ipv6 z present
  simp only [Machine.tick_eq, List.mem_filter] at member
  exact saved k r member.1 ipv6 z present

theorem slotPrefixes6_expire {cfg : Config} {s : Machine} (now : Nat)
    (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg (s.expire cfg now) := by
  intro k r member ipv6 z present
  simp only [Machine.expire_eq, List.mem_filter] at member
  exact saved k r member.1 ipv6 z present

theorem slotPrefixes6_report {cfg : Config} {s : Machine} (allowed : Bool) (report : Report)
    (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg (s.report allowed report) := by
  apply slotPrefixes6_of_slots _ saved
  cases allowed <;> rfl

theorem slotPrefixes6_drop {cfg : Config} {s : Machine} (reason : Reason) (packet : List UInt8)
    (saved : SlotPrefixes6 cfg s) : SlotPrefixes6 cfg (s.drop reason packet) := saved

theorem savedPrefix6_accumulate {cfg : Config} (now : Nat) (old : Option Reassembly)
    (g : Fragment) (fresh : Option Zero)
    (previous : ∀ r, old = some r → ∀ z, r.zero = some z → SavedPrefix6 cfg z)
    (incoming : ∀ z, fresh = some z → SavedPrefix6 cfg z) :
    ∀ z, (accumulate now old g fresh).zero = some z → SavedPrefix6 cfg z := by
  intro z present
  cases old with
  | none => exact incoming z present
  | some r =>
    cases fresh with
    | none => exact previous r rfl z present
    | some first => exact incoming z present

theorem slotPrefixes6_lookup {cfg : Config} {s : Machine} (k : Key)
    (saved : SlotPrefixes6 cfg s) (ipv6 : ∃ src dst id, k = Key.v6 src dst id) :
    ∀ r, s.lookup k = some r → ∀ z, r.zero = some z → SavedPrefix6 cfg z := by
  intro r found z present
  unfold Machine.lookup at found
  obtain ⟨entry, chosen, same⟩ := Option.map_eq_some_iff.mp found
  have key : entry.1 = k := by simpa using List.find?_some chosen
  have member := List.mem_of_find?_eq_some chosen
  have pair : entry = (k, r) := Prod.ext key same
  rw [pair] at member
  exact saved k r member ipv6 z present

theorem slotPrefixes6_receive4 {cfg : Config} {s s' : Machine} {p : List UInt8} {link : LinkCast}
    (received : Receive4 cfg s p link s') (saved : SlotPrefixes6 cfg s) :
    SlotPrefixes6 cfg s' := by
  rcases Reassembly4.receive4_slots received with retained | ⟨g, _, _, _, _, slots⟩
  · intro k r member ipv6 z present
    exact saved k r (retained (k, r) member) ipv6 z present
  · apply slotPrefixes6_of_slots slots
    apply slotPrefixes6_put_some _ _ saved
    rintro ⟨src, dst, ident, impossible⟩
    unfold key4 at impossible
    cases impossible

#print axioms savedPrefix6_accumulate
#print axioms slotPrefixes6_receive4

end IpSpec.Interface
