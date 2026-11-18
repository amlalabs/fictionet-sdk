import SshEngineSpec

/-!
# SSH channel numbers before they used the shared free-identifier search

`allocate` now searches through core's `Admission.firstFree`
(`admission-spec`, `Admission/Ids.lean`), with SSH's own `channelTaken`: a
number is taken when a channel or an opening holds it, or when it does not
fit in a uint32. The definition it had before is kept here, unchanged, as
`SshSpec.Before.allocate`, with a proof that the two are equal on every
state. Nothing else imports this file.

What stays SSH's own: the representation bound (uint32), the reservations
that count (channels and openings), the deterministic least choice, and
reuse of a retired channel's number (RFC 4254 sections 5.1 and 5.3).
-/

namespace SshSpec.Before

open SshSpec

/-- `allocate` as it was. -/
def allocate (s : State) : Option UInt32 :=
  ((List.range (s.channels.length + s.openings.length + 1)).find? (fun n =>
    n < 2 ^ 32 && !s.channels.any (fun c => c.localId.toNat == n) &&
      !s.openings.any (fun o => o.localId.toNat == n))).map UInt32.ofNat

end SshSpec.Before

namespace SshSpec.IdsEquivalence

open SshSpec

/-- The former allocation is the one the spec names now. -/
theorem allocate_eq (s : State) : Before.allocate s = allocate s := by
  unfold Before.allocate allocate Admission.firstFree channelTaken
  congr 2
  funext n
  cases decide (n < 2 ^ 32) <;> cases s.channels.any (fun c => c.localId.toNat == n) <;>
    cases s.openings.any (fun o => o.localId.toNat == n) <;> rfl

#print axioms allocate_eq

end SshSpec.IdsEquivalence
