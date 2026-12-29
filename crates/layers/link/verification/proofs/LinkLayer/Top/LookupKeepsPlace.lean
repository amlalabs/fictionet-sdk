import LinkLayer.Top.Forgotten6

/-! # A lookup keeps its place in the Neighbor Cache until Link's timer

Before Link's timer the lookup of an IPv6 neighbour, on a host that has an address to ask from, may not be asked for again:
its own place is not free yet (`lookup_keeps`). -/

open Aeneas Aeneas.Std
open LinkLayerState LinkLayerForm

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The lookup of `b` keeps its place at `now`: its last solicitation went less than RetransTimer ago, or it is owed one and
may not send it yet. More than eight others may have lost their places since they were solicited: then Link does not know
when `b` was. -/
def LookupKeepsPlace (n : _root_.Link.Calls.NdState) (now : Nat) (b : _root_.Link.Nd.Ip6) : Prop :=
  n.sent b ≤ 3 ∧ now < n.since b + n.vars.retransTimer ∧
    ((b, .multicastNs) ∈ n.owedNs → (∃ t ∈ (n.nsTimes b).getLast?, now < t + n.vars.retransTimer) ∨
      ∃ others : List _root_.Link.Nd.Ip6, others.Nodup ∧ b ∉ others ∧ 8 < others.length ∧
        ∀ c ∈ others, ∃ t ∈ n.lost c, now < t + n.vars.retransTimer)

theorem lookup_keeps {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (sends : ¬ awaitsTest s.nd) {t : Nat} (rests : s.due.val = U64.max ∨ t < s.due.val) {b : _root_.Link.Nd.Ip6}
    {e : _root_.Link.Nd.Host.Entry} (cached : q.nd.cache b = some e) (looks : e.reach = .incomplete) :
    LookupKeepsPlace q.nd t b := by
  obtain ⟨row, found, read⟩ := Option.bind_eq_some_iff.mp (inv.cache_eq b ▸ cached)
  have named := List.find?_some found
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
  obtain ⟨some_, rfl⟩ := named
  have member := List.mem_of_find?_eq_some found
  have live : row.failed = false := by cases failed : row.failed <;> simp_all
  have reach : row.entry.reach = .Incomplete := by
    obtain rfl : readEntry row.entry = e := by simpa [live] using read
    cases kind : row.entry.reach <;> simp [readEntry, readReach, kind] at looks ⊢
  have fields := inv.cache_fields row member some_
  have owed := owed_lately inv sends rests (a := ip6Of row.address)
  refine ⟨fields.sent_eq live ▸ fields.sent_le, ?_, (owed · |>.2)⟩
  cases wants : row.want_ns with
  | Nothing =>
    have bound := (inv.due_bound.2.2.1 row member some_).1
    rw [fields.deadline_eq live] at bound
    simp only [cacheDeadline, reach, wants, activeAt] at bound
    rw [inv.vars_eq, ← fields.since_eq live wants]
    have : 0 < U64.max := by simp [U64.max, U64.numBits]
    simp only
    omega
  | Unicast => exact absurd reach (fields.unicast_resolved wants)
  | Multicast =>
    exact (owed (inv.owedNs_perm.mem_iff.mpr (List.mem_filterMap.mpr ⟨row, member, by simp [some_, wants, readSolicit]⟩))).1

end LinkLayerTop
