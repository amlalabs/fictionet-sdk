import Link.Spec.HostRules

/-! # The ARP table over time: one pair learned, its timeout, and the spacing of requests

`HostRules.lean` states RFC 826's reception of a packet. This file states what one pair does to the table, whoever
gives it, and what RFC 1122 section 2.3.2.1 asks of the table over time. Times are in milliseconds.

RFC 826, Packet Reception, verbatim:

    If the pair <protocol type, sender protocol address> is
        already in my translation table, update the sender
        hardware address field of the entry with the new
        information in the packet and set Merge_flag to true.
    ?Am I the target protocol address?
    Yes:
      If Merge_flag is false, add the triplet <protocol type,
          sender protocol address, sender hardware address> to
          the translation table.

RFC 1122 section 2.3.2.1, verbatim:

            A mechanism to prevent ARP flooding (repeatedly sending an
            ARP Request for the same IP address, at a high rate) MUST be
            included.  The recommended maximum rate is 1 per second per
            destination.

                 (1)  Timeout -- Periodically time out cache entries,
                      even if they are in use.  Note that this timeout
                      should be restarted when the cache entry is
                      "refreshed" (by observing the source fields,
                      regardless of target address, of an ARP broadcast
                      from the system in question).
-/

namespace Link
namespace Arp

/-- The entry `x` is the one of the pair <`e.pro`, `e.spa`>. -/
def SamePair (e : Entry) (x : Entry × Times) : Prop := x.1.pro = e.pro ∧ x.1.spa = e.spa

instance (e : Entry) (x : Entry × Times) : Decidable (SamePair e x) := inferInstanceAs (Decidable (_ ∧ _))

/-- The table `tbl` once the triplet `e` is learned at `now`: its entry gets the hardware address and the time, or `e` is
added. An entry that changed less than `lockMs` ago keeps another hardware address (Linux `arp_process`, `locktime`:
`mergeOverrides`, and "ARP merge lock time" in `DEVIATIONS.md`; RFC 826 has no such time, `lockMs = 0`). -/
def learned (lockMs now : Nat) (tbl : TimedTable) (e : Entry) : TimedTable :=
  if ∃ x ∈ tbl, SamePair e x then
    tbl.map fun x =>
      if SamePair e x ∧ (x.1.sha = e.sha ∨ x.2.changed + lockMs ≤ now) then (e, ⟨now, now, true⟩) else x
  else tbl ++ [(e, ⟨now, now, true⟩)]

/-- An entry with a timeout of `timeout` is in date at `now`. The timeout runs from its last merge: "this timeout should
be restarted when the cache entry is "refreshed"" (RFC 1122 2.3.2.1). -/
def InDate (timeout now : Nat) (x : Entry × Times) : Prop := now < x.2.merged + timeout

/-- `asked` and `asked'` are the requests a station remembers, each with its address and time, before and after a step
at `now`. A request of the last second is not forgotten, or the next one for its address could go within the second:
"The recommended maximum rate is 1 per second per destination" (RFC 1122 2.3.2.1, `RequestSpacing`). -/
def Remembers (now : Nat) (asked asked' : List (Bytes × Nat)) : Prop :=
  ∀ request ∈ asked, now < request.2 + 1000 → request ∈ asked'

end Arp
end Link
