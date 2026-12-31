import IpLayer.Top.PutOffReady

/-! # The layer below puts off no report of a group

A report goes to a group (RFC 2236 9, RFC 3810 5.2.14), and no lookup is needed for one. So where IP waits with what goes next,
no report is due, and it waits with the first message it owes. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerQueue IpLayerReports
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

private theorem group4_hop {group : U32} (multicast : group.val / 2 ^ 28 = 14) :
    ((core.num.U32.to_be_bytes group).val[0]'(by simp)).val / 16 = 14 := by
  have first := byteAt_wire (core.num.U32.to_be_bytes group).val 0 (by simp)
  have octets := (addrOf_v4 group).2
  rw [addrOf] at octets
  rw [← first, octets, byteAt_natBytes 4 group.val 0 (by decide)]
  scalar_tac

/-- With a wait for the packet that goes next, and for no group, no report is due and the wait is for the first message. -/
theorem ReportsAt.put_off_message {due : List MulticastCall} {owed : List StackBoundary.Frame} {t : U64}
    (at_ : ReportsAt ip.host due) (put : ∀ hop ∈ (nextHops due owed).head?, PutOff ip t hop)
    (single4 : ∀ {hop : Std.Array U8 4#usize}, PutOff ip t (addrOf (.V4 hop)) → (hop.val[0]'(by simp)).val / 16 ≠ 14)
    (single6 : ∀ {hop : Std.Array U8 16#usize}, PutOff ip t (addrOf (.V6 hop)) → multicast6 (addrOf (.V6 hop)) = false) :
    ip.host.reports.len = 0#usize ∧ ∀ f more, owed = f :: more → PutOff ip t f.nextHop := by
  have none_ : ip.host.reports.len = 0#usize := by
    by_contra some_
    obtain ⟨report, -, head⟩ := IpLayerMulticast.first_due some_
    have reportable := at_.tables.due.reportable _ (List.mem_of_mem_head? head)
    have put := put (addrOf (callOf report).hop) (by rw [at_.reports] at head; simp [nextHops, head])
    cases report with
    | Join4 group => exact single4 put (group4_hop reportable.1)
    | Leave4 => exact single4 put (group4_hop (by rw [IpEffect.igmp_ALL_ROUTERS_eq]; rfl))
    | Join6 | Leave6 => exact absurd (single6 put) (by rw [(addrOf_v6 _).2, IpEffect.mld_ALL_MLDV2_ROUTERS_eq]; decide)
  obtain rfl := at_.none_due none_
  exact ⟨none_, fun f more is => put _ (is ▸ rfl)⟩

end IpLayerTop
