import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupIndex

/-! # One native scan, read off the rows

What `PublicSourceScan` says of the rows, the report slot and the order, with no state. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Rows

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

theorem PublicSourceHeadDrop.noneFailed {mem : memory.Memory UM U P Rows Addr} {n : Usize} {rows rows' : Rows}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups} {d : PublicSourceDrop}
    {k : Nat} (drop : PublicSourceHeadDrop mem n rows rows' entries lookups d)
    (clean : NoFailedLookupBelow mem rows k) : NoFailedLookupBelow mem rows' k := by
  intro i sock below read live failed
  by_cases here : i = d.slot
  · subst here
    obtain ⟨_, _, _, _, _, _, after, _⟩ := drop.head
    obtain rfl := Option.some.inj (Library.ok_inj (after.symm.trans read))
    cases failed
  · exact clean i sock below ((drop.other i here).symm.trans read) live failed

theorem PublicSourceScan.noneFailed {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : UdpState} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop} {k : Nat}
    (scan : PublicSourceScan mem n u u' entries lookups first entries' lookups')
    (clean : NoFailedLookupBelow mem u.rows k) : NoFailedLookupBelow mem u'.rows k := by
  cases scan with
  | occupied _ same_ | nothing _ _ same_ => subst same_; exact clean
  | took _ _ drop => exact drop.noneFailed clean

theorem PublicSourceScan.frame {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : UdpState} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n u u' entries lookups first entries' lookups') :
    u' = { u with rows := u'.rows, send_error := u'.send_error, send_error_at := u'.send_error_at } := by
  cases scan with
  | occupied _ same_ | nothing _ _ same_ => subst same_; rfl
  | took _ _ _ frame => rw [frame]

/-- The report owed after a scan that began with the slot empty. -/
theorem PublicSourceScan.reports {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : UdpState} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop} (free : u.send_error = none)
    (scan : PublicSourceScan mem n u u' entries lookups first entries' lookups') :
    udpSlotReports u' = first.map (·.report) := by
  cases scan with
  | occupied owed _ => exact (owed free).elim
  | nothing _ _ same_ => subst same_; unfold udpSlotReports; rw [free]; rfl
  | took _ _ _ frame => rw [frame]; rfl

/-- What a row lost was its first entry. -/
theorem PublicSourceScan.occs {mem : memory.Memory UM U P Rows Addr} {n : Usize}
    {u u' : UdpState} {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {first : List PublicSourceDrop}
    (scan : PublicSourceScan mem n u u' entries lookups first entries' lookups') {i : Usize} {k : Nat}
    {d : PublicSourceDrop} (at_ : (publicSourceDropsAt first i)[k]? = some d) :
    d.occ = publicSourceOccAt entries i k := by
  cases scan with
  | occupied | nothing => cases at_
  | took e _ drop =>
    rw [publicSourceDropsAt_cons] at at_
    split at at_
    · rename_i here
      cases k with
      | zero => obtain rfl := Option.some.inj at_; subst here; exact drop.occ
      | succ k => cases at_
    · cases at_

end Rows

end StackGlue.Poll
