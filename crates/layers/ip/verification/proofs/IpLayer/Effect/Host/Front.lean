import FictionetLayerIp.Groups.Host_front
import IpLayer.Effect.Constants
import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.OwesNone

/-! # `Host::front`: the packet of the host's own that goes next

The reports of groups go before the ICMP messages. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem owes_none_iff (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    (h.reports.len ||| h.icmp.len) = 0#usize ↔ OwesNone h := by
  unfold OwesNone
  simp only [UScalar.eq_equiv, UScalar.val_or, UScalar.ofNatCore_val_eq, Nat.or_eq_zero_iff]

/-- The length of the packet a report leaves in. -/
def reportLen : reports.GroupReport → Usize
  | .Join4 _ | .Leave4 _ => 32#usize
  | .Join6 _ | .Leave6 _ => 76#usize

/-- Where it goes (RFC 2236 9, RFC 3810 5.2.14). -/
def reportHop : reports.GroupReport → fictionet_core.addresses.Address
  | .Join4 group => .V4 (core.num.U32.to_be_bytes group)
  | .Leave4 _ => .V4 (core.num.U32.to_be_bytes igmp.ALL_ROUTERS)
  | .Join6 _ | .Leave6 _ => .V6 (core.num.U128.to_be_bytes mld.ALL_MLDV2_ROUTERS)

/-- The packet of a report, as IP offers it to the link. -/
def reportHeader (report : reports.GroupReport) :
    fictionet_core.layer.Header (fictionet_interface_packets.Frame U32) :=
  { len := reportLen report
    requested := { next_hop := reportHop report, bytes := UScalar.cast .U32 (reportLen report), tos := 0#u8 }
    least := 0#usize }

theorem report_header_eq (report : reports.GroupReport) :
    reports.GroupReport.header report = ok (reportHeader report) := by
  have len4 := (IpLayerQueue.length_u32_ok 32#usize (by scalar_tac)).1
  have len6 := (IpLayerQueue.length_u32_ok 76#usize (by scalar_tac)).1
  unfold reports.GroupReport.header
  cases report <;>
    simp only [multicast_IGMP_PACKET_LEN_eq, multicast_MLD_REPORT_PACKET_LEN_eq, len4, len6, (IpLayerWire.addrOf_v4 _).1, (IpLayerWire.addrOf_v6 _).1, bind_ok, uncurry_apply_pair] <;>
    rfl

theorem report_header_bytes (report : reports.GroupReport) :
    (reportHeader report).requested.bytes.val = (reportLen report).val := by
  unfold reportHeader reportLen
  split <;> simp

/-- With a report to send, that one goes next. -/
theorem host_front_report {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {report : reports.GroupReport}
    (first : reports.GroupReports.first h.reports = ok (some report)) :
    Host.front mem h = ok (some (reportHeader report)) := by
  unfold Host.front
  simp only [first, bind_ok, report_header_eq]

theorem first_none {r : reports.GroupReports} (none_ : r.len = 0#usize) : reports.GroupReports.first r = ok none := by
  unfold reports.GroupReports.first
  simp only [none_, ↓reduceIte]

/-- With none, the first ICMP message does. -/
theorem host_front_message (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (none_ : h.reports.len = 0#usize) :
    Host.front mem h = icmp.Icmp.front mem h.icmp := by
  unfold Host.front
  simp only [first_none none_, bind_ok]

theorem first_some {r : reports.GroupReports} (some_ : r.len ≠ 0#usize) :
    reports.GroupReports.first r = ok (some (r.reports.val[0]'(by simp))) := by
  unfold reports.GroupReports.first
  have inside : r.reports[0#usize]? = some (r.reports.val[0]'(by simp)) := by simp
  simp only [some_, ↓reduceIte, Array.index_usize, inside, bind_ok]

/-- The host can say what goes next when it can read its first ICMP message. -/
theorem host_front_readable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (readable : ∃ front, icmp.Icmp.front mem h.icmp = ok front) :
    ∃ front, Host.front mem h = ok front := by
  by_cases none_ : h.reports.len = 0#usize
  · rwa [host_front_message mem none_]
  · exact ⟨_, host_front_report (first_some none_)⟩

theorem host_front_empty (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (none_ : OwesNone h) : Host.front mem h = ok none := by
  rw [host_front_message mem none_.1, icmp.Icmp.front, ite_eq_left none_.2]

/-- Nothing goes next when nothing is owed, and only then. -/
theorem host_front_none {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {front : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Host.front mem h = ok front) : front = none ↔ OwesNone h := by
  by_cases none_ : h.reports.len = 0#usize
  · rw [host_front_message mem none_, icmp.Icmp.front] at run
    simp only [OwesNone, none_, true_and]
    split at run
    · cases Library.ok_inj run; exact iff_of_true rfl ‹_›
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact iff_of_false nofun ‹_›
  · cases Library.ok_inj ((host_front_report (first_some none_)).symm.trans run)
    exact iff_of_false nofun fun all => none_ all.1

/-- What goes next is known when the messages owed are. -/
theorem _root_.IpLayerQueue.Owes.front {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} (owes : IpLayerQueue.Owes mem h.icmp owed) :
    ∃ front, Host.front mem h = ok front ∧ (front = none ↔ OwesNone h) :=
  have ⟨_, read, _⟩ := IpLayerQueue.front_spec mem _ _ owes
  have ⟨front, run⟩ := host_front_readable ⟨_, read⟩
  ⟨front, run, host_front_none run⟩

theorem _root_.IpLayerQueue.Owes.readable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} (owes : IpLayerQueue.Owes mem h.icmp owed) :
    ∃ front, Host.front mem h = ok front :=
  owes.front.imp fun _ => And.left

/-- Without a report, nothing is owed when no message is. -/
theorem _root_.IpLayerQueue.Owes.none_iff {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} (owes : IpLayerQueue.Owes mem h.icmp owed)
    (none_ : h.reports.len = 0#usize) : OwesNone h ↔ owed = [] := by
  rw [owes.nil_iff, OwesNone, UScalar.eq_equiv h.icmp.len]
  exact and_iff_right none_

end IpEffect
