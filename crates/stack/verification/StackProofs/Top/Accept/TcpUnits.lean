import StackProofs.Top.Glue.PollNetTraceIpUnit
import StackProofs.Top.Glue.PollNetTraceReached
import UdpLayer.Top.SentUnit

/-! # Which units of IP's are TCP's

IP has the units of TCP and of UDP interleaved, and their protocol numbers tell them apart (`tcp_units`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend)
open Machines Machines.Calls
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

theorem mem_writtenUnits {Bl Ab Rq Ur Rd Rf Q A N : Type} {h : List (Calls.Ev Bl Ab Rq Ur Rd Rf Q A N)} {request : Rd}
    {octets : List U8} : (request, octets) ∈ writtenUnitsDown h ↔ .unit request octets ∈ downs h := by
  simp only [writtenUnitsDown, List.mem_filterMap]
  exact ⟨fun ⟨item, mem, is⟩ => by cases item <;> cases is; exact mem, fun mem => ⟨_, mem, rfl⟩⟩

/-- Two lists that a test tells apart come back out of their interleaving. -/
private theorem filter_first {α : Type} {merged first second : List α} {test : α → Bool}
    (run : Interleave merged first second) (yes : ∀ x ∈ first, test x = true) (no : ∀ x ∈ second, test x = false) :
    merged.filter test = first := by
  induction run <;> simp_all

variable {p : PublicProfile}

/-- What UDP gave IP has UDP's protocol number. -/
private theorem udp_protocol {m : PublicModel p} (crossed : PublicCrossed p m) {items : List PublicUdpHistoryItem}
    (crossing : PublicUdpCrossing [] m.udp.log items) {request : IpSend U32 Unit} {octets : List U8}
    (gave : .down (.unit request octets) ∈ items) : request.protocol = 17#u8 := by
  have ordinary : .down (.unit request octets) ∈ m.udp.log.model → request.protocol = 17#u8 := fun here => by
    obtain ⟨_, _, split⟩ := List.mem_iff_append.mp
      (List.mem_filterMap.mpr ⟨_, here, rfl⟩ : Item.unit request octets ∈ downs m.udp.log.model)
    obtain ⟨⟨q, e, req, sent⟩, asked⟩ := UdpLayerTop.sent_units_as_asked crossed.udp rfl split
    exact (asked q e req sent).protocol
  generalize m.udp.log = log at crossing ordinary
  induction crossing with
  | nil => cases gave
  | model item _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · exact ordinary (List.mem_append_right _ (List.mem_singleton.mpr (List.mem_singleton.mp new)))
  | wrote _ asks _ _ ih =>
    rw [PublicUdpLog.model_append] at ordinary
    rcases List.mem_append.mp gave with old | new
    · exact ih old fun here => ordinary (List.mem_append_left _ here)
    · cases List.mem_singleton.mp new
      exact asks.protocol.trans (by simp [fictionet_layer_udp.PROTOCOL])
  | _ => simp_all [PublicUdpLog.model]

/-- TCP's units are those of IP's that have TCP's protocol number. -/
theorem tcp_units {m : PublicModel p} (crossed : PublicCrossed p m) :
    writtenUnitsDown m.tcpEvents = m.transportUnits.filter (·.1.protocol = 6#u8) := by
  obtain ⟨items, _, crossing, _, linked, merged, -⟩ := crossed.upper
  refine (filter_first (linked.written_transport_units merged) (fun (request, octets) gave => ?_)
    (fun (request, octets) gave => ?_)).symm
  · obtain ⟨o, _, read⟩ := LinkMtu.forall₂_mem_left crossed.tcp.down (mem_writtenUnits.mp gave)
    rcases o with ⟨_, _, _ | _⟩ | _ <;> first | exact read.elim | exact decide_eq_true read.2.2.1
  · obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp (mem_writtenUnits.mp gave)
    cases e <;> cases is
    simp [udp_protocol crossed crossing inside]

end StackAccept
