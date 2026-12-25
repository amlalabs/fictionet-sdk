import StackProofs.Top.Accept.AtRestStreamKept

/-! # The stream of a connection whose log is its whole record

`SendsKept.stream`: when no entry of a connection's record was rebuilt from a SYN cookie, the SENDs that the record's
events have are the octets of `gave`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

theorem sendStream_of_record {Message : Type} {record : List (Tagged Message)}
    (first : ∀ x ∈ record, ∀ e, x.ev ≠ .rebuilt e) :
    sendStream (entries (record.map Tagged.ev)) = (TcpTop.sendsOf record).flatten := by
  unfold sendStream TcpTop.sendsOf
  congr 1
  induction record with
  | nil => rfl
  | cons x rest ih =>
    have more := ih fun y inside => first y (List.mem_cons_of_mem _ inside)
    have here := first x List.mem_cons_self
    obtain ⟨_, _, ev⟩ := x
    cases ev with
    | rebuilt e => exact (here e rfl).elim
    | entry e =>
      cases e with
      | user _ call => cases call <;> simp only [List.map_cons, entries, List.filterMap_cons, more]
      | _ => simp only [List.map_cons, entries, List.filterMap_cons, more]
    | _ => simpa only [List.map_cons, entries, List.filterMap_cons] using more

theorem SendsKept.stream {g : Program} {r : Records} (kept : SendsKept g r) {h : sockets.TcpHandle}
    {nm : fictionet_interface_streams.tcp.TcpName} (named : g.nm h = some nm)
    (first : ∀ x ∈ recordOf r (tcpNameId nm), ∀ e, x.ev ≠ .rebuilt e) :
    sendStream (entries ((recordOf r (tcpNameId nm)).map Tagged.ev)) = tcpOcts (g.gave h) :=
  (sendStream_of_record first).trans (kept.gave h nm named)

end StackAccept
