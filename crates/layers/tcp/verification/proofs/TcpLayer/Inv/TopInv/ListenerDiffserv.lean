import RfcFormTcpReading

/-! # The Diffserv field of a connection's listener, read from the connection's log

A passive OPEN listens, and the connection it takes keeps its record. What the program sets before that connection is
synchronized is the listener's (`listenerDiffservAt`, RFC 9293 §3.9.1.9); what it sets later is for the connection. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M : Type}

/-- Some agreement of two ends: `phase` is the same for all (`phase_agreed_indep`). -/
def anyAgreed : Agreed := { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false }

/-- The field that an entry after `before` sets for the listener. -/
def listenerSet (before : List (Entry M)) : Entry M → Option Nat
  | .user _ (.setDiffserv v) => if phase anyAgreed (proj before) = .synchronized then none else some v
  | _ => none

/-- The Diffserv field of the listener whose connection has this log. -/
def listenerDiffserv (tr : List (Entry M)) : Nat :=
  ((prefixes tr).filterMap fun (before, e) => listenerSet before e).getLast?.getD tcpEndpointConfig.diffserv

theorem listenerDiffserv_snoc (tr : List (Entry M)) (e : Entry M) :
    listenerDiffserv (tr ++ [e]) = (listenerSet tr e).getD (listenerDiffserv tr) := by
  unfold listenerDiffserv
  rw [prefixes_append_singleton, List.filterMap_append]
  cases set_ : listenerSet tr e <;> simp [set_]

/-- Only a successful SET changes the field. -/
theorem listenerDiffserv_append_noSettings (tr es : List (Entry M)) (h : ∀ e ∈ es, e.setting = false) :
    listenerDiffserv (tr ++ es) = listenerDiffserv tr := by
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton es e ih =>
    rw [← List.append_assoc, listenerDiffserv_snoc, ih fun x member => h x (List.mem_append_left _ member)]
    have other : listenerSet (tr ++ es) e = none := by
      unfold listenerSet
      split
      · cases h _ (List.mem_append_right _ (List.mem_singleton_self _))
      · rfl
    rw [other, Option.getD_none]

end TcpLayerTopInv
