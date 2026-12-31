import LayerTcpAcceptance.NamedAnswers
import LayerTcpAcceptance.SettleAnswers

/-! # A reading of the statement is a reading of the host's invariant

The statement names the cookie tag by its reading (`keyTag`), the invariant by `tcpCookieTags`. And the last
log with an event (`lastLog`) is the last log, for a connection that is open. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {c : TcpInit M Bf Rn Rw Ow} {l : List TcpSettleEv}
  {cs : Nat → List (Inc Msg)}

theorem Reads.tags (reads : Reads mem c l cs) :
    HostReads (tcpNamedConfigOf ((c.host mem).after l).receive_bytes c.deviceMtu.val) c.key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags c.cookieKey) := by
  rw [tcpCookieTags_eq_map]
  exact reads

/-- The last log of an open connection in a reading. -/
theorem Reads.open_last (reads : Reads mem c l cs) {nm : Nat}
    (named : nm ∈ HostForm.names (toHostLog (project l)))
    (open_ : (recordAt cs (toHostLog (project l)) nm).tcbs ≠ []) :
    ∃ d, (cs nm).getLast? = some d ∧ lastLog (cs nm) = some d ∧ ended d.proto = false := by
  obtain ⟨⟨first, rest, split, -⟩, -⟩ := reads.1 nm named
  obtain ⟨d, last⟩ : ∃ d, (cs nm).getLast? = some d :=
    ⟨_, List.getLast?_eq_some_getLast (by rw [split]; exact List.cons_ne_nil _ _)⟩
  have holds := open_
  rw [Uniq.recordAt_tcbs (reads.1 nm named) last] at holds
  have some_ : d.log ≠ [] := fun none_ => holds (Uniq.holds_nothing
    (show proj (entries d.log) = [] by rw [none_]; rfl)
    fun t call member => by rw [none_] at member; exact (List.not_mem_nil (show _ ∈ [] from member)).elim).1
  refine ⟨d, last, lastLog_of_last last some_, Bool.eq_false_iff.mpr fun over => holds ?_⟩
  unfold Uniq.tcbsOf
  exact ite_eq_left over

theorem Reads.last_of_open (reads : Reads mem c l cs) {nm : Nat} {last : Inc Msg}
    (named : nm ∈ HostForm.names (toHostLog (project l))) (is : lastLog (cs nm) = some last)
    (open_ : (recordAt cs (toHostLog (project l)) nm).tcbs ≠ []) : (cs nm).getLast? = some last := by
  obtain ⟨d, found, isD, -⟩ := reads.open_last named open_
  exact found.trans (isD.symm.trans is)

end TcpLayerAcceptance
