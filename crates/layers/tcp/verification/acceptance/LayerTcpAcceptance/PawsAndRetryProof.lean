import LayerTcpAcceptance.PawsFormMeets
import TcpLayer.Lemmas.PawsEveryReading
import LayerTcpAcceptance.ReleaseMutants

/-! # PAWS refuses what RFC 7323 says and answers it

`PawsExact` holds on every reading, also one that says of a connection that it does not use PAWS: the
host's own reading runs PAWS on every record (`RowsInv.paws_used`), and all readings have the same
verdicts. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpTop

set_option autoImplicit false

namespace TcpLayerAcceptance

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {c : TcpInit M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
  {cs : Nat → List (Inc Msg)} {nm : Nat} {inc : Inc Msg}

theorem paws_exact_of_given (given : GivesOf mem laws c s l h) (reads : Reads mem c l cs)
    (named : nm ∈ names (toHostLog (project l))) (member : inc ∈ cs nm) :
    PawsExact inc.agreed (proj (entries inc.log)) := by
  have reads : HostReads (tcpNamedConfigOf ((c.host mem).after l).receive_bytes c.deviceMtu.val) c.key 0
      tcpEndpointConfig (toHostLog (project l)) cs (tcpCookieTags c.cookieKey) := by
    rw [tcpCookieTags_eq_map]; exact reads
  intro i x found
  refine ⟨?_, fun refused => ?_⟩
  · rintro ts ⟨seen, used, state, valid, reset, v, value, old⟩ recent
    obtain ⟨_, rel⟩ := given.base
    exact rel.old_tsval_refused reads named member found seen used state valid reset value old recent
  · obtain ⟨ts, v, seen, used, state, valid, reset, value, old, recent⟩ :=
      refused_old_tsval reads named member found refused
    exact ⟨ts, ⟨seen, used, state, valid, reset, v, value, old⟩, recent⟩

/-- The statement of `PawsAndRetry` for this TCP. -/
theorem paws_and_retry : PawsAndRetry tcpTakes Tcp.settle Tcp.refit := by
  intro M Bf Rn Rw Ow mem laws counts
  refine ⟨fun c => GivesRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val, gives_starts counts,
    fun memoryOf c => ⟨?_, fun s l h given cs reads nm named inc member =>
      paws_exact_of_given given reads named member⟩⟩
  rw [settlesBy_runs]
  exact tcp_meets_paws_form

end TcpLayerAcceptance
