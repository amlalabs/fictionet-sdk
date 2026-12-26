import StackProofs.Top.Accept.FinalOpenRest
import StackProofs.Top.Accept.TcpAtRest
import TcpLayer.Top.Calls.NothingLeftReset

/-! # At rest, the first reset that is left is held

`resets_at_rest`: the field `resets` of `NothingLeft` with no frame refused. Before TCP's wake the first reset it owes was put
off by the layer below.

NOT PROVED: that a reset put off is held, where it goes over IPv6 (`FinalOpen.reset_put_off_held6`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int}

theorem resets_at_rest (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) :
    ∀ st, owedState (TcpLayerTopJoin.project r.tcpLog) = some st →
      ∀ q others, st.replies ++ st.aborts.map Prod.snd = q :: others →
        Held s r False (msOf clock) (pathOf (endsOf q).1 (endsOf q).2 (serviceOf q)) := by
  intro st owed q others first
  obtain ⟨w, run, later⟩ := rest.tcp_wake_past stood.with_.reached stood.with_.table.ready
  exact FinalOpen.reset_put_off_held stood rest owed first
    (TcpTop.nothing_left_reset stood.with_.reached.tcp.1 run later (stood.with_.records.tcpLog ▸ owed) first)

end StackAccept
