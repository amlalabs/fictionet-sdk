import TcpLayer.Top.Wake.ErroredRows
import TcpLayer.Top.Wake.IdleCalls

/-! # An ICMP error gives an idle host nothing to do

Unless it reports a path MTU, an ICMP error is recorded, or it ends a connection that is not open yet; neither sends
anything or sets a timer. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpLayerTopInv TcpLayerTopJoin
open DatagramsEffect (TellsNoMtu)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s next : Tcp M Bf Rn Rw Ow} {wake : U64}

private theorem RowIdle.errored {row after : conn.Conn Bf Rn} (idle : RowIdle wake row) (errored : RowErrored row after) :
    RowIdle wake after := by
  refine ⟨?_, errored.reset.trans idle.2.1, ?_⟩
  · rcases errored.owes with same | ⟨-, owes⟩
    · exact same.trans idle.1
    · exact owes.trans (congrArg TcpEffect.closeRowOwes idle.2.1)
  · rcases errored.timers with ⟨same, -⟩ | ⟨none_, -⟩
    · exact same ▸ idle.2.2
    · rw [none_, conn.Timers.NONE_eq]; have := seq.FAR_val; scalar_tac

/-- An ICMP error that reports no path MTU keeps the host idle. -/
theorem IdleUntil.hears_error (laws : TcpStorageLaws mem) (idle : IdleUntil mem s wake) {now protocol answer}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} (quiet : TellsNoMtu e)
    (run : (tcpTakes mem).arrive s now (.Upward (.Error protocol e)) = ok (answer, next)) : IdleUntil mem next wake := by
  have ⟨rows, rest⟩ := Errored.of_arrive laws quiet run
  refine (idle.stepped now).frame (by rw [rest]) (by rw [rest]) rows.count fun i row slot => .inl ?_
  obtain ⟨old, prior, errored⟩ := rows.back i row slot
  exact ((idle.stepped now).rows i old prior).errored errored

#print axioms IdleUntil.hears_error

end TcpTop
