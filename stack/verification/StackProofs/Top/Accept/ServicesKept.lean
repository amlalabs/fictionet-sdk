import StackProofs.Acceptance.Sent
import StackProofs.Top.Accept.RecordOf
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.SentEntry

/-! # The type of service octet of a connection, on TCP's record and in the user's calls

`ServicesKept mem host r`: a connection that is not over has the Differentiated Services field on its record that the
program set last (`serviceNow`). The start has it, and every call keeps it (`CallRan.servicesKept`,
ServicesKeptStep.lean). -/

open Aeneas.Std
open fictionet_layer_tcp
open TcpProtoSpec.HostCalls (tcpNameId)

set_option autoImplicit false

namespace StackAccept

variable {M B G C O : Type} {mem : memory.Memory M B G C O} {host : Tcp M B G C O}

def ServicesKept (mem : memory.Memory M B G C O) (host : Tcp M B G C O) (r : Records) : Prop :=
  ∀ nm, ¬ TcpTop.NameClosed mem host nm →
    4 * (TcpTop.servicesOf (recordOf r (tcpNameId nm))).getLast?.getD 0 = serviceNow r nm

theorem ServicesKept.start : ServicesKept mem host {} := fun _ _ => by
  simp [TcpTop.servicesOf, TcpTop.givenOn, recordOf, TcpProtoSpec.HostCalls.toHostLog, TcpProtoSpec.HostForm.subLog,
    serviceNow, settingNow, userCalls]

end StackAccept
