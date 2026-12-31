import StackProofs.Acceptance.Listeners

/-! # What the calls told, together

`Tells` says of any call that its answer is true (`TellsUser` for TCP, `TellsUdp` for UDP), and that every socket of the program has
the memory it was opened with. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (memoryPlaces)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- The buffers that a call asks for, for each TCP socket it opens. -/
def tcpBuffersAsked : ProgramCall → Option sockets.layout.TcpBuffers
  | .tcpAdd buffers _ | .listenerOpen _ _ buffers .. => some buffers
  | .tcpAccept listener .. => some listener.buffers
  | _ => none

/-- The memory of a TCP socket changes only when it is asked for at its opening, and when a place that no socket of the
program is on gives its own back. `log` came in the call; the program knew `g` before it and `g'` after. -/
def TellsMemory (s : Settings) (log : List TcpLayerTopJoin.TcpSettleEv) (g g' : Program) (call : ProgramCall) : Prop :=
  ∀ e ∈ log, ∀ row memory, e.fitted row = some memory → s.tcpAtOpen = true ∧
    (¬ memory.HasMemory ∧ (∀ h ∈ g'.tcps, h.row.val ≠ row) ∨
      (∃ given, g'.tcpRows = given ++ g.tcpRows ∧ ∃ new ∈ given, new.val = row) ∧
        ∃ buffers places, tcpBuffersAsked call = some buffers ∧ sockets.layout.TcpPlaces.at_open buffers = ok places ∧
          memory = memoryPlaces places)

/-- What the call told its caller of the sockets is true of the records `r.and more`, of which `more` came in the call. A
call on a socket of TCP does nothing at UDP, and the other way round. -/
def TellsSockets (o : Offsets) (s : Settings) (r more : Records) (g g' : Program) (step : Step) : Prop :=
  TellsUser o s (r.and more) step r (userCalls more.tcpEvents) g g' step.call ∧
  TellsUdp s (r.and more) step.addressing (msOf step.now) step.denied (acceptedIn more.udpLog) (udpCalls (ordinaryIn more.udpLog)) g g' step.call ∧
  (onInterface step.call = true → g' = g)

/-- What the call told its caller is true, and after it every socket of the program has the memory it was opened with,
whatever was called in between. -/
def Tells (o : Offsets) (s : Settings) (r more : Records) (g g' : Program) (step : Step) : Prop :=
  TellsSockets o s r more g g' step ∧
  TellsMemory s more.tcpLog g g' step.call ∧ (∀ h ∈ g'.tcps, g'.memory s (r.and more) h = g'.tcpMemory h) ∧
  TellsQueues s (refitsIn (ordinaryIn more.udpLog)) g' step.call ∧
  ∀ h ∈ g'.udps, UdpSizesInForce s (r.and more) h.row (g'.udpQueues h)

end StackAccept
