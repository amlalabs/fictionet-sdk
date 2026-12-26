import StackProofs.Top.Accept.DialPathReasons
import StackProofs.Top.Accept.FinalOpenPutOff
import StackProofs.Top.Accept.WaitingHop6

/-! # What was put off of a dial is `Unsent`

`put_off_unsent`: in a stack at rest, what TCP put off of a dial is held for a reason that the program can tell. The
interface does not show the source or tests it (`source_unsent`); or no route leads to the remote, which is on no network of
the source then (`no_hop_unsent`); or the next hop was asked for, or may not be asked for yet.

NOT PROVED: `put_off_held`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open FictionetSpec.Ip FictionetSpec.Ip.Host TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open IpLayerTop

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {d : Dial} {now : Nat}

/-- What is held of a dial is `Unsent`. -/
theorem held_unsent {clock : Int} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair)
    (current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c)
    (held : Held s r False (msOf clock) (connectionPath r d.nm c)) :
    Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d := by
  rw [dial_path ends] at held
  cases held with
  | source no => exact (source_unsent stood no).elim .source .tentative
  | noHop no => exact .noRoute (no_hop_unsent stood (dial_family ends current) no) no
  | waits no =>
    obtain ⟨hop, goes, waits⟩ := no
    refine waits.elim (fun waits => ?_) (.spaced hop goes)
    by_cases four : hop.length = 4
    · have asked := stood.with_.made.asked stood.with_.reached stood.with_.records stood.with_.holds waits four
      exact .asked hop goes asked (.inl waits)
    rcases waiting_hop6 stood rest (dial_family ends current) goes waits four with asked | spaced | no
    · exact .asked hop goes asked (.inl waits)
    · exact .spaced hop goes spaced
    · exact (source_unsent stood no).elim .source .tentative
  | refused no => exact no.elim

/-- **What was put off of a dial is `Unsent`.** -/
theorem put_off_unsent {clock : Int} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock))
    {c : Inc fictionet_interface_datagrams.IcmpMessage} (ends : c.pair = d.toFlow.pair)
    (current : ConnectionNow codeOffsets s r d.nm fun c' _ => c' = c)
    (put : TcpTop.PutOff p.tcp.fictionet_layer_tcpmemoryMemoryInst (tcpAtMtu state.sockets.tcp.host m.base.mtu)
      (tcpNameId d.nm)) : Unsent codeOffsets s r g False state.ifaceState.cx.addressing clock d :=
  held_unsent stood rest ends current (put_off_held stood rest current put)

end StackAccept
