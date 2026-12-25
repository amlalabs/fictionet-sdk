import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands
import TcpLayer.Top.Calls.UnheardOver

/-! # OPEN: what the SYN of a dial rests on, in a stack at rest

NOT PROVED. `syn_gone_at_rest` and `syn_again_at_rest` read these lemmas; nothing else is in this file.

* `dial_not_left`: the user did not close, give up or set the limit of a connection that is still a dial. Open for a
  `connect` or `listen` that is refused after it let the old connection go, and for `set_timeout`.
* `limit_passed`: false of the text for a dial within a millisecond, and once the program takes its time back.
* `lost_unsent`: false while the text has no arm for a SYN that was lost to a next hop that did not answer, and of the code
  for a SYN that IP refused for want of a route.
* `again_due`: false of the code while a SYN that waits below TCP makes its next wait longer.
* `on_link6`: false while IP's rules take the network of an IPv6 address under test off the link.
* `waiting_hop6_asked`: false of the code while Link lets a message wait for an IPv6 hop and asks nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial}

theorem dial_not_left (stood : Stood codeOffsets s n state m g r) (dialled : d ∈ g.dials) :
    ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.UserLeft x.ev := sorry

theorem limit_passed (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {pre post : List (Entry fictionet_interface_datagrams.IcmpMessage)} {t : Nat}
    (current : ConnectionNow codeOffsets s r d.nm fun _ log => entries log = pre ++ .wire (.closed t .timeout) :: post)
    (late : ∃ e ∈ pre, e.time + 180000 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t) :
    d.now + 180000000 ≤ clock ∨ ∃ wait, (g.options d.handle).timeout = some wait ∧ d.now + wait.micros.val ≤ clock := sorry

/-- The connection is not over and has SYNs on record; TCP withheld each, and no frame since the dial carries it. -/
theorem lost_unsent (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (lost : ConnectionNow codeOffsets s r d.nm fun _ log => ended (proj (entries log)) = false ∧
      ourSyns (proj (entries log)) ≠ [] ∧ ∀ syn ∈ ourSyns (proj (entries log)),
        (∀ at_ window, ¬ SynOf s.medium g d at_ syn.header.seq.toNat window) ∧
        ∃ tx, tx.seg = syn ∧ Withheld d.toFlow.pair tx r.tcpEvents r.tcpLog) :
    Unsent s r g False state.ifaceState.cx.addressing clock d := sorry

theorem again_due (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (runs : ¬ Over codeOffsets s r d.nm) {last : Int}
    (went : (synTimes g s.medium d).getLast? = some last) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes g s.medium d).length - 1) + 1) ∨
      Unsent s r g False state.ifaceState.cx.addressing clock d := sorry

theorem on_link6 (stood : Stood codeOffsets s n state m g r) {st : IpLayerTop.IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) r.ipLog st) (six : isV6 d.remote.address = true)
    (near : OnNetworkFrom state.ifaceState.cx.addressing d.source d.remote.address) :
    FictionetSpec.Ip.Host.onLinkTo6 (st.hostConfig s.ip) (RfcFormIpReading.ipAddrOf d.remote.address) = true := sorry

theorem waiting_hop6_asked {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {hop : List UInt8}
    (waits : LinkWaits s r hop) (six : hop.length ≠ 4) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := sorry

end StackAccept.FinalOpen
