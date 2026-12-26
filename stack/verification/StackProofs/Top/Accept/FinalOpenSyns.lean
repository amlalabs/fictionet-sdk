import StackProofs.Top.Accept.AtRest
import StackProofs.Top.Accept.FinalStands

/-! # OPEN: what the SYN of a dial rests on, in a stack at rest

NOT PROVED. `syn_gone_at_rest` and `syn_again_at_rest` read these lemmas; nothing else is in this file.

* `limit_passed`: that R2 and the user timeout on TCP's record are the ones of the program, all of them passed.
* `held_syn`: over IPv4, that only a hop without an answer loses a SYN; over IPv6 that is not settled.
* `again_due`: what TCP's record says of the timer of the SYN that went last.
* `on_link6`: false while IP's rules take the network of an IPv6 address under test off the link.
* `waiting_hop6_asked`: false of the code while Link lets a message wait for an IPv6 hop and asks nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace StackAccept.FinalOpen

open StackGlue.Poll StackAccept

variable {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program} {r : Records}
  {clock : Int} {d : Dial}

theorem limit_passed (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {pre post : List (Entry fictionet_interface_datagrams.IcmpMessage)} {t : Nat}
    (current : ConnectionNow codeOffsets s r d.nm fun _ log => entries log = pre ++ .wire (.closed t .timeout) :: post)
    (unheard : ∀ x ∈ recordOf r (tcpNameId d.nm), ¬ TcpTop.Heard x.ev)
    (late : ∃ e ∈ pre, TcpTop.StartsWait e ∧
      (e.time + 180001 ≤ t ∨ ∃ ms, userTimeoutNow pre = some ms ∧ e.time + ms ≤ t)) :
    d.now + 180000000 ≤ clock ∨ ∃ wait, g.timeout d.handle = some wait ∧ d.now + wait.micros.val ≤ clock := sorry

/-- A SYN of a dial that TCP has as sent and held back was lost for a local network error over IPv4 (then `lost_hop`
says why), or there is another cause. -/
theorem held_syn (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    {tx : Tx} (syn : tx.seg.isSyn = true) (held : ConnectionNow codeOffsets s r d.nm fun _ log =>
      ended (proj (entries log)) = false ∧ tx ∈ txs (proj (entries log)) ∧
        ∀ tx ∈ txs (proj (entries log)), tx.seg.isSyn = true → Withheld (tcpNameId d.nm) d.toFlow.pair tx r.tcpLog) :
    (∃ a more, d.remote.address = .V4 a ∧
      .unsentSeg (tcpNameId d.nm) d.toFlow.pair tx more (.refused .localNetwork) true ∈
        TcpLayerTopJoin.project r.tcpLog) ∨
      NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem again_due (stood : Stood codeOffsets s n state m g r) (rest : AtRest state (msOf clock)) (dialled : d ∈ g.dials)
    (bare : s.medium = .Ip) (quiet : g.got.length = d.got) (runs : ¬ Over codeOffsets s r d.nm) {last : Int}
    (went : (synTimes g s.medium d).getLast? = some last) :
    clock < max last 0 + 1000 * (1000 * 2 ^ ((synTimes g s.medium d).length - 1) + 1) ∨
      BackedOff codeOffsets s r clock (max last 0) d ∨
        NoSyn codeOffsets s r g False state.ifaceState.cx.addressing clock d := sorry

theorem on_link6 (stood : Stood codeOffsets s n state m g r) {st : IpLayerTop.IpEvolvedState}
    (run : ControlRun s.ip (ipStart s) r.ipLog st) (six : isV6 d.remote.address = true)
    (near : OnNetworkFrom state.ifaceState.cx.addressing d.source d.remote.address) :
    FictionetSpec.Ip.Host.onLinkTo6 (st.hostConfig s.ip) (RfcFormIpReading.ipAddrOf d.remote.address) = true := sorry

theorem waiting_hop6_asked {t : Nat} (stood : Stood codeOffsets s n state m g r) (rest : AtRest state t) {hop : List UInt8}
    (waits : LinkWaits s r hop) (six : hop.length ≠ 4) : ∃ sent ∈ g.sent, AsksFor s.medium sent.2 hop := sorry

end StackAccept.FinalOpen
