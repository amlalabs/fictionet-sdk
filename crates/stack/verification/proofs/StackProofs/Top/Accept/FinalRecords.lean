import StackProofs.Top.Accept.ConnectionsReadReached
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.CrossedAnswered
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.CrossedTcp
import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.CrossedUpper
import StackProofs.Top.Accept.LinkLeftRun
import StackProofs.Top.Accept.ListenersStay
import StackProofs.Top.Accept.ResetsFirstOf
import StackProofs.Top.Accept.UdpLeft
import StackProofs.Top.Accept.DatagramsRead
import StackProofs.Top.Accept.EachToldHolds
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.TcpLeft
import TcpLayer.Top.Calls.LeftRow

/-! # The last join: `RecordsHold`

The records of a program meet the rules of the four layers, between two calls and after one. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

/-- The records of a state that is reached, with the settings it was made with, meet the rules. -/
private theorem records_hold {p : PublicProfile} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {r : Records}
    (there : PublicReached p state m) (records : RecordsOf n m r) (holds : HoldsSettings s m)
    (starts : StartsWithTicks n state.ifaceState.stack.last_now m) {now : Nat} (times : IpTimes s r.ipLog now)
    (carries : LinkCarries m) (unowed : state.sockets.udp.udp.send_error = none) (apart : SynsApart codeOffsets s r) :
    RecordsHold codeOffsets s r where
  crossed :=
    { lower := LowerKept.of_left_out there holds starts records
      inside := by
        obtain ⟨_, _, _, _, _, _, at_⟩ := StackAcceptJoin.reached_ip there
        unfold ipStart
        rw [holds.ip, holds.medium, records.ipLog]
        exact ⟨⟨.none, at_.control.crossed.turned, nofun⟩, fun pre e post st whole run =>
          there.crossed.inside pre e post st whole (IpLayerTop.runs_any_start run)⟩
      tcp := crossed_tcp there records (tcpRules_code s) holds.tcp holds.mtu holds.tcpKey holds.cookieKey
      udp := crossed_udp there records holds.udpFacts holds.udpStart
      datagrams := datagrams_read_reached there records
      upper := crossed_upper there records
      answered := crossed_answered there records
      segments := crossed_segments there records (tcpRules_code s) holds.tcp holds.mtu holds.tcpKey holds.cookieKey }
  read := connections_read_reached there records holds.tcp holds.mtu holds.tcpKey holds.cookieKey
  control := ip_controlled there records holds
  linkLeft := LinkLeft.of_reached there holds starts records
  ipLeft := ip_left there records holds times
  tcpLeft := tcp_left there records holds.tcp holds.mtu holds.tcpKey holds.cookieKey
  unreclaimed := by rw [records.tcpLog]; exact TcpTop.TcpRel.nothing_reclaimed there.tcp.1
  listens := listeners_stay there records holds.tcp holds.mtu holds.tcpKey holds.cookieKey
  udpLeft := udpLeft_reached there records
  udpSizes := ⟨in_one_piece there records holds, each_told there records holds carries unowed⟩
  resetsFirst := apart.resets_first there records.tcpLog

theorem Stands.recordsHold {p : PublicProfile} {s : Settings} {n : Nat} {iface : p.Iface} {sockets : p.Sockets} {g : Program}
    {r : Records} (stands : Stands codeOffsets s n iface sockets g r) : RecordsHold codeOffsets s r :=
  let ⟨_, _, stood⟩ := stands
  records_hold stood.with_.reached stood.with_.records stood.with_.holds stood.starts stood.with_.ipTimes
    stood.carries stood.with_.unowed stood.synsApart

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem CallRan.recordsHold (c : CallRan codeOffsets s n call m next seen entries calls items g r step)
    (apart : SynsApart codeOffsets s (r.and (recordsSeen seen items))) :
    RecordsHold codeOffsets s (r.and (recordsSeen seen items)) :=
  records_hold c.there c.records c.holds c.starts c.ipTimesAfter
    (c.stood.carries.step c.stood.with_.reached c.there c.ordered.valid)
    (c.stood.with_.reached.udpUnowed c.stood.with_.unowed call) apart

end StackAccept
