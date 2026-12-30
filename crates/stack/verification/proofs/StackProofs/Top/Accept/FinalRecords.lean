import StackProofs.Top.Accept.ConnectionsReadReached
import StackProofs.Top.Accept.FinalClock
import StackProofs.Top.Accept.IpRecord
import StackProofs.Top.Accept.CrossedAnswered
import StackProofs.Top.Accept.CrossedLowerLeftOut
import StackProofs.Top.Accept.CrossedTcp
import StackProofs.Top.Accept.CrossedUdp
import StackProofs.Top.Accept.CrossedUpper
import StackProofs.Top.Accept.LinkLeftRun
import StackProofs.Top.Accept.UdpLeft
import StackProofs.Top.Accept.DatagramsRead
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Accept.TcpLeft

/-! # The last join: `RecordsHold` after one call

The records after one call of a program meet the rules of the four layers, from what stands before the
call. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

theorem CallRan.recordsHold (c : CallRan codeOffsets s n call m next seen entries calls items g r step) :
    RecordsHold codeOffsets s (r.and (recordsSeen seen items)) where
  crossed :=
    { lower := LowerKept.of_left_out c.there c.holds c.starts c.records
      inside := by
        obtain ⟨_, _, _, _, _, _, at_⟩ := StackAcceptJoin.reached_ip c.there
        unfold ipStart
        rw [c.holds.ip, c.holds.medium, c.records.ipLog]
        exact ⟨⟨.none, at_.control.crossed.turned, nofun⟩, c.there.crossed.inside⟩
      tcp := crossed_tcp c.there c.records (tcpRules_code s) c.holds.tcp c.holds.mtu c.holds.tcpKey c.holds.cookieKey
      udp := crossed_udp c.there c.records c.holds.udpFacts c.holds.udpStart
      datagrams := datagrams_read_reached c.there c.records
      upper := crossed_upper c.there c.records
      answered := crossed_answered c.there c.records
      segments := crossed_segments c.there c.records (tcpRules_code s) c.holds.tcp c.holds.mtu c.holds.tcpKey
        c.holds.cookieKey }
  read := connections_read_reached c.there c.records c.holds.tcp c.holds.mtu c.holds.tcpKey c.holds.cookieKey
  control := ip_controlled c.there c.records c.holds
  linkLeft := LinkLeft.of_reached c.there c.holds c.starts c.records
  ipLeft := ip_left c.there c.records c.holds c.ipTimesAfter
  tcpLeft := tcp_left c.there c.records c.holds.tcp c.holds.mtu c.holds.tcpKey c.holds.cookieKey
  udpLeft := udpLeft_reached c.there c.records

end StackAccept
