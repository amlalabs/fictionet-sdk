import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Accept.CrossedTcp
import StackProofs.Top.Accept.TcpRulesOfCode

/-! # `RecordsHold.tcpLeft`: TCP leaves a packet alone only while it is busy

A reached state has the clause for the form TCP is proved to meet (`PublicTcpReached`), and the text's rules are
that form at the offsets of this code (`tcpRules_code`), as in `crossed_tcp`. -/

open fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem tcpBusy_code (s : Settings) :
    TcpBusy codeOffsets s = TcpTop.LeftBusy s.tcp s.tcpKey s.cookieKey s.mtu := by
  unfold TcpBusy TcpTop.LeftBusy
  simp only [tcpRules_code, tcpHost_code, codeOffsets_cookie]

theorem tcp_left {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {s : Settings}
    (config : s.tcp = m.base.tcpCfg) (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey)
    (cookieKey : s.cookieKey = m.base.cookieKey) :
    LeftOnly (tcpRules codeOffsets s) TcpLayerTopJoin.tcpReadingWithSettle (TcpBusy codeOffsets s) r.tcpLog r.tcpEvents := by
  rw [tcpRules_code, tcpBusy_code, config, mtu, key, cookieKey, records.tcpLog, records.tcpEvents]
  exact reached.tcp.2.1

#print axioms tcp_left

end StackAccept
