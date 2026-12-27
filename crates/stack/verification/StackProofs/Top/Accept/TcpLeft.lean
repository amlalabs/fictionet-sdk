import StackProofs.Acceptance.ControlOwed
import StackProofs.Top.Accept.CrossedTcp

/-! # `RecordsHold.tcpLeft`: TCP leaves alone only control packets, while its rules are not finished

A reached state has the clause for the form TCP is proved to meet (`PublicTcpReached`), and the text's rules are
that form at the offsets of this code (`tcpRules_code`), as in `crossed_tcp`. -/

open fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem tcp_left {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {o : Offsets} {s : Settings}
    (rules : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle s.tcp s.mtu s.tcpKey s.cookieKey)
    (config : s.tcp = m.base.tcpCfg) (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey)
    (cookieKey : s.cookieKey = m.base.cookieKey) :
    LeftOnly (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle (fun log _ => ¬ (tcpRules o s).Finished log)
      r.tcpLog r.tcpEvents := by
  rw [rules, config, mtu, key, cookieKey, records.tcpLog, records.tcpEvents]
  exact reached.tcp.2.1

#print axioms tcp_left

end StackAccept
