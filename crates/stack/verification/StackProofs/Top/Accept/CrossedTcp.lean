import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `RecordsHold.crossed.tcp`: TCP's record is allowed by TCP's rules

The clause is `Crossed.tcp` (Acceptance/Rules.lean): `Kept (tcpRules o s) tcpReadingWithSettle` of TCP's
log and of what passed at its sides. A reached state has it for the form TCP is proved to meet
(`PublicCrossed.tcp`), and the text's rules are that form once the offsets are TCP's own
(`tcpRules_eq`) and the settings are the ones the state was made with.

The equations on the offsets and the settings are premises here: the start of the trace owes them
(`MadeAsAsked`, and the choice of the offsets), not the poll. -/

open fictionet_stack Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

/-- TCP's record at a reached state is allowed by the text's TCP rules. `rules` is what `tcpRules_eq`
gives once the offsets are TCP's own. -/
theorem crossed_tcp {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {o : Offsets} {s : Settings}
    (rules : tcpRules o s = TcpLayerTopJoin.openResolutionFormWithSettle s.tcp s.mtu s.tcpKey s.cookieKey)
    (config : s.tcp = m.base.tcpCfg) (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey)
    (cookieKey : s.cookieKey = m.base.cookieKey) :
    Kept (tcpRules o s) TcpLayerTopJoin.tcpReadingWithSettle r.tcpLog r.tcpEvents := by
  rw [rules, config, mtu, key, cookieKey, records.tcpLog, records.tcpEvents]
  exact reached.crossed.tcp

#print axioms crossed_tcp

end StackAccept
