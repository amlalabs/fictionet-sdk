import StackProofs.Top.Accept.ConnectionsRead
import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Glue.PollNetTraceReached

/-! # The whole-stack statement, `RecordsHold.read`, of a reached state

Every connection on TCP's record at a reached state can be read with the option values this code takes
(`connections_read`, with the offsets of the code and the settings the state was made with). -/

open fictionet_stack
open TcpProtoSpec.HostForm (names)
open TcpProtoSpec.HostCalls (toHostLog tcpNameId)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem connections_read_reached {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {s : Settings} (config : s.tcp = m.base.tcpCfg)
    (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey) (cookieKey : s.cookieKey = m.base.cookieKey) :
    ∀ nm, tcpNameId nm ∈ names (toHostLog (TcpLayerTopJoin.project r.tcpLog)) →
      ConnectionNow codeOffsets s r nm fun _ _ => True :=
  connections_read
    (by rw [config, mtu, key, cookieKey, records.tcpLog, records.tcpEvents]; exact reached.tcp.1)
    (tcpHost_code s _) (codeOffsets_cookie s) fun _ _ => rfl

end StackAccept
