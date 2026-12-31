import StackProofs.Top.Accept.RecordsOf
import StackProofs.Top.Accept.TcpRulesOfCode
import StackProofs.Top.Glue.PollNetTraceReached
import TcpLayer.Top.Calls.ListenerEnds

/-! # The whole-stack statement, `RecordsHold.listens`, of a reached state

`TcpRel.listener_ended_by_user` with the offsets of the code and the settings the state was made with. -/

open fictionet_stack
open TcpProtoSpec

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

theorem listeners_stay {p : PublicProfile} {state : p.State} {m : PublicModel p} {n : Nat} {r : Records}
    (reached : PublicReached p state m) (records : RecordsOf n m r) {s : Settings} (config : s.tcp = m.base.tcpCfg)
    (mtu : s.mtu = m.base.mtu) (key : s.tcpKey = m.base.tcpKey) (cookieKey : s.cookieKey = m.base.cookieKey) (nm) :
    ¬ ConnectionNow codeOffsets s r nm fun _ log =>
      ended (proj (entries log)) = true ∧ pastListen log = false ∧ userEnded log = false := by
  rintro ⟨cs, c, log, named, reads, now, -, over, first, stays⟩
  have rel := reached.tcp.1
  rw [← config, ← mtu, ← key, ← cookieKey, ← records.tcpLog, ← records.tcpEvents] at rel
  rw [tcpHost_code, codeOffsets_cookie] at reads
  obtain ⟨synless, passive⟩ := Bool.or_eq_false_iff.mp first
  obtain ⟨t, call, there, left⟩ := TcpTop.TcpRel.listener_ended_by_user rel reads named now over (by simpa using synless)
    fun _ _ _ _ there => List.any_eq_false.mp passive _ there rfl
  exact List.any_eq_false.mp stays _ there (by rcases left with rfl | rfl | rfl <;> rfl)

end StackAccept
