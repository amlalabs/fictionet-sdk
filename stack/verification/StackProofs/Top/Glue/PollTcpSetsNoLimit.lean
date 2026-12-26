import StackProofs.Top.Glue.PollTcpTableRanSettings
import FictionetStack.Groups.sockets_tcp_hop_limit_setting

/-! # No setting an open or `set_options` gives is the limit R2

A timeout the program sets is the user timeout (RFC 9293 3.9.1.1), and never the limit R2 (RFC 1122 4.2.3.5). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpSetting)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts next : sockets.tcp.TcpSockets TM TE B G C O}
  {nm : TcpName} {calls : HostCalls}

/-- No host call sets the limit R2. -/
private def NoLimit (calls : HostCalls) : Prop := ∀ c ∈ calls, ∀ nm ms data, c.1 ≠ .inl (.Set nm (.R2Ms ms), data)

private theorem no_limit_of_step {setting : Option TcpSetting} (run : tcpGiveStep tcp ts nm setting = ok (calls, next))
    (other : ∀ ms, setting ≠ some (.R2Ms ms)) : NoLimit calls := by
  cases setting with
  | none => cases Library.ok_inj run; exact List.forall_mem_nil _
  | some setting =>
    obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
    obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
    cases Library.ok_inj asked
    cases Library.ok_inj run
    refine List.forall_mem_singleton.mpr fun _ ms _ is => other ms ?_
    cases is
    rfl

/-- A step that is left out where the setting stays. -/
private theorem no_limit_of_change {same : Bool} {X : Type} {pick : Result X} {of : X → TcpSetting}
    (run : (if same then ok ([], ts) else do
      let x ← pick
      tcpGiveStep tcp ts nm (some (of x))) = ok (calls, next))
    (other : ∀ x, pick = ok x → ∀ ms, of x ≠ .R2Ms ms) : NoLimit calls := by
  cases same with
  | true => cases Library.ok_inj run; exact List.forall_mem_nil _
  | false =>
    obtain ⟨x, picked, run⟩ := Library.bind_ok_inv run
    exact no_limit_of_step run fun ms is => other x picked ms (Option.some.inj is)

private theorem hop_limit_setting_other {limit : Option U8} {setting : TcpSetting}
    (run : sockets.tcp.hop_limit_setting limit = ok setting) (ms : U64) : setting ≠ .R2Ms ms := by
  rintro rfl
  unfold sockets.tcp.hop_limit_setting at run
  cases limit <;> cases Library.ok_inj run

theorem tcpGiveChangedCalls_no_limit {old new : sockets.tcp.Settings}
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ∀ c ∈ calls, ∀ nm ms data, c.1 ≠ .inl (.Set nm (.R2Ms ms), data) := by
  obtain ⟨same, -, named⟩ := Library.bind_ok_inv named
  cases same with
  | true => cases Library.ok_inj named; exact List.forall_mem_nil _
  | false =>
    obtain ⟨_, one, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, two, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, three, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, -, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, four, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, five, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, -, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, six, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, -, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, seven, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, eight, named⟩ := Library.bind_ok_inv named
    obtain ⟨_, nine, named⟩ := Library.bind_ok_inv named
    cases Library.ok_inj named
    simp only [List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨no_limit_of_step one (by split <;> nofun), no_limit_of_step two (by split <;> nofun)⟩,
      no_limit_of_step three (by split <;> nofun)⟩, no_limit_of_change four fun _ => hop_limit_setting_other⟩,
      no_limit_of_step five (by split <;> nofun)⟩, no_limit_of_change six fun _ _ => nofun⟩,
      no_limit_of_step seven (by split <;> nofun)⟩, no_limit_of_step eight (by split <;> nofun)⟩,
      no_limit_of_step nine (by split <;> nofun)⟩

#print axioms tcpGiveChangedCalls_no_limit

end StackGlue.Poll
