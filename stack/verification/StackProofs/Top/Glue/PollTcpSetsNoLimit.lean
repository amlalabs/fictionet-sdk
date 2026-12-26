import StackProofs.Top.Glue.PollTcpTableRanSettings
import FictionetStack.Groups.sockets_tcp_hop_limit_setting

/-! # What an open or `set_options` sets

A timeout the program sets is the user timeout (RFC 9293 3.9.1.1), and never the limit R2 (RFC 1122 4.2.3.5). No call
offers ECN. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName TcpSetting)
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "HostCalls" => List (TcpSettleCall × TcpSettleAnswer)

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O} {ts next : sockets.tcp.TcpSockets TM TE B G C O}
  {nm : TcpName} {calls : HostCalls}

/-- A setting the options of a socket have. -/
def OfOptions : TcpSetting → Prop
  | .R2Ms _ | .Ecn _ => False
  | _ => True

/-- Every SET among the calls is of an option. -/
private def SetsOptions (calls : HostCalls) : Prop :=
  ∀ c ∈ calls, ∀ nm setting data, c.1 = .inl (.Set nm setting, data) → OfOptions setting

private theorem options_of_step {setting : TcpSetting} (run : tcpGiveStep tcp ts nm (some setting) = ok (calls, next))
    (option : OfOptions setting) : SetsOptions calls := by
  obtain ⟨_, asked, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
  obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
  cases Library.ok_inj asked
  cases Library.ok_inj run
  refine List.forall_mem_singleton.mpr fun _ _ _ is => ?_
  cases is
  exact option

/-- A step that is left out where the setting stays. -/
private theorem options_of_changed {changed : Prop} [Decidable changed] {setting : TcpSetting}
    (run : tcpGiveStep tcp ts nm (if changed then some setting else none) = ok (calls, next))
    (option : OfOptions setting) : SetsOptions calls := by
  split at run
  · exact options_of_step run option
  · cases Library.ok_inj run; exact List.forall_mem_nil _

private theorem options_of_same {same : Bool} {X : Type} {pick : Result X} {of : X → TcpSetting}
    (run : (if same then ok ([], ts) else do
      let x ← pick
      tcpGiveStep tcp ts nm (some (of x))) = ok (calls, next))
    (option : ∀ x, pick = ok x → OfOptions (of x)) : SetsOptions calls := by
  cases same with
  | true => cases Library.ok_inj run; exact List.forall_mem_nil _
  | false =>
    obtain ⟨x, picked, run⟩ := Library.bind_ok_inv run
    exact options_of_step run (option x picked)

private theorem hop_limit_setting_option {limit : Option U8} {setting : TcpSetting}
    (run : sockets.tcp.hop_limit_setting limit = ok setting) : OfOptions setting := by
  unfold sockets.tcp.hop_limit_setting at run
  cases limit <;> (cases Library.ok_inj run; trivial)

theorem tcpGiveChangedCalls_options {old new : sockets.tcp.Settings}
    (named : tcpGiveChangedCalls tcp ts nm old new = ok calls) :
    ∀ c ∈ calls, ∀ nm setting data, c.1 = .inl (.Set nm setting, data) → OfOptions setting := by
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
    exact ⟨⟨⟨⟨⟨⟨⟨⟨options_of_changed one trivial, options_of_changed two trivial⟩, options_of_changed three trivial⟩,
      options_of_same four fun _ => hop_limit_setting_option⟩, options_of_changed five trivial⟩,
      options_of_same six fun _ _ => trivial⟩, options_of_changed seven trivial⟩, options_of_changed eight trivial⟩,
      options_of_changed nine trivial⟩

#print axioms tcpGiveChangedCalls_options

end StackGlue.Poll
