import StackProofs.Top.Glue.PollTcpTableRan
import StackProofs.Top.Glue.PollTcpTableHostKept
import FictionetStack.Groups.sockets_tcp_TcpSockets_give
import FictionetStack.Groups.sockets_tcp_millis_or_far
import FictionetStack.Groups.sockets_tcp_TcpSockets_set_options

/-! # `set_options` and the settings an open gives, as host calls -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O

theorem tcp_give_ran {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {setting : fictionet_interface_streams.tcp.TcpSetting}
    (run : sockets.tcp.TcpSockets.give tcp ts nm setting = ok ts') : TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp.TcpSockets.give at run
  obtain ⟨marked, mark, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, host⟩, call, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  cases Library.ok_inj run
  exact (TcpTableRan.of_host (tcp_mark_input_host mark)).trans
    (.of_host_call (call := .Set nm setting) ⟨nofun, nofun⟩ nofun nofun call)

theorem tcp_give_changed_ran {ts ts' : TcpSocks} {nm : fictionet_interface_streams.tcp.TcpName}
    {old new : sockets.tcp.Settings}
    (run : sockets.tcp.TcpSockets.give_changed tcp ts nm old new = ok ts') : TcpTableRan tcp laws mtu opens ts ts' := by
  have maybe : ∀ {one two : TcpSocks} {cond : Bool} {setting : fictionet_interface_streams.tcp.TcpSetting},
      (if cond then sockets.tcp.TcpSockets.give tcp one nm setting else ok one) = ok two →
      TcpTableRan tcp laws mtu opens one two := by
    intro one two cond setting step
    split at step
    · exact tcp_give_ran step
    · cases Library.ok_inj step; exact .refl _
  unfold sockets.tcp.TcpSockets.give_changed at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run; exact .refl _
  · unfold sockets.tcp.TcpSockets.give_each at run
    obtain ⟨ts1, h1, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts2, h2, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts3, h3, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts4, h4, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts5, h5, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts6, h6, run⟩ := Library.bind_ok_inv run
    obtain ⟨ts7, h7, run⟩ := Library.bind_ok_inv run
    have fourth : TcpTableRan tcp laws mtu opens ts3 ts4 := by
      split at h4
      · cases Library.ok_inj h4; exact .refl _
      · obtain ⟨_, _, given⟩ := Library.bind_ok_inv h4; exact tcp_give_ran given
    have sixth : TcpTableRan tcp laws mtu opens ts5 ts6 := by
      split at h6
      · cases Library.ok_inj h6; exact .refl _
      · obtain ⟨_, _, given⟩ := Library.bind_ok_inv h6; exact tcp_give_ran given
    have ran : TcpTableRan tcp laws mtu opens ts ts7 :=
      (maybe h1).trans <| (maybe h2).trans <| (maybe h3).trans <| fourth.trans <| (maybe h5).trans <| sixth.trans (maybe h7)
    split at run
    · obtain ⟨_, h8, h9⟩ := Library.bind_ok_inv run
      exact ran.trans ((tcp_give_ran h8).trans (tcp_give_ran h9))
    · cases Library.ok_inj run; exact ran

/-- `set_options` makes one host call for each setting that changes. -/
theorem public_tcp_set_options_ran {ts ts' : TcpSocks} {h : sockets.TcpHandle} {options : sockets.tcp.TcpOptions}
    {result : core.result.Result Unit sockets.tcp.OptionsError}
    (run : sockets.tcp.TcpSockets.set_options tcp ts h options = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp.TcpSockets.set_options at run
  obtain ⟨r, _, run⟩ := Library.bind_ok_inv run
  cases r with
  | Err _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Ok _ =>
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨opened, _, run⟩ := Library.bind_ok_inv run
      cases opened with
      | none => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .of_host rfl
      | some _ =>
        obtain ⟨_, given, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        refine .trans ?_ (tcp_give_changed_ran given)
        exact .of_host rfl

#print axioms public_tcp_set_options_ran

end StackGlue.Poll
