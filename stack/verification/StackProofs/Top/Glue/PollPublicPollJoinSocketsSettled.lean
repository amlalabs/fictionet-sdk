import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollClosingSweepRows

/-! # The closing sweep as host calls on the TCP layer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32}

theorem TcpHostRan.trans {a b c : fictionet_layer_tcp.Tcp TM B G C O}
    {first next : List (TcpSettleCall × TcpSettleAnswer)} (ab : TcpHostRan mem laws mtu a first b)
    (bc : TcpHostRan mem laws mtu b next c) : TcpHostRan mem laws mtu a (first ++ next) c := by
  induction ab with
  | nil => exact bc
  | call admitted ran _ ih => exact .call admitted ran (ih bc)
  | rows same _ ih => exact .rows same (ih bc)
  | room held _ ih => exact .room held (ih bc)

/-- Each pull of a report is a host call. -/
theorem TcpPullSteps.hostRan {now : U64} {a b : fictionet_layer_tcp.Tcp TM B G C O} {reports}
    (steps : TcpPullSteps mem now a reports b) : ∃ calls, TcpHostRan mem laws mtu a calls b := by
  induction steps with
  | nil s => exact ⟨[], .nil s⟩
  | @cons _ _ _ report _ read _ ih =>
    obtain ⟨calls, ran⟩ := ih
    refine ⟨(.inr (.inr ()), .inr (.inr report)) :: calls, .call (now := now) trivial ?_ ran⟩
    dsimp only [tcpTakesOf] at read
    simp [read]

theorem TcpSettleSteps.hostRan {a b : fictionet_layer_tcp.Tcp TM B G C O} {settled : List Usize}
    (steps : TcpSettleSteps mem a settled b) : ∃ calls, TcpHostRan mem laws mtu a calls b := by
  induction steps with
  | nil s => exact ⟨[], .nil s⟩
  | @cons _ _ _ at_ _ read _ ih =>
    obtain ⟨calls, ran⟩ := ih
    exact ⟨(.inr (.inl at_), .inr (.inl true)) :: calls, .call (now := 0#u64) trivial (by simp [read]) ran⟩

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The sweep at the end of a poll: host calls alone, and nothing outside the TCP table. -/
theorem finish_egress_poll_ran (laws : TcpLayerTopInv.TcpStorageLaws Mem) (mtu : U32) {ss out : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, out)) :
    out = { ss with tcp := out.tcp } ∧ ∃ calls, TcpHostRan Mem laws mtu ss.tcp.host calls out.tcp.host := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, [], .nil _⟩
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, [], .nil _⟩
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨ts, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨rfl, ?_⟩
      obtain ⟨_, _, _, _, _, pulls, settles, agree, _⟩ :=
        tcp_settle_pending_rows laws.rows (RowsAgree.refl _ _) settle
      obtain ⟨_, first⟩ := pulls.hostRan (laws := laws) (mtu := mtu)
      obtain ⟨_, next⟩ := settles.hostRan (laws := laws) (mtu := mtu)
      exact ⟨_, (first.trans next).trans (.rows agree (.nil _))⟩

#print axioms finish_egress_poll_ran

end StackGlue.Poll
