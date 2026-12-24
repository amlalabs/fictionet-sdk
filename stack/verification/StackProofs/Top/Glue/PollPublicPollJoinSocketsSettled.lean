import StackProofs.Top.Glue.PollNetTraceStepQuietPollCore
import StackProofs.Top.Glue.PollNetTraceTcpFrame
import StackProofs.Top.Glue.PollClosingSweepRows

/-! # The closing sweep as host calls on the TCP layer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {mem : fictionet_layer_tcp.memory.Memory TM B G C O} {laws : TcpLayerTopInv.TcpStorageLaws mem} {mtu : U32}
  {opens : Usize → Prop} {timed : Bool}

/-- A settlement and a pull of a report are calls the program does not make. -/
private theorem no_user_cons {q} {a} {calls : List (TcpSettleCall × TcpSettleAnswer)}
    (none_ : ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e) :
    ∀ e ∈ tcpHostEvents ((.inr q, .inr a) :: calls), ¬ TcpUserEvent e := by
  rintro e (_ | ⟨_, _ | ⟨_, here⟩⟩)
  · exact id
  · exact id
  · exact none_ e here

/-- Each pull of a report is a host call, at the time of the pulls. -/
theorem TcpPullSteps.hostRan {now : U64} {a b : fictionet_layer_tcp.Tcp TM B G C O} {reports}
    (steps : TcpPullSteps mem now a reports b) :
    ∃ calls, TcpHostRan mem laws mtu opens timed now a calls b ∧ ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e := by
  induction steps with
  | nil s => exact ⟨[], .nil s, List.forall_mem_nil _⟩
  | @cons _ _ _ report _ read _ ih =>
    obtain ⟨calls, ran, quiet⟩ := ih
    refine ⟨(.inr (.inr ()), .inr (.inr report)) :: calls, .call trivial trivial ?_ ran, no_user_cons quiet⟩
    dsimp only [tcpTakesOf] at read
    simp [read]

/-- A settlement takes no time: it is a host call at any. -/
theorem TcpSettleSteps.hostRan (now : U64) {a b : fictionet_layer_tcp.Tcp TM B G C O} {settled : List Usize}
    (steps : TcpSettleSteps mem a settled b) :
    ∃ calls, TcpHostRan mem laws mtu (fun _ => True) timed now a calls b ∧
      ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e := by
  induction steps with
  | nil s => exact ⟨[], .nil s, List.forall_mem_nil _⟩
  | @cons _ _ _ at_ _ read _ ih =>
    obtain ⟨calls, ran, quiet⟩ := ih
    exact ⟨(.inr (.inl at_), .inr (.inl true)) :: calls, .call trivial trivial (by simp [read]) ran,
      no_user_cons quiet⟩

variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The sweep at the end of a poll: host calls alone, at the clock of the TCP table, and nothing outside the
TCP table. -/
theorem finish_egress_poll_ran (laws : TcpLayerTopInv.TcpStorageLaws Mem) (mtu : U32) {ss out : Socks} {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll tcp udp ss = ok (swept, out)) :
    out = { ss with tcp := out.tcp, arrived_changed := false } ∧
      ∃ calls, TcpHostRan Mem laws mtu (fun _ => True) timed ss.tcp.now ss.tcp.host calls out.tcp.host ∧
        ∀ e ∈ tcpHostEvents calls, ¬ TcpUserEvent e := by
  unfold sockets.upper.SocketSet.finish_egress_poll at run
  cases touched : ss.tcp.touched with
  | false =>
    rw [touched, ite_eq_right Bool.false_ne_true] at run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨rfl, [], .nil _, List.forall_mem_nil _⟩
  | true =>
    rw [touched, ite_eq_left rfl] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases pending : ss.tcp.pending with
    | false =>
      rw [pending, ite_eq_right Bool.false_ne_true] at run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨rfl, [], .nil _, List.forall_mem_nil _⟩
    | true =>
      rw [pending, ite_eq_left rfl] at run
      obtain ⟨⟨_, ts⟩, settle, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨rfl, ?_⟩
      obtain ⟨_, _, _, _, _, pulls, settles, agree, _⟩ :=
        tcp_settle_pending_rows laws.rows (Machines.Storage.RowsAgree.refl _ _) settle
      obtain ⟨_, first, none₁⟩ := pulls.hostRan (laws := laws) (mtu := mtu) (opens := fun _ => True) (timed := timed)
      obtain ⟨_, next, none₂⟩ := settles.hostRan ss.tcp.now (laws := laws) (mtu := mtu) (timed := timed)
      exact ⟨_, (first.trans next).trans (.rows agree (.nil _)), by
        rw [List.append_nil, tcpHostEvents, List.flatMap_append]; exact List.forall_mem_append.mpr ⟨none₁, none₂⟩⟩

#print axioms finish_egress_poll_ran

end StackGlue.Poll
