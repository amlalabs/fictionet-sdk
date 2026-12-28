import CoreProofs.Lemmas.Loop.Admissible
import Library
import StorageLaws
import StackProofs.Top.Glue.PollRelation
import FictionetStack.Groups.next_config_gen
import StackProofs.Top.Glue.SocketUdpDrains
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports
import FictionetLayerUdp.Groups.Udp_next_sender_deferred_loop
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_54d542bc0ea547ed
import StackProofs.Effect.Stack.ConfigGen
import FictionetStack.Groups.Stack_poll_maintenance_now
import FictionetStack.Groups.Stack_sync6
import FictionetStack.Groups.iface_InterfaceOf_pull_phase
import FictionetStack.Groups.sockets_SocketSet_Insts_Fictionet_stackUpper_pull
import FictionetLayerUdp.Groups.Udp_next_sender_maybe_deferred

/-! Pull preparation, UDP quiet-check semantics, send-error drain traces, and
maintenance ordering for the typed poll. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpQuiet

variable {UM UE Meta Payload UdpRows Addresses : Type}

private theorem first_waiting_loop_spec
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    (rows : Usize) :
    ∀ (fuel : Nat) (atIdx : Usize), rows.val - atIdx.val = fuel →
      ∃ out, sockets.udp.UdpSockets.first_waiting_loop udp s rows atIdx = ok out ∧
        (out = core.num.Usize.MAX ↔
          ∀ (i : Usize) sock, atIdx.val ≤ i.val → i.val < rows.val →
            udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
              s.udp.rows i = ok (some sock) →
            sock.tx.len = 0#usize) := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx hfuel
    have hge : ¬ (atIdx < rows) := by scalar_tac
    refine ⟨core.num.Usize.MAX, ?_, ?_⟩
    · rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_right hge]
    · constructor
      · intro _ i sock hlo hhi _
        omega
      · intro _; rfl
  | succ fuel ih =>
    intro atIdx hfuel
    have hlt : atIdx < rows := by scalar_tac
    obtain ⟨o, _, hrow, _⟩ := rowsLaw.1 s.udp.rows atIdx
    cases o with
    | none =>
      have htx : sockets.udp.UdpSockets.tx_len udp s atIdx = ok 0#usize := by
        unfold sockets.udp.UdpSockets.tx_len
        rw [hrow, Std.bind_ok]
      have hnotGt : ¬ (0#usize > 0#usize) := by decide
      obtain ⟨next, hadd, hnext⟩ := Library.ok_of_spec
        (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
      have h1 : (1#usize : Usize).val = 1 := rfl
      obtain ⟨out, htail, hiff⟩ := ih next (by omega)
      refine ⟨out, ?_, ?_⟩
      · rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
        simp only [htx, Std.bind_ok, hnotGt, ↓reduceIte, hadd, htail]
      · rw [hiff]
        constructor
        · intro hall i sock hlo hhi hread
          by_cases heq : i = atIdx
          · subst heq
            rw [hrow] at hread
            cases Library.ok_inj hread
          · have hne : i.val ≠ atIdx.val := fun h => heq (UScalar.eq_of_val_eq h)
            exact hall i sock (by omega) hhi hread
        · intro hall i sock hlo hhi hread
          exact hall i sock (by omega) hhi hread
    | some sock =>
      have htx : sockets.udp.UdpSockets.tx_len udp s atIdx = ok sock.tx.len := by
        unfold sockets.udp.UdpSockets.tx_len
        rw [hrow, Std.bind_ok]
      by_cases hgt : sock.tx.len > 0#usize
      · have hneMax : atIdx ≠ core.num.Usize.MAX := by
          intro h
          have hltVal : atIdx.val < rows.val := hlt
          have hmax : core.num.Usize.MAX.val = Usize.max := rfl
          have hrowsLe : rows.val ≤ Usize.max := by scalar_tac
          rw [h, hmax] at hltVal
          omega
        refine ⟨atIdx, ?_, ?_⟩
        · rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
          simp only [htx, Std.bind_ok, hgt, ↓reduceIte]
        · constructor
          · intro hEq
            exact absurd hEq hneMax
          · intro hall
            have h0 := hall atIdx sock (Nat.le_refl _) hlt hrow
            have hgtVal : 0 < sock.tx.len.val := hgt
            have h0Val : (0#usize : Usize).val = 0 := rfl
            rw [h0, h0Val] at hgtVal
            omega
      · have hzero : sock.tx.len = 0#usize := by scalar_tac
        obtain ⟨next, hadd, hnext⟩ := Library.ok_of_spec
          (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        obtain ⟨out, htail, hiff⟩ := ih next (by omega)
        refine ⟨out, ?_, ?_⟩
        · rw [sockets.udp.UdpSockets.first_waiting_loop.eq_def, ite_eq_left hlt]
          simp only [htx, Std.bind_ok, hgt, ↓reduceIte, hadd, htail]
        · rw [hiff]
          constructor
          · intro hall i sock' hlo hhi hread
            by_cases heq : i = atIdx
            · subst heq
              rw [hrow] at hread
              obtain rfl := Option.some.inj (Library.ok_inj hread)
              exact hzero
            · have hne : i.val ≠ atIdx.val := fun h => heq (UScalar.eq_of_val_eq h)
              exact hall i sock' (by omega) hhi hread
          · intro hall i sock' hlo hhi hread
            exact hall i sock' (by omega) hhi hread

/-- `UdpSockets.waiting` always returns a boolean, and returns `false`
precisely when every live UDP row has an empty send queue (given that
`count = 0` implies no row holds queued datagrams). -/
theorem udp_waiting_false_iff
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    {n : Usize}
    (countRead : udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      s.udp.rows = ok n)
    (emptyZero : s.count = 0#usize →
      ∀ (i : Usize) sock, i.val < n.val →
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          s.udp.rows i = ok (some sock) →
        sock.tx.len = 0#usize) :
    (∃ b, sockets.udp.UdpSockets.waiting udp s = ok b) ∧
    (sockets.udp.UdpSockets.waiting udp s = ok false ↔
      ∀ (i : Usize) sock, i.val < n.val →
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          s.udp.rows i = ok (some sock) →
        sock.tx.len = 0#usize) := by
  by_cases hcnt : s.count = 0#usize
  · have hrun : sockets.udp.UdpSockets.waiting udp s = ok false := by
      unfold sockets.udp.UdpSockets.waiting
      rw [ite_eq_left hcnt]
    refine ⟨⟨false, hrun⟩, ?_⟩
    rw [hrun]
    exact ⟨fun _ => emptyZero hcnt, fun _ => rfl⟩
  · by_cases hone : n = 1#usize
    · obtain ⟨o, _, hrow, _⟩ := rowsLaw.1 s.udp.rows 0#usize
      cases o with
      | none =>
        have htx : sockets.udp.UdpSockets.tx_len udp s 0#usize = ok 0#usize := by
          unfold sockets.udp.UdpSockets.tx_len
          rw [hrow, Std.bind_ok]
        have hrun : sockets.udp.UdpSockets.waiting udp s = ok false := by
          unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.rows
          simp only [hcnt, ↓reduceIte, countRead, Std.bind_ok, hone, htx]
          rfl
        refine ⟨⟨false, hrun⟩, ?_⟩
        rw [hrun]
        constructor
        · intro _ i sock hi hread
          have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by rw [hone] at hi; exact Nat.lt_one_iff.mp hi)
          subst hi0
          rw [hrow] at hread
          cases Library.ok_inj hread
        · intro _; rfl
      | some sock =>
        have htx : sockets.udp.UdpSockets.tx_len udp s 0#usize = ok sock.tx.len := by
          unfold sockets.udp.UdpSockets.tx_len
          rw [hrow, Std.bind_ok]
        have hrun : sockets.udp.UdpSockets.waiting udp s = ok (decide (sock.tx.len > 0#usize)) := by
          unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.rows
          simp only [hcnt, ↓reduceIte, countRead, Std.bind_ok, hone, htx]
        refine ⟨⟨_, hrun⟩, ?_⟩
        rw [hrun, Result.ok.injEq, decide_eq_false_iff_not]
        constructor
        · intro hng i sock' hi hread
          have hi0 : i = 0#usize := UScalar.eq_of_val_eq (by rw [hone] at hi; exact Nat.lt_one_iff.mp hi)
          subst hi0
          rw [hrow] at hread
          obtain rfl := Option.some.inj (Library.ok_inj hread)
          scalar_tac
        · intro hall
          have h0 := hall 0#usize sock (by rw [hone]; decide) hrow
          rw [h0]
          decide
    · obtain ⟨out, hloop, hiff⟩ := first_waiting_loop_spec udp rowsLaw s n n.val 0#usize (by simp)
      have hrun : sockets.udp.UdpSockets.waiting udp s = ok (out != core.num.Usize.MAX) := by
        unfold sockets.udp.UdpSockets.waiting sockets.udp.UdpSockets.first_waiting
          sockets.udp.UdpSockets.rows
        simp only [hcnt, ↓reduceIte, countRead, Std.bind_ok, hone, hloop]
      refine ⟨⟨_, hrun⟩, ?_⟩
      rw [hrun, Result.ok.injEq]
      constructor
      · intro hne
        have hEq : out = core.num.Usize.MAX := by simpa using hne
        intro i sock hi hread
        exact (hiff.mp hEq) i sock (Nat.zero_le _) hi hread
      · intro hall
        have hEq : out = core.num.Usize.MAX := hiff.mpr (fun i sock _ hi hread => hall i sock hi hread)
        simp [hEq]

end UdpQuiet

section SendErrorDrain

variable {UM UE Meta Payload UdpRows Addresses : Type}

/-- UDP's own pulls, from a state that owes a SEND error until none is owed: what
`report_failed_v6` does to the UDP state. -/
inductive UdpSendErrorDrain
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses) (now : U64) :
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses →
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses → Prop where
  | done {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
      (noneErr : u.send_error = none) :
      UdpSendErrorDrain mem now u u
  | step {u mid out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
      {why : fictionet_interface_datagrams.SendRefusal} {p : layer.Pulled UdpLayerSim.Ab}
      (someErr : u.send_error = some why)
      (pull : (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull u now = ok (p, mid))
      (rest : UdpSendErrorDrain mem now mid out) :
      UdpSendErrorDrain mem now u out

/-- The drain, without its reports. -/
theorem _root_.StackGlue.UdpRefusalPulls.toDrain
    {mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses} {now : U64}
    {u out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {reports : List UdpLayerSim.Ab}
    (run : UdpRefusalPulls mem now u reports out) : UdpSendErrorDrain mem now u out := by
  induction run with
  | done noErr => exact .done noErr
  | step someErr pull _ ih => exact .step someErr pull ih

end SendErrorDrain

section PullPhase

variable {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- Exact sequencing of `Stack.poll_maintenance_now` for the typed `SocketSet`:
optional `drain_link_up`, then `pull_transports` at the post-drain clock,
then `Stack.sync6`. -/
theorem poll_maintenance_now_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : Stack R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :
    Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s ss =
      (do
        let (lower, afterLink) ←
          if (s.link.owed_up_len > 0#usize) || (s.last_now ≥ s.link_due)
          then Stack.drain_link_up (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp) s ss
          else ok (s, ss)
        let afterPull ← sockets.upper.SocketSet.pull_transports tcp udp afterLink lower.last_now
        let (changed, synced) ← Stack.sync6 lower
        ok (changed, synced, afterPull)) := by
  unfold Stack.poll_maintenance_now Stack.pull
  dsimp only [sockets.SocketSet.Insts.Fictionet_stackUpper]
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.pull
  simp only [Std.bind_assoc]
  congr 1
  funext drained
  obtain ⟨lower, afterLink⟩ := drained
  simp only [Std.bind_assoc, uncurry_apply_pair, Std.bind_ok]

/-- Exact sequencing of `InterfaceOf.pull_phase`: runs `poll_maintenance_now`,
captures `udp_quiet` before any `sync_sockets_slow`, and syncs sockets only
when `sync6` reported a change and `needs_config_sync` holds. -/
theorem pull_phase_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {changed : Bool} {s1 : Stack R MB}
    {ss1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    (hmaint : Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      self.stack ss = ok (changed, s1, ss1)) :
    iface.InterfaceOf.pull_phase tcp udp self ss =
      (if changed
       then do
         let needs ← facade.needs_config_sync ss1.config_gen s1.config_gen
         if needs
         then do
           let ss2 ← iface.InterfaceOf.sync_sockets_slow tcp udp { self with stack := s1 } ss1
           ok (ss1.udp_quiet, { self with stack := s1 }, ss2)
         else ok (ss1.udp_quiet, { self with stack := s1 }, ss1)
       else ok (ss1.udp_quiet, { self with stack := s1 }, ss1)) := by
  unfold iface.InterfaceOf.pull_phase
  rw [hmaint, Std.bind_ok]
  cases changed <;> simp [StackEffect.config_gen_eq]

end PullPhase

#print axioms udp_waiting_false_iff
#print axioms poll_maintenance_now_eq
#print axioms pull_phase_eq
end StackGlue.Poll
