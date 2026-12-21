import CoreProofs.Lemmas.Loop.Admissible
import Library
import StorageLaws
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TransportReportDrain
import FictionetStack.Groups.next_config_gen
import FictionetStack.Groups.sockets_upper_SocketSet_pull_transports
import FictionetStack.Groups.sockets_udp_UdpSockets_set_sizes_loop0
import FictionetLayerUdp.Groups.Udp_next_sender_deferred_loop
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_54d542bc0ea547ed

/-! Pull preparation, UDP quiet-check semantics, send-error drain traces, and
maintenance ordering for the typed poll. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpQuiet

variable {UM UE Meta Payload UdpRows Addresses : Type}

private abbrev udpLayerTakes (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses) :=
  fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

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

private theorem next_sender_loop_none
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : UdpRows) (count : Usize)
    (noTx : ∀ (i : Usize) sock, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
      sock.tx.len = 0#usize) :
    ∀ (fuel : Nat) (atIdx seen : Usize),
      count.val - seen.val = fuel →
      (seen.val < count.val → atIdx.val < count.val) →
      fictionet_layer_udp.Udp.next_sender_loop mem t count atIdx seen = ok none := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx seen hfuel _
    have hge : ¬ (seen < count) := by scalar_tac
    rw [fictionet_layer_udp.Udp.next_sender_loop.eq_def, ite_eq_right hge]
  | succ fuel ih =>
    intro atIdx seen hfuel hat
    have hlt : seen < count := by scalar_tac
    have hatLt : atIdx.val < count.val := hat hlt
    obtain ⟨o, _, hrow, _⟩ := rowsLaw.1 t atIdx
    obtain ⟨seen1, haddS, hseen1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, haddA, hat1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hstep :
        (if at1 = count
          then fictionet_layer_udp.Udp.next_sender_loop mem t count 0#usize seen1
          else fictionet_layer_udp.Udp.next_sender_loop mem t count at1 seen1) = ok none := by
      split
      · exact ih 0#usize seen1 (by omega) (fun h => by scalar_tac)
      · rename_i hne
        have hneVal : at1.val ≠ count.val := fun h => hne (UScalar.eq_of_val_eq h)
        exact ih at1 seen1 (by omega) (fun _ => by omega)
    rw [fictionet_layer_udp.Udp.next_sender_loop.eq_def, ite_eq_left hlt, hrow, Std.bind_ok]
    cases o with
    | none =>
      simp only [haddS, haddA, Std.bind_ok, hstep]
    | some sock =>
      have hzero : sock.tx.len = 0#usize := noTx atIdx sock hatLt hrow
      have hnotGt : ¬ (sock.tx.len > 0#usize) := by rw [hzero]; decide
      simp only [hnotGt, ↓reduceIte, haddS, haddA, Std.bind_ok, hstep]

private theorem next_sender_deferred_loop_none
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (t : UdpRows) (count : Usize)
    (noTx : ∀ (i : Usize) sock, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
      sock.tx.len = 0#usize) :
    ∀ (fuel : Nat) (atIdx seen : Usize),
      count.val - seen.val = fuel →
      (seen.val < count.val → atIdx.val < count.val) →
      fictionet_layer_udp.Udp.next_sender_deferred_loop mem t count atIdx seen = ok none := by
  intro fuel
  induction fuel with
  | zero =>
    intro atIdx seen hfuel _
    have hge : ¬ (seen < count) := by scalar_tac
    rw [fictionet_layer_udp.Udp.next_sender_deferred_loop.eq_def, ite_eq_right hge]
  | succ fuel ih =>
    intro atIdx seen hfuel hat
    have hlt : seen < count := by scalar_tac
    have hatLt : atIdx.val < count.val := hat hlt
    obtain ⟨o, _, hrow, _⟩ := rowsLaw.1 t atIdx
    obtain ⟨seen1, haddS, hseen1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, haddA, hat1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    have hstep :
        (if at1 = count
          then fictionet_layer_udp.Udp.next_sender_deferred_loop mem t count 0#usize seen1
          else fictionet_layer_udp.Udp.next_sender_deferred_loop mem t count at1 seen1) = ok none := by
      split
      · exact ih 0#usize seen1 (by omega) (fun h => by scalar_tac)
      · rename_i hne
        have hneVal : at1.val ≠ count.val := fun h => hne (UScalar.eq_of_val_eq h)
        exact ih at1 seen1 (by omega) (fun _ => by omega)
    rw [fictionet_layer_udp.Udp.next_sender_deferred_loop.eq_def, ite_eq_left hlt, hrow, Std.bind_ok]
    cases o with
    | none =>
      simp only [haddS, haddA, Std.bind_ok, hstep]
    | some sock =>
      have hzero : sock.tx.len = 0#usize := noTx atIdx sock hatLt hrow
      have hnotGt : ¬ (sock.tx.len > 0#usize) := by rw [hzero]; decide
      simp only [hnotGt, ↓reduceIte, haddS, haddA, Std.bind_ok, hstep]

private theorem clear_deferred_loop_keeps_noTx
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : Usize) :
    ∀ (fuel : Nat) (t : UdpRows) (atIdx : Usize),
      count.val - atIdx.val = fuel →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t = ok count →
      (∀ (i : Usize) sock, i.val < count.val →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t i = ok (some sock) →
        sock.tx.len = 0#usize) →
      ∃ t', fictionet_layer_udp.Udp.clear_deferred_loop mem t count atIdx = ok t' ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.count t' = ok count ∧
        ∀ (i : Usize) sock, i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t' i = ok (some sock) →
          sock.tx.len = 0#usize := by
  intro fuel
  induction fuel with
  | zero =>
    intro t atIdx hfuel hcnt hnoTx
    have hge : ¬ (atIdx < count) := by scalar_tac
    refine ⟨t, ?_, hcnt, hnoTx⟩
    rw [fictionet_layer_udp.Udp.clear_deferred_loop.eq_def, ite_eq_right hge]
  | succ fuel ih =>
    intro t atIdx hfuel hcnt hnoTx
    have hlt : atIdx < count := by scalar_tac
    obtain ⟨o, back, hrow, hmut⟩ := rowsLaw.1 t atIdx
    obtain ⟨at1, hadd, hat1⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    have h1 : (1#usize : Usize).val = 1 := rfl
    cases o with
    | none =>
      have hsame : back none = t := rowsLaw.2.2.2 t atIdx back hmut
      obtain ⟨t', htail, hcnt', hnoTx'⟩ := ih t at1 (by omega) hcnt hnoTx
      refine ⟨t', ?_, hcnt', hnoTx'⟩
      rw [fictionet_layer_udp.Udp.clear_deferred_loop.eq_def, ite_eq_left hlt]
      simp only [hmut, Std.bind_ok, uncurry_apply_pair, hsame, hadd, htail]
    | some sock =>
      let sock' := { sock with deferred := false }
      let t1 := back (some sock')
      obtain ⟨hcnt1, hrows1⟩ := rowsLaw.2.1 t atIdx sock back hmut sock'
      have hnoTx1 : ∀ (i : Usize) s', i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t1 i = ok (some s') →
          s'.tx.len = 0#usize := by
        intro i s' hi hread
        rw [hrows1 i] at hread
        by_cases heq : i = atIdx
        · subst heq
          simp only [↓reduceIte, Result.ok.injEq, Option.some.injEq] at hread
          subst hread
          exact hnoTx i sock hi hrow
        · simp only [heq, ↓reduceIte] at hread
          exact hnoTx i s' hi hread
      obtain ⟨t', htail, hcnt', hnoTx'⟩ := ih t1 at1 (by omega) (hcnt1.trans hcnt) hnoTx1
      refine ⟨t', ?_, hcnt', hnoTx'⟩
      rw [fictionet_layer_udp.Udp.clear_deferred_loop.eq_def, ite_eq_left hlt]
      simp only [hmut, Std.bind_ok, uncurry_apply_pair, hadd]
      exact htail

private theorem udp_empty_sender_reads
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    {n : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (noTx : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.next_sender mem u = ok none ∧
      fictionet_layer_udp.Udp.next_sender_deferred mem u = ok none := by
  constructor
  · unfold fictionet_layer_udp.Udp.next_sender
    rw [countRead, Std.bind_ok]
    split
    · rename_i hlt
      simp only [Std.bind_ok]
      exact next_sender_loop_none mem rowsLaw u.rows n noTx n.val u.turn 0#usize (by simp) (fun _ => hlt)
    · simp only [Std.bind_ok]
      exact next_sender_loop_none mem rowsLaw u.rows n noTx n.val 0#usize 0#usize (by simp) (fun h => by scalar_tac)
  · unfold fictionet_layer_udp.Udp.next_sender_deferred
    rw [countRead, Std.bind_ok]
    split
    · rename_i hlt
      simp only [Std.bind_ok]
      exact next_sender_deferred_loop_none mem rowsLaw u.rows n noTx n.val u.turn 0#usize (by simp) (fun _ => hlt)
    · simp only [Std.bind_ok]
      exact next_sender_deferred_loop_none mem rowsLaw u.rows n noTx n.val 0#usize 0#usize (by simp) (fun h => by scalar_tac)

/-- With every UDP TX queue empty, an actual prepare offers nothing and
writes precisely its selection and any expired deferrals. -/
theorem udp_prepare_no_frame_when_rows_empty
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64)
    {n : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (noTx : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.tx.len = 0#usize) :
    ∃ written,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        mem u now = ok (none, written) := by
  have ⟨nextNone, nextDefNone⟩ := udp_empty_sender_reads mem rowsLaw u countRead noTx
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  cases hError : u.send_error with
  | some error =>
    refine ⟨{u with chosen := core.num.Usize.MAX}, ?_⟩
    change ok (none, {u with chosen := core.num.Usize.MAX, send_error := some error}) = _
    rw [← hError]
  | none =>
    by_cases hMax : u.deferred_at = core.num.U64.MAX
    · refine ⟨{u with chosen := core.num.Usize.MAX}, ?_⟩
      simp only [hMax, ↓reduceIte, nextNone, bind_ok, uncurry_apply_pair]
    · have selected : ∃ written,
          fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (none, written) := by
        by_cases hNow : now = u.deferred_at
        · refine ⟨u, ?_⟩
          unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
          simp only [hNow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, nextDefNone, bind_ok]
        · obtain ⟨rows, cleared, count, empty⟩ :=
            clear_deferred_loop_keeps_noTx mem rowsLaw n n.val u.rows 0#usize (by simp) countRead noTx
          let reset : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
            { u with rows := rows, deferred_at := core.num.U64.MAX }
          have clear : fictionet_layer_udp.Udp.clear_deferred mem u = ok reset := by
            unfold fictionet_layer_udp.Udp.clear_deferred
            rw [countRead, bind_ok, cleared, bind_ok]
          have next := (udp_empty_sender_reads mem rowsLaw reset count empty).1
          have later : (now != u.deferred_at) = true := by simpa using hNow
          refine ⟨reset, ?_⟩
          unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
          simp only [later, ↓reduceIte, clear, bind_ok, next]
      obtain ⟨written, selected⟩ := selected
      refine ⟨{written with chosen := core.num.Usize.MAX}, ?_⟩
      simp only [hMax, ↓reduceIte, selected, bind_ok, uncurry_apply_pair]

/-- With no pending UDP send error and every UDP row's transmit queue empty,
a UDP layer pull always returns `Pulled.Nothing` (and leaves the UDP host
exact when `deferred_at` is settled at `U64.MAX` or equals `now`). -/
theorem udp_quiet_pull_general
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64)
    {n : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (noErr : u.send_error = none)
    (noTx : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.tx.len = 0#usize) :
    ∃ u', (udpLayerTakes mem).pull u now = ok (.Nothing, u') ∧
      (u.deferred_at = core.num.U64.MAX ∨ now = u.deferred_at → u' = u) := by
  have nextNone := (udp_empty_sender_reads mem rowsLaw u countRead noTx).1
  have nextDefNone := (udp_empty_sender_reads mem rowsLaw u countRead noTx).2
  dsimp only [udpLayerTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple]
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
  rw [noErr]
  dsimp only
  by_cases hmax : u.deferred_at = core.num.U64.MAX
  · refine ⟨u, ?_, fun _ => rfl⟩
    simp only [hmax, ↓reduceIte, nextNone, Std.bind_ok]
    rfl
  · rw [ite_eq_right hmax]
    by_cases hnow : now = u.deferred_at
    · have hmid : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (none, u) := by
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
        simp only [hnow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, nextDefNone, Std.bind_ok]
      have hbind : (do
          let (at1, self2) ← fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now
          ok (self2, at1)) = ok (u, none) := by
        rw [hmid, Std.bind_ok]; rfl
      refine ⟨u, ?_, fun _ => rfl⟩
      rw [hbind, Std.bind_ok]
      rfl
    · have hbne : (now != u.deferred_at) = true := by simpa using hnow
      obtain ⟨t', hclear, hcnt', hnoTx'⟩ :=
        clear_deferred_loop_keeps_noTx mem rowsLaw n n.val u.rows 0#usize (by simp) countRead noTx
      let u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
        { u with rows := t', deferred_at := core.num.U64.MAX }
      have hcd : fictionet_layer_udp.Udp.clear_deferred mem u = ok u' := by
        unfold fictionet_layer_udp.Udp.clear_deferred
        rw [countRead, Std.bind_ok, hclear, Std.bind_ok]
      have hmid : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (none, u') := by
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
        simp only [hbne, ↓reduceIte, hcd, Std.bind_ok, (udp_empty_sender_reads mem rowsLaw u' hcnt' hnoTx').1]
      have hbind : (do
          let (at1, self2) ← fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now
          ok (self2, at1)) = ok (u', none) := by
        rw [hmid, Std.bind_ok]; rfl
      refine ⟨u', ?_, fun h => (h.elim hmax hnow).elim⟩
      rw [hbind, Std.bind_ok]
      rfl

/-- Exact no-op UDP pull when `deferred_at` is settled (`U64.MAX` or `now`). -/
theorem udp_quiet_pull_nothing
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64)
    {n : Usize}
    (countRead : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (noErr : u.send_error = none)
    (noTx : ∀ (i : Usize) sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some sock) →
      sock.tx.len = 0#usize)
    (settled : u.deferred_at = core.num.U64.MAX ∨ now = u.deferred_at) :
    (udpLayerTakes mem).pull u now = ok (.Nothing, u) := by
  obtain ⟨u', hrun, hsame⟩ := udp_quiet_pull_general mem rowsLaw u now countRead noErr noTx
  rw [hsame settled] at hrun
  exact hrun

end UdpQuiet

section SendErrorDrain

variable {UM UE Meta Payload UdpRows Addresses : Type}

/-- Finite sequence of `sockets.udp.pull_once` steps draining `send_error`
inside `UdpSockets.set_sizes_loop0` and `set_sizes_loop1`. -/
inductive UdpSendErrorDrain
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses) (now : U64) :
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses →
    fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses → Prop where
  | done {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
      (noneErr : u.send_error = none) :
      UdpSendErrorDrain mem now u u
  | step {u mid out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
      {why : fictionet_interface_datagrams.SendRefusal} {had : Bool}
      (someErr : u.send_error = some why)
      (pull : sockets.udp.pull_once mem u now = ok (had, mid))
      (rest : UdpSendErrorDrain mem now mid out) :
      UdpSendErrorDrain mem now u out

/-- When `send_error` is `none`, `set_sizes_loop0` stops immediately. -/
theorem set_sizes_loop0_none
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (now : U64)
    (noErr : s.udp.send_error = none) :
    sockets.udp.UdpSockets.set_sizes_loop0 udp s now =
      ok (s.set, s.udp.rows, s.udp.turn, s.udp.chosen,
        s.udp.source4, s.udp.source6, s.udp.addresses,
        s.udp.size4_max, s.udp.size6_max, s.udp.send_error,
        s.udp.send_error_at, s.udp.ephemeral_key, s.udp.ephemeral_binds,
        s.udp.deferred_at, s.udp.bootstrap, s.udp.too_big, s.entries,
        s.count, s.queue_entries, s.queue_bytes) := by
  rw [sockets.udp.UdpSockets.set_sizes_loop0.eq_def]
  simp [noErr, core.option.Option.is_some]

/-- When `send_error` is `none`, `set_sizes_loop1` stops immediately. -/
theorem set_sizes_loop1_none
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64)
    (noErr : u.send_error = none) :
    sockets.udp.UdpSockets.set_sizes_loop1 udp u now =
      ok (u.rows, u.turn, u.chosen, u.source4, u.source6, u.addresses,
        u.size4_max, u.size6_max, u.send_error, u.send_error_at, u.ephemeral_key,
        u.ephemeral_binds, u.deferred_at, u.bootstrap, u.too_big) := by
  rw [sockets.udp.UdpSockets.set_sizes_loop1.eq_def]
  simp [noErr, core.option.Option.is_some]

/-- `set_sizes_loop0` executes a finite `UdpSendErrorDrain` and preserves all
socket-set metadata outside `s.udp`. -/
theorem set_sizes_loop0_of_drain
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {u out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64}
    (drain : UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now u out)
    (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) :
    sockets.udp.UdpSockets.set_sizes_loop0 udp { s with udp := u } now =
      ok (s.set, out.rows, out.turn, out.chosen,
        out.source4, out.source6, out.addresses,
        out.size4_max, out.size6_max, out.send_error,
        out.send_error_at, out.ephemeral_key, out.ephemeral_binds,
        out.deferred_at, out.bootstrap, out.too_big, s.entries,
        s.count, s.queue_entries, s.queue_bytes) := by
  induction drain with
  | done noErr =>
    exact set_sizes_loop0_none udp { s with udp := _ } now noErr
  | step someErr pull _ ih =>
    rw [sockets.udp.UdpSockets.set_sizes_loop0.eq_def]
    simp only [someErr, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
      pull, Std.bind_ok, uncurry_apply_pair]
    exact ih

/-- `set_sizes_loop1` executes a finite `UdpSendErrorDrain`. -/
theorem set_sizes_loop1_of_drain
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {u out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64}
    (drain : UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now u out) :
    sockets.udp.UdpSockets.set_sizes_loop1 udp u now =
      ok (out.rows, out.turn, out.chosen, out.source4, out.source6, out.addresses,
        out.size4_max, out.size6_max, out.send_error, out.send_error_at, out.ephemeral_key,
        out.ephemeral_binds, out.deferred_at, out.bootstrap, out.too_big) := by
  induction drain with
  | done noErr =>
    exact set_sizes_loop1_none udp _ now noErr
  | step someErr pull _ ih =>
    rw [sockets.udp.UdpSockets.set_sizes_loop1.eq_def]
    simp only [someErr, core.option.Option.is_some, Option.isSome_some, ↓reduceIte,
      pull, Std.bind_ok, uncurry_apply_pair]
    exact ih

/-- Every terminating `set_sizes_loop1` corresponds to a `UdpSendErrorDrain`. -/
theorem set_sizes_loop1_to_drain
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) (now : U64) :
    ∀ (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) out,
      sockets.udp.UdpSockets.set_sizes_loop1 udp u now = ok out →
      let final : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
        { rows := out.1, turn := out.2.1, chosen := out.2.2.1, source4 := out.2.2.2.1,
          source6 := out.2.2.2.2.1, addresses := out.2.2.2.2.2.1,
          size4_max := out.2.2.2.2.2.2.1, size6_max := out.2.2.2.2.2.2.2.1,
          send_error := out.2.2.2.2.2.2.2.2.1, send_error_at := out.2.2.2.2.2.2.2.2.2.1,
          ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.1,
          deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.1,
          bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now u final ∧
      final.send_error = none := by
  apply sockets.udp.UdpSockets.set_sizes_loop1.fixpoint_induct udp now (motive := fun loop =>
    ∀ u out, loop u = ok out →
      let final : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
        { rows := out.1, turn := out.2.1, chosen := out.2.2.1, source4 := out.2.2.2.1,
          source6 := out.2.2.2.2.1, addresses := out.2.2.2.2.2.1,
          size4_max := out.2.2.2.2.2.2.1, size6_max := out.2.2.2.2.2.2.2.1,
          send_error := out.2.2.2.2.2.2.2.2.1, send_error_at := out.2.2.2.2.2.2.2.2.2.1,
          ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.1,
          deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.1,
          bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now u final ∧
      final.send_error = none)
  · exact Loop.answers_admissible1 _
  · intro loop ih u out hrun
    cases he : u.send_error with
    | none =>
      simp only [he, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, ok.injEq] at hrun
      subst out
      have eta : ({
          rows := u.rows, turn := u.turn, chosen := u.chosen, source4 := u.source4,
          source6 := u.source6, addresses := u.addresses, size4_max := u.size4_max,
          size6_max := u.size6_max, send_error := none, send_error_at := u.send_error_at,
          ephemeral_key := u.ephemeral_key, ephemeral_binds := u.ephemeral_binds,
          deferred_at := u.deferred_at, bootstrap := u.bootstrap, too_big := u.too_big } :
          fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) = u := by
        cases u; cases he; rfl
      exact ⟨by rw [eta]; exact .done he, rfl⟩
    | some why =>
      simp only [he, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hrun
      obtain ⟨⟨had, mid⟩, hpull, htail⟩ := Library.bind_ok_inv hrun
      obtain ⟨hdrain, hnone⟩ := ih mid out htail
      exact ⟨.step he hpull hdrain, hnone⟩

/-- Every terminating `set_sizes_loop0` corresponds to a `UdpSendErrorDrain`
and preserves all non-`udp` fields of `UdpSockets`. -/
theorem set_sizes_loop0_to_drain
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) (now : U64) :
    ∀ (s : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) out,
      sockets.udp.UdpSockets.set_sizes_loop0 udp s now = ok out →
      let final : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
        { rows := out.2.1, turn := out.2.2.1, chosen := out.2.2.2.1,
          source4 := out.2.2.2.2.1, source6 := out.2.2.2.2.2.1,
          addresses := out.2.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.2.1,
          size6_max := out.2.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.2.1,
          send_error_at := out.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.2.1,
          deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now s.udp final ∧
      final.send_error = none ∧
      out.1 = s.set ∧ out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.entries ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.count ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.queue_entries ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = s.queue_bytes := by
  apply sockets.udp.UdpSockets.set_sizes_loop0.fixpoint_induct udp now (motive := fun loop =>
    ∀ s out, loop s = ok out →
      let final : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses :=
        { rows := out.2.1, turn := out.2.2.1, chosen := out.2.2.2.1,
          source4 := out.2.2.2.2.1, source6 := out.2.2.2.2.2.1,
          addresses := out.2.2.2.2.2.2.1, size4_max := out.2.2.2.2.2.2.2.1,
          size6_max := out.2.2.2.2.2.2.2.2.1, send_error := out.2.2.2.2.2.2.2.2.2.1,
          send_error_at := out.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_key := out.2.2.2.2.2.2.2.2.2.2.2.1,
          ephemeral_binds := out.2.2.2.2.2.2.2.2.2.2.2.2.1,
          deferred_at := out.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          bootstrap := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          too_big := out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
      UdpSendErrorDrain udp.fictionet_layer_udpmemoryMemoryInst now s.udp final ∧
      final.send_error = none ∧
      out.1 = s.set ∧ out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.entries ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.count ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.queue_entries ∧
      out.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = s.queue_bytes)
  · exact Loop.answers_admissible1 _
  · intro loop ih s out hrun
    cases he : s.udp.send_error with
    | none =>
      simp only [he, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte, ok.injEq] at hrun
      subst out
      have eta : ({
          rows := s.udp.rows, turn := s.udp.turn, chosen := s.udp.chosen,
          source4 := s.udp.source4, source6 := s.udp.source6, addresses := s.udp.addresses,
          size4_max := s.udp.size4_max, size6_max := s.udp.size6_max, send_error := none,
          send_error_at := s.udp.send_error_at, ephemeral_key := s.udp.ephemeral_key,
          ephemeral_binds := s.udp.ephemeral_binds, deferred_at := s.udp.deferred_at,
          bootstrap := s.udp.bootstrap, too_big := s.udp.too_big } :
          fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) = s.udp := by
        cases hsu : s.udp; rw [hsu] at he; cases he; rfl
      exact ⟨by rw [eta]; exact .done he, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some why =>
      simp only [he, core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at hrun
      obtain ⟨⟨had, mid⟩, hpull, htail⟩ := Library.bind_ok_inv hrun
      obtain ⟨hdrain, hnone, h1, h2, h3, h4, h5⟩ := ih { s with udp := mid } out htail
      exact ⟨.step he hpull hdrain, hnone, h1, h2, h3, h4, h5⟩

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
  cases changed <;> simp [Stack.impl.config_gen]

/-- `pull_phase` when `sync6` did not change IPv6 configuration or
`needs_config_sync` is false: preserves `Related` directly from the
`poll_maintenance_now` result and returns `ss1.udp_quiet`. -/
theorem pull_phase_no_sync_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {changed : Bool} {s1 : Stack R MB}
    {ss1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (hmaint : Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      self.stack ss = ok (changed, s1, ss1))
    (noSync : changed = true → facade.needs_config_sync ss1.config_gen s1.config_gen = ok false)
    (hrel : Related { self with stack := s1 } ss1 control joined) :
    iface.InterfaceOf.pull_phase tcp udp self ss =
      ok (ss1.udp_quiet, { self with stack := s1 }, ss1) ∧
    Related { self with stack := s1 } ss1 control joined := by
  refine ⟨?_, hrel⟩
  rw [pull_phase_eq tcp udp self ss hmaint]
  cases changed with
  | false => rfl
  | true => simp [noSync rfl]

/-- `pull_phase` when `sync6` changed IPv6 configuration and
`needs_config_sync` holds: runs `sync_sockets_slow`, preserves `ss1.udp_quiet`
as the returned `udp_tx_empty` flag, and threads `Related`. -/
theorem pull_phase_with_sync_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (self : iface.InterfaceOf R MB)
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    {s1 : Stack R MB}
    {ss1 ss2 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (hmaint : Stack.poll_maintenance_now (sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp)
      self.stack ss = ok (true, s1, ss1))
    (needsSync : facade.needs_config_sync ss1.config_gen s1.config_gen = ok true)
    (hsync : iface.InterfaceOf.sync_sockets_slow tcp udp { self with stack := s1 } ss1 = ok ss2)
    (hrel : Related { self with stack := s1 } ss2 control joined) :
    iface.InterfaceOf.pull_phase tcp udp self ss =
      ok (ss1.udp_quiet, { self with stack := s1 }, ss2) ∧
    Related { self with stack := s1 } ss2 control joined := by
  refine ⟨?_, hrel⟩
  rw [pull_phase_eq tcp udp self ss hmaint]
  simp [needsSync, hsync]

end PullPhase

#print axioms udp_waiting_false_iff
#print axioms udp_prepare_no_frame_when_rows_empty
#print axioms udp_quiet_pull_general
#print axioms udp_quiet_pull_nothing
#print axioms set_sizes_loop0_of_drain
#print axioms set_sizes_loop1_of_drain
#print axioms set_sizes_loop0_to_drain
#print axioms set_sizes_loop1_to_drain
#print axioms poll_maintenance_now_eq
#print axioms pull_phase_eq
#print axioms pull_phase_no_sync_related
#print axioms pull_phase_with_sync_related

end StackGlue.Poll
