import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietOutcome
import UdpLayer.Effect.Unsendable
import UdpLayer.Lemmas.Sim.Deferred

/-! # Native runs of `Udp.pull`: choosing a row, deferring it, and its head

These read the native code alone. They use no relation to a queue's contents. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpPullNativeRuns

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsPs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem UdpRowKept.refl (mem : memory.Memory UM U P Rows Addr) (rows : Rows) (i : Usize) :
    UdpRowKept mem rows rows i :=
  ⟨id, fun sock h => ⟨sock.deferred, h⟩⟩

theorem UdpRowKept.trans {mem : memory.Memory UM U P Rows Addr} {r0 r1 r2 : Rows} {i : Usize}
    (a : UdpRowKept mem r0 r1 i) (b : UdpRowKept mem r1 r2 i) : UdpRowKept mem r0 r2 i :=
  ⟨fun h => b.1 (a.1 h), fun sock h =>
    let ⟨_, h1⟩ := a.2 sock h
    let ⟨d, h2⟩ := b.2 _ h1
    ⟨d, h2⟩⟩

theorem UdpPullFrame.trans {a b c : UdpState} (h1 : UdpPullFrame a b) (h2 : UdpPullFrame b c) :
    UdpPullFrame a c := by
  unfold UdpPullFrame at *
  rw [h2, h1]

/-- The sender selection of `Udp.pull` at `now`: the state it leaves and the row it chose. -/
structure UdpSelectRun (mem : memory.Memory UM U P Rows Addr) (n : Usize) (s : UdpState) (now : U64)
    (s1 : UdpState) (r : Option Usize) : Prop where
  run : (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
        ok (u2, at1)) = ok (s1, r)
  frame : UdpPullFrame s s1
  count : (uRowsPs mem).count s1.rows = ok n
  rows : ∀ i, i.val < n.val → UdpRowKept mem s.rows s1.rows i
  chosen : ∀ i, r = some i → i.val < n.val ∧
    ∃ sock, (uRowsPs mem).row s1.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize

theorem udp_select_run {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsPs mem))
    {s : UdpState} {n : Usize} (count : (uRowsPs mem).count s.rows = ok n) (now : U64) :
    ∃ s1 r, UdpSelectRun mem n s now s1 r := by
  have reads : ∀ rows i, ∃ o, (uRowsPs mem).row rows i = ok o := fun rows i =>
    let ⟨o, _, acc⟩ := laws.law.agree rows i; ⟨o, acc.row⟩
  have first : ∀ u : UdpState, ∃ a0 : Usize,
      (if u.turn < n then ok u.turn else ok 0#usize : Result Usize) = ok a0 ∧
      ((0#usize).val < n.val → a0.val = (a0.val + (0#usize).val) % n.val) := by
    intro u
    refine ⟨if u.turn < n then u.turn else 0#usize, by split <;> rfl, fun h => ?_⟩
    simp only [show (0#usize).val = 0 from rfl, Nat.add_zero] at h ⊢
    rw [Nat.mod_eq_of_lt]
    split
    · scalar_tac
    · simpa using h
  have next : ∀ u : UdpState, (uRowsPs mem).count u.rows = ok n →
      ∃ r, Udp.next_sender mem u = ok r ∧ ∀ i, r = some i → i.val < n.val ∧
        ∃ sock, (uRowsPs mem).row u.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize := by
    intro u hc
    obtain ⟨a0, ha, hm⟩ := first u
    obtain ⟨r, hr, found⟩ := next_sender_loop_spec mem u.rows n a0.val (reads u.rows) n.val a0 0#usize
      (by simp) (by simp) hm
    refine ⟨r, by unfold Udp.next_sender; simp only [hc, bind_ok]; rw [ha, bind_ok]; exact hr, ?_⟩
    rintro i rfl
    exact ⟨found.below, found.queued⟩
  by_cases idle : s.deferred_at = core.num.U64.MAX
  · obtain ⟨r, hr, found⟩ := next s count
    exact ⟨s, r, by simp [idle, hr], rfl, count, fun i _ => .refl mem _ i, found⟩
  · by_cases current : now = s.deferred_at
    · obtain ⟨a0, ha, hm⟩ := first s
      obtain ⟨r, hr, found⟩ := next_sender_deferred_loop_spec mem s.rows n a0.val (reads s.rows) n.val a0
        0#usize (by simp) (by simp) hm
      have sel : Udp.next_sender_deferred mem s = ok r := by
        unfold Udp.next_sender_deferred; simp only [count, bind_ok]; rw [ha, bind_ok]; exact hr
      refine ⟨s, r, by simp [idle, Udp.next_sender_maybe_deferred, current, sel], rfl, count,
        fun i _ => .refl mem _ i, ?_⟩
      rintro i rfl
      obtain ⟨hi, sock, hs, hne, _⟩ := found
      exact ⟨hi, sock, hs, hne⟩
    · obtain ⟨rows', clear⟩ := clear_deferred_loop_spec mem laws n n.val 0#usize s.rows (by simp) (by simp) count
      let s1 : UdpState := { s with rows := rows', deferred_at := core.num.U64.MAX }
      have hClear : Udp.clear_deferred mem s = ok s1 := by
        unfold Udp.clear_deferred; simp [count, clear.loop, s1]
      obtain ⟨r, hr, found⟩ := next s1 clear.row_count
      have sel : Udp.next_sender_maybe_deferred mem s now = ok (r, s1) := by
        unfold Udp.next_sender_maybe_deferred
        simp only [show (now != s.deferred_at) = true from bne_iff_ne.mpr current, ↓reduceIte, hClear,
          bind_ok, hr]
      exact ⟨s1, r, by simp [idle, sel], rfl, clear.row_count,
        fun i hi => let a := clear.after i (Nat.zero_le _) hi; ⟨a.1, fun sock h => ⟨false, a.2 sock h⟩⟩,
        found⟩

/-- Whether `Udp.pull` leaves the datagram queued with `m` for `prepare`. -/
def udpHeadSendable (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (m : Meta) : Result Bool := do
  let unspecified ← unspecified_source mem m s.bootstrap
  if unspecified then Udp.sendable_unspecified mem s m else Udp.sendable mem s m

/-- `Udp.pull` with no SEND error owed, once the sender selection chose nothing. -/
theorem udp_pull_of_no_sender {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 : UdpState}
    {now : U64} (noError : s.send_error = none) (sel : UdpSelectRun mem n s now s1 none) :
    (UdpTakes mem).pull s now = ok (.Nothing, s1) := by
  simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, noError]
  rw [sel.run]; simp

/-- `Udp.pull` with no SEND error owed, on the head `m` of the row it chose. -/
theorem udp_pull_of_head {mem : memory.Memory UM U P Rows Addr} {n i : Usize} {s s1 : UdpState}
    {now : U64} {m : Meta} {b : Bool} (noError : s.send_error = none)
    (sel : UdpSelectRun mem n s now s1 (some i)) (first : Udp.first mem s1 i = ok (some m))
    (check : udpHeadSendable mem s1 m = ok b) :
    (UdpTakes mem).pull s now = if b then ok (.Nothing, s1) else Udp.unsendable mem s1 i := by
  unfold udpHeadSendable at check
  obtain ⟨un, hUn, check⟩ := Library.bind_ok_inv check
  simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, noError]
  rw [sel.run]
  cases un <;> cases b <;> simp_all

end UdpPullNativeRuns

#print axioms udp_select_run
#print axioms udp_pull_of_no_sender
#print axioms udp_pull_of_head

end StackGlue.Poll
