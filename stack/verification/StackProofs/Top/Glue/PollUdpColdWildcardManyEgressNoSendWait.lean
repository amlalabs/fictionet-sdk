import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentDeferred
import UdpLayer.Effect.ResolutionWaiting

/-! # A chosen row that waits for an IPv6 lookup

Native `waiting_for_v6` and then `deferred` leave the state `deferred` alone
leaves, but for the lookup state of the chosen row. If the first entry of that
row is a cold wildcard, neither `ColdWildcardManyRel` nor
`ColdWildcardManyOwingState` holds of the result, whatever is tracked: both ask a
wildcard at the front of its row to wait for nothing, and an ordinary packet to
have a source. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNoSendWait

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNw (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- `s'` is `plain` with row `i` waiting for the IPv6 lookup `hop`. -/
structure UdpWaitMarked (mem : memory.Memory UM U P Rows Addr) (plain s' : UdpState)
    (i : Usize) (hop : U128) : Prop where
  frame : s' = { plain with rows := s'.rows }
  count : (uRowsNw mem).count s'.rows = (uRowsNw mem).count plain.rows
  row : ∃ sock, (uRowsNw mem).row plain.rows i = ok (some sock) ∧ sock.tx.len ≠ 0#usize ∧
    (uRowsNw mem).row s'.rows i = ok (some { sock with wait_v6 := .Resolving hop })
  other : ∀ j, j ≠ i → (uRowsNw mem).row s'.rows j = (uRowsNw mem).row plain.rows j

/-- Native `deferred` returns on any table with `n` rows. -/
theorem udp_deferred_returns {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNw mem)) {n : Usize} {s : UdpState} {now : U64}
    (count : (uRowsNw mem).count s.rows = ok n) (inside : s.chosen.val < n.val) :
    ∃ s', udpDeferred mem s now = ok s' := by
  unfold udpDeferred Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    Udp.deferred_chosen
  obtain ⟨o, back, _, hMut⟩ := laws.law.agree s.rows s.chosen
  obtain ⟨next, hNext, _⟩ := Library.ok_of_spec
    (Usize.add_spec (x := s.chosen) (y := 1#usize) (by have := n.hBounds; scalar_tac))
  simp only [count, Std.bind_ok, hMut, hNext]
  split
  · cases o <;> simp only [Std.uncurry_apply_pair, Std.bind_ok] <;> split <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem udp_wait_deferred_of_run {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNw mem)) {n : Usize} {ready marked s' : UdpState} {sock : Socket U P}
    {hop : U128} {now : U64} (count : (uRowsNw mem).count ready.rows = ok n)
    (inside : ready.chosen.val < n.val)
    (row : (uRowsNw mem).row ready.rows ready.chosen = ok (some sock)) (queued : sock.tx.len ≠ 0#usize)
    (waiting : udpWaitingV6 mem ready hop = ok marked) (deferred : udpDeferred mem marked now = ok s') :
    ∃ plain, udpDeferred mem ready now = ok plain ∧ UdpWaitMarked mem plain s' ready.chosen hop := by
  obtain ⟨marked', run', effect⟩ := waiting_for_v6_effect mem laws ready hop
  obtain rfl := Library.ok_inj (run'.symm.trans waiting)
  obtain ⟨_, empty⟩ | ⟨sock', row', fields, countM, reads⟩ := effect
  · rw [row] at empty; cases Library.ok_inj empty
  obtain rfl := Option.some.inj (Library.ok_inj (row.symm.trans row'))
  obtain ⟨plain, alone⟩ := udp_deferred_returns laws count inside (now := now)
  have chosenM : marked'.chosen = ready.chosen := by rw [fields]
  have turnM : marked'.turn = ready.turn := by rw [fields]
  have a := udp_deferred_row_of_run laws count inside alone
  have b := udp_deferred_row_of_run laws (countM.trans count) (by rw [chosenM]; exact inside) deferred
  rw [chosenM] at b
  have rowM : (uRowsNw mem).row marked'.rows ready.chosen = ok (some { sock with wait_v6 := .Resolving hop }) := by
    rw [reads, ite_eq_left rfl, ite_eq_right queued]
  have otherM : ∀ j, j ≠ ready.chosen → (uRowsNw mem).row marked'.rows j = (uRowsNw mem).row ready.rows j :=
    fun j hj => by rw [reads, ite_eq_right hj]
  refine ⟨plain, alone, ?_⟩
  have others : ∀ j, j ≠ ready.chosen → (uRowsNw mem).row s'.rows j = (uRowsNw mem).row plain.rows j :=
    fun j hj => (b.other j hj).trans ((otherM j hj).trans (a.other j hj).symm)
  by_cases early : now < core.num.U64.MAX
  · obtain ⟨fa, ta, ra⟩ := a.marked early
    obtain ⟨fb, tb, rb⟩ := b.marked early
    have turn : s'.turn = plain.turn := UScalar.eq_of_val_eq (tb.trans ta.symm)
    refine ⟨?_, b.count.trans a.count.symm, ⟨_, ra sock row, queued, rb _ rowM⟩, others⟩
    rw [turn, fields] at fb
    rw [fa]
    exact fb
  · have fa := a.idle early
    have fb := b.idle early
    refine ⟨?_, b.count.trans a.count.symm, ⟨sock, by rw [fa]; exact row, queued, by rw [fb]; exact rowM⟩, others⟩
    have rowsB : s'.rows = marked'.rows := by rw [fb]
    rw [rowsB, fa, fb]
    conv_lhs => rw [fields]

/-- No tracked list, run or history fits a row whose first entry is a wildcard
and that waits for a lookup. -/
theorem coldWildcardMany_waiting_wildcard_not_related {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {tracked : List ColdWildcardTracked}
    {refusal : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {i : Usize} {sock : Socket U P} {hop : U128} {occ : ColdWildcardOccurrence} {check : SourceCheck}
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (inside : i.val < n.val) (row : (uRowsNw mem).row s.rows i = ok (some sock))
    (waits : sock.wait_v6 = .Resolving hop)
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx (m :: rest) met pay)
    (queued : check = .Unchecked ∨ check = .Held) (entry : ColdWildcardEntryMatch occ check pay.val m) :
    ¬ ColdWildcardManyBody mem c s q ups n tagged tracked refusal := by
  intro b
  have nonempty : sock.tx.len ≠ 0#usize := fun h0 => by
    have := view.len; rw [h0] at this; simp at this
  have head := b.heads i sock inside row nonempty
  split at head
  · rw [waits] at head; cases head
  · rename_i top
    obtain ⟨es, met', pay', tx⟩ := (b.fifo i sock inside row).tx
    obtain ⟨rfl, rfl, rfl⟩ := view_det view tx.view
    have sends := tx.ordinary
    have split_ : coldWildcardOrdinaryFrom tracked i 0 (m :: rest) =
        m :: coldWildcardOrdinaryFrom tracked i 1 rest := by
      unfold coldWildcardOrdinaryFrom
      simp [List.zipIdx_cons, top]
    rw [split_] at sends
    obtain ⟨_, _, sent, _, _⟩ := List.forall₂_cons_left_iff.mp sends
    exact coldWildcardEntry_not_retainedAccepted entry queued sent.accepted

end ColdWildcardManyNoSendWait

#print axioms udp_deferred_returns
#print axioms udp_wait_deferred_of_run
#print axioms coldWildcardMany_waiting_wildcard_not_related

end StackGlue.Poll
