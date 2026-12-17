import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpPublicEgressRetryCrossed
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullNative

/-! # Which queue heads may stay after UDP has to wait

`prepare` took the head of one row, so that head may be sent. Nothing it did says
so of the other rows. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

open private headStays_kept first_kept awaits_source_same from
  StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingQuietPullNative
open private prepare_of_owed from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendFrame

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr}

/-- The head `prepare` took may be sent. -/
private theorem prepare_head_sendable {n : Usize} {s s1 ready : Udp UM U P Rows Addr} {now : U64}
    {r : Option Usize} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (free : s.send_error = none) (sel : UdpSelectRun mem n s now s1 r)
    (run : udpPrepare mem s now = ok (some unit, ready)) :
    ∃ m, Udp.first mem ready ready.chosen = ok (some m) ∧ udpHeadSendable mem ready m = ok true := by
  obtain ⟨i, rfl, state⟩ := prepare_chose free sel run
  have select := sel.run
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare at run
  simp only [free] at run
  rw [select] at run
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at run
  subst state
  obtain ⟨o, first, run⟩ := Library.bind_ok_inv run
  cases o with
  | none => cases (Prod.mk.inj (Library.ok_inj run)).1
  | some m =>
    refine ⟨m, first, ?_⟩
    obtain ⟨unspecified, named, run⟩ := Library.bind_ok_inv run
    change (do
      let unspecified ← unspecified_source mem m s1.bootstrap
      if unspecified then Udp.sendable_unspecified mem s1 m else Udp.sendable mem s1 m) = ok true
    rw [named, Std.bind_ok]
    cases unspecified with
    | true =>
      simp only [↓reduceIte] at run ⊢
      unfold Udp.prepare_unspecified at run
      obtain ⟨b, may, run⟩ := Library.bind_ok_inv run
      cases b with
      | false => cases (Prod.mk.inj (Library.ok_inj run)).1
      | true => exact may
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
      obtain ⟨b, may, run⟩ := Library.bind_ok_inv run
      cases b with
      | false => cases (Prod.mk.inj (Library.ok_inj run)).1
      | true => exact may

private theorem rowKept_symm (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {a b : Rows} {i : Usize} (kept : UdpRowKept mem a b i) : UdpRowKept mem b a i := by
  obtain ⟨o, _, acc⟩ := laws.law.agree a i
  cases o with
  | none =>
    exact ⟨fun _ => acc.row, fun sock there => by rw [kept.1 acc.row] at there; cases Library.ok_inj there⟩
  | some old =>
    obtain ⟨d, there⟩ := kept.2 old acc.row
    refine ⟨fun none_ => (by rw [there] at none_; cases Library.ok_inj none_), fun sock again => ?_⟩
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans again))
    exact ⟨old.deferred, acc.row⟩

private theorem pullFrame_symm {s s' : Udp UM U P Rows Addr} (frame : UdpPullFrame s s') : UdpPullFrame s' s := by
  unfold UdpPullFrame at frame ⊢
  rw [frame]

/-- Which lookup a row waits for does not matter to its head. -/
private theorem heads_waits {r r' : Rows} (same_ : UdpSameButWaits mem r r') (s : Udp UM U P Rows Addr) (m : Meta) :
    UdpHeadStays mem { s with rows := r' } m ↔ UdpHeadStays mem { s with rows := r } m := by
  have sendable : udpHeadSendable mem { s with rows := r' } m = udpHeadSendable mem { s with rows := r } m := by
    unfold udpHeadSendable Udp.sendable_unspecified
    simp only [udp_boots_waits same_]
    rfl
  have awaits : Udp.awaits_source mem { s with rows := r' } m = Udp.awaits_source mem { s with rows := r } m :=
    awaits_source_same (s := { s with rows := r }) (s' := { s with rows := r' }) rfl rfl rfl rfl m
  unfold UdpHeadStays
  rw [sendable, awaits]

/-- After "later", with or without a lookup, every queued head stays at the next
pull exactly when the heads of the rows that were not chosen do. -/
theorem udp_retry_later_headsStay_iff
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {n : Usize} {now : U64}
    {u ready u' : Udp UM U P Rows Addr} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {token : Option U64} (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (calls : UdpRetryCalls mem now u ready u' unit (.later token)) :
    (∃ m, Udp.first mem ready ready.chosen = ok (some m) ∧ Udp.first mem u' ready.chosen = ok (some m) ∧
      udpHeadSendable mem ready m = ok true ∧ UdpHeadStays mem u' m) ∧
    (UdpHeadsStay mem n u' ↔
      ∀ i m, i.val < n.val → i ≠ ready.chosen → Udp.first mem u i = ok (some m) → UdpHeadStays mem u m) := by
  cases calls with
  | @later marked _ prepare recorded deferred =>
  have free : u.send_error = none := Classical.byContradiction fun owed => by
    cases (prepare_of_owed owed prepare).1
  obtain ⟨s1, r, sel⟩ := udp_select_run laws count now
  obtain ⟨m, first, may⟩ := prepare_head_sendable free sel prepare
  obtain ⟨i, rfl, state⟩ := prepare_chose free sel prepare
  obtain ⟨inside, sock, read, nonempty⟩ := sel.chosen i rfl
  have chosen : ready.chosen = i := by rw [state]
  have countR : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count ready.rows = ok n := by
    rw [state]; exact sel.count
  have frameR : UdpPullFrame u ready := by
    have frame := sel.frame
    unfold UdpPullFrame at frame ⊢
    rw [state]; conv_lhs => rw [frame]
  have rowsR : ∀ j, j.val < n.val → UdpRowKept mem u.rows ready.rows j := by
    rw [state]; exact sel.rows
  rw [chosen] at first ⊢
  have insideR : ready.chosen.val < n.val := by rw [chosen]; exact inside
  have readR : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row ready.rows ready.chosen = ok (some sock) := by
    rw [state]; exact read
  -- `plain` is what `deferred` alone returns.
  obtain ⟨plain, alone, same_, back⟩ : ∃ plain, udpDeferred mem ready now = ok plain ∧
      UdpSameButWaits mem plain.rows u'.rows ∧ u' = { plain with rows := u'.rows } := by
    cases token with
    | none =>
      obtain rfl := Library.ok_inj recorded
      exact ⟨u', deferred, ⟨rfl, fun j => by
        obtain ⟨o, _, acc⟩ := laws.law.agree u'.rows j
        cases o with
        | none => exact .inl ⟨acc.row, acc.row⟩
        | some old => exact .inr ⟨old, old.wait_v6, acc.row, acc.row⟩⟩, rfl⟩
    | some hop =>
      obtain ⟨plain, alone, differs⟩ := udp_wait_deferred_of_run laws countR insideR readR nonempty recorded deferred
      refine ⟨plain, alone, ⟨differs.count, fun j => ?_⟩, differs.frame⟩
      by_cases eq : j = ready.chosen
      · obtain ⟨old, here, _, there⟩ := differs.row
        rw [eq]
        exact .inr ⟨old, _, here, there⟩
      · obtain ⟨o, _, acc⟩ := laws.law.agree plain.rows j
        have there := (differs.other j eq).trans acc.row
        cases o with
        | none => exact .inl ⟨acc.row, there⟩
        | some old => exact .inr ⟨old, old.wait_v6, acc.row, there⟩
  have put := udp_deferred_row_of_run laws countR insideR alone
  have framePlain : UdpPullFrame ready plain := by
    unfold UdpPullFrame
    by_cases early : now < core.num.U64.MAX
    · rw [(put.marked early).1]
    · rw [put.idle early]
  have rowsPlain : ∀ j, j.val < n.val → UdpRowKept mem ready.rows plain.rows j := by
    intro j _
    by_cases early : now < core.num.U64.MAX
    · by_cases eq : j = ready.chosen
      · subst eq
        refine ⟨fun none_ => (by rw [readR] at none_; cases Library.ok_inj none_), fun old here => ⟨true, ?_⟩⟩
        exact (put.marked early).2.2 old here
      · rw [UdpRowKept, put.other j eq]
        exact ⟨id, fun old here => ⟨old.deferred, here⟩⟩
    · rw [put.idle early]
      exact ⟨id, fun old here => ⟨old.deferred, here⟩⟩
  have toPlain : ∀ j, j.val < n.val → UdpRowKept mem u.rows plain.rows j := fun j hj =>
    (rowsR j hj).trans (rowsPlain j hj)
  have frame := frameR.trans framePlain
  have firsts : ∀ j, j.val < n.val → Udp.first mem u' j = Udp.first mem u j := fun j hj => by
    rw [back, udp_first_waits same_]
    exact first_kept laws (toPlain j hj)
  have stays : ∀ m, UdpHeadStays mem u' m ↔ UdpHeadStays mem u m := fun m => by
    rw [back, heads_waits same_]
    exact ⟨headStays_kept laws put.count count (pullFrame_symm frame) (fun j hj => rowKept_symm laws (toPlain j hj)),
      headStays_kept laws count put.count frame toPlain⟩
  have firstU : Udp.first mem u i = ok (some m) := (first_kept laws (rowsR i inside)).symm.trans first
  have own : UdpHeadStays mem u' m := (stays m).mpr
    (headStays_kept laws countR count (pullFrame_symm frameR) (fun j hj => rowKept_symm laws (rowsR j hj)) (.inl may))
  refine ⟨⟨m, first, (firsts i inside).trans firstU, may, own⟩, fun all j m' hj _ here => ?_, fun others j m' hj here => ?_⟩
  · exact (stays m').mp (all j m' hj ((firsts j hj).trans here))
  · by_cases eq : j = i
    · subst eq
      obtain rfl := Option.some.inj (Library.ok_inj (((firsts j hj).trans firstU).symm.trans here))
      exact own
    · exact (stays m').mpr (others j m' hj eq ((firsts j hj).symm.trans here))

#print axioms udp_retry_later_headsStay_iff

end StackGlue.Poll
