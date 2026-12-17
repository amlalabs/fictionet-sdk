import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingReady
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullRun

/-! # Native `Udp.pull` with no SEND error owed, with and without the lookups

`udp_pull_cleared`: on a table, and on the same table with its lookups taken off,
the pull gives the same answer. `UdpHeadsStay`: every queued head may stay, so
the answer is `Nothing`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

open private select_cleared from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingSelect
open private UdpLookupsCleared.written from StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingWrite

section QuietPull

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsQp (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `pull` leaves the datagram queued with `m`, when it is the head it
looks at: `prepare` may send it now, or it waits for an interface address. -/
def UdpHeadStays (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (m : Meta) : Prop :=
  udpHeadSendable mem s m = ok true ∨
    (unspecified_source mem m s.bootstrap = ok false ∧ Udp.awaits_source mem s m = ok true)

/-- Native `pull` leaves the head of every queue. -/
def UdpHeadsStay (mem : memory.Memory UM U P Rows Addr) (n : Usize) (s : UdpState) : Prop :=
  ∀ i m, i.val < n.val → Udp.first mem s i = ok (some m) → UdpHeadStays mem s m

/-! ### The same native pull on the table without its lookups -/

private theorem check_source_waits {mem : memory.Memory UM U P Rows Addr} {sock sock' : Socket U P}
    {s4 : U32} {s6 : U128} {ad : Addr} (w : WaitV6)
    (run : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst sock s4 s6 ad = ok sock') :
    sock'.wait_v6 = sock.wait_v6 ∧
    Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst { sock with wait_v6 := w } s4 s6 ad =
      ok { sock' with wait_v6 := w } := by
  unfold Socket.check_source at run ⊢
  obtain ⟨⟨o, c4, c6⟩, checks, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨tx, queue, run⟩ := Library.bind_ok_inv run
  obtain rfl := Library.ok_inj run
  dsimp only
  rw [checks]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, queue]
  exact ⟨trivial, trivial⟩

private theorem rechecked_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {lookups : ColdWildcardLookups} {s : UdpState} {rows t : Rows} {i : Usize}
    (cleared : UdpLookupsCleared mem lookups s { s with rows := rows }) (run : Rechecked mem s i t) :
    ∃ t', Rechecked mem { s with rows := rows } i t' ∧
      UdpLookupsCleared mem lookups { s with rows := t } { s with rows := t' } := by
  obtain ⟨_, back', acc'⟩ := laws.law.agree rows i
  cases run with
  | none row =>
    obtain ⟨_, _, acc⟩ := laws.law.agree s.rows i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (acc.row_mut.symm.trans row))
    obtain rfl := Library.ok_inj ((cleared.none_fwd acc.row).symm.trans acc'.row)
    refine ⟨_, .none acc'.row_mut, ?_⟩
    rw [laws.none_back _ _ _ acc.row_mut, laws.none_back _ _ _ acc'.row_mut]
    exact ⟨rfl, cleared.count, cleared.row, cleared.waits⟩
  | @some back sk sk' row check =>
    obtain ⟨_, _, acc⟩ := laws.law.agree s.rows i
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (acc.row_mut.symm.trans row))
    obtain rfl := Library.ok_inj ((cleared.fwd acc.row).symm.trans acc'.row)
    have check' : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst ((lookups i).clear sk) s.source4
        s.source6 s.addresses = ok ((lookups i).clear sk') := by
      cases lookups i with
      | none => exact check
      | _ => exact (check_source_waits .None check).2
    refine ⟨_, .some acc'.row_mut check', ?_⟩
    have w := laws.law.write _ _ _ _ acc.row_mut sk'
    have w' := laws.law.write _ _ _ _ acc'.row_mut ((lookups i).clear sk')
    obtain ⟨c, r, w0⟩ := UdpLookupsCleared.written cleared (i := i) (l := lookups i) w.count w'.count
      (by simpa using w.rows i) (by simpa using w'.rows i)
      (fun j hj => by simpa [hj] using w.rows j) (fun j hj => by simpa [hj] using w'.rows j)
      fun some_ => ((check_source_waits .None check).1).trans (cleared.waits i sk some_ acc.row)
    have same_ : lookups.set i (lookups i) = lookups := Function.update_eq_self ..
    rw [same_] at r w0
    exact ⟨rfl, c, r, w0⟩

private theorem first_copy_cleared {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}
    (same_ : UdpSameButWaits mem r r') (s : UdpState) (i : Usize) :
    Udp.first_copy mem { s with rows := r' } i = Udp.first_copy mem { s with rows := r } i := by
  unfold Udp.first_copy; rw [udp_first_waits same_ s i]

private theorem awaits_source_same {mem : memory.Memory UM U P Rows Addr} {s s' : UdpState}
    (s4 : s'.source4 = s.source4) (s6 : s'.source6 = s.source6) (z4 : s'.size4_max = s.size4_max)
    (z6 : s'.size6_max = s.size6_max) (m : Meta) : Udp.awaits_source mem s' m = Udp.awaits_source mem s m := by
  unfold Udp.awaits_source
  cases m.local <;> cases m.remote <;> simp [s4, s6, z4, z6]

/-- Native `pull` with no SEND error owed, after its sender choice. -/
private def pullChosen (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (at_ : Option Usize) (now : U64) :
    Result (layer.Pulled Ab × UdpState) :=
  match at_ with
  | none => ok (.Nothing, s)
  | some i => do
    let o ← Udp.first mem s i
    match o with
    | none => ok (.Nothing, s)
    | some m => do
      let b ← udpHeadSendable mem s m
      if b then ok (.Nothing, s) else Udp.unsendable mem s i now

private theorem pull_chosen {mem : memory.Memory UM U P Rows Addr} {n : Usize} {s s1 : UdpState} {now : U64}
    {at_ : Option Usize} (free : s.send_error = none) (sel : UdpSelectRun mem n s now s1 at_) :
    (udpLayerTakes mem).pull s now = pullChosen mem s1 at_ now := by
  cases at_ with
  | none => exact udp_pull_of_no_sender free sel
  | some i =>
    dsimp only [udpLayerTakes, Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple]
    unfold Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull pullChosen
    simp only [free]
    rw [sel.run]
    simp only [udpHeadSendable, Std.bind_ok, Std.uncurry_apply_pair, Std.bind_assoc]
    congr 1

private theorem unsendable_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {lookups : ColdWildcardLookups} {n i : Usize} {s s' : UdpState} {rows : Rows} {now : U64}
    {p : layer.Pulled Ab} (count : (uRowsQp mem).count s.rows = ok n) (inside : i.val < n.val)
    (live : ∃ sock, (uRowsQp mem).row s.rows i = ok (some sock))
    (cleared : UdpLookupsCleared mem lookups s { s with rows := rows })
    (run : Udp.unsendable mem s i now = ok (p, s')) :
    ∃ p', Udp.unsendable mem { s with rows := rows } i now = ok (p, p') ∧
      ((p = .Nothing ∧ UdpLookupsCleared mem lookups s' p') ∨
        (p ≠ .Nothing ∧ UdpLookupsCleared mem (lookups.set i .none) s' p')) := by
  have verdicts : ∀ {a b c}, Verdict mem s i a b c → Verdict mem { s with rows := rows } i a b c := by
    intro a b c verdict
    have copied := first_copy_cleared (cleared.sameButWaits laws).1 s i
    cases verdict with
    | empty first => exact .empty (copied.trans first)
    | unspecified first unspec fit => exact .unspecified (copied.trans first) unspec fit
    | @specified m _ _ _ first unspec held waits fit =>
      exact .specified (copied.trans first) unspec held ((awaits_source_same (s := s) (s' := { s with rows := rows }) rfl rfl rfl rfl m).trans waits) fit
  cases unsendable_to_run mem run with
  | deferred verdict defer =>
    have chose : UdpLookupsCleared mem lookups { s with chosen := i } { s with rows := rows, chosen := i } :=
      ⟨rfl, cleared.count, cleared.row, cleared.waits⟩
    obtain ⟨p', run', after⟩ := udp_deferred_cleared laws (s := { s with chosen := i }) count inside live chose defer
    exact ⟨p', unsendable_of_run mem (.deferred (verdicts verdict) run'), .inl ⟨rfl, after⟩⟩
  | @checked held notLocal s2 t verdict drop recheck =>
    cases drop with
    | kept =>
      obtain ⟨t', recheck', after⟩ := rechecked_cleared laws cleared recheck
      exact ⟨_, unsendable_of_run mem (.checked (verdicts verdict) .kept recheck'), .inl ⟨rfl, after⟩⟩
    | dropped refuse =>
      obtain ⟨frame, rows', refuse', after⟩ := udp_refuse_cleared laws cleared refuse
      have after2 : UdpLookupsCleared mem (lookups.set i .none) s2 { s2 with rows := rows' } :=
        ⟨rfl, after.count, after.row, after.waits⟩
      have refuse2 : Udp.refuse mem { s with rows := rows } i = ok { s2 with rows := rows' } := by
        rw [refuse', frame]
      obtain ⟨t', recheck', last⟩ := rechecked_cleared laws after2 recheck
      refine ⟨_, unsendable_of_run mem (.checked (verdicts verdict) (.dropped refuse2) recheck'), .inr ⟨?_, last⟩⟩
      cases notLocal <;> simp [answerOf]

/-- Native `pull` with no SEND error owed, on the table and on the same table
without its lookups: the same answer. A report takes the lookup of its row away. -/
theorem udp_pull_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {lookups : ColdWildcardLookups} {n : Usize} {s s' p : UdpState} {now : U64} {answer : layer.Pulled Ab}
    (count : (uRowsQp mem).count s.rows = ok n) (free : s.send_error = none)
    (cleared : UdpLookupsCleared mem lookups s p)
    (run : (udpLayerTakes mem).pull s now = ok (answer, s')) :
    ∃ p', (udpLayerTakes mem).pull p now = ok (answer, p') ∧
      ((answer = .Nothing ∧ UdpLookupsCleared mem lookups s' p') ∨
        (answer ≠ .Nothing ∧ ∃ i p1, UdpSelectRun mem n p now p1 (some i) ∧
          UdpLookupsCleared mem (lookups.set i .none) s' p')) := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  have countP := cleared.count.trans count
  obtain ⟨s1, rows1, o, selS, selP, after⟩ := select_cleared laws count cleared now
  obtain ⟨_, _, sel⟩ := udp_select_run laws count now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (selS.symm.trans sel.run))
  obtain ⟨_, _, sel'⟩ := udp_select_run laws (s := { s with rows := rows }) countP now
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (selP.symm.trans sel'.run))
  rw [pull_chosen free sel] at run
  rw [pull_chosen (s := { s with rows := rows }) free sel']
  unfold pullChosen at run ⊢
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨_, rfl, .inl ⟨rfl, after⟩⟩
  | some i =>
    have same_ := (after.sameButWaits laws).1
    obtain ⟨inside, sock, row, _⟩ := sel.chosen i rfl
    dsimp only at run ⊢
    obtain ⟨m, first, run⟩ := Library.bind_ok_inv run
    rw [(udp_first_waits same_ s1 i).trans first, Std.bind_ok]
    cases m with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨_, rfl, .inl ⟨rfl, after⟩⟩
    | some m =>
      dsimp only at run ⊢
      obtain ⟨b, may, run⟩ := Library.bind_ok_inv run
      have may' : udpHeadSendable mem { s1 with rows := rows1 } m = ok b := by
        rw [← may]
        unfold udpHeadSendable Udp.sendable_unspecified
        simp only [udp_boots_waits same_ s1 m]
        rfl
      rw [may', Std.bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte] at run ⊢
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
        exact ⟨_, rfl, .inl ⟨rfl, after⟩⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
        obtain ⟨p', run', last⟩ := unsendable_cleared laws sel.count inside ⟨sock, row⟩ after run
        exact ⟨p', run', last.imp id fun ⟨report, last⟩ => ⟨report, i, _, sel', last⟩⟩

/-! ### Native facts read back on the table with its lookups -/

theorem udp_frame_of_cleared {mem : memory.Memory UM U P Rows Addr} {lookups lookups' : ColdWildcardLookups}
    {s s' p p' : UdpState} (a : UdpLookupsCleared mem lookups s p) (b : UdpLookupsCleared mem lookups' s' p')
    (frame : UdpPullFrame p p') : UdpPullFrame s s' := by
  have a := a.frame
  have b := b.frame
  unfold UdpPullFrame at *
  cases s; cases s'; cases p; cases p'
  simp_all

theorem udp_row_of_cleared {mem : memory.Memory UM U P Rows Addr} {lookups lookups' : ColdWildcardLookups}
    {s s' p p' : UdpState} {i : Usize} (a : UdpLookupsCleared mem lookups s p)
    (b : UdpLookupsCleared mem lookups' s' p') (same_ : lookups' i = lookups i)
    (kept : UdpRowKept mem p.rows p'.rows i) : UdpRowKept mem s.rows s'.rows i := by
  refine ⟨fun h => b.none_back (kept.1 (a.none_fwd h)), fun sock here => ?_⟩
  obtain ⟨d, there⟩ := kept.2 _ (a.fwd here)
  obtain ⟨old, read, eq⟩ := b.back there
  refine ⟨d, read.trans (congrArg (fun x => ok (some x)) ?_)⟩
  rw [same_] at eq
  have before := a.waits i sock
  have after := b.waits i old
  rw [same_] at after
  cases l : lookups i with
  | none => rw [l] at eq; exact eq.symm
  | _ =>
    rw [l] at eq before after
    have x := before (by intro h; cases h) here
    have y := after (by intro h; cases h) read
    cases sock; cases old
    simp_all [ColdWildcardLookup.clear]

theorem udp_dropped_of_cleared {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {lookups : ColdWildcardLookups} {c : Cfg} {s s' p p' : UdpState} {n i : Usize}
    {head : List U8 → Meta → Prop} (a : UdpLookupsCleared mem lookups s p)
    (b : UdpLookupsCleared mem (lookups.set i .none) s' p')
    (dropped : ColdWildcardHeadDropped mem c p p' n i head) : ColdWildcardHeadDropped mem c s s' n i head := by
  obtain ⟨sock, sock', m, rest, rest', met, met', pay, row, row', view, view', is, checked, octets, same_, rx, wait⟩ :=
    dropped.row
  obtain ⟨old, read, rfl⟩ := a.back row
  rw [(lookups i).clear_tx old] at view
  refine ⟨udp_frame_of_cleared a b dropped.frame, dropped.inside, fun j inside other =>
      udp_row_of_cleared a b (ColdWildcardLookups.set_other _ other) (dropped.other j inside other),
    old, sock', m, rest, rest', met, met', pay, read,
    (b.same_row laws (ColdWildcardLookups.set_same ..)).symm.trans row', view, view', is, checked, octets, ?_, ?_, wait⟩
  · cases l : lookups i <;> rw [l] at same_ <;> exact ⟨same_.port, same_.bootstrap, same_.address, same_.remote⟩
  · cases l : lookups i <;> rw [l] at rx <;> exact rx

/-! ### A pull that changes deferral marks alone changes no head -/

private theorem find_acquiring_kept {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {r r' : Rows} {n : Usize} (rows : ∀ i, i.val < n.val → UdpRowKept mem r r' i) (port : U16) :
    ∀ (k : Nat) (at_ : Usize), n.val - at_.val = k →
      Udp.find_acquiring_loop mem r' port n at_ = Udp.find_acquiring_loop mem r port n at_ := by
  intro k
  induction k with
  | zero =>
    intro at_ left
    have stop : ¬ at_ < n := by scalar_tac
    rw [Udp.find_acquiring_loop.eq_1 mem r', Udp.find_acquiring_loop.eq_1 mem r, ite_eq_right stop, ite_eq_right stop]
  | succ k ih =>
    intro at_ left
    have inside : at_ < n := by scalar_tac
    obtain ⟨at1, added, value⟩ := usize_succ at_ n (by scalar_tac)
    rw [Udp.find_acquiring_loop.eq_1 mem r', Udp.find_acquiring_loop.eq_1 mem r, ite_eq_left inside, ite_eq_left inside]
    have rest := ih at1 (by omega)
    have kept := rows at_ (by scalar_tac)
    obtain ⟨o, _, acc⟩ := laws.law.agree r at_
    cases o with
    | none => simp only [acc.row, kept.1 acc.row, Std.bind_ok, added, rest]
    | some sock =>
      obtain ⟨d, there⟩ := kept.2 sock acc.row
      simp only [acc.row, there, Std.bind_ok, added, rest]

private theorem first_kept {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {s s' : UdpState} {i : Usize} (kept : UdpRowKept mem s.rows s'.rows i) :
    Udp.first mem s' i = Udp.first mem s i := by
  unfold Udp.first
  obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
  cases o with
  | none => simp only [acc.row, kept.1 acc.row]
  | some sock =>
    obtain ⟨d, there⟩ := kept.2 sock acc.row
    simp only [acc.row, there, Std.bind_ok]

private theorem headStays_kept {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {n : Usize} {s s' : UdpState} (count : (uRowsQp mem).count s.rows = ok n)
    (count' : (uRowsQp mem).count s'.rows = ok n) (frame : UdpPullFrame s s')
    (rows : ∀ i, i.val < n.val → UdpRowKept mem s.rows s'.rows i) {m : Meta} (stays : UdpHeadStays mem s m) :
    UdpHeadStays mem s' m := by
  obtain ⟨r, d, t, c, rfl⟩ : ∃ r d t c, s' = { s with rows := r, deferred_at := d, turn := t, chosen := c } :=
    ⟨_, _, _, _, frame⟩
  rcases stays with may | waits
  · refine .inl (Eq.trans ?_ may)
    unfold udpHeadSendable Udp.sendable_unspecified Udp.boots Udp.find_acquiring
    simp only [count, count', Std.bind_ok, fun port => find_acquiring_kept laws rows port _ 0#usize rfl]
    rfl
  · exact .inr ⟨waits.1, (awaits_source_same (s := s)
      (s' := { s with rows := r, deferred_at := d, turn := t, chosen := c }) rfl rfl rfl rfl m).trans waits.2⟩

theorem udp_headsStay_kept {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {n : Usize} {s s' : UdpState} (count : (uRowsQp mem).count s.rows = ok n)
    (count' : (uRowsQp mem).count s'.rows = ok n) (frame : UdpPullFrame s s')
    (rows : ∀ i, i.val < n.val → UdpRowKept mem s.rows s'.rows i) (stay : UdpHeadsStay mem n s) :
    UdpHeadsStay mem n s' := fun i m inside first =>
  headStays_kept laws count count' frame rows (stay i m inside ((first_kept laws (rows i inside)).symm.trans first))

theorem udp_pull_of_heads {mem : memory.Memory UM U P Rows Addr} (laws : RowsOk (uRowsQp mem))
    {n : Usize} {s s' : UdpState} {now : U64} {p : layer.Pulled Ab}
    (count : (uRowsQp mem).count s.rows = ok n) (free : s.send_error = none) (stay : UdpHeadsStay mem n s)
    (run : (udpLayerTakes mem).pull s now = ok (p, s')) : p = .Nothing := by
  obtain ⟨s1, o, sel⟩ := udp_select_run laws count now
  rw [pull_chosen free sel] at run
  unfold pullChosen at run
  cases o with
  | none => exact (Prod.mk.inj (Library.ok_inj run)).1.symm
  | some i =>
    have stay1 := udp_headsStay_kept laws count sel.count sel.frame sel.rows stay
    obtain ⟨inside, _⟩ := sel.chosen i rfl
    dsimp only at run
    obtain ⟨m, first, run⟩ := Library.bind_ok_inv run
    cases m with
    | none => exact (Prod.mk.inj (Library.ok_inj run)).1.symm
    | some m =>
      dsimp only at run
      obtain ⟨b, check, run⟩ := Library.bind_ok_inv run
      cases b with
      | true => simp only [↓reduceIte] at run; exact (Prod.mk.inj (Library.ok_inj run)).1.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        rcases stay1 i m inside first with yes | ⟨named, awaits⟩
        · rw [check] at yes; cases Library.ok_inj yes
        · have copied := (first_copy_ok mem _ _ _).mpr first
          cases unsendable_to_run mem run with
          | deferred _ _ => rfl
          | checked verdict _ _ =>
            cases verdict with
            | empty none_ => rw [copied] at none_; cases Library.ok_inj none_
            | unspecified again unspec _ =>
              obtain rfl := Option.some.inj (Library.ok_inj (copied.symm.trans again))
              rw [named] at unspec; cases Library.ok_inj unspec
            | specified again _ _ waits _ =>
              obtain rfl := Option.some.inj (Library.ok_inj (copied.symm.trans again))
              rw [awaits] at waits; cases Library.ok_inj waits

end QuietPull

#print axioms udp_pull_cleared
#print axioms udp_dropped_of_cleared
#print axioms udp_headsStay_kept
#print axioms udp_pull_of_heads

end StackGlue.Poll
