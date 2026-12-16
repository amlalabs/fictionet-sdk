import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressResolvingTable

/-! # Native `prepare` does not read `wait_v6`

On a table and on the same table with its lookups taken off, native `prepare`
chooses the same row and answers the same SEND. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ResolvingSelect

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsSl (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

variable {mem : memory.Memory UM U P Rows Addr} {r r' : Rows}

private theorem next_sender_loop_waits (same_ : UdpSameButWaits mem r r') (n : Usize) :
    ∀ (k : Nat) (at_ seen : Usize), n.val - seen.val = k →
      Udp.next_sender_loop mem r' n at_ seen = Udp.next_sender_loop mem r n at_ seen := by
  intro k
  induction k with
  | zero =>
    intro at_ seen left
    have stop : ¬ seen < n := by scalar_tac
    rw [Udp.next_sender_loop.eq_1 mem r', Udp.next_sender_loop.eq_1 mem r, ite_eq_right stop, ite_eq_right stop]
  | succ k ih =>
    intro at_ seen left
    have inside : seen < n := by scalar_tac
    obtain ⟨seen1, added, value⟩ := usize_succ seen n (by scalar_tac)
    rw [Udp.next_sender_loop.eq_1 mem r', Udp.next_sender_loop.eq_1 mem r, ite_eq_left inside, ite_eq_left inside]
    have rest := fun at1 => ih at1 seen1 (by omega)
    rcases same_.row at_ with ⟨a, b⟩ | ⟨sock, w, a, b⟩ <;> simp only [a, b, Std.bind_ok, added, rest]

private theorem next_sender_deferred_loop_waits (same_ : UdpSameButWaits mem r r') (n : Usize) :
    ∀ (k : Nat) (at_ seen : Usize), n.val - seen.val = k →
      Udp.next_sender_deferred_loop mem r' n at_ seen = Udp.next_sender_deferred_loop mem r n at_ seen := by
  intro k
  induction k with
  | zero =>
    intro at_ seen left
    have stop : ¬ seen < n := by scalar_tac
    rw [Udp.next_sender_deferred_loop.eq_1 mem r', Udp.next_sender_deferred_loop.eq_1 mem r,
      ite_eq_right stop, ite_eq_right stop]
  | succ k ih =>
    intro at_ seen left
    have inside : seen < n := by scalar_tac
    obtain ⟨seen1, added, value⟩ := usize_succ seen n (by scalar_tac)
    rw [Udp.next_sender_deferred_loop.eq_1 mem r', Udp.next_sender_deferred_loop.eq_1 mem r,
      ite_eq_left inside, ite_eq_left inside]
    have rest := fun at1 => ih at1 seen1 (by omega)
    rcases same_.row at_ with ⟨a, b⟩ | ⟨sock, w, a, b⟩ <;> simp only [a, b, Std.bind_ok, added, rest]

private theorem find_acquiring_loop_waits (same_ : UdpSameButWaits mem r r') (port : U16) (n : Usize) :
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
    rcases same_.row at_ with ⟨a, b⟩ | ⟨sock, w, a, b⟩ <;> simp only [a, b, Std.bind_ok, added, rest]

/-- `first`, `boots` and the sender choice read nothing of `wait_v6`. -/
theorem udp_first_waits (same_ : UdpSameButWaits mem r r') (s : UdpState) (i : Usize) :
    Udp.first mem { s with rows := r' } i = Udp.first mem { s with rows := r } i := by
  unfold Udp.first
  rcases same_.row i with ⟨a, b⟩ | ⟨sock, w, a, b⟩ <;> simp only [a, b, Std.bind_ok]

private theorem next_sender_waits (same_ : UdpSameButWaits mem r r') (s : UdpState) :
    Udp.next_sender mem { s with rows := r' } = Udp.next_sender mem { s with rows := r } := by
  unfold Udp.next_sender
  simp only [same_.count, fun n at_ => next_sender_loop_waits same_ n _ at_ 0#usize rfl]

private theorem next_sender_deferred_waits (same_ : UdpSameButWaits mem r r') (s : UdpState) :
    Udp.next_sender_deferred mem { s with rows := r' } = Udp.next_sender_deferred mem { s with rows := r } := by
  unfold Udp.next_sender_deferred
  simp only [same_.count, fun n at_ => next_sender_deferred_loop_waits same_ n _ at_ 0#usize rfl]

theorem udp_boots_waits (same_ : UdpSameButWaits mem r r') (s : UdpState) (m : Meta) :
    Udp.boots mem { s with rows := r' } m = Udp.boots mem { s with rows := r } m := by
  unfold Udp.boots Udp.find_acquiring
  simp only [same_.count, fun port n => find_acquiring_loop_waits same_ port n _ 0#usize rfl]

/-- The sender choice on `s` and on `s` without its lookups. -/
private theorem select_cleared (laws : RowsOk (uRowsSl mem)) {lookups : ColdWildcardLookups} {n : Usize}
    {s : UdpState} {rows : Rows} (count : (uRowsSl mem).count s.rows = ok n)
    (cleared : UdpLookupsCleared mem lookups s { s with rows := rows }) (now : U64) :
    ∃ (s1 : UdpState) (rows1 : Rows) (o : Option Usize),
      (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
        ok (u2, at1)) = ok (s1, o) ∧
      (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem { s with rows := rows }
        ok (({ s with rows := rows } : UdpState), at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem { s with rows := rows } now
        ok (u2, at1)) = ok ({ s1 with rows := rows1 }, o) ∧
      UdpLookupsCleared mem lookups s1 { s1 with rows := rows1 } := by
  obtain ⟨s1, o, sel⟩ := udp_select_run laws count now
  have same_ := (cleared.sameButWaits laws).1
  have run := sel.run
  by_cases idle : s.deferred_at = core.num.U64.MAX
  · rw [ite_eq_left idle] at run ⊢
    rw [ite_eq_left idle]
    obtain ⟨o', next, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    refine ⟨s, rows, o', by rw [next, Std.bind_ok], ?_, cleared⟩
    have moved := (next_sender_waits same_ s).trans next
    dsimp only at moved
    rw [moved, Std.bind_ok]
  · rw [ite_eq_right idle] at run ⊢
    rw [ite_eq_right idle]
    unfold Udp.next_sender_maybe_deferred at run ⊢
    by_cases current : now = s.deferred_at
    · have stays : (now != s.deferred_at) = false := by rw [current]; exact bne_self_eq_false _
      simp only [stays, Bool.false_eq_true, ↓reduceIte] at run ⊢
      obtain ⟨⟨_, _⟩, next, run⟩ := Library.bind_ok_inv run
      obtain ⟨o', found, back⟩ := Library.bind_ok_inv next
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj back)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨s, rows, o', by simp only [found, Std.bind_ok, Std.uncurry_apply_pair], ?_, cleared⟩
      have moved := (next_sender_deferred_waits same_ s).trans found
      dsimp only at moved
      simp only [moved, Std.bind_ok, Std.uncurry_apply_pair]
    · have moved : (now != s.deferred_at) = true := bne_iff_ne.mpr current
      simp only [moved, ↓reduceIte] at run ⊢
      obtain ⟨a, clearA⟩ := clear_deferred_loop_spec mem laws n n.val 0#usize s.rows (by simp) (by simp) count
      obtain ⟨b, clearB⟩ := clear_deferred_loop_spec mem laws n n.val 0#usize rows (by simp) (by simp)
        (cleared.count.trans count)
      have runA : Udp.clear_deferred mem s = ok { s with rows := a, deferred_at := core.num.U64.MAX } := by
        unfold Udp.clear_deferred; simp [count, clearA.loop]
      have runB : Udp.clear_deferred mem { s with rows := rows } =
          ok { s with rows := b, deferred_at := core.num.U64.MAX } := by
        have := cleared.count.trans count
        unfold Udp.clear_deferred; simp [this, clearB.loop]
      have after : UdpLookupsCleared mem lookups { s with rows := a, deferred_at := core.num.U64.MAX }
          { s with rows := b, deferred_at := core.num.U64.MAX } := by
        refine ⟨rfl, clearB.row_count.trans clearA.row_count.symm, fun i => ?_, fun i sock some_ read => ?_⟩
        swap
        · change (uRowsSl mem).row a i = ok (some sock) at read
          have inside : i.val < n.val := by
            by_contra out
            rw [laws.past a n i clearA.row_count (Nat.le_of_not_gt out)] at read
            cases Library.ok_inj read
          obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
          cases o with
          | none => rw [(clearA.after i (by simp) inside).1 acc.row] at read; cases Library.ok_inj read
          | some old =>
            rw [(clearA.after i (by simp) inside).2 old acc.row] at read
            obtain rfl := Option.some.inj (Library.ok_inj read)
            exact cleared.waits i old some_ acc.row
        change (uRowsSl mem).row b i = do
          let place ← (uRowsSl mem).row a i
          ok (place.map (lookups i).clear)
        by_cases inside : i.val < n.val
        · obtain ⟨o, _, acc⟩ := laws.law.agree s.rows i
          cases o with
          | none =>
            rw [(clearA.after i (by simp) inside).1 acc.row,
              (clearB.after i (by simp) inside).1 (cleared.none_fwd acc.row)]
            simp
          | some sock =>
            rw [(clearA.after i (by simp) inside).2 sock acc.row,
              (clearB.after i (by simp) inside).2 _ (cleared.fwd acc.row)]
            cases lookups i <;> simp [ColdWildcardLookup.clear]
        · have past := fun t h => laws.past t n i h (Nat.le_of_not_gt inside)
          rw [past a clearA.row_count, past b clearB.row_count]; simp
      rw [runA, Std.bind_ok] at run
      obtain ⟨⟨_, _⟩, next, run⟩ := Library.bind_ok_inv run
      obtain ⟨o', found, back⟩ := Library.bind_ok_inv next
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj back)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      refine ⟨_, b, o', by simp only [runA, found, Std.bind_ok, Std.uncurry_apply_pair], ?_, after⟩
      have moved := (next_sender_waits (after.sameButWaits laws).1
        { s with deferred_at := core.num.U64.MAX }).trans found
      dsimp only at moved
      simp only [runB, moved, Std.bind_ok, Std.uncurry_apply_pair]

/-- Native `prepare` after its sender choice. -/
private def prepareChosen (mem : memory.Memory UM U P Rows Addr) (s : UdpState) (at_ : Option Usize) :
    Result (Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)) × UdpState) :=
  match at_ with
  | none => ok (none, { s with chosen := core.num.Usize.MAX })
  | some i => do
    let o ← Udp.first mem s i
    match o with
    | none => ok (none, { s with chosen := core.num.Usize.MAX })
    | some m =>
      let b ← unspecified_source mem m s.bootstrap
      if b then Udp.prepare_unspecified mem s i m
      else
        let b1 ← Udp.sendable mem s m
        if b1 then
          let l ← resolved m.local s.source4 s.source6
          let len ← HEADER + m.len
          let is ← send_of l m.remote m.entry len false
          ok (some { len := len, requested := is, least := 0#usize }, { s with chosen := i })
        else ok (none, { s with chosen := core.num.Usize.MAX })

private theorem prepare_chosen {s s1 : UdpState} {now : U64} {at_ : Option Usize}
    (err : s.send_error = none)
    (select : (if s.deferred_at = core.num.U64.MAX then do
        let at1 ← Udp.next_sender mem s
        ok (s, at1)
      else do
        let (at1, u2) ← Udp.next_sender_maybe_deferred mem s now
        ok (u2, at1)) = ok (s1, at_)) :
    udpPrepare mem s now = prepareChosen mem s1 at_ := by
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare prepareChosen
  simp only [err]
  rw [select]
  simp only [Std.bind_ok, Std.uncurry_apply_pair]
  cases at_ <;> rfl

private theorem prepare_owed {s : UdpState} {now : U64} (err : s.send_error ≠ none) :
    udpPrepare mem s now = ok (none, { s with chosen := core.num.Usize.MAX }) := by
  unfold udpPrepare Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
  cases h : s.send_error with
  | none => exact (err h).elim
  | some _ => simp only

/-- Native `prepare` on the table without its lookups: the same answer, and the
state it returns without the same lookups. -/
theorem udp_prepare_cleared (laws : RowsOk (uRowsSl mem)) {lookups : ColdWildcardLookups} {n : Usize}
    {s s' p : UdpState} {now : U64}
    {o : Option (layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))}
    (count : (uRowsSl mem).count s.rows = ok n) (cleared : UdpLookupsCleared mem lookups s p)
    (run : udpPrepare mem s now = ok (o, s')) :
    ∃ p', udpPrepare mem p now = ok (o, p') ∧ UdpLookupsCleared mem lookups s' p' := by
  obtain ⟨rows, rfl⟩ : ∃ rows, p = { s with rows := rows } := ⟨_, cleared.frame⟩
  -- Both answers change the choice only.
  have chose : ∀ {u : UdpState} {t : Rows} (i : Usize), UdpLookupsCleared mem lookups u { u with rows := t } →
      UdpLookupsCleared mem lookups { u with chosen := i } { u with rows := t, chosen := i } :=
    fun _ h => ⟨rfl, h.count, h.row, h.waits⟩
  by_cases err : s.send_error = none
  swap
  · rw [prepare_owed err] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨_, prepare_owed err, chose _ cleared⟩
  obtain ⟨s1, rows1, at_, selS, selP, after⟩ := select_cleared laws count cleared now
  rw [prepare_chosen err selS] at run
  rw [prepare_chosen (s := { s with rows := rows }) err selP]
  have same_ := (after.sameButWaits laws).1
  unfold prepareChosen at run ⊢
  cases at_ with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
    exact ⟨_, rfl, chose _ after⟩
  | some i =>
    dsimp only at run ⊢
    obtain ⟨m, first, run⟩ := Library.bind_ok_inv run
    rw [(udp_first_waits same_ s1 i).trans first, Std.bind_ok]
    cases m with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
      exact ⟨_, rfl, chose _ after⟩
    | some m =>
      dsimp only at run ⊢
      obtain ⟨b, unspecified, run⟩ := Library.bind_ok_inv run
      rw [unspecified, Std.bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte] at run ⊢
        unfold Udp.prepare_unspecified at run ⊢
        obtain ⟨b, may, run⟩ := Library.bind_ok_inv run
        have may' : Udp.sendable_unspecified mem { s1 with rows := rows1 } m = ok b := by
          unfold Udp.sendable_unspecified at may ⊢
          rw [udp_boots_waits same_ s1 m]; exact may
        rw [may', Std.bind_ok]
        cases b with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨_, rfl, chose _ after⟩
        | true =>
          simp only [↓reduceIte] at run ⊢
          obtain ⟨len, sum, run⟩ := Library.bind_ok_inv run
          obtain ⟨is, asked, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          rw [sum, Std.bind_ok, asked, Std.bind_ok]
          exact ⟨_, rfl, chose _ after⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
        obtain ⟨b, may, run⟩ := Library.bind_ok_inv run
        have may' : Udp.sendable mem { s1 with rows := rows1 } m = ok b := may
        rw [may', Std.bind_ok]
        cases b with
        | false =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          exact ⟨_, rfl, chose _ after⟩
        | true =>
          simp only [↓reduceIte] at run ⊢
          obtain ⟨a, res, run⟩ := Library.bind_ok_inv run
          obtain ⟨len, sum, run⟩ := Library.bind_ok_inv run
          obtain ⟨is, asked, run⟩ := Library.bind_ok_inv run
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj run)
          rw [res, Std.bind_ok, sum, Std.bind_ok, asked, Std.bind_ok]
          exact ⟨_, rfl, chose _ after⟩

end ResolvingSelect

#print axioms udp_prepare_cleared

end StackGlue.Poll
