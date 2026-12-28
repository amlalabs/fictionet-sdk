import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Lemmas.Tier1.RowsAfterFlush
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.SettleOthers

/-! # An OPEN leaves every row as it was, or it is in no open state

It opens only the place it was asked for, and only when the row there is CLOSED. The row is then CLOSED still, in
LISTEN or in SYN-SENT. From another row it takes at most the reset the row owes. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerFlushRowReset TcpLayerTier1 TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {answer : fictionet_interface_streams.tcp.TcpHostAnswer}

/-- Every row is the row it was, but for a reset it owed, or it is in no open state. -/
abbrev OpenSame (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ old row => ¬ TcpEffect.Opened row.incarnation.state ∨ row = old ∨ row = flushed old

private theorem flushed_rows {mid : Tcp M Bf Rn Rw Ow} (taken : ResetsTaken mem before mid) :
    RowsRel mem (fun _ old row => row = old ∨ row = flushed old) before mid := by
  refine ⟨fun i row ⟨n, counted, inside, read⟩ => ?_, fun i old ⟨n, counted, inside, read⟩ => ?_, taken.count⟩ <;>
    rcases taken.row i with same | ⟨c, prior, next⟩
  · exact ⟨row, ⟨n, taken.count.symm.trans counted, inside, same.symm.trans read⟩, .inl rfl⟩
  · cases Library.ok_inj (next.symm.trans read)
    exact ⟨c, ⟨n, taken.count.symm.trans counted, inside, prior⟩, .inr rfl⟩
  · exact ⟨old, ⟨n, taken.count.trans counted, inside, same.trans read⟩, .inl rfl⟩
  · cases Library.ok_inj (prior.symm.trans read)
    exact ⟨_, ⟨n, taken.count.trans counted, inside, next⟩, .inr rfl⟩

/-- The OPEN of a CLOSED row: the resets that go first go to the host, and then a row in no open state takes the place. -/
private theorem open_same (laws : TcpStorageLaws mem) {mid : Tcp M Bf Rn Rw Ow} {found : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows at_ = ok (some found))
    (closed : found.incarnation.state = .Closed) (taken : ResetsTaken mem before mid)
    {first : Option (conn.Conn Bf Rn)} {back : Option (conn.Conn Bf Rn) → Rw} {last : conn.Conn Bf Rn}
    (select : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (first, back))
    (written : after.rows = back (first.map fun _ => last))
    (wrote : ∀ row, first = some row → last = row ∨ ¬ TcpEffect.Opened last.incarnation.state) :
    OpenSame mem before after := by
  have others := (flushed_rows taken).comp (S := fun i old row => i ≠ at_ → row = old)
    (T := fun i old row => i ≠ at_ → row = old ∨ row = flushed old) (written_back laws select written)
    fun _ _ _ _ first second other => second other ▸ first
  have still (row : conn.Conn Bf Rn) (slot : SlotSome mem mid at_ row) : ¬ TcpEffect.Opened row.incarnation.state := by
    obtain ⟨_, ⟨_, _, _, prior⟩, same⟩ := (flushed_rows taken).back at_ row slot
    cases Library.ok_inj (prior.symm.trans read)
    have shut : row.incarnation.state = .Closed := by rcases same with rfl | rfl <;> exact closed
    simp [TcpEffect.Opened, shut]
  have shut (row : conn.Conn Bf Rn) (slot : SlotSome mem after at_ row) : ¬ TcpEffect.Opened row.incarnation.state := by
    cases first with
    | none =>
      have same : after.rows = mid.rows := written.trans (laws.rows.2.2.2 _ _ _ select)
      exact still row (by simpa only [SlotSome, same] using slot)
    | some prior =>
      obtain ⟨rfl, there⟩ := (slot_write laws select written).2.1 row slot
      exact (wrote prior rfl).elim (fun same => same ▸ still prior there) id
  have held {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem after i row)
      (same : i ≠ at_ → row = old ∨ row = flushed old) :
      ¬ TcpEffect.Opened row.incarnation.state ∨ row = old ∨ row = flushed old := by
    by_cases here : i = at_
    · subst here; exact .inl (shut row slot)
    · exact .inr (same here)
  exact ⟨fun i row slot => (others.back i row slot).imp fun _ prior => ⟨prior.1, held slot prior.2⟩,
    fun i old slot => (others.forth i old slot).imp fun _ next => ⟨next.1, held next.1 next.2⟩, others.count⟩

private theorem listening_state {iR iM eR eM} {row next : conn.Conn Bf Rn} {port bound generation}
    (run : user.Conn.open_passive iR iM eR eM row port bound generation = ok (.Ok (), next)) :
    ¬ TcpEffect.Opened next.incarnation.state := by
  cases (TcpEffect.open_passive_effect iR iM eR eM row port bound generation _).mp run with
  | listening _ _ _ listen =>
    rw [TcpEffect.listen_again_eq] at listen
    obtain rfl := Library.ok_inj listen
    simp [TcpEffect.Opened]

theorem open_passive_same (laws : TcpStorageLaws mem) {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) : OpenSame mem before after := by
  have closed {row : conn.Conn Bf Rn} (none_ : user.Conn.open_passive_refusal row = ok none) :
      row.incarnation.state = .Closed := by
    rw [TcpEffect.open_passive_refusal_eq] at none_
    have none_ := Library.ok_inj none_
    unfold TcpEffect.openPassiveRefusal at none_
    split at none_ <;> first | assumption | cases none_
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | vacant | refused | busy => exact .of_rows (fun _ _ => .inr (.inl rfl)) rfl
  | @gone row _ _ _ slot none_ _ flush _ select =>
    exact open_same laws slot (closed none_) (resetsTaken_of_flush laws flush).1 select (last := row) rfl
      fun _ none_ => by cases none_
  | opened slot none_ _ flush _ select _ ran =>
    exact open_same laws slot (closed none_) (resetsTaken_of_flush laws flush).1 select rfl
      fun _ _ => .inr (listening_state ran)
  | failed slot none_ _ flush _ select _ ran =>
    refine open_same laws slot (closed none_) (resetsTaken_of_flush laws flush).1 select rfl fun _ same => .inl ?_
    cases same
    exact (TcpEffect.open_passive_waiter ran).1 _ rfl

private theorem opening_state {iR iM eR eM} {row next : conn.Conn Bf Rn} {ends now generation mtu}
    (run : user.Conn.open_active_with_mtu iR iM eR eM row ends now generation mtu = ok (.Ok (), next)) :
    ¬ TcpEffect.Opened next.incarnation.state := by
  cases (TcpEffect.open_active_with_mtu_effect iR iM eR eM row ends now generation mtu _).mp run with
  | opened _ _ _ _ _ _ _ _ refresh =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM _
    obtain rfl := Library.ok_inj (refresh.symm.trans shaped)
    simp [TcpEffect.Opened]

/-- A CLOSED row is CLOSED after its reset is taken, and its place holds a row still. -/
private theorem closed_of_taken {mid : Tcp M Bf Rn Rw Ow} (taken : ResetsTaken mem before mid)
    {old : conn.Conn Bf Rn} {found : Option (conn.Conn Bf Rn)}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows at_ = ok (some old))
    (closed : old.incarnation.state = .Closed)
    (now : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row mid.rows at_ = ok found) :
    found.map (·.incarnation.state) = some .Closed := by
  rcases taken.row at_ with same | ⟨_, prior, next⟩
  · cases Library.ok_inj (now.symm.trans (same.trans read)); exact congrArg some closed
  · cases Library.ok_inj (prior.symm.trans read)
    cases Library.ok_inj (now.symm.trans next); exact congrArg some closed

/-- An active OPEN that is refused changes no row. One that is taken found a CLOSED row, and wrote the row it opened
there after the resets that go first. -/
theorem open_active_rows (laws : TcpStorageLaws mem) {now : U64} {la ra : fictionet_core.addresses.Address}
    {lp rp : U16} {mtu : U32}
    (run : Tcp.host_open_active mem before now at_ (la, lp) (ra, rp) mtu = ok (answer, after)) :
    (∃ e, answer = .Refused e) ∧ after.rows = before.rows ∨
      (∃ nm, answer = .Named nm) ∧ ∃ mid old row back next ends generation,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows at_ = ok (some old) ∧
        old.incarnation.state = .Closed ∧ ResetsTaken mem before mid ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut mid.rows at_ = ok (some row, back) ∧
        user.Conn.open_active_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row ends now generation mtu = ok (.Ok (), next) ∧
        after.rows = back (some next) := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  simp only [TcpEffect.open_active_on_device_eq, TcpEffect.open_active_refusal_eq, bind_ok] at run
  obtain ⟨network, _, run⟩ := Library.bind_ok_inv run
  cases network with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩
  | some network =>
    obtain ⟨o, slot, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩
    | some old =>
      obtain ⟨used, _, run⟩ := Library.bind_ok_inv run
      cases used with
      | true => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩
      | false =>
      by_cases closed : old.incarnation.state = .Closed
      · simp only [closed, TcpEffect.openActiveRefusal, bind_ok, uncurry_apply_pair] at run
        repeat' (first
          | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact .inl ⟨⟨_, rfl⟩, rfl⟩)
          | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
          | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
          | (split at run))
        all_goals
          have taken := resetsTaken_of_flush_first laws ‹Tcp.flush_resets_first _ _ _ _ = ok _›
          have select := ‹mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut _ _ = ok _›
          obtain ⟨_, _, read, edit⟩ := laws.rows.1 (Tcp.rows ‹_›) at_
          cases Library.ok_inj (edit.symm.trans select)
          have shut := closed_of_taken taken slot closed read
          first
          | exact (Option.some_ne_none _ shut.symm).elim
          | (have opened := ‹user.Conn.open_active_with_mtu _ _ _ _ _ _ _ _ _ = ok _›
             obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
             first
             | exact .inr ⟨⟨_, rfl⟩, _, _, _, _, _, _, _, slot, closed, taken, select, opened, rfl⟩
             | (cases (TcpEffect.open_active_with_mtu_effect _ _ _ _ _ _ _ _ _ _).mp opened with
                | refused refusal =>
                  rw [TcpEffect.open_active_refusal_eq] at refusal
                  simp_all [TcpEffect.openActiveRefusal]))
      · refine .inl ?_
        cases state : old.incarnation.state <;>
          simp only [state, TcpEffect.openActiveRefusal, bind_ok, uncurry_apply_pair] at run
        · exact absurd state closed
        all_goals
          repeat' (first
            | (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨⟨_, rfl⟩, rfl⟩)
            | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb))

theorem open_active_same (laws : TcpStorageLaws mem) {now : U64} {la ra : fictionet_core.addresses.Address}
    {lp rp : U16} {mtu : U32}
    (run : Tcp.host_open_active mem before now at_ (la, lp) (ra, rp) mtu = ok (answer, after)) :
    OpenSame mem before after := by
  rcases open_active_rows laws run with ⟨-, same⟩ | ⟨-, _, _, _, _, _, _, _, slot, closed, taken, select, ran, written⟩
  · exact .of_rows (fun _ _ => .inr (.inl rfl)) same
  · exact open_same laws slot closed taken select written fun _ _ => .inr (opening_state ran)

end TcpTop
