import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Lemmas.Walk
import TcpLayer.Top.Join.SettleOthers

/-! # An OPEN leaves every row but a CLOSED one as it was

It writes only the place it was asked for, and only when the row there is CLOSED. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {before after : Tcp M Bf Rn Rw Ow} {at_ : Usize}
  {answer : fictionet_interface_streams.tcp.TcpHostAnswer}

/-- Every row is the row it was, unless that was CLOSED. -/
abbrev OpenSame (mem : memory.Memory M Bf Rn Rw Ow) : Tcp M Bf Rn Rw Ow → Tcp M Bf Rn Rw Ow → Prop :=
  RowsRel mem fun _ old row => old.incarnation.state = .Closed ∨ row = old

private theorem open_same (others : OthersSame mem at_ before after) {found : conn.Conn Bf Rn}
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before.rows at_ = ok (some found))
    (closed : found.incarnation.state = .Closed) : OpenSame mem before after := by
  have held {i : Usize} {old row : conn.Conn Bf Rn} (slot : SlotSome mem before i old) (same : i ≠ at_ → row = old) :
      old.incarnation.state = .Closed ∨ row = old := by
    by_cases here : i = at_
    · obtain ⟨_, _, _, there⟩ := slot
      subst here
      obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
      exact .inl closed
    · exact .inr (same here)
  exact ⟨fun i row slot => (others.back i row slot).imp fun _ prior => ⟨prior.1, held prior.1 prior.2⟩,
    fun i old slot => (others.forth i old slot).imp fun _ next => ⟨next.1, held slot next.2⟩, others.count⟩

private theorem OthersSame.trans {mid : Tcp M Bf Rn Rw Ow} (first : OthersSame mem at_ before mid)
    (second : OthersSame mem at_ mid after) : OthersSame mem at_ before after :=
  first.comp second fun _ _ _ _ first second other => (second other).trans (first other)

theorem open_passive_same (laws : TcpStorageLaws mem) {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    (run : Tcp.host_open_passive mem before at_ port bound = ok (answer, after)) : OpenSame mem before after := by
  have closed {row : conn.Conn Bf Rn} (none_ : user.Conn.open_passive_refusal row = ok none) :
      row.incarnation.state = .Closed := by
    rw [TcpEffect.open_passive_refusal_eq] at none_
    have none_ := Library.ok_inj none_
    unfold TcpEffect.openPassiveRefusal at none_
    split at none_ <;> first | assumption | cases none_
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem before at_ port bound answer after).mp run with
  | vacant | refused | busy => exact .of_rows (fun _ _ => .inr rfl) rfl
  | @gone row _ _ _ slot none_ _ flush _ select =>
    exact open_same ((flush_others laws flush).trans (written_back laws select (row := row) rfl)) slot (closed none_)
  | opened slot none_ _ flush _ select | failed slot none_ _ flush _ select =>
    exact open_same ((flush_others laws flush).trans (written_back laws select rfl)) slot (closed none_)

theorem open_active_same (laws : TcpStorageLaws mem) {now : U64} {la ra : fictionet_core.addresses.Address}
    {lp rp : U16} {mtu : U32}
    (run : Tcp.host_open_active mem before now at_ (la, lp) (ra, rp) mtu = ok (answer, after)) :
    OpenSame mem before after := by
  rw [TcpEffect.Tcp.host_open_active_eq] at run
  obtain ⟨network, _, run⟩ := Library.bind_ok_inv run
  cases network with
  | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_rows (fun _ _ => .inr rfl) rfl
  | some network =>
    obtain ⟨o, slot, run⟩ := Library.bind_ok_inv run
    cases o with
    | none => obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact .of_rows (fun _ _ => .inr rfl) rfl
    | some row =>
      by_cases closed : row.incarnation.state = .Closed
      · refine open_same (at_ := at_) ?_ slot closed
        repeat' (first
          | (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; exact same_rows rfl)
          | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb); split_pairs
          | (simp only [Aeneas.Std.uncurry_apply_pair] at run)
          | (split at run))
        all_goals
          obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
          refine (flush_others laws (by assumption)).trans ?_
          first
          | exact written_back laws (by assumption) rfl
          | exact written_back laws (by assumption) (row := row) rfl
      · have same : after = before := by
          cases state : row.incarnation.state <;> simp only [state, bind_ok, uncurry_apply_pair] at run
          · exact absurd state closed
          all_goals
            repeat' (first
              | exact (Library.ok_pair_inj run).2.symm
              | (simp only [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal, bind_ok] at run)
              | (have hb := Library.bind_ok_inv run; obtain ⟨_, _, run⟩ := hb)
              | (split at run))
        exact .of_rows (fun _ _ => .inr rfl) (congrArg _ same)

end TcpTop
