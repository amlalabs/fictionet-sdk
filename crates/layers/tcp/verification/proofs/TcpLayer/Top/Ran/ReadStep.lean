import TcpLayer.Effect.User.ConsumeNonempty
import TcpLayer.Lemmas.Frame.SendHeldWrite
import TcpLayer.Top.Calls.IoReadAnswers
import TcpLayer.Top.Calls.Reads
import TcpLayer.Top.Ran.RowStep

/-! # A read by place, as a step of a run -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopFrameSendHeld (RowsHeld)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpRan

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- What a read by place does: it gave no octet and the rows hold what they held, or the octets that it gave are a RECEIVE
on the row. -/
theorem read_ran (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {at_ : Usize}
    {out filled : Slice U8} {said} (ran : stream.Tcp.read_recv_at mem host now at_ out = ok (said, next, filled)) :
    ((∃ rows, RowsHeld mem laws host rows ∧ next = { host with rows }) ∧
        ∀ count owes, said = .Ok (count, owes) → count = 0#usize) ∨
      ∃ count owes row, said = .Ok (count, owes) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok (some row) ∧ count ≠ 0#usize ∧
        row.orphaned = false ∧ 0 < row.recv_buffer.len.val ∧ ∀ {nm : TcpName} (data : Slice U8), nm.row = at_ →
          TcpEffect.ownsName row nm.generation →
          RowStep mem laws deviceMtu opens now host [(.inl (.ReceiveRead nm count, data),
            .inl (.Received count, TcpLayerTopDataRing.ringBytes (bufLaw laws) row.recv_buffer))] next := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 host.rows at_
  have still {row : conn.Conn Bf Rn}
      (here : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows at_ = ok (some row, back)) :
      RowsHeld mem laws host (back (some row)) := .of_write here (.refl row)
  cases seat with
  | none =>
    cases Library.ok_inj (ran.symm.trans (TcpTop.read_recv_at_absent select (fun _ same => nomatch same) out))
    exact .inl ⟨⟨_, by rw [laws.rows.2.2.2 _ _ _ select]; exact .of_reads rfl fun _ => rfl, rfl⟩, nofun⟩
  | some row =>
  cases owned : row.orphaned with
  | true =>
    cases Library.ok_inj (ran.symm.trans (TcpTop.read_recv_at_absent select (fun _ same => Option.some.inj same ▸ owned) out))
    exact .inl ⟨⟨_, still select, rfl⟩, nofun⟩
  | false =>
  rcases Nat.eq_zero_or_pos row.recv_buffer.len.val with empty | unread
  · cases Library.ok_inj (ran.symm.trans (TcpTop.read_recv_at_nothing select owned (UScalar.eq_of_val_eq empty) out))
    refine .inl ⟨⟨_, still select, rfl⟩, fun _ _ is => ?_⟩
    cases ended : TcpTop.readEnd row <;> rw [ended] at is <;> cases is
    rfl
  rcases Nat.eq_zero_or_pos out.length with full | room
  · cases Library.ok_inj (ran.symm.trans (TcpTop.read_recv_at_no_room select owned unread full))
    exact .inl ⟨⟨_, still select, rfl⟩, fun _ _ is => by cases is; rfl⟩
  obtain ⟨_, _, count, _, -, size, -, run⟩ :=
    TcpTop.read_recv_at_ready (bufLaw laws) select owned (TcpTop.row_wf_of_rel live read owned).2.1 unread room
  obtain ⟨row', took, run⟩ := Library.bind_ok_inv (run.symm.trans ran)
  cases Library.ok_inj run
  have some_ : 0 < count.val := by omega
  have held : count.val ≤ row.recv_buffer.len.val := by omega
  refine .inr ⟨count, _, row, rfl, read, fun is => by simp [is] at some_, owned, unread, fun data at_row owns => ?_⟩
  subst at_row
  exact .received select owns some_ held ((TcpEffect.consume_nonempty_eq some_ held).symm.trans took)

theorem read_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {nm : TcpName}
    {out filled first second : Slice U8} {count : Usize} {owes : Bool} (data : Slice U8)
    (ready : stream.Tcp.readable mem host nm = ok (first, second)) (here : first.val ≠ [])
    (ran : stream.Tcp.read_recv_at mem host now nm.row out = ok (.Ok (count, owes), next, filled)) (some_ : count ≠ 0#usize) :
    RowStep mem laws deviceMtu opens now host
      [(.inl (.ReceiveRead nm count, data), .inl (.Received count, first.val ++ second.val))] next := by
  obtain ⟨-, row, read, owned⟩ := TcpTop.readable_nonempty_owns live ready fun none_ => here (List.append_eq_nil_iff.mp none_).1
  rcases read_ran (opens := opens) live ran with ⟨-, none_⟩ | ⟨_, _, _, is, there, -, -, -, step⟩
  · exact absurd (none_ _ _ rfl) some_
  · cases is
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
    rw [← (TcpTop.owned_runs live read owned ready).1]
    exact step data rfl owned

theorem unread_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {at_ : Usize}
    {out filled : Slice U8} {said} (ran : stream.Tcp.read_recv_at mem host now at_ out = ok (said, next, filled))
    (none_ : ∀ count owes, said = .Ok (count, owes) → count = 0#usize) :
    RowStep mem laws deviceMtu opens now host [] next := by
  rcases read_ran (opens := opens) live ran with ⟨⟨_, held, rfl⟩, -⟩ | ⟨_, _, _, is, -, some_, -⟩
  · exact .room held
  · exact absurd (none_ _ _ is) some_

end TcpRan
