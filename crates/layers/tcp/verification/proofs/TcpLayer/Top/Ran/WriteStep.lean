import TcpLayer.Effect.Stream.WriteSendAt
import TcpLayer.Lemmas.Data.Send.FreeRunsLeft
import TcpLayer.Lemmas.Data.Send.WriteTaken
import TcpLayer.Lemmas.Frame.SendHeldWrite
import TcpLayer.Top.Ran.RowStep
import TcpLayer.Top.Ran.StatusRow

/-! # A write by place and the lent room, as steps of a run -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerStepClock (effNow effNow_of_le)
open TcpLayerTopFrameSendHeld (RowsHeld)
open TcpLayerTopInv TcpLayerTopJoin TcpProtoSpec.HostCalls
open TcpLayerTopDataSendRoom (SameRuns free_runs_left)
open fictionet_interface_streams.tcp (TcpName TcpStatus TcpError)

set_option autoImplicit false

namespace TcpRan

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : TcpHostConfig}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32} {opens : Usize → Prop} {now : U64}
  {host next : Tcp M Bf Rn Rw Ow} {nm : TcpName} {log : List TcpSettleEv} {events : List LayerEvSettle}

/-- What a write by place does: none of its octets were taken and the rows hold what they held, or the octets that it
took are a SEND on the row. -/
theorem write_ran (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {at_ : Usize}
    {data : Slice U8} {said} (ran : stream.Tcp.write_send_at mem host now at_ data = ok (said, next)) :
    ((∃ rows, RowsHeld mem laws host rows ∧ next = { host with rows }) ∧ ∀ count, said = .Ok count → count = 0#usize) ∨
      ∃ count row, said = .Ok count ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row host.rows at_ = ok (some row) ∧ count ≠ 0#usize ∧
        (row.incarnation.state ≠ .Closed ∧ row.orphaned = false ∧ count.val ≤ data.length) ∧
        ∀ {nm : TcpName} {taken : Slice U8}, nm.row = at_ → TcpEffect.ownsName row nm.generation → Slice.len taken = count →
          taken.val = data.val.take count.val →
          RowStep mem laws deviceMtu opens now host
            [(.inl (.SendWritten nm count false, taken), .inl (.Taken, []))] next := by
  obtain ⟨seat, back, read, select⟩ := laws.rows.1 host.rows at_
  have still {row : conn.Conn Bf Rn}
      (here : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut host.rows at_ = ok (some row, back)) :
      RowsHeld mem laws host (back (some row)) := .of_write here (.refl row)
  cases seat with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_vacant mem host now at_ data select))
    exact .inl ⟨⟨_, by rw [laws.rows.2.2.2 _ _ _ select]; exact .of_reads rfl fun _ => rfl, rfl⟩, nofun⟩
  | some row =>
  cases owned : row.orphaned with
  | true =>
    obtain ⟨rfl, rfl⟩ :=
      Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_released mem host now at_ data select owned))
    exact .inl ⟨⟨_, still select, rfl⟩, nofun⟩
  | false =>
  cases refusal : TcpEffect.sendRefusal row with
  | some e =>
    obtain ⟨te, told⟩ : ∃ te, tcp_error_of e = ok te := by
      rw [TcpEffect.tcp_error_of_eq]; cases e <;> exact ⟨_, rfl⟩
    obtain ⟨rfl, rfl⟩ :=
      Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_refused mem host now at_ data select owned refusal told))
    exact .inl ⟨⟨_, still select, rfl⟩, nofun⟩
  | none =>
  obtain ⟨past, limit, -⟩ := TcpLayerTopDataUser.user_send_past_limit_spec
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row
  cases past with
  | true =>
    obtain ⟨rfl, rfl⟩ :=
      Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_past mem host now at_ data select owned refusal limit))
    exact .inl ⟨⟨_, still select, rfl⟩, nofun⟩
  | false =>
  obtain ⟨count, held, copied, wrote, size, room, sent, octets, none_⟩ := TcpLayerTopDataSend.write_taken
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) data
    (TcpTop.row_wf_of_rel live read owned).1 refusal limit
  obtain ⟨rfl, rfl⟩ :=
    Library.ok_pair_inj (ran.symm.trans (TcpEffect.write_send_at_taken mem host now at_ data select owned refusal limit wrote))
  by_cases zero : count.val = 0
  · refine .inl ⟨⟨_, .of_write select (none_ zero), ?_⟩, fun _ is => ?_⟩
    · rw [ite_eq_left zero, ite_eq_left zero, effNow_of_le host 0#u64 (Nat.zero_le _)]
    · cases is; exact UScalar.eq_of_val_eq zero
  have open_ : row.incarnation.state ≠ .Closed := fun closed => by
    unfold TcpEffect.sendRefusal at refusal
    split at refusal <;> simp [closed] at refusal
  refine .inr ⟨count, row, rfl, read, fun is => zero (congrArg UScalar.val is), ⟨open_, owned, by omega⟩,
    fun at_row owns size is => ?_⟩
  subst at_row size
  rw [ite_eq_right zero, ite_eq_right zero]
  obtain ⟨count₁, reads₁⟩ := laws.rows.2.1 host.rows _ row back select copied
  obtain ⟨seat, back', read', select'⟩ := laws.rows.1 (back (some copied)) _
  obtain rfl : seat = some copied := (Library.ok_inj (((reads₁ _).trans (ite_eq_left rfl)).symm.trans read')).symm
  obtain ⟨count₂, reads₂⟩ := laws.rows.2.1 _ _ copied back' select' (TcpEffect.plainRow row _ held)
  obtain ⟨count₃, reads₃⟩ := laws.rows.2.1 host.rows _ row back select (TcpEffect.plainRow row _ held)
  refine .sent (.of_write select room) select' (by obtain ⟨_, rfl, -⟩ := room; exact owns) sent
    (fun len long => is ▸ octets len (long.trans (congrArg _ (Slice.len_val _).symm)))
    (.of_reads (count₃.trans (count₂.trans count₁).symm) fun i => ?_)
  dsimp only
  rw [reads₂, reads₃, reads₁]
  split <;> rfl

theorem write_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {told : TcpStatus}
    {data taken : Slice U8} (named : stream.Tcp.status mem host nm = ok (some told))
    (ran : stream.Tcp.write_send_at mem host now nm.row data = ok (.Ok (Slice.len taken), next)) (some_ : taken.val ≠ [])
    (first : taken.val <+: data.val) :
    RowStep mem laws deviceMtu opens now host
      [(.inl (.SendWritten nm (Slice.len taken) false, taken), .inl (.Taken, []))] next := by
  obtain ⟨_, _, -, read, owned, -⟩ := row_of_status laws named
  have size : (Slice.len taken).val = taken.val.length := Slice.len_val taken
  rcases write_ran (opens := opens) live ran with ⟨-, none_⟩ | ⟨_, _, is, there, -, -, step⟩
  · have := congrArg UScalar.val (none_ _ rfl)
    exact absurd (List.eq_nil_of_length_eq_zero (size ▸ this)) some_
  · cases is
    obtain rfl := Option.some.inj (Library.ok_inj (there.symm.trans read))
    exact step rfl owned rfl (size ▸ List.prefix_iff_eq_take.mp first)

theorem unsent_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events) {at_ : Usize}
    {data : Slice U8} {said} (ran : stream.Tcp.write_send_at mem host now at_ data = ok (said, next))
    (none_ : ∀ count, said = .Ok count → count = 0#usize) : RowStep mem laws deviceMtu opens now host [] next := by
  rcases write_ran (opens := opens) live ran with ⟨⟨_, held, rfl⟩, -⟩ | ⟨_, _, is, -, some_, -⟩
  · exact .room held
  · exact absurd (none_ _ is) some_

/-- The program left the octets `written` in the room that `send_room` lent. -/
theorem room_step (live : TcpTop.TcpRel mem laws config key cookieKey deviceMtu host log events)
    {free written : Option (Slice U8 × Slice U8)} {back} (ran : stream.Tcp.send_room mem host nm = ok (free, back))
    (sizes : written.map (fun (a, b) => (a.length, b.length)) = free.map fun (a, b) => (a.length, b.length)) :
    RowStep mem laws deviceMtu opens now host [] (back written) := by
  have same : SameRuns free written := by
    rcases free with _ | ⟨_, _⟩ <;> rcases written with _ | ⟨_, _⟩ <;> simp_all [SameRuns]
  cases (TcpEffect.send_room_effect mem host nm _ _).mp ran with
  | missing named =>
    cases (TcpEffect.named_mut_effect mem host nm _ _).mp named with
    | missing select =>
      rw [laws.rows.2.2.2 _ _ _ select]
      exact .room (.of_reads rfl fun _ => rfl)
    | stale select _ => exact .room (.of_write select (.refl _))
  | live named lent =>
    cases (TcpEffect.named_mut_effect mem host nm _ _).mp named with
    | live select current =>
      obtain ⟨seat, _, read, again⟩ := laws.rows.1 host.rows nm.row
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj (again.symm.trans select)
      obtain ⟨_, _, run, left⟩ := free_runs_left (bufLaw laws) _ (TcpTop.row_wf_of_rel live read current.2.2).1
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans lent)
      obtain ⟨ring, is, kept, len, bytes⟩ := left _ same
      dsimp only
      rw [is]
      exact .room (.of_write select ⟨ring.storage, by rw [← kept], len, bytes⟩)

end TcpRan
