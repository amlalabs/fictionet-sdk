import LayerTcpAcceptance.NamedReadings
import TcpLayer.Lemmas.RowAsLog.OpenRow
import TcpLayer.Lemmas.RowAsLog.UserCalls
import TcpLayer.Lemmas.Timers.ColdReset.ChooseLenResetFacts
import TcpLayer.Lemmas.Timers.Row.Emit.ChosenRow
import TcpLayer.Top.Calls.SentNames
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.ResolutionMeets

/-! # A segment longer than a header carries octets a SEND gave

`long_segment_sent`: when `prepare` answers with a segment of more than 60 octets, the most a TCP header takes (RFC
9293 3.1: 15 words), the row it chose is open, and its name has a SEND of at least one octet in the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin TcpLayerRowAsLog
open TcpLayerTopHandshakeArriveDispatch TcpLayerTopTimersBurst TcpLayerTopTimersBurstHost

set_option autoImplicit false

namespace TcpTop

/-- A segment is built with a header of 60 octets at most. -/
private theorem built_header_le {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {c : conn.Conn B E} {b : output.Built} {len : Usize}
    (ready : PreparedRowReady iR iM eR eM c b len) : b.header.val ≤ 60 := by
  obtain ⟨-, -, -, fast, full⟩ := build_header_and_len _ _ _ _ c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  rw [TcpEffect.needs_full_header_val] at fast full
  cases needs : (b.plan.flags &&& arrive.SYN != 0#u8) || (c.incarnation.cold_mask &&& conn.COLD_TX != 0#u8) with
  | false => rw [fast (by rw [needs])]; split <;> decide
  | true =>
    obtain ⟨o, -, -, options, is, -⟩ := full (by rw [needs])
    omega

/-- Octets given to SEND come from a SEND of at least one. -/
private theorem send_of_stream {tr : List (Entry Msg)} (some_ : sendStream tr ≠ []) :
    ∃ t data urgent push, Entry.user t (.send data urgent push) ∈ tr ∧ data ≠ [] := by
  obtain ⟨data, member, full⟩ := List.flatten_ne_nil_iff.mp some_
  obtain ⟨e, inside, is⟩ := List.mem_filterMap.mp member
  split at is
  · obtain rfl := Option.some.inj is
    exact ⟨_, _, _, _, inside, full⟩
  · cases is

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

theorem long_segment_sent (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s')) (long : 60 < hd.len.val) :
    ∃ at_ row, s'.prepared = .Row at_ ∧ SlotSome mem s at_ row ∧ row.incarnation.state ≠ .Closed ∧
      row.generation ≠ 0#u64 ∧ NameSent (project l) (slotRecordId at_ row) := by
  obtain ⟨-, hBase, base, -⟩ := rel
  obtain ⟨_, _, events, again, base'⟩ := tcp_prepare_keeps now base
  rw [(Library.ok_pair_inj (again.symm.trans run)).2] at base'
  obtain ⟨-, reset | ⟨at_, row, selected, slot, ready⟩⟩ := prepare_some_spec now hd base.toRel run
  · -- A reset of the host's own is a header alone.
    obtain ⟨_, -, rows, -⟩ := base.witness
    obtain ⟨_, counted, -⟩ := rows.rows.count_ok
    cases (TcpEffect.Tcp.prepare_effect mem s now _ _).mp run with
    | reset chosen _ _ _ =>
      obtain ⟨-, -, _, -, is⟩ := TcpLayerTopTimersColdReset.choose_len_reset_facts mem laws counted
        base.toRel.clock_inv.owed_ring (fun set_ => (base.toRel.host_queue.deferred_owed_imp set_).1) chosen reset
      dsimp only at long
      rw [is] at long
      unfold TcpEffect.wireLen at long
      split at long
      · exact absurd long (by decide)
      · split at long <;> exact absurd long (by decide)
    | row _ prepared _ _ _ => cases prepared.symm.trans reset
  · have four : HasFourTuple row.incarnation.state := ready.live
    have open_ : row.incarnation.state ≠ .Closed := fun closed => by rw [closed] at four; exact four
    have text : 0 < s'.built.plan.text.val := by
      by_contra none_
      have zero : s'.built.plan.text = 0#u64 := UScalar.eq_of_val_eq (by have : (0#u64).val = 0 := rfl; omega)
      have size := ready.len_eq
      have header := built_header_le ready
      rw [zero] at size
      have : (UScalar.cast UScalarTy.Usize 0#u64).val = 0 := by simp
      omega
    obtain ⟨start, ends, -⟩ :=
      (TcpLayerTopTimersRowEmit.ChosenRow.of_prepare now hd at_ base.toRel run selected base'.toRel row slot).span text
    -- So the row has octets queued, and its connection log a SEND that gave some.
    obtain ⟨cs, own, rows, -⟩ := base'.witness
    obtain ⟨inc, active, positive⟩ := TcpLayerAcceptance.active_of_open rows.rows slot open_
    have matched := active.2.2.2
    have stream : sendStream (entries inc.log) ≠ [] := fun none_ => by
      have length := (matched.send_buf_bytes four).1
      rw [none_] at length
      change 0 = _ + row.send_buffer.len.val at length
      omega
    obtain ⟨t, data, urgent, push, given, some_⟩ := send_of_stream stream
    obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp (List.mem_of_getLast? active.2.2.1)
    obtain ⟨x, member, is⟩ := user_told (own.1 _ matched.in_names) k inc atK given
    have sent : NameSent (project l ++ events) (slotRecordId at_ row) := ⟨x, member, t, data, urgent, push, is, some_⟩
    -- `prepare` takes no call, so the SEND was there before.
    have quiet : events.flatMap CallsEv.above = [] :=
      (base.toRel.kept.step (xs := []) (by simpa only [List.append_nil] using base'.toRel.kept)).2.1
    have before : NameSent (project l) (slotRecordId at_ row) := (nameSent_append.mp sent).resolve_right fun added => by
      obtain ⟨e, inside, -, ask, _, _, _, asks, -⟩ := added.asked
      have asked : ask ∈ events.flatMap CallsEv.above := List.mem_flatMap.mpr ⟨e, inside, asks ▸ List.mem_cons_self ..⟩
      rw [quiet] at asked
      cases asked
    obtain ⟨old, prior, same⟩ := (RunsKept.of_prepare laws run).back at_ row slot
    refine ⟨at_, old, selected, prior, fun closed => open_ (same.closed closed), fun zero => ?_, ?_⟩
    · rw [same.generation, zero] at positive
      exact absurd positive (by decide)
    · rw [← same.id_eq at_]; exact before

end TcpTop

#print axioms TcpTop.long_segment_sent
