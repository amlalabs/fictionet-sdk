import TcpLayer.Lemmas.Close.Stale
import TcpLayer.Lemmas.Data.Send.SendRoomWrite
import TcpLayer.Lemmas.Data.User.Helpers.RowClock
import TcpLayer.Lemmas.Data.User.TcpHostReceiveSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Frame.SendHeldHost
import TcpLayer.Lemmas.Frame.SendHeldRecords

/-! # A refused SEND as a refusal of the host

A SEND that is refused changes nothing but clocks and octets in the free room of the buffer. So the log
can have it as a call that the host refused by itself, on a live connection too. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataUserHelpers
open TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopDataSend

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}

theorem send_refused_unrecorded (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (count : Usize)
    (urgent : Bool) (data : Slice U8) {te : fictionet_interface_streams.tcp.TcpError} {why : CallError}
    {out : List U8} (is : tcpErrorMatches te why)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (run : inPlaceCall mem s now (.SendWritten nm count urgent, data) = ok ((.Refused te, out), s')) :
    TcpTopInvPlus mem laws config key cookieKey deviceMtu s'
      (l ++ [.hostRefused ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
        (.call (tcpNameId nm) (.send (tcpOcts data.val) urgent false)) why])
      (h ++ [.above (.call (.SendWritten nm count urgent, data)), .up (.answer (.Refused te, out))]) := by
  obtain ⟨cs, reads, rows, notBefore, due, records⟩ := H.witness_records
  have counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n :=
    rows.count_ok.imp fun _ => And.left
  obtain ⟨room, back, roomIs, rows₁, wrote, held, -⟩ :=
    TcpLayerTopDataSendRoom.send_room_write_spec mem laws s nm data fun row read =>
      (rows.slot_wf nm.row row (slotSome_of_row_some laws counted read)).send_ring
  obtain ⟨rel₁, inv₁, notBefore₁, due₁⟩ :=
    TcpLayerTopFrameSendHeld.tcpTopRel_of_rowsHeld held H.toRel reads rows notBefore due
  obtain ⟨now1, clock, value, later, -⟩ := TcpLayerStepClock.step_clock_spec mem { s with rows := rows₁ } now
  obtain ⟨ans, s2, sent, -, clk, gen, owed, start, len, key_, turn, rep, adv, mask, at_, ck, am, dev, cnt,
      other, none_, some_⟩ :=
    tcp_host_send_spec mem laws { s with rows := rows₁, clock := now1 } now1 nm (Slice.len data) urgent
      fun row read => (inv₁.slot_wf nm.row row (TcpLayerTopCloseStale.slot_of_row rel₁ read)).send_ring
  have host : Tcp.host_call mem { s with rows := rows₁ } now (.SendWritten nm (Slice.len data) urgent) = ok (ans, s2) := by
    simp only [TcpEffect.Tcp.host_call_eq, clock, bind_ok, uncurry_apply_pair]
    exact sent
  have made : inPlaceCall mem s now (.SendWritten nm count urgent, data) = ok ((ans, []), s2) := by
    rcases room with _ | ⟨a, b⟩ <;>
    · simp only [TcpLayerTopDataSendRoom.roomWritten] at wrote
      simp only [inPlaceCall, roomIs, bind_ok, uncurry_apply_pair, wrote, host]
  obtain ⟨answer, rfl⟩ := Library.ok_pair_inj (made.symm.trans run)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj answer
  -- Each row is as it was, or moved its clock.
  have each : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows₁ j ∨
      ∃ r x, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows₁ j = ok (some r) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j = ok (some { r with now := x }) ∧
        r.now.val ≤ x.val ∧ x.val ≤ now1.val := by
    intro j
    by_cases same : j = nm.row
    · subst same
      obtain ⟨o, -, read, -⟩ := laws.rows.1 rows₁ nm.row
      cases o with
      | none => exact .inl (congrArg (fun t => mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t.rows nm.row)
          (none_ read).2)
      | some r =>
        by_cases owned : TcpEffect.ownsName r nm.generation
        · obtain ⟨res, r', ran, read', taken, -⟩ := (some_ r read).2 owned
          have slot := TcpLayerTopCloseStale.slot_of_row rel₁ read
          obtain ⟨res0, r0, ran0, -, -, -, -, refused, -⟩ := user_send_written_spec
            mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws)
            { r with now := if now1 > r.now then now1 else r.now } (Slice.len data) urgent
            (inv₁.slot_wf nm.row r slot).send_ring
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran0.symm.trans ran)
          cases res0 with
          | Ok u => cases taken rfl
          | Err e =>
            have kept := (refused e rfl).1
            subst kept
            obtain ⟨low, high⟩ := row_clock_bounds
              (Nat.le_trans (rel₁.clock_inv.row_now_le nm.row r slot) later)
            exact .inr ⟨r, _, read, read', low, high⟩
        · exact .inl (((some_ r read).1 owned).2.trans read.symm)
    · exact .inl (other j same)
  have step : TcpLayerTopCloseFrame.Step mem { s with rows := rows₁ } s2 :=
    { key := key_, owed := owed, owed_len := len, owed_start := start, turn := turn, deferred_mask := mask,
      deferred_at := at_, reports_owed := rep, advice_owed := adv, generation := gen, cookies := ck,
      cookie_ack_mtu := am, device_mtu := dev, count := cnt
      clock_le := by rw [clk]; exact later
      back := fun j r' read' => by
        rcases each j with same | ⟨r, x, read, moved, low, high⟩
        · have read := same.symm.trans read'
          exact ⟨r', read, rfl, Nat.le_refl _, by
            rw [clk]
            exact Nat.le_trans (rel₁.clock_inv.row_now_le j r' (TcpLayerTopCloseStale.slot_of_row rel₁ read)) later⟩
        · obtain rfl := Option.some.inj (Library.ok_inj (moved.symm.trans read'))
          exact ⟨r, read, rfl, low, by rw [clk]; exact high⟩
      fwd := fun j r read => by
        rcases each j with same | ⟨r0, x, read0, moved, low, high⟩
        · exact ⟨r, same.trans read, rfl, Nat.le_refl _, by
            rw [clk]
            exact Nat.le_trans (rel₁.clock_inv.row_now_le j r (TcpLayerTopCloseStale.slot_of_row rel₁ read)) later⟩
        · obtain rfl := Option.some.inj (Library.ok_inj (read0.symm.trans read))
          exact ⟨_, moved, rfl, low, by rw [clk]; exact high⟩ }
  let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
  have kept := TcpLayerTopCloseLog.kept_refused config.receive_bytes key (t := r.clock l now)
    (.SendWritten nm count urgent, data) (.Refused te, []) (tcpNameId nm) (.send (tcpOcts data.val) urgent false) why
    (fun _ => rfl) (.inr ⟨_, why, is, rfl⟩) (Nat.le_max_right _ _) rel₁.kept
  have neutral := TcpLayerTopCloseLog.neutral_hostRefused (r.clock l now)
    (.call (tcpNameId nm) (.send (tcpOcts data.val) urgent false)) why
  have sameHost := TcpLayerTopCloseLog.toHostLog_neutral neutral l []
  have sameOwed := TcpLayerTopCloseLog.owedState_neutral neutral l []
  have sameReports := TcpLayerTopCloseLog.pendingReports_neutral neutral l []
  simp only [List.append_nil] at sameHost sameOwed sameReports
  have time : s2.clock.val = max s.clock.val (callTime now) := by rw [clk]; exact value
  obtain ⟨rel', reads', rows', notBefore', due'⟩ := TcpLayerTopCloseFrame.frame_with laws config rel₁.hostInv reads inv₁
    notBefore₁ due₁ step
    ⟨sameHost, sameOwed, sameReports, fun _ _ member => List.mem_append_left _ member, kept.allowed.2.2.2.1,
      by owed_resets_kept, fun _ => (·.append)⟩
    (by
      rw [TcpLayerTopCloseLog.latest_append, TcpLayerTopCloseLog.latest_single, time]
      have old : s.clock.val = r.latest l := H.clock_inv.clock_eq
      show _ = max (r.latest l) (max (callTime now) (r.latest l))
      omega)
    (by rw [time]; exact H.clock_inv.max_call_lt_far now) kept
  exact .of_step rel'
    ⟨cs, reads', rows', notBefore', due', fun recs => TcpLayerTopRowsInvPlusSteps.recordsInv_of_closeStep recs step⟩
    (TcpLayerTopFrameSendHeld.recordsInv_of_rowsHeld held records)

end TcpLayerTopDataSend
