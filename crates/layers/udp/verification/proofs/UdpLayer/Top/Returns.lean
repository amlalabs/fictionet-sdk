import UdpLayer.Effect.Deferred
import UdpLayer.Effect.Emit
import UdpLayer.Effect.Prepare
import UdpLayer.Effect.Unblocked
import UdpLayer.Top.PullWork

/-! # The calls of UDP return, from any table that reads back

What is queued, and for whom, does not matter (`TableReads`). `udp_pull_work` is this for `pull`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp Machines.Storage
open UdpEffect UdpLayerSim UdpLayerRfc UdpQueue UdpLayerNoHangs

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD} {n : Usize} {s : Udp X M P R AD}

local notation "UdpLayer" => Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal

theorem udp_wake_returns (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    ∃ w, (UdpLayer mem).wake s = ok w :=
  let ⟨w, run, _⟩ := wake_spec mem (rows_ok rows) count
  ⟨w, run⟩

/-- `unblocked` returns. It writes only how many datagrams wait for the layer below, and until when. -/
theorem udp_unblocked_returns (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) :
    ∃ next, (UdpLayer mem).unblocked s = ok next ∧
      next = { s with rows := next.rows, deferred_at := core.num.U64.MAX } ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.count next.rows = ok n ∧ ∀ i, i.val < n.val →
      (mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none →
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i = ok none) ∧
      ∀ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
        ∃ waiting, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i = ok (some { sock with waiting }) := by
  by_cases quiet : s.deferred_at = core.num.U64.MAX
  · exact ⟨s, unblocked_quiet mem quiet, by rw [← quiet], count, fun i _ => ⟨id, fun sock read => ⟨sock.waiting, read⟩⟩⟩
  · obtain ⟨after, run, each⟩ := clear_deferred_spec (rows_ok rows) count
    refine ⟨_, (unblocked_held mem quiet).trans run, rfl, each.count.trans count, fun i inside =>
      ⟨fun none_ => ?_, fun sock read => ?_⟩⟩
    · rcases each.row i inside with ⟨_, now⟩ | ⟨_, _, was, _⟩
      · exact now
      · cases Library.ok_inj (none_.symm.trans was)
    · obtain ⟨_, now, rfl⟩ := each.forward inside read
      exact ⟨_, now⟩

/-- `unblocked` returns, and the table still reads back. -/
theorem udp_unblocked_reads (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s) :
    ∃ next, (UdpLayer mem).unblocked s = ok next ∧ TableReads mem n next := by
  obtain ⟨next, run, is, count, each⟩ := udp_unblocked_returns rows table.count
  refine ⟨next, run, count, fun i sock inside read => ?_, by rw [is]; exact table.addresses, by rw [is]; exact table.bootstrap⟩
  obtain ⟨slot, _, access⟩ := (rows_ok rows).law.agree s.rows i
  cases slot with
  | none => cases Library.ok_inj (((each i inside).1 access.row).symm.trans read)
  | some old =>
    obtain ⟨_, now⟩ := (each i inside).2 old access.row
    obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans read))
    exact table.views i old inside access.row

/-- `failed_v6` returns, and the table still reads back. -/
theorem udp_failed_v6_reads
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s) (now : U64)
    (token : U128) : ∃ next, (UdpLayer mem).failed_v6 s now token = ok next ∧ TableReads mem n next := by
  have laws := rows_ok rows
  have metas : Lawful _ _ := .of_chain metas
  obtain ⟨after, run, each⟩ := failed_v6_marks mem metas laws table.count table.views now token
  have marked : TableReads mem n { s with rows := after } := by
    refine ⟨each.count.trans table.count, fun i sock inside read => ?_, table.addresses, table.bootstrap⟩
    obtain ⟨old, was, failed⟩ := each.back inside read
    obtain ⟨_, _, _, view⟩ := table.views i old inside was
    obtain ⟨_, _, call, _, view⟩ := fail_v6_view _ _ _ _ metas view token
    obtain rfl := Library.ok_inj (call.symm.trans failed.marked)
    exact ⟨_, _, _, view⟩
  obtain ⟨next, queued, drains, _⟩ := queue_failed_step laws metas (.of_chain payload) marked
  exact ⟨next, run.trans queued, drains.reads marked⟩

/-- The datagram a socket sends next can be read, and so can whether it may go. -/
theorem udp_first_returns (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s)
    {i : Usize} (inside : i.val < n.val) : ∃ first, Udp.first mem s i = ok first ∧
      ∀ m, first = some m → ∃ goes, Udp.queued_is_sendable mem s m = ok goes := by
  have goes : ∀ m, ∃ goes, Udp.queued_is_sendable mem s m = ok goes := by
    intro m
    obtain ⟨boot, mode, at_⟩ := table.bootstrap
    have source : unspecified_source mem m s.bootstrap = ok (unspecOf m.entry && acquiringOf boot) := by
      rw [← UdpLayerMemory.with_boot mem mode]
      exact unspecified_source_spec mem boot m s.bootstrap at_
    obtain ⟨b, ready, _⟩ := sendable_spec mem s m
    simp only [Udp.queued_is_sendable, source, Std.bind_ok, ready]
    split <;> exact ⟨_, rfl⟩
  obtain ⟨slot, _, read⟩ := (rows_ok rows).law.agree s.rows i
  cases slot with
  | none => exact ⟨none, (first_effect mem s i none).mpr (.noRow read.row), fun m _ => goes m⟩
  | some sock =>
    obtain ⟨es, met, pay, view⟩ := table.views i sock inside read.row
    exact ⟨_, (first_effect mem s i _).mpr (.socket read.row (UdpQueue.at_view _ _ _ _ view _)), fun m _ => goes m⟩

private theorem send_of_returns (source remote : fictionet_core.addresses.Address) (entry : Entry) (len : Usize)
    (initializing : Bool) : ∃ requested, send_of source remote entry len initializing = ok requested := by
  obtain ⟨payload, run⟩ : ∃ payload, fictionet_interface_datagrams.length len = ok payload := by
    unfold fictionet_interface_datagrams.length
    simp only [lift, bind_ok]
    split <;> exact ⟨_, rfl⟩
  unfold send_of
  cases entry <;> simp only [run, bind_ok] <;> exact ⟨_, rfl⟩

theorem udp_prepare_returns (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (table : TableReads mem n s) (now : U64) : ∃ o next, (UdpLayer mem).prepare s now = ok (o, next) := by
  suffices returns : ∃ o next, Prepares mem s now o next from
    let ⟨o, next, run⟩ := returns; ⟨o, next, prepare_of_prepares mem run⟩
  have laws := rows_ok rows
  cases free : s.send_error with
  | some why => exact ⟨_, _, .owed (by simp [free])⟩
  | none =>
    obtain ⟨s1, turn, next⟩ := next_turn_returns laws table now
    cases turn with
    | none => exact ⟨_, _, .idle free next⟩
    | some at_ =>
      have turned := table.turned laws next
      obtain ⟨m, unspecified, can, first, unspecified_, canGo, small⟩ :=
        next_judged laws turned.table (turned.next _ rfl)
      cases can with
      | false => exact ⟨_, _, .unfit free next first canGo⟩
      | true =>
        obtain ⟨len, total, _⟩ := Library.ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
          have := small rfl; simp only [Udp.maxLength] at this; simp only [HEADER]; scalar_tac))
        obtain ⟨source, from_⟩ : ∃ source,
            (if unspecified then ok m.local else resolved m.local s1.source4 s1.source6) = ok source := by
          cases unspecified with
          | true => exact ⟨_, rfl⟩
          | false => exact resolved_spec _ _ _
        obtain ⟨_, asked⟩ := send_of_returns source m.remote m.entry len unspecified
        exact ⟨_, _, .ready free next first canGo unspecified_ from_ total asked⟩

/-- With nothing queued to send, `prepare` offers nothing. -/
theorem udp_prepare_idle (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (idle : NoneQueued mem s.rows n)
    (awake : s.deferred_at = core.num.U64.MAX) (now : U64) :
    (UdpLayer mem).prepare s now = ok (none, { s with chosen := core.num.Usize.MAX }) := by
  refine prepare_of_prepares mem ?_
  by_cases free : s.send_error = none
  · obtain ⟨found, run, seen⟩ := next_sender_spec mem s n count fun i =>
      let ⟨slot, _, access⟩ := (rows_ok rows).law.agree s.rows i
      ⟨slot, access.row⟩
    cases found with
    | none => exact .idle free ⟨retry_at_current (.inl awake), run⟩
    | some i =>
      obtain ⟨inside, sock, read, more⟩ := seen
      rw [idle i sock inside read] at more
      exact (Nat.not_lt_zero _ more).elim
  · exact .owed free

/-- Every header `prepare` gives asks for no minimum length. -/
theorem udp_prepare_least {s' : Udp X M P R AD} {now : U64}
    {header : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    (run : (UdpLayer mem).prepare s now = ok (some header, s')) : header.least = 0#usize := by
  cases prepares_of_prepare mem run with
  | ready => rfl

/-- `emit` fills the buffer it was given. -/
theorem udp_emit_length {s' : Udp X M P R AD} {now : U64} {out out' : Slice U8}
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out = ok (s', out')) :
    out'.length = out.length :=
  let ⟨_, _, _, _, length⟩ := emit_run mem run; length

/-- `unsent` returns while the socket chosen holds the datagram it refuses. -/
theorem udp_unsent_returns
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s)
    (queued : QueuedAt mem s.rows n s.chosen) (now : U64) (why : fictionet_interface_datagrams.SendRefusal) :
    ∃ next, (UdpLayer mem).unsent s now why = ok next := by
  obtain ⟨_, refused, _⟩ := refuse_step (rows_ok rows) (.of_chain metas) (.of_chain payload)
    (table.chosen core.num.Usize.MAX) queued
  obtain ⟨_, turn, _⟩ := Library.ok_of_spec (Usize.add_spec (x := s.chosen) (y := 1#usize) (by
    have := queued.below; have := n.hBounds; scalar_tac))
  change ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now why = ok next
  unfold Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
  simp only [refused, turn, bind_ok]
  exact ⟨_, rfl⟩

theorem udp_deferred_returns (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok n) (now : U64) :
    ∃ next, (UdpLayer mem).deferred s now = ok next := by
  by_cases active : s.chosen < n ∧ now < core.num.U64.MAX
  · obtain ⟨_, _, access⟩ := (rows_ok rows).law.agree s.rows s.chosen
    obtain ⟨_, _, run⟩ := UdpEffect.deferred_active mem count active.1 active.2 access.row_mut
    exact ⟨_, run⟩
  · exact ⟨_, UdpEffect.deferred_idle mem count active⟩

/-- `waiting_for_v6` returns while the socket chosen holds the datagram that waits. -/
theorem udp_waits_v6_returns
    (metas : SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst) (table : TableReads mem n s)
    (queued : QueuedAt mem s.rows n s.chosen) (token : U128) :
    ∃ next, (UdpLayer mem).waiting_for_v6 s token = ok next :=
  let ⟨_, run, _⟩ := waiting_step (rows_ok rows) (.of_chain metas) table queued token
  ⟨_, run⟩

#print axioms udp_wake_returns
#print axioms udp_failed_v6_reads
#print axioms udp_prepare_returns
#print axioms udp_unsent_returns
#print axioms udp_deferred_returns
#print axioms udp_waits_v6_returns

end UdpLayerTop
