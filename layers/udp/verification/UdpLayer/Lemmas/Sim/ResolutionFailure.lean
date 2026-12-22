import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.ResolutionWaiting
import UdpLayer.Lemmas.Sim.Prepare

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open Machines.Calls UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Changes to the wait field leave the existing UDP simulation intact. -/
private theorem wait_rows_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {after : R}
    (wait : Usize → Socket M P → WaitV6)
    (law : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok n)
    (read : ∀ i, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        (do
          let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
          ok (row.map (fun sock => { sock with wait_v6 := wait i sock })))) :
    Sim mem c { s with rows := after } q ups n := by
  have forwards : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        ok (some ({ sock with wait_v6 := wait i sock })) := by
    intro i sock at_ old
    rw [read i at_, old, Std.bind_ok, Option.map_some]
  have back : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some sock) →
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
        sock = { old with wait_v6 := wait i old } := by
    intro i sock at_ marked
    obtain ⟨slot, _, access⟩ := law.agree s.rows i
    rw [read i at_, access.row, Std.bind_ok] at marked
    cases slot with
    | none => simp only [Option.map_none] at marked; cases Library.ok_inj marked
    | some old => exact ⟨old, access.row, (Option.some.inj (Library.ok_inj marked)).symm⟩
  have empty : ∀ i, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok none →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok none := by
    intro i within marked
    obtain ⟨slot, _, access⟩ := law.agree s.rows i
    rw [read i within, access.row, Std.bind_ok] at marked
    cases slot with
    | none => exact access.row
    | some sock => simp only [Option.map_some] at marked; cases Library.ok_inj marked
  refine { sim with count, slots := ?_, ports := ?_, apart := ?_, rows := ?_, boot := ?_ }
  · rw [← sim.slots]
    classical
    unfold Udp.Host.udpSlotCount
    have current : ∃ size, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok size :=
      ⟨n, count⟩
    have original : ∃ size, mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok size :=
      ⟨n, sim.count⟩
    rw [dite_eq_left current, dite_eq_left original]
    have currentSize := Library.ok_inj ((Classical.choose_spec current).symm.trans count)
    have originalSize := Library.ok_inj ((Classical.choose_spec original).symm.trans sim.count)
    rw [currentSize, originalSize]
    dsimp only
    apply congrArg List.length
    apply List.filter_congr
    intro i inRange
    have within := List.mem_range.mp inRange
    rw [decide_eq_decide]
    constructor
    · rintro ⟨valid, sock, row⟩
      obtain ⟨old, oldRow, _⟩ := back (UScalar.ofNatCore i valid) sock (by simpa using within) row
      exact ⟨valid, old, oldRow⟩
    · rintro ⟨valid, sock, row⟩
      exact ⟨valid, _, forwards (UScalar.ofNatCore i valid) sock (by simpa using within) row⟩
  · intro p
    rw [sim.ports]
    constructor
    · rintro ⟨i, sock, bound, rfl⟩
      exact ⟨i, { sock with wait_v6 := wait i sock },
        ⟨bound.lt, forwards i sock bound.lt bound.row, bound.bound⟩, rfl⟩
    · rintro ⟨i, sock, bound, rfl⟩
      obtain ⟨old, row, rfl⟩ := back i sock bound.lt bound.row
      exact ⟨i, old, ⟨bound.lt, row, bound.bound⟩, rfl⟩
  · intro i j si sj hi hj ri rj bi bj different
    obtain ⟨oldI, rowI, rfl⟩ := back i si hi ri
    obtain ⟨oldJ, rowJ, rfl⟩ := back j sj hj rj
    exact sim.apart i j oldI oldJ hi hj rowI rowJ bi bj different
  · obtain ⟨g, socket, missing, perm⟩ := sim.rows
    refine ⟨g, ?_, fun i within row => missing i within (empty i within row), perm⟩
    intro i sock within row
    obtain ⟨old, oldRow, rfl⟩ := back i sock within row
    have kept := socket i old within oldRow
    exact ⟨kept.handle, RxQueue.socket kept.rx rfl rfl rfl rfl, kept.tx⟩
  · refine { sim.boot with ports := ?_, acquiring := ?_ }
    · intro p
      rw [sim.boot.ports]
      constructor
      · rintro ⟨i, sock, boot, rfl⟩
        exact ⟨i, { sock with wait_v6 := wait i sock },
          ⟨boot.lt, forwards i sock boot.lt boot.row, boot.bound, boot.acquiring, boot.boot⟩, rfl⟩
      · rintro ⟨i, sock, boot, rfl⟩
        obtain ⟨old, row, rfl⟩ := back i sock boot.lt boot.row
        exact ⟨i, old, ⟨boot.lt, row, boot.bound, boot.acquiring, boot.boot⟩, rfl⟩
    · intro i sock within row permission
      obtain ⟨old, oldRow, rfl⟩ := back i sock within row
      have boot := sim.boot.acquiring i old within oldRow permission
      exact ⟨boot.port_ne, boot.address, boot.remote⟩

/-- A resolution notice does not change the existing UDP simulation when
it marks waiters. Refilling the report slot is a separate effect. -/
theorem mark_failed_rows_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {after : R} {hop : U64}
    (law : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok n)
    (read : ∀ i, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        (do
          let row ← mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
          ok (row.map (markResolutionFailed hop)))) :
    Sim mem c { s with rows := after } q ups n :=
  wait_rows_sim mem (fun _ sock => (markResolutionFailed hop sock).wait_v6) law sim count read

/-- Recording the resolution returns and keeps the existing UDP simulation.
The joined trace can use the row read to record which datagram waited. -/
theorem waiting_for_v6_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (token : U64) :
    ∃ next, Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6 mem s token =
      ok next ∧ Sim mem c next q ups n := by
  obtain ⟨next, run, ⟨unchanged, _⟩ | ⟨sock, access, fields, count, read⟩⟩ :=
    waiting_for_v6_effect mem rows s token
  · exact ⟨next, run, by rw [unchanged]; exact sim⟩
  · refine ⟨next, run, ?_⟩
    let wait (i : Usize) (socket : Socket M P) : WaitV6 :=
      if i = s.chosen then
        if socket.tx.len = 0#usize then socket.wait_v6 else .Resolving token
      else socket.wait_v6
    have h := wait_rows_sim mem wait rows.law sim (count.trans sim.count)
    rw [fields]
    apply h
    intro i _
    rw [read]
    by_cases chosen : i = s.chosen
    · subst i
      rw [ite_eq_left rfl, access, Std.bind_ok]
      simp only [Option.map_some, wait, ite_eq_left rfl]
      split <;> rfl
    · rw [ite_eq_right chosen]
      obtain ⟨slot, _, row⟩ := rows.law.agree s.rows i
      rw [row.row, Std.bind_ok]
      cases slot <;> simp [wait, chosen]

/-- The report scan returns on simulated UDP state. The selected socket's
queue view discharges its pop, and the row count bounds the scan. -/
theorem queue_failed_resolution_returns {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n) :
    ∃ s', Udp.queue_failed_v6 mem s = ok s' := by
  have refuse : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      sock.tx.len ≠ 0#usize → ∃ dropped, Udp.refuse mem s i = ok dropped := by
    intro i sock within read nonempty
    obtain ⟨g, socket, _, _⟩ := sim.rows
    obtain ⟨entries, met, pay, tx⟩ := (socket i sock within read).tx
    cases entries with
    | nil =>
      have empty : sock.tx.len = 0#usize := by
        apply UScalar.eq_of_val_eq
        simpa using tx.view.len
      exact False.elim (nonempty empty)
    | cons head rest =>
      obtain ⟨row, back, access⟩ := rows.law.agree s.rows i
      have rowEq := Library.ok_inj (access.row.symm.trans read)
      subst row
      obtain ⟨queue, popped, _⟩ := pop_view
        mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst tx.view
      exact ⟨_, refuse_spec mem s i sock back access.row_mut queue popped⟩
  have scan : ∀ (left : Nat) (i : Usize), n.val - i.val = left →
      ∃ result, Udp.queue_failed_v6_loop mem s.rows s.turn s.chosen s.source4 s.source6 s.addresses
        s.size4_max s.size6_max s.send_error s.send_error_at s.ephemeral_key s.ephemeral_binds
        s.deferred_at s.bootstrap s.too_big n i = ok result := by
    intro left
    induction left with
    | zero =>
      intro i done
      have outside : ¬ i < n := by scalar_tac
      rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_right outside]
      exact ⟨_, rfl⟩
    | succ left ih =>
      intro i more
      have inside : i < n := by scalar_tac
      obtain ⟨next, advance, value⟩ := Library.ok_of_spec
        (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      obtain ⟨result, tail⟩ := ih next (by scalar_tac)
      obtain ⟨row, _, access⟩ := rows.law.agree s.rows i
      rw [Udp.queue_failed_v6_loop.eq_1, ite_eq_left inside, access.row, Std.bind_ok]
      cases row with
      | none => exact ⟨result, by simpa only [advance, Std.bind_ok] using tail⟩
      | some sock =>
        cases wait : sock.wait_v6 with
        | None | Resolving _ =>
          exact ⟨result, by simpa only [wait, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, advance] using tail⟩
        | Failed =>
          by_cases empty : sock.tx.len = 0#usize
          · exact ⟨result, by
              simpa only [wait, Std.bind_ok, ↓reduceIte, empty, bne_self_eq_false,
                Bool.false_eq_true, advance] using tail⟩
          · obtain ⟨dropped, droppedRun⟩ := refuse i sock inside access.row empty
            have found : (sock.tx.len != 0#usize) = true := bne_iff_ne.mpr empty
            simp only [wait, Std.bind_ok, ↓reduceIte, found, droppedRun]
            exact ⟨_, rfl⟩
  unfold Udp.queue_failed_v6
  dsimp only
  split
  · exact ⟨s, rfl⟩
  · obtain ⟨result, run⟩ := scan n.val 0#usize (by simp)
    rw [sim.count, Std.bind_ok, run, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- With a report waiting in the slot, `queue_failed_v6` changes nothing. -/
theorem queue_failed_v6_full {s : Udp X M P R AD}
    {reason : fictionet_interface_datagrams.SendRefusal} (slot : s.send_error = some reason) :
    Udp.queue_failed_v6 mem s = ok s := by
  unfold Udp.queue_failed_v6
  simp [slot, core.option.Option.is_some]

/-- Read the callback's effect on the simulation. Marking waiters is silent.
A refill removes one waiting send and records the corresponding error. -/
theorem failed_resolution_sim {c : Cfg} {s s' : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {now hop : U64}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem s now hop = ok s') :
    Sim mem c s' q ups n ∨ ∃ popped : TxPop,
      q.sending = popped.pre ++ ⟨popped.req, popped.rep, popped.ended⟩ :: popped.post ∧
      Sim mem c s'
        { q with host := { q.host with sent := q.host.sent + 1 }
                 sending := popped.pre ++ popped.post
                 errors := [.addressUnreachable6] } ups n ∧
      ∃ i sock, s'.send_error_at = i ∧ i.val < n.val ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
        (sock.wait_v6 = .Failed ∨ sock.wait_v6 = .Resolving hop) ∧ sock.tx.len ≠ 0#usize := by
  obtain ⟨after, read, count, effect⟩ := failed_resolution_effect mem rows s now hop n sim.count
  have marked := mark_failed_rows_sim mem rows.law sim count read
  rw [effect] at run
  rcases queue_failed_resolution_sim mem rows marked run with unchanged | popped
  · exact Or.inl (by rw [unchanged]; exact marked)
  · obtain ⟨popped, sending, next, i, sock, reportAt, within, slot, failed, nonempty⟩ := popped
    change mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some sock) at slot
    obtain ⟨before, _, access⟩ := rows.law.agree s.rows i
    rw [read i within, access.row, Std.bind_ok] at slot
    cases before with
    | none => cases Library.ok_inj slot
    | some old =>
      obtain rfl := (Option.some.inj (Library.ok_inj slot)).symm
      exact Or.inr ⟨popped, sending, next, i, old, reportAt, within, access.row,
        markResolutionFailed_eq_failed.mp failed, nonempty⟩

/-- The native resolution callback returns on the UDP simulation. -/
theorem failed_resolution_returns {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (now hop : U64)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n) :
    ∃ s', Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem s now hop = ok s' := by
  obtain ⟨after, read, count, effect⟩ := failed_resolution_effect mem rows s now hop n sim.count
  rw [effect]
  exact queue_failed_resolution_returns mem rows (mark_failed_rows_sim mem rows.law sim count read)

/-- Delivering the occupied report slot advances the RFC report counter and
keeps the socket queues. This is the state from which a refill runs. -/
theorem deliver_pending_ip_refusal_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    {reason : Nr}
    (sim : Sim mem c s q ups n)
    (pending : s.send_error = some reason) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    let cleared : Udp.Host.Run :=
      { q with host := { q.host with sent := q.host.sent - 1 }, errors := [] }
    Udp.Host.RunStep (Message := Msg) q (.deliverError (ipSendRefusalOf reason)) cleared ∧
    Sim mem c { s with send_error := none } cleared (ups ++ [.record report]) n ∧
    s.send_error_at ≠ UNFIT := by
  intro report cleared
  have errors : q.errors = [ipSendRefusalOf reason] := by rw [sim.errs, pending]
  have sent : 0 < q.host.sent := by
    have bound := sim.sentBound
    rw [errors, List.length_singleton] at bound
    omega
  have ipReport : s.send_error_at ≠ UNFIT := by
    rcases sim.config.send_error with empty | named
    · rw [pending] at empty; cases empty
    · exact named
  have delivered : Udp.Host.RunStep (Message := Msg) q
      (.deliverError (ipSendRefusalOf reason)) cleared :=
    Udp.Host.runStep_deliverError_iff.mpr
      { held := ⟨[], [], errors, rfl⟩, step := ⟨sent, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl }
  have after : Sim mem c { s with send_error := none } cleared (ups ++ [.record report]) n := by
    obtain ⟨queues, someRow, emptyRow, perm⟩ := sim.rows
    refine sim_frame sim [.sendError] [.sent, .errors, .handles] (by sim_same) (by sim_kept) ?_
    sim_rest
    case config => exact { sim.config with send_error := Or.inl rfl }
    case sentBound => exact Nat.zero_le _
    case rows =>
      refine ⟨queues, ?_, ?_, perm⟩
      · intro i sock within row
        exact row_congr (someRow i sock within row) rfl (by rw [handlePort_append])
      · intro i within row
        rw [handlePort_append]
        exact emptyRow i within row
    case far =>
      intro i outside
      rw [handlePort_append]
      exact sim.far i outside
  exact ⟨delivered, after, ipReport⟩

/-- A pending IP report is returned before any refill. A refill is reflected in
the updated send queue, and the pull reduces the pending-send and report rank. -/
theorem pull_pending_ip_refusal_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (now : U64)
    {reason : Nr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (pending : s.send_error = some reason) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    let cleared : Udp.Host.Run :=
      { q with host := { q.host with sent := q.host.sent - 1 }, errors := [] }
    Udp.Host.RunStep (Message := Msg) q (.deliverError (ipSendRefusalOf reason)) cleared ∧
    ∃ s' next,
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now = ok (.Up report, s') ∧
      Sim mem c s' next (ups ++ [.record report]) n ∧
      (next = cleared ∨ ∃ popped : TxPop,
        cleared.sending = popped.pre ++ ⟨popped.req, popped.rep, popped.ended⟩ :: popped.post ∧
        (∃ i sock, s'.send_error_at = i ∧ i.val < n.val ∧
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
          sock.wait_v6 = .Failed ∧ sock.tx.len ≠ 0#usize) ∧
        next = { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                              sending := popped.pre ++ popped.post
                              errors := [.addressUnreachable6] }) ∧
      2 * next.sending.length + next.errors.length < 2 * q.sending.length + q.errors.length := by
  intro report cleared
  obtain ⟨delivered, after, ipReport⟩ := deliver_pending_ip_refusal_sim mem sim pending
  have errors : q.errors = [ipSendRefusalOf reason] := by rw [sim.errs, pending]
  obtain ⟨s', refill⟩ := queue_failed_resolution_returns mem rows after
  have run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (.Up report, s') := by
    rw [pull_ip_refusal_effect mem s now pending ipReport, refill, Std.bind_ok]
  refine ⟨delivered, s', ?_⟩
  rcases queue_failed_resolution_sim mem rows after refill with unchanged | ⟨popped, split, next, failed⟩
  · exact ⟨cleared, run, by rw [unchanged]; exact after, Or.inl rfl, by simp [cleared, errors]⟩
  · refine ⟨_, run, next, Or.inr ⟨popped, split, failed, rfl⟩, ?_⟩
    have sending : q.sending = popped.pre ++ ⟨popped.req, popped.rep, popped.ended⟩ :: popped.post := split
    rw [sending, errors]
    simp only [List.length_append, List.length_cons]
    omega

end UdpLayerSim
