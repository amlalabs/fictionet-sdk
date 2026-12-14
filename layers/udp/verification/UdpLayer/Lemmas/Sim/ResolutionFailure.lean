import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Lemmas.Sim.Prepare

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc
open Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Marking the waiters preserves the UDP relation up to the subsequent
refill of the report slot. -/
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
    Sim mem c { s with rows := after } q ups n := by
  have forwards : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i =
        ok (some (markResolutionFailed hop sock)) := by
    intro i sock at_ old
    rw [read i at_, old, Std.bind_ok, Option.map_some]
  have back : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row after i = ok (some sock) →
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
        sock = markResolutionFailed hop old := by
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
      exact ⟨i, markResolutionFailed hop sock,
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
        exact ⟨i, markResolutionFailed hop sock,
          ⟨boot.lt, forwards i sock boot.lt boot.row, boot.bound, boot.acquiring, boot.boot⟩, rfl⟩
      · rintro ⟨i, sock, boot, rfl⟩
        obtain ⟨old, row, rfl⟩ := back i sock boot.lt boot.row
        exact ⟨i, old, ⟨boot.lt, row, boot.bound, boot.acquiring, boot.boot⟩, rfl⟩
    · intro i sock within row permission
      obtain ⟨old, oldRow, rfl⟩ := back i sock within row
      have boot := sim.boot.acquiring i old within oldRow permission
      exact ⟨boot.port_ne, boot.address, boot.remote⟩

/-- Read the callback's effect on the simulation. Marking waiters is silent.
A refill removes one waiting send and records the corresponding error. -/
theorem failed_resolution_sim {c : Cfg} {s s' : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {now hop : U64}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      mem s now hop = ok s') :
    Sim mem c s' q ups n ∨ ∃ popped : TxPop,
      q.sending = popped.pre ++ (popped.req, popped.rep) :: popped.post ∧
      Sim mem c s'
        { q with host := { q.host with sent := q.host.sent + 1 }
                 sending := popped.pre ++ popped.post
                 errors := [.addressUnreachable6] } ups n := by
  obtain ⟨after, read, count, effect⟩ := failed_resolution_effect mem rows s now hop n sim.count
  have marked := mark_failed_rows_sim mem rows.law sim count read
  rw [effect] at run
  rcases queue_failed_resolution_sim mem rows marked run with unchanged | popped
  · exact Or.inl (by rw [unchanged]; exact marked)
  · exact Or.inr popped

/-- A pending IP report is returned before any refill. A refill is reflected in
the updated send queue, and the pull reduces the pending-send and report rank. -/
theorem pull_pending_ip_refusal_sim {c : Cfg} {s s' : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {now : U64} {p : fictionet_core.layer.Pulled Ab}
    {reason : Nr}
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (sim : Sim mem c s q ups n)
    (pending : s.send_error = some reason)
    (run : (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
      mem).pull s now = ok (p, s')) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    let cleared : Udp.Host.Run :=
      { q with host := { q.host with sent := q.host.sent - 1 }, errors := [] }
    p = .Up report ∧
    Udp.Host.RunStep (Message := Msg) q (.deliverError (ipSendRefusalOf reason)) cleared ∧
    ∃ next, Sim mem c s' next (ups ++ [.record report]) n ∧
      (next = cleared ∨ ∃ popped : TxPop,
        cleared.sending = popped.pre ++ (popped.req, popped.rep) :: popped.post ∧
        next = { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                              sending := popped.pre ++ popped.post
                              errors := [.addressUnreachable6] }) ∧
      2 * next.sending.length + next.errors.length < 2 * q.sending.length + q.errors.length := by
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
  rw [pull_ip_refusal_effect mem s now pending ipReport] at run
  obtain ⟨nextLayer, refill, result⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj result)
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
  refine ⟨rfl, delivered, ?_⟩
  rcases queue_failed_resolution_sim mem rows after refill with unchanged | ⟨popped, split, next⟩
  · exact ⟨cleared, by rw [unchanged]; exact after, Or.inl rfl, by simp [cleared, errors]⟩
  · refine ⟨_, next, Or.inr ⟨popped, split, rfl⟩, ?_⟩
    have sending : q.sending = popped.pre ++ (popped.req, popped.rep) :: popped.post := split
    rw [sending, errors]
    simp only [List.length_append, List.length_cons]
    omega

end UdpLayerSim
