import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Effect.Tcp.ResolutionFailure
import TcpLayer.Top.CallForm.ReplyLeaves

/-! With all rows closed, an offered TCP reply is an owed reset. The
resolution callback before deferral leaves the reset and its state alone. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTop

open scoped TcpLayerTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- A wait receipt and a deferral that the reading drops leave the log as it is. -/
private theorem kept_waiting {E B U W D Bl Ab Rq Ur Rd Rf Q A N : Type} {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)} {l h} {token now : Nat}
    (waiting : rd.waiting token = none) (deferred : rd.deferred now = none) (kept : Kept r rd l h) :
    Kept r rd l (h ++ [.waiting token, .deferred now]) where
  allowed := kept.allowed
  below := by simpa [tookBelow_append, tookBelow, waiting, deferred] using kept.below
  above := by simpa [tookAbove_append, tookAbove] using kept.above
  up := by simpa using kept.up
  down := by simpa using kept.down

/-- The pair's selected reset carries a wait receipt but has no connection
row to mark. Its own ordinary deferral supplies the relation at the current
history, regardless of the history at the earlier prepare. -/
theorem closed_waiting_from_ready {Secret : Type}
    (cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (rows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial start offered deferred : Tcp M Bf Rn Rw Ow}
    {rowsOk : Rw → Prop} {h₀ h} {now : U64} {hd : fictionet_core.layer.Header Rd}
    (initialClock : initial.clock.val < seq.FAR.val - 1) (token : U128) :
    let r := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let Rel := topRel mem lw cap n initial r tcpReadingN rowsOk
    (∃ log, Rel start log h₀) →
    (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare start now = ok (some hd, offered) →
    (∃ log, Rel offered log h) →
    (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred offered now = ok deferred →
    ∃ marked next,
      (TcpLayerTopInv.tcpTakes mem).LayerInst.waiting_for_v6 offered token = ok marked ∧
      (TcpLayerTopInv.tcpTakes mem).LayerInst.deferred marked now = ok next ∧
      ∃ log, Rel next log (h ++ [.waiting token.val, .deferred (callTime now)]) := by
  rintro r Rel ⟨_, _, before⟩ prepare ⟨_, _, ready⟩ deferredCall
  obtain ⟨_, _, run, after, offers⟩ := prepare_closed rows before.rows before.queue before.putOff now
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans run)
  cases offers with
  | reply chosen reset _ _ settled =>
    obtain ⟨_, _, run, -, q, host⟩ := ready.deferred initialClock chosen reset settled
      fun waits => (after.fresh waits).1
    obtain rfl := Library.ok_inj (deferredCall.symm.trans run)
    refine ⟨offered, deferred, ?_, deferredCall, _, q, { host with kept := kept_waiting rfl rfl host.kept }⟩
    show Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
      mem offered token = ok offered
    unfold Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.waiting_for_v6
    rw [reset]

/-- A delivered nonzero token cannot mark a closed, untagged row. The
quiet relation and the empty waiter markers survive the callback. -/
theorem closed_failed
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst}
    {n : Usize} {cap : Nat} {initial : Tcp M Bf Rn Rw Ow}
    {r : Rfc (TcpProtoSpec.HostCalls.CallsEv Msg) (TcpProtoSpec.HostCalls.CallsBelow Msg)
      TcpProtoSpec.HostForm.Up TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down}
    {rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
      TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
      (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf)}
    (readFailed : ∀ token, rd.failed token = none)
    {s : Tcp M Bf Rn Rw Ow} {l h} (now : U64) (token : U128) (nonzero : token ≠ 0#u128)
    (related : topRel mem lw cap n initial r rd (RowsUntagged mem) s l h)
:
    ∃ next, Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.failed_v6 mem s now token =
      ok next ∧ topRel mem lw cap n initial r rd (RowsUntagged mem) next l (h ++ [.failed token.val]) := by
  obtain ⟨q, host⟩ := related
  obtain ⟨next, run, frame, count, read⟩ := TcpEffect.failed_v6_no_waiter mem rows s now token host.rows.1
    (fun i row present matched => nonzero (matched.symm.trans (host.rowsHold i row present).1))
  exact ⟨next, run, q, { host with
    rows := ⟨count, fun i row inside present =>
      host.rows.2 i row inside ((read i).symm.trans present)⟩
    reports := by rw [frame]; exact host.reports
    putOff := by rw [frame]; exact host.putOff
    queue := host.queue.frame (by rw [frame]) (by rw [frame]) (by rw [frame])
    clock := by rw [frame]; exact host.clock
    rowsHold := host.rowsHold.of_reads read
    kept :=
      { allowed := host.kept.allowed
        below := by simpa [tookBelow_append, tookBelow, readFailed] using host.kept.below
        above := by simpa [tookAbove_append, tookAbove] using host.kept.above
        up := by simpa using host.kept.up
        down := by simpa using host.kept.down } }⟩

/-- The quiet producer exposes the failure callback on the same
relation as its ordinary layer calls. -/
theorem tcp_meets_rfc_quiet_resolving {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hOwed : lawfulOwedN mem)
    (hRows : rowsOkN mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hlen : s₀.owed_len = 0#usize)
    (hcap : ∀ places, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s₀.owed = ok places →
      s₀.owed_start.val < places.length ∧ places.length + places.length ≤ Usize.max)
    (hrep : s₀.reports_owed = false)
    (hdef : s₀.deferred_mask = 0#u8)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (hn : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s₀.rows = ok n)
    (hclosed : ∀ i row, i.val < n.val →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows i = ok (some row) →
      row.incarnation.state = .Closed ∧ row.owes = false ∧ row.incarnation.timers.wake = seq.FAR ∧
        row.reset = .None)
    (initialWaiters : RowsUntagged mem s₀.rows) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple
          mem)
        (Api.none (Tcp M Bf Rn Rw Ow))
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage cfgOf secret tolPpm cfg)
        tcpReadingN
        TcpProtoSpec.maxIpPayload
        tcpBackN
        (fun _ _ => False)
        Rel ∧
      (∀ s l h, Rel s l h → Rel { s with too_big := none } l h) ∧
      ∀ {s l h} (now : U64) (token : U128), token ≠ 0#u128 → Rel s l h →
        ∃ next, (TcpLayerTopInv.tcpTakes mem).LayerInst.failed_v6 s now token = ok next ∧
          Rel next l (h ++ [.failed token.val]) := by
  obtain ⟨Rel, starts, meets, learns, _, rfl⟩ :=
    tcp_meets_rfc_quiet_of_rows mem cfgOf secret tolPpm cfg s₀ n hOwed hRows hlen hcap
      hrep hdef hclock hn hclosed (RowsUntagged mem) initialWaiters RowsUntagged.of_reads
  exact ⟨_, starts, meets, learns, fun now token nonzero related =>
    closed_failed hRows (fun _ => rfl) now token nonzero related⟩

#print axioms closed_waiting_from_ready
#print axioms closed_failed
#print axioms tcp_meets_rfc_quiet_resolving

end TcpLayerTop
