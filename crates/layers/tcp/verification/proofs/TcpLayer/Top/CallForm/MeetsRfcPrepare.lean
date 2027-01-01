import LayerDeferred
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Top.CallForm.ReplyLeaves

/-! # `prepare` of `tcp_meets_rfc_quiet_of_rows`

The `prepare` clause of `MeetsRfc` for the translated TCP layer over `topRel`. `prepare` logs a
clock tick. It offers the first reset that no unresolved address holds back: `emit` sends it
(`sendReply`), `unsent` drops it (`unsentReply`), and `deferred` puts it off, or drops it at the
clock's ceiling (`droppedReply`). It offers nothing while every reset waits, and the log is
finished once nothing is owed. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- The `prepare` clause of `MeetsRfc` for `tcp_meets_rfc_quiet_of_rows`, over `topRel`. -/
theorem tcp_meets_rfc_prepare {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hclock : s₀.clock.val < seq.FAR.val - 1)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (rowsOk : Rw → Prop)
    (keepRows : ∀ {before after},
      (∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row before j) →
        rowsOk before → rowsOk after) :
    let m := Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple mem
    let cap : Nat := (lw.view s₀.owed).length
    let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
        TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
        (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
      tcpReadingN
    let Rel := topRel mem lw cap n s₀ rfc rd rowsOk
    ∀ {s l h} (now : U64), Rel s l h → ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ rfc.At (rfc.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ TcpProtoSpec.maxIpPayload ∧ True ∧
        OnTime rfc l es (rfc.clock l now) (rfc.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧ out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            rfc.At (rfc.clock (l ++ es) now) es' ∧
            OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∧
        (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
          rfc.At (rfc.clock (l ++ es) now) es' ∧
          OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen rfc rd Rel s'' (l ++ es) es' h hd.requested now ∧
          rfc.At (rfc.clock (l ++ es) now) es' ∧
          OnTime rfc (l ++ es) es' (rfc.clock (l ++ es) now) (rfc.clock (l ++ es) now))) ∧
      (o = none → OnTime rfc l es (rfc.clock l now + 1) (rfc.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → rfc.clock l now < w.val →
            ¬ rfc.Due (l ++ es) (rfc.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            rfc.Recoverable (l ++ es) (rfc.latest (l ++ es)) → rfc.Finished (l ++ es))) := by
  intro m cap rfc rd Rel s l h now ⟨q, host⟩
  refine Machines.Calls.prepare_of_plain (r := rfc) (allowLowerWait := false)
    (sizedDown := fun _ _ => True) (fun _ h => h)
    (fun _ _ _ _ ⟨q, host⟩ => ⟨q, { host with kept := host.kept.deferred (fun _ => rfl) }⟩) ?_
  obtain ⟨offer, s', run, ready, offers⟩ :=
    prepare_closed hRows' host.rows host.queue host.putOff now
  have ticked : ClosedHost mem lw cap n s₀ rfc rd rowsOk q s'
      (l ++ [.clockTick (rfc.clock l now)]) h := by
    rw [← List.append_nil h]
    exact host.step .tick rfl ⟨rfl, rfl, rfl⟩ .nil ready.rows (keepRows ready.reads host.rowsHold)
      (ready.reports.trans host.reports) ready.putOff
      (host.queue.frame ready.owed ready.start ready.len) ready.clock
  refine ⟨offer, s', _, run, ⟨q, ticked⟩, OwnEvent.tick.at_, ?_, ?_⟩
  · rintro _ rfl
    cases offers with
    | @reply o requested chosen prepared reset request settled =>
      have ring := ticked.queue.ring
      obtain ⟨a, diffserv, seg, octets, same, oldest⟩ := ticked.queue.chosen chosen
      obtain ⟨_, requested', source, destination, protocol, tos, length_⟩ := send_of_owed_facts o
      obtain rfl := Library.ok_inj (request.symm.trans requested')
      have short : (owedLen o).val ≤ TcpProtoSpec.maxIpPayload := by
        cases stamped : o.ts_present <;>
          simp [owedLen, stamped, fictionet_proto_tcp.segment.FIXED_LEN_eq, TcpProtoSpec.maxIpPayload]
      refine ⟨short, trivial, fun _ => ticked.recoverable _, fun out room => ?_, fun why => ?_, ?_⟩
      · obtain ⟨s'', out', emit, gone, size, written⟩ :=
          emit_closed ring chosen prepared reset settled room
        have sent := ticked.replyLeft (now := now)
          (xs := [.down (.unit requested out'.val)]) chosen.below gone
          (.sent a diffserv seg octets) (by simp [TcpProtoSpec.HostCalls.owedStep, oldest])
          ⟨rfl, rfl, rfl⟩
          (.cons ⟨source.trans same.destination.symm, destination.trans same.source.symm, protocol,
            tos ▸ same.tos, length_.trans size.symm, written.trans same.encoded.symm⟩ .nil)
        exact ⟨s'', out', _, emit, size, sent, (OwnEvent.sent a diffserv seg octets).at_,
          fun _ => sent.elim fun _ host => host.recoverable _⟩
      · obtain ⟨s'', unsent, gone⟩ := unsent_closed ring chosen prepared settled why
        have dropped := ticked.replyLeft (now := now)
          (xs := [.down (.request requested), .unsent why])
          chosen.below gone (.unsent a diffserv seg octets (ipRefusalN why))
          (by simp [TcpProtoSpec.HostCalls.owedStep, oldest]) ⟨rfl, rfl, rfl⟩
          (.cons ⟨source.trans same.destination.symm, destination.trans same.source.symm, protocol,
            tos ▸ same.tos, by rw [length_, same.encoded, owedBytes_len]⟩ .nil)
        exact ⟨s'', _, unsent, dropped, (OwnEvent.unsent a diffserv seg octets _).at_,
          fun _ => dropped.elim fun _ host => host.recoverable _⟩
      · obtain ⟨s'', e, deferred, own, waits⟩ := ticked.deferred (now := now) hclock chosen prepared
          settled fun waits => (ready.fresh waits).1
        exact ⟨s'', [e], deferred, waits, own.at_,
          fun _ => waits.elim fun _ host => host.recoverable _⟩
  · rintro rfl
    cases offers with
    | waits all =>
      refine ⟨fun _ => ticked.recoverable _, fun _ => ⟨fun _ _ _ due => due, fun w wake far _ => ?_⟩⟩
      have length_ := ticked.queue.q_len
      rcases Nat.eq_zero_or_pos s'.owed_len.val with none_ | some_
      · obtain rfl := List.eq_nil_of_length_eq_zero (length_.trans none_)
        exact ticked.finished
      · obtain ⟨waits, _, run, at_⟩ :=
          wake_closed_waiting lw hRows' ticked.rows ready.putOff some_ all
        obtain rfl := Library.ok_inj (run.symm.trans wake)
        have := at_ (ready.fresh waits).1
        have := seq.FAR_val
        have := seq.FAR_val_max
        omega

end TcpLayerTop
