import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Top.CallForm.ReplyLeaves
import TcpLayer.Top.Calls.Pull

/-! # `progress` of `tcp_meets_rfc_quiet_of_rows`

The `progress` clause of `MeetsRfc` for the translated TCP layer over `topRel`, with
rank `0` and burst `owed_len`: `pull` takes nothing, a quiet `prepare` leaves no finite
wake unless every reset waits (then the wake is `FAR - 1` and there one is
offered), and `emit` and `unsent` each take one reply off the queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

/-- A reply that left makes the queue shorter. -/
private theorem ReplyLeft.fewer {mem : memory.Memory M Bf Rn Rw Ow}
    {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s s' : Tcp M Bf Rn Rw Ow}
    (gone : ReplyLeft lw s s') : s'.owed_len.val < s.owed_len.val := by
  obtain ⟨_, _, _, taken, rfl⟩ := gone
  have := taken.fewer
  dsimp only
  omega

/-- The `progress` clause of `MeetsRfc` for `tcp_meets_rfc_quiet_of_rows`, over `topRel`. -/
theorem tcp_meets_rfc_progress {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.HostForm.NamedConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) (rowsOk : Rw → Prop := fun _ => True) :
    let m := Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple mem
    let cap : Nat := (lw.view s₀.owed).length
    let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
        TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
        (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
      tcpReadingN
    let Rel := topRel mem lw cap n s₀ rfc rd rowsOk
    ∃ (rank burst : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → rfc.clock l now < U64.max / 2 →
        rfc.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  intro m cap rfc rd Rel
  refine ⟨fun _ => 0, fun s => s.owed_len.val, ?_, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    ?_, ?_, ?_⟩
  · intro s l h now s' ⟨_, host⟩ pull
    cases (Library.ok_pair_inj ((TcpTop.pull_nothing mem (now := now) host.reports).symm.trans pull)).1
  · intro s l h now s' s'' w ⟨q, host⟩ prepare _ wake far early
    obtain ⟨_, _, run, ready, offers⟩ :=
      prepare_closed hRows' host.rows host.queue host.putOff now
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans run)
    cases offers with
    | waits all =>
      rcases Nat.eq_zero_or_pos s'.owed_len.val with none_ | some_
      · have idle := wake_closed_idle hRows' s' n ready.rows (UScalar.eq_of_val_eq none_)
          (ready.putOff.resolve_right fun ⟨_, some_, _⟩ => by omega)
        obtain rfl := Library.ok_inj (idle.symm.trans wake)
        exact absurd seq.FAR_val_max far
      · obtain ⟨waits, _, run, at_⟩ :=
          wake_closed_waiting lw hRows' ready.rows ready.putOff some_ all
        obtain rfl := Library.ok_inj (wake.symm.trans run)
        have fresh := (ready.fresh waits).1
        have ceiling := at_ fresh
        have before := (ready.putOff.resolve_left waits).2.2
        have := seq.FAR_val
        have := seq.FAR_val_max
        refine ⟨by omega, ?_⟩
        obtain ⟨o, s3, again, ready', offers⟩ := prepare_closed hRows' ready.rows
          (host.queue.frame ready.owed ready.start ready.len) ready.putOff w
        refine ⟨o, s3, again, .inl (offers.isSome ready' some_ (.inr fun same => ?_))⟩
        have later := congrArg UScalar.val same
        rw [TcpLayerStepClock.effNow_val, callTime] at later
        omega
  · intro s l h now hd s' out s'' out' ⟨q, host⟩ prepare room emit
    obtain ⟨_, _, run, ready, offers⟩ :=
      prepare_closed hRows' host.rows host.queue host.putOff now
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans run)
    cases offers with
    | reply chosen prepared reset _ settled =>
      obtain ⟨_, _, run, gone, -⟩ := emit_closed
        (host.queue.frame ready.owed ready.start ready.len).ring chosen prepared reset settled room
      obtain ⟨rfl, -⟩ := Library.ok_pair_inj (run.symm.trans emit)
      exact gone.fewer.trans_eq (congrArg UScalar.val ready.len)
  · intro s l h now hd s' why s'' ⟨q, host⟩ prepare unsent
    obtain ⟨_, _, run, ready, offers⟩ :=
      prepare_closed hRows' host.rows host.queue host.putOff now
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans run)
    cases offers with
    | reply chosen prepared _ _ settled =>
      obtain ⟨_, run, gone⟩ := unsent_closed
        (host.queue.frame ready.owed ready.start ready.len).ring chosen prepared settled why
      obtain rfl := Library.ok_inj (run.symm.trans unsent)
      exact gone.fewer.trans_eq (congrArg UScalar.val ready.len)

end TcpLayerTop
