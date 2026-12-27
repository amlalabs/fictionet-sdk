import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.NoHangs.RestWake
import TcpLayer.Step.NoHangs.RankStep
import TcpLayer.Step.NoHangs.RankRest
import TcpLayer.Step.NoHangs.PullNotTaken
import TcpLayer.Step.NoHangs.Emit
import TcpLayer.Step.NoHangs.Unsent
import TcpLayer.Top.NoHangs.UnsentWork
import TcpLayer.Step.NoHangs.Deferred
import TcpLayer.Step.NoHangs.SilentMss
import TcpLayer.Step.NoHangs.Pull
import TcpLayer.Lemmas.NoHangs.Deferred.Ceiling
import CoreProofs.Lemmas.NoHangs

/-! # TCP does not hang

`tcp_no_hangs`: from the host the constructor gives, a relation
the installed host `s₁` is related by, TCP meeting `tcpHostFormStrict` (with no name settled)
(`tcp_meets_rfc_strict`), and on the states it relates
`Machines.Calls.NoHangs` with `tcpTicks mem s₁` silent moves at one time
(`Lemmas/NoHangs/Defs.lean`).

`tcpTicks mem s₁` is, per row, three times its largest flight (its send
buffer's capacity and the SYN and the FIN), 87, and the send MSS it can lose
to size refusals (`sendMssBudget`, 65495), and per owed place 2:
for send buffers of 64 KiB, 262,196 per row; of 1 MiB, 3,211,316 per row.

The relation is `TcpTopInvPlus` with the names the host gave (`WithNames`), the arena counts
and the rows' send buffer capacities of `s₁` (`Fixed`): every call keeps them (`keeps_fixed`),
so `MeetsRfc` holds on it (`MeetsRfc.restrict`).

* `silent`: silent moves are `unsent` and `deferred` (`pull` never answers
  `Taken`, `pull_not_taken`, and a rest never leaves a wake that has come,
  `rest_wake_after`); each lowers `nhSilentMss now`, `nhSilent now` and the
  send MSS of the connected rows (`unsent_silentMss_lt`,
  `deferred_silentMss_lt_of_below`): a size refusal that lowers a row's send
  MSS keeps `nhSilent` and lowers the send MSS. It is within `tcpTicks`
  (`nhSilentMss_le_ticks`).
* `ends`: every move lowers `nhWork now` (`emit_work_lt`, `unsent_workLt`,
  `deferred_workLt`, `up_work_lt`).
* `wakes`: the rank is `nhRank` (`rank_step_le`, `rank_rest_le`,
  `rank_rest_lt`).

A deferred segment is a row's, or a reset with the time the move runs at
below the clock's ceiling, or the head reset at the ceiling, which
`deferred` drops as `unsent` does (`deferred_eq_unsent_ceiling`):
that move is `unsent`'s. Native check: `crates/layers/tcp/tests/suite/no_hangs.rs`
(`deferred_reset_at_far_clock_ends`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type}

/-- **TCP does not hang.** From the host `Tcp.new`
built, `s₁` with the cookie key installed and `s₂` that host put on a device
of IP MTU `deviceMtu`, for every lawful storage
instance: a relation `s₂` is related by, TCP meeting its RFC spec on it (as
`tcp_meets_rfc_strict`), and on the related states
`Machines.Calls.NoHangs` with `tcpTicks mem s₂` silent moves. -/
theorem tcp_no_hangs
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (s₁ : Tcp M Bf Rn Rw Ow) (installed : TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ cookieKey)
    (deviceMtu : Aeneas.Std.U32) (s₂ : Tcp M Bf Rn Rw Ow)
    (onDevice : Tcp.set_device_mtu mem s₁ deviceMtu = ok s₂)
    (range : deviceMtu = 0#u32 ∨ (68 ≤ deviceMtu.val ∧ deviceMtu.val ≤ 65535)) :
    ∃ Rel,
      Rel s₂ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q =>
             match q.1 with
             | .SendWritten nm _ urgent => do
               let (room, back) ← stream.Tcp.send_room mem s nm
               let s₂ := match room with
                 | none => back none
                 | some (a, b) =>
                   back (some (TcpProtoSpec.HostCalls.writtenOver a q.2.val,
                     TcpProtoSpec.HostCalls.writtenOver b (q.2.val.drop a.val.length)))
               let (ans, s') ← Tcp.host_call mem s₂ now (.SendWritten nm (Slice.len q.2) urgent)
               ok ((ans, []), s')
             | .ReceiveRead nm count => do
               let (a, b) ← stream.Tcp.readable mem s nm
               let (ans, s') ← Tcp.host_call mem s now (.ReceiveRead nm count)
               ok ((ans, a.val ++ b.val), s')
             | c => do
               let (ans, s') ← Tcp.host_call mem s now c
               ok ((ans, []), s')
           admits := fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostFormStrict config.receive_bytes deviceMtu key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel
        (arrivalEvidence := some (TcpProtoSpec.HostCalls.tcpArrivalEvidence deviceMtu)) ∧
      Machines.Calls.NoHangs
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (fun s => ∃ l h, Rel s l h) (tcpTicks mem s₂) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hm0 := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey) (deviceMtu := deviceMtu)
    mem hBuf hRuns hRows hOwed config key
  let Named := TcpLayerTopJoin.WithNames mem (fun _ _ => False)
    (TcpTopInvPlus mem laws config key cookieKey deviceMtu)
  have strict := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_strict (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) laws config key (settled := fun _ _ => False) fun _ _ _ _ still => still
  have hm := strict.restrict (P := Fixed mem s₂) (((keeps_fixed (laws := laws) (config := config) (key := key) (cookieKey := cookieKey) (deviceMtu := deviceMtu) s₂).admitting
    (fun _ q => TcpProtoSpec.HostCalls.tcpAdmits deviceMtu q)).of_sub
      fun ⟨l, h, rel⟩ => ⟨l, h, rel.1⟩)
  refine ⟨fun s l h => Named s l h ∧ Fixed mem s₂ s,
    ⟨⟨TcpLayerTopStart.tcp_new_inv_plus_keyed mem hBuf hRuns hRows hOwed config arenas key s₀ s₁
      start cookieKey deviceMtu installed s₂ onDevice range, .of_new hRows start installed onDevice⟩,
      rfl, rfl, rfl⟩, hm, ?_⟩
  -- The states TCP's own lemmas read.
  have toP : ∀ {s : Tcp M Bf Rn Rw Ow},
      (∃ l h, Named s l h ∧ Fixed mem s₂ s) →
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h :=
    fun ⟨l, h, rel, _⟩ => ⟨l, h, rel.1⟩
  -- The related state `prepare` leaves.
  have next : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
      {o}, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      (tcpTakes mem).LayerInst.prepare s now = ok (o, s') →
      ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ es) h := by
    intro s s' l h now o rel e
    obtain ⟨o', s'', es, e', rel', _⟩ := hm0.prepare now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨es, rel'⟩
  have keepS : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {sent : Bool},
      (∃ l h, Named s l h ∧ Fixed mem s₂ s) →
      Machines.Calls.Step (tcpTakes mem) now s sent s' →
      ∃ l h, Named s' l h ∧ Fixed mem s₂ s' :=
    fun p st => keepsStep_of_meetsRfc hm p st
  have keepR : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow},
      (∃ l h, Named s l h ∧ Fixed mem s₂ s) →
      Rest (tcpTakes mem) now s s' →
      ∃ l h, Named s' l h ∧ Fixed mem s₂ s' :=
    fun p re => keepsRest_of_meetsRfc hm p re
  -- A poll that finds nothing leaves no wake that has come.
  have noRest : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, Named s l h ∧ Fixed mem s₂ s) →
      Rest (tcpTakes mem) now s s' → (tcpTakes mem).LayerInst.wake s' = ok w →
      w.val ≤ now.val → w.val ≠ U64.max → False := by
    intro now s s' w early p re ew le ne
    rcases rest_wake_after early (toP p) re ew with e | e
    · exact ne e
    · omega
  -- A deferred segment is a row's or a reset below the clock's ceiling, or
  -- the head reset at the ceiling, dropped as `unsent` drops it.
  have defMove : ∀ {now : U64} {s s₁' s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)},
      now.val < U64.max / 2 → TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁') →
      (tcpTakes mem).LayerInst.deferred s₁' now = ok s' →
      nhWork mem now s' < nhWork mem now s ∧ nhSilentMss mem now s' < nhSilentMss mem now s := by
    intro now s s₁' s' l h hd early rel e d
    by_cases ceil : s₁'.prepared = .Reset ∧ ¬ (effNow s₁' now).val < seq.FAR.val - 1
    · have same := deferred_eq_unsent_ceiling (mem := mem) (now := now)
        fictionet_interface_datagrams.SendRefusal.Arguments ceil.1 ceil.2
      rw [same] at d
      obtain ⟨es, rel₁⟩ := next rel e
      exact ⟨(unsent_workLt now rel e rel₁ d).nhWork_lt _, unsent_silentMss_lt now early rel e rel₁ d⟩
    · have below : s₁'.prepared = .Reset → (effNow s₁' now).val < seq.FAR.val - 1 :=
        fun hr => by
          by_contra hn
          exact ceil ⟨hr, hn⟩
      obtain ⟨es, rel₁⟩ := next rel e
      exact ⟨(deferred_workLt now rel e rel₁ d below).nhWork_lt _,
        deferred_silentMss_lt_of_below now early rel e rel₁ d below⟩
  -- Silent moves lower `nhSilentMss now`.
  have silentLe : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {k : Nat}, now.val < U64.max / 2 →
      Silent (tcpTakes mem) now s k s' →
      (∃ l h, Named s l h ∧ Fixed mem s₂ s) →
      k ≤ nhSilentMss mem now s := by
    intro now s s' k early run
    induction run with
    | nil => intro _; omega
    | @step s s₂ s' k st rest ih =>
      intro p
      have p₂ := keepS p st
      have ih₂ := ih p₂
      obtain ⟨l, h, ⟨rel, _⟩, _⟩ := p
      cases st with
      | taken e => exact (pull_not_taken ⟨l, h, rel⟩ e).elim
      | unsent e u =>
        obtain ⟨es, rel₁⟩ := next rel e
        have := unsent_silentMss_lt now early rel e rel₁ u
        omega
      | deferred e d =>
        have := (defMove early rel e d).2
        omega
    | rest re ew le ne _ _ => intro p; exact (noRest early p re ew le ne).elim
  refine { keepsStep := keepS, keepsRest := keepR, silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' early p run
    have hk := silentLe early run p
    obtain ⟨l, h, ⟨rel, _⟩, fixed⟩ := p
    have := nhSilentMss_le_ticks now rel fixed
    omega
  · refine ⟨nhWork mem, ?_, ?_⟩
    · intro now s s' sent early p st
      obtain ⟨l, h, ⟨rel, _⟩, _⟩ := p
      cases st with
      | taken e => exact (pull_not_taken ⟨l, h, rel⟩ e).elim
      | up e => exact up_work_lt now rel ⟨_, e⟩
      | emit e len w =>
        obtain ⟨es, rel₁⟩ := next rel e
        exact emit_work_lt now rel e rel₁ len w
      | unsent e u =>
        obtain ⟨es, rel₁⟩ := next rel e
        exact (unsent_workLt now rel e rel₁ u).nhWork_lt _
      | deferred e d => exact (defMove early rel e d).1
    · intro now s s' w early p re ew le ne
      exact (noRest early p re ew le ne).elim
  · refine ⟨nhRank mem, ?_, ?_, ?_⟩
    · intro now s s' w early p ew le st
      exact rank_step_le early (toP p) ew le st
    · intro now s s' w early p ew le re
      exact rank_rest_le early (toP p) ew le re
    · intro now s s₁' s' n w w' early p ew le run re ew' lt
      exact rank_rest_lt early (toP p) ew le run re ew' lt

#print axioms tcp_no_hangs

end TcpLayerNoHangs
