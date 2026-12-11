import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import TcpLayer.Lemmas.NoHangs.Keeps
import TcpLayer.Lemmas.NoHangs.Rank
import TcpLayer.Lemmas.NoHangs.RestWake
import TcpLayer.Step.NoHangs.RankStep
import TcpLayer.Step.NoHangs.RankRest
import TcpLayer.Step.NoHangs.PullNotTaken
import TcpLayer.Step.NoHangs.Emit
import TcpLayer.Step.NoHangs.Unsent
import TcpLayer.Step.NoHangs.Deferred
import TcpLayer.Step.NoHangs.Pull
import CoreProofs.Lemmas.NoHangs

/-! # TCP does not hang, but at the clock's ceiling

`tcp_no_hangs_of_ceiling`: on the hypotheses of `tcp_meets_rfc_discharged`,
a relation the installed host `s₁` is related by, TCP meeting `tcpHostForm`
word for word as `tcp_meets_rfc_discharged` states it, and on the states it
relates `Machines.Calls.NoHangs` with `tcpTicks mem s₁` silent moves at one
time (`Lemmas/NoHangs/Defs.lean`), given `CeilingDeferral`: the one case
not proved, waiting for #442.

`CeilingDeferral` is the head reset `prepare` offers again at the clock's
ceiling (`effNow s now = FAR - 1`) with `DEFERRED_OWED` set, deferred by the
layer below. The stack as it stands keeps both measures there and offers the
reset again for ever: `layers/tcp/tests/suite/no_hangs.rs`
(`deferred_reset_at_far_clock_repeats`), so `tcp_no_hangs` as typed is
false until the native change of #442 (at the ceiling a deferral drops the
head owed reply) and its spec side land. Every other move is proved.

The relation is `TcpTopInvPlus` with the arena counts of `s₁` (`Fixed`):
every call keeps them (`keeps_fixed`), so `MeetsRfc` holds on it
(`MeetsRfc.restrict`).

* `silent`: silent moves are `unsent` and `deferred` (`pull` never answers
  `Taken`, `pull_not_taken`, and a rest never leaves a wake that has come,
  `rest_wake_after`); each lowers `nhSilent now` (`unsent_silent_lt`,
  `deferred_silent_lt_of_fresh`), which is within `tcpTicks`
  (`nhSilent_le_ticks`).
* `ends`: every move lowers `nhWork now` (`emit_work_lt`, `unsent_work_lt`,
  `deferred_work_lt_of_fresh`, `up_work_lt`).
* `wakes`: the rank is `nhRank` (`rank_step_le`, `rank_rest_le`,
  `rank_rest_lt`).

A deferred segment is a row's, or a reset not already deferred, or, by
`prepare_reset_fresh_below`, one at the ceiling: `CeilingDeferral`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open Machines Machines.Calls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey}
variable {M Bf Rn Rw Ow : Type}

/-- **The case waiting for #442**: the head reset `prepare` offers again at
the clock's ceiling with `DEFERRED_OWED` set, deferred by the layer below,
lowers `nhWork` and `nhSilent now`. False for the stack as it stands
(`deferred_reset_at_far_clock_repeats`). -/
def CeilingDeferral (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) :
    Prop :=
  ∀ {s s₁ s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)},
    TcpTopInvPlus mem laws config key cookieKey s l h →
    (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁) →
    s₁.prepared = .Reset → (s₁.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 →
    ¬ (effNow s now).val < seq.FAR.val - 1 →
    ∀ (_ : (tcpTakes mem).LayerInst.deferred s₁ now = ok s'),
    nhWork mem now s' < nhWork mem now s ∧ nhSilent mem now s' < nhSilent mem now s

/-- **TCP does not hang, given the ceiling case.** From the host `Tcp.new`
built and `s₁` with the cookie key installed, for every lawful storage
instance: a relation `s₁` is related by, TCP meeting its RFC spec on it (as
`tcp_meets_rfc_discharged`), and on the related states
`Machines.Calls.NoHangs` with `tcpTicks mem s₁` silent moves. -/
theorem tcp_no_hangs_of_ceiling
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
    (ceiling : CeilingDeferral mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key cookieKey) :
    ∃ Rel,
      Rel s₁ [] [] ∧
      MeetsRfc
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        ({ call := fun s now q =>
             match q.1 with
             | .SendWritten nm _ urgent => do
               let (room, back) ← stream.Tcp.send_room mem s nm
               let s₁ := match room with
                 | none => back none
                 | some (a, b) =>
                   back (some (TcpProtoSpec.HostCalls.writtenOver a q.2.val,
                     TcpProtoSpec.HostCalls.writtenOver b (q.2.val.drop a.val.length)))
               let (ans, s') ← Tcp.host_call mem s₁ now (.SendWritten nm (Slice.len q.2) urgent)
               ok ((ans, []), s')
             | .ReceiveRead nm count => do
               let (a, b) ← stream.Tcp.readable mem s nm
               let (ans, s') ← Tcp.host_call mem s now (.ReceiveRead nm count)
               ok ((ans, a.val ++ b.val), s')
             | c => do
               let (ans, s') ← Tcp.host_call mem s now c
               ok ((ans, []), s')
           admits := fun _ _ => True } :
          Api (Tcp M Bf Rn Rw Ow)
            (fictionet_interface_streams.tcp.TcpHostCall × Slice U8)
            (fictionet_interface_streams.tcp.TcpHostAnswer × List U8))
        (TcpProtoSpec.HostCalls.tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey))
        TcpProtoSpec.HostCalls.tcpReading
        TcpProtoSpec.maxIpPayload
        TcpProtoSpec.HostCalls.tcpBack
        (fun _ _ => True)
        Rel ∧
      Machines.Calls.NoHangs
        (Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
          mem)
        (fun s => ∃ l h, Rel s l h) (tcpTicks mem s₁) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have hm0 := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus_discharged (cookieKey := cookieKey)
    mem hBuf hRuns hRows hOwed config key
  have hm := hm0.restrict (keeps_fixed (laws := laws) (config := config) (key := key) (cookieKey := cookieKey) s₁)
  refine ⟨fun s l h => TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s,
    ⟨TcpLayerTopStart.tcp_new_inv_plus_keyed mem hBuf hRuns hRows hOwed config arenas key s₀ s₁
      start cookieKey installed, rfl, rfl⟩, hm, ?_⟩
  -- The states TCP's own lemmas read.
  have toP : ∀ {s : Tcp M Bf Rn Rw Ow},
      (∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s) →
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h :=
    fun ⟨l, h, rel, _⟩ => ⟨l, h, rel⟩
  -- The related state `prepare` leaves.
  have next : ∀ {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
      {o}, TcpTopInvPlus mem laws config key cookieKey s l h →
      (tcpTakes mem).LayerInst.prepare s now = ok (o, s') →
      ∃ es, TcpTopInvPlus mem laws config key cookieKey s' (l ++ es) h := by
    intro s s' l h now o rel e
    obtain ⟨o', s'', es, e', rel', _⟩ := hm0.prepare now rel
    rw [e] at e'
    simp only [ok.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact ⟨es, rel'⟩
  have keepS : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {sent : Bool},
      (∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s) →
      Machines.Calls.Step (tcpTakes mem) now s sent s' →
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey s' l h ∧ Fixed mem s₁ s' :=
    fun p st => keepsStep_of_meetsRfc hm p st
  have keepR : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow},
      (∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s) →
      Rest (tcpTakes mem) now s s' →
      ∃ l h, TcpTopInvPlus mem laws config key cookieKey s' l h ∧ Fixed mem s₁ s' :=
    fun p re => keepsRest_of_meetsRfc hm p re
  -- A poll that finds nothing leaves no wake that has come.
  have noRest : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {w : U64}, now.val < U64.max / 2 →
      (∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s) →
      Rest (tcpTakes mem) now s s' → (tcpTakes mem).LayerInst.wake s' = ok w →
      w.val ≤ now.val → w.val ≠ U64.max → False := by
    intro now s s' w early p re ew le ne
    rcases rest_wake_after early (toP p) re ew with e | e
    · exact ne e
    · omega
  -- A deferred segment is fresh, or the ceiling case.
  have defMove : ∀ {now : U64} {s s₁' s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
      {h : List LayerEv}
      {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)},
      now.val < U64.max / 2 → TcpTopInvPlus mem laws config key cookieKey s l h →
      (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁') →
      (tcpTakes mem).LayerInst.deferred s₁' now = ok s' →
      nhWork mem now s' < nhWork mem now s ∧ nhSilent mem now s' < nhSilent mem now s := by
    intro now s s₁' s' l h hd early rel e d
    by_cases fresh : s₁'.prepared = .Reset → (s₁'.deferred_mask &&& DEFERRED_OWED) = 0#u8
    · exact ⟨deferred_work_lt_of_fresh now rel e d fresh,
        deferred_silent_lt_of_fresh now early rel e d fresh⟩
    · have hr : s₁'.prepared = .Reset := by
        by_contra hn
        exact fresh (fun h' => absurd h' hn)
      have hb : (s₁'.deferred_mask &&& DEFERRED_OWED) ≠ 0#u8 := fun h0 => fresh (fun _ => h0)
      exact ceiling rel e hr hb (fun below => hb (prepare_reset_fresh_below rel e below hr)) d
  -- Silent moves lower `nhSilent now`.
  have silentLe : ∀ {now : U64} {s s' : Tcp M Bf Rn Rw Ow} {k : Nat}, now.val < U64.max / 2 →
      Silent (tcpTakes mem) now s k s' →
      (∃ l h, TcpTopInvPlus mem laws config key cookieKey s l h ∧ Fixed mem s₁ s) →
      k ≤ nhSilent mem now s := by
    intro now s s' k early run
    induction run with
    | nil => intro _; omega
    | @step s s₂ s' k st rest ih =>
      intro p
      have p₂ := keepS p st
      have ih₂ := ih p₂
      obtain ⟨l, h, rel, _⟩ := p
      cases st with
      | taken e => exact (pull_not_taken ⟨l, h, rel⟩ e).elim
      | unsent e u =>
        obtain ⟨es, rel₁⟩ := next rel e
        have := unsent_silent_lt now early rel e rel₁ u
        omega
      | deferred e d =>
        have := (defMove early rel e d).2
        omega
    | rest re ew le ne _ _ => intro p; exact (noRest early p re ew le ne).elim
  refine { keepsStep := keepS, keepsRest := keepR, silent := ?_, ends := ?_, wakes := ?_ }
  · intro now s s' early p run
    have hk := silentLe early run p
    obtain ⟨l, h, rel, fixed⟩ := p
    have := nhSilent_le_ticks now rel fixed
    omega
  · refine ⟨nhWork mem, ?_, ?_⟩
    · intro now s s' sent early p st
      obtain ⟨l, h, rel, _⟩ := p
      cases st with
      | taken e => exact (pull_not_taken ⟨l, h, rel⟩ e).elim
      | up e => exact up_work_lt now rel ⟨_, e⟩
      | emit e len w =>
        obtain ⟨es, rel₁⟩ := next rel e
        exact emit_work_lt now rel e rel₁ len w
      | unsent e u =>
        obtain ⟨es, rel₁⟩ := next rel e
        exact unsent_work_lt now rel e rel₁ u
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

#print axioms tcp_no_hangs_of_ceiling

end TcpLayerNoHangs
