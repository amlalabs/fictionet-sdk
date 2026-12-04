import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Lemmas.Frame.Host.Due
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.Frame.Frame
import TcpLayer.Lemmas.Row.Reads.Frame.OfStates
import TcpLayer.Lemmas.Row.Reads.Log
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowSackCongAfterEmit
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroChooseLen
import TcpLayer.Lemmas.Timers.Row.Unsent.LinkMtuZero.HostLinkMtuZeroPrepare
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.HostLinkMtuZeroArrive
import TcpLayer.Lemmas.Timers.RowUnsent.Cond.SentCorePreservedUnsentAfterSent
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Part Fld Obs rowMatchesInc_row_step Inc.appendOwn appendOwn_entries
  appendOwn_proto)
open TcpLayerTopFrameHost (SlotStep ChangedPairs active_after active_before slot_after slot_before
  recordId_eq other_id_ne names_after)
open TcpLayerTopFrameHostRows (ChangedRows rowsInv_after)
open TcpLayerTopFrameHostDue (ChangedNotBefore ChangedDue notBefore_after due_after)
open TcpLayerTopRowsInvPlus (ReopenKept RowRecords RecordsInv TcpTopInvPlus recordsInv_after)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refusedRow refusalPhase unsentAfterSent_persist unsentAfterSent_finite_persist
  unsentAfterSent_persistWake unsentAfterSent_timersWake)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved emitChangedParts rowSendMore
  emitSentTag emitCallsEvs prepare_row_origin_spec emit_row_exec_spec emit_row_wire_spec
  changedPairs_of_fourTuple)
open TcpLayerTopTimersRowEmitInputs (emitAuxNil emitBaseKeptObs rowPathCong_after_emit
  rowSackCong_after_emit)
open TcpLayerTopTimersRowUnsent (HostLinkMtuZero hostLinkMtuZero_new hostLinkMtuZero_step_clock
  hostLinkMtuZero_prepare hostLinkMtuZero_emit hostLinkMtuZero_unsent hostLinkMtuZero_deferred
  refused_chosen_row_eq_unsent_chosen)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowUnsentCond

section HostLinkMtuZeroPreserved

/-- Formal independence: neither `TcpTopRel` nor `TcpTopInvPlus` restricts `s.link_mtu`,
so mutating `link_mtu` to `(1500#u32, 1500#u32)` preserves both invariants while falsifying
`HostLinkMtuZero`. Consequently, `HostLinkMtuZero` cannot be deduced from `TcpTopRel` or
`TcpTopInvPlus` alone and is instead carried inductively from `Tcp.new`. -/
theorem hostLinkMtuZero_not_implied_by_tcpTopInvPlus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hInv : TcpTopInvPlus mem laws config key s l h) :
    let s1500 : Tcp M Bf Rn Rw Ow := { s with link_mtu := (1500#u32, 1500#u32) }
    TcpTopInvPlus mem laws config key s1500 l h ∧
    TcpTopRel mem laws config key s1500 l h ∧
    ¬ HostLinkMtuZero s1500 := by
  rcases hInv with ⟨hKept, hClk, hQ, ⟨cs, hR, ⟨hRows, hRec⟩, hNB, hDue⟩, hNW, hNRC, hOF⟩
  let hInv1500 : TcpTopInvPlus mem laws config key
      { s with link_mtu := (1500#u32, 1500#u32) } l h :=
    { kept := hKept
      clock_inv := { hClk with }
      host_queue := { hQ with }
      witness := ⟨cs, hR, ⟨{ hRows with }, hRec⟩, { hNB with }, { hDue with }⟩
      no_wire_close := hNW
      no_rtt_cleared := hNRC
      open_first := hOF }
  refine ⟨hInv1500, hInv1500.toRel, ?_⟩
  intro hz
  unfold HostLinkMtuZero at hz
  have h1 := congrArg (fun p : U32 × U32 => p.1.val) hz
  dsimp only at h1
  have hv1 : (1500#u32 : U32).val = 1500 := rfl
  have hv0 : (0#u32 : U32).val = 0 := rfl
  rw [hv1, hv0] at h1
  omega

/-- Zero-edit `MeetsRfc` combinator threading `HostLinkMtuZero` from `Tcp.new` across
every `MeetsRfc` transition so `prepare` (and in particular `timerRowUnsent`) receives
both `hz : HostLinkMtuZero s` and `hz' : HostLinkMtuZero s'` without altering `TcpLayerTopInv`. -/
theorem meetsRfc_pair_hostLinkMtuZero {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (hInit : Rel s₀ [] [])
    (hKept : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      Kept (tcpHostForm config.receive_bytes key) tcpReading l h)
    (hArrive : ∀ {s l h} (now : U64) (b : Bl), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands tcpBack b a ∧
        ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r (fun _ _ => True) Rel s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ OwesPrepare m s now ∧
          r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
          ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
    (hCall : ∀ {s l h} (now : U64) (q : HostQ), Rel s l h → HostLinkMtuZero s →
      let r := tcpHostForm config.receive_bytes key
      ∃ x s' es, (tcpHostApi mem).call s now q = ok (x, s') ∧
        Rel s' (l ++ es) (h ++ [.above (.call q), .up (.answer x)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))
    (hPull : ∀ {s l h} (now : U64), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ p s' es, m.pull s now = ok (p, s') ∧ Rel s' (l ++ es) (h ++ pulled p) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (hPrepare : ∀ {s l h} (now : U64), Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
        (∀ hd, o = some hd → HostLinkMtuZero s' →
          hd.len.val ≤ maxIpPayload ∧ True ∧
          OnTime r l es (r.clock l now) (r.clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
              out'.length = hd.len.val ∧
              Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
            Rel s'' (l ++ es ++ es') h ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
        (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))))
    (hUnblocked : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧ Rel s' l h)
    (hWake : ∀ {s l h}, Rel s l h → HostLinkMtuZero s →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ w : U64, m.LayerInst.wake s = ok w ∧
        (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t))
    (hProgress :
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ (rank burst : Tcp M Bf Rn Rw Ow → Nat),
        (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
        (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
        (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') → rank s' ≤ rank s) ∧
        (∀ {s l h} (now : U64) s' s'' (w : U64),
          Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
          m.pull s' now = ok (.Nothing, s'') →
          m.LayerInst.wake s' = ok w → w.val ≠ U64.max → r.clock l now < U64.max / 2 →
          r.clock l now < w.val ∧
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
          burst s'' < burst s)) :
    WithHostLinkMtuZero Rel s₀ [] [] ∧
    MeetsRfc (tcpTakes mem) (tcpHostApi mem)
      (tcpHostForm config.receive_bytes key) tcpReading maxIpPayload tcpBack (fun _ _ => True)
      (WithHostLinkMtuZero Rel) := by
  refine ⟨⟨hInit, hostLinkMtuZero_new mem config arenas key start⟩, ?_⟩
  refine
    { kept := fun ⟨hr, hz⟩ => hKept hr hz
      arrive := fun now b ⟨hr, hz⟩ => by
        obtain ⟨a, s', ha, hh, hdisj⟩ := hArrive now b hr hz
        have hz' := hostLinkMtuZero_arrive mem hz ha
        rcases hdisj with ⟨es, hrel, hat, hon, hhe, hrf⟩ | ⟨hd, howes, hctrl, es, hrel, hat, hon⟩
        · refine ⟨a, s', ha, hh, Or.inl ⟨es, fun hne => ⟨hrel hne, hz'⟩, hat, hon, ?_, ?_⟩⟩
          · intro hheld
            obtain ⟨⟨s1, es1, hrel1, hr1, hat1, hon1⟩, ⟨o, hheldEq, hheldCases⟩⟩ := hhe hheld
            refine ⟨⟨s1, es1, hrel1, ⟨hr1, hostLinkMtuZero_release mem hz' hrel1⟩, hat1, hon1⟩,
              ⟨o, hheldEq, fun x hx => ?_⟩⟩
            obtain ⟨⟨s2, es2, hrel2, hr2, hat2, hon2⟩, hback⟩ := hheldCases x hx
            refine ⟨⟨s2, es2, hrel2, ⟨hr2, hostLinkMtuZero_release mem hz' hrel2⟩, hat2, hon2⟩, ?_⟩
            intro why hwhy
            obtain ⟨k, hkr, s3, es3, hrel3, hr3, hat3, hon3⟩ := hback why hwhy
            exact ⟨k, hkr, s3, es3, hrel3, ⟨hr3, hostLinkMtuZero_release mem hz' hrel3⟩, hat3, hon3⟩
          · intro x hup why hwhy
            obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
            exact ⟨s'', es', href, ⟨hr'', hostLinkMtuZero_takes_refused mem hz' href⟩, hat', hon'⟩
        · exact ⟨a, s', ha, hh, Or.inr ⟨hd, howes, hctrl, es, ⟨hrel, hz'⟩, hat, hon⟩⟩
      call := fun now q _ ⟨hr, hz⟩ => by
        obtain ⟨x, s', es, hc, hr', hat, hon⟩ := hCall now q hr hz
        exact ⟨x, s', es, hc, ⟨hr', hostLinkMtuZero_api_call mem hz hc⟩, hat, hon⟩
      pull := fun now ⟨hr, hz⟩ => by
        obtain ⟨p, s', es, hp, hr', hat, hon, hrf⟩ := hPull now hr hz
        have hz' := hostLinkMtuZero_pull mem hz hp
        refine ⟨p, s', es, hp, ⟨hr', hz'⟩, hat, hon, ?_⟩
        intro x hup why hwhy
        obtain ⟨s'', es', href, hr'', hat', hon'⟩ := hrf x hup why hwhy
        exact ⟨s'', es', href, ⟨hr'', hostLinkMtuZero_takes_refused mem hz' href⟩, hat', hon'⟩
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now ⟨hr, hz⟩ => by
        obtain ⟨o, s', es, hprep, hr', hat, hsome, hnone⟩ := hPrepare now hr hz
        have hz' := hostLinkMtuZero_prepare mem hz hprep
        refine ⟨o, s', es, hprep, ⟨hr', hz'⟩, hat, ?_, hnone⟩
        intro hd ho
        obtain ⟨hlen, hsz, hon, hemit, hunsent, hdef⟩ := hsome hd ho hz'
        refine ⟨hlen, hsz, hon, ?_, ?_, ?_⟩
        · intro out hout
          obtain ⟨s'', out', es', he, hlen', hr'', hat', hon'⟩ := hemit out hout
          exact ⟨s'', out', es', he, hlen', ⟨hr'', hostLinkMtuZero_emit mem hz' he⟩, hat', hon'⟩
        · intro f
          obtain ⟨s'', es', hu, hr'', hat', hon'⟩ := hunsent f
          exact ⟨s'', es', hu, ⟨hr'', hostLinkMtuZero_unsent mem (why := f) hz' hu⟩, hat', hon'⟩
        · obtain ⟨s'', es', hd', hr'', hat', hon'⟩ := hdef
          exact ⟨s'', es', hd', ⟨hr'', hostLinkMtuZero_deferred mem hz' hd'⟩, hat', hon'⟩
      unblocked := fun ⟨hr, hz⟩ => by
        obtain ⟨s', hu, hr'⟩ := hUnblocked hr hz
        exact ⟨s', hu, ⟨hr', hostLinkMtuZero_unblocked mem hz hu⟩⟩
      wake := fun ⟨hr, hz⟩ => hWake hr hz
      progress := by
        obtain ⟨rank, burst, p1, p2, p3, p4, p5, p6⟩ := hProgress
        exact ⟨rank, burst,
          fun now s' ⟨hr, _⟩ => p1 now s' hr,
          fun now s' ⟨hr, _⟩ => p2 now s' hr,
          fun now s' ⟨hr, _⟩ => p3 now s' hr,
          fun now s' s'' w ⟨hr, _⟩ => p4 now s' s'' w hr,
          fun now hd s' out s'' out' ⟨hr, _⟩ => p5 now hd s' out s'' out' hr,
          fun now hd s' f s'' ⟨hr, _⟩ => p6 now hd s' f s'' hr⟩ }

end HostLinkMtuZeroPreserved

section UnsentEmitEquiv

/-- `RowMatchesInc` depends on the call log `l` only through `toHostLog l`. -/
theorem rowMatchesInc_of_toHostLog_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l₁ l₂ : List (CallsEv Msg)} {nm : Nat} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (hlog : toHostLog l₂ = toHostLog l₁)
    (hm : RowMatchesInc lwB lwE l₁ nm r inc) :
    RowMatchesInc lwB lwE l₂ nm r inc :=
  { hm with
    in_names := by rw [hlog]; exact hm.in_names
    listen_sync := fun hlis => by rw [hlog]; exact hm.listen_sync hlis
    syn_recv_listen_carried := fun a b c => by
      rw [hlog]; exact hm.syn_recv_listen_carried a b c }

/-- Transfer `RowMatchesInc` from `Layer.emit`'s `(after, emitCallsEvs .. emitAuxNil)`
to `Layer.unsent`'s `(row', [CallsEv.unsentSeg ..])`. -/
theorem rowMatchesInc_unsent_of_emit {Bf Rn : Type} {occ : Bool}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l' : List (CallsEv Msg)} {nm : Nat} {after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hm : RowMatchesInc lwB lwE (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) nm after inc2)
    (bounds : after.send.una.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (noSynAck : after.state ≠ .TimeWait → Reply.synAck ∉ owedReplies inc2.agreed inc2.proto) :
    RowMatchesInc lwB lwE (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) nm
      (unsentAfterSent occ after) inc2 := by
  have hlog : toHostLog (l' ++ [CallsEv.unsentSeg nm pair tx more refusal]) =
      toHostLog (l' ++ emitCallsEvs nm pair t tx more emitAuxNil) := by
    rw [toHostLog_append, toHostLog_append, toHostLog_unsentSeg_eq_emitCallsEvs]
  have hm1 := rowMatchesInc_of_toHostLog_eq hlog hm
  refine rowMatchesInc_row_step hm1 [.sendNext]
    (fun p away => part_same_unsentAfterSent after p (fun next => away (next ▸ List.mem_singleton_self _)))
    ?_
  intro f hit
  have readsNext : f = Fld.owed_sync := by
    cases f <;> first | rfl | cases hit
  subst f
  intro four r member
  rcases hm.owed_sync four r member with ack | ⟨rfl, owed, nextMax, rest⟩ | ⟨rfl, nextIss⟩
  · exact Or.inl ack
  · refine Or.inr (Or.inl ⟨rfl, owed, ?_, rest⟩)
    change (unsentAfterSent occ after).incarnation.send.next = after.incarnation.send.max
    cases recovery : refusalPhase occ after <;>
      simp only [unsentAfterSent, recovery] <;> exact nextMax
  · by_cases timeWait : after.state = .TimeWait
    · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
      have unaMax := congrArg UScalar.val (hm.tw_una_max timeWait)
      obtain ⟨lower, upper⟩ := bounds
      have nextMax : after.send.next = after.send.max := by
        apply UScalar.eq_of_val_eq
        omega
      change (unsentAfterSent occ after).incarnation.send.next = after.incarnation.send.iss
      cases recovery : refusalPhase occ after <;>
        simp only [unsentAfterSent, recovery] <;> first | exact nextIss | exact nextMax.symm.trans nextIss
    · exact (noSynAck timeWait member).elim

/-- Transfer `ChangedRows` from `Layer.emit`'s post-state `(s_emit, after, evs_emit)` to
`Layer.unsent`'s post-state `(s'', row', [ev_unsent])`. -/
theorem changedRows_unsent_of_emit {M Bf Rn Rw Ow : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hslot'' : SlotSome mem s'' at_
      (unsentAfterSent occ after))
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hrm_unsent : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      (slotRecordId at_ after)
      (unsentAfterSent occ after) inc2)
    (hCR : ChangedRows mem laws config key s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedRows mem laws config key s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  let row' : conn.Conn Bf Rn :=
    (unsentAfterSent occ after)
  have hft' : HasFourTuple row'.state := hft
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hne_cl' : row'.state ≠ .Closed := hne_cl
  have hne_li' : row'.state ≠ .Listen := fun hl => by rw [hl] at hft'; exact hft'
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have w16 := hCR.slot_wf.connected
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18,
    f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, _, _, _, hgen_pos⟩ := w16 hft
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after f4
  refine
    { cold_mask_sound := hCR.cold_mask_sound
      live_no_reset := hCR.live_no_reset
      live_no_close_report := hCR.live_no_close_report
      est_fin_none := hCR.est_fin_none
      est_recv_fin := hCR.est_recv_fin
      rx_shift_eq := hCR.rx_shift_eq
      retrans_limits_wf := hCR.retrans_limits_wf
      syn_una_iss_sync := hCR.syn_una_iss_sync
      ts_offset_sync := hCR.ts_offset_sync
      receive_shift_sync := hCR.receive_shift_sync
      pre_sync_clean := hCR.pre_sync_clean
      send_max_le_buf := hCR.send_max_le_buf
      reopen_no_syn_data := hCR.reopen_no_syn_data
      listen_start_clean := hCR.listen_start_clean
      all_syns_ws := hCR.all_syns_ws
      slot_wf := { hCR.slot_wf with
          closed := fun hc => absurd hc hne_cl'
          listener := fun hl => absurd hl hne_li'
          connected := fun _ => ⟨f1, f2, f3.trans nextBounds.1, nextBounds.2, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
              f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
              inc2, hgl, hrm_unsent, hgen_pos⟩ }
      closed_inc_ended := fun hno =>
        False.elim (hno ⟨at_, row', hslot'', hne_cl', rfl, hrm_unsent⟩)
      reopen_saved_sync := fun _ => hCR.reopen_saved_sync hact_emit }

/-- Transfer `ChangedNotBefore` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedNotBefore_unsent_of_emit {M Bf Rn Rw Ow : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCNB : ChangedNotBefore mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedNotBefore mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  exact
    { rto_floor := fun _ => hCNB.rto_floor hact_emit
      persist_floor := fun _ armed => by
        have kept := unsentAfterSent_finite_persist (sent := after) armed
        rw [kept] at armed ⊢
        exact hCNB.persist_floor hact_emit armed
      persist_at_una := fun _ => by
        rw [hclk_eq]
        exact unsentAfterSent_persistWake (hCNB.persist_at_una hact_emit)
      time_wait_exact := fun _ => hCNB.time_wait_exact hact_emit
      time_wait_only := hCNB.time_wait_only
      user_timeout_valid := hCNB.user_timeout_valid
      idle_positive_and_eligible := hCNB.idle_positive_and_eligible
      idle_deadlines_exact := hCNB.idle_deadlines_exact
      rtt_min_floor := hCNB.rtt_min_floor
      timers_wake_eq := unsentAfterSent_timersWake hCNB.timers_wake_eq }

/-- Transfer `ChangedDue` from `(s_emit, after, evs_emit)` to `(s'', row', [ev_unsent])`. -/
theorem changedDue_unsent_of_emit {M Bf Rn Rw Ow : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s_emit s'' : Tcp M Bf Rn Rw Ow} {cs' : Nat → List (Inc Msg)}
    {l' : List (CallsEv Msg)} {at_ : Usize} {_old after : conn.Conn Bf Rn}
    {pair : Pair Address} {t : Nat} {tx : Tx} {more : SendMore}
    {refusal : StackBoundary.SendRefusal} {inc2 : Inc Msg}
    (hslot_emit : SlotSome mem s_emit at_ after)
    (hclk_eq : s''.clock = s_emit.clock)
    (hft : HasFourTuple after.state)
    (hgl : (cs' (slotRecordId at_ after)).getLast? = some inc2)
    (hrm_emit : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      (slotRecordId at_ after) after inc2)
    (hCR : ChangedRows mem laws config key s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2)
    (hCDue : ChangedDue mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2) :
    let row' : conn.Conn Bf Rn :=
      (unsentAfterSent occ after)
    ChangedDue mem laws s'' cs'
      (l' ++ [CallsEv.unsentSeg (slotRecordId at_ after) pair tx more refusal])
      at_ row' inc2 := by
  have hne_cl : after.state ≠ .Closed := fun hc => by rw [hc] at hft; exact hft
  have hact_emit : ActiveRowInc mem laws s_emit cs'
      (l' ++ emitCallsEvs (slotRecordId at_ after) pair t tx more emitAuxNil)
      at_ after inc2 :=
    ⟨hslot_emit, hne_cl, hgl, hrm_emit⟩
  have issUna := (hCR.slot_wf.connected hft).iss_le_una
  have unaNext := (hCR.slot_wf.connected hft).una_le_next
  have nextMax := (hCR.slot_wf.connected hft).next_le_max
  have flight := (hCR.slot_wf.connected hft).send_room
  have nextBounds := unsentAfterSent_next_bounds (occ := occ) after nextMax
  have persist := unsentAfterSent_persist (occ := occ) nextMax
  have persist_of_no_progress (hle : (unsentAfterSent occ after).send.next.val ≤ after.send.una.val) :
      (unsentAfterSent occ after).timers.persist = after.timers.persist := by
    rcases persist with kept | ⟨_, advanced⟩
    · exact kept
    · exact (Nat.not_lt_of_ge hle advanced).elim
  refine
    { owed_conn_replies := fun _ => hCDue.owed_conn_replies hact_emit
      active_open_syn_due := fun _ syn nextIss => by
        rw [hclk_eq]
        apply hCDue.active_open_syn_due hact_emit syn
        apply UScalar.eq_of_val_eq
        have lower := nextBounds.1
        have newEq : (unsentAfterSent occ after).send.next.val = after.send.iss.val :=
          congrArg UScalar.val nextIss
        exact Nat.le_antisymm (lower.trans_eq newEq) (issUna.trans unaNext)
      ack_deadline_armed := fun idx rx _ hidx hna hno => by
        rw [hclk_eq]
        obtain ⟨hs1, hs2, hs3, hdisj⟩ := hCDue.ack_deadline_armed idx rx hact_emit hidx hna hno
        refine ⟨hs1, hs2, hs3, ?_⟩
        rcases hdisj with h1 | ⟨ha, hb, hc⟩ | h3
        · exact Or.inl h1
        · refine Or.inr (Or.inl ⟨ha, hb, ?_⟩)
          rcases hc with hdef | hle
          · exact Or.inl (ackDeferredBelow_snoc_unsentSeg_iff.mpr
              (ackDeferredBelow_snoc_emitCallsEvs_iff.mp hdef))
          · exact Or.inr hle
        · exact Or.inr (Or.inr h3)
      unacked_rto_armed := fun t0 _ => by rw [hclk_eq]; exact hCDue.unacked_rto_armed t0 hact_emit
      unacked_retransmit_armed := fun _ hlt => by
        rw [hclk_eq]; exact hCDue.unacked_retransmit_armed hact_emit hlt
      zwp_armed := fun b _ window buffer => by
        rw [hclk_eq]
        refine ⟨?_, ?_⟩
        · intro unaEq
          have newEq : after.send.una.val = (unsentAfterSent occ after).send.next.val :=
            congrArg UScalar.val unaEq
          rw [persist_of_no_progress newEq.ge]
          apply (hCDue.zwp_armed b hact_emit window buffer).1
          apply UScalar.eq_of_val_eq
          exact Nat.le_antisymm unaNext (nextBounds.1.trans_eq newEq.symm)
        · intro starts
          have outstanding : after.send.una.val < after.send.max.val :=
            Nat.lt_of_lt_of_le starts nextBounds.2
          have first := TcpLayerTopTimersTickRow.earliestOutstanding_of_row hrm_emit hft issUna
            (Nat.le_of_lt outstanding) (span_of_room flight)
          rw [ite_eq_left outstanding] at first
          exact (hCDue.unacked_rto_armed _ hact_emit first).2
      fin_queued_progress := fun _ queued => by
        rw [hclk_eq]
        rcases persist with kept | ⟨_, advanced⟩
        · simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
          rw [kept]
          exact hCDue.fin_queued_progress hact_emit queued
        · exact Or.inr (Or.inl (advanced.trans_le nextBounds.2))
      fin_queued_ready := fun _ => hCDue.fin_queued_ready hact_emit
      unsent_progress := fun _ connected notSyn queued allAcked => by
        simp only [TcpLayerTopInv.QueuedOutputTimer, TcpLayerTopInv.QueuedTimerArmed]
        rw [hclk_eq, persist_of_no_progress (nextBounds.2.trans_eq (congrArg UScalar.val allAcked).symm)]
        exact hCDue.unsent_progress hact_emit connected notSyn queued allAcked
      pending_reset_tracked := hCDue.pending_reset_tracked }

/-- `RowRecords` (`RowRecovery`, `RowReads`, `RowPathCong`, `RowSackCong`) is invariant
under the refusal cursor update (a refused send keeps its timer-resend frontier,
`lib.rs` `unsent_chosen`). -/
private theorem rowRecords_refusedRow {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords lwE after inc)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hto : after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RowRecords lwE (refusedRow after) inc :=
  ⟨TcpLayerTopRowRecovery.rowRecovery_frame h.1 [.sendNext]
    (by rr_parts_by [refusedRow, conn.Conn.send, conn.Conn.state, conn.Conn.congestion])
    TcpLayerTopRowRecovery.RFld.all (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f)
    (by
    rr_fields
    case r1 =>
      have old := h.1.r1
      refine ⟨fun f run pos => old.guard f run pos, fun f nx cnt pa nsa => ?_,
        fun f => old.report f, fun f run adv on => old.advised f run adv on,
        fun f run a z st => old.clock f run a z st⟩
      have nx' : (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.una := nx
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        rw [hrec] at nx'
        have lt := (h.1.resent_sync f).2.2.2.2 hrec
        exact absurd (congrArg UScalar.val nx') (Nat.ne_of_gt lt)
      | None => rw [hrec] at nx'; exact old.advice f nx' cnt pa nsa
      | Fast => rw [hrec] at nx'; exact old.advice f nx' cnt pa nsa
    case fast_gate =>
      intro hf
      obtain ⟨n, s, lm, fa⟩ := h.1.fast_gate hf
      refine ⟨fun hn => ?_, s, lm, fun hfa => ?_⟩
      · change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) ≠ after.incarnation.send.max at hn
        change after.incarnation.congestion.recover.val + 1 = after.incarnation.send.max.val
        cases hr : after.incarnation.congestion.recovery <;> rw [hr] at hn
        all_goals first | exact absurd rfl hn | exact n hn
      · change after.incarnation.congestion.recovery = .Fast at hfa
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa hfa
        refine ⟨?_, f2, f3, f4, f5, f6⟩
        change (match after.incarnation.congestion.recovery with
          | .Timeout => after.incarnation.send.max
          | _ => after.incarnation.send.next) = after.incarnation.send.max
        rw [hfa]
        exact f1
    case go_back =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackCover.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back.of_same id (by simp only [refusedRow, conn.Conn.send, hrec]) rfl []
          (by simp) (by simp)
    case go_back_pending =>
      cases hrec : after.incarnation.congestion.recovery with
      | Timeout =>
        exact TcpLayerTopRowRecovery.GoBackPending.of_full (by
          simp only [refusedRow, conn.Conn.send, hrec]; exact Nat.le_refl _)
      | None | Fast =>
        exact h.1.go_back_pending.of_same id (by simp only [refusedRow, conn.Conn.send, hrec])
          rfl [] (by simp) (by simp) rfl),
   -- `unsentAfterSent` moves only SND.NXT (and the persist timer) of the row.
   TcpLayerTopRowReads.RowReads.frame h.2.1 [.sendNext] (by parts_same) [.persist] (by xparts_same)
     TcpLayerTopRowReads.RObs.all (TcpLayerTopRowReads.RObs.kept_of_eq rfl _)
     TcpLayerTopRowReads.allStates (TcpLayerTopRowReads.mem_allStates _) (by
       reads_rest
       case syn_timers_quiet =>
         intro st
         obtain ⟨a0, p0, q0⟩ := h.2.1.syn_timers_quiet st
         refine ⟨a0, ?_, q0⟩
         dsimp only [refusedRow, conn.Conn.timers]
         split
         · rfl
         · exact p0
       case syn_recv_lost =>
         intro st
         obtain ⟨h1, h2⟩ := h.2.1.syn_recv_lost st
         refine ⟨h1, fun hl => ?_⟩
         rcases hl with hl | ⟨hnxt, hsa⟩
         · exact h2 (Or.inl hl)
         · have hlt := h1 hsa
           dsimp only [refusedRow, conn.Conn.send] at hnxt
           cases hrec : after.incarnation.congestion.recovery with
           | Timeout =>
             rw [hrec] at hnxt
             have := congrArg UScalar.val hnxt
             change after.send.max.val = after.send.iss.val at this
             omega
           | None | Fast =>
             rw [hrec] at hnxt
             exact h2 (Or.inr ⟨hnxt, hsa⟩)
       case syn_sent =>
         intro st
         have fresh := h.2.1.syn_sent st
         exact { fresh with
           rewound_timeout := fun hlt hnxt => by
             dsimp only [refusedRow, conn.Conn.send] at hnxt
             show after.incarnation.congestion.recovery = .Timeout
             cases hrec : after.incarnation.congestion.recovery with
             | Timeout => rfl
             | None | Fast =>
               rw [hrec] at hnxt
               have hto := fresh.rewound_timeout hlt hnxt
               change after.incarnation.congestion.recovery = .Timeout at hto
               rw [hrec] at hto
               exact hto }
       case timer_resend_cursor =>
         intro four t
         have o := h.2.1.timer_resend_cursor four t
         refine ⟨o.1, fun hlt => ?_⟩
         dsimp only [refusedRow, conn.Conn.send] at hlt
         have t' : after.incarnation.congestion.recovery = .Timeout := t
         rw [t'] at hlt
         exact absurd hlt (Nat.lt_irrefl _)
       case fw1_syn_cong =>
         intro state una
         obtain ⟨base, small⟩ := h.2.1.fw1_syn_cong state una
         refine ⟨⟨base.mss_eq, base.not_fast, base.prev_loss_zero, base.iw_cap⟩, fun loss => ?_⟩
         rcases loss with lost | ⟨next, synAck⟩
         · exact small (.inl lost)
         · dsimp only [refusedRow, conn.Conn.send] at next
           cases mode : after.incarnation.congestion.recovery with
           | Timeout =>
             rw [mode] at next
             have maxEq : after.send.max.val = after.send.iss.val := congrArg UScalar.val next
             have oldNext : after.send.next = after.send.iss :=
               UScalar.eq_of_val_eq (by obtain ⟨lo, hi⟩ := nextBounds; omega)
             exact small (.inr ⟨oldNext, synAck⟩)
           | None | Fast =>
             rw [mode] at next
             exact small (.inr ⟨next, synAck⟩)),
   ⟨h.2.2.1.path_sync, h.2.2.1.mss_path, h.2.2.1.path_floor⟩,
   ⟨h.2.2.2.sack_board, h.2.2.2.sack_right, h.2.2.2.sack_above, h.2.2.2.sack_hist, h.2.2.2.sack_crossed,
    fun four hf hmax => by
      cases hr : after.incarnation.congestion.recovery with
      | Timeout =>
        exact absurd hmax (Nat.not_lt.mpr (hto hr hf))
      | None =>
        have e : (refusedRow after).send.next = after.send.next := by
          show (match after.incarnation.congestion.recovery with
            | .Timeout => after.incarnation.send.max | _ => after.incarnation.send.next) = _
          rw [hr]
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, n2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨n1, by rw [e]; exact n2⟩
      | Fast =>
        rcases h.2.2.2.first_owed four hf hmax with h1 | ⟨n1, -⟩
        · exact Or.inl h1
        · exact absurd hr n1⟩⟩

theorem rowRecords_unsentAfterSent {Bf Rn : Type} {occ : Bool}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    (after : conn.Conn Bf Rn) (inc : Inc Msg)
    (h : RowRecords lwE after inc)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RowRecords lwE (unsentAfterSent occ after) inc := by
  cases occ
  · exact h
  · exact rowRecords_refusedRow after inc h nextBounds (hto rfl)

/-- Full `RecordsInv` preservation across a single-slot `Layer.unsent` `SlotStep`
`row' = unsentAfterSent occ after`,
discharging `RowPathCong` and `RowSackCong` unconditionally and reducing `RowRecovery`,
`RowReads`, and `ReopenKept` on `row'` to `after`. -/
theorem recordsInv_after_unsent {M Bf Rn Rw Ow : Type} {occ : Bool}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s' s'' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row after row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {tx : Tx} {more : SendMore}
    (hrow' : row' = unsentAfterSent occ after)
    (H : SlotStep mem laws s' s'' cs cs' l evs tq at_ row row' init inc
      (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hold : RecordsInv laws s' cs)
    (hcore : SentCorePreserved row after)
    (hpm : after.send_cold.path_mss = row.send_cold.path_mss)
    (hcm : after.congestion.mss = row.congestion.mss)
    (hrec_new : RowRecovery row inc →
      RowRecovery after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hrd_new : RowReads row inc →
      RowReads after (Inc.appendOwn inc [.entry (.sent tx more)]))
    (hkept : ReopenKept row after)
    (hmax : row.send.max.val ≤ after.send.max.val)
    (nextBounds : after.send.iss.val ≤ after.send.next.val ∧ after.send.next.val ≤ after.send.max.val)
    (hfirst : after.resend = .First →
      row.resend = .First ∧ after.send_cold.rxt = row.send_cold.rxt ∧
      after.congestion.recovery = row.congestion.recovery ∧
      after.congestion.mss = row.congestion.mss ∧
      after.send.next = row.send.next ∧ after.send.max = row.send.max ∧
      tx.seg.isSyn = false ∧ ∀ y, retransmits inc.agreed (proj (entries inc.log)) tx.seg y = false)
    (hto : occ = true → after.congestion.recovery = .Timeout → after.resend = .First →
      after.send.max.val ≤ after.send.una.val) :
    RecordsInv laws s'' cs' := by
  subst hrow'
  have hlast : (cs (slotRecordId at_ row)).getLast? = some inc := by
    rw [H.cs_nm]; simp
  obtain ⟨hrec0, hrd0, hp0, hs0⟩ := (hold at_ row H.slot).last inc hlast
  have hrec_after : RowRecords (runsLaw laws) after (Inc.appendOwn inc [.entry (.sent tx more)]) :=
    ⟨hrec_new hrec0, hrd_new hrd0,
      rowPathCong_after_emit hp0 hcore hpm hcm,
      rowSackCong_after_emit hs0 hcore hmax hfirst⟩
  exact recordsInv_after H hold
    (rowRecords_unsentAfterSent after _ hrec_after nextBounds hto)
    hkept

end UnsentEmitEquiv

#print axioms hostLinkMtuZero_not_implied_by_tcpTopInvPlus
#print axioms meetsRfc_pair_hostLinkMtuZero
#print axioms rowMatchesInc_of_toHostLog_eq
#print axioms rowMatchesInc_unsent_of_emit
#print axioms changedRows_unsent_of_emit
#print axioms changedNotBefore_unsent_of_emit
#print axioms changedDue_unsent_of_emit
#print axioms rowRecords_unsentAfterSent
#print axioms recordsInv_after_unsent
end TcpLayerTopTimersRowUnsentCond
