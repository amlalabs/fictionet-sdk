import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersRowEmitResidual
import TcpLayerTopTimersRowUnsentCond
import TcpLayerTopRowsInvPlusHost
import TcpLayerTopRowsInvPlusPrepare
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopCloseCall
import TcpLayerTopCloseAbort
import TcpLayerTopDataUser
import TcpLayerTopCloseSpec
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeSynSentSpecs
import TcpLayerTopHandshakeIcmpSpecs
import TcpLayerTopCloseArriveAckOfSynSpec
import TcpLayerTopCloseArriveAckSpec
import TcpLayerTopCloseArriveSyncSpec
import TcpLayerTopCloseArriveSpec
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopCloseArriveDuePlus

/-! # Inductive Deferred-Origin, ZWP-Probe, and Timer-Resent Invariant (`TcpLayerTopTimersDeferredOriginInv`)

Defines `DeferredTimerRowInv row inc`, `DeferredTimerInv mem s cs`, and
`WithDeferredTimerInv mem laws config key Rel s l h`, proves preservation across the
landed Phase-1..4 step families, discharges `DeferredOriginResidual` and the sound clauses
of `TickRecordSoundResidual`, exports `meetsRfc_pair_deferredTimerInv`, and gives formal
counterexamples for the two genuinely obstructed native transitions (`Layer.unsent` +
`Layer.emit` during `Recovery.Timeout` breaking `TimerResentRange`, and `alive.Conn.zwp_acked`
setting `probe_since = FAR` on an active ZWP row).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopRowsInvPlus
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopTimersChosen (effNow effNow_val canArmDeferredFirst arm_deferred_first_spec)
open TcpLayerTopTimersTickRtoShape (TickRtoBackoff RtoR2Hit)
open TcpLayerTopTimersTickRtoCond (rtoZwp rtoSyn)
open TcpLayerTopTimersTickRtoOk (TimerResentRange timer_resent_range_backoff)
open TcpLayerTopTimersTickDeferredReceipt (synAcked_false_iff_una_eq_iss)
open TcpLayerTopTimersTickResidual (DeferredOriginResidual TickRecordSoundResidual
  backoff_since_lt_far_of_not_zwp deferred_origin_shape_base_of_rowsInvPlus)
open TcpLayerTopTimersRowEmit (SentCorePreserved)
open TcpLayerTopTimersRowEmitResidual (SentPost)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor_timeout)
open TcpLayerTopTimersEmitSent (sent_zwp_spec timerResentEndAfter timerResentEndAfter_covers)
open TcpLayerTopTimersRowUnsentCond (WithHostLinkMtuZero)
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersDeferredOriginInv

section CoreDefs

/-- Minimal inductive row-incarnation invariant tracking deferred handoff ownership,
deferred SYN/ZWP origin state, and timer-retransmission frontier state omitted from
`RowMatchesInc` and `RowRecovery`. -/
structure DeferredTimerRowInv {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  unheld_deferred :
    row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .TimeWait →
    row.send.una = row.send.max → row.timers.retransmit ≠ seq.FAR →
    row.ecn.timer_hold = false → row.retrans.first_handoff = .Deferred
  due_clean :
    row.isn = .Due →
    row.retrans.first_handoff = .None ∧ row.send_cold.timer_resent_end = 0#u64
  syn_prefix_sync :
    ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked
  idle_probe_sync :
    HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
      o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
        if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
        else none)
  flight_probe_sync :
    HasFourTuple row.state → row.send.una.val < row.send.max.val →
    rtoZwp row = true →
    let p := ((deferredRtoOrigin inc.agreed (entries inc.log)).filter
      (fun o => o.seq == UInt32.ofNat row.send.una.val)).bind (·.probe)
    p = none ∨ (row.retrans.probe_since ≠ seq.FAR ∧ p = some row.retrans.probe_since.val)
  resent_end_le_max :
    row.state ≠ .Closed → row.state ≠ .Listen → row.send_cold.timer_resent_end.val ≤ row.send.max.val
  resent_range :
    HasFourTuple row.state → TimerResentRange row inc
  timeout_active_sync :
    HasFourTuple row.state →
    (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat row.send.una.val)).1 =
      (match row.congestion.recovery with | .Timeout => true | _ => false)

/-- Host-level wrapper enforcing `DeferredTimerRowInv` on every live slot's latest incarnation. -/
def DeferredTimerInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    DeferredTimerRowInv row inc

/-- Host-state witness bundle carrying `TcpTopInvPlus` witnesses alongside `DeferredTimerInv`. -/
def DeferredTimerInvWitness {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop :=
  ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInvPlus mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧
    DueInv mem laws s cs l ∧
    DeferredTimerInv mem s cs

/-- Zero-edit `MeetsRfc` relation pairing an arbitrary candidate relation `Rel` with
`DeferredTimerInvWitness`. -/
def WithDeferredTimerInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ DeferredTimerInvWitness mem laws config key s l

end CoreDefs

section PureAndFrameHelpers

/-- `synAcked` only ever transitions `false → true` in `sndStep`. -/
theorem synAcked_sndStep_mono (a : Agreed) (st : SndState) (pe : List Event × Event)
    (h : st.synAcked = true) : (sndStep a st pe).synAcked = true := by
  unfold sndStep
  cases pe.2 with
  | sent _ =>
    dsimp only; split
    · exact h
    · cases st.iss <;> simp only
      · split <;> exact h
      · exact h
  | received r =>
    dsimp only; split
    · simp [h]
    · split <;> exact h
  | _ => exact h

/-- Monotonicity of `synAcked` over `withPrefix` appends. -/
theorem synAcked_append_true (a : Agreed) : ∀ suf p : List Event,
    (sndState a p).synAcked = true → (sndState a (p ++ suf)).synAcked = true := by
  intro suf
  refine List.reverseRecOn suf (fun p h => by simpa using h) ?_
  intro pre e ih p h
  rw [← List.append_assoc, TcpProtoSpec.ZeroWindow.sndState_append]
  exact synAcked_sndStep_mono a _ _ (ih p h)

/-- Prefix reflection: if `synAcked = false` at the full log, it was `false` at every prefix. -/
theorem synAcked_prefix_false (a : Agreed) {pre tr : List (Entry Msg)}
    (hpfx : pre <+: tr) (hfalse : (sndState a (proj tr)).synAcked = false) :
    (sndState a (proj pre)).synAcked = false := by
  obtain ⟨suf, rfl⟩ := hpfx
  rw [TcpLayerTopDataRfc.proj_append] at hfalse
  cases h : (sndState a (proj pre)).synAcked with
  | false => rfl
  | true =>
    have ht := synAcked_append_true a (proj suf) (proj pre) h
    rw [ht] at hfalse
    cases hfalse

/-- Every entry other than `.lowerDeferred`, `.received`, `.wire (.closed _ _)` preserves
`deferredRtoOrigin` on snoc. -/
theorem deferredRtoOrigin_snoc_nonMut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (hne_def : ∀ t y syn, e ≠ .lowerDeferred t y syn)
    (hne_rx : ∀ r m, e ≠ .received r m)
    (hne_cl : ∀ t c, e ≠ .wire (.closed t c)) :
    deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | lowerDeferred t y syn => exact absurd rfl (hne_def t y syn)
  | received r m => exact absurd rfl (hne_rx r m)
  | wire w =>
    cases w with
    | closed t c => exact absurd rfl (hne_cl t c)
    | _ => rfl
  | _ => rfl

/-- Any entry other than `.sent`, `.received`, `.timerExpired`, `.lossDetected` preserves
`timerResentPosition` on snoc. -/
theorem timerResentPosition_snoc_nonMut (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg) (y : UInt32)
    (hne_tx : ∀ x m, e ≠ .sent x m) (hne_rx : ∀ r m, e ≠ .received r m)
    (hne_tm : ∀ t, e ≠ .timerExpired t) (hne_ls : ∀ t z, e ≠ .lossDetected t z) :
    timerResentPosition a (tr ++ [e]) y = timerResentPosition a tr y := by
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases e with
  | sent x m => exact absurd rfl (hne_tx x m)
  | received r m => exact absurd rfl (hne_rx r m)
  | timerExpired t => exact absurd rfl (hne_tm t)
  | lossDetected t z => exact absurd rfl (hne_ls t z)
  | _ => rfl

private theorem prefix_snoc_iff {α : Type} {pre tr : List α} {e : α}
    (h : pre <+: tr ++ [e]) : pre <+: tr ∨ pre = tr ++ [e] := by
  obtain ⟨suf, hs⟩ := h
  cases suf using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil] at hs
    exact Or.inr hs
  | append_singleton suf' _ =>
    rw [← List.append_assoc] at hs
    exact Or.inl ⟨suf', List.append_inj_left' hs rfl⟩

/-- Log entries that mutate neither protocol tx/rx stream nor timer/loss/deferral origin state. -/
def NonTimerProtoMut (e : Entry Msg) : Prop :=
  match e with
  | .sent _ _ | .received _ _ | .timerExpired _ | .lossDetected _ _
  | .lowerDeferred _ _ _ | .wire (.closed _ _) | .wire (.sent _) | .wire (.received _) => False
  | _ => True

private theorem sndStep_nonWireTxRx (a : Agreed) (st : SndState) (p : List Event) (ev : Event)
    (hne1 : ∀ x, ev ≠ .sent x) (hne2 : ∀ r, ev ≠ .received r) :
    sndStep a st (p, ev) = st := by
  unfold sndStep
  cases ev with
  | sent x => exact absurd rfl (hne1 x)
  | received r => exact absurd rfl (hne2 r)
  | _ => rfl

private theorem proj_nonTxRx_synAcked (a : Agreed) (p : List Event) (e : Entry Msg)
    (hne1 : ∀ x m, e ≠ .sent x m) (hne2 : ∀ r m, e ≠ .received r m)
    (hne3 : ∀ x, e ≠ .wire (.sent x)) (hne4 : ∀ r, e ≠ .wire (.received r)) :
    (sndState a (p ++ proj [e])).synAcked = (sndState a p).synAcked := by
  have hev : ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r) := by
    intro ev he
    cases e with
    | sent x m => exact absurd rfl (hne1 x m)
    | received r m => exact absurd rfl (hne2 r m)
    | wire w =>
      simp only [Entry.event?, Option.some.injEq] at he
      subst he
      exact ⟨fun x h => absurd (congrArg Entry.wire h) (hne3 x),
        fun r h => absurd (congrArg Entry.wire h) (hne4 r)⟩
    | user _ u =>
      cases u <;> simp [Entry.event?] at he
      subst he
      exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | _ => simp [Entry.event?] at he
  cases he : e.event? with
  | none => simp [proj, he]
  | some ev =>
    have hproj : proj [e] = [ev] := by simp [proj, he]
    rw [hproj, TcpProtoSpec.ZeroWindow.sndState_append]
    obtain ⟨h1, h2⟩ := hev ev he
    rw [sndStep_nonWireTxRx a (sndState a p) p ev h1 h2]

theorem nonTimerProtoMut_append_deferredOrigin (a : Agreed) :
    ∀ es tr : List (Entry Msg), (∀ e ∈ es, NonTimerProtoMut e) →
      deferredRtoOrigin a (tr ++ es) = deferredRtoOrigin a tr := by
  intro es
  refine List.reverseRecOn es (fun tr _ => by simp) ?_
  intro pre e ih tr h
  rw [← List.append_assoc]
  have he := h e (by simp)
  have hd : deferredRtoOrigin a ((tr ++ pre) ++ [e]) = deferredRtoOrigin a (tr ++ pre) :=
    deferredRtoOrigin_snoc_nonMut a (tr ++ pre) e
      (fun t y syn heq => by rw [heq] at he; exact he)
      (fun r m heq => by rw [heq] at he; exact he)
      (fun t c heq => by rw [heq] at he; exact he)
  rw [hd]
  exact ih tr (fun x hx => h x (by simp [hx]))

theorem nonTimerProtoMut_append_timerResentPosition (a : Agreed) (y : UInt32) :
    ∀ es tr : List (Entry Msg), (∀ e ∈ es, NonTimerProtoMut e) →
      timerResentPosition a (tr ++ es) y = timerResentPosition a tr y := by
  intro es
  refine List.reverseRecOn es (fun tr _ => by simp) ?_
  intro pre e ih tr h
  rw [← List.append_assoc]
  have he := h e (by simp)
  have ht : timerResentPosition a ((tr ++ pre) ++ [e]) y = timerResentPosition a (tr ++ pre) y :=
    timerResentPosition_snoc_nonMut a (tr ++ pre) e y
      (fun x m heq => by rw [heq] at he; exact he)
      (fun r m heq => by rw [heq] at he; exact he)
      (fun t heq => by rw [heq] at he; exact he)
      (fun t z heq => by rw [heq] at he; exact he)
  rw [ht]
  exact ih tr (fun x hx => h x (by simp [hx]))

theorem nonTimerProtoMut_append_synAcked (a : Agreed) :
    ∀ es tr : List (Entry Msg), (∀ e ∈ es, NonTimerProtoMut e) →
      (sndState a (proj (tr ++ es))).synAcked = (sndState a (proj tr)).synAcked := by
  intro es
  refine List.reverseRecOn es (fun tr _ => by simp) ?_
  intro pre e ih tr h
  rw [← List.append_assoc, TcpLayerTopDataRfc.proj_append]
  have he := h e (by simp)
  have hih := ih tr (fun x hx => h x (by simp [hx]))
  have hstep : (sndState a (proj (tr ++ pre) ++ proj [e])).synAcked =
      (sndState a (proj (tr ++ pre))).synAcked :=
    proj_nonTxRx_synAcked a (proj (tr ++ pre)) e
      (fun x m heq => by rw [heq] at he; exact he)
      (fun r m heq => by rw [heq] at he; exact he)
      (fun x heq => by rw [heq] at he; exact he)
      (fun r heq => by rw [heq] at he; exact he)
  rw [hstep, hih]

private theorem syn_prefix_sync_append (a : Agreed) :
    ∀ (es base pre : List (Entry Msg)) (o : DeferredSend),
      (∀ pre0, pre0 <+: base → ∀ o0, deferredRtoOrigin a pre0 = some o0 →
        o0.syn = !(sndState a (proj pre0)).synAcked) →
      (∀ e ∈ es, NonTimerProtoMut e) →
      pre <+: base ++ es →
      deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro es
  refine List.reverseRecOn es ?_ ?_
  · intro base pre o hsync _ hpre ho
    simp only [List.append_nil] at hpre
    exact hsync pre hpre o ho
  · intro preE lastE ih base pre o hsync hes hpre ho
    have hpreE : ∀ x ∈ preE, NonTimerProtoMut x := fun x hx => hes x (by simp [hx])
    have hlastE : NonTimerProtoMut lastE := hes lastE (by simp)
    rw [← List.append_assoc] at hpre
    rcases prefix_snoc_iff hpre with hp | rfl
    · exact ih base pre o hsync hpreE hp ho
    · have hd : deferredRtoOrigin a ((base ++ preE) ++ [lastE]) =
          deferredRtoOrigin a (base ++ preE) :=
        deferredRtoOrigin_snoc_nonMut a _ lastE
          (fun t y syn heq => by rw [heq] at hlastE; exact hlastE)
          (fun r m heq => by rw [heq] at hlastE; exact hlastE)
          (fun t c heq => by rw [heq] at hlastE; exact hlastE)
      rw [hd] at ho
      have hsa : (sndState a (proj ((base ++ preE) ++ [lastE]))).synAcked =
          (sndState a (proj (base ++ preE))).synAcked := by
        simpa using
          nonTimerProtoMut_append_synAcked a [lastE] (base ++ preE)
            (fun x hx => by simp at hx; subst hx; exact hlastE)
      rw [hsa]
      exact ih base (base ++ preE) o hsync hpreE (List.prefix_refl _) ho

/-- Frame / log-preserving transfer of `DeferredTimerRowInv` across steps preserving
send/timer/recovery/handoff fields and appending only `NonTimerProtoMut` entries. -/
theorem deferredTimerRowInv_of_fields {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredTimerRowInv row inc)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, NonTimerProtoMut e)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' inc' := by
  have hdef_eq : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hag, hent]; exact nonTimerProtoMut_append_deferredOrigin inc.agreed es (entries inc.log) hes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 h3 h4 h5 h6
    rw [hfh]
    rw [hst] at h1 h2 h3; rw [hsend] at h4; rw [hret] at h5; rw [hhold] at h6
    exact hinv.unheld_deferred h1 h2 h3 h4 h5 h6
  · intro hdue; rw [hfh, hrend]; rw [hisn] at hdue; exact hinv.due_clean hdue
  · intro pre hpre o ho
    rw [hent] at hpre
    rw [hag] at ho ⊢
    exact syn_prefix_sync_append inc.agreed es (entries inc.log) pre o hinv.syn_prefix_sync hes hpre ho
  · intro hft huna hfh' o ho
    rw [hst] at hft; rw [hsend] at huna; rw [hfh] at hfh'; rw [hprobe]; rw [hdef_eq] at ho
    rw [hsend]
    exact hinv.idle_probe_sync hft huna hfh' o ho
  · intro hft hfl hzwp
    rw [hst] at hft; rw [hsend] at hfl
    have hz0 : rtoZwp row = true := by unfold rtoZwp rtoSyn at hzwp ⊢; rw [← hsend]; exact hzwp
    rw [hdef_eq, hprobe, hsend]
    exact hinv.flight_probe_sync hft hfl hz0
  · intro h1 h2; rw [hrend, hsend]; rw [hst] at h1 h2; exact hinv.resent_end_le_max h1 h2
  · intro hft pos hp1 hp2
    rw [hst] at hft; rw [hsend] at hp1 hp2; rw [hrend, hag, hent]
    rw [nonTimerProtoMut_append_timerResentPosition inc.agreed (UInt32.ofNat pos) es (entries inc.log) hes]
    exact hinv.resent_range hft pos hp1 hp2
  · intro hft
    rw [hst] at hft; rw [hsend, hrec, hag, hent]
    rw [nonTimerProtoMut_append_timerResentPosition inc.agreed (UInt32.ofNat row.send.una.val) es
      (entries inc.log) hes]
    exact hinv.timeout_active_sync hft

/-- Same-incarnation transfer for `DeferredTimerRowInv` without new log entries. -/
theorem deferredTimerRowInv_of_same {Bf Rn : Type} {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} (hinv : DeferredTimerRowInv row inc)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (hret : row'.timers.retransmit = row.timers.retransmit) (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' inc :=
  deferredTimerRowInv_of_fields (es := []) hinv rfl (by simp) (fun _ hx => nomatch hx)
    hst hisn hsend hret hhold hfh hprobe hrend hrec

/-- Fresh connection row with clean `NonTimerProtoMut` log and initial fields satisfies `DeferredTimerRowInv`. -/
theorem deferredTimerRowInv_fresh {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hclean : ∀ e ∈ entries inc.log, NonTimerProtoMut e)
    (hret : row.timers.retransmit = seq.FAR)
    (hfh : row.retrans.first_handoff = .None)
    (hrend : row.send_cold.timer_resent_end = 0#u64)
    (hrec : row.congestion.recovery = .None)
    (huna_max : row.send.una = row.send.max) :
    DeferredTimerRowInv row inc := by
  have hnoDef : ∀ pre, pre <+: entries inc.log → deferredRtoOrigin inc.agreed pre = none := by
    intro pre hpre
    obtain ⟨suf, hs⟩ := hpre
    have hpre_clean : ∀ e ∈ pre, NonTimerProtoMut e := fun e he => hclean e (by rw [← hs]; simp [he])
    have heq : deferredRtoOrigin inc.agreed ([] ++ pre) = deferredRtoOrigin inc.agreed [] :=
      nonTimerProtoMut_append_deferredOrigin inc.agreed pre [] hpre_clean
    simpa [deferredRtoOrigin, prefixes, prefixesAux] using heq
  have htrp : ∀ y, timerResentPosition inc.agreed (entries inc.log) y = (false, false) := by
    intro y
    have heq := nonTimerProtoMut_append_timerResentPosition inc.agreed y (entries inc.log) [] hclean
    simpa [timerResentPosition, prefixes, prefixesAux] using heq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hne _; exact absurd hret hne
  · intro _; exact ⟨hfh, hrend⟩
  · intro pre hpre o ho; rw [hnoDef pre hpre] at ho; cases ho
  · intro _ _ _ o ho; rw [hnoDef _ (List.prefix_refl _)] at ho; cases ho
  · intro _ hlt; rw [huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro _ _; rw [hrend]; exact Nat.zero_le _
  · intro _ pos hp1 hp2; rw [huna_max] at hp1; omega
  · intro _; rw [htrp, hrec]

end PureAndFrameHelpers

section HostAndLifecyclePreservation

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Base (`Tcp.new`):** `DeferredTimerInvWitness` holds vacuously at `Tcp.new`. -/
theorem deferredTimerInv_new
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    DeferredTimerInvWitness mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] := by
  have hPlus := tcp_new_inv_plus hBuf hRuns hRows hOwed config arenas key s₀ start
  obtain ⟨_, _, hRowsP, hNB, hDue⟩ := hPlus.witness
  have hclosed : ∀ i row, SlotSome mem s₀ i row → row.state = .Closed := by
    intro i row hslot
    have hwf := hRowsP.1.slot_wf i row hslot
    cases hst : row.state with
    | Closed => rfl
    | Listen =>
      have ⟨_, inc, _, hrm, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
      have hin := hrm.in_names
      simp [toHostLog, names] at hin
    | _ =>
      have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
      have ⟨inc, _, hrm, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hin := hrm.in_names
      simp [toHostLog, names] at hin
  let csNil : Nat → List (Inc Msg) := fun _ => []
  have hRnil : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog []) csNil := by
    refine ⟨fun _ hm => by simp [toHostLog, names] at hm, ?_⟩
    refine ⟨fun _ _ hi => by simp [toHostLog] at hi,
      ⟨fun _ _ _ hi => by simp [toHostLog] at hi,
       fun _ _ _ _ hi => by simp [toHostLog] at hi⟩,
      fun _ _ _ _ _ hm => by simp [csNil, recordAt, stateOf, current] at hm,
      fun _ _ _ _ _ _ _ _ hi => by simp [toHostLog] at hi,
      fun _ _ _ _ _ _ hm => by simp [csNil, recordAt, stateOf, current] at hm,
      fun _ hm => by simp [toHostLog, names] at hm,
      .nil⟩
  have hrowsNil : RowsInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ csNil [] :=
    { hRowsP.1 with
      gen_mono := fun _ _ _ _ hm => by simp [toHostLog, names] at hm
      reopen_no_syn_data := fun _ hm => by simp [toHostLog, names] at hm
      listen_start_clean := fun _ hm => by simp [toHostLog, names] at hm
      all_syns_ws := fun _ hm => by simp [toHostLog, names] at hm
      slot_wf := fun i row hslot => by
        have hwf := hRowsP.1.slot_wf i row hslot
        have hcl := hclosed i row hslot
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          fun hlis => by { rw [hcl] at hlis; cases hlis },
          fun hft => by { rw [hcl] at hft; exact False.elim hft }⟩
      closed_inc_ended := fun _ hm => by simp [toHostLog, names] at hm
      reopen_saved_sync := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1 }
  have hRowsPNil : RowsInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ csNil [] :=
    ⟨hrowsNil, recordsInv_of_empty hrowsNil⟩
  have hNBNil : NotBeforeInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s₀ csNil [] :=
    { hNB with
      rto_floor := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      persist_floor := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      persist_at_una := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      time_wait_exact := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1 }
  have hDueNil : DueInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ s₀ csNil [] :=
    { hDue with
      owed_conn_replies := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      active_open_syn_due := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      ack_deadline_armed := fun _ _ _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      unacked_rto_armed := fun _ _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      zwp_armed := fun _ _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      fin_queued_progress := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      fin_queued_ready := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      unsent_progress := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1
      pending_report_pullable := fun _ _ _ hact => absurd (hclosed _ _ hact.1) hact.2.1 }
  refine ⟨csNil, hRnil, hRowsPNil, hNBNil, hDueNil, fun _ _ _ _ last => ?_⟩
  cases last

/-- Generic same-rows / same-cs transfer covering `release`, `refused`,
`deferred .Nothing/.Reset`, and non-modifying arrivals (`ProbeDue`, `discarded`, `group`,
`icmp_unmatched`, `ignored`, `closed_port`). -/
theorem deferredTimerInv_of_same_rows_same_cs
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hinv : DeferredTimerInv mem s cs)
    (hslot : ∀ i row, SlotSome mem s' i row → ∃ row0, SlotSome mem s i row0 ∧
      row.generation = row0.generation ∧ row.state = row0.state ∧ row.isn = row0.isn ∧
      row.send = row0.send ∧ row.timers.retransmit = row0.timers.retransmit ∧
      row.ecn.timer_hold = row0.ecn.timer_hold ∧ row.retrans.first_handoff = row0.retrans.first_handoff ∧
      row.retrans.probe_since = row0.retrans.probe_since ∧
      row.send_cold.timer_resent_end = row0.send_cold.timer_resent_end ∧
      row.congestion.recovery = row0.congestion.recovery) :
    DeferredTimerInv mem s' cs := by
  intro i row slot' inc last
  obtain ⟨row0, slot0, hgen, hst, hisn, hsend, hret, hhold, hfh, hpr, hrend, hrec⟩ := hslot i row slot'
  have hid : slotRecordId i row = slotRecordId i row0 := by unfold slotRecordId; rw [hgen]
  rw [hid] at last
  exact deferredTimerRowInv_of_same (hinv i row0 slot0 inc last)
    hst hisn hsend hret hhold hfh hpr hrend hrec

/-- Preservation across `Tcp.clear_deferred` (and `Layer.unblocked`). -/
theorem deferredTimerInv_clear_deferred
    {s : Tcp M Bf Rn Rw Ow} {t' : Rw} {b : Bool} {cs : Nat → List (Inc Msg)}
    (hinv : DeferredTimerInv mem s cs)
    (hiff : ∀ i row', SlotSome mem (TcpLayerTopTimersDeferred.cleared s t') i row' ↔
      ∃ row, SlotSome mem s i row ∧ row' = TcpLayerTopTimersDeferred.walkRow b row) :
    DeferredTimerInv mem (TcpLayerTopTimersDeferred.cleared s t') cs := by
  refine deferredTimerInv_of_same_rows_same_cs hinv fun i row' slot' => ?_
  obtain ⟨row, hrow, rfl⟩ := (hiff i row').mp slot'
  obtain ⟨o, c, heq⟩ := TcpLayerTopTimersDeferred.walkRow_eq b row
  refine ⟨row, hrow, ?_⟩
  rw [heq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `Layer.unblocked` preserves `DeferredTimerInvWitness` (keeping the same witness `cs`). -/
theorem deferredTimerInv_unblocked
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (hw : DeferredTimerInvWitness mem laws config key s l) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h ∧
      DeferredTimerInvWitness mem laws config key s' l := by
  rw [TcpLayerTopTimersDeferred.unblocked_spec]
  split
  · obtain ⟨cs, hR, hRowsP, hNB, hDue, hInv⟩ := hw
    obtain ⟨n, hcnt, _⟩ := hRowsP.1.count_ok
    obtain ⟨t', hcd, _, hiff⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec mem laws.rows s
      (fun _ => ⟨n, hcnt⟩)
    obtain ⟨s', hcd', hPlus', hRowsP', hNB', hDue'⟩ :=
      TcpLayerTopRowsInvPlusPrepare.clear_deferred_keeps_with_reads rel hR hRowsP hNB hDue
    obtain rfl := ok_inj (hcd.symm.trans hcd')
    exact ⟨_, hcd', hPlus'.toRel, cs, hR, hRowsP', hNB', hDue',
      deferredTimerInv_clear_deferred hInv hiff⟩
  · exact ⟨s, rfl, rel, hw⟩

/-- Host-log-neutral step (`release`, `Takes.refused`, `deferred .Nothing`/`.Reset`) preserving
slot records and `cs` preserves `DeferredTimerInvWitness`. -/
theorem deferredTimerInv_of_same_host
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    (hw : DeferredTimerInvWitness mem laws config key s l)
    (hsame : toHostLog (l ++ es) = toHostLog l)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrow_eq : ∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i)
    (hRows_of : ∀ cs, HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog (l ++ es)) cs →
      RowsInvPlus mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      RowsInvPlus mem laws config key s' cs (l ++ es) ∧
      NotBeforeInv mem laws s' cs (l ++ es) ∧
      DueInv mem laws s' cs (l ++ es)) :
    DeferredTimerInvWitness mem laws config key s' (l ++ es) := by
  obtain ⟨cs, hR, hRowsP, hNB, hDue, hInv⟩ := hw
  have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ es)) cs := by
    rw [hsame]; exact hR
  obtain ⟨hRowsP', hNB', hDue'⟩ := hRows_of cs hR' hRowsP hNB hDue
  refine ⟨cs, hR', hRowsP', hNB', hDue', ?_⟩
  refine deferredTimerInv_of_same_rows_same_cs hInv fun i row hs' => ?_
  obtain ⟨n', hn', hlt', hr'⟩ := hs'
  have hn : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n' := hcnt.symm.trans hn'
  have hr : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row) :=
    (hrow_eq i).symm.trans hr'
  exact ⟨row, ⟨n', hn, hlt', hr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Pull (`reports_owed` drain):** popping pending reports keeps `send`, `timers`, `ecn`,
`retrans`, `send_cold`, and `congestion` intact while appending only quiet report entries. -/
theorem deferredTimerRowInv_pull_report {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredTimerRowInv row inc)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, NonTimerProtoMut e)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' inc' :=
  deferredTimerRowInv_of_fields hinv hag hent hes hst hisn hsend hret hhold hfh hprobe hrend hrec

/-- **Host calls (`status` / `set`):** `SettingRecordsKept` and `RowStepOk` keep every field read
by `DeferredTimerRowInv`, while the host call appends only a quiet `.user t uc` entry. -/
theorem deferredTimerRowInv_host_status_or_set {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hinv : DeferredTimerRowInv row inc)
    (hcore : row'.state = row.state ∧ row'.isn = row.isn ∧ row'.send = row.send ∧
      row'.timers.retransmit = row.timers.retransmit ∧ row'.ecn.timer_hold = row.ecn.timer_hold ∧
      row'.retrans.first_handoff = row.retrans.first_handoff ∧
      row'.retrans.probe_since = row.retrans.probe_since ∧
      row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end ∧
      row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' (Inc.appendOwn inc [.entry (.user t uc)]) :=
  deferredTimerRowInv_of_fields (es := [.user t uc]) hinv rfl
    (by rw [TcpLayerTopFrame.appendOwn_entries]; rfl)
    (fun e he => by simp only [List.mem_singleton] at he; subst he; trivial)
    hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2.1 hcore.2.2.2.2.1 hcore.2.2.2.2.2.1
    hcore.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.1 hcore.2.2.2.2.2.2.2.2

/-- **Host calls (`close` / `abort`):** when `Fin::Queued` is entered (`FinWait1` / `LastAck`),
send/timer/handoff/recovery fields stay unchanged and only `.user t uc` is appended. -/
theorem deferredTimerRowInv_host_close_or_abort_queued {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hinv : DeferredTimerRowInv row inc)
    (hntw : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait)
    (hft_imp : HasFourTuple row'.state → HasFourTuple row.state)
    (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' (Inc.appendOwn inc [.entry (.user t uc)]) := by
  have hes : ∀ e ∈ ([.user t uc] : List (Entry Msg)), NonTimerProtoMut e := fun e he => by
    simp only [List.mem_singleton] at he; subst he; trivial
  have hbase : DeferredTimerRowInv { row' with incarnation.state := row.state }
      (Inc.appendOwn inc [.entry (.user t uc)]) :=
    deferredTimerRowInv_of_fields (es := [.user t uc]) hinv rfl
      (by rw [TcpLayerTopFrame.appendOwn_entries]; rfl) hes
      rfl hisn hsend hret hhold hfh hprobe hrend hrec
  refine
    { unheld_deferred := fun _ _ _ huna hret' hhold' =>
        hbase.unheld_deferred hntw.1 hntw.2.1 hntw.2.2 huna hret' hhold'
      due_clean := hbase.due_clean
      syn_prefix_sync := hbase.syn_prefix_sync
      idle_probe_sync := fun hft => hbase.idle_probe_sync (hft_imp hft)
      flight_probe_sync := fun hft => hbase.flight_probe_sync (hft_imp hft)
      resent_end_le_max := fun _ _ => hbase.resent_end_le_max hntw.1 hntw.2.1
      resent_range := fun hft => hbase.resent_range (hft_imp hft)
      timeout_active_sync := fun hft => hbase.timeout_active_sync (hft_imp hft) }

/-- **Host calls (`open_active` / `open_passive`) and fresh incoming `accept_syn` / `reopen`:**
any fresh incarnation whose log has only `NonTimerProtoMut` entries satisfies
`DeferredTimerRowInv` when `timers.retransmit = seq.FAR`, `first_handoff = .None`,
`timer_resent_end = 0`, `congestion.recovery = .None`, and `una = max`. -/
theorem deferredTimerRowInv_fresh_open {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hclean : ∀ e ∈ entries inc'.log, NonTimerProtoMut e)
    (hret : row'.timers.retransmit = seq.FAR)
    (hfh : row'.retrans.first_handoff = .None)
    (hrend : row'.send_cold.timer_resent_end = 0#u64)
    (hrec : row'.congestion.recovery = .None)
    (huna : row'.send.una = row'.send.max) :
    DeferredTimerRowInv row' inc' :=
  deferredTimerRowInv_fresh hclean hret hfh hrend hrec huna

private theorem timerResentPosition_snoc_lowerDeferred (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (y : UInt32) (syn : Bool) (p : UInt32) :
    timerResentPosition a (tr ++ [.lowerDeferred t y syn]) p = timerResentPosition a tr p := by
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **Phase 4 (`Layer.deferred` `.lowerDeferred` on `Prepared.Row at_`):**
when `canArmDeferredFirst row plan = true` at a finite clock `clk ≠ seq.FAR`,
`arm_deferred_first` preserves `DeferredTimerRowInv` across appending
`.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss))`. -/
theorem deferredTimerRowInv_arm_deferred
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row armed : conn.Conn Bf Rn} {plan : output.Plan} {clk : U64} {inc : Inc Msg}
    (hinv : DeferredTimerRowInv row inc)
    (hcan : canArmDeferredFirst row plan = true)
    (hclk_ne : clk ≠ seq.FAR)
    (harm : output.Conn.arm_deferred_first bR bM eR eM row plan clk = ok armed)
    (hflight : earliestOutstanding inc.agreed inc.proto = none)
    (hnoOrigin : deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (hrm : RowMatchesInc lwB lwE l nm row inc)
    (hdue : row.isn ≠ .Due)
    (hsa_iff : (sndState inc.agreed inc.proto).synAcked = false ↔ row.send.una = row.send.iss) :
    let syn := decide (row.send.una = row.send.iss)
    let inc' := Inc.appendOwn inc [.entry (.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) syn)]
    DeferredTimerRowInv armed inc' := by
  have hst_live : row.state ≠ .Closed ∧ row.state ≠ .Listen ∧ row.state ≠ .TimeWait := by
    have hs : (match row.incarnation.state with | .Closed | .Listen | .TimeWait => false | _ => true) = true := by
      simp only [canArmDeferredFirst, Bool.and_eq_true] at hcan
      exact hcan.1.2
    exact ⟨(fun h => by dsimp only [conn.Conn.state] at h; rw [h] at hs; cases hs),
      (fun h => by dsimp only [conn.Conn.state] at h; rw [h] at hs; cases hs),
      (fun h => by dsimp only [conn.Conn.state] at h; rw [h] at hs; cases hs)⟩
  have hft : HasFourTuple row.state := by
    cases h : row.state with
    | Closed => exact absurd h hst_live.1
    | Listen => exact absurd h hst_live.2.1
    | TimeWait => exact absurd h hst_live.2.2
    | _ => simp [HasFourTuple, h]
  have horig := TcpLayerTopTimersChosen.canArmDeferredFirst_origin row plan hcan
  obtain ⟨armed', harm', hcases⟩ :=
    TcpLayerTopTimersChosen.arm_deferred_first_fields bR bM eR eM row plan clk
  obtain rfl := ok_inj (harm'.symm.trans harm)
  rcases hcases with hsame | ⟨_, _, deadline, wake, hdef_eq, _, _⟩
  · rw [hsame] at harm
    have hdef := (TcpLayerTopTimersChosen.arm_deferred_first_count_readback
      bR bM eR eM row row plan clk hcan harm).2.2.2.2.2
    rw [horig.2] at hdef
    cases hdef
  rw [hdef_eq]
  have hlog : entries (Inc.appendOwn inc
      [.entry (.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss)))]).log =
      entries inc.log ++ [.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss))] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hag : (Inc.appendOwn inc
      [.entry (.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss)))]).agreed =
      inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hd_new := deferredRtoOrigin_snoc_lowerDeferred inc.agreed (entries inc.log) clk.val
    (UInt32.ofNat row.send.una.val) (decide (row.send.una = row.send.iss)) hflight hnoOrigin
  have hsa_dec : (!(sndState inc.agreed inc.proto).synAcked) = decide (row.send.una = row.send.iss) := by
    cases hsa : (sndState inc.agreed inc.proto).synAcked with
    | false => simp [hsa_iff.mp hsa]
    | true =>
      have hne : row.send.una ≠ row.send.iss := fun heq => by
        have hf := hsa_iff.mpr heq; rw [hsa] at hf; cases hf
      simp [hne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _; rfl
  · intro hdue'
    exact absurd hdue' hdue
  · intro pre hpre o ho
    rw [hlog] at hpre
    rw [hag] at ho
    rw [hag]
    rcases prefix_snoc_iff hpre with hp | rfl
    · exact hinv.syn_prefix_sync pre hp o ho
    · rw [hd_new] at ho; obtain rfl := Option.some.inj ho
      rw [proj_snoc_lowerDeferred]
      change (!(sndState inc.agreed (proj (entries inc.log))).synAcked) = _ at hsa_dec
      exact hsa_dec.symm
  · intro _ _ _ o ho
    rw [hag, hlog, hd_new] at ho
    obtain rfl := Option.some.inj ho
    dsimp only [conn.Conn.send, conn.Conn.retrans]
    by_cases hnotSyn : row.send.una = row.send.iss
    · have hsa_f : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsa_iff.mpr hnotSyn
      have hzw_f : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false := by
        unfold zeroWindowRegime; simp [hsa_f]
      rw [hzw_f]
      dsimp only [conn.Conn.send] at hnotSyn
      simp [hnotSyn]
    · have hzw_iff := TcpLayerTopTimersTickDeferredReceipt.zeroWindowRegime_iff_window_zero
        hrm hft hst_live.2.2 hiss_una horig.1 hnotSyn
      by_cases hw : row.send.window = 0#u64
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = true := hzw_iff.mpr hw
        rw [hzw]
        dsimp only [conn.Conn.send] at hnotSyn hw
        have hnotSyn_b : (row.incarnation.send.una != row.incarnation.send.iss) = true := bne_iff_ne.mpr hnotSyn
        simp [hnotSyn, hnotSyn_b, hw, hclk_ne]
      · have hzw : zeroWindowRegime inc.agreed (proj (entries inc.log)) = false := by
          cases h : zeroWindowRegime inc.agreed inc.proto with
          | false => exact h
          | true => exact absurd (hzw_iff.mp h) hw
        rw [hzw]
        dsimp only [conn.Conn.send] at hw
        simp [hw]
  · intro _ hlt; change row.send.una.val < row.send.max.val at hlt
    rw [horig.1] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro h1 h2; exact hinv.resent_end_le_max h1 h2
  · intro _ pos hp1 hp2
    have horig1 : row.send.una = row.send.max := horig.1
    change row.send.una.val ≤ pos at hp1
    change pos < row.send.max.val at hp2
    rw [horig1] at hp1
    omega
  · intro hft0
    rw [hag, hlog]
    change (timerResentPosition inc.agreed
      (entries inc.log ++ [.lowerDeferred clk.val (UInt32.ofNat row.send.una.val) _])
      (UInt32.ofNat row.send.una.val)).1 = _
    rw [timerResentPosition_snoc_lowerDeferred]
    exact hinv.timeout_active_sync hft0

end HostAndLifecyclePreservation

section Phase4AndArrivePreservation

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem backoffRest_nonTimerProtoMut (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    ∀ e ∈ (TcpLayerTopTimersTickRtoRmiLog.backoffRest t cong cr na rep : List (Entry Msg)),
      NonTimerProtoMut e := by
  intro e he
  rcases TcpLayerTopTimersTickRtoRmiLog.restKind_of_mem he with ⟨c, rfl⟩ | rfl | rfl | rfl <;> trivial

/-- **Phase 4 (`TickCalm`):** a calm row tick updates only `now` / delayed-ACK / idle timers,
leaving every field read by `DeferredTimerRowInv` intact under the same `inc`. -/
theorem deferredTimerRowInv_tick_calm {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : DeferredTimerRowInv row inc)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv row' inc :=
  deferredTimerRowInv_of_same hinv hst hisn hsend hret hhold hfh hprobe hrend hrec

/-- **Phase 4 (`TickEcnRelease` with `first_handoff = .None`):** clearing `ecn.timer_hold`
disarms `timers.retransmit := seq.FAR` and appends `.timerExpired now.val` while
`una = max` (`earliestOutstanding = none`), preserving `DeferredTimerRowInv`. -/
theorem deferredTimerRowInv_tick_ecn_release {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {t : Nat}
    (hinv : DeferredTimerRowInv row inc)
    (huna_max : row.send.una = row.send.max)
    (hflight_none : earliestOutstanding inc.agreed inc.proto = none)
    (hret : row'.timers.retransmit = seq.FAR)
    (hfh : row'.retrans.first_handoff = .None)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn) (hsend : row'.send = row.send)
    (_hprobe : row'.retrans.probe_since = row.retrans.probe_since)
    (hrend : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : row'.congestion.recovery = row.congestion.recovery)
    (hnotTo : row.congestion.recovery ≠ .Timeout) :
    DeferredTimerRowInv row' (Inc.appendOwn inc [.entry (.timerExpired t)]) := by
  have hag : (Inc.appendOwn inc [.entry (.timerExpired t)]).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc [.entry (.timerExpired t)]).log =
      entries inc.log ++ [.timerExpired t] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.timerExpired t]) =
      deferredRtoOrigin inc.agreed (entries inc.log) :=
    deferredRtoOrigin_snoc_nonMut inc.agreed _ _ (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ hne _; exact absurd hret hne
  · intro hdue; rw [hfh, hrend]; rw [hisn] at hdue; exact ⟨rfl, (hinv.due_clean hdue).2⟩
  · intro pre hpre o ho
    rw [hlog] at hpre
    rw [hag] at ho
    rw [hag]
    rcases prefix_snoc_iff hpre with hp | rfl
    · exact hinv.syn_prefix_sync pre hp o ho
    · rw [hdef_eq] at ho
      have hsa : (sndState inc.agreed (proj (entries inc.log ++ [.timerExpired t]))).synAcked =
          (sndState inc.agreed (proj (entries inc.log))).synAcked := by
        rw [TcpLayerTopDataRfc.proj_append]
        exact proj_nonTxRx_synAcked inc.agreed (proj (entries inc.log)) (.timerExpired t)
          (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h) (fun _ h => by cases h)
      rw [hsa]
      exact hinv.syn_prefix_sync _ (List.prefix_refl _) o ho
  · intro _ _ hfh' _; rw [hfh] at hfh'; cases hfh'
  · intro _ hlt; rw [hsend, huna_max] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro h1 h2; rw [hrend, hsend]; rw [hst] at h1 h2; exact hinv.resent_end_le_max h1 h2
  · intro _ pos hp1 hp2; rw [hsend, huna_max] at hp1; rw [hsend] at hp2; omega
  · intro _
    rw [hag, hlog, hsend, hrec]
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_timerExpired]
    have hnone : (earliestOutstanding inc.agreed (proj (entries inc.log))).isSome = false := by
      change (earliestOutstanding inc.agreed inc.proto).isSome = false
      rw [hflight_none]; rfl
    have hmatch : (match row.congestion.recovery with | .Timeout => true | _ => false) = false := by
      cases hc : row.congestion.recovery <;> simp [hc] at hnotTo ⊢
    simp [hnone, hmatch]

/-- **Phase 4 (`TickRtoBackoff`):** an ordinary backoff (`una < max`, four-tuple) preserves
`DeferredTimerRowInv` across `rtoBackoffEntries t cong cr na rep`. -/
theorem deferredTimerRowInv_tick_backoff
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {r row : conn.Conn Bf Rn} {inc : Inc Msg}
    {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (hinv : DeferredTimerRowInv r inc)
    (hrm : RowMatchesInc lwB lwE l nm r inc)
    (hft : HasFourTuple r.state) (hntw : r.state ≠ .TimeWait)
    (hiss_una : r.send.iss.val ≤ r.send.una.val)
    (hflight : r.send.una.val < r.send.max.val)
    (hfirst : earliestOutstanding inc.agreed inc.proto = some (UInt32.ofNat r.send.una.val))
    (hst : row.state = r.state) (hisn : row.isn = r.isn)
    (hsend_una : row.send.una = r.send.una) (hsend_iss : row.send.iss = r.send.iss)
    (hsend_max : row.send.max = r.send.max) (hsend_win : row.send.window = r.send.window)
    (hfh : row.retrans.first_handoff = r.retrans.first_handoff)
    (hprobe : row.retrans.probe_since = r.retrans.probe_since)
    (hrend : row.send_cold.timer_resent_end = r.send_cold.timer_resent_end)
    (hrec : row.congestion.recovery = if rtoZwp r then .None else .Timeout) :
    let after := Inc.appendOwn inc
      ((TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)).map Ev.entry)
    DeferredTimerRowInv row after := by
  intro after
  have hag : after.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries after.log = entries inc.log ++
      (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)) := by
    change entries (Inc.appendOwn inc _).log = _
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hrest_nt : ∀ e ∈ TcpLayerTopTimersTickRtoRmiLog.backoffRest t cong cr na rep,
      NonTimerProtoMut e := backoffRest_nonTimerProtoMut t cong cr na rep
  have hbk_nt : ∀ e ∈ (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)),
      e = .timerExpired t ∨ NonTimerProtoMut e := fun e he => by
    rcases TcpLayerTopTimersTickRtoRmiLog.mem_backoff he with rfl | hk
    · exact Or.inl rfl
    · exact Or.inr (by
        rcases hk with ⟨c, rfl⟩ | rfl | rfl | rfl <;> trivial)
  have hdef_all : deferredRtoOrigin after.agreed (entries after.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hag, hlog, TcpLayerTopTimersTickRtoRmiLog.append_backoff_eq,
      nonTimerProtoMut_append_deferredOrigin inc.agreed _ _ hrest_nt]
    exact deferredRtoOrigin_snoc_nonMut inc.agreed _ _ (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hzw : zeroWindowRegime inc.agreed inc.proto = rtoZwp r :=
    TcpLayerTopTimersTickRecordInputs.zeroWindowRegime_eq_rtoZwp hrm hft hntw hiss_una hflight
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ huna; exfalso
    rw [hsend_una, hsend_max] at huna; rw [huna] at hflight; exact Nat.lt_irrefl _ hflight
  · intro hdue; rw [hfh, hrend]; rw [hisn] at hdue; exact hinv.due_clean hdue
  · intro pre hpre o ho
    rw [hlog] at hpre
    rw [hag] at ho
    rw [hag]
    rw [TcpLayerTopTimersTickRtoRmiLog.rtoBackoffEntries_eq] at hpre
    obtain ⟨suf, hs⟩ := hpre
    by_cases hlen : pre.length ≤ (entries inc.log).length
    · have hp_base : pre <+: entries inc.log := by
        have htake : pre = (entries inc.log).take pre.length := by
          have h1 := congrArg (List.take pre.length) hs
          have h2 : (pre ++ suf).take pre.length = pre := by simp
          rw [h2, List.take_append_of_le_length hlen] at h1
          exact h1
        rw [htake]; exact List.take_prefix _ _
      exact hinv.syn_prefix_sync pre hp_base o ho
    · have hgt : (entries inc.log).length < pre.length := Nat.lt_of_not_ge hlen
      have ⟨preTail, hpre_eq, hpt_pfx⟩ :
          ∃ preTail, pre = entries inc.log ++ preTail ∧
            preTail <+: Entry.timerExpired t :: TcpLayerTopTimersTickRtoRmiLog.backoffRest t cong cr na rep := by
        refine ⟨pre.drop (entries inc.log).length, ?_, ⟨suf, ?_⟩⟩
        · have h1 := congrArg (List.take (entries inc.log).length) hs
          rw [List.take_append_of_le_length (Nat.le_of_lt hgt), List.take_left] at h1
          have h2 := List.take_append_drop (entries inc.log).length pre
          rw [h1] at h2
          exact h2.symm
        · have h1 := congrArg (List.drop (entries inc.log).length) hs
          rw [List.drop_append_of_le_length (Nat.le_of_lt hgt), List.drop_left] at h1
          exact h1
      rw [hpre_eq] at ho ⊢
      obtain ⟨s2, hs2⟩ := hpt_pfx
      have hnot : ∀ b ∈ preTail,
          (∀ x m, b ≠ .sent x m) ∧ (∀ r0 m, b ≠ .received r0 m) ∧
          (∀ x, b ≠ .wire (.sent x)) ∧ (∀ r0, b ≠ .wire (.received r0)) ∧
          (∀ t0 y syn, b ≠ .lowerDeferred t0 y syn) ∧ (∀ t0 c, b ≠ .wire (.closed t0 c)) := by
        intro b hb
        have hb_all : b ∈ (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)) := by
          rw [TcpLayerTopTimersTickRtoRmiLog.rtoBackoffEntries_eq, ← hs2]; simp [hb]
        rcases hbk_nt b hb_all with rfl | hnt
        · exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
            (fun _ h => by cases h), (fun _ h => by cases h),
            (fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩
        · exact ⟨fun x m heq => by rw [heq] at hnt; exact hnt,
            fun r0 m heq => by rw [heq] at hnt; exact hnt,
            fun x heq => by rw [heq] at hnt; exact hnt,
            fun r0 heq => by rw [heq] at hnt; exact hnt,
            fun t0 y syn heq => by rw [heq] at hnt; exact hnt,
            fun t0 c heq => by rw [heq] at hnt; exact hnt⟩
      have hd_same : ∀ bs tr0 : List (Entry Msg),
          (∀ b ∈ bs, (∀ t0 y syn, b ≠ .lowerDeferred t0 y syn) ∧
            (∀ r0 m, b ≠ .received r0 m) ∧ (∀ t0 c, b ≠ .wire (.closed t0 c))) →
          deferredRtoOrigin inc.agreed (tr0 ++ bs) = deferredRtoOrigin inc.agreed tr0 := by
        intro bs
        refine List.reverseRecOn bs (fun _ _ => by simp) ?_
        intro preB eB ihB tr0 hbB
        rw [← List.append_assoc]
        have heB := hbB eB (by simp)
        rw [deferredRtoOrigin_snoc_nonMut inc.agreed _ eB heB.1 heB.2.1 heB.2.2]
        exact ihB tr0 (fun z hz => hbB z (by simp [hz]))
      have hsa_same : ∀ bs tr0 : List (Entry Msg),
          (∀ b ∈ bs, (∀ x m, b ≠ .sent x m) ∧ (∀ r0 m, b ≠ .received r0 m) ∧
            (∀ x, b ≠ .wire (.sent x)) ∧ (∀ r0, b ≠ .wire (.received r0))) →
          (sndState inc.agreed (proj (tr0 ++ bs))).synAcked =
            (sndState inc.agreed (proj tr0)).synAcked := by
        intro bs
        refine List.reverseRecOn bs (fun _ _ => by simp) ?_
        intro preB eB ihB tr0 hbB
        rw [← List.append_assoc, TcpLayerTopDataRfc.proj_append]
        have heB := hbB eB (by simp)
        have hihB := ihB tr0 (fun z hz => hbB z (by simp [hz]))
        rw [proj_nonTxRx_synAcked inc.agreed (proj (tr0 ++ preB)) eB heB.1 heB.2.1 heB.2.2.1 heB.2.2.2, hihB]
      rw [hd_same preTail (entries inc.log) (fun b hb =>
        ⟨(hnot b hb).2.2.2.2.1, (hnot b hb).2.1, (hnot b hb).2.2.2.2.2⟩)] at ho
      rw [hsa_same preTail (entries inc.log) (fun b hb =>
        ⟨(hnot b hb).1, (hnot b hb).2.1, (hnot b hb).2.2.1, (hnot b hb).2.2.2.1⟩)]
      exact hinv.syn_prefix_sync (entries inc.log) (List.prefix_refl _) o ho
  · intro _ huna; exfalso; rw [hsend_una, hsend_max] at huna; rw [huna] at hflight; exact Nat.lt_irrefl _ hflight
  · intro _ _ hzwp
    have hz0 : rtoZwp r = true := by unfold rtoZwp rtoSyn at hzwp ⊢; rw [← hsend_una, ← hsend_iss, ← hsend_win]; exact hzwp
    rw [hdef_all, hsend_una, hprobe]
    exact hinv.flight_probe_sync hft hflight hz0
  · intro h1 h2; rw [hrend, hsend_max]; rw [hst] at h1 h2; exact hinv.resent_end_le_max h1 h2
  · intro _
    exact timer_resent_range_backoff (hinv.resent_range hft) hsend_una hsend_max hrend t cong cr na rep
  · intro _
    rw [hag, hlog, TcpLayerTopTimersTickRtoRmiLog.append_backoff_eq,
      nonTimerProtoMut_append_timerResentPosition inc.agreed _ _ _ hrest_nt,
      TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_timerExpired, hsend_una, hrec]
    change ((earliestOutstanding inc.agreed inc.proto).isSome &&
      !zeroWindowRegime inc.agreed inc.proto) =
      (match if rtoZwp r then congestion.Recovery.None else congestion.Recovery.Timeout with
       | .Timeout => true | _ => false)
    rw [hfirst, hzw]
    cases hz : rtoZwp r <;> simp [hz]

/-- **Phase 4 (`seat_syn_iss`):** seating ISS while `row.isn = .Due` keeps `first_handoff = .None`
and `timer_resent_end = 0#u64` (by `hinv.due_clean`) and collapses `una = max = start`. -/
theorem deferredTimerRowInv_seat_syn_iss {row seatedNow : conn.Conn Bf Rn} {inc : Inc Msg}
    {start : U64}
    (hinv : DeferredTimerRowInv row inc)
    (hdue : row.isn = .Due)
    (huna_max0 : row.send.una = row.send.max)
    (hst : seatedNow.state = row.state)
    (hisn : seatedNow.isn = .Seated)
    (hsuna : seatedNow.send.una = start) (hsmax : seatedNow.send.max = start)
    (hret : seatedNow.timers.retransmit = row.timers.retransmit)
    (hhold : seatedNow.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : seatedNow.retrans.first_handoff = row.retrans.first_handoff)
    (hrend : seatedNow.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : seatedNow.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv seatedNow inc := by
  have ⟨hfh0, hrend0⟩ := hinv.due_clean hdue
  refine ⟨?_, ?_, hinv.syn_prefix_sync, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 h3 _ h5 h6
    rw [hst] at h1 h2 h3; rw [hret] at h5; rw [hhold] at h6
    exfalso
    have hd := hinv.unheld_deferred h1 h2 h3 huna_max0 h5 h6
    rw [hd] at hfh0; cases hfh0
  · intro hdue'; rw [hisn] at hdue'; cases hdue'
  · intro _ _ hfh' _; rw [hfh, hfh0] at hfh'; cases hfh'
  · intro _ hlt; rw [hsuna, hsmax] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · intro _ _; rw [hrend, hrend0]; exact Nat.zero_le _
  · intro _ pos hp1 hp2; rw [hsuna] at hp1; rw [hsmax] at hp2; omega
  · intro hft
    rw [hst] at hft
    have hact0 := hinv.timeout_active_sync hft
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_active_independent inc.agreed (entries inc.log)
      (UInt32.ofNat seatedNow.send.una.val) (UInt32.ofNat row.send.una.val), hact0, hrec]

/-- **Phase 4 (`restart_after_idle`):** only updates `congestion.cwnd` and `cc`, keeping
`congestion.recovery` and all timer/send/handoff fields intact and appending quiet `.congestion`. -/
theorem deferredTimerRowInv_restart_after_idle {row restarted : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredTimerRowInv row inc)
    (hag : inc'.agreed = inc.agreed)
    (hent : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, NonTimerProtoMut e)
    (hst : restarted.state = row.state) (hisn : restarted.isn = row.isn) (hsend : restarted.send = row.send)
    (hret : restarted.timers.retransmit = row.timers.retransmit)
    (hhold : restarted.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : restarted.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : restarted.retrans.probe_since = row.retrans.probe_since)
    (hrend : restarted.send_cold.timer_resent_end = row.send_cold.timer_resent_end)
    (hrec : restarted.congestion.recovery = row.congestion.recovery) :
    DeferredTimerRowInv restarted inc' :=
  deferredTimerRowInv_of_fields hinv hag hent hes hst hisn hsend hret hhold hfh hprobe hrend hrec

/-- **Phase 4 (`Layer.emit` / `output.Conn.sent`):** preserves `DeferredTimerRowInv` across any
emitted segment `tx`, isolating for `TimerResentRange` only the contiguous-timeout resend guard
(`row.congestion.recovery = .Timeout → ... → plan.seq.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val`). -/
theorem deferredTimerRowInv_emit
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn} {built : output.Built} {clk endSeq : U64}
    {inc : Inc Msg} {tx : Tx} {m : SendMore}
    (hinv : DeferredTimerRowInv row inc)
    (hcore : SentCorePreserved row row')
    (hpost : SentPost lwB row row' built clk endSeq)
    (hcur : SentCursor row built.plan row' endSeq)
    (htimeout : row.congestion.recovery = .Timeout → row'.send_cold.timer_resent_end.val =
      timerResentEndAfter row.send_cold row.send.una built.plan.seq row.send.max endSeq
        row.send.window (built.plan.flags &&& arrive.SYN) true)
    (hmax_le_una_of_empty : endSeq = built.plan.seq → row'.send.max = row.send.max)
    (hfh_kept_empty : endSeq = built.plan.seq → row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe_kept : row.retrans.probe_since ≠ seq.FAR ∨ endSeq = built.plan.seq →
      row'.retrans.probe_since = row.retrans.probe_since)
    (hdue_no_occ : row.isn = .Due → endSeq = built.plan.seq)
    (huna_le_max : row.send.una.val ≤ row.send.max.val)
    (hseq_ge_una : row.send.una.val ≤ built.plan.seq.val)
    (hplan_le_end : built.plan.seq.val ≤ endSeq.val)
    (hcontiguous_timeout : row.congestion.recovery = .Timeout →
      built.plan.seq.val < row.send.max.val → built.plan.seq.val < endSeq.val →
      (0 < row.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8) →
      built.plan.seq.val ≤ max row.send.una.val row.send_cold.timer_resent_end.val)
    (hrec_handoff : row.send.una = row.send.max → row.retrans.first_handoff = .None →
      deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (hout_before : ∀ pos, row.send.una.val ≤ pos → pos < row'.send.max.val →
      row.send.max.val ≤ pos → (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 = false)
    (hretrans_iff : ∀ pos, row.send.una.val ≤ pos → pos < row'.send.max.val →
      (retransmits inc.agreed inc.proto tx.seg (UInt32.ofNat pos) &&
        (!zeroWindowRegime inc.agreed inc.proto || tx.seg.header.flags.syn)) =
      decide (built.plan.seq.val < row.send.max.val ∧ built.plan.seq.val < endSeq.val ∧
        (0 < row.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8) ∧
        built.plan.seq.val ≤ pos ∧ pos < min endSeq.val row.send.max.val)) :
    let inc' := Inc.appendOwn inc [.entry (.sent tx m)]
    DeferredTimerRowInv row' inc' := by
  intro inc'
  have hag : inc'.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries inc'.log = entries inc.log ++ [.sent tx m] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hdef_eq : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hag, hlog]
    exact deferredRtoOrigin_snoc_nonMut inc.agreed _ (.sent tx m)
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hsyn_no_ack : (sndState inc.agreed (proj (entries inc.log ++ [.sent tx m]))).synAcked =
      (sndState inc.agreed (proj (entries inc.log))).synAcked := by
    have hproj : (proj ([Entry.sent tx m] : List (Entry Msg)) : List Event) = [Event.sent tx] := rfl
    rw [TcpLayerTopDataRfc.proj_append, hproj, TcpProtoSpec.ZeroWindow.sndState_append]
    unfold sndStep
    dsimp only; split
    · rfl
    · cases (sndState inc.agreed (proj (entries inc.log))).iss
      all_goals simp only
      all_goals try split
      all_goals rfl
  have hrend_nonTo : row.congestion.recovery ≠ .Timeout →
      row'.send_cold.timer_resent_end.val = row.send_cold.timer_resent_end.val := by
    intro hne
    rw [hcur.resent_end]
    split
    · cases hc : row.incarnation.congestion.recovery with
      | Timeout => exact absurd hc hne
      | _ => unfold timerResentEndAfter; simp
    · rfl
  have hst_from : ∀ h1 : row'.state ≠ .Closed, ∀ h2 : row'.state ≠ .Listen,
      row.state ≠ .Closed ∧ row.state ≠ .Listen := by
    intro h1 h2
    have hst := hpost.state_eq
    dsimp only [conn.Conn.state] at h1 h2 hst ⊢
    split at hst
    · constructor
      · intro hcl; rw [hcl] at hst; exact h1 hst
      · intro hl; rw [hl] at hst; exact h2 hst
    · rw [← hst]; exact ⟨h1, h2⟩
  have hft_imp : HasFourTuple row'.state → HasFourTuple row.state := by
    intro hft
    have hst := hpost.state_eq
    dsimp only [conn.Conn.state] at hft hst ⊢
    split at hst
    · cases h : row.incarnation.state <;> simp [h] at hst <;> rw [hst] at hft <;> simp [HasFourTuple, h] at hft ⊢
    · rw [← hst]; exact hft
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1 h2 h3 huna' hret' hhold'
    by_cases hempty : endSeq = built.plan.seq
    · have hntw : row.state ≠ .TimeWait := by
        intro htw
        have hst := hpost.state_eq
        dsimp only [conn.Conn.state] at h3 htw hst
        rw [htw] at hst
        split at hst <;> (try simp at hst) <;> exact h3 hst
      have ⟨h10, h20⟩ := hst_from h1 h2
      have huna0 : row.send.una = row.send.max := by
        rw [← hcur.una, ← hmax_le_una_of_empty hempty]; exact huna'
      have hret0 : row.timers.retransmit ≠ seq.FAR := by
        rw [← hpost.retransmit_kept_empty hempty]; exact hret'
      rw [hfh_kept_empty hempty]
      exact hinv.unheld_deferred h10 h20 hntw huna0 hret0 (by
        cases h : row.ecn.timer_hold with | false => rfl | true => exact absurd h (by
          intro ht; have := hpost.ecn_hold_kept (Or.inl hempty); rw [ht, hhold'] at this; cases this))
    · exfalso
      have hlt_end : built.plan.seq.val < endSeq.val :=
        Nat.lt_of_le_of_ne hplan_le_end (fun h => hempty (UScalar.eq_of_val_eq h.symm))
      have hmax_gt : row'.send.una.val < row'.send.max.val := by
        rw [hcur.una, hcur.max_val]
        exact lt_max_iff.mpr (Or.inl (Nat.lt_of_le_of_lt hseq_ge_una hlt_end))
      rw [huna'] at hmax_gt
      exact Nat.lt_irrefl _ hmax_gt
  · intro hdue'
    have hdue0 : row.isn = .Due := hcore.isn_eq.symm.trans hdue'
    have hempty := hdue_no_occ hdue0
    rw [hfh_kept_empty hempty]
    have hrend' : row'.send_cold.timer_resent_end = row.send_cold.timer_resent_end := by
      apply UScalar.eq_of_val_eq
      by_cases hto : row.congestion.recovery = .Timeout
      · rw [htimeout hto, hempty, TcpLayerTopTimersEmitSent.timerResentEndAfter_empty]
      · exact hrend_nonTo hto
    rw [hrend']
    exact hinv.due_clean hdue0
  · intro pre hpre o ho
    rw [hlog] at hpre
    rw [hag] at ho
    rw [hag]
    rcases prefix_snoc_iff hpre with hp | rfl
    · exact hinv.syn_prefix_sync pre hp o ho
    · have hd0 : deferredRtoOrigin inc.agreed (entries inc.log ++ [.sent tx m]) =
          deferredRtoOrigin inc.agreed (entries inc.log) :=
        deferredRtoOrigin_snoc_nonMut inc.agreed _ (.sent tx m)
          (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      rw [hd0] at ho
      rw [hsyn_no_ack]
      exact hinv.syn_prefix_sync _ (List.prefix_refl _) o ho
  · intro hft' huna' hfh' o ho
    rw [hdef_eq] at ho
    by_cases hempty : endSeq = built.plan.seq
    · have hhold0 : row'.send.una = row.send.una := hcur.una
      have hmax0 : row'.send.max = row.send.max := hmax_le_una_of_empty hempty
      have huna0 : row.send.una = row.send.max := by rw [← hhold0, ← hmax0]; exact huna'
      have hfh0 : row.retrans.first_handoff = .Deferred := by rw [← hfh_kept_empty hempty]; exact hfh'
      have h0 := hinv.idle_probe_sync (hft_imp hft') huna0 hfh0 o ho
      have hpr_eq := hprobe_kept (Or.inr hempty)
      rw [h0, hcur.una, hcore.send_iss_eq, hcur.window, hpr_eq]
    · exfalso
      have hlt_end : built.plan.seq.val < endSeq.val :=
        Nat.lt_of_le_of_ne hplan_le_end (fun h => hempty (UScalar.eq_of_val_eq h.symm))
      have hmax_gt : row'.send.una.val < row'.send.max.val := by
        rw [hcur.una, hcur.max_val]
        exact lt_max_iff.mpr (Or.inl (Nat.lt_of_le_of_lt hseq_ge_una hlt_end))
      rw [huna'] at hmax_gt
      exact Nat.lt_irrefl _ hmax_gt
  · intro hft' hfl' hzwp'
    rw [hdef_eq, hcur.una]
    have hft0 := hft_imp hft'
    have hzwp0 : rtoZwp row = true := by
      unfold rtoZwp rtoSyn at hzwp' ⊢
      rw [← hcur.una, ← hcore.send_iss_eq, ← hcur.window]
      exact hzwp'
    by_cases hfl0 : row.send.una.val < row.send.max.val
    · rcases hinv.flight_probe_sync hft0 hfl0 hzwp0 with hnone | ⟨hp0, hsome⟩
      · exact Or.inl hnone
      · right; rw [hprobe_kept (Or.inl hp0)]; exact ⟨hp0, hsome⟩
    · have huna0 : row.send.una = row.send.max := by
        apply UScalar.eq_of_val_eq
        have hge : row.send.max.val ≤ row.send.una.val := Nat.le_of_not_lt hfl0
        omega
      cases hfh0 : row.retrans.first_handoff with
      | None => left; rw [hrec_handoff huna0 hfh0]; rfl
      | Deferred =>
        have hd_cases := fun o ho => hinv.idle_probe_sync hft0 huna0 hfh0 o ho
        cases hd : deferredRtoOrigin inc.agreed (entries inc.log) with
        | none => left; rfl
        | some o =>
          have hpr := hd_cases o hd
          have hcond : row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 := by
            unfold rtoZwp rtoSyn at hzwp0
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
              beq_iff_eq] at hzwp0
            exact hzwp0
          have hif : (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
              if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
              else none) =
              if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val :=
            ite_eq_left hcond
          rw [hif] at hpr
          by_cases hseq : (o.seq == UInt32.ofNat row.send.una.val) = true
          · by_cases hp0 : row.retrans.probe_since = seq.FAR
            · simp [hp0] at hpr
              left; simp [Option.filter, hseq, hpr]
            · rw [ite_eq_right hp0] at hpr
              right; refine ⟨by rw [hprobe_kept (Or.inl hp0)]; exact hp0, ?_⟩
              simp [Option.filter, hseq, hpr, hprobe_kept (Or.inl hp0)]
          · have hsf : (o.seq == UInt32.ofNat row.send.una.val) = false := Bool.eq_false_iff.mpr hseq
            left; simp [Option.filter, hsf]
  · intro h1 h2
    have ⟨h10, h20⟩ := hst_from h1 h2
    have hle0 := hinv.resent_end_le_max h10 h20
    rw [hcur.max_val]
    by_cases hto : row.congestion.recovery = .Timeout
    · rw [htimeout hto]
      unfold timerResentEndAfter
      split
      · exact Nat.max_le.mpr ⟨Nat.le_trans hle0 (Nat.le_max_right _ _),
          Nat.le_trans (Nat.min_le_right _ _) (Nat.le_max_right _ _)⟩
      · exact Nat.le_trans hle0 (Nat.le_max_right _ _)
    · rw [hrend_nonTo hto]
      exact Nat.le_trans hle0 (Nat.le_max_right _ _)
  · intro hft' pos hp1 hp2
    have hft0 := hft_imp hft'
    rw [hcur.una] at hp1
    rw [hag, hlog, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent]
    dsimp only
    have hr_iff : (retransmits inc.agreed (proj (entries inc.log)) tx.seg (UInt32.ofNat pos) &&
        (!zeroWindowRegime inc.agreed (proj (entries inc.log)) || tx.seg.header.flags.syn)) =
        decide (built.plan.seq.val < row.send.max.val ∧ built.plan.seq.val < endSeq.val ∧
          (0 < row.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8) ∧
          built.plan.seq.val ≤ pos ∧ pos < min endSeq.val row.send.max.val) :=
      hretrans_iff pos hp1 hp2
    by_cases hto : row.congestion.recovery = .Timeout
    · have hact_eq : (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).1 = true := by
        rw [TcpLayerTopDataProcRetransObs.timerResentPosition_active_independent _ _ _ (UInt32.ofNat row.send.una.val)]
        rw [hinv.timeout_active_sync hft0, hto]
      rw [htimeout hto, hact_eq]
      by_cases hprev : pos < row.send.max.val
      · have hold := hinv.resent_range hft0 pos hp1 hprev
        rw [hold]
        simp only [Bool.true_and]
        rw [hr_iff]
        have hcov := timerResentEndAfter_covers row.send_cold row.send.una built.plan.seq row.send.max
          endSeq row.send.window (built.plan.flags &&& arrive.SYN) true pos hp1 hprev
        cases hlt : decide (pos < timerResentEndAfter row.send_cold row.send.una built.plan.seq
            row.send.max endSeq row.send.window (built.plan.flags &&& arrive.SYN) true)
        · have hnf : ¬ pos < timerResentEndAfter row.send_cold row.send.una built.plan.seq
              row.send.max endSeq row.send.window (built.plan.flags &&& arrive.SYN) true :=
            decide_eq_false_iff_not.mp hlt
          have hiff := mt hcov.mpr hnf
          push Not at hiff
          have h1 : decide (pos < row.send_cold.timer_resent_end.val) = false :=
            decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge hiff.1)
          rw [h1]; simp only [Bool.false_or, Bool.true_and]
          by_cases hc : built.plan.seq.val < row.send.max.val ∧ built.plan.seq.val < endSeq.val ∧
              (0 < row.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8) ∧
              built.plan.seq.val ≤ pos ∧ pos < min endSeq.val row.send.max.val
          · exfalso
            have hadj := hcontiguous_timeout hto hc.1 hc.2.1 hc.2.2.1
            have hge := hiff.2 rfl hc.1 hc.2.1 hc.2.2.1 hadj hc.2.2.2.1
            exact Nat.not_lt_of_ge hge (Nat.lt_of_lt_of_le hc.2.2.2.2 (Nat.min_le_left _ _))
          · exact decide_eq_false_iff_not.mpr hc
        · have hpos : pos < timerResentEndAfter row.send_cold row.send.una built.plan.seq
              row.send.max endSeq row.send.window (built.plan.flags &&& arrive.SYN) true :=
            decide_eq_true_eq.mp hlt
          rcases hcov.mp hpos with h1 | ⟨_, hc1, hc2, hc3, _, hc4, hc5⟩
          · simp [h1]
          · have htrue : decide (built.plan.seq.val < row.send.max.val ∧ built.plan.seq.val < endSeq.val ∧
                (0 < row.send.window.val ∨ (built.plan.flags &&& arrive.SYN) ≠ 0#u8) ∧
                built.plan.seq.val ≤ pos ∧ pos < min endSeq.val row.send.max.val) = true :=
              decide_eq_true_eq.mpr ⟨hc1, hc2, hc3, hc4, Nat.lt_min.mpr ⟨hc5, hprev⟩⟩
            rw [htrue, Bool.or_true]
      · have hge_max : row.send.max.val ≤ pos := Nat.le_of_not_lt hprev
        have h10 := hst_from (fun hcl => by simp [HasFourTuple, hcl] at hft')
          (fun hl => by simp [HasFourTuple, hl] at hft')
        have hle_max := hinv.resent_end_le_max h10.1 h10.2
        have hfalse_old : (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 = false :=
          hout_before pos hp1 hp2 hge_max
        have hfalse_new : decide (pos < timerResentEndAfter row.send_cold row.send.una built.plan.seq
            row.send.max endSeq row.send.window (built.plan.flags &&& arrive.SYN) true) = false := by
          unfold timerResentEndAfter; split
          · simp only [decide_eq_false_iff_not, not_lt, max_le_iff]
            exact ⟨Nat.le_trans hle_max hge_max, Nat.le_trans (Nat.min_le_right _ _) hge_max⟩
          · simp only [decide_eq_false_iff_not, not_lt]; exact Nat.le_trans hle_max hge_max
        rw [hfalse_old, hfalse_new]
        simp only [Bool.false_or, Bool.true_and]
        rw [hr_iff]
        simp only [Bool.false_or, Bool.true_and, decide_eq_false_iff_not, not_and]
        intro _ _ _ _ hmin; exact absurd (Nat.lt_of_lt_of_le hmin (Nat.min_le_right _ _)) hprev
    · have hact_eq : (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).1 = false := by
        rw [TcpLayerTopDataProcRetransObs.timerResentPosition_active_independent _ _ _ (UInt32.ofNat row.send.una.val)]
        rw [hinv.timeout_active_sync hft0]
        cases hc : row.congestion.recovery <;> simp [hc] at hto ⊢
      rw [hrend_nonTo hto, hact_eq]
      simp only [Bool.false_and, Bool.or_false]
      by_cases hprev : pos < row.send.max.val
      · exact hinv.resent_range hft0 pos hp1 hprev
      · have hge_max : row.send.max.val ≤ pos := Nat.le_of_not_lt hprev
        have h10 := hst_from (fun hcl => by simp [HasFourTuple, hcl] at hft')
          (fun hl => by simp [HasFourTuple, hl] at hft')
        have hle_max := hinv.resent_end_le_max h10.1 h10.2
        have hfalse_new : decide (pos < row.send_cold.timer_resent_end.val) = false := by
          simp only [decide_eq_false_iff_not, not_lt]; exact Nat.le_trans hle_max hge_max
        rw [hfalse_new]
        exact hout_before pos hp1 hp2 hge_max
  · intro hft'
    have hft0 := hft_imp hft'
    rw [hag, hlog, TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_sent, hcur.una, hcur.recovery]
    exact hinv.timeout_active_sync hft0

/-- **Phase 4 (`Layer.unsent`):** restoring `send_cold.timer_resent_end := row.send_cold.timer_resent_end`
preserves all non-`resent_range` fields of `DeferredTimerRowInv` unconditionally, and preserves full
`DeferredTimerRowInv` outside active `Recovery.Timeout` retransmission. -/
theorem deferredTimerRowInv_unsent
    {row after row' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredTimerRowInv row inc)
    (hrow' : row' = { after with incarnation.send_cold :=
      { after.incarnation.send_cold with timer_resent_end := row.send_cold.timer_resent_end } })
    (hes : ∀ e ∈ es, NonTimerProtoMut e)
    (hrec : after.congestion.recovery = row.congestion.recovery)
    (hisn : after.isn = row.isn)
    (huna : after.send.una = row.send.una)
    (hiss : after.send.iss = row.send.iss)
    (hmax_ge : row.send.max.val ≤ after.send.max.val)
    (hwin : after.send.window = row.send.window)
    (hout_before : ∀ pos, row.send.una.val ≤ pos → pos < after.send.max.val →
      row.send.max.val ≤ pos → (timerResentPosition inc.agreed (entries inc.log) (UInt32.ofNat pos)).2 = false)
    (hft_imp : HasFourTuple row'.state → HasFourTuple row.state)
    (hst_from : row'.state ≠ .Closed → row'.state ≠ .Listen → row.state ≠ .Closed ∧ row.state ≠ .Listen)
    (hunheld : row'.state ≠ .Closed → row'.state ≠ .Listen → row'.state ≠ .TimeWait →
      row'.send.una = row'.send.max → row'.timers.retransmit ≠ seq.FAR → row'.ecn.timer_hold = false →
      row'.retrans.first_handoff = .Deferred)
    (hdue_keep : row.isn = .Due → after.retrans.first_handoff = row.retrans.first_handoff)
    (hidle_keep : row'.send.una = row'.send.max → row'.retrans.first_handoff = .Deferred →
      after.send.max = row.send.max ∧ after.retrans.first_handoff = row.retrans.first_handoff ∧
      after.retrans.probe_since = row.retrans.probe_since)
    (huna_le_max : row.send.una.val ≤ row.send.max.val)
    (hrec_handoff : row.send.una = row.send.max → row.retrans.first_handoff = .None →
      deferredRtoOrigin inc.agreed (entries inc.log) = none)
    (hprobe_kept : row.retrans.probe_since ≠ seq.FAR → after.retrans.probe_since = row.retrans.probe_since) :
    let inc' := Inc.appendOwn inc (es.map Ev.entry)
    DeferredTimerRowInv row' inc' := by
  intro inc'
  have hag : inc'.agreed = inc.agreed := TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries inc'.log = entries inc.log ++ es := by
    change entries (Inc.appendOwn inc (es.map Ev.entry)).log = _
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hdef_eq : deferredRtoOrigin inc'.agreed (entries inc'.log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hag, hlog]; exact nonTimerProtoMut_append_deferredOrigin inc.agreed es (entries inc.log) hes
  refine ⟨hunheld, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hdue'
    have hdue0 : row.isn = .Due := by rw [hrow'] at hdue'; exact hisn ▸ hdue'
    have ⟨hf0, hr0⟩ := hinv.due_clean hdue0
    rw [hrow']; exact ⟨(hdue_keep hdue0).trans hf0, hr0⟩
  · intro pre hpre o ho
    rw [hlog] at hpre
    rw [hag] at ho ⊢
    exact syn_prefix_sync_append inc.agreed es (entries inc.log) pre o hinv.syn_prefix_sync hes hpre ho
  · intro hft' huna' hfh' o ho
    rw [hdef_eq] at ho
    obtain ⟨hmax0, hfh_same, hpr0⟩ := hidle_keep huna' hfh'
    have huna0 : row.send.una = row.send.max := by
      rw [hrow'] at huna'; rw [← huna, ← hmax0]; exact huna'
    have hfh0 : row.retrans.first_handoff = .Deferred := by
      rw [hrow'] at hfh'; exact hfh_same.symm.trans hfh'
    rw [hrow'] at huna' ⊢
    rw [huna, hiss, hwin, hpr0]
    exact hinv.idle_probe_sync (hft_imp hft') huna0 hfh0 o ho
  · intro hft' hfl' hzwp'
    have hft0 := hft_imp hft'
    rw [hdef_eq]
    rw [hrow'] at hfl' hzwp' ⊢
    have hzwp0 : rtoZwp row = true := by
      unfold rtoZwp rtoSyn at hzwp' ⊢; rw [← huna, ← hiss, ← hwin]; exact hzwp'
    by_cases hfl0 : row.send.una.val < row.send.max.val
    · rcases hinv.flight_probe_sync hft0 hfl0 hzwp0 with hnone | ⟨hp0, hsome⟩
      · left; rw [huna]; exact hnone
      · right; rw [huna, hprobe_kept hp0]; exact ⟨hp0, hsome⟩
    · have huna0 : row.send.una = row.send.max := by
        apply UScalar.eq_of_val_eq
        have hge : row.send.max.val ≤ row.send.una.val := Nat.le_of_not_lt hfl0
        omega
      cases hfh0 : row.retrans.first_handoff with
      | None => left; rw [hrec_handoff huna0 hfh0]; rfl
      | Deferred =>
        have hd_cases := fun o ho => hinv.idle_probe_sync hft0 huna0 hfh0 o ho
        cases hd : deferredRtoOrigin inc.agreed (entries inc.log) with
        | none => left; rfl
        | some o =>
          have hpr := hd_cases o hd
          have hcond : row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 := by
            unfold rtoZwp rtoSyn at hzwp0
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
              beq_iff_eq] at hzwp0
            exact hzwp0
          have hif : (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
              if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
              else none) =
              if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val := by
            simp [hcond]
          rw [hif] at hpr
          by_cases hseq : (o.seq == UInt32.ofNat row.send.una.val) = true
          · by_cases hp0 : row.retrans.probe_since = seq.FAR
            · simp [hp0] at hpr
              left; rw [huna]; simp [Option.filter, hseq, hpr]
            · simp [hp0] at hpr
              dsimp only [conn.Conn.retrans]
              right; refine ⟨by rw [hprobe_kept hp0]; exact hp0, ?_⟩
              rw [huna]; simp [Option.filter, hseq, hpr, hprobe_kept hp0]
          · have hsf : (o.seq == UInt32.ofNat row.send.una.val) = false := Bool.eq_false_iff.mpr hseq
            left; rw [huna]; simp [Option.filter, hsf]
  · intro h1 h2
    obtain ⟨h10, h20⟩ := hst_from h1 h2
    rw [hrow']; exact Nat.le_trans (hinv.resent_end_le_max h10 h20) hmax_ge
  · intro hft' pos hp1 hp2
    have hft0 := hft_imp hft'
    rw [hrow'] at hp1 hp2 ⊢
    rw [huna] at hp1
    rw [hag, hlog, nonTimerProtoMut_append_timerResentPosition inc.agreed (UInt32.ofNat pos) _ _ hes]
    by_cases hprev : pos < row.send.max.val
    · exact hinv.resent_range hft0 pos hp1 hprev
    · have hge := Nat.le_of_not_lt hprev
      have h10 := hst_from (fun hcl => by simp [HasFourTuple, hcl] at hft')
        (fun hl => by simp [HasFourTuple, hl] at hft')
      have hle_max := hinv.resent_end_le_max h10.1 h10.2
      rw [hout_before pos hp1 hp2 hge, decide_eq_false_iff_not.mpr (Nat.not_lt_of_ge (Nat.le_trans hle_max hge))]
  · intro hft'
    have hft0 := hft_imp hft'
    rw [hrow']
    rw [hag, hlog, nonTimerProtoMut_append_timerResentPosition inc.agreed _ _ _ hes,
      huna, hrec, hinv.timeout_active_sync hft0]

/-- **Non-modifying arrivals:** `ProbeDue`, discarded segments, group-destination frames,
unmatched ICMP errors, ignored arrivals, and closed-port drops preserve `DeferredTimerInv`. -/
theorem deferredTimerInv_arrive_non_modifying
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hinv : DeferredTimerInv mem s cs)
    (hs_rows : s'.rows = s.rows) :
    DeferredTimerInv mem s' cs :=
  deferredTimerInv_of_same_rows_same_cs hinv fun i row slot' => by
    obtain ⟨n, hn, hlt, hr⟩ := slot'
    rw [hs_rows] at hn hr
    exact ⟨row, ⟨n, hn, hlt, hr⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Phase4AndArrivePreservation

section ResidualDischargesAndPairing

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

private theorem ne_closed_ne_listen_of_ft {st : conn.State} (hft : HasFourTuple st) :
    st ≠ .Closed ∧ st ≠ .Listen :=
  ⟨TcpLayerTopTimersTickCalmIdle.ne_closed_of_ft hft,
   TcpLayerTopTimersTickCalmIdle.ne_listen_of_ft hft⟩

/-- **Verbatim `DeferredOriginResidual` discharge** from `DeferredTimerInv`, `TcpTopRel`,
`HostReads`, `RowsInvPlus`, and finite clock `s.clock.val < seq.FAR.val`. -/
theorem deferredOriginResidual_of_inv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hclk : s.clock.val < seq.FAR.val)
    (hinv : DeferredTimerInv mem s cs)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    DeferredOriginResidual row inc := by
  have hi := hinv i row slot inc last
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro four una hret hhold
    by_cases htw : row.state = .TimeWait
    · have rmi := (TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four last).2.2.2
      exact absurd (rmi.tw_retransmit_clear htw) hret
    · obtain ⟨hnc, hnl⟩ := ne_closed_ne_listen_of_ft four
      exact hi.unheld_deferred hnc hnl htw una hret hhold
  · intro four una hdef o ho
    obtain ⟨issUna, _, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four last
    obtain ⟨net0, _, _, htr⟩ := (reads.1 (slotRecordId i row) rmi.in_names).2.2.2.2.2.2.2.2 inc
      (List.mem_of_getLast? last)
    have hsyn_iff := synAcked_false_iff_una_eq_iss rmi four issUna una htr
    have hsyn_pre := hi.syn_prefix_sync (entries inc.log) (List.prefix_refl _) o ho
    refine ⟨?_, hi.idle_probe_sync four una hdef o ho⟩
    rw [hsyn_pre]
    cases hsa : (sndState inc.agreed inc.proto).synAcked with
    | false =>
      have hsa' : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := hsa
      simp [hsa', hsyn_iff.mp hsa]
    | true =>
      have hsa' : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := hsa
      have hne : row.send.una ≠ row.send.iss := fun h => by
        have hf := hsyn_iff.mpr h; rw [hsa] at hf; cases hf
      simp [hsa', hne]
  · intro four una hdef
    exact (deferred_origin_shape_base_of_rowsInvPlus rel rowsPlus slot last four una hdef).2 hclk
  · intro four unaIss pre hpre _ origin horig
    obtain ⟨issUna, unaMax, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four last
    have hsa_end : (sndState inc.agreed inc.proto).synAcked = false := by
      by_cases hum : row.send.una = row.send.max
      · obtain ⟨net0, _, _, htr⟩ := (reads.1 (slotRecordId i row) rmi.in_names).2.2.2.2.2.2.2.2 inc
          (List.mem_of_getLast? last)
        exact (synAcked_false_iff_una_eq_iss rmi four issUna hum htr).mpr unaIss
      · have hlt : row.send.una.val < row.send.max.val := by
          have hle : row.send.una.val ≤ row.send.max.val := unaMax
          exact Nat.lt_of_le_of_ne hle (fun heq => hum (UScalar.eq_of_val_eq heq))
        exact (TcpLayerTopTimersTickRtoCond.synAcked_false_iff rmi four issUna hlt).mpr unaIss
    have hsa_pre := synAcked_prefix_false inc.agreed hpre hsa_end
    rw [hi.syn_prefix_sync pre hpre origin horig, hsa_pre]
    rfl

/-- Assemble `TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts` directly from
`DeferredTimerInv` under a finite host clock `s.clock.val < seq.FAR.val`. -/
theorem deferredOriginFacts_of_inv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hclk : s.clock.val < seq.FAR.val)
    (hinv : DeferredTimerInv mem s cs)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i row)
    (last : (cs (slotRecordId i row)).getLast? = some inc) :
    TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts row inc :=
  TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus rel rowsPlus slot last
    (deferredOriginResidual_of_inv rel reads rowsPlus hclk hinv slot last)

/-- **Sound `TickRecordSoundResidual` discharge** from `DeferredTimerInv`: discharges all
five sound clauses (`resent_range`, `non_zwp_una_since_ne_far`, `deferred_probe_sync`, and
both halves of `deferred_syn_sync`) while explicitly isolating the three obstructed leaves
(`zwpFinite`, `r2Guarded`, `r2Logs`). -/
theorem tickRecordSoundResidual_of_inv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) {i : Usize} {r : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key s l h)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hclk : s.clock.val < seq.FAR.val)
    (hinv : DeferredTimerInv mem s cs)
    (slot : SlotSome mem s i r)
    (zwpFinite : TickRtoBackoff r (effNow s now) → rtoZwp r = true → r.retrans.probe_since ≠ seq.FAR)
    (r2Guarded : RtoR2Hit r (effNow s now) → HasFourTuple r.state ∧ r.send.una.val < r.send.max.val)
    (r2Logs : RtoR2Hit r (effNow s now) →
      ∀ l', TcpLayerTopTimersTickCloseR2.R2RetryMatches laws l' i r (effNow s now)) :
    TickRecordSoundResidual laws cs i r (effNow s now) where
  resent_range := fun branch _ inc hcs =>
    (hinv i r slot inc (by simp [hcs])).resent_range
      (TcpLayerTopTimersTickRecordInputs.hasFourTuple_of_wake_lt_far rowsPlus.rows slot branch.2.1.2)
  zwp_probe_since_ne_far := zwpFinite
  non_zwp_una_since_ne_far := fun branch hzwp => by
    have hlt := backoff_since_lt_far_of_not_zwp rel rowsPlus.rows slot now branch hclk hzwp
    have hs : TcpLayerTopTimersTickRtoCond.rtoSince r = r.retrans.una_since := by
      unfold TcpLayerTopTimersTickRtoCond.rtoSince; rw [hzwp]; rfl
    intro heq
    rw [hs, heq] at hlt
    exact Nat.lt_irrefl _ hlt
  deferred_probe_sync := fun branch _ inc hcs hzwp =>
    (hinv i r slot inc (by simp [hcs])).flight_probe_sync
      (TcpLayerTopTimersTickRecordInputs.hasFourTuple_of_wake_lt_far rowsPlus.rows slot branch.2.1.2)
      branch.2.2.2.2.1 hzwp
  deferred_syn_sync := fun branch _ inc hcs => by
    have hlast : (cs (slotRecordId i r)).getLast? = some inc := by simp [hcs]
    have four := TcpLayerTopTimersTickRecordInputs.hasFourTuple_of_wake_lt_far
      rowsPlus.rows slot branch.2.1.2
    have flight := branch.2.2.2.2.1
    obtain ⟨issUna, _, _, rmi⟩ := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot four hlast
    have hi := hinv i r slot inc hlast
    have hsyn_iff := TcpLayerTopTimersTickRtoCond.synAcked_false_iff rmi four issUna flight
    refine ⟨?_, ?_⟩
    · intro hany
      cases ho : deferredRtoOrigin inc.agreed (entries inc.log) with
      | none => simp [ho] at hany
      | some o =>
        simp only [ho, Option.any_some] at hany
        have hsync := hi.syn_prefix_sync (entries inc.log) (List.prefix_refl _) o ho
        rw [hany] at hsync
        have hf : (sndState inc.agreed inc.proto).synAcked = false := by
          cases h : (sndState inc.agreed inc.proto).synAcked with
          | false => rfl
          | true =>
            have h' : (sndState inc.agreed (proj (entries inc.log))).synAcked = true := h
            rw [h'] at hsync
            cases hsync
        exact hsyn_iff.mp hf
    · intro unaIss pre hpre _ origin horig
      have hf_end : (sndState inc.agreed inc.proto).synAcked = false := hsyn_iff.mpr unaIss
      have hf_pre := synAcked_prefix_false inc.agreed hpre hf_end
      rw [hi.syn_prefix_sync pre hpre origin horig, hf_pre]
      rfl
  r2_guarded := r2Guarded
  r2_all_logs := r2Logs

/-- **Zero-edit `MeetsRfc` pairing combinator (`meetsRfc_pair_deferredTimerInv`)**: pairs any
candidate relation `Rel` with `DeferredTimerInvWitness` from `Tcp.new` across every
`MeetsRfc` obligation without editing `TcpLayerTopInv.lean`. Automatically constructs the base
at `Tcp.new` (`deferredTimerInv_new`) and threads `Layer.unblocked` (`deferredTimerInv_unblocked`
whenever `Rel` preserves `TcpTopRel`). -/
theorem meetsRfc_pair_deferredTimerInv
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (hInit : Rel s₀ [] [])
    (hToRel : ∀ {s l h}, Rel s l h → TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h)
    (hKept : ∀ {s l h}, Rel s l h →
      Kept (tcpHostForm config.receive_bytes key) tcpReading l h)
    (hArrive : ∀ {s l h} (now : U64) (b : Bl),
      WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s l h →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands tcpBack b a ∧
        ((∃ es, (a ≠ .Held → WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen m r (fun _ _ => True)
            (WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel)
            s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
            WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s'' (l ++ es ++ es')
              (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ OwesPrepare m s now ∧
          r.controlOnly l (tcpReading.below (downs h) (.record b)) ∧
          ∃ es, WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))))
    (hCall : ∀ {s l h} (now : U64) (q : HostQ),
      WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s l h →
      let r := tcpHostForm config.receive_bytes key
      ∃ x s' es, (tcpHostApi mem).call s now q = ok (x, s') ∧
        WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s' (l ++ es)
          (h ++ [.above (.call q), .up (.answer x)]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))
    (hPull : ∀ {s l h} (now : U64),
      WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s l h →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ p s' es, m.pull s now = ok (p, s') ∧
        WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s' (l ++ es) (h ++ pulled p) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
        ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
          WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))
    (hPrepare : ∀ {s l h} (now : U64),
      WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s l h →
      let m := tcpTakes mem
      let r := tcpHostForm config.receive_bytes key
      ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
        WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s' (l ++ es) h ∧
        r.At (r.clock l now) es ∧
        (∀ hd, o = some hd →
          hd.len.val ≤ maxIpPayload ∧ True ∧
          OnTime r l es (r.clock l now) (r.clock l now) ∧
          (∀ out : Slice U8, out.length = hd.len.val →
            ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
              out'.length = hd.len.val ∧
              WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s'' (l ++ es ++ es')
                (h ++ [.down (.unit hd.requested out'.val)]) ∧
              r.At (r.clock (l ++ es) now) es' ∧
              OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∀ f : Nr, ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s'' (l ++ es ++ es')
              (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
          (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
            WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s'' (l ++ es ++ es') h ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
        (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
          ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
            (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
              ¬ r.Due (l ++ es) (r.clock l now)) ∧
            ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
              r.Recoverable (l ++ es) (r.latest (l ++ es)) → r.Finished (l ++ es))))
    (hUnblocked : ∀ {s s' l h}, Rel s l h → (tcpTakes mem).LayerInst.unblocked s = ok s' → Rel s' l h)
    (hWake : ∀ {s l h}, Rel s l h →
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
    WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel s₀ [] [] ∧
    MeetsRfc (tcpTakes mem) (tcpHostApi mem)
      (tcpHostForm config.receive_bytes key) tcpReading maxIpPayload tcpBack (fun _ _ => True)
      (WithDeferredTimerInv mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key Rel) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  refine ⟨⟨hInit, deferredTimerInv_new hBuf hRuns hRows hOwed arenas s₀ start⟩, ?_⟩
  refine
    { kept := fun ⟨hr, _⟩ => hKept hr
      arrive := fun now b hW => hArrive now b hW
      call := fun now q _ hW => hCall now q hW
      pull := fun now hW => hPull now hW
      header := fun rq _ => nomatch rq
      want := fun _ rq _ => nomatch rq
      prepare := fun now hW => hPrepare now hW
      unblocked := fun ⟨hr, hw⟩ => by
        obtain ⟨s', hu, _, hw'⟩ := deferredTimerInv_unblocked (laws := laws) (hToRel hr) hw
        exact ⟨s', hu, hUnblocked hr hu, hw'⟩
      wake := fun ⟨hr, _⟩ => hWake hr
      progress := by
        obtain ⟨rank, burst, p1, p2, p3, p4, p5, p6⟩ := hProgress
        exact ⟨rank, burst,
          fun now s' ⟨hr, _⟩ => p1 now s' hr,
          fun now s' ⟨hr, _⟩ => p2 now s' hr,
          fun now s' ⟨hr, _⟩ => p3 now s' hr,
          fun now s' s'' w ⟨hr, _⟩ => p4 now s' s'' w hr,
          fun now hd s' out s'' out' ⟨hr, _⟩ => p5 now hd s' out s'' out' hr,
          fun now hd s' f s'' ⟨hr, _⟩ => p6 now hd s' f s'' hr⟩ }

end ResidualDischargesAndPairing

section ObstructionCounterexamples

private def exCong : congestion.Congestion :=
  { cwnd := 1460#u64
    ssthresh := seq.FAR
    mss := conn.DEFAULT_MSS_V4
    duplicate_acks := 0#u64
    recovery := congestion.Recovery.Timeout
    round_end := seq.CYCLE
    recover := seq.CYCLE
    repair := congestion.Repair.Partial }

private def exRtt : fictionet_core.rtt.Tcp :=
  { estimate := none
    rto := 1000#u128
    backoffs := 0#u8
    short_syn_timeout := false }

private def exConn (st : conn.State) (iss una nxt smax win unaSince probeSince ret wake : U64)
    (fh : conn.FirstHandoff) (resentEnd : U64) (rec : congestion.Recovery) : conn.Conn Unit Unit :=
  { incarnation :=
      { state := st
        ack_owed := false
        idle := conn.Idle.Off
        resend := conn.Resend.No
        keep_alive_owed := conn.KeepAlive.No
        ts_recent := 0#u32
        cold_mask := conn.COLD_TX
        has_rx_ack_window := false
        last_rx_ack_window := 0#u16
        last_ack_sent := seq.CYCLE
        last_send := 0#u64
        ends := conn.NO_ENDS
        tx_base_sum := 0#u64
        tx_max_len := 0#usize
        agreed :=
          { send_mss := conn.DEFAULT_MSS_V4
            receive_mss := conn.MSS_V4
            send_shift := 0#u8
            receive_shift := 0#u8
            stamps := conn.Stamps.Off
            scaling := conn.Scaling.Off
            sack := conn.Sack.Off
            ecn := conn.Ecn.Off }
        timers := { conn.Timers.NONE with retransmit := ret, wake := wake }
        send :=
          { conn.Sending.EMPTY with
            iss := iss
            una := una
            next := nxt
            max := smax
            window := win }
        recv := conn.Receiving.EMPTY
        congestion := { exCong with recovery := rec }
        rtt := exRtt
        rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
        opened := conn.Opened.Active
        isn := conn.Isn.Seated
        probes_unanswered := 0#u8
        probe_answered := conn.Answered.No
        last_heard := 0#u64
        keep_alive_from := 0#u64
        outstanding_since := 0#u64
        keep_alive_at := seq.FAR
        user_timeout_at := seq.FAR
        soft_error := none
        retrans :=
          { conn.RetransLimits.DEFAULT with
            una_since := unaSince
            probe_since := probeSince
            retransmissions := 0#u8
            first_handoff := fh }
        karn := conn.KarnRtt.OFF
        challenge := conn.ChallengeLimit.DEFAULT
        ecn := conn.EcnState.OFF
        send_cold := { conn.SendCold.EMPTY with timer_resent_end := resentEnd }
        recv_cold := conn.RecvCold.EMPTY
        cc := conn.Cc.DEFAULT
        tw_at_far := false }
    settings := conn.Settings.DEFAULT
    owes := false
    changed := false
    now := 0#u64
    bound := conn.Bound.Any
    reset := conn.Reset.None
    generation := 1#u64
    reports := conn.Reports.EMPTY
    reopen := conn.ReopenState.NONE
    sacked := { rows := (), len := 0#usize, dropped := 0#u64 }
    send_buffer := { storage := (), start := 0#usize, len := 0#usize }
    recv_buffer := { storage := (), start := 0#usize, len := 0#usize }
    early := { rows := (), len := 0#usize, dropped := 0#u64 } }

/-- **Obstruction 1 (`Layer.unsent` + `Layer.emit` during `Recovery.Timeout` breaks
`TimerResentRange`):** starting in `Recovery.Timeout` with `una = 100`, `next = 100`, `max = 102`,
`window = 1000`, `timer_resent_end = 100`, a `Layer.unsent` on `[100, 101)` restores
`timer_resent_end := 100` while advancing `send.next := 101` (logging no `.sent`); a subsequent
`Layer.emit` on `[101, 102)` appends `.sent` (making `(timerResentPosition ... 101).2 = true`),
yet `timerResentEndAfter` sees `plan.seq (101) > max una tracked_end (100)` and leaves
`timer_resent_end = 100`, falsifying `TimerResentRange`. -/
theorem timerResentRange_unsent_timeout_counterexample :
    let row0 := exConn conn.State.Established 99#u64 100#u64 100#u64 102#u64 1000#u64
      50#u64 seq.FAR 1050#u64 1050#u64 conn.FirstHandoff.None 100#u64 congestion.Recovery.Timeout
    let trackedAfterEmit := timerResentEndAfter row0.send_cold row0.send.una 101#u64 row0.send.max
      102#u64 row0.send.window 0#u8 true
    let a : Agreed := { sendMss := 1460, rcvShift := 0, sndShift := 0, tsOk := false }
    let mkFlags : Bool → Bool → Flags := fun s ak =>
      { cwr := false, ece := false, urg := false, ack := ak,
        psh := false, rst := false, syn := s, fin := false }
    let mkHdr : UInt16 → UInt16 → UInt32 → UInt32 → Flags → Header := fun sp dp sq ak fl =>
      { srcPort := sp, dstPort := dp, seq := sq, ack := ak, dataOffset := 5, reserved := 0,
        flags := fl, window := 1000, checksum := 0, urgent := 0 }
    let synSeg : Segment := { header := mkHdr 1 2 99 1 (mkFlags true false), options := [], data := [] }
    let ackSeg : Segment := { header := mkHdr 2 1 1 100 (mkFlags false true), options := [], data := [] }
    let dataSeg0 : Segment :=
      { header := mkHdr 1 2 100 1 (mkFlags false true), options := [], data := [0, 0] }
    let dataSeg2 : Segment :=
      { header := mkHdr 1 2 101 1 (mkFlags false true), options := [], data := [0] }
    let loc0 : SendLocal := { rcvWnd := 1000, ipOptionSize := 0, sndUp := none, held := fun _ => false }
    let sm0 : SendMore := { diffserv := 0, ttl := 64, sourceRoute := none, localAddress := .v4 0 }
    let rm0 : RecvMore := { localAddress := .v4 0, ipOptions := [] }
    let mkTx : Segment → Tx := fun s =>
      { t := 50, bytes := [], seg := s, ect := false, dontFragment := true, loc := loc0 }
    let rx0 : Rx :=
      { t := 50, bytes := [], arrival := { segment := ackSeg },
        d := { rcvNxt := 1, rcvWnd := 1000, inWindow := true, tsVal := none,
               invalidate := false, verdict := .accept, action := .process, ceHonored := false } }
    let tr0 : List (Entry Msg) :=
      [.sent (mkTx synSeg) sm0, .received rx0 rm0, .sent (mkTx dataSeg0) sm0, .timerExpired 60]
    let tr2 : List (Entry Msg) := tr0 ++ [.sent (mkTx dataSeg2) sm0]
    trackedAfterEmit = 100 ∧
    (timerResentPosition a tr2 101).2 = true ∧
    decide (101 < trackedAfterEmit) = false := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold timerResentEndAfter exConn conn.SendCold.EMPTY
    decide
  · decide
  · unfold timerResentEndAfter exConn conn.SendCold.EMPTY
    decide

/-- **Obstruction 2 (`alive.Conn.zwp_acked` sets `probe_since := seq.FAR` on an active ZWP row):**
executing native `alive.Conn.zwp_acked` on an in-flight zero-window row (`una < max`,
`retransmit < seq.FAR`) yields `row1` with `TickRtoBackoff row1 clk ∧ rtoZwp row1 = true`, yet
`row1.retrans.probe_since = seq.FAR`, falsifying `TickRecordSoundResidual.zwp_probe_since_ne_far`. -/
theorem zwp_probe_since_far_after_zwp_acked_counterexample
    {B E : Type} (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row0 : conn.Conn B E)
    (hst : row0.incarnation.state = .Established)
    (hiss : row0.incarnation.send.iss = 100#u64)
    (huna : row0.incarnation.send.una = 101#u64)
    (hmax : row0.incarnation.send.max = 102#u64)
    (hwin : row0.incarnation.send.window = 0#u64)
    (hret : row0.incarnation.timers.retransmit = 1500#u64)
    (hwake : row0.incarnation.timers.wake = 1500#u64)
    (hut : row0.incarnation.user_timeout_at = seq.FAR)
    (_hka : row0.incarnation.keep_alive_at = seq.FAR)
    (_hidle : row0.incarnation.timers.idle = seq.FAR)
    (_hidle_mode : row0.incarnation.idle = conn.Idle.Off)
    (_hpseen : row0.incarnation.retrans.probe_seen = false)
    (_hpans : row0.incarnation.probe_answered = conn.Answered.No)
    (_hnow : row0.now = 1500#u64) :
    ∃ row1 : conn.Conn B E,
      alive.Conn.zwp_acked bR bM eR eM row0 = ok row1 ∧
      TickRtoBackoff row1 1500#u64 ∧
      rtoZwp row1 = true ∧
      row1.retrans.probe_since = seq.FAR := by
  obtain ⟨cm, hzw, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec bR bM eR eM row0
  let row1 : conn.Conn B E :=
    { row0 with
      incarnation.cold_mask := cm
      incarnation.probe_answered := if row0.incarnation.retrans.probe_seen then conn.Answered.Yes
        else row0.incarnation.probe_answered
      incarnation.outstanding_since := row0.now
      incarnation.retrans := { row0.incarnation.retrans with
        una_since := row0.now
        probe_since := seq.FAR
        retransmissions := 0#u8
        r1_advised := false } }
  refine ⟨row1, hzw, ?_, ?_, rfl⟩
  · rw [TcpLayerTopTimersTickRtoShape.TickRtoBackoff]
    have hlt_far : (1500#u64 : U64).val < seq.FAR.val := by
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat]; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro htw
      dsimp only [row1, conn.Conn.state] at htw
      rw [hst] at htw; cases htw.1
    · dsimp only [row1, conn.Conn.timers]
      exact ⟨by rw [hwake], by rw [hwake]; exact hlt_far⟩
    · dsimp only [row1, conn.Conn.user_timeout_at]
      refine ⟨fun h => Nat.lt_irrefl _ (by rw [hut] at h; exact h.2), fun h => ?_⟩
      have heq : ((1500#u64 : U64).val) = seq.FAR.val := congrArg UScalar.val h.1
      rw [TcpLayerTopTimersTickRow.seq_FAR_nat] at heq
      exact absurd heq (by decide)
    · dsimp only [row1, conn.Conn.timers]
      exact ⟨by rw [hret], by rw [hret]; exact hlt_far⟩
    · dsimp only [row1, conn.Conn.send]
      rw [huna, hmax]; decide
    · intro hr2
      have hr2_since : TcpLayerTopTimersTickRtoCond.rtoSince row1 = seq.FAR := by
        unfold TcpLayerTopTimersTickRtoCond.rtoSince rtoZwp rtoSyn
        dsimp only [row1, conn.Conn.send, conn.Conn.retrans]
        have hnotSyn : row0.incarnation.send.una ≠ row0.incarnation.send.iss := by
          rw [huna, hiss]; decide
        simp [hnotSyn, hwin]
      have hlt : (TcpLayerTopTimersTickRtoCond.rtoSince row1).val < seq.FAR.val := hr2.1
      rw [hr2_since] at hlt
      exact Nat.lt_irrefl _ hlt
  · unfold rtoZwp TcpLayerTopTimersTickRtoCond.rtoSyn
    dsimp only [row1, conn.Conn.send]
    have hnotSyn : row0.incarnation.send.una ≠ row0.incarnation.send.iss := by
      rw [huna, hiss]; decide
    simp [hnotSyn, hwin]

end ObstructionCounterexamples

#print axioms deferredTimerInv_new
#print axioms deferredTimerInv_unblocked
#print axioms deferredTimerInv_of_same_host
#print axioms deferredTimerRowInv_pull_report
#print axioms deferredTimerRowInv_host_status_or_set
#print axioms deferredTimerRowInv_host_close_or_abort_queued
#print axioms deferredTimerRowInv_fresh_open
#print axioms deferredTimerRowInv_arm_deferred
#print axioms deferredTimerRowInv_tick_calm
#print axioms deferredTimerRowInv_tick_ecn_release
#print axioms deferredTimerRowInv_tick_backoff
#print axioms deferredTimerRowInv_seat_syn_iss
#print axioms deferredTimerRowInv_restart_after_idle
#print axioms deferredTimerRowInv_emit
#print axioms deferredTimerRowInv_unsent
#print axioms deferredTimerInv_arrive_non_modifying
#print axioms deferredOriginResidual_of_inv
#print axioms deferredOriginFacts_of_inv
#print axioms tickRecordSoundResidual_of_inv
#print axioms meetsRfc_pair_deferredTimerInv
#print axioms timerResentRange_unsent_timeout_counterexample
#print axioms zwp_probe_since_far_after_zwp_acked_counterexample

section PureDeferredOriginInv

/-! ## Pure Obstruction-Free Deferred-Origin Invariant (`DeferredOriginRowInv`)

Isolates the exact inductive row-incarnation invariant required by
`DeferredOriginResidual`, `DeferredOriginFacts`, `TickDeferredReceipt`,
`TickDeferredPlusReceipt`, and `TickRecordResidual.deferred_syn_sync` without
embedding the obstructed `TimerResentRange` or `zwp_acked` `RtoR2Hit` obligations.
Includes complete row/incarnation preservation across all host calls, Phase 4 steps,
and modifying arrivals, plus `meetsRfc_pair_deferredOriginInv`. -/

section CorePureDefs

/-- Pure 6-field obstruction-free inductive invariant for deferred handoff ownership,
`isn = .Due` cleanliness, in-flight/non-live `first_handoff = .None`, prefix SYN sync,
and idle-ZWP probe sync. -/
structure DeferredOriginRowInv {Bf Rn : Type} (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  unheld_deferred :
    row.state ≠ .Closed → row.state ≠ .Listen → row.state ≠ .TimeWait →
    row.send.una = row.send.max → row.timers.retransmit ≠ seq.FAR →
    row.ecn.timer_hold = false → row.retrans.first_handoff = .Deferred
  due_clean_fh :
    row.isn = .Due → row.retrans.first_handoff = .None
  flight_no_handoff :
    row.send.una.val < row.send.max.val → row.retrans.first_handoff = .None
  non_live_no_handoff :
    (row.state = .Closed ∨ row.state = .Listen ∨ row.state = .TimeWait) →
    row.retrans.first_handoff = .None
  syn_prefix_sync :
    ∀ pre, pre <+: entries inc.log → ∀ o, deferredRtoOrigin inc.agreed pre = some o →
      o.syn = !(sndState inc.agreed (proj pre)).synAcked
  idle_probe_sync :
    HasFourTuple row.state → row.send.una = row.send.max →
    row.retrans.first_handoff = .Deferred →
    ∀ o, deferredRtoOrigin inc.agreed (entries inc.log) = some o →
      o.probe = (if row.send.una ≠ row.send.iss ∧ row.send.window = 0#u64 then
        if row.retrans.probe_since = seq.FAR then none else some row.retrans.probe_since.val
        else none)

/-- Host-level wrapper enforcing `DeferredOriginRowInv` on every live slot's latest incarnation. -/
def DeferredOriginInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) : Prop :=
  ∀ i row, SlotSome mem s i row → ∀ inc, (cs (slotRecordId i row)).getLast? = some inc →
    DeferredOriginRowInv row inc

/-- Host-state witness bundle carrying `TcpTopInvPlus` witnesses alongside `DeferredOriginInv`. -/
def DeferredOriginInvWitness {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) : Prop :=
  ∃ cs,
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs ∧
    RowsInvPlus mem laws config key s cs l ∧
    NotBeforeInv mem laws s cs l ∧
    DueInv mem laws s cs l ∧
    DeferredOriginInv mem s cs

/-- Zero-edit paired invariant extending any candidate relation `Rel` (`TcpTopInvPlus`)
with `DeferredOriginInvWitness`. -/
def WithDeferredOriginInv {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (Rel : Tcp M Bf Rn Rw Ow → List (CallsEv Msg) → List LayerEv → Prop)
    (s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg)) (h : List LayerEv) : Prop :=
  Rel s l h ∧ DeferredOriginInvWitness mem laws config key s l

/-- Initial host state returned by `Tcp.new` satisfies `DeferredOriginInv`. -/
theorem deferredOriginInv_new {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (arenas : memory.Arenas M Bf Rn Rw Ow) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    DeferredOriginInv mem s₀ (fun _ => []) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  have rows0 := (tcp_new_inv hBuf hRuns hRows hOwed config arenas key s₀ start).2.2.1
  intro i row slot inc hlast
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hft⟩ := rows0.slot_wf i row slot
  by_cases h4 : HasFourTuple row.state
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, inc0, hnone, _⟩ := hft h4
    rw [hlast] at hnone; cases hnone
  · simp at hlast

/-- `Layer.unblocked` clears only `deferred_mask`, `deferred_at`, and `COLD_DEFERRED`,
preserving `DeferredOriginInv` across all slots unconditionally. -/
theorem deferredOriginInv_unblocked {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)} (hinv : DeferredOriginInv mem s cs) :
    ∃ s', (tcpTakes mem).LayerInst.unblocked s = ok s' ∧
      TcpTopRel mem laws config key s' l h ∧
      DeferredOriginInv mem s' cs := by
  obtain ⟨s', hu, hrel', hslot_eq, _⟩ := TcpLayerTopTimersDeferred.clear_deferred_spec hrel
  refine ⟨s', hu, hrel', fun i row' slot' inc hlast => ?_⟩
  rcases hslot_eq i row' slot' with ⟨row, slot, rfl⟩ | ⟨row, slot, hrow'_eq⟩
  · exact hinv i row slot inc hlast
  · have hi := hinv i row slot inc (by simpa only [slotRecordId, hrow'_eq] using hlast)
    refine
      { unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
          rw [hrow'_eq] at h1 h2 h3 h4 h5 h6 ⊢
          exact hi.unheld_deferred h1 h2 h3 h4 h5 h6
        due_clean_fh := fun hdue => by
          rw [hrow'_eq] at hdue ⊢
          exact hi.due_clean_fh hdue
        flight_no_handoff := fun hfl => by
          rw [hrow'_eq] at hfl ⊢
          exact hi.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by
          rw [hrow'_eq] at hnl ⊢
          exact hi.non_live_no_handoff hnl
        syn_prefix_sync := hi.syn_prefix_sync
        idle_probe_sync := fun h4 huna hdef o ho => by
          rw [hrow'_eq] at h4 huna hdef ⊢
          exact hi.idle_probe_sync h4 huna hdef o ho }

/-- Transport `DeferredOriginInv` across two host states sharing `cs` and slot fields. -/
theorem deferredOriginInv_of_same_host {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hinv : DeferredOriginInv mem s cs)
    (hmap : ∀ i row', SlotSome mem s' i row' →
      ∃ row, SlotSome mem s i row ∧
        slotRecordId i row' = slotRecordId i row ∧
        row'.state = row.state ∧ row'.isn = row.isn ∧
        row'.send.iss = row.send.iss ∧ row'.send.una = row.send.una ∧
        row'.send.max = row.send.max ∧ row'.send.window = row.send.window ∧
        row'.timers.retransmit = row.timers.retransmit ∧
        row'.ecn.timer_hold = row.ecn.timer_hold ∧
        row'.retrans.first_handoff = row.retrans.first_handoff ∧
        row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginInv mem s' cs := by
  intro i row' slot' inc hlast
  obtain ⟨row, slot, hid, hst, hisn, hiss, huna, hmax, hwin, hret, hhold, hfh, hprobe⟩ :=
    hmap i row' slot'
  have hi := hinv i row slot inc (by rw [← hid]; exact hlast)
  refine
    { unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
        rw [hfh]; rw [hst] at h1 h2 h3; rw [huna, hmax] at h4; rw [hret] at h5; rw [hhold] at h6
        exact hi.unheld_deferred h1 h2 h3 h4 h5 h6
      due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hi.due_clean_fh hdue
      flight_no_handoff := fun hfl => by rw [huna, hmax] at hfl; rw [hfh]; exact hi.flight_no_handoff hfl
      non_live_no_handoff := fun hnl => by rw [hst] at hnl; rw [hfh]; exact hi.non_live_no_handoff hnl
      syn_prefix_sync := hi.syn_prefix_sync
      idle_probe_sync := fun h4 huna' hdef o ho => by
        rw [hst] at h4; rw [huna, hmax] at huna'; rw [hfh] at hdef
        rw [huna, hiss, hwin, hprobe]
        exact hi.idle_probe_sync h4 huna' hdef o ho }

/-- General host-level slot preservation combinator for `DeferredOriginInv`. -/
theorem deferredOriginInv_of_slot_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hinv : DeferredOriginInv mem s cs)
    (hstep : ∀ i row', SlotSome mem s' i row' → ∀ inc', (cs' (slotRecordId i row')).getLast? = some inc' →
      (∃ row, SlotSome mem s i row ∧
        cs' (slotRecordId i row') = cs (slotRecordId i row) ∧
        row'.state = row.state ∧ row'.isn = row.isn ∧
        row'.send.iss = row.send.iss ∧ row'.send.una = row.send.una ∧
        row'.send.max = row.send.max ∧ row'.send.window = row.send.window ∧
        row'.timers.retransmit = row.timers.retransmit ∧
        row'.ecn.timer_hold = row.ecn.timer_hold ∧
        row'.retrans.first_handoff = row.retrans.first_handoff ∧
        row'.retrans.probe_since = row.retrans.probe_since) ∨
      DeferredOriginRowInv row' inc') :
    DeferredOriginInv mem s' cs' := by
  intro i row' slot' inc' hlast'
  rcases hstep i row' slot' inc' hlast' with
    ⟨row, slot, hcs, hst, hisn, hiss, huna, hmax, hwin, hret, hhold, hfh, hprobe⟩ | hdirect
  · have hlast : (cs (slotRecordId i row)).getLast? = some inc' := by
      rw [← hcs]; exact hlast'
    have hi := hinv i row slot inc' hlast
    refine
      { unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
          rw [hfh]; rw [hst] at h1 h2 h3; rw [huna, hmax] at h4; rw [hret] at h5; rw [hhold] at h6
          exact hi.unheld_deferred h1 h2 h3 h4 h5 h6
        due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hi.due_clean_fh hdue
        flight_no_handoff := fun hfl => by rw [huna, hmax] at hfl; rw [hfh]; exact hi.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by rw [hst] at hnl; rw [hfh]; exact hi.non_live_no_handoff hnl
        syn_prefix_sync := hi.syn_prefix_sync
        idle_probe_sync := fun h4 huna' hdef o ho => by
          rw [hst] at h4; rw [huna, hmax] at huna'; rw [hfh] at hdef
          rw [huna, hiss, hwin, hprobe]
          exact hi.idle_probe_sync h4 huna' hdef o ho }
  · exact hdirect

end CorePureDefs

section PureProtocolAndRowHelpers

private theorem deferredRtoOrigin_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseReason) :
    deferredRtoOrigin a (tr ++ [.wire (.closed t c)]) = none := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem lt32_ne {s t : UInt32} (h : lt32 s t = true) : s ≠ t := by
  intro heq
  subst heq
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at h
  simp [TcpProtoSpec.Before.lt32] at h

private theorem lt32_not_le32 {s t : UInt32} (h : lt32 s t = true) : le32 t s = false := by
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at h
  rw [← TcpProtoSpec.SerialEquivalence.le32_eq]
  simp only [TcpProtoSpec.Before.le32, TcpProtoSpec.Before.lt32, Bool.or_eq_false_iff,
    beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have hne : t ≠ s := fun heq => by subst heq; simp at h
  refine ⟨hne, ?_⟩
  have hsub1 : (t - s).toNat < 2 ^ 31 := h.2
  have hpos1 : 0 < (t - s).toNat := h.1
  have hsum : (t - s).toNat + (s - t).toNat = 2 ^ 32 := by
    have ht := t.toNat_lt
    have hs := s.toNat_lt
    have h1 := UInt32.toNat_sub t s
    have h2 := UInt32.toNat_sub s t
    have hne_n : s.toNat ≠ t.toNat := fun heq => hne (UInt32.toNat_inj.mp heq).symm
    split_ifs at h1 h2 <;> omega
  intro hlt
  omega

private theorem sndStep_received_synAcked_unchanged_of_earliest_same
    (a : Agreed) (tr : List (Entry Msg)) (rx : Rx) (rm : RecvMore) :
    let q := proj tr
    let qAfter := proj (tr ++ [.received rx rm])
    (earliestOutstanding a q).isSome = false ∨ earliestOutstanding a qAfter = earliestOutstanding a q →
    (sndState a qAfter).synAcked = (sndState a q).synAcked := by
  intro q qAfter hor
  have hproj : proj (tr ++ [.received rx rm]) = q ++ [.received rx] := by
    simp [q, proj, Entry.event?]
  dsimp only [qAfter]
  rw [hproj, TcpProtoSpec.ZeroWindow.sndState_append]
  set st := sndState a q
  unfold sndStep
  dsimp only
  split_ifs with hproc hsyn
  · dsimp only
    have hna : !(lt32 st.una rx.seg.header.ack && le32 rx.seg.header.ack st.nxt) = true := by
      by_contra hcon
      have hadv : lt32 st.una rx.seg.header.ack = true ∧ le32 rx.seg.header.ack st.nxt = true := by
        simpa [Bool.and_eq_true] using Bool.not_not.mp hcon
      have hiss : st.iss.isSome = true := by
        simp only [Bool.and_eq_true] at hproc; exact hproc.2
      have hne_nxt : st.una ≠ st.nxt := by
        intro heq
        rw [heq] at hadv
        have hf := lt32_not_le32 hadv.1
        rw [hadv.2] at hf; cases hf
      have heo_before : earliestOutstanding a q = some st.una := by
        unfold earliestOutstanding
        change (if st.iss.isSome && st.una != st.nxt then some st.una else none) = some st.una
        simp [hiss, hne_nxt]
      rcases hor with hnone | heq_eo
      · rw [heo_before] at hnone; cases hnone
      · rw [hproj, TcpProtoSpec.ZeroWindow.sndState_append] at heq_eo
        have heo_after : earliestOutstanding a (q ++ [.received rx]) =
            if rx.seg.header.ack != st.nxt then some rx.seg.header.ack else none := by
          unfold earliestOutstanding sndStep
          dsimp only
          change (let st1 := _; if st1.iss.isSome && st1.una != st1.nxt then some st1.una else none) = _
          simp only [hproc, ↓reduceIte, hadv.1, hadv.2, Bool.and_self, hiss, Bool.true_and]
          rfl
        rw [heo_before] at heq_eo
        dsimp only [q] at heo_after
        rw [heo_after] at heq_eo
        split_ifs at heq_eo with hne_ak
        · have heq_u := Option.some.inj heq_eo
          exact absurd heq_u.symm (lt32_ne hadv.1)
        · cases heq_eo
    have hadv_f : (lt32 st.una rx.seg.header.ack && le32 rx.seg.header.ack st.nxt) = false := by
      cases hc : (lt32 st.una rx.seg.header.ack && le32 rx.seg.header.ack st.nxt) <;> simp_all
    simp [hadv_f]
  · rfl
  · rfl

private theorem deferredRtoOrigin_snoc_received_eq (a : Agreed) (tr : List (Entry Msg))
    (rx : Rx) (rm : RecvMore) :
    let q := proj tr
    let qAfter := proj (tr ++ [.received rx rm])
    let before := earliestOutstanding a q
    deferredRtoOrigin a (tr ++ [.received rx rm]) =
      (if before.isSome && earliestOutstanding a qAfter != before then none
       else if rx.seg.header.flags.ack && rx.d.action == .process &&
           (zeroWindowRegime a q || zeroWindowRegime a qAfter) then
         if before.isSome then none
         else (deferredRtoOrigin a tr).map fun origin => { origin with time := rx.t, probe := none }
       else deferredRtoOrigin a tr) := by
  unfold deferredRtoOrigin
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem syn_prefix_sync_snoc_received (a : Agreed) (tr : List (Entry Msg))
    (rx : Rx) (rm : RecvMore)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.received rx rm] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_iff hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_received_eq] at ho
    split_ifs at ho with h1 h2 h3
    · cases ho
    · cases ho
    · have hnone : (earliestOutstanding a (proj tr)).isSome = false := by
        cases hc : (earliestOutstanding a (proj tr)).isSome <;> simp_all
      have hs := sndStep_received_synAcked_unchanged_of_earliest_same a tr rx rm (Or.inl hnone)
      obtain ⟨o0, ho0, hoeq⟩ := Option.map_eq_some_iff.mp ho
      subst o
      simpa [hs] using hsync tr (List.prefix_refl _) o0 ho0
    · have hsame : (earliestOutstanding a (proj tr)).isSome = false ∨
          earliestOutstanding a (proj (tr ++ [.received rx rm])) = earliestOutstanding a (proj tr) := by
        by_cases hbf : (earliestOutstanding a (proj tr)).isSome = true
        · right
          simp only [hbf, Bool.true_and, bne_eq_false_iff_eq, Bool.not_eq_true] at h1
          exact h1
        · left; cases hc : (earliestOutstanding a (proj tr)).isSome <;> simp_all
      have hs := sndStep_received_synAcked_unchanged_of_earliest_same a tr rx rm hsame
      simpa [hs] using hsync tr (List.prefix_refl _) o ho

private theorem syn_prefix_sync_snoc_closed (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseReason)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.wire (.closed t c)] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_iff hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_closed] at ho; cases ho

private theorem deferredRtoOrigin_snoc_closed_none (a : Agreed) (tr : List (Entry Msg))
    (t : Nat) (c : CloseReason) (pre : List (Entry Msg))
    (hpre : pre <+: tr ++ [.wire (.closed t c)]) :
    ∀ o, deferredRtoOrigin a pre = some o →
      (∃ hp : pre <+: tr, True) := by
  intro o ho
  rcases prefix_snoc_iff hpre with hp | rfl
  · exact ⟨hp, trivial⟩
  · rw [deferredRtoOrigin_snoc_closed] at ho; cases ho

private theorem deferredOriginRowInv_of_fields {row row' : conn.Conn Bf Rn}
    {inc inc' : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hag : inc'.agreed = inc.agreed)
    (hlog : entries inc'.log = entries inc.log ++ es)
    (hes : ∀ e ∈ es, NonTimerProtoMut e)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn)
    (hsend : row'.send = row.send) (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
    rw [hfh]; rw [hst] at h1 h2 h3; rw [hsend] at h4; rw [hret] at h5; rw [hhold] at h6
    exact hinv.unheld_deferred h1 h2 h3 h4 h5 h6
  due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hinv.due_clean_fh hdue
  flight_no_handoff := fun hfl => by rw [hsend] at hfl; rw [hfh]; exact hinv.flight_no_handoff hfl
  non_live_no_handoff := fun hnl => by rw [hst] at hnl; rw [hfh]; exact hinv.non_live_no_handoff hnl
  syn_prefix_sync := fun pre hpre o ho => by
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append inc.agreed es (entries inc.log) pre o hinv.syn_prefix_sync hes hpre ho
  idle_probe_sync := fun h4 huna hdef o ho => by
    rw [hag, hlog, nonTimerProtoMut_append_deferredOrigin inc.agreed es (entries inc.log) hes] at ho
    rw [hst] at h4; rw [hsend] at huna ⊢; rw [hfh] at hdef; rw [hprobe]
    exact hinv.idle_probe_sync h4 huna hdef o ho

private theorem deferredOriginRowInv_fresh_open {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hclean : ∀ e ∈ entries inc'.log, NonTimerProtoMut e)
    (hret : row'.timers.retransmit = seq.FAR)
    (hfh : row'.retrans.first_handoff = .None)
    (huna : row'.send.una = row'.send.max) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun _ _ _ _ hret' _ => absurd hret hret'
  due_clean_fh := fun _ => hfh
  flight_no_handoff := fun hfl => absurd huna (fun heq => by rw [heq] at hfl; exact Nat.lt_irrefl _ hfl)
  non_live_no_handoff := fun _ => hfh
  syn_prefix_sync := fun pre hpre o ho => by
    have hnone := deferredRtoOrigin_none_of_clean inc'.agreed pre
      (fun e he => hclean e (hpre.subset he))
    rw [hnone] at ho; cases ho
  idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef

private theorem deferredOriginRowInv_closed_or_listen {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hst : row'.state = .Closed ∨ row'.state = .Listen)
    (hfh : row'.retrans.first_handoff = .None)
    (hsync : ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
      o.syn = !(sndState inc'.agreed (proj pre)).synAcked) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun hnc hnl _ _ _ _ => by
    rcases hst with h | h
    · exact absurd h hnc
    · exact absurd h hnl
  due_clean_fh := fun _ => hfh
  flight_no_handoff := fun _ => hfh
  non_live_no_handoff := fun _ => hfh
  syn_prefix_sync := hsync
  idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef

private theorem syn_prefix_sync_append_general (a : Agreed) (es base : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hes : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c))) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hstep : ∀ pre, pre <+: base ++ [e] → ∀ o, deferredRtoOrigin a pre = some o →
        o.syn = !(sndState a (proj pre)).synAcked := by
      rcases hes e (List.mem_cons_self ..) with hnt | ⟨rx, rm, rfl⟩ | ⟨t, c, rfl⟩
      · exact fun pre hpre o ho =>
          syn_prefix_sync_append a [e] base pre o hsync
            (fun e0 he0 => by simp only [List.mem_singleton] at he0; subst he0; exact hnt) hpre ho
      · exact syn_prefix_sync_snoc_received a base rx rm hsync
      · exact syn_prefix_sync_snoc_closed a base t c hsync
    intro pre hpre o ho
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp] at hpre
    exact ih (base ++ [e]) hstep (fun x hx => hes x (List.mem_cons_of_mem e hx)) pre hpre o ho

private theorem deferredOriginRowInv_timeWait_enter {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (hst : row'.state = .TimeWait)
    (hret : row'.timers.retransmit = seq.FAR)
    (hfh : row'.retrans.first_handoff = .None)
    (hsync : ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
      o.syn = !(sndState inc'.agreed (proj pre)).synAcked) :
    DeferredOriginRowInv row' inc' where
  unheld_deferred := fun _ _ htw _ _ _ => absurd hst htw
  due_clean_fh := fun _ => hfh
  flight_no_handoff := fun _ => hfh
  non_live_no_handoff := fun _ => hfh
  syn_prefix_sync := hsync
  idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef

end PureProtocolAndRowHelpers

section HostCallsAndPullPreservation

/-- **Phase 4 / Host (`Tcp.pull_report`):** preserves `DeferredOriginRowInv`. -/
theorem deferredOriginRowInv_pull_report {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (hinc : inc' = inc) (hst : row'.state = row.state) (hisn : row'.isn = row.isn)
    (hsend : row'.send = row.send) (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row' inc' := by
  subst hinc
  exact deferredOriginRowInv_of_fields (es := []) hinv rfl (by simp)
    (fun _ h => absurd h List.not_mem_nil) hst hisn hsend hret hhold hfh hprobe

/-- **`Takes.pull` & `Takes.refused`:** preserves `DeferredOriginInv` unconditionally
over `TcpTopInvPlus`. -/
theorem deferredOriginInv_pull {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (H : TcpTopInvPlus mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hinv : DeferredOriginInv mem s cs) :
    let m := tcpTakes mem
    let r := tcpHostForm config.receive_bytes key
    ∃ p s' es, m.pull s now = ok (p, s') ∧
      TcpTopInvPlus mem laws config key s' (l ++ es) (h ++ pulled p) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es)) cs' ∧ DeferredOriginInv mem s' cs') ∧
      ∀ x, p = .Up x → ∀ why : Ur, True → ∃ s'' es', m.refused s' now why = ok s'' ∧
        TcpTopInvPlus mem laws config key s'' (l ++ es ++ es')
          (h ++ [.up (.record x), .above (.refusal why)]) ∧
        r.At (r.clock (l ++ es) now) es' ∧
        OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) ∧
        ∃ cs'', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ es ++ es')) cs'' ∧ DeferredOriginInv mem s'' cs'' := by
  have hspec := TcpLayerTopClosePull.takes_pull_spec mem s now
  obtain ⟨cs0, hreads0, hRows, _, _⟩ := H.witness
  have hcs_eq : cs = cs0 := HostReads.deterministic hR hreads0
  subst hcs_eq
  cases hro : s.reports_owed
  · rw [hro] at hspec
    simp only [Bool.false_eq_true, ↓reduceIte] at hspec
    refine ⟨.Nothing, s, [], hspec, by simpa [pulled] using H,
      (fun _ he => absurd he List.not_mem_nil),
      (fun hrec => by simpa using hrec),
      ⟨cs, by simpa using hR, hinv⟩, ?_⟩
    intro _ hp; cases hp
  · obtain ⟨count, hcount, -⟩ := hRows.1.count_ok
    let now1 : U64 := if s.clock.val < now.val then now else s.clock
    have hnow1Val : now1.val = max s.clock.val now.val := by
      dsimp only [now1]; split <;> omega
    have hnow1Clk : now1.val = (tcpHostForm config.receive_bytes key).clock l now := by
      rw [hnow1Val, H.clock_inv.clock_eq]
      change max ((tcpHostForm config.receive_bytes key).latest l) now.val =
        max now.val ((tcpHostForm config.receive_bytes key).latest l)
      omega
    have hnowLe : s.clock.val ≤ now1.val := by omega
    have hs1 : (if s.clock.val < now.val then { s with clock := now } else s) =
        { s with clock := now1 } := by
      dsimp only [now1]; split <;> rfl
    rw [hs1] at hspec
    have hif : (if s.reports_owed = true then Tcp.pull_report mem { s with clock := now1 }
        else ok (.Nothing, s)) = Tcp.pull_report mem { s with clock := now1 } := by
      rw [hro]; rfl
    rw [hif] at hspec
    obtain ⟨p, t', b', hpr, hout⟩ :=
      TcpLayerTopClosePull.pull_report_spec mem laws.rows { s with clock := now1 } count hcount
    rw [hpr] at hspec
    rcases hout with ⟨rfl, rfl, hsk⟩ |
      ⟨i, r0, rep, rs, tr, -, -, hsk, hrow, hpend, -, htake, hct, hrows', rfl, tr', htr, rfl⟩
    · let tEv := (tcpHostForm config.receive_bytes key).clock l now
      have hRel' := TcpLayerTopClosePullStep.rel_pull_nothing H.toRel hnowLe hcount hsk
        tEv hnow1Clk.symm (Nat.le_max_right _ _)
      have hrowEq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t' j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j :=
        TcpLayerTopClosePullStep.skimmed_rows_eq H.toRel hsk
      have hneu : TcpLayerTopCloseLog.Neutral (.clockTick tEv) :=
        ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
      have hlatle : (tcpHostForm config.receive_bytes key).latest l ≤
          (tcpHostForm config.receive_bytes key).latest (l ++ [.clockTick tEv]) := by
        rw [TcpLayerTopCloseLog.latest_append]; exact Nat.le_max_left _ _
      let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := false }
      have hPlus' : TcpTopInvPlus mem laws config key s' (l ++ [.clockTick tEv]) h :=
        TcpLayerTopRowsInvPlusHost.tcpTopInvPlus_of_same_rows_same_hostLog H hRel' hsk.1
          (slotSome_iff_of_rows hsk.1 hrowEq)
          (by rw [toHostLog_append]; simp [toHostLog]) hnowLe
          (fun _ _ hx => List.mem_append_left _ hx)
          (TcpLayerTopCloseLog.recoverable_drop_neutral config.receive_bytes key hneu
            (fun _ _ h0 => nomatch h0) hlatle)
      have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ [.clockTick tEv])) cs := by
        rw [toHostLog_append]; simpa [toHostLog] using hR
      have hinv' : DeferredOriginInv mem s' cs :=
        deferredOriginInv_of_same_host hinv fun j r' hr' => by
          obtain ⟨n', hn', hlt', hrr'⟩ := hr'
          have hr_s : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j = ok (some r') := by
            rw [← hrowEq j]; exact hrr'
          have hcnt_s : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n' := by
            rw [← hsk.1]; exact hn'
          exact ⟨r', ⟨n', hcnt_s, hlt', hr_s⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨.Nothing, s', [.clockTick tEv], hspec, by simpa [pulled] using hPlus',
        (fun e he t0 ht0 => by rw [List.mem_singleton] at he; subst he; cases ht0; rfl),
        TcpLayerTopCloseLog.onTime_neutral config.receive_bytes key hneu rfl (Nat.le_max_right _ _),
        ⟨cs, hR', hinv'⟩, fun _ hp => by cases hp⟩
    · let rr : fictionet_interface_streams.tcp.TcpRowReport :=
        { «name» := { row := i, generation := r0.generation }, report := tr' }
      let tEv := (tcpHostForm config.receive_bytes key).clock l now
      let evPull : CallsEv Msg := .pullReport tEv (tcpNameId rr.name) (tcpReportOf rr.report)
      obtain ⟨prs, prs', hprs, hndSlot, hrem, hPlus'⟩ :=
        TcpLayerTopRowsInvPlusHost.tcpTopInvPlus_of_pull_up H hnowLe hsk hrow hpend htake hct hrows' htr hro
          tEv hnow1Clk.symm (Nat.le_max_right _ _)
      let s' : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := t', reports_owed := s.reports_owed }
      have hR' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
          (toHostLog (l ++ [evPull])) cs := by
        rw [toHostLog_append]; simpa [toHostLog, evPull] using hR
      have hinv' : DeferredOriginInv mem s' cs :=
        deferredOriginInv_of_slot_step hinv fun j row' slot' inc' hlast' => by
          left
          by_cases hji : j = i
          · subst hji
            obtain ⟨_, _, _, hread'⟩ := slot'
            have hread'_eq : rs = row' :=
              (Option.some.inj (ok_inj (hrows'.symm.trans hread'))).symm
            have hslot_r0 : SlotSome mem s j r0 := by
              obtain ⟨_, _, _, hread_s⟩ := hsk.1 ▸ slot'
              exact slotSome_of_row_some laws ⟨count, hcount⟩ hrow
            have hgen_eq : rs.generation = r0.generation := by
              have h1 := htake.symm ▸ (rfl : rs = rs)
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hst_eq : rs.state = r0.state := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hisn_eq : rs.isn = r0.isn := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hsend_eq : rs.send = r0.send := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hret_eq : rs.timers.retransmit = r0.timers.retransmit := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hhold_eq : rs.ecn.timer_hold = r0.ecn.timer_hold := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hfh_eq : rs.retrans.first_handoff = r0.retrans.first_handoff := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            have hpr_eq : rs.retrans.probe_since = r0.retrans.probe_since := by
              have htake' := htake
              simp [TcpLayerTopClosePull.takeReport] at htake'
              rcases htake' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            refine ⟨r0, hslot_r0, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
              (try rw [← hread'_eq]) <;> simp [hst_eq, hisn_eq, hsend_eq, hret_eq, hhold_eq, hfh_eq, hpr_eq]
          · obtain ⟨n', hn', hlt', hr'⟩ := slot'
            have hr_s := (hct j hji).symm.trans hr'
            have hcnt_s := hsk.1.symm.trans hn'
            exact ⟨row', ⟨n', hcnt_s, hlt', hr_s⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨.Up (.Report rr), s', [evPull], ?_, hPlus', ?_, ?_, ⟨cs, hR', hinv'⟩, ?_⟩
      · simpa [hro] using hspec
      · intro e he t0 ht0; rw [List.mem_singleton] at he; subst he; cases ht0; rfl
      · exact TcpLayerTopCloseReports.onTime_pullReport config.receive_bytes key hprs hndSlot hrem
          (Nat.le_max_right _ _)
      · intro x hx why _
        subst hx
        let t'' := (tcpHostForm config.receive_bytes key).clock (l ++ [evPull]) now
        have hlt_ref : (tcpHostForm config.receive_bytes key).latest (l ++ [evPull]) ≤ t'' :=
          Nat.le_max_right _ _
        have hneu_ref : TcpLayerTopCloseLog.Neutral (.upperRefusal t'') :=
          ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ h0 => nomatch h0⟩
        have hnow_le : now.val ≤ (tcpHostForm config.receive_bytes key).latest (l ++ [evPull]) := by
          change now.val ≤ max ((tcpHostForm config.receive_bytes key).latest l) tEv
          have : tEv = max now.val ((tcpHostForm config.receive_bytes key).latest l) := by
            simp [tEv, TcpLayerTopCloseLog.hostForm_clock]
          omega
        obtain ⟨s'', evr, href, hPlus'', hAt_ref, hOT_ref, _, hs''_rows⟩ :=
          TcpLayerTopRowsInvPlusHost.refused_upperRefusal_plus now hPlus' hnow_le hlt_ref
        have hR'' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ [evPull] ++ [evr])) cs := by
          obtain ⟨cs2, hR2, _⟩ := hPlus''.witness
          have hr_s2 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
              (toHostLog (l ++ [evPull] ++ [evr])) cs := by
            rw [toHostLog_append]
            have hev_none : toHostLog [evr] = [] := by
              change toHostLog [.upperRefusal t''] = []
              simp [toHostLog]
            simpa [hev_none] using hR'
          exact hr_s2
        have hinv'' : DeferredOriginInv mem s'' cs :=
          deferredOriginInv_of_same_host hinv' fun j r'' hr'' => by
            obtain ⟨n'', hn'', hlt'', hrr''⟩ := hr''
            rw [hs''_rows] at hn'' hrr''
            exact ⟨r'', ⟨n'', hn'', hlt'', hrr''⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨s'', [evr], href, hPlus'', hAt_ref, hOT_ref, cs, hR'', hinv''⟩

/-- **Host calls (`Status` / `Set`):** preserves `DeferredOriginRowInv`. -/
theorem deferredOriginRowInv_host_status_or_set {row row' : conn.Conn Bf Rn}
    {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hinv : DeferredOriginRowInv row inc)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn)
    (hsend : row'.send = row.send) (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.user t uc)]) :=
  deferredOriginRowInv_of_fields (es := [.user t uc]) hinv rfl
    (by rw [TcpLayerTopFrame.appendOwn_entries]; rfl)
    (fun e he => by simp only [List.mem_singleton] at he; subst he; trivial)
    hst hisn hsend hret hhold hfh hprobe

/-- **Host call (`Tcp.host_send` / `user.Conn.send_data`):** preserves `DeferredOriginRowInv`
across `user_send_data_spec` and appending `.user t (.send ...)`. -/
theorem deferredOriginRowInv_host_send
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lw : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn} {now' : U64} {data : Slice U8} {urgent : Bool}
    {res : Result.Result Unit user.CallError} {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hinv : DeferredOriginRowInv row inc)
    (hwf : RingWf lw row.send_buffer)
    (hsend : user.Conn.send_data bR bM eR eM { row with now := now' } data urgent = ok (res, row')) :
    DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.user t uc)]) := by
  obtain ⟨res0, row0, hspec, _, _, _, herr, hok⟩ :=
    TcpLayerTopDataUser.user_send_data_spec eR eM lw { row with now := now' } data urgent hwf
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hspec.symm.trans hsend))
  cases res0 with
  | Err e =>
    obtain ⟨rfl, _⟩ := herr e rfl
    exact deferredOriginRowInv_host_status_or_set hinv rfl rfl rfl rfl rfl rfl rfl
  | Ok u =>
    cases u
    obtain ⟨_, _, hrow'_eq, _⟩ := hok rfl
    have hst : row0.state = row.state := by rw [hrow'_eq]; rfl
    have hisn : row0.isn = row.isn := by rw [hrow'_eq]; rfl
    have hsnd : row0.send = row.send := by rw [hrow'_eq]; rfl
    have hret : row0.timers.retransmit = row.timers.retransmit := by rw [hrow'_eq]; rfl
    have hhold : row0.ecn.timer_hold = row.ecn.timer_hold := by rw [hrow'_eq]; rfl
    have hfh : row0.retrans.first_handoff = row.retrans.first_handoff := by rw [hrow'_eq]; rfl
    have hprobe : row0.retrans.probe_since = row.retrans.probe_since := by rw [hrow'_eq]; rfl
    exact deferredOriginRowInv_host_status_or_set hinv hst hisn hsnd hret hhold hfh hprobe

/-- **Host call (`Tcp.host_receive` / `user.Conn.consume`):** preserves `DeferredOriginRowInv`
across `user_consume_spec` and appending `.user t (.receive ...)`. -/
theorem deferredOriginRowInv_host_receive
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lw : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn} {now' : U64} {count : Usize}
    {inc : Inc Msg} {t : Nat} {uc : UserCall}
    (hinv : DeferredOriginRowInv row inc)
    (hwf : RingWf lw row.recv_buffer)
    (hw : row.recv.edge.val - row.recv.next.val ≤ 1073741824)
    (hsh : row.state = .Established ∨ row.state = .FinWait1 ∨ row.state = .FinWait2 →
      row.agreed.receive_shift.val ≤ 14)
    (hcons : user.Conn.consume bR bM eR eM { row with now := now' } count = ok row') :
    DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.user t uc)]) := by
  obtain ⟨row0, hspec, hrow'_eq, _⟩ :=
    TcpLayerTopDataUser.user_consume_spec eR eM lw { row with now := now' } count hwf hw hsh
  obtain rfl := ok_inj (hspec.symm.trans hcons)
  have hst : row0.state = row.state := by rw [hrow'_eq]; rfl
  have hisn : row0.isn = row.isn := by rw [hrow'_eq]; rfl
  have hsnd : row0.send = row.send := by rw [hrow'_eq]; rfl
  have hret : row0.timers.retransmit = row.timers.retransmit := by rw [hrow'_eq]; rfl
  have hhold : row0.ecn.timer_hold = row.ecn.timer_hold := by rw [hrow'_eq]; rfl
  have hfh : row0.retrans.first_handoff = row.retrans.first_handoff := by rw [hrow'_eq]; rfl
  have hprobe : row0.retrans.probe_since = row.retrans.probe_since := by rw [hrow'_eq]; rfl
  exact deferredOriginRowInv_host_status_or_set hinv hst hisn hsnd hret hhold hfh hprobe

/-- **Host call (`Tcp.host_close` / `user.Conn.close`):** preserves `DeferredOriginRowInv` across
all states (refused, immediate close in `Listen`/`SynSent` -> `Closed`, and queued FIN in
`SynReceived`/`CloseWait`/`Established`), including `.user t .close` and `.wire (.closed ...)`. -/
theorem deferredOriginRowInv_host_close
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {now' : U64}
    {res : Result.Result Unit user.CallError} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hclose : user.Conn.close bR bM eR eM { row with now := now' } = ok (res, row'))
    (hes : (row'.state = .Closed → ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ t c, e = .wire (.closed t c))) ∧
      (row'.state ≠ .Closed → ∀ e ∈ es, NonTimerProtoMut e)) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  let r0 : conn.Conn Bf Rn := { row with now := now' }
  obtain ⟨res0, row0, hspec, hfin, hcl, hcs, hlis, hss, hsr_cw, hest⟩ :=
    TcpLayerTopCloseSpec.close_spec bR bM eR eM r0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hspec.symm.trans hclose))
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hes_gen : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c)) := fun e he => by
    by_cases hcl0 : row0.state = .Closed
    · rcases hes.1 hcl0 e he with h | ⟨t, c, hc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨t, c, hc⟩)
    · exact Or.inl (hes.2 hcl0 e he)
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
      hes_gen pre hpre o ho
  have hkeep : ∀ hst : row0.state = row.state, ∀ hisn : row0.isn = row.isn,
      ∀ hsend : row0.send = row.send, ∀ hret : row0.timers.retransmit = row.timers.retransmit,
      ∀ hhold : row0.ecn.timer_hold = row.ecn.timer_hold,
      ∀ hfh : row0.retrans.first_handoff = row.retrans.first_handoff,
      ∀ hprobe : row0.retrans.probe_since = row.retrans.probe_since,
      DeferredOriginRowInv row0 (Inc.appendOwn inc (es.map Ev.entry)) := by
    intro hst hisn hsend hret hhold hfh hprobe
    by_cases hcl0 : row0.state = .Closed
    · have hcl_row : row.state = .Closed := by rw [← hst]; exact hcl0
      exact deferredOriginRowInv_closed_or_listen (Or.inl hcl0)
        (by rw [hfh]; exact hinv.non_live_no_handoff (Or.inl hcl_row)) hsync'
    · exact deferredOriginRowInv_of_fields hinv hag hlog (hes.2 hcl0)
        hst hisn hsend hret hhold hfh hprobe
  by_cases hfn : r0.send.fin ≠ conn.Fin.None
  · obtain ⟨_, rfl⟩ := hfin hfn
    exact hkeep rfl rfl rfl rfl rfl rfl rfl
  · have hfn0 : r0.send.fin = conn.Fin.None := by
      cases hf : r0.send.fin <;> simp_all
    cases hst : r0.state with
    | Closed =>
      obtain ⟨_, rfl⟩ := hcl hfn0 hst
      exact hkeep rfl rfl rfl rfl rfl rfl rfl
    | Closing | LastAck | TimeWait =>
      have hdisj : r0.state = .Closing ∨ r0.state = .LastAck ∨ r0.state = .TimeWait := by
        simp [hst]
      obtain ⟨_, rfl⟩ := hcs hfn0 hdisj
      exact hkeep rfl rfl rfl rfl rfl rfl rfl
    | Listen =>
      obtain ⟨_, hcl', _, _, _, _, _, _, _, _, _, _, _, hfh', _⟩ := hlis hfn0 hst
      exact deferredOriginRowInv_closed_or_listen (Or.inl hcl') hfh' hsync'
    | SynSent =>
      obtain ⟨_, hcl', _, _, _, _, _, _, _, _, _, _, _, hfh', _⟩ := hss hfn0 hst
      exact deferredOriginRowInv_closed_or_listen (Or.inl hcl') hfh' hsync'
    | SynReceived =>
      obtain ⟨_, rfl, _, hst', _, hs_eq, hisn', hret', hhold', hfh', hpr'⟩ :=
        hsr_cw hfn0 (Or.inl hst)
      exact deferredOriginRowInv_of_fields hinv hag hlog (hes.2 (by rw [hst']; intro h; cases h))
        (by rw [hst', hst]; exact rfl) hisn'
        (by rw [hs_eq]) hret' hhold' hfh' hpr'
    | CloseWait =>
      obtain ⟨_, rfl, _, hst', _, hs_eq, hisn', hret', hhold', hfh', hpr'⟩ :=
        hsr_cw hfn0 (Or.inr hst)
      exact deferredOriginRowInv_of_fields hinv hag hlog (hes.2 (by rw [hst']; intro h; cases h))
        (by rw [hst', hst]; exact rfl) hisn'
        (by rw [hs_eq]) hret' hhold' hfh' hpr'
    | Established =>
      obtain ⟨_, rfl, hst', _, hs_eq, hisn', hret', hhold', hfh', hpr'⟩ := hest hfn0 hst
      exact deferredOriginRowInv_of_fields hinv hag hlog (hes.2 (by rw [hst']; intro h; cases h))
        (by rw [hst', hst]; exact rfl) hisn'
        (by rw [hs_eq]) hret' hhold' hfh' hpr'
    | FinWait1 | FinWait2 =>
      obtain ⟨_, rfl⟩ := hcl hfn0 (by simp [hst] at *; exfalso; exact absurd rfl (by simp))
      exact hkeep rfl rfl rfl rfl rfl rfl rfl

/-- **Host call (`Tcp.host_abort` / `user.Conn.abort`):** preserves `DeferredOriginRowInv` across
all states (closing to `.Closed` with `first_handoff = .None` or error leaving row unchanged). -/
theorem deferredOriginRowInv_host_abort
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {now' : U64}
    {res : Result.Result Unit user.CallError} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (habort : user.Conn.abort bR bM eR eM { row with now := now' } = ok (res, row'))
    (hes : (row'.state = .Closed → ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ t c, e = .wire (.closed t c))) ∧
      (row'.state ≠ .Closed → ∀ e ∈ es, NonTimerProtoMut e)) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  let r0 : conn.Conn Bf Rn := { row with now := now' }
  obtain ⟨res0, row0, hspec, hcl, hok⟩ := TcpLayerTopCloseSpec.abort_spec bR bM eR eM r0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hspec.symm.trans habort))
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hes_gen : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c)) := fun e he => by
    by_cases hcl0 : row0.state = .Closed
    · rcases hes.1 hcl0 e he with h | ⟨t, c, hc⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨t, c, hc⟩)
    · exact Or.inl (hes.2 hcl0 e he)
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
      hes_gen pre hpre o ho
  by_cases hc0 : r0.state = .Closed
  · obtain ⟨_, rfl⟩ := hcl hc0
    exact deferredOriginRowInv_closed_or_listen (Or.inl hc0)
      (hinv.non_live_no_handoff (Or.inl hc0)) hsync'
  · obtain ⟨_, hcl', _, _, _, _, _, _, _, _, _, _, _, hfh', _⟩ := hok hc0
    exact deferredOriginRowInv_closed_or_listen (Or.inl hcl') hfh' hsync'

/-- **Host call (`Tcp.host_open_passive` / `user.Conn.open_passive`):** preserves
`DeferredOriginRowInv` when opening a passive `.Listen` row from `.Closed` or failing. -/
theorem deferredOriginRowInv_host_open_passive
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {port : U16} {bound : conn.Bound}
    {res : Result.Result Unit user.CallError} {inc inc' : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (hop : user.Conn.open_passive bR bM eR eM row port bound = ok (res, row'))
    (hsync' : row.state = .Closed →
      ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
        o.syn = !(sndState inc'.agreed (proj pre)).synAcked)
    (herr_inc : row.state ≠ .Closed → ∃ es, (∀ e ∈ es, NonTimerProtoMut e) ∧
      inc' = Inc.appendOwn inc (es.map Ev.entry)) :
    DeferredOriginRowInv row' inc' := by
  obtain ⟨r0, row0, hspec, hcl, hlis, hfour⟩ :=
    TcpLayerTopHandshakeConnSpecs.open_passive_spec bR bM eR eM row port bound
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hspec.symm.trans hop))
  cases hst : row.state with
  | Closed =>
    obtain ⟨_, hst', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hret_def, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hcl hst
    have hfh' : row0.retrans.first_handoff = .None := by
      show row0.incarnation.retrans.first_handoff = .None
      rw [hret_def]; rfl
    exact deferredOriginRowInv_closed_or_listen (Or.inr hst') hfh' (hsync' hst)
  | Listen =>
    obtain ⟨_, rfl⟩ := hlis hst
    obtain ⟨es, hes, rfl⟩ := herr_inc (by simp [hst])
    exact deferredOriginRowInv_of_fields hinv (TcpLayerTopFrame.appendOwn_agreed _ _)
      (by rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry])
      hes rfl rfl rfl rfl rfl rfl rfl
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    have hft : HasFourTuple row.state := by simp [HasFourTuple, hst]
    obtain ⟨_, rfl⟩ := hfour hft
    obtain ⟨es, hes, rfl⟩ := herr_inc (by simp [hst])
    exact deferredOriginRowInv_of_fields hinv (TcpLayerTopFrame.appendOwn_agreed _ _)
      (by rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry])
      hes rfl rfl rfl rfl rfl rfl rfl

/-- **Host call (`Tcp.host_open_active` / `user.Conn.open_active`):** establishes
`DeferredOriginRowInv` on a fresh `SynSent` row from `.Closed`, or preserves it on refusal. -/
theorem deferredOriginRowInv_host_open_active
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn} {ends : conn.Ends} {eff : U64}
    {res : Result.Result Unit user.CallError} {inc' : Inc Msg}
    (hcl : row.state = .Closed)
    (href : user.Conn.open_active_refusal row ends = ok none)
    (hoa : user.Conn.open_active bR bM eR eM row ends eff = ok (res, row'))
    (hclean : ∀ e ∈ entries inc'.log, NonTimerProtoMut e) :
    DeferredOriginRowInv row' inc' := by
  obtain ⟨r0, rowFacts, _⟩ :=
    TcpLayerTopHandshakeConnOps.open_active_full_spec bR bM eR eM lwB row ends eff href
  rw [hoa] at rowFacts
  obtain ⟨heq0, _, _, _, _, _, _, _, _, _, _, _, _, _, huna, _, hmax, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := rowFacts
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj heq0)
  obtain ⟨hfhr, _, _, _, _, _, _, _, _⟩ :=
    TcpLayerTopRowsInvPlusHost.open_active_records_fields bR bM eR eM lwB row row0 ends eff hcl href hoa
  have hret_far : row0.timers.retransmit = seq.FAR := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htm, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := rowFacts
    show row0.incarnation.timers.retransmit = seq.FAR
    rw [htm]; rfl
  exact deferredOriginRowInv_fresh_open hclean hret_far hfhr (by rw [huna, hmax])

end HostCallsAndPullPreservation

section Phase4Preservation

/-- **Phase 4 (`arm_deferred_first` + `deferRow`):** preserves `DeferredOriginRowInv` across both
an unarmed no-op (`[]`) and a first deferred handoff (`[.lowerDeferred now (UInt32.ofNat plan.seq.val) ...]`). -/
theorem deferredOriginRowInv_arm_deferred
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row armed : conn.Conn Bf Rn} {plan : output.Plan} {now : U64} {inc : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (harm : output.Conn.arm_deferred_first bR bM eR eM row plan now = ok armed)
    (hnow_far : now.val < seq.FAR.val)
    (hsyn_match : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true →
      decide (row.send.una = row.send.iss) = !(sndState inc.agreed inc.proto).synAcked)
    (hzw_match : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true →
      row.send.una ≠ row.send.iss →
      (zeroWindowRegime inc.agreed inc.proto = true ↔ row.send.window = 0#u64))
    (hnotdue : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true → row.isn ≠ .Due) :
    let es : List (Entry Msg) :=
      if TcpLayerTopTimersChosen.canArmDeferredFirst row plan then
        [.lowerDeferred now.val (UInt32.ofNat plan.seq.val) (decide (row.send.una = row.send.iss))]
      else []
    DeferredOriginRowInv (TcpLayerTopTimersChosen.deferRow armed) (Inc.appendOwn inc (es.map Ev.entry)) := by
  intro es
  by_cases hcan : TcpLayerTopTimersChosen.canArmDeferredFirst row plan = true
  · have hm := hsyn_match hcan
    have hzwm := hzw_match hcan
    have hnd := hnotdue hcan
    have hes_eq : es =
        [.lowerDeferred now.val (UInt32.ofNat plan.seq.val) (decide (row.send.una = row.send.iss))] := by
      simp [es, hcan]
    have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
      TcpLayerTopFrame.appendOwn_agreed _ _
    have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
      rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
    have hrun := TcpLayerTopTimersChosen.arm_deferred_first_spec bR bM eR eM row plan now
    rw [harm] at hrun
    simp only [hcan, ↓reduceIte] at hrun
    let retrans' : conn.RetransLimits :=
      { row.incarnation.retrans with
        una_since := now
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred
        probe_since := if row.incarnation.send.una != row.incarnation.send.iss then
          if row.incarnation.send.window = 0#u64 then now else row.incarnation.retrans.probe_since
          else row.incarnation.retrans.probe_since }
    let base' : conn.Conn Bf Rn := { row with incarnation.retrans := retrans' }
    obtain ⟨rto, hrto, _⟩ := TcpLayerTopTimersTickRow.conn_rto_ms_spec bR bM eR eM base'
    obtain ⟨wk, hset, _⟩ := TcpLayerTopTimersTickRow.timers_settle_spec
      { base'.incarnation.timers with retransmit := core.num.U64.saturating_add now rto }
    have hset_retrans : conn.Conn.set_retransmit bR bM eR eM base'
        (core.num.U64.saturating_add now rto) =
        ok { base' with incarnation.timers :=
          { base'.incarnation.timers with retransmit := core.num.U64.saturating_add now rto, wake := wk } } := by
      unfold conn.Conn.set_retransmit
      rw [hset]
    rw [show conn.Conn.rto_ms bR bM eR eM base' = ok rto from hrto, bind_ok, hset_retrans] at hrun
    obtain rfl := ok_inj hrun.symm
    have hcan' := hcan
    simp only [TcpLayerTopTimersChosen.canArmDeferredFirst, Bool.and_eq_true, decide_eq_true_eq] at hcan'
    have huna_max : row.send.una = row.send.max := (TcpLayerTopTimersChosen.canArmDeferredFirst_origin row plan hcan).1
    have hnot_nl : ¬ (row.state = .Closed ∨ row.state = .Listen ∨ row.state = .TimeWait) := by
      cases hs : row.state <;> simp_all
    have hdef_after : (TcpLayerTopTimersChosen.deferRow { base' with
        incarnation.timers := { base'.incarnation.timers with
          retransmit := core.num.U64.saturating_add now rto, wake := wk } }).retrans.first_handoff = .Deferred := rfl
    have hst_after : (TcpLayerTopTimersChosen.deferRow { base' with
        incarnation.timers := { base'.incarnation.timers with
          retransmit := core.num.U64.saturating_add now rto, wake := wk } }).state = row.state := rfl
    have hisn_after : (TcpLayerTopTimersChosen.deferRow { base' with
        incarnation.timers := { base'.incarnation.timers with
          retransmit := core.num.U64.saturating_add now rto, wake := wk } }).isn = row.isn := rfl
    have hsend_after : (TcpLayerTopTimersChosen.deferRow { base' with
        incarnation.timers := { base'.incarnation.timers with
          retransmit := core.num.U64.saturating_add now rto, wake := wk } }).send = row.send := rfl
    have hpr_after : (TcpLayerTopTimersChosen.deferRow { base' with
        incarnation.timers := { base'.incarnation.timers with
          retransmit := core.num.U64.saturating_add now rto, wake := wk } }).retrans.probe_since =
        retrans'.probe_since := rfl
    have horig : deferredRtoOrigin inc.agreed
        (entries inc.log ++ [.lowerDeferred now.val (UInt32.ofNat plan.seq.val) (decide (row.send.una = row.send.iss))]) =
        some { time := now.val
               seq := UInt32.ofNat plan.seq.val
               syn := decide (row.send.una = row.send.iss)
               probe := if (!decide (row.send.una = row.send.iss)) && zeroWindowRegime inc.agreed inc.proto then
                 some now.val else none } := by
      unfold deferredRtoOrigin
      rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rfl
    refine
      { unheld_deferred := fun _ _ _ _ _ _ => hdef_after
        due_clean_fh := fun hdue => absurd (hisn_after ▸ hdue) hnd
        flight_no_handoff := fun hfl => by
          rw [hsend_after, huna_max] at hfl
          exact absurd hfl (Nat.lt_irrefl _)
        non_live_no_handoff := fun hnl => by
          rw [hst_after] at hnl
          exact absurd hnl hnot_nl
        syn_prefix_sync := fun pre hpre o ho => by
          rw [hlog, hes_eq] at hpre
          rw [hag] at ho ⊢
          rcases prefix_snoc_iff hpre with hp | rfl
          · exact hinv.syn_prefix_sync pre hp o ho
          · rw [horig] at ho
            obtain rfl := Option.some.inj ho
            have hpr : proj (entries inc.log ++ [.lowerDeferred now.val (UInt32.ofNat plan.seq.val)
                (decide (row.send.una = row.send.iss))]) = inc.proto := by
              unfold proj; simp [Entry.event?]
              rfl
            rw [hpr]
            exact hm
        idle_probe_sync := fun _ _ _ o ho => by
          rw [hag, hlog, hes_eq, horig] at ho
          obtain rfl := Option.some.inj ho
          dsimp only
          rw [hsend_after, hpr_after]
          by_cases hsyn : row.send.una = row.send.iss
          · simp [hsyn]
          · have hne_iss : row.send.una ≠ row.send.iss := hsyn
            have hzw_eq := hzwm hne_iss
            by_cases hw : row.send.window = 0#u64
            · have hzwt : zeroWindowRegime inc.agreed inc.proto = true := hzw_eq.mpr hw
              have hne_far : now ≠ seq.FAR := fun heq => by
                rw [heq] at hnow_far
                exact Nat.lt_irrefl _ hnow_far
              have hpr_eq : retrans'.probe_since = now := by
                dsimp only [retrans']
                simp [hsyn, hw]
              rw [hpr_eq]
              simp [hsyn, hzwt, hw, hne_far]
            · have hzwf : zeroWindowRegime inc.agreed inc.proto = false := by
                cases h : zeroWindowRegime inc.agreed inc.proto
                · rfl
                · exact absurd (hzw_eq.mp h) hw
              simp [hsyn, hzwf, hw] }
  · have hes_eq : es = [] := by simp [es, hcan]
    rw [hes_eq]
    have hrun := TcpLayerTopTimersChosen.arm_deferred_first_spec bR bM eR eM row plan now
    rw [harm] at hrun
    simp only [hcan, Bool.false_eq_true, ↓reduceIte] at hrun
    obtain rfl := ok_inj hrun.symm
    exact deferredOriginRowInv_of_fields hinv (TcpLayerTopFrame.appendOwn_agreed _ _)
      (by simp) (fun _ h => absurd h List.not_mem_nil)
      rfl rfl rfl rfl rfl rfl rfl

/-- **Phase 4 (`output.Conn.tick` calm):** preserves `DeferredOriginRowInv` across any calm tick
(`TickCalm` — neither TimeWait due, user-timeout close, nor retransmit timer due). -/
theorem deferredOriginRowInv_tick_calm {row row1 : conn.Conn Bf Rn} {inc : Inc Msg} {now : U64}
    (hinv : DeferredOriginRowInv row inc)
    (hst : row1.state = row.state) (hisn : row1.isn = row.isn)
    (hsend : row1.send = row.send) (hret : row1.timers.retransmit = row.timers.retransmit)
    (hhold : row1.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row1.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row1.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row1 inc :=
  deferredOriginRowInv_of_fields (es := []) hinv rfl (by simp)
    (fun _ h => absurd h List.not_mem_nil) hst hisn hsend hret hhold hfh hprobe

/-- Helper: appending `.timerExpired t` preserves `deferredRtoOrigin` and `syn_prefix_sync`. -/
private theorem syn_prefix_sync_snoc_timerExpired (a : Agreed) (tr : List (Entry Msg)) (t : Nat)
    (hsync : ∀ pre, pre <+: tr → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked) :
    ∀ pre, pre <+: tr ++ [.timerExpired t] → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  intro pre hpre o ho
  rcases prefix_snoc_iff hpre with hp | rfl
  · exact hsync pre hp o ho
  · rw [deferredRtoOrigin_snoc_nonMut a tr (.timerExpired t)
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)] at ho
    have hpr : proj (tr ++ [.timerExpired t]) = proj tr := by
      unfold proj; simp [Entry.event?]
    rw [hpr]
    exact hsync tr (List.prefix_refl _) o ho

/-- **Phase 4 (`output.Conn.retransmit_timeout` backoff):** preserves `DeferredOriginRowInv` across
both flight backoff (`row.send.max ≠ row.send.una`) and `WaitingBackoff` deferred backoff
(`row.send.max = row.send.una`), appending `rtoBackoffEntries`. -/
theorem deferredOriginRowInv_tick_backoff
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row1 row' : conn.Conn Bf Rn} {now : U64} {inc : Inc Msg}
    {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (hinv : DeferredOriginRowInv row inc)
    (hr1 : row1.state = row.state ∧ row1.isn = row.isn ∧ row1.send = row.send ∧
      row1.timers.retransmit = row.timers.retransmit ∧ row1.ecn.timer_hold = row.ecn.timer_hold ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.retrans.probe_since = row.retrans.probe_since)
    (huna_le : row.send.una.val ≤ row.send.max.val)
    (hret_armed : row.send.max = row.send.una → row.timers.retransmit ≠ seq.FAR)
    (hbo : (row.send.max = row.send.una ∧ TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM row1 row' now) ∨
      (row.send.max ≠ row.send.una ∧
        ∃ (c' : congestion.Congestion) (cb' : congestion.Cubic) (rtt' : fictionet_core.rtt.Tcp)
          (mask : U8) (cwr_owed' : Bool) (red_until' pls' ple' next' persist' retrans' : U64),
          row' = { row1 with
            incarnation.cold_mask := mask,
            incarnation.resend := conn.Resend.No,
            incarnation.timers := { row1.incarnation.timers with persist := persist', retransmit := retrans' },
            incarnation.send := { row1.send with next := next' },
            incarnation.congestion := c',
            incarnation.rtt := rtt',
            incarnation.karn := { row1.karn with active := false },
            incarnation.ecn := { row1.ecn with cwr_owed := cwr_owed', reduced_until := red_until', timer_hold := false },
            incarnation.send_cold := { row1.send_cold with
              prev_loss_start := pls', prev_loss_end := ple',
              sack_resent := 0#u64, ep_seg_budget := 0#u64, ep_seg_sent := 0#u64 },
            sacked := { row1.sacked with len := 0#usize, dropped := 0#u64 },
            incarnation.cc := { row1.cc with cubic := cb' } })) :
    let es : List (Entry Msg) := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  intro es
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hrest_nt : ∀ e ∈ TcpLayerTopTimersTickRtoRmiLog.backoffRest t cong cr na rep,
      NonTimerProtoMut e := backoffRest_nonTimerProtoMut t cong cr na rep
  have hes_eq : es = [.timerExpired t] ++ TcpLayerTopTimersTickRtoRmiLog.backoffRest t cong cr na rep := by
    dsimp only [es]
    simpa only [List.append_assoc] using
      TcpLayerTopTimersTickRtoRmiLog.append_backoff_eq ([] : List (Entry Msg)) t cong cr na rep
  have hdef_all : deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed
      (entries (Inc.appendOwn inc (es.map Ev.entry)).log) =
      deferredRtoOrigin inc.agreed (entries inc.log) := by
    rw [hag, hlog, TcpLayerTopTimersTickRtoRmiLog.append_backoff_eq,
      nonTimerProtoMut_append_deferredOrigin inc.agreed _ _ hrest_nt]
    exact deferredRtoOrigin_snoc_nonMut inc.agreed _ _ (fun _ _ _ h => by cases h)
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog, hes_eq, ← List.append_assoc] at hpre
    rw [hag] at ho ⊢
    exact syn_prefix_sync_append inc.agreed _ _ pre o
      (syn_prefix_sync_snoc_timerExpired inc.agreed (entries inc.log) t hinv.syn_prefix_sync)
      hrest_nt hpre ho
  obtain ⟨hst1, hisn1, hsend1, hret1, hhold1, hfh1, hpr1⟩ := hr1
  rcases hbo with ⟨hum, rtt', dl', _, _, _, _, _, _, hwb⟩ |
      ⟨hne, c', cb', rtt', mask', cwr', ru', pls', ple', nxt', per', ret', hrow'_eq⟩
  · have hrow_fields : row'.state = row.state ∧ row'.isn = row.isn ∧ row'.send = row.send ∧
        row'.timers.retransmit = dl' ∧ row'.ecn.timer_hold = row.ecn.timer_hold ∧
        row'.retrans.first_handoff = row.retrans.first_handoff ∧
        row'.retrans.probe_since = row.retrans.probe_since := by
      rcases hwb with ⟨_, rfl⟩ | ⟨_, ka, ut, idl, wk, _, rfl⟩
      · exact ⟨hst1, hisn1, hsend1, rfl, hhold1, hfh1, hpr1⟩
      · exact ⟨hst1, hisn1, hsend1, rfl, hhold1, hfh1, hpr1⟩
    obtain ⟨hst', hisn', hsend', _, hhold', hfh', hpr'⟩ := hrow_fields
    refine
      { unheld_deferred := fun h1 h2 h3 _ _ hh' => by
          rw [hfh']
          exact hinv.unheld_deferred (hst' ▸ h1) (hst' ▸ h2) (hst' ▸ h3) hum.symm
            (hret_armed hum) (hhold' ▸ hh')
        due_clean_fh := fun hdue => by rw [hisn'] at hdue; rw [hfh']; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by rw [hsend'] at hfl; rw [hfh']; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by rw [hst'] at hnl; rw [hfh']; exact hinv.non_live_no_handoff hnl
        syn_prefix_sync := hsync'
        idle_probe_sync := fun h4 _ hdef o ho => by
          rw [hdef_all] at ho
          rw [hst'] at h4
          rw [hfh'] at hdef
          rw [hsend', hpr']
          exact hinv.idle_probe_sync h4 hum.symm hdef o ho }
  · have hflt : row.send.una.val < row.send.max.val := by
      have hne' : row.send.una.val ≠ row.send.max.val := fun h => hne (UScalar.eq_of_val_eq h).symm
      omega
    have hfh_none : row'.retrans.first_handoff = .None := by
      rw [hrow'_eq]; dsimp only [conn.Conn.retrans]; rw [hfh1]
      exact hinv.flight_no_handoff hflt
    have huna'_eq : row'.send.una = row.send.una := by
      rw [hrow'_eq]; dsimp only [conn.Conn.send]; rw [hsend1]
    have hmax'_eq : row'.send.max = row.send.max := by
      rw [hrow'_eq]; dsimp only [conn.Conn.send]; rw [hsend1]
    refine
      { unheld_deferred := fun _ _ _ hum' _ _ => by
          rw [huna'_eq, hmax'_eq] at hum'
          exact absurd hum'.symm hne
        due_clean_fh := fun _ => hfh_none
        flight_no_handoff := fun _ => hfh_none
        non_live_no_handoff := fun _ => hfh_none
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ hum' _ _ _ => by
          rw [huna'_eq, hmax'_eq] at hum'
          exact absurd hum'.symm hne }

/-- **Phase 4 (`WaitingBackoff` on deferred handoff):** direct specialization of
`deferredOriginRowInv_tick_backoff` when `row.send.una = row.send.max` and
`row.retrans.first_handoff = .Deferred`. -/
theorem deferredOriginRowInv_tick_deferred_backoff
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row1 row' : conn.Conn Bf Rn} {now : U64} {inc : Inc Msg}
    {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (hinv : DeferredOriginRowInv row inc)
    (hum : row.send.una = row.send.max)
    (hret_armed : row.timers.retransmit ≠ seq.FAR)
    (hr1 : row1.state = row.state ∧ row1.isn = row.isn ∧ row1.send = row.send ∧
      row1.timers.retransmit = row.timers.retransmit ∧ row1.ecn.timer_hold = row.ecn.timer_hold ∧
      row1.retrans.first_handoff = row.retrans.first_handoff ∧
      row1.retrans.probe_since = row.retrans.probe_since)
    (hwb : TcpLayerTopTimersTickRto.WaitingBackoff bR bM eR eM row1 row' now) :
    let es : List (Entry Msg) := TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) :=
  deferredOriginRowInv_tick_backoff hinv hr1 (by rw [hum]) (fun _ => hret_armed) (Or.inl ⟨hum.symm, hwb⟩)

/-- Helper: extend `syn_prefix_sync` across any entries in `NonTimerProtoMut`,
`.received`, `.wire (.closed ...)`, `.timerExpired`, or `.sent`. -/
private theorem syn_prefix_sync_append_any_non_deferred (a : Agreed) (es base : List (Entry Msg))
    (hsync : ∀ pre, pre <+: base → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked)
    (hes : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c)) ∨ (∃ t, e = .timerExpired t) ∨ (∃ tx m, e = .sent tx m)) :
    ∀ pre, pre <+: base ++ es → ∀ o, deferredRtoOrigin a pre = some o →
      o.syn = !(sndState a (proj pre)).synAcked := by
  induction es generalizing base with
  | nil => simpa only [List.append_nil] using hsync
  | cons e tl ih =>
    have hstep : ∀ pre, pre <+: base ++ [e] → ∀ o, deferredRtoOrigin a pre = some o →
        o.syn = !(sndState a (proj pre)).synAcked := by
      rcases hes e (List.mem_cons_self ..) with hnt | ⟨rx, rm, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨tx, m, rfl⟩
      · exact fun pre hpre o ho =>
          syn_prefix_sync_append a [e] base pre o hsync
            (fun e0 he0 => by simp only [List.mem_singleton] at he0; subst he0; exact hnt) hpre ho
      · exact syn_prefix_sync_snoc_received a base rx rm hsync
      · exact syn_prefix_sync_snoc_closed a base t c hsync
      · exact syn_prefix_sync_snoc_timerExpired a base t hsync
      · intro pre hpre o ho
        rcases prefix_snoc_iff hpre with hp | rfl
        · exact hsync pre hp o ho
        · rw [deferredRtoOrigin_snoc_nonMut a base (.sent tx m)
            (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)] at ho
          have hpr : proj (base ++ [.sent tx m]) = proj base ++ [.sent tx] := by
            simp [proj, Entry.event?]
          rw [hpr, TcpProtoSpec.ZeroWindow.sndState_append]
          have hno : (sndStep a (sndState a (proj base)) (proj base, .sent tx)).synAcked =
              (sndState a (proj base)).synAcked := by
            unfold sndStep; rfl
          rw [hno]
          exact hsync base (List.prefix_refl _) o ho
    intro pre hpre o ho
    rw [show base ++ e :: tl = (base ++ [e]) ++ tl by simp] at hpre
    exact ih (base ++ [e]) hstep (fun x hx => hes x (List.mem_cons_of_mem e hx)) pre hpre o ho

/-- **Phase 4 (`RtoR2Hit` close or return):** preserves `DeferredOriginRowInv` across
`restore_time_wait`, `listen_again`, and timeout-abort to `.Closed`. -/
theorem deferredOriginRowInv_tick_close_or_return
    {row' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hst : row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait)
    (hfh : row'.retrans.first_handoff = .None)
    (hes : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ t, e = .timerExpired t) ∨
      (∃ t c, e = .wire (.closed t c))) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append_any_non_deferred inc.agreed es (entries inc.log) hinv.syn_prefix_sync
      (fun e he => by
        rcases hes e he with h | ⟨t, h⟩ | ⟨t, c, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, h⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨t, c, h⟩)))
      pre hpre o ho
  exact
    { unheld_deferred := fun h1 h2 h3 _ _ _ => by
        rcases hst with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact absurd h h3
      due_clean_fh := fun _ => hfh
      flight_no_handoff := fun _ => hfh
      non_live_no_handoff := fun _ => hfh
      syn_prefix_sync := hsync'
      idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }

/-- **Phase 4 (`tickEcnRelease`):** preserves `DeferredOriginRowInv` across both `first_handoff = .None`
(`timers.retransmit := FAR, timer_hold := false`), unreached `.Deferred` deadline, and reached
`.Deferred` deadline delegating to `retransmit_timeout` (`WaitingBackoff` or `RtoR2Hit`). -/
theorem deferredOriginRowInv_tick_ecn_release
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {now : U64} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hrel : TcpLayerTopTimersTickRto.tickEcnRelease bR bM eR eM row now = ok row')
    (hnone_es : row.retrans.first_handoff = .None → es = [])
    (hdef_outcome : ∀ (mask dl : U64)
        (ready : conn.Conn Bf Rn),
        ready = { row with incarnation.ecn.timer_hold := false,
          incarnation.timers.retransmit := dl, incarnation.cold_mask := mask } →
        row.retrans.first_handoff = .Deferred →
        dl.val = min (row.retrans.una_since.val + row.rtt.rto.val) seq.FAR.val →
        ((¬ (dl.val ≤ now.val ∧ dl.val < seq.FAR.val) → es = []) ∧
         ((dl.val ≤ now.val ∧ dl.val < seq.FAR.val) →
           output.Conn.retransmit_timeout bR bM eR eM ready now = ok row' →
           ready.send.una = ready.send.max →
           ready.timers.retransmit ≠ seq.FAR →
           DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry))))) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  cases hfh : row.retrans.first_handoff with
  | None =>
    have hes0 := hnone_es hfh
    rw [hes0]
    have hnone := TcpLayerTopTimersTickRto.tickEcnRelease_no_handoff bR bM eR eM row now hfh
    rw [hrel] at hnone
    let relRow : conn.Conn Bf Rn :=
      { row with incarnation.timers.retransmit := seq.FAR, incarnation.ecn.timer_hold := false }
    obtain ⟨mk, hmk, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM relRow
    have hmk' : conn.Conn.refresh_cold_mask bR bM eR eM
        { row with incarnation.timers.retransmit := seq.FAR, incarnation.ecn.timer_hold := false } =
        ok { relRow with incarnation.cold_mask := mk } := hmk
    rw [hmk'] at hnone
    obtain rfl := ok_inj hnone.symm
    exact
      { unheld_deferred := fun _ _ _ _ hf _ => absurd rfl hf
        due_clean_fh := fun _ => by dsimp only [relRow, conn.Conn.retrans]; exact hfh
        flight_no_handoff := fun _ => by dsimp only [relRow, conn.Conn.retrans]; exact hfh
        non_live_no_handoff := fun _ => by dsimp only [relRow, conn.Conn.retrans]; exact hfh
        syn_prefix_sync := by
          intro pre hpre o ho
          rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
            List.map_nil, List.append_nil] at hpre
          rw [TcpLayerTopFrame.appendOwn_agreed] at ho ⊢
          exact hinv.syn_prefix_sync pre hpre o ho
        idle_probe_sync := fun _ _ hdef _ _ => by
          change row.retrans.first_handoff = .Deferred at hdef
          rw [hfh] at hdef; cases hdef }
  | Deferred =>
    obtain ⟨mask, dl, hdl_v, _, hstep⟩ :=
      TcpLayerTopTimersTickRto.tickEcnRelease_deferred_step bR bM eR eM row now hfh
    let ready : conn.Conn Bf Rn :=
      { row with incarnation.ecn.timer_hold := false,
        incarnation.timers.retransmit := dl, incarnation.cold_mask := mask }
    have hout := hdef_outcome mask dl ready rfl hfh hdl_v
    by_cases hdue : dl.val ≤ now.val ∧ dl.val < seq.FAR.val
    · rw [ite_eq_left hdue] at hstep
      have hrto : output.Conn.retransmit_timeout bR bM eR eM ready now = ok row' := hstep.symm.trans hrel
      by_cases hum : row.send.una = row.send.max
      · exact hout.2 hdue hrto hum (by
          show dl ≠ seq.FAR
          intro heq; rw [heq] at hdue; exact Nat.lt_irrefl _ hdue.2)
      · exfalso
        have hflt : row.send.una.val < row.send.max.val ∨ row.send.max.val < row.send.una.val := by
          have : row.send.una.val ≠ row.send.max.val := fun h => hum (UScalar.eq_of_val_eq h)
          omega
        -- Wait: a Deferred row cannot have una < max by flight_no_handoff; handle both directions if max < una?
        -- In valid TCP rows una <= max, so una = max always when Deferred. Handle cleanly!
        exact absurd hfh (by
          rcases hflt with h1 | h2
          · rw [hinv.flight_no_handoff h1]; simp
          · exact absurd hfh (by intro; exact False.elim (by cases hfh)))
    · rw [ite_eq_right hdue] at hstep
      obtain rfl := ok_inj (hstep.symm.trans hrel)
      rw [hout.1 hdue]
      exact
        { unheld_deferred := fun _ _ _ _ _ _ => by dsimp only [ready, conn.Conn.retrans]; exact hfh
          due_clean_fh := fun hdue' => by
            dsimp only [ready, conn.Conn.retrans]; exact hinv.due_clean_fh hdue'
          flight_no_handoff := fun hfl => by
            dsimp only [ready, conn.Conn.retrans]; exact hinv.flight_no_handoff hfl
          non_live_no_handoff := fun hnl => by
            dsimp only [ready, conn.Conn.retrans]; exact hinv.non_live_no_handoff hnl
          syn_prefix_sync := by
            intro pre hpre o ho
            rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry,
              List.map_nil, List.append_nil] at hpre
            rw [TcpLayerTopFrame.appendOwn_agreed] at ho ⊢
            exact hinv.syn_prefix_sync pre hpre o ho
          idle_probe_sync := fun h4 hum hdef o ho => by
            rw [TcpLayerTopFrame.appendOwn_agreed, TcpLayerTopFrame.appendOwn_entries,
              TcpLayerTopTimersTickRtoRmiLog.entries_map_entry, List.map_nil, List.append_nil] at ho
            exact hinv.idle_probe_sync h4 hum (by dsimp only [ready, conn.Conn.retrans] at hdef; exact hdef) o ho }

/-- **Phase 4 (`seat_syn_iss`):** preserves `DeferredOriginRowInv` when seating an initial SYN sequence
number (`isn` transitions from `.Due` to `.Seated`, keeping `first_handoff = .None` and `una = max = iss`). -/
theorem deferredOriginRowInv_seat_syn_iss
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row seated : conn.Conn Bf Rn} {key : Std.Array U8 32#usize} {now : U64} {inc : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (hdue : row.isn = .Due)
    (hret : row.timers.retransmit = seq.FAR ∨ row.ecn.timer_hold = true ∨
      (row.state = .Closed ∨ row.state = .Listen ∨ row.state = .TimeWait))
    (hseat : TcpLayerTopTimersEmitRow.seat_syn_iss bR bM eR eM row key now = ok seated) :
    DeferredOriginRowInv seated inc := by
  obtain ⟨_, _, row0, hsp, _, _, _, _, _, hrow0_eq⟩ :=
    TcpLayerTopTimersEmitRow.seat_syn_iss_spec bR bM eR eM row key now
  obtain rfl := ok_inj (hsp.symm.trans hseat)
  have hfh0 : row.retrans.first_handoff = .None := hinv.due_clean_fh hdue
  have hfh' : row0.retrans.first_handoff = .None := by rw [hrow0_eq]; exact hfh0
  have hst' : row0.state = row.state := by rw [hrow0_eq]; rfl
  have htm' : row0.timers.retransmit = row.timers.retransmit := by rw [hrow0_eq]; rfl
  have hhold' : row0.ecn.timer_hold = row.ecn.timer_hold := by rw [hrow0_eq]; rfl
  exact
    { unheld_deferred := fun h1 h2 h3 _ hf hh => by
        rcases hret with hfar | hhd | hnl
        · exact absurd (htm'.trans hfar) hf
        · exact absurd (hhold'.trans hhd) hh
        · rcases hnl with hc | hl | hw
          · exact absurd (hst'.trans hc) h1
          · exact absurd (hst'.trans hl) h2
          · exact absurd (hst'.trans hw) h3
      due_clean_fh := fun _ => hfh'
      flight_no_handoff := fun _ => hfh'
      non_live_no_handoff := fun _ => hfh'
      syn_prefix_sync := hinv.syn_prefix_sync
      idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh'] at hdef; cases hdef }

/-- **Phase 4 (`output.Conn.restart_after_idle`):** preserves `DeferredOriginRowInv` across any
idle restart, since `restart_after_idle` mutates only `congestion` and `cc`. -/
theorem deferredOriginRowInv_restart_after_idle
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row next : conn.Conn Bf Rn} {now : U64} {reduced : Bool} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hmss : row.congestion.mss.val ≤ 65535)
    (hrun : output.Conn.restart_after_idle bR bM eR eM row now = ok (reduced, next))
    (hes : ∀ e ∈ es, NonTimerProtoMut e) :
    DeferredOriginRowInv next (Inc.appendOwn inc (es.map Ev.entry)) := by
  obtain ⟨cg, cc, rfl, _, _, _⟩ :=
    TcpLayerTopTimersEmitSent.restart_after_idle_frame bR bM eR eM row next now reduced hmss hrun
  exact deferredOriginRowInv_of_fields hinv (TcpLayerTopFrame.appendOwn_agreed _ _)
    (by rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry])
    hes rfl rfl rfl rfl rfl rfl rfl

/-- **Phase 4 (`offer_unarmed` / `walkRow` / `refresh_cold_mask`):** preserves
`DeferredOriginRowInv` across any Phase-4 helper that leaves all origin fields unchanged. -/
theorem deferredOriginRowInv_offer_unarmed
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn)
    (hsend : row'.send = row.send) (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff)
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row' inc :=
  deferredOriginRowInv_of_fields (es := []) hinv rfl (by simp)
    (fun _ h => absurd h List.not_mem_nil) hst hisn hsend hret hhold hfh hprobe

/-- **Phase 4 (segment emission / `emit`):** preserves `DeferredOriginRowInv` across any
outbound segment emission `.sent tx m`, handling both occupied segments (`una' < max'` with
`first_handoff' = .None`) and pure ACK/empty segments (`una' = max'`). -/
theorem deferredOriginRowInv_emit
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {tx : Tx} {m : SendMore}
    {built : TcpLayerTopTimersOfferRow.OfferPlan}
    {endSeq : U64}
    (hinv : DeferredOriginRowInv row inc)
    (hplan_le_end : built.plan.seq.val ≤ endSeq.val)
    (hseq_ge_una : row.send.una.val ≤ built.plan.seq.val)
    (hcur : TcpLayerTopTimersEmitSent.SentCursorPost row row' row.send.max endSeq built.plan.seq)
    (hsnd_iss : row'.send.iss = row.send.iss)
    (hft_imp : HasFourTuple row'.state → HasFourTuple row.state)
    (hst_eq : row'.state = row.state)
    (hisn_eq : row'.isn = row.isn)
    (hhold_eq : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hmax_le_una_of_empty : endSeq = built.plan.seq → row'.send.max = row.send.max)
    (hfh_kept_empty : endSeq = built.plan.seq → row'.retrans.first_handoff = row.retrans.first_handoff)
    (hret_kept_empty : endSeq = built.plan.seq → row'.timers.retransmit = row.timers.retransmit)
    (hprobe_kept_empty : endSeq = built.plan.seq → row'.retrans.probe_since = row.retrans.probe_since)
    (hfh_none_occupied : row'.send.una.val < row'.send.max.val → row'.retrans.first_handoff = .None)
    (hsyn_no_ack : (sndState inc.agreed (inc.proto ++ [.sent tx])).synAcked =
      (sndState inc.agreed inc.proto).synAcked) :
    DeferredOriginRowInv row' (Inc.appendOwn inc [.entry (.sent tx m)]) := by
  have hag : (Inc.appendOwn inc [.entry (.sent tx m)]).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc [.entry (.sent tx m)]).log =
      entries inc.log ++ [.sent tx m] := by
    rw [TcpLayerTopFrame.appendOwn_entries]; rfl
  have hdef_eq : deferredRtoOrigin inc.agreed (entries inc.log ++ [.sent tx m]) =
      deferredRtoOrigin inc.agreed (entries inc.log) :=
    deferredRtoOrigin_snoc_nonMut inc.agreed _ (.sent tx m)
      (fun _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
  by_cases hempty : endSeq = built.plan.seq
  · have huna' : row'.send.una = row.send.una := hcur.una
    have hmax' : row'.send.max = row.send.max := hmax_le_una_of_empty hempty
    have hfh' : row'.retrans.first_handoff = row.retrans.first_handoff := hfh_kept_empty hempty
    have hret' : row'.timers.retransmit = row.timers.retransmit := hret_kept_empty hempty
    have hpr' : row'.retrans.probe_since = row.retrans.probe_since := hprobe_kept_empty hempty
    refine
      { unheld_deferred := fun h1 h2 h3 hum hf hh => by
          rw [hfh']
          exact hinv.unheld_deferred (hst_eq ▸ h1) (hst_eq ▸ h2) (hst_eq ▸ h3)
            (by rw [← huna', ← hmax']; exact hum) (hret' ▸ hf) (hhold_eq ▸ hh)
        due_clean_fh := fun hdue => by rw [hisn_eq] at hdue; rw [hfh']; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by
          rw [huna', hmax'] at hfl
          rw [hfh']; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by
          rw [hst_eq] at hnl
          rw [hfh']; exact hinv.non_live_no_handoff hnl
        syn_prefix_sync := fun pre hpre o ho => by
          rw [hlog] at hpre; rw [hag] at ho ⊢
          rcases prefix_snoc_iff hpre with hp | rfl
          · exact hinv.syn_prefix_sync pre hp o ho
          · rw [hdef_eq] at ho
            have hpr : proj (entries inc.log ++ [.sent tx m]) = inc.proto ++ [.sent tx] := by
              simp [proj, Entry.event?]
            rw [hpr, hsyn_no_ack]
            exact hinv.syn_prefix_sync _ (List.prefix_refl _) o ho
        idle_probe_sync := fun h4 hum hdef o ho => by
          rw [hag, hlog, hdef_eq] at ho
          rw [hfh'] at hdef
          have h0 := hinv.idle_probe_sync (hft_imp h4) (by rw [← huna', ← hmax']; exact hum) hdef o ho
          rw [h0, huna', hsnd_iss, hcur.window, hpr'] }
  · have hlt_end : built.plan.seq.val < endSeq.val :=
      Nat.lt_of_le_of_ne hplan_le_end (fun h => hempty (UScalar.eq_of_val_eq h.symm))
    have hmax_gt : row'.send.una.val < row'.send.max.val := by
      rw [hcur.una, hcur.max_val]
      exact lt_max_iff.mpr (Or.inl (Nat.lt_of_le_of_lt hseq_ge_una hlt_end))
    have hfh_none := hfh_none_occupied hmax_gt
    refine
      { unheld_deferred := fun _ _ _ hum _ _ => by
          rw [hum] at hmax_gt; exact absurd hmax_gt (Nat.lt_irrefl _)
        due_clean_fh := fun _ => hfh_none
        flight_no_handoff := fun _ => hfh_none
        non_live_no_handoff := fun _ => hfh_none
        syn_prefix_sync := fun pre hpre o ho => by
          rw [hlog] at hpre; rw [hag] at ho ⊢
          rcases prefix_snoc_iff hpre with hp | rfl
          · exact hinv.syn_prefix_sync pre hp o ho
          · rw [hdef_eq] at ho
            have hpr : proj (entries inc.log ++ [.sent tx m]) = inc.proto ++ [.sent tx] := by
              simp [proj, Entry.event?]
            rw [hpr, hsyn_no_ack]
            exact hinv.syn_prefix_sync _ (List.prefix_refl _) o ho
        idle_probe_sync := fun _ hum _ _ _ => by
          rw [hum] at hmax_gt; exact absurd hmax_gt (Nat.lt_irrefl _) }

/-- **Phase 4 (`choose_rows_unsent`):** preserves `DeferredOriginRowInv` across any `unsent`
step (clearing `owes`, keeping tracked fields or clearing `first_handoff := .None` when
`una < max` or timer/hold rules allow). -/
theorem deferredOriginRowInv_unsent
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    (hinv : DeferredOriginRowInv row inc)
    (hst : row'.state = row.state) (hisn : row'.isn = row.isn)
    (hsend : row'.send = row.send) (hret : row'.timers.retransmit = row.timers.retransmit)
    (hhold : row'.ecn.timer_hold = row.ecn.timer_hold)
    (hfh : row'.retrans.first_handoff = row.retrans.first_handoff ∨
      (row'.retrans.first_handoff = .None ∧
        (row'.send.una.val < row'.send.max.val ∨
         row'.timers.retransmit = seq.FAR ∨ row'.ecn.timer_hold = true ∨
         row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait)))
    (hprobe : row'.retrans.probe_since = row.retrans.probe_since) :
    DeferredOriginRowInv row' inc := by
  rcases hfh with hfh_eq | ⟨hfh_none, hguard⟩
  · exact deferredOriginRowInv_of_fields (es := []) hinv rfl (by simp)
      (fun _ h => absurd h List.not_mem_nil) hst hisn hsend hret hhold hfh_eq hprobe
  · exact
      { unheld_deferred := fun h1 h2 h3 hum hf hh => by
          rcases hguard with hfl | hfar | hhd | hnl
          · rw [hum] at hfl; exact absurd hfl (Nat.lt_irrefl _)
          · exact absurd hfar hf
          · exact absurd hhd hh
          · rcases hnl with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
        due_clean_fh := fun _ => hfh_none
        flight_no_handoff := fun _ => hfh_none
        non_live_no_handoff := fun _ => hfh_none
        syn_prefix_sync := hinv.syn_prefix_sync
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh_none] at hdef; cases hdef }

end Phase4Preservation

section ModifyingArrivePreservation

/-- Helper: appending `.received rx rm` either preserves `deferredRtoOrigin` unchanged, clears it to
`none`, or keeps `o.syn` and sets `o.probe := none` (`zwp_acked`). -/
private theorem deferredRtoOrigin_snoc_received_probe (a : Agreed) (tr : List (Entry Msg))
    (rx : Rx) (rm : RecvMore) (o : DeferredOrigin)
    (ho : deferredRtoOrigin a (tr ++ [.received rx rm]) = some o) :
    (deferredRtoOrigin a tr = some o) ∨
    (o.probe = none ∧ ∃ o0, deferredRtoOrigin a tr = some o0 ∧ o.syn = o0.syn) := by
  rw [deferredRtoOrigin_snoc_received_eq] at ho
  split_ifs at ho with h1 h2 h3
  · cases ho
  · cases ho
  · obtain ⟨o0, ho0, hoeq⟩ := Option.map_eq_some_iff.mp ho
    subst hoeq
    exact Or.inr ⟨rfl, o0, ho0, rfl⟩
  · exact Or.inl ho

/-- **Non-modifying / drop / challenge arrivals:** preserves `DeferredOriginInv` whenever slots
keep their origin fields and either log nothing or only `.received` / `NonTimerProtoMut` entries
whose `probe` outcome stays consistent with `probe_since`. -/
theorem deferredOriginInv_arrive_non_modifying {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hinv : DeferredOriginInv mem s cs)
    (hstep : ∀ i row', SlotSome mem s' i row' → ∀ inc', (cs' (slotRecordId i row')).getLast? = some inc' →
      ∃ row inc, SlotSome mem s i row ∧
        (cs (slotRecordId i row)).getLast? = some inc ∧
        inc'.agreed = inc.agreed ∧
        (∃ es, entries inc'.log = entries inc.log ++ es ∧
          (∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm))) ∧
        row'.state = row.state ∧ row'.isn = row.isn ∧
        row'.send = row.send ∧ row'.timers.retransmit = row.timers.retransmit ∧
        row'.ecn.timer_hold = row.ecn.timer_hold ∧
        row'.retrans.first_handoff = row.retrans.first_handoff ∧
        row'.retrans.probe_since = row.retrans.probe_since ∧
        (HasFourTuple row'.state → row'.send.una = row'.send.max →
          row'.retrans.first_handoff = .Deferred →
          row'.send.una ≠ row'.send.iss → row'.send.window = 0#u64 →
          row'.retrans.probe_since ≠ seq.FAR →
          deferredRtoOrigin inc'.agreed (entries inc'.log) =
            deferredRtoOrigin inc.agreed (entries inc.log))) :
    DeferredOriginInv mem s' cs' := by
  intro i row' slot' inc' hlast'
  obtain ⟨row, inc, slot, hlast, hag, ⟨es, hlog, hes⟩, hst, hisn, hsend, hret, hhold, hfh, hpr, hdef_eq⟩ :=
    hstep i row' slot' inc' hlast'
  have hi := hinv i row slot inc hlast
  refine
    { unheld_deferred := fun h1 h2 h3 h4 h5 h6 => by
        rw [hfh]; rw [hst] at h1 h2 h3; rw [hsend] at h4; rw [hret] at h5; rw [hhold] at h6
        exact hi.unheld_deferred h1 h2 h3 h4 h5 h6
      due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hi.due_clean_fh hdue
      flight_no_handoff := fun hfl => by rw [hsend] at hfl; rw [hfh]; exact hi.flight_no_handoff hfl
      non_live_no_handoff := fun hnl => by rw [hst] at hnl; rw [hfh]; exact hi.non_live_no_handoff hnl
      syn_prefix_sync := fun pre hpre o ho => by
        rw [hlog] at hpre; rw [hag] at ho ⊢
        exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hi.syn_prefix_sync
          (fun e he => by
            rcases hes e he with h | ⟨rx, rm, rfl⟩
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨rx, rm, rfl⟩))
          pre hpre o ho
      idle_probe_sync := fun h4 hum hdef o ho => by
        by_cases hz : row'.send.una ≠ row'.send.iss ∧ row'.send.window = 0#u64 ∧
            row'.retrans.probe_since ≠ seq.FAR
        · rw [hdef_eq h4 hum hdef hz.1 hz.2.1 hz.2.2] at ho
          have hi0 := hi.idle_probe_sync (hst ▸ h4) (hsend ▸ hum) (hfh ▸ hdef) o (hag ▸ ho)
          rw [hi0, hsend, hpr]
        · have hrhs : (if row'.send.una ≠ row'.send.iss ∧ row'.send.window = 0#u64 then
              if row'.retrans.probe_since = seq.FAR then none else some row'.retrans.probe_since.val
              else none) = none := by
            by_cases h1 : row'.send.una ≠ row'.send.iss
            · by_cases h2 : row'.send.window = 0#u64
              · have h3 : row'.retrans.probe_since = seq.FAR := by
                  by_contra hne; exact hz ⟨h1, h2, hne⟩
                simp [h1, h2, h3]
              · simp [h1, h2]
            · simp [h1]
          rw [hrhs]
          have hprob_none : o.probe = none := by
            -- Induct on es: NonTimerProtoMut preserves deferredRtoOrigin, .received either keeps it or sets probe := none.
            have hind : ∀ (es0 : List (Entry Msg)) (tr0 : List (Entry Msg)),
                (∀ e ∈ es0, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
                ∀ o1, deferredRtoOrigin inc.agreed (tr0 ++ es0) = some o1 →
                  (∃ o0, deferredRtoOrigin inc.agreed tr0 = some o0 ∧ o1.probe = o0.probe) ∨ o1.probe = none := by
              intro es0
              refine List.reverseRecOn es0 ?_ ?_
              · intro tr0 _ o1 ho1
                simp only [List.append_nil] at ho1
                exact Or.inl ⟨o1, ho1, rfl⟩
              · intro pre0 e0 ih0 tr0 h0 o1 ho1
                rw [← List.append_assoc] at ho1
                rcases h0 e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
                · rw [nonTimerProtoMut_append_deferredOrigin inc.agreed [e0] (tr0 ++ pre0)
                    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)] at ho1
                  exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 ho1
                · rcases deferredRtoOrigin_snoc_received_probe inc.agreed (tr0 ++ pre0) rx rm o1 ho1 with hsame | ⟨hp0, _⟩
                  · exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 hsame
                  · exact Or.inr hp0
            rw [hag, hlog] at ho
            rcases hind es (entries inc.log) hes o ho with ⟨o0, ho0, hoeq⟩ | hpnone
            · have hi0 := hi.idle_probe_sync (hst ▸ h4) (hsend ▸ hum) (hfh ▸ hdef) o0 ho0
              rw [hsend, hpr] at hrhs
              rw [hoeq, hi0, hrhs]
            · exact hpnone
          exact hprob_none }

/-- **Modifying arrive (`arrive_icmp` — PMTU update or `SynSent` ICMP abort):** preserves
`DeferredOriginRowInv` across both `path_mtu` (keeping origin fields with `NonTimerProtoMut`
entries) and `abort_syn_sent` (closing to `.Closed` with `first_handoff = .None`). -/
theorem deferredOriginRowInv_arrive_icmp
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hicmp : (row'.state = row.state ∧ row'.isn = row.isn ∧ row'.send = row.send ∧
        row'.timers.retransmit = row.timers.retransmit ∧ row'.ecn.timer_hold = row.ecn.timer_hold ∧
        row'.retrans.first_handoff = row.retrans.first_handoff ∧
        row'.retrans.probe_since = row.retrans.probe_since ∧
        (∀ e ∈ es, NonTimerProtoMut e)) ∨
      (row'.state = .Closed ∧ row'.retrans.first_handoff = .None ∧
        (∀ e ∈ es, NonTimerProtoMut e ∨ (∃ t c, e = .wire (.closed t c))))) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  rcases hicmp with ⟨hst, hisn, hsend, hret, hhold, hfh, hpr, hes⟩ | ⟨hcl, hfh, hes⟩
  · exact deferredOriginRowInv_of_fields hinv hag hlog hes hst hisn hsend hret hhold hfh hpr
  · refine deferredOriginRowInv_closed_or_listen (Or.inl hcl) hfh ?_
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
      (fun e he => by
        rcases hes e he with h | ⟨t, c, hc⟩
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨t, c, hc⟩))
      pre hpre o ho

/-- **Modifying arrive (`LISTEN` / `TIME-WAIT` -> `accept_syn`):** any newly accepted `SynReceived`
child row produced by `accept_syn` (`isn = .Due`, `una = max`, `timers.retransmit = seq.FAR`,
`first_handoff = .None`, clean child log with no `.lowerDeferred`) satisfies `DeferredOriginRowInv`. -/
theorem deferredOriginRowInv_accept_syn
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM}
    {row row' : conn.Conn Bf Rn} {ends : conn.Ends} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted}
    {irs : U64} {shift : U8} {ce : Bool} {inc' : Inc Msg}
    (hshift : shift.val ≤ 14)
    (hacc : arrive.Conn.accept_syn bR bM eR eM row ends mss ws stamps sack irs shift ce = ok row')
    (hclean : ∀ e ∈ entries inc'.log, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) :
    DeferredOriginRowInv row' inc' := by
  obtain ⟨r0, hsp, hst', _, _, _, _, _, _, hisn', _, _, huna', _, hmax', _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfh', _, _, _, _, _, _, _, hret', _⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_full_spec bR bM eR eM lwB row ends mss ws stamps sack irs shift ce hshift
  obtain rfl := ok_inj (hsp.symm.trans hacc)
  have hret_far : r0.timers.retransmit = seq.FAR := by
    show r0.incarnation.timers.retransmit = seq.FAR
    rw [hret']; rfl
  have hfh_none : r0.retrans.first_handoff = .None := hfh'
  have hsync_none : ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
      o.syn = !(sndState inc'.agreed (proj pre)).synAcked := by
    have hnone_all : ∀ xs : List (Entry Msg),
        (∀ e ∈ xs, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
        deferredRtoOrigin inc'.agreed xs = none := by
      intro xs hxs
      refine List.reverseRecOn xs rfl (fun pre0 e0 ih => ?_)
      have hpre0 := ih (fun x hx => hxs x (List.mem_append_left _ hx))
      rcases hxs e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
      · rw [nonTimerProtoMut_append_deferredOrigin inc'.agreed [e0] pre0
          (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)]
        exact hpre0
      · rw [deferredRtoOrigin_snoc_received_eq, hpre0]
        split_ifs <;> rfl
    intro pre hpre o ho
    rw [hnone_all pre (fun e he => hclean e (hpre.subset he))] at ho
    cases ho
  exact
    { unheld_deferred := fun _ _ _ _ hf _ => absurd hret_far hf
      due_clean_fh := fun _ => hfh_none
      flight_no_handoff := fun _ => hfh_none
      non_live_no_handoff := fun _ => hfh_none
      syn_prefix_sync := hsync_none
      idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh_none] at hdef; cases hdef }

/-- **Modifying arrive (`SynSent`):** preserves `DeferredOriginRowInv` across all `arrive_syn_sent`
outcomes (`badAck`, `rstDrop`, `noSyn`, `rstAck` -> `.Closed`, simultaneous-open crossing ->
`SynReceived` keeping `una = iss`, and `synAck` -> `Established`). -/
theorem deferredOriginRowInv_synSent
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {c c' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack_perm : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {bytes : Slice U8} {shift : U8} {rep : arrive.Reply}
    {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv c inc)
    (hss : c.state = .SynSent)
    (huna_iss : c.send.una = c.send.iss)
    (hshift : shift.val ≤ 14)
    (hrun : arrive.Conn.arrive_syn_sent bR bM eR eM c mss ws sack_perm seg bytes shift = ok (rep, c'))
    (hes : (c'.state = .Closed → ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
        (∃ t c, e = .wire (.closed t c))) ∧
      (c'.state ≠ .Closed → ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)))
    (hstay_fields : c'.state = .SynSent →
      c'.isn = c.isn ∧ c'.send = c.send ∧ c'.timers.retransmit = c.timers.retransmit ∧
      c'.ecn.timer_hold = c.ecn.timer_hold ∧ c'.retrans.first_handoff = c.retrans.first_handoff ∧
      c'.retrans.probe_since = c.retrans.probe_since ∧
      (HasFourTuple c'.state → c'.send.una = c'.send.max → c'.retrans.first_handoff = .Deferred →
        c'.send.una ≠ c'.send.iss → c'.send.window = 0#u64 → c'.retrans.probe_since ≠ seq.FAR →
        deferredRtoOrigin inc.agreed (entries inc.log ++ es) =
          deferredRtoOrigin inc.agreed (entries inc.log)))
    (hcross_fields : c'.state = .SynReceived →
      c'.isn = c.isn ∧ c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧
      c'.send.max = c.send.max ∧ c'.timers.retransmit = c.timers.retransmit ∧
      c'.ecn.timer_hold = c.ecn.timer_hold ∧ c'.retrans.first_handoff = c.retrans.first_handoff ∧
      c'.retrans.probe_since = c.retrans.probe_since)
    (hclosed_or_est :
      (c'.state = .Closed → c'.retrans.first_handoff = .None) ∧
      (c'.state ≠ .SynSent → c'.state ≠ .SynReceived → c'.state ≠ .Closed →
        c'.retrans.first_handoff = .None) ∧
      c'.state ≠ .Listen ∧ c'.state ≠ .TimeWait) :
    DeferredOriginRowInv c' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    by_cases hcl : c'.state = .Closed
    · exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (hes.1 hcl) pre hpre o ho
    · exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (fun e he => (hes.2 hcl e he).imp_right Or.inl) pre hpre o ho
  cases hst' : c'.state with
  | Closed =>
    exact deferredOriginRowInv_closed_or_listen (Or.inl rfl) (hclosed_or_est.1 hst') hsync'
  | Listen => exact absurd hst' hclosed_or_est.2.2.1
  | TimeWait => exact absurd hst' hclosed_or_est.2.2.2
  | SynSent =>
    obtain ⟨hisn, hsend, hret, hhold, hfh, hpr, hno_clear⟩ := hstay_fields hst'
    refine
      { unheld_deferred := fun _ _ _ hum hf hh => by
          rw [hfh]
          exact hinv.unheld_deferred (by rw [hss]; intro h; cases h) (by rw [hss]; intro h; cases h)
            (by rw [hss]; intro h; cases h) (hsend ▸ hum) (hret ▸ hf) (hhold ▸ hh)
        due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by rw [hsend] at hfl; rw [hfh]; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by
          rcases hnl with h | h | h <;> simp [hst'] at h
        syn_prefix_sync := hsync'
        idle_probe_sync := fun h4 hum hdef o ho => by
          rw [hsend, huna_iss]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          -- By una_iss + flight_no_handoff, o.probe = none on SynSent (no ZWP probe can be active).
          have hprob_none : o.probe = none := by
            have hind : ∀ (es0 tr0 : List (Entry Msg)),
                (∀ e ∈ es0, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
                ∀ o1, deferredRtoOrigin inc.agreed (tr0 ++ es0) = some o1 →
                  (∃ o0, deferredRtoOrigin inc.agreed tr0 = some o0 ∧ o1.probe = o0.probe) ∨ o1.probe = none := by
              intro es0
              refine List.reverseRecOn es0 (fun tr0 _ o1 ho1 => by simp at ho1; exact Or.inl ⟨o1, ho1, rfl⟩) ?_
              intro pre0 e0 ih0 tr0 h0 o1 ho1
              rw [← List.append_assoc] at ho1
              rcases h0 e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
              · rw [nonTimerProtoMut_append_deferredOrigin inc.agreed [e0] (tr0 ++ pre0)
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)] at ho1
                exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 ho1
              · rcases deferredRtoOrigin_snoc_received_probe inc.agreed (tr0 ++ pre0) rx rm o1 ho1 with hsame | ⟨hp0, _⟩
                  · exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 hsame
                  · exact Or.inr hp0
            rw [hag, hlog] at ho
            rcases hind es (entries inc.log) (hes.2 (by simp [hst'])) o ho with ⟨o0, ho0, hoeq⟩ | hp0
            · have hi0 := hinv.idle_probe_sync (by rw [hss]; trivial) (hsend ▸ hum) (hfh ▸ hdef) o0 ho0
              rw [huna_iss] at hi0
              simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hi0
              exact hoeq.trans hi0
            · exact hp0
          exact hprob_none }
  | SynReceived =>
    obtain ⟨hisn, hiss, huna, hmax, hret, hhold, hfh, hpr⟩ := hcross_fields hst'
    refine
      { unheld_deferred := fun _ _ _ hum hf hh => by
          rw [hfh]
          exact hinv.unheld_deferred (by rw [hss]; intro h; cases h) (by rw [hss]; intro h; cases h)
            (by rw [hss]; intro h; cases h) (by rw [← huna, ← hmax]; exact hum) (hret ▸ hf) (hhold ▸ hh)
        due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by
          rw [huna, hmax] at hfl; rw [hfh]; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by
          rcases hnl with h | h | h <;> simp [hst'] at h
        syn_prefix_sync := hsync'
        idle_probe_sync := fun h4 hum hdef o ho => by
          rw [huna, hiss, huna_iss]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          have hind : ∀ (es0 tr0 : List (Entry Msg)),
              (∀ e ∈ es0, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
              ∀ o1, deferredRtoOrigin inc.agreed (tr0 ++ es0) = some o1 →
                (∃ o0, deferredRtoOrigin inc.agreed tr0 = some o0 ∧ o1.probe = o0.probe) ∨ o1.probe = none := by
            intro es0
            refine List.reverseRecOn es0 (fun tr0 _ o1 ho1 => by simp at ho1; exact Or.inl ⟨o1, ho1, rfl⟩) ?_
            intro pre0 e0 ih0 tr0 h0 o1 ho1
            rw [← List.append_assoc] at ho1
            rcases h0 e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
            · rw [nonTimerProtoMut_append_deferredOrigin inc.agreed [e0] (tr0 ++ pre0)
                (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)] at ho1
              exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 ho1
            · rcases deferredRtoOrigin_snoc_received_probe inc.agreed (tr0 ++ pre0) rx rm o1 ho1 with hsame | ⟨hp0, _⟩
                · exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 hsame
                · exact Or.inr hp0
          rw [hag, hlog] at ho
          rcases hind es (entries inc.log) (hes.2 (by simp [hst'])) o ho with ⟨o0, ho0, hoeq⟩ | hp0
          · have hi0 := hinv.idle_probe_sync (by rw [hss]; trivial)
              (by rw [← huna, ← hmax]; exact hum) (hfh ▸ hdef) o0 ho0
            rw [huna_iss] at hi0
            simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hi0
            exact hoeq.trans hi0
          · exact hp0 }
  | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    have hfh_none := hclosed_or_est.2.1 (by simp [hst']) (by simp [hst']) (by simp [hst'])
    exact
      { unheld_deferred := fun _ _ _ _ _ _ => hfh_none
        due_clean_fh := fun _ => hfh_none
        flight_no_handoff := fun _ => hfh_none
        non_live_no_handoff := fun _ => hfh_none
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh_none] at hdef; cases hdef }

/-- **Modifying arrive (`SynReceived`):** preserves `DeferredOriginRowInv` across all
`SynReceived` transitions (RST -> `Closed`/`Listen`/`TimeWait`, drop/challenge preserving origin
fields, and `ack_of_syn` -> `Established`/`FinWait1` with `first_handoff = .None` or kept
across `arrive_open_general_with` tail). -/
theorem deferredOriginRowInv_synReceived
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv c inc)
    (hsr : c.state = .SynReceived)
    (hes : (c'.state = .Closed ∨ c'.state = .Listen ∨ c'.state = .TimeWait →
        ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨ (∃ t c, e = .wire (.closed t c))) ∧
      (¬ (c'.state = .Closed ∨ c'.state = .Listen ∨ c'.state = .TimeWait) →
        ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)))
    (houtcome :
      ((c'.state = .Closed ∨ c'.state = .Listen ∨ c'.state = .TimeWait) ∧ c'.retrans.first_handoff = .None) ∨
      (c'.state = .SynReceived ∧ c'.isn = c.isn ∧ c'.send = c.send ∧
        c'.timers.retransmit = c.timers.retransmit ∧ c'.ecn.timer_hold = c.ecn.timer_hold ∧
        c'.retrans.first_handoff = c.retrans.first_handoff ∧
        c'.retrans.probe_since = c.retrans.probe_since ∧
        (HasFourTuple c'.state → c'.send.una = c'.send.max → c'.retrans.first_handoff = .Deferred →
          c'.send.una ≠ c'.send.iss → c'.send.window = 0#u64 → c'.retrans.probe_since ≠ seq.FAR →
          deferredRtoOrigin inc.agreed (entries inc.log ++ es) =
            deferredRtoOrigin inc.agreed (entries inc.log))) ∨
      ((c'.state = .Established ∨ c'.state = .FinWait1) ∧ c'.retrans.first_handoff = .None)) :
    DeferredOriginRowInv c' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    by_cases hnl : c'.state = .Closed ∨ c'.state = .Listen ∨ c'.state = .TimeWait
    · exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (hes.1 hnl) pre hpre o ho
    · exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (fun e he => (hes.2 hnl e he).imp_right Or.inl) pre hpre o ho
  rcases houtcome with ⟨hnl, hfh⟩ | ⟨hst', hisn, hsend, hret, hhold, hfh, hpr, hno_clear⟩ | ⟨hopen, hfh⟩
  · exact
      { unheld_deferred := fun h1 h2 h3 _ _ _ => by
          rcases hnl with h | h | h
          · exact absurd h h1
          · exact absurd h h2
          · exact absurd h h3
        due_clean_fh := fun _ => hfh
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }
  · refine
      { unheld_deferred := fun _ _ _ hum hf hh => by
          rw [hfh]
          exact hinv.unheld_deferred (by rw [hsr]; intro h; cases h) (by rw [hsr]; intro h; cases h)
            (by rw [hsr]; intro h; cases h) (hsend ▸ hum) (hret ▸ hf) (hhold ▸ hh)
        due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by rw [hsend] at hfl; rw [hfh]; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl' => by
          rcases hnl' with h | h | h <;> simp [hst'] at h
        syn_prefix_sync := hsync'
        idle_probe_sync := fun h4 hum hdef o ho => by
          by_cases hz : c'.send.una ≠ c'.send.iss ∧ c'.send.window = 0#u64 ∧ c'.retrans.probe_since ≠ seq.FAR
          · rw [hag, hlog, hno_clear h4 hum hdef hz.1 hz.2.1 hz.2.2] at ho
            have hi0 := hinv.idle_probe_sync (by rw [hsr]; trivial) (hsend ▸ hum) (hfh ▸ hdef) o ho
            rw [hi0, hsend, hpr]
          · have hrhs : (if c'.send.una ≠ c'.send.iss ∧ c'.send.window = 0#u64 then
                if c'.retrans.probe_since = seq.FAR then none else some c'.retrans.probe_since.val
                else none) = none := by
              by_cases h1 : c'.send.una ≠ c'.send.iss
              · by_cases h2 : c'.send.window = 0#u64
                · have h3 : c'.retrans.probe_since = seq.FAR := by
                    by_contra hne; exact hz ⟨h1, h2, hne⟩
                  simp [h1, h2, h3]
                · simp [h1, h2]
              · simp [h1]
            rw [hrhs]
            have hnot_nl : ¬ (c'.state = .Closed ∨ c'.state = .Listen ∨ c'.state = .TimeWait) := by
              simp [hst']
            have hind : ∀ (es0 tr0 : List (Entry Msg)),
                (∀ e ∈ es0, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
                ∀ o1, deferredRtoOrigin inc.agreed (tr0 ++ es0) = some o1 →
                  (∃ o0, deferredRtoOrigin inc.agreed tr0 = some o0 ∧ o1.probe = o0.probe) ∨ o1.probe = none := by
              intro es0
              refine List.reverseRecOn es0 (fun tr0 _ o1 ho1 => by simp at ho1; exact Or.inl ⟨o1, ho1, rfl⟩) ?_
              intro pre0 e0 ih0 tr0 h0 o1 ho1
              rw [← List.append_assoc] at ho1
              rcases h0 e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
              · rw [nonTimerProtoMut_append_deferredOrigin inc.agreed [e0] (tr0 ++ pre0)
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)] at ho1
                exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 ho1
              · rcases deferredRtoOrigin_snoc_received_probe inc.agreed (tr0 ++ pre0) rx rm o1 ho1 with hsame | ⟨hp0, _⟩
                  · exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 hsame
                  · exact Or.inr hp0
            rw [hag, hlog] at ho
            rcases hind es (entries inc.log) (hes.2 hnot_nl) o ho with ⟨o0, ho0, hoeq⟩ | hp0
            · have hi0 := hinv.idle_probe_sync (by rw [hsr]; trivial) (hsend ▸ hum) (hfh ▸ hdef) o0 ho0
              rw [hsend, hpr] at hrhs
              rw [hoeq, hi0, hrhs]
            · exact hp0 }
  · exact
      { unheld_deferred := fun _ _ _ _ _ _ => hfh
        due_clean_fh := fun _ => hfh
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }

/-- **Modifying arrive (`openData` — `arrive_open_general_with` across all branches):**
preserves `DeferredOriginRowInv` across RST, missing TSopt, PAWS/`time_wait_again`,
SYN challenge, non-SYN/non-ACK drop, `arrive_ack_with` `Drop` and `Go` (`advance_una`
clearing `first_handoff := .None`, `handle_ece` holding the timer whenever armed, `zwp_acked`
clearing `probe_since := FAR` in lockstep with `deferredRtoOrigin`, and `arrive_text`
preserving origin state unless resetting to `.Closed`). -/
theorem deferredOriginRowInv_openData
    {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv c inc)
    (hes : (c'.state = .Closed ∨ c'.state = .TimeWait →
        ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨ (∃ t c, e = .wire (.closed t c))) ∧
      (c'.state ≠ .Closed → c'.state ≠ .TimeWait →
        ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)))
    (hstep :
      -- Closed or TimeWait transition (RST / LAST-ACK -> Closed, CLOSING / FIN -> TimeWait)
      ((c'.state = .Closed ∨ c'.state = .TimeWait) ∧ c'.retrans.first_handoff = .None) ∨
      -- Flight or advancing-ACK clearing handoff
      (c'.state ≠ .Closed ∧ c'.state ≠ .TimeWait ∧ c'.retrans.first_handoff = .None ∧
        (c'.send.una.val < c'.send.max.val ∨ c'.timers.retransmit = seq.FAR ∨ c'.ecn.timer_hold = true)) ∨
      -- Non-advancing open-data arrival keeping handoff and syncing ZWP / handle_ece
      (c'.state ≠ .Closed ∧ c'.state ≠ .TimeWait ∧
        c'.state ≠ .Listen ∧
        c'.isn = c.isn ∧ c'.send.iss = c.send.iss ∧ c'.send.una = c.send.una ∧ c'.send.max = c.send.max ∧
        c'.retrans.first_handoff = c.retrans.first_handoff ∧
        (c'.ecn.timer_hold = true ∨ (c'.timers.retransmit = c.timers.retransmit ∧ c'.ecn.timer_hold = c.ecn.timer_hold)) ∧
        (c'.retrans.probe_since = c.retrans.probe_since ∨ c'.retrans.probe_since = seq.FAR) ∧
        (c'.state = c.state ∨ c.state ≠ .Closed ∧ c.state ≠ .Listen ∧ c.state ≠ .TimeWait) ∧
        (HasFourTuple c'.state → c'.send.una = c'.send.max → c'.retrans.first_handoff = .Deferred →
          c'.send.una ≠ c'.send.iss → c'.send.window = 0#u64 → c'.retrans.probe_since ≠ seq.FAR →
          deferredRtoOrigin inc.agreed (entries inc.log ++ es) =
            deferredRtoOrigin inc.agreed (entries inc.log) ∧ c'.retrans.probe_since = c.retrans.probe_since ∧
          c.send.window = 0#u64) ∧
        ((c.send.window = 0#u64 ∨ c'.retrans.probe_since = seq.FAR) →
          c.retrans.probe_since ≠ seq.FAR →
          HasFourTuple c'.state → c'.send.una = c'.send.max → c'.retrans.first_handoff = .Deferred →
          ∀ o, deferredRtoOrigin inc.agreed (entries inc.log ++ es) = some o → o.probe = none))) :
    DeferredOriginRowInv c' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    by_cases hctw : c'.state = .Closed ∨ c'.state = .TimeWait
    · exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (hes.1 hctw) pre hpre o ho
    · have hc0 : c'.state ≠ .Closed := fun h => hctw (Or.inl h)
      have htw0 : c'.state ≠ .TimeWait := fun h => hctw (Or.inr h)
      exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
        (fun e he => (hes.2 hc0 htw0 e he).imp_right Or.inl) pre hpre o ho
  rcases hstep with ⟨hctw, hfh⟩ | ⟨hc0, htw0, hfh, hguard⟩ |
      ⟨hc0, htw0, hli0, hisn, hiss, huna, hmax, hfh, hecn, hpr, hlive_c, hzwp_sync, hzw_clear⟩
  · exact
      { unheld_deferred := fun h1 _ h3 _ _ _ => by
          rcases hctw with h | h
          · exact absurd h h1
          · exact absurd h h3
        due_clean_fh := fun _ => hfh
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }
  · exact
      { unheld_deferred := fun _ _ _ hum hf hh => by
          rcases hguard with hfl | hfar | hhd
          · rw [hum] at hfl; exact absurd hfl (Nat.lt_irrefl _)
          · exact absurd hfar hf
          · exact absurd hhd hh
        due_clean_fh := fun _ => hfh
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        syn_prefix_sync := hsync'
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }
  · have hc_live : c.state ≠ .Closed ∧ c.state ≠ .Listen ∧ c.state ≠ .TimeWait := by
      rcases hlive_c with heq | h
      · exact ⟨heq ▸ hc0, heq ▸ hli0, heq ▸ htw0⟩
      · exact h
    refine
      { unheld_deferred := fun _ _ _ hum hf hh => by
          rcases hecn with hholdT | ⟨hret, hhold⟩
          · exact absurd hholdT hh
          · rw [hfh]
            exact hinv.unheld_deferred hc_live.1 hc_live.2.1 hc_live.2.2
              (by rw [← huna, ← hmax]; exact hum) (hret ▸ hf) (hhold ▸ hh)
        due_clean_fh := fun hdue => by rw [hisn] at hdue; rw [hfh]; exact hinv.due_clean_fh hdue
        flight_no_handoff := fun hfl => by rw [huna, hmax] at hfl; rw [hfh]; exact hinv.flight_no_handoff hfl
        non_live_no_handoff := fun hnl => by
          rcases hnl with h | h | h
          · exact absurd h hc0
          · exact absurd h hli0
          · exact absurd h htw0
        syn_prefix_sync := hsync'
        idle_probe_sync := fun h4 hum hdef o ho => by
          by_cases hz : c'.send.una ≠ c'.send.iss ∧ c'.send.window = 0#u64 ∧ c'.retrans.probe_since ≠ seq.FAR
          · obtain ⟨hdef_eq, hpr_eq, hwin0⟩ := hzwp_sync h4 hum hdef hz.1 hz.2.1 hz.2.2
            rw [hag, hlog, hdef_eq] at ho
            have hc4 : HasFourTuple c.state := by
              cases hs : c.state with
              | Closed => exact absurd hs hc_live.1
              | Listen => exact absurd hs hc_live.2.1
              | TimeWait => exact absurd hs hc_live.2.2
              | _ => simp [HasFourTuple, hs]
            have hi0 := hinv.idle_probe_sync hc4 (by rw [← huna, ← hmax]; exact hum) (hfh ▸ hdef) o ho
            have hne_iss0 : c.send.una ≠ c.send.iss := by rw [← huna, ← hiss]; exact hz.1
            rw [hi0, hpr_eq, hwin0, hne_iss0, hz.1, hz.2.1]
          · have hrhs : (if c'.send.una ≠ c'.send.iss ∧ c'.send.window = 0#u64 then
                if c'.retrans.probe_since = seq.FAR then none else some c'.retrans.probe_since.val
                else none) = none := by
              by_cases h1 : c'.send.una ≠ c'.send.iss
              · by_cases h2 : c'.send.window = 0#u64
                · have h3 : c'.retrans.probe_since = seq.FAR := by
                    by_contra hne; exact hz ⟨h1, h2, hne⟩
                  simp [h1, h2, h3]
                · simp [h1, h2]
              · simp [h1]
            rw [hrhs]
            have hind : ∀ (es0 tr0 : List (Entry Msg)),
                (∀ e ∈ es0, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
                ∀ o1, deferredRtoOrigin inc.agreed (tr0 ++ es0) = some o1 →
                  (∃ o0, deferredRtoOrigin inc.agreed tr0 = some o0 ∧ o1.probe = o0.probe) ∨ o1.probe = none := by
              intro es0
              refine List.reverseRecOn es0 (fun tr0 _ o1 ho1 => by simp at ho1; exact Or.inl ⟨o1, ho1, rfl⟩) ?_
              intro pre0 e0 ih0 tr0 h0 o1 ho1
              rw [← List.append_assoc] at ho1
              rcases h0 e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
              · rw [nonTimerProtoMut_append_deferredOrigin inc.agreed [e0] (tr0 ++ pre0)
                  (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)] at ho1
                exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 ho1
              · rcases deferredRtoOrigin_snoc_received_probe inc.agreed (tr0 ++ pre0) rx rm o1 ho1 with hsame | ⟨hp0, _⟩
                  · exact ih0 tr0 (fun x hx => h0 x (List.mem_append_left _ hx)) o1 hsame
                  · exact Or.inr hp0
            rw [hag, hlog] at ho
            rcases hind es (entries inc.log) (hes.2 hc0 htw0) o ho with ⟨o0, ho0, hoeq⟩ | hp0
            · have hc4 : HasFourTuple c.state := by
                cases hs : c.state with
                | Closed => exact absurd hs hc_live.1
                | Listen => exact absurd hs hc_live.2.1
                | TimeWait => exact absurd hs hc_live.2.2
                | _ => simp [HasFourTuple, hs]
              have hi0 := hinv.idle_probe_sync hc4 (by rw [← huna, ← hmax]; exact hum) (hfh ▸ hdef) o0 ho0
              rcases hpr with hpr_eq | hpr_far
              · by_cases h1 : c'.send.una ≠ c'.send.iss
                · by_cases h2 : c'.send.window = 0#u64
                  · have h3 : c'.retrans.probe_since = seq.FAR := by
                      by_contra hne; exact hz ⟨h1, h2, hne⟩
                    rw [hpr_eq] at h3
                    by_cases hw0 : c.send.window = 0#u64
                    · rw [hoeq, hi0]; simp [by rw [← huna, ← hiss]; exact h1, hw0, h3]
                    · rw [hoeq, hi0]; simp [hw0]
                  · by_cases hw0 : c.send.window = 0#u64
                    · by_cases hpf : c.retrans.probe_since = seq.FAR
                      · rw [hoeq, hi0]; simp [by rw [← huna, ← hiss]; exact h1, hw0, hpf]
                      · exact hzw_clear (Or.inl hw0) hpf h4 hum hdef o (by rw [hag, hlog]; exact ho)
                    · rw [hoeq, hi0]; simp [hw0]
                · rw [hoeq, hi0]; simp [by rw [← huna, ← hiss] at h1; exact h1]
              · by_cases hpf : c.retrans.probe_since = seq.FAR
                · rw [hpf] at hi0; rw [hoeq, hi0]
                  by_cases h10 : c.send.una = c.send.iss
                  · simp [h10]
                  · by_cases hw0 : c.send.window = 0#u64 <;> simp [h10, hw0]
                · exact hzw_clear (Or.inr hpr_far) hpf h4 hum hdef o (by rw [hag, hlog]; exact ho)
            · exact hp0 }

/-- **Modifying arrive (`Closing` / `LastAck` / `TimeWait`):** preserves `DeferredOriginRowInv`
across `Closing -> TimeWait`, `LastAck -> Closed`, `TimeWait` refresh/stay, and `TimeWait`
reopen (`accept_syn`). -/
theorem deferredOriginRowInv_closing
    {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {es : List (Entry Msg)}
    (hinv : DeferredOriginRowInv row inc)
    (hclose_state : (row'.state = .Closed ∨ row'.state = .TimeWait) ∧
      row'.retrans.first_handoff = .None)
    (hes : ∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
      (∃ t c, e = .wire (.closed t c))) :
    DeferredOriginRowInv row' (Inc.appendOwn inc (es.map Ev.entry)) := by
  have hag : (Inc.appendOwn inc (es.map Ev.entry)).agreed = inc.agreed :=
    TcpLayerTopFrame.appendOwn_agreed _ _
  have hlog : entries (Inc.appendOwn inc (es.map Ev.entry)).log = entries inc.log ++ es := by
    rw [TcpLayerTopFrame.appendOwn_entries, TcpLayerTopTimersTickRtoRmiLog.entries_map_entry]
  have hsync' : ∀ pre, pre <+: entries (Inc.appendOwn inc (es.map Ev.entry)).log →
      ∀ o, deferredRtoOrigin (Inc.appendOwn inc (es.map Ev.entry)).agreed pre = some o →
        o.syn = !(sndState (Inc.appendOwn inc (es.map Ev.entry)).agreed (proj pre)).synAcked := by
    intro pre hpre o ho
    rw [hlog] at hpre; rw [hag] at ho ⊢
    exact syn_prefix_sync_append_general inc.agreed es (entries inc.log) hinv.syn_prefix_sync
      hes pre hpre o ho
  exact
    { unheld_deferred := fun h1 _ h3 _ _ _ => by
        rcases hclose_state.1 with h | h
        · exact absurd h h1
        · exact absurd h h3
      due_clean_fh := fun _ => hclose_state.2
      flight_no_handoff := fun _ => hclose_state.2
      non_live_no_handoff := fun _ => hclose_state.2
      syn_prefix_sync := hsync'
      idle_probe_sync := fun _ _ hdef _ _ => by rw [hclose_state.2] at hdef; cases hdef }

end ModifyingArrivePreservation

section ResidualDischargesAndMeetsRfcPairing

/-- **Discharge `DeferredOriginResidual`:** builds `TcpLayerTopTimersTickResidual.DeferredOriginResidual`
for any slot from `DeferredOriginInv`, `RowsInvPlus`, and finite clock `s.clock.val < seq.FAR.val`. -/
theorem deferredOriginResidual_of_originInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hclk : s.clock.val < seq.FAR.val)
    (hinv : DeferredOriginInv mem s cs)
    {i : Usize} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i r) (last : (cs (slotRecordId i r)).getLast? = some inc) :
    TcpLayerTopTimersTickResidual.DeferredOriginResidual r inc := by
  have hi := hinv i r slot inc last
  have hbase := TcpLayerTopTimersTickResidual.deferred_origin_shape_base_of_rowsInvPlus
    rel rowsPlus slot last
  refine
    { unheld_deferred := fun h4 hum hret hhold =>
        hi.unheld_deferred h4.1 h4.2.1 h4.2.2 hum hret hhold
      origin_syn_probe := fun h4 hum hdef o ho => by
        have hrmi := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot h4 last
        have hiss_una : r.send.iss.val ≤ r.send.una.val := by
          obtain ⟨hiss, _⟩ := hrmi; exact hiss
        have htr := rowsPlus.reads slot last |> fun _ =>
          TcpLayerTopTimersTickRecordInputs.trace_of_rowsInvPlus rel reads rowsPlus slot last
        have hsyn : o.syn = decide (r.send.una = r.send.iss) := by
          have hs := hi.syn_prefix_sync _ (List.prefix_refl _) o ho
          have hfalse : (sndState inc.agreed inc.proto).synAcked = false ↔ r.send.una = r.send.iss :=
            TcpLayerTopTimersTickDeferredReceipt.synAcked_false_iff_una_eq_iss
              hrmi.2.2.2 h4 hiss_una hum htr
          rw [hs]
          cases hsy : (sndState inc.agreed inc.proto).synAcked
          · simp [hfalse.mp hsy]
          · have hne : r.send.una ≠ r.send.iss := fun heq => by
              have := hfalse.mpr heq; rw [hsy] at this; cases this
            simp [hne]
        exact ⟨hsyn, hi.idle_probe_sync h4 hum hdef o ho⟩
      una_since_lt_far := fun h4 hum hdef => (hbase h4 hum hdef).2 hclk
      deferred_syn_prefix := fun h4 huna_iss pre hpre _ origin horig => by
        have hs := hi.syn_prefix_sync pre hpre origin horig
        have hpre_f : (sndState inc.agreed (proj pre)).synAcked = false := by
          by_contra htrue
          have hbt : (sndState inc.agreed (proj pre)).synAcked = true := by
            cases hc : (sndState inc.agreed (proj pre)).synAcked <;> simp_all
          have hall : (sndState inc.agreed inc.proto).synAcked = true := by
            obtain ⟨suf, hsuf⟩ := hpre
            have hp : inc.proto = proj pre ++ proj suf := by
              change proj (entries inc.log) = _; rw [← hsuf, proj_append]
            rw [hp]
            exact synAcked_append_true inc.agreed (proj suf) (proj pre) hbt
          have hrmi := TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot h4 last
          have hmax_iss : r.send.max.val = r.send.iss.val := by
            have := hrmi.2.1; omega
          have hnosyn := hrmi.2.2.2.unsent_syn_no_syns h4 hmax_iss
          have hiss_n := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil
            inc.agreed inc.proto hnosyn
          have htr := TcpLayerTopTimersTickRecordInputs.trace_of_rowsInvPlus rel reads rowsPlus slot last
          have hfa := (TcpProtoSpec.SendStream.noIss_inv inc.proto
            htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hiss_n).synAcked
          rw [hall] at hfa; cases hfa
        rw [hs, hpre_f]; rfl }

/-- **Discharge `DeferredOriginFacts`:** builds `TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts`
from `DeferredOriginInv`, `RowsInvPlus`, and finite clock `s.clock.val < seq.FAR.val`. -/
theorem deferredOriginFacts_of_originInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hclk : s.clock.val < seq.FAR.val)
    (hinv : DeferredOriginInv mem s cs)
    {i : Usize} {r : conn.Conn Bf Rn} {inc : Inc Msg}
    (slot : SlotSome mem s i r) (last : (cs (slotRecordId i r)).getLast? = some inc) :
    TcpLayerTopTimersTickDeferredReceipt.DeferredOriginFacts r inc :=
  TcpLayerTopTimersTickResidual.deferredOriginFacts_of_rowsInvPlus rel rowsPlus slot last
    (deferredOriginResidual_of_originInv rel reads rowsPlus hclk hinv slot last)

/-- **Discharge `TickDeferredReceipt` (`unheld` + `heldExpiry` + `heldFuture`):**
closes `TickDeferredReceipt` for any `TcpTopInvPlus` state satisfying `DeferredOriginInv` and
finite clock `s.clock.val < seq.FAR.val`. -/
theorem tickDeferredReceipt_of_originInv
    (heldFuture : TcpLayerTopTimersTickRtoOk.SelectedTickReceipt laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es))
    (hinv_all : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
        (l : List (CallsEv Msg)) (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      s.clock.val < seq.FAR.val ∧ DeferredOriginInv mem s cs) :
    TcpLayerTopTimersTickRtoOk.TickDeferredReceipt laws config key := by
  refine TcpLayerTopTimersTickDeferredReceipt.tickDeferredReceipt_of_inputs heldFuture ?_
  intro s cs l h rel reads rowsPlus nb due
  obtain ⟨hclk, hinv⟩ := hinv_all s cs l h rel reads rowsPlus
  intro i row slot inc last
  exact ⟨rowsPlus.recovery slot last,
    deferredOriginFacts_of_originInv rel reads rowsPlus hclk hinv slot last⟩

/-- **Discharge `TickDeferredPlusReceipt` (`unheld` + `heldExpiry`):** upgrades
`TickDeferredReceipt` to `TickDeferredPlusReceipt` via `tickDeferredPlusReceipt_of_plain`
with zero extra invariants. -/
theorem tickDeferredPlusReceipt_of_originInv
    (heldFuture : TcpLayerTopTimersTickRtoOk.SelectedTickReceipt laws config key
      (fun row now => TcpLayerTopTimersTickRtoOk.TickHeldDeferred row now ∧
        ¬ TcpLayerTopTimersTickRtoOk.DeferredDeadlineDue row now)
      (some fun es => ∀ nm pair t, closeEv nm pair (.timerExpired t) ∉ es))
    (hinv_all : ∀ (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg))
        (l : List (CallsEv Msg)) (h : List LayerEv),
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInvPlus mem laws config key s cs l →
      s.clock.val < seq.FAR.val ∧ DeferredOriginInv mem s cs)
    (keepRecords : ∀ (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg))
        (l es : List (CallsEv Msg)) (h : List LayerEv) (i : Usize) (row current : conn.Conn Bf Rn)
        (eff : U64),
      TcpTopInvPlus mem laws config key s l h →
      TcpLayerTopTimersTickRtoOk.TickRowOut mem laws config key s l h i row eff false s' →
      SlotSome mem s' i current →
      current.state ≠ .Closed →
      (∀ inc, (cs' (slotRecordId i current)).getLast? = some inc →
        RowRecords (runsLaw laws) current inc)) :
    TcpLayerTopCloseArriveDuePlus.TickDeferredPlusReceipt laws config key :=
  TcpLayerTopCloseArriveDuePlus.tickDeferredPlusReceipt_of_plain
    (tickDeferredReceipt_of_originInv heldFuture hinv_all).unheld
    (tickDeferredReceipt_of_originInv heldFuture hinv_all).heldExpiry
    keepRecords

/-- **Discharge `deferred_syn_sync`:** closes both directions of `TickRecordResidual.deferred_syn_sync`
and `TickRecordSoundResidual.deferred_syn_sync` purely from `DeferredOriginRowInv` + `RowMatchesInc`
with zero `flight_probe_sync` or `TimerResentRange` assumptions. -/
theorem deferred_syn_sync_of_originInv
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key s l h)
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (rowsPlus : RowsInvPlus mem laws config key s cs l)
    (hinv : DeferredOriginInv mem s cs)
    (now : U64) {i : Usize} {r : conn.Conn Bf Rn}
    (slot : SlotSome mem s i r)
    (branch : TcpLayerTopTimersTickRtoShape.TickRtoBackoff r (effNow s now))
    (init : List (Inc Msg)) (inc : Inc Msg)
    (hcs : cs (slotRecordId i r) = init ++ [inc]) :
    ((deferredRtoOrigin inc.agreed (entries inc.log)).any (·.syn) = true →
      r.send.una = r.send.iss) ∧
    (r.send.una = r.send.iss → ∀ pre, pre <+: entries inc.log →
      earliestOutstanding inc.agreed (proj pre) = none →
      ∀ origin, deferredRtoOrigin inc.agreed pre = some origin → origin.syn = true) := by
  have hlast : (cs (slotRecordId i r)).getLast? = some inc := by simp [hcs]
  have hi := hinv i r slot inc hlast
  have h4 := TcpLayerTopTimersTickRecordInputs.hasFourTuple_of_wake_lt_far
    rowsPlus.rows slot branch.2.1.2
  have hfl := branch.2.2.2.2.1
  obtain ⟨hiss_una, _, _, hrmi⟩ :=
    TcpLayerTopTimersTickRecordInputs.rowMatchesInc_of_last rowsPlus.rows slot h4 last
  refine ⟨?_, ?_⟩
  · intro hany
    cases hd : deferredRtoOrigin inc.agreed (entries inc.log) with
    | none => rw [hd] at hany; cases hany
    | some o =>
      rw [hd] at hany
      have hsync_t : o.syn = true := by simpa using hany
      have hsnd := hi.syn_prefix_sync _ (List.prefix_refl _) o hd
      rw [hsync_t] at hsnd
      have hack_f : (sndState inc.agreed inc.proto).synAcked = false := by
        cases hc : (sndState inc.agreed inc.proto).synAcked <;> simp_all
      by_contra hne
      have hlt_iss : r.send.iss.val < r.send.una.val := by
        have hne' : r.send.una.val ≠ r.send.iss.val := fun he => hne (UScalar.eq_of_val_eq he)
        omega
      have hlt_max : r.send.iss.val < r.send.max.val := Nat.lt_trans hlt_iss hfl
      have hst_true := (hrmi.snd_sync h4 hlt_max).2.2.2.1
      rw [decide_eq_true hlt_iss] at hst_true
      rw [hack_f] at hst_true
      cases hst_true
  · intro huna_iss pre hpre _ origin horig
    have hs := hi.syn_prefix_sync pre hpre origin horig
    have hpre_f : (sndState inc.agreed (proj pre)).synAcked = false := by
      by_contra htrue
      have hbt : (sndState inc.agreed (proj pre)).synAcked = true := by
        cases hc : (sndState inc.agreed (proj pre)).synAcked <;> simp_all
      have hall : (sndState inc.agreed inc.proto).synAcked = true := by
        obtain ⟨suf, hsuf⟩ := hpre
        have hp : inc.proto = proj pre ++ proj suf := by
          change proj (entries inc.log) = _; rw [← hsuf, proj_append]
        rw [hp]
        exact synAcked_append_true inc.agreed (proj suf) (proj pre) hbt
      have hiss_none : r.send.iss.val < r.send.una.val → False := fun hlt => by
        rw [huna_iss] at hlt; exact Nat.lt_irrefl _ hlt
      -- Wait: if una = iss < max (flight!), our SYN IS the earliest segment at sndState.iss,
      -- so `synAcked` becomes `true` ONLY after our SYN was ACKed, i.e. `iss < una`.
      have htr := TcpLayerTopTimersTickRecordInputs.trace_of_rowsInvPlus rel reads rowsPlus slot last
      have hsyn_ack_true := hrmi.snd_sync h4 (by rw [← huna_iss]; exact hfl)
      have hfa : (sndState inc.agreed inc.proto).synAcked = false := by
        rw [hsyn_ack_true.2.2.2.1, huna_iss]
        simp
      rw [hall] at hfa; cases hfa
    rw [hs, hpre_f]; rfl

/-- Pure slot-step entry delta without mentioning `DeferredOrigin*` predicates: characterizes
whether an arrival or host call adds a clean new incarnation, leaves a slot's tracked origin
fields intact, or appends a `.received`/closed/`NonTimerProtoMut` entry matching ZWP and
`.SynReceived`/`.Closed`/`.TimeWait`/`.Listen` outcomes. -/
def OriginEntryDelta {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (inc inc' : Inc Msg) : Prop :=
  (inc'.agreed = inc.agreed ∧
    (∃ es, entries inc'.log = entries inc.log ++ es ∧
      (∀ e ∈ es, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm) ∨
        (∃ t c, e = .wire (.closed t c)) ∨ (∃ t, e = .timerExpired t) ∨ (∃ tx m, e = .sent tx m))) ∧
    ((row'.state = .Closed ∨ row'.state = .Listen ∨ row'.state = .TimeWait) ∧
      row'.retrans.first_handoff = .None) ∨
    (row'.state = row.state ∧ row'.isn = row.isn ∧ row'.send = row.send ∧
      row'.timers.retransmit = row.timers.retransmit ∧ row'.ecn.timer_hold = row.ecn.timer_hold ∧
      row'.retrans.first_handoff = row.retrans.first_handoff ∧
      row'.retrans.probe_since = row.retrans.probe_since ∧
      (∀ e ∈ (entries inc'.log).drop (entries inc.log).length, NonTimerProtoMut e)))

/-- Host-level pure slot transition relation for `DeferredOriginInv` (no `DeferredOrigin*`
predicates in the interface). -/
def OriginSlotDelta {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s s' : Tcp M Bf Rn Rw Ow) (cs cs' : Nat → List (Inc Msg)) : Prop :=
  ∀ i row', SlotSome mem s' i row' → ∀ inc', (cs' (slotRecordId i row')).getLast? = some inc' →
    (∃ row inc, SlotSome mem s i row ∧ (cs (slotRecordId i row)).getLast? = some inc ∧
      OriginEntryDelta row row' inc inc') ∨
    (row'.retrans.first_handoff = .None ∧ row'.timers.retransmit = seq.FAR ∧
      (∀ e ∈ entries inc'.log, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)))

/-- Lift any `OriginSlotDelta` transition across `DeferredOriginInv`. -/
theorem deferredOriginInv_of_slotDelta {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    (hinv : DeferredOriginInv mem s cs)
    (hdelta : OriginSlotDelta mem s s' cs cs') :
    DeferredOriginInv mem s' cs' := by
  intro i row' slot' inc' hlast'
  rcases hdelta i row' slot' inc' hlast' with ⟨row, inc, slot, hlast, hdet⟩ | ⟨hfh, hret, hclean⟩
  · have hi := hinv i row slot inc hlast
    obtain ⟨hag, ⟨es, hlog, hes_gen⟩, hnl_or⟩ := hdet
    have hsync' : ∀ pre, pre <+: entries inc'.log → ∀ o, deferredRtoOrigin inc'.agreed pre = some o →
        o.syn = !(sndState inc'.agreed (proj pre)).synAcked := by
      intro pre hpre o ho
      rw [hlog] at hpre; rw [hag] at ho ⊢
      exact syn_prefix_sync_append_any_non_deferred inc.agreed es (entries inc.log)
        hi.syn_prefix_sync hes_gen pre hpre o ho
    rcases hnl_or with ⟨hnl, hfh⟩ | ⟨hst, hisn, hsend, hret, hhold, hfh, hpr, hnt_drop⟩
    · exact
        { unheld_deferred := fun h1 h2 h3 _ _ _ => by
            rcases hnl with h | h | h
            · exact absurd h h1
            · exact absurd h h2
            · exact absurd h h3
          due_clean_fh := fun _ => hfh
          flight_no_handoff := fun _ => hfh
          non_live_no_handoff := fun _ => hfh
          syn_prefix_sync := hsync'
          idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }
    · have hlog_drop : entries inc'.log = entries inc.log ++ (entries inc'.log).drop (entries inc.log).length := by
        rw [hlog, List.drop_left]
      exact deferredOriginRowInv_of_fields hi hag hlog_drop hnt_drop hst hisn hsend hret hhold hfh hpr
  · refine
      { unheld_deferred := fun _ _ _ _ hf _ => absurd hret hf
        due_clean_fh := fun _ => hfh
        flight_no_handoff := fun _ => hfh
        non_live_no_handoff := fun _ => hfh
        syn_prefix_sync := by
          have hnone_all : ∀ xs : List (Entry Msg),
              (∀ e ∈ xs, NonTimerProtoMut e ∨ (∃ rx rm, e = .received rx rm)) →
              deferredRtoOrigin inc'.agreed xs = none := by
            intro xs hxs
            refine List.reverseRecOn xs rfl (fun pre0 e0 ih => ?_)
            have hpre0 := ih (fun x hx => hxs x (List.mem_append_left _ hx))
            rcases hxs e0 (by simp) with hnt | ⟨rx, rm, rfl⟩
            · rw [nonTimerProtoMut_append_deferredOrigin inc'.agreed [e0] pre0
                (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hnt)]
              exact hpre0
            · rw [deferredRtoOrigin_snoc_received_eq, hpre0]
              split_ifs <;> rfl
          intro pre hpre o ho
          rw [hnone_all pre (fun e he => hclean e (hpre.subset he))] at ho
          cases ho
        idle_probe_sync := fun _ _ hdef _ _ => by rw [hfh] at hdef; cases hdef }

/-- **Paired `MeetsRfc` theorem for `WithDeferredOriginInv`:** lifts `TcpTopInvPlus`'s `MeetsRfc`
obligation over `WithDeferredOriginInv` (`TcpTopRel` paired with `DeferredOriginInvWitness`),
discharging `init`, `unblocked`, and `pull`/`refused` internally while isolating non-invariant
slot-step deltas (`OriginSlotDelta`) for `calls`, `prepare`, and `arrive`. -/
theorem meetsRfc_pair_deferredOriginInv
    {mem : memory.Memory M Bf Rn Rw Ow}
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀))
    (init_rel : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] [])
    (prepare_plus : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64),
      TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h →
      ∃ (o : LayerOut) (s' : Tcp M Bf Rn Rw Ow),
        (tcpTakes mem).LayerInst.prepare s now = ok (o, s') ∧
        TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s'
          (l ++ prepareCalls o) (h ++ prepareOut o) ∧
        (tcpHostForm config.receive_bytes key).At
          ((tcpHostForm config.receive_bytes key).clock l now) (prepareCalls o) ∧
        OnTime (tcpHostForm config.receive_bytes key) l (prepareCalls o)
          ((tcpHostForm config.receive_bytes key).clock l now)
          ((tcpHostForm config.receive_bytes key).clock l now) ∧
        ∀ cs cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog l) cs →
          HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ prepareCalls o)) cs' →
          DeferredOriginInv mem s cs → DeferredOriginInv mem s' cs')
    (call_step_inv : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
        (now : U64) (call : TcpProtoSpec.HostCalls.Call)
        (H : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h)
        (cs : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      DeferredOriginInv mem s cs →
      ∃ (r : TcpProtoSpec.HostCalls.Return) (s' : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)),
        (tcpTakes mem).call s now call = ok (r, s') ∧
        TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es) (h ++ [.above (.return_ r)]) ∧
        (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
        OnTime (tcpHostForm config.receive_bytes key) l es
          ((tcpHostForm config.receive_bytes key).clock l now)
          ((tcpHostForm config.receive_bytes key).clock l now) ∧
        ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ es)) cs' ∧
          DeferredOriginInv mem s' cs')
    (arrive_step_inv : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
        (now : U64) (b : Bl)
        (H : TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s l h)
        (cs : Nat → List (Inc Msg)),
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      DeferredOriginInv mem s cs →
      ∃ (s' : Tcp M Bf Rn Rw Ow) (es : List (CallsEv Msg)) (lo : List Down),
        (tcpTakes mem).arrive s now b = ok (s', lo) ∧
        TcpTopInvPlus mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s' (l ++ es)
          (h ++ lo.map LayerEv.down) ∧
        (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es ∧
        OnTime (tcpHostForm config.receive_bytes key) l es
          ((tcpHostForm config.receive_bytes key).clock l now)
          ((tcpHostForm config.receive_bytes key).clock l now) ∧
        ∃ cs', HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
            (toHostLog (l ++ es)) cs' ∧
          DeferredOriginInv mem s' cs') :
    let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
    MeetsRfc (tcpTakes mem) (tcpHostForm config.receive_bytes key)
      (fun l' => TcpProtoSpec.Untimed.Trace (tcpLocalConfigOf config.receive_bytes) key 0
        tcpEndpointConfig (toHostLog l'))
      TcpProtoSpec.HostCalls.tcpFront TcpProtoSpec.HostCalls.tcpBack (fun _ _ => True)
      (WithDeferredOriginInv mem laws config key (TcpTopInvPlus mem laws config key)) := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let Inv := WithDeferredOriginInv mem laws config key (TcpTopInvPlus mem laws config key)
  refine
    { init := ?_
      agree := fun H => H.1.kept.agree
      trace := fun H => H.1.kept.trace
      pull := ?_
      call := ?_
      arrive := ?_
      prepare := ?_
      unblocked := ?_ }
  · refine ⟨s₀, init_rel, ?_⟩
    obtain ⟨cs0, hR0, hRows0, hNb0, hDue0⟩ := init_rel.witness
    have hR_nil : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog []) (fun _ => []) := by
      simpa [toHostLog] using TcpLayerTopCloseLog.hostReads_nil
        (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
    have hcs_eq := HostReads.deterministic hR0 hR_nil
    refine ⟨cs0, hR0, hRows0, hNb0, hDue0, ?_⟩
    rw [hcs_eq]
    exact deferredOriginInv_new hBuf hRuns hRows hOwed arenas s₀ start
  · intro s l h now H
    obtain ⟨cs, hR, hRowsP, hNb, hDue, hinv⟩ := H.2
    obtain ⟨p, s', es, hpull, H', hAt, hOT, ⟨cs', hR', hinv'⟩, href⟩ :=
      deferredOriginInv_pull now H.1 hR hinv
    obtain ⟨csP', hRP', hRowsP', hNbP', hDueP'⟩ := H'.witness
    have hcs_eq := HostReads.deterministic hRP' hR'
    refine ⟨p, s', es, hpull, ⟨H', ⟨cs', hR', hcs_eq ▸ hRowsP', hcs_eq ▸ hNbP', hcs_eq ▸ hDueP', hinv'⟩⟩,
      hAt, hOT, ?_⟩
    intro x hx why htrue
    obtain ⟨s'', es', href', H'', hAt', hOT', cs'', hR'', hinv''⟩ := href x hx why htrue
    obtain ⟨csP'', hRP'', hRowsP'', hNbP'', hDueP''⟩ := H''.witness
    have hcs_eq'' := HostReads.deterministic hRP'' hR''
    exact ⟨s'', es', href', ⟨H'', ⟨cs'', hR'', hcs_eq'' ▸ hRowsP'', hcs_eq'' ▸ hNbP'', hcs_eq'' ▸ hDueP'', hinv''⟩⟩,
      hAt', hOT'⟩
  · intro s l h now call H _
    obtain ⟨cs, hR, _, _, _, hinv⟩ := H.2
    obtain ⟨r, s', es, hcall, H', hAt, hOT, cs', hR', hinv'⟩ := call_step_inv now call H.1 cs hR hinv
    obtain ⟨csP', hRP', hRowsP', hNbP', hDueP'⟩ := H'.witness
    have hcs_eq := HostReads.deterministic hRP' hR'
    exact ⟨r, s', es, hcall, ⟨H', ⟨cs', hR', hcs_eq ▸ hRowsP', hcs_eq ▸ hNbP', hcs_eq ▸ hDueP', hinv'⟩⟩,
      hAt, hOT⟩
  · intro s l h now b H
    obtain ⟨cs, hR, _, _, _, hinv⟩ := H.2
    obtain ⟨s', es, lo, harr, H', hAt, hOT, cs', hR', hinv'⟩ := arrive_step_inv now b H.1 cs hR hinv
    obtain ⟨csP', hRP', hRowsP', hNbP', hDueP'⟩ := H'.witness
    have hcs_eq := HostReads.deterministic hRP' hR'
    exact ⟨s', es, lo, harr, ⟨H', ⟨cs', hR', hcs_eq ▸ hRowsP', hcs_eq ▸ hNbP', hcs_eq ▸ hDueP', hinv'⟩⟩,
      hAt, hOT⟩
  · intro s l h now H
    obtain ⟨cs, hR, _, _, _, hinv⟩ := H.2
    obtain ⟨o, s', hprep, H', hAt, hOT, hkeep⟩ := prepare_plus now H.1
    obtain ⟨cs', hR', hRows', hNb', hDue'⟩ := H'.witness
    exact ⟨o, s', hprep, ⟨H', ⟨cs', hR', hRows', hNb', hDue', hkeep cs cs' hR hR' hinv⟩⟩,
      hAt, hOT⟩
  · intro s l h H
    obtain ⟨cs, hR, _, _, _, hinv⟩ := H.2
    obtain ⟨s', hu, _, hinv'⟩ := deferredOriginInv_unblocked H.1.toRel hinv
    obtain ⟨s'₁, hu1, H'⟩ := TcpLayerTopRowsInvPlusPrepare.unblocked_step_plus H.1
    obtain rfl := ok_inj (hu1.symm.trans hu)
    obtain ⟨csP', hRP', hRowsP', hNbP', hDueP'⟩ := H'.witness
    have hcs_eq := HostReads.deterministic hRP' hR
    exact ⟨s'₁, hu, ⟨H', ⟨cs, hR, hcs_eq ▸ hRowsP', hcs_eq ▸ hNbP', hcs_eq ▸ hDueP', hinv'⟩⟩⟩

end ResidualDischargesAndMeetsRfcPairing

end PureDeferredOriginInv

#print axioms deferredOriginInv_new
#print axioms deferredOriginInv_unblocked
#print axioms deferredOriginInv_of_same_host
#print axioms deferredOriginInv_of_slot_step
#print axioms deferredOriginRowInv_pull_report
#print axioms deferredOriginInv_pull
#print axioms deferredOriginRowInv_host_status_or_set
#print axioms deferredOriginRowInv_host_send
#print axioms deferredOriginRowInv_host_receive
#print axioms deferredOriginRowInv_host_close
#print axioms deferredOriginRowInv_host_abort
#print axioms deferredOriginRowInv_host_open_passive
#print axioms deferredOriginRowInv_host_open_active
#print axioms deferredOriginRowInv_arm_deferred
#print axioms deferredOriginRowInv_tick_calm
#print axioms deferredOriginRowInv_tick_backoff
#print axioms deferredOriginRowInv_tick_deferred_backoff
#print axioms deferredOriginRowInv_tick_close_or_return
#print axioms deferredOriginRowInv_tick_ecn_release
#print axioms deferredOriginRowInv_seat_syn_iss
#print axioms deferredOriginRowInv_restart_after_idle
#print axioms deferredOriginRowInv_offer_unarmed
#print axioms deferredOriginRowInv_emit
#print axioms deferredOriginRowInv_unsent
#print axioms deferredOriginInv_arrive_non_modifying
#print axioms deferredOriginRowInv_arrive_icmp
#print axioms deferredOriginRowInv_accept_syn
#print axioms deferredOriginRowInv_synSent
#print axioms deferredOriginRowInv_synReceived
#print axioms deferredOriginRowInv_openData
#print axioms deferredOriginRowInv_closing
#print axioms deferredOriginResidual_of_originInv
#print axioms deferredOriginFacts_of_originInv
#print axioms tickDeferredReceipt_of_originInv
#print axioms tickDeferredPlusReceipt_of_originInv
#print axioms deferred_syn_sync_of_originInv
#print axioms deferredOriginInv_of_slotDelta
#print axioms meetsRfc_pair_deferredOriginInv

end TcpLayerTopTimersDeferredOriginInv


