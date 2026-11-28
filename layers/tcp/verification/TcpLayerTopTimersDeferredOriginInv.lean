import TcpLayerTopTimersTickResidual
import TcpLayerTopTimersRowEmitResidual
import TcpLayerTopTimersRowUnsentCond
import TcpLayerTopRowsInvPlusHost
import TcpLayerTopRowsInvPlusPrepare
import TcpLayerTopRowsInvPlusArrive
import TcpLayerTopCloseCall
import TcpLayerTopCloseAbort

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

end TcpLayerTopTimersDeferredOriginInv
