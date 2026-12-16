import StackProofs.Top.Glue.PollUdpRetainedBundlePull
import UdpLayer.Step.Prepare

/-! Native UDP `prepare` and prepared-datagram `SendableOut` bridge on
`RetainedUdpBundleState` over `retainedUdpForm`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section RetainedPrepare

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem

private abbrev uRowsPr (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native prepared-datagram witness for `RetainedUdpBundleState`, pairing
`Ready` with the `Udp.sendable = ok true` witness on ordinary entries. -/
structure RetainedReady (mem : memory.Memory UM U P Rows Addr) (s1 : UdpState) (n : Usize)
    (hd : fictionet_core.layer.Header Rd) : Prop where
  ready : Ready mem s1 n hd
  sendable : ∀ at' sock met pay m rest,
    s1.chosen = at' → (uRowsPr mem).row s1.rows at' = ok (some sock) →
    View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay →
    (unspecOf m.entry && acquiringOf s1.bootstrap.mode) = false →
    Udp.sendable mem s1 m = ok true

/-- Outcome of `Layer.prepare` on `RetainedUdpBundleState`. -/
structure RetainedPrepareOut (mem : memory.Memory UM U P Rows Addr)
    (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (s : UdpState) (l : List RetainedUdpEvent) (h : List UdpPullHistoryItem)
    (q : RunWithConfig) (tagged : List (Usize × Udp.Host.PendingSend))
    (now : U64) (o : Option (fictionet_core.layer.Header Rd)) (s1 : UdpState) : Prop where
  prepare : (UdpLayer mem).prepare s now = ok (o, s1)
  state : RetainedUdpBundleState mem c₀ facts₀ n s1 l h q tagged
  clears_deferral : s.send_error = none → s.deferred_at ≠ core.num.U64.MAX → now ≠ s.deferred_at →
    s1.deferred_at = core.num.U64.MAX
  idle : o = none → ∀ s'', (UdpTakes mem).pull s1 now = ok (.Nothing, s'') →
    s1.send_error = none ∧ q.res.udp.errors = [] ∧
    (∀ i sock, i.val < n.val → (uRowsPr mem).row s1.rows i = ok (some sock) →
      sock.tx.len = 0#usize ∨
        (s1.deferred_at = now ∧ s1.deferred_at ≠ core.num.U64.MAX ∧ sock.deferred = true))
  ready : ∀ hd, o = some hd → hd.len.val ≤ 65535 ∧ RetainedReady mem s1 n hd
  send_error : s1.send_error = s.send_error
  deferred_at : s.send_error = none → s1.deferred_at = core.num.U64.MAX ∨ s1.deferred_at = now
  fresh : ∀ hd, o = some hd → ∀ sock,
    (uRowsPr mem).row s1.rows s1.chosen = ok (some sock) →
    sock.deferred = true → s1.deferred_at = core.num.U64.MAX

theorem RetainedUdpNormalBody.with_turn_chosen {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'}
    {n turn' chosen' : Usize} {tagged : List (Usize × Udp.Host.PendingSend)}
    (b : RetainedUdpNormalBody mem c s q ups n tagged) :
    RetainedUdpNormalBody mem c { s with turn := turn', chosen := chosen' } q ups n tagged := by
  cases b; constructor <;> assumption

private theorem resolved_of_nonzero (addr : addresses.Address) (s4 : U32) (s6 : U128)
    (nonzero : (toAddress addr).zero = false) : resolved addr s4 s6 = ok addr := by
  cases addr with
  | V4 bytes =>
    have h : core.num.U32.from_be_bytes bytes ≠ 0#u32 := by
      intro hz
      have hval : (core.num.U32.from_be_bytes bytes).val = 0 := by rw [hz]; rfl
      rw [CodecMeaning.u32_from_be_bytes, beNat_zero_iff] at hval
      have : (toAddress (.V4 bytes)).zero = true := by
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hval
      rw [this] at nonzero
      cases nonzero
    simp [resolved, lift, h]
  | V6 bytes =>
    have h : core.num.U128.from_be_bytes bytes ≠ 0#u128 := by
      intro hz
      have hval : (core.num.U128.from_be_bytes bytes).val = 0 := by rw [hz]; rfl
      rw [CodecMeaning.u128_from_be_bytes, beNat_zero_iff] at hval
      have : (toAddress (.V6 bytes)).zero = true := by
        simpa [toAddress, Udp.Host.Address.zero, Udp.Host.Address.octets] using hval
      rw [this] at nonzero
      cases nonzero
    simp [resolved, lift, h]

/-- `Layer.prepare` on `RetainedUdpBundleState`: holds back on pending errors,
deferred queues, or unsendable heads (which `pull` refuses rather than returning
`Nothing`), and otherwise selects a `RetainedReady` datagram. -/
theorem RetainedUdpBundleState.prepare {mem : memory.Memory UM U P Rows Addr}
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsPr mem)) {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : RetainedUdpBundleState mem c₀ facts₀ n s l h q tagged) (now : U64) :
    ∃ o s1, RetainedPrepareOut mem c₀ facts₀ n s l h q tagged now o s1 := by
  let c := cfgWithLive c₀ q.live
  cases hse : s.send_error with
  | some f =>
    have hNotU : s.send_error_at ≠ UNFIT := by
      rcases st.notUnfit with h0 | hne
      · rw [hse] at h0; cases h0
      · exact hne
    let stopped : UdpState := { s with chosen := core.num.Usize.MAX }
    have hStopped : stopped.send_error = some f := hse
    have hAt : stopped.send_error_at ≠ UNFIT := hNotU
    refine ⟨none, stopped, ⟨?_, ⟨st.run, st.kept, st.notUnfit, st.body.with_chosen, st.slotSound⟩,
      ?_, ?_, (fun _ h => (by cases h)), rfl, ?_, (fun _ h => (by cases h))⟩⟩
    · simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse, stopped]
    · intro h; rw [hse] at h; cases h
    · intro _ s'' hpull
      rw [pull_ip_refusal_effect mem stopped now hStopped hAt] at hpull
      obtain ⟨_, _, hrep⟩ := Library.bind_ok_inv hpull
      cases (Prod.mk.inj (Library.ok_inj hrep)).1
    · intro h; rw [hse] at h; cases h
  | none =>
    have herrs : q.res.udp.errors = [] := by rw [st.body.errs, hse]
    obtain ⟨s0, r, hss⟩ := select_sender_retained rows st.body now
    have hse0 : s0.send_error = none := hss.send_error.trans hse
    rcases r with _ | at'
    · refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
        ⟨by simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse]; rw [hss.sel]; simp,
         ⟨st.run, st.kept, Or.inl hse0, hss.body.with_chosen, st.slotSound⟩,
         fun _ h1 h2 => hss.cleared h1 h2,
         fun _ _ _ => ⟨hse0, herrs, hss.found⟩,
         fun _ h => (by cases h), hss.send_error, fun _ => hss.deferred_at, fun _ h => (by cases h)⟩⟩
    · obtain ⟨hatn, sock, hsock, hne⟩ := hss.found
      obtain ⟨es, met, pay, hTx⟩ := (hss.body.fifo at' sock hatn hsock).tx
      cases es with
      | nil => exact (hne (UScalar.eq_of_val_eq (by simpa using hTx.view.len))).elim
      | cons m rest =>
        have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
        have hfirst : Udp.first mem s0 at' = ok (some m) := (first_effect mem _ _ _).mpr (.socket hsock hfr)
        let stopped : UdpState := { s0 with
          chosen := core.num.Usize.MAX
          send_error := none }
        have firstStopped : Udp.first mem stopped at' = ok (some m) := hfirst
        have hB := hss.body.boot.mode
        have hrow0 : ∀ i, ∃ o, (uRowsPr mem).row s0.rows i = ok o := fun i =>
          let ⟨o, _, acc⟩ := rows.law.agree s0.rows i; ⟨o, acc.row⟩
        have hunsp : unspecified_source mem m s0.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
          rw [← UdpLayerMemory.with_boot mem hB]
          exact unspecified_source_spec mem c.boot m s0.bootstrap hss.body.bootstrapMode
        have refutePullUnsendable : ∀ (hNotLocal : Bool) (hVer : Verdict mem { s0 with chosen := core.num.Usize.MAX } at' false false hNotLocal)
            (hStep : (UdpTakes mem).pull { s0 with chosen := core.num.Usize.MAX } now =
              Udp.unsendable mem { s0 with chosen := core.num.Usize.MAX } at' now),
            ∀ s'', (UdpTakes mem).pull { s0 with chosen := core.num.Usize.MAX } now = ok (.Nothing, s'') → False := by
          intro hNotLocal hVer hStep s'' hpull
          obtain ⟨o1, back1, acc1⟩ := rows.law.agree s0.rows at'
          obtain rfl := Library.ok_inj (acc1.row.symm.trans hsock)
          obtain ⟨qPop, hPop, _⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            mem.coreconvertAsMutSelf_PayloadSliceU8Inst hTx.view
          let s0c : UdpState := { s0 with chosen := core.num.Usize.MAX }
          have href := refuse_spec mem s0c at' sock back1 acc1.row_mut qPop hPop
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, bodyRef, _⟩ :=
            (hss.body.with_chosen (chosen' := core.num.Usize.MAX)).pop_at_row rows hatn hsock hne href none s0c.send_error_at
              q.res.udp.host.sent [] rfl (Nat.zero_le _) (Or.inl rfl)
          let uRef : UdpState := { s0c with rows := back1 (some { sock with tx := qPop, wait_v6 := .None }) }
          have hURefEq : { uRef with send_error := none, send_error_at := s0c.send_error_at } = uRef := by
            cases s0; simp only [uRef, s0c] at *; cases hse0; rfl
          rw [hURefEq] at bodyRef
          have hRowRef : (uRowsPr mem).row uRef.rows at' = ok (some { sock with tx := qPop, wait_v6 := .None }) := by
            show (uRowsPr mem).row (back1 (some { sock with tx := qPop, wait_v6 := .None })) at' = _
            rw [(rows.law.write s0.rows at' sock back1 acc1.row_mut _).rows at', ite_eq_left rfl]
          obtain ⟨o2, back2, acc2⟩ := rows.law.agree uRef.rows at'
          obtain rfl := Library.ok_inj (acc2.row.symm.trans hRowRef)
          obtain ⟨sock', hck2, _⟩ := bodyRef.socket_check_source_row hM rows hatn hRowRef acc2.row_mut
          have hUn := unsendable_of_run mem (now := now) (.checked hVer (.dropped href) (.some acc2.row_mut hck2))
          rw [hStep, hUn] at hpull
          cases hNotLocal <;> simp [answerOf] at hpull
        by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
        · have hus : unspecified_source mem m s0.bootstrap = ok true := by rw [hunsp, hU]
          obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified mem s0 m = ok b ∧
              (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧
                BootsNow (uRowsPr mem) s0.rows n m ∧ fits_family m.remote m.len s0.size4_max s0.size6_max = ok true) := by
            rw [← UdpLayerMemory.with_boot mem hB]
            exact sendable_unspecified_spec mem c.boot s0 hss.body.bootstrapMode m n hss.body.count hrow0
          cases b with
          | false =>
            obtain ⟨fit, hfit, _⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
            have hVer : Verdict mem { s0 with chosen := core.num.Usize.MAX } at' false false fit :=
              .unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hfit
            refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
              ⟨by simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse]; rw [hss.sel]; simp [hfirst, hus, Udp.prepare_unspecified, hb],
               ⟨st.run, st.kept, Or.inl hse0, hss.body.with_chosen, st.slotSound⟩,
               fun _ h1 h2 => hss.cleared h1 h2,
               fun _ s'' hpull => (refutePullUnsendable fit hVer (by
                 simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse0]
                 have selected := hss.idem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
                 simp only [hse0] at selected
                 rw [selected]
                 have sendableStopped : Udp.sendable_unspecified mem stopped m = ok false := hb
                 simp only [stopped] at firstStopped sendableStopped
                 simp [firstStopped, hus, sendableStopped]) s'' hpull).elim,
               fun _ h => (by cases h), hss.send_error, fun _ => hss.deferred_at, fun _ h => (by cases h)⟩⟩
          | true =>
            obtain ⟨hUb, hbn, hfam⟩ := hbv.1 rfl
            have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
              obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
              rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
            obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
              simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
            obtain ⟨lLen, hlLen⟩ : ∃ lLen, fictionet_interface_datagrams.length i = ok lLen := by
              unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
            obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i true = ok rq := by
              unfold send_of; split <;> simp [hlLen]
            have hile : i.val ≤ 65535 := by have := UdpLayerSend.header_val; simp only [Udp.maxLength] at hsmall; omega
            have hun1 : bootOf m.entry = true := (Bool.and_eq_true _ _ |>.mp hUb).1
            have hB' : mem.BOOTSTRAP = ok .Acquiring := by
              rw [hB]; cases hcb : c.boot with
              | Acquiring => rfl
              | Off => rw [hcb] at hU; simp [acquiringOf] at hU
            refine ⟨some (UdpBuild.header i rq), { s0 with chosen := at' },
              ⟨by simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse]; rw [hss.sel]
                  simp [hfirst, hus, Udp.prepare_unspecified, hb, hi, hrq],
               ⟨st.run, st.kept, Or.inl hse0, hss.body.with_chosen, st.slotSound⟩,
               fun _ h1 h2 => hss.cleared h1 h2, fun h => (by cases h),
               fun hd hhd => ?_, hss.send_error, fun _ => hss.deferred_at,
               fun _ _ sk hsk hd => hss.fresh at' rfl sk hsk hd⟩⟩
            rw [Option.some.injEq] at hhd; subst hhd
            refine ⟨hile,
              ⟨hse0, at', sock, met, pay, m, rest, m.local, true, rfl, hatn, hsock, hTx.view,
               hfam, hi, hrq, rfl, Or.inr ⟨rfl, rfl, hun1, hB', hbn⟩⟩,
              fun at2 sk2 met2 pay2 m2 rest2 hch2 hrow2 hv2 hNoU => ?_⟩
            subst hch2; rw [hsock] at hrow2; obtain rfl := Option.some.inj (Library.ok_inj hrow2)
            obtain ⟨hEqL, _, _⟩ := view_det hTx.view hv2
            obtain rfl := (List.cons.inj hEqL).1
            rw [hss.body.bootstrapMode, hU] at hNoU; cases hNoU
        · have hus : unspecified_source mem m s0.bootstrap = ok false := by rw [hunsp]; simpa using hU
          obtain ⟨b, hb, hbv⟩ := sendable_spec mem s0 m
          cases b with
          | false =>
            have hSend0 : ∃ ps0, RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m ps0 := by
              cases hP : pendingAtRow at' tagged with
              | nil => rw [hP] at hTx; cases hTx.sends
              | cons ps0 _ => rw [hP] at hTx; cases hTx.sends with | cons hs0 _ => exact ⟨ps0, hs0⟩
            obtain ⟨ps0, hSend0⟩ := hSend0
            obtain ⟨o0, hEnt0, _, _, _, _, hKind0⟩ := hSend0.outbound
            have hNz0 : (toAddress m.local).zero = false := by
              rcases hKind0 with hbs | hrv | ⟨_, _, hNz, _⟩ | ⟨_, hNz, _, _⟩
              · exact absurd (by simp [hEnt0, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
              · exact absurd (by simp [hEnt0, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
              · exact hNz
              · exact hNz
            have hAwaits : Udp.awaits_source mem { s0 with chosen := core.num.Usize.MAX } m = ok false :=
              accepted_ordinary_never_awaits_source mem _ m hNz0
            obtain ⟨fit, hfit, _⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
            have hHeldF : Udp.held_source mem { s0 with chosen := core.num.Usize.MAX } m = ok false := by
              cases fit with
              | false => exact held_source_false_of_unfit mem _ m c.addrs hss.body.config.addresses hfit
              | true =>
                rcases hKind0 with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨_, _, _, hChkU⟩
                · exact absurd (by simp [hEnt0, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
                · exact absurd (by simp [hEnt0, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
                · exfalso; exact Bool.false_ne_true (hbv.mpr ⟨Or.inl (by simp [hEnt0, hH, checkedOf]), hfit⟩)
                · unfold Udp.held_source
                  rw [hSend0.sameFamily, bind_ok, hss.body.config.source4, hss.body.config.source6,
                    UdpEffect.check_eq hss.body.config.addresses, hChkU, bind_ok,
                    bind_ok, hfit, bind_ok]; rfl
            have hVer : Verdict mem { s0 with chosen := core.num.Usize.MAX } at' false false (fit && withdrawnOf m.entry) :=
              .specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hHeldF hAwaits hfit
            refine ⟨none, { s0 with chosen := core.num.Usize.MAX },
              ⟨by simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse]; rw [hss.sel]; simp [hfirst, hus, hb],
               ⟨st.run, st.kept, Or.inl hse0, hss.body.with_chosen, st.slotSound⟩,
               fun _ h1 h2 => hss.cleared h1 h2,
               fun _ s'' hpull => (refutePullUnsendable (fit && withdrawnOf m.entry) hVer (by
                 simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull, hse0]
                 have selected := hss.idem { s0 with chosen := core.num.Usize.MAX } rfl rfl rfl
                 simp only [hse0] at selected
                 rw [selected]
                 have sendableStopped : Udp.sendable mem stopped m = ok false := hb
                 simp only [stopped] at firstStopped sendableStopped
                 simp [firstStopped, hus, sendableStopped]) s'' hpull).elim,
               fun _ h => (by cases h), hss.send_error, fun _ => hss.deferred_at, fun _ h => (by cases h)⟩⟩
          | true =>
            obtain ⟨hSrcOr, hfam⟩ := hbv.1 rfl
            have hSend0 : ∃ ps0, RetainedSendOf c q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m ps0 := by
              cases hP : pendingAtRow at' tagged with
              | nil => rw [hP] at hTx; cases hTx.sends
              | cons ps0 _ => rw [hP] at hTx; cases hTx.sends with | cons hs0 _ => exact ⟨ps0, hs0⟩
            obtain ⟨ps0, hSend0⟩ := hSend0
            obtain ⟨o0, hEnt0, _, _, _, _, hKind0⟩ := hSend0.outbound
            have haddrR : resolved m.local s0.source4 s0.source6 = ok m.local := by
              rcases hKind0 with hbs | hrv | ⟨_, hcs, _, _⟩ | ⟨hW, hNz, hAbs, _⟩
              · exact absurd (by simp [hEnt0, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]) hU
              · exact absurd (by simp [hEnt0, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]) hU
              · rw [hss.body.config.source4, hss.body.config.source6]; exact hcs.resolved
              · exfalso
                rcases hSrcOr with hHO | hSO
                · simp [hEnt0, hW, checkedOf] at hHO
                · rw [hss.body.config.source4, hss.body.config.source6] at hSO
                  obtain ⟨_, source⟩ := src_facts hss.body.config.cfg_ok (Or.inl hSO)
                    (resolved_of_nonzero m.local c.s4 c.s6 hNz)
                  exact hAbs source.host
            have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
              obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len s0.size4_max s0.size6_max
              rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
            obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
              simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
            obtain ⟨lLen, hlLen⟩ : ∃ lLen, fictionet_interface_datagrams.length i = ok lLen := by
              unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
            obtain ⟨rq, hrq⟩ : ∃ rq, send_of m.local m.remote m.entry i false = ok rq := by
              unfold send_of; split <;> simp [hlLen]
            have hile : i.val ≤ 65535 := by have := UdpLayerSend.header_val; simp only [Udp.maxLength] at hsmall; omega
            refine ⟨some (UdpBuild.header i rq), { s0 with chosen := at' },
              ⟨by simp only [Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare, hse]; rw [hss.sel]; simp [hfirst, hus, hb, haddrR, hi, hrq],
               ⟨st.run, st.kept, Or.inl hse0, hss.body.with_chosen, st.slotSound⟩,
               fun _ h1 h2 => hss.cleared h1 h2, fun h => (by cases h),
               fun hd hhd => ?_, hss.send_error, fun _ => hss.deferred_at,
               fun _ _ sk hsk hd => hss.fresh at' rfl sk hsk hd⟩⟩
            rw [Option.some.injEq] at hhd; subst hhd
            refine ⟨hile,
              ⟨hse0, at', sock, met, pay, m, rest, m.local, false, rfl, hatn, hsock, hTx.view,
               hfam, hi, hrq, rfl, Or.inl ⟨rfl, fun b0 hb0 => by
                 rw [hB, Result.ok.injEq] at hb0; subst hb0; simpa using hU, haddrR⟩⟩,
              fun at2 sk2 met2 pay2 m2 rest2 hch2 hrow2 hv2 _ => ?_⟩
            subst hch2; rw [hsock] at hrow2; obtain rfl := Option.some.inj (Library.ok_inj hrow2)
            obtain ⟨hEqL, _, _⟩ := view_det hTx.view hv2
            obtain rfl := (List.cons.inj hEqL).1
            exact hb

/-- Bridge from `RetainedReady` + `RetainedSendOf` to `SendableOut` on the
committed request `committedReq packet.request packet.taken.source`. -/
theorem prepared_sendable_ipSend {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {s1 : UdpState} {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {hd : fictionet_core.layer.Header Rd}
    {at' : Usize} {sock : Socket U P} {met : Slice Meta} {pay : Slice U8} {m : Meta} {rest : List Meta}
    {addrR : fictionet_core.addresses.Address} {initializing : Bool}
    {pay2 : List U8} {packet : Udp.Host.PendingSend}
    (b : RetainedUdpNormalBody mem c s1 q ups n tagged)
    (hReady : RetainedReady mem s1 n hd)
    (hch : s1.chosen = at') (hsock : (uRowsPr mem).row s1.rows at' = ok (some sock))
    (hv : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.tx (m :: rest) met pay)
    (hfam : fits_family m.remote m.len s1.size4_max s1.size6_max = ok true)
    (hadd : HEADER + m.len = ok hd.len)
    (hrq : send_of addrR m.remote m.entry hd.len initializing = ok hd.requested)
    (hcase : (initializing = false ∧ (∀ b0, mem.BOOTSTRAP = ok b0 → (unspecOf m.entry && acquiringOf b0) = false) ∧
        resolved m.local s1.source4 s1.source6 = ok addrR) ∨
      (initializing = true ∧ addrR = m.local ∧ bootOf m.entry = true ∧
        mem.BOOTSTRAP = ok .Acquiring ∧ BootsNow (uRowsPr mem) s1.rows n m))
    (hSend : RetainedSendOf c q.udp.host.ports q.udp.host.bootstrap pay2 m packet)
    (hBounds : m.offset.val + m.len.val ≤ pay2.length) :
    packet.taken.ended = false ∧
    ∃ (A : Udp.IpAddrs) (sp : U16),
      SendableOut c q.udp.host (committedReq packet.request packet.taken.source)
        (some (toAddress m.local)) addrR m hd.len hd.requested A sp := by
  have hLive : ∀ o : Outbound, m.entry = .Outbound o.srcPort o.check o.tos o.ttl o.df →
      o.check ≠ .Withdrawn ∧ o.check ≠ .Revoked := by
    intro o hEnt
    rcases hcase with ⟨_, hNoU, hRes⟩ | ⟨_, _, hBootT, _, _⟩
    · have hNoUc := hNoU c.boot b.boot.mode
      have hSendable := hReady.sendable at' sock met pay m rest hch hsock hv (by rw [b.bootstrapMode]; exact hNoUc)
      obtain ⟨answer, hCall, hSpec⟩ := sendable_spec mem s1 m
      have hAnswer := Library.ok_inj (hCall.symm.trans hSendable)
      obtain ⟨hSO, _⟩ := hSpec.mp hAnswer
      obtain ⟨o2, hEnt2, _, _, _, _, hKind2⟩ := hSend.outbound
      have hChkEq : o.check = o2.check :=
        congrArg (fun entry => match entry with
          | .Outbound _ check _ _ _ => check
          | _ => SourceCheck.Unchecked) (hEnt.symm.trans hEnt2)
      rw [hChkEq]
      rcases hKind2 with hbs | hrv | ⟨hH, _, _, _⟩ | ⟨hW, hNz, hAbs, _⟩
      · exfalso; have : (unspecOf m.entry && acquiringOf c.boot) = true := by
          simp [hEnt2, hbs.unspecified, hbs.acquiring, unspecOf, acquiringOf]
        rw [this] at hNoUc; cases hNoUc
      · exfalso; have : (unspecOf m.entry && acquiringOf c.boot) = true := by
          simp [hEnt2, hrv.revoked, hrv.boot.acquiring, unspecOf, acquiringOf]
        rw [this] at hNoUc; cases hNoUc
      · rw [hH]; exact ⟨(by intro h; cases h), (by intro h; cases h)⟩
      · exfalso
        rcases hSO with hHO | hSOk
        · simp [hEnt2, hW, checkedOf] at hHO
        · rw [b.config.source4, b.config.source6] at hSOk hRes
          obtain ⟨_, source⟩ := src_facts b.config.cfg_ok (Or.inl hSOk)
            (resolved_of_nonzero m.local c.s4 c.s6 hNz)
          exact hAbs source.host
    · rw [hEnt] at hBootT; cases hC : o.check <;> simp [hC, bootOf] at hBootT ⊢
  obtain ⟨hEndF, hSendComm⟩ := hSend.toSendOf_committed hLive
  have hCase' : ResolvedSend c m addrR initializing ∨
      InitSend c q.udp.host (committedReq packet.request packet.taken.source) m addrR initializing := by
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h1, h2 c.boot b.boot.mode, by rw [← b.config.source4, ← b.config.source6]; exact h3⟩
    · refine Or.inr ⟨h1, h2, unspecOf_of_bootOf_eq h3, ?_⟩
      obtain ⟨_, j, sj, hat⟩ := h5
      obtain ⟨o, ho⟩ := hSendComm.outbound
      have hcb : c.boot = .Acquiring := Result.ok_injective (b.boot.mode.symm.trans h4)
      simp only [sendFactsOf, List.any_eq_true, beq_iff_eq]
      refine ⟨portOfSock sj, (b.boot.ports _).2 ⟨j, sj,
        ⟨hat.below, hat.row, (by rw [hat.port_eq]; exact hat.port_ne), hat.acquiring, hcb⟩, rfl⟩, ?_⟩
      simp [portOfSock, hat.port_eq, ho.entry, portOfEntry, ho.src_port]
  exact ⟨hEndF, sendable_ipSend b.config.size4_max b.config.size6_max b.config.cfg_ok hfam hadd hrq
    hSendComm hBounds hCase'⟩

end RetainedPrepare

#print axioms RetainedUdpBundleState.prepare
#print axioms prepared_sendable_ipSend

end StackGlue.Poll
