import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.SendBoot
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto
import UdpLayer.Record.Build.IpSend
import UdpLayer.Record.Build.Meta

/-! # Send keeps `Sim`

`send_sim`: every send call is handled: IP options, oversize sends, invalid
or missing sources and full or absent send queues refuse synchronously, and an
accepted send is `rfc/udp`'s `take` event; `Sim` is kept. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Every send call is handled totally (`admits := True`): IP options refuse
synchronously (`OptionsUnsupported`), oversize sends refuse synchronously
(`DoesNotFit`), invalid/missing sources refuse synchronously, full or absent
send queues refuse synchronously (`BufferFull`), and accepted sends are
`rfc/udp`'s `take` event reporting their resolved source address, keeping `Sim`. -/
theorem send_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hmaxp : facts.maxPorts = some c.slotCount) :
    ∃ x s', Returns (Udp.call mem s now (.Send req) out) (x, s', out)
      (∃ ev q', SendStep mem facts q req x out c s' ups n ev q' ∧
        SendQueueUpdate mem (c := c) s s' q q' (ups ++ [.answer (x, out)]) n g ev) := by
  have hs4 := hs.config.source4
  have hs6 := hs.config.source6
  have hz4 := hs.config.size4_max
  have hz6 := hs.config.size6_max
  have hsA := hs.config.addresses
  have ⟨hg, hgn, hperm⟩ := rowView
  set busy : Bool := !q.sending.isEmpty || facts.maxPorts == some 0 with hbusydef
  set stepF : Udp.Host.SendFacts :=
    { sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy } with hstepFdef
  have hstepFact : (Udp.Host.Ev.step (Message := Msg) (.send stepF (sendOf req))
      (.send (.refused .optionsUnsupported))).Factual facts q := by
    show stepF = { facts.sendFacts q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy }
    rw [hstepFdef, hsendFacts]
  have hopt_empty : core.slice.Slice.is_empty req.options = ok (decide (req.options.length = 0)) := by
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (core.slice.Slice.is_empty_spec req.options)
    rw [hb, Result.ok.injEq]
    by_cases h0 : req.options.length = 0
    · rw [decide_eq_true h0]; simpa [h0] using hbv
    · rw [decide_eq_false h0]
      cases b
      · rfl
      · exfalso; exact h0 (by simpa using hbv)
  by_cases hopt : req.options.length = 0
  swap
  · -- Non-empty IP options: refused synchronously with `OptionsUnsupported`.
    have hoptF : core.slice.Slice.is_empty req.options = ok false := by
      rw [hopt_empty, decide_eq_false hopt]
    have hsend : Udp.send mem s req =
        ok (.Sent (.Refused .OptionsUnsupported), s) := by
      unfold Udp.send; rw [hoptF, bind_ok]; rfl
    have hoptPos : 0 < (sendOf req).options.length := by
      simp only [sendOf, octs_length]
      have : req.options.val.length ≠ 0 := hopt
      omega
    refine ⟨some (.Sent (.Refused .OptionsUnsupported)), s,
        { returns := by simp [Udp.call, hsend],
          after := ⟨.step (.send stepF (sendOf req)) (.send (.refused .optionsUnsupported)), q,
                  { factual := hstepFact,
                    step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := ⟨⟨0, rfl, hoptPos⟩, rfl⟩, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl }),
                    below := rfl,
                    above := rfl,
                    up := .cons rfl .nil,
                    down := rfl,
                    sim := sim_ups hs (fun i => by rw [handlePort_append]) }, ⟨rfl, fun _ => rfl⟩⟩ }⟩
  have hoptT : core.slice.Slice.is_empty req.options = ok true := by
    rw [hopt_empty, decide_eq_true hopt]
  have hopt_nil : (sendOf req).options = [] := by
    simp [sendOf, List.eq_nil_of_length_eq_zero hopt]
  have hdatalen : (sendOf req).data.length = (Slice.len req.data).val := by
    simp [sendOf, octs_length, slice_len_val]
  set effF : Udp.Host.SendFacts := sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with heffF
  have heffBusy : stepF = { effF with sendQueueBusy := busy } := by
    rw [hstepFdef, heffF]
  have hbfit_ex : ∃ bfit, fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok bfit ∧
      (bfit = true ↔ Udp.Host.SendFits effF (sendOf req)) := by
    have hfrag : effF.localFragmentation = false := by
      rw [heffF]; rfl
    have hroute : effF.route = [] := by
      rw [heffF]; rfl
    have hdst_fam : (sendOf req).destination.isV4 =
        (match req.destination with | .V4 _ => true | .V6 _ => false) := by
      simp only [sendOf]
      cases req.destination <;> rfl
    have hmms : effF.mmsS = (match req.destination with
        | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
      rw [heffF]
      show (if (sendOf req).destination.isV4 then c.z4.val else c.z6.val) = _
      rw [hdst_fam]
      cases req.destination <;> simp [hz4, hz6]
    cases hdst : req.destination with
    | V4 a =>
      have hdst4 : (sendOf req).destination.isV4 = true := by rw [hdst_fam, hdst]
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V4 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) hdst4 hdatalen hopt_nil hroute (by simp [sendOf]; scalar_tac)
        (by simp [sendOf]; scalar_tac) hfrag hmms
    | V6 a =>
      have hdst6 : (sendOf req).destination.isV4 = false := by rw [hdst_fam, hdst]
      rw [hdst] at hmms
      exact UdpLayerSend.fits_family_rfc (.V6 a) (Slice.len req.data) s.size4_max s.size6_max
        effF (sendOf req) hdst6 hdatalen hopt_nil hroute (by simp [sendOf]; scalar_tac)
        (by simp [sendOf]; scalar_tac) hfrag hmms
  obtain ⟨bfit, hbfit, hbfitv⟩ := hbfit_ex
  cases bfit
  · -- Does not fit: refused synchronously.
    have hnotfit : ¬ Udp.Host.SendFits (stepF) (sendOf req) := by
      rw [heffBusy]
      intro h; have := hbfitv.2 h; cases this
    have hsend : Udp.send mem s req =
        ok (.Sent (.Refused .DoesNotFit), s) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp
    refine ⟨some (.Sent (.Refused .DoesNotFit)), s,
        { returns := by simp [Udp.call, hsend],
          after := ⟨.step (.send stepF (sendOf req)) (.send (.refused .doesNotFit)), q,
                  { factual := hstepFact,
                    step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := ⟨hnotfit, rfl⟩, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl }),
                    below := rfl,
                    above := rfl,
                    up := .cons rfl .nil,
                    down := rfl,
                    sim := sim_ups hs (fun i => by rw [handlePort_append]) }, ⟨rfl, fun _ => rfl⟩⟩ }⟩
  · -- Fits: a send under the bootstrap permission, or one whose source is chosen and checked.
    obtain ⟨racq, hracq, hrN, hrS⟩ := acquiring_of_spec   hRows hs
      req.source req.src_port req.destination
    rcases racq with _ | j
    swap
    · exact send_boot_sim mem hM hP hRows hs now rowView req out facts
        hsendFacts hoptT hopt_nil hdatalen hbfit hbfitv hracq (hrS j rfl)
    have hnb : ∀ a, req.source = some a →
        Udp.Host.InitializationSend (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination) = false := by
      intro a ha
      cases hI : Udp.Host.InitializationSend (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
          (toAddress a) (toAddress req.destination)
      · rfl
      · exfalso
        unfold Udp.Host.InitializationSend at hI
        simp only [Bool.and_eq_true] at hI
        obtain ⟨⟨⟨hb, hv4⟩, hz⟩, hbc⟩ := hI
        have hany := hrN rfl a ha (bootSendOf_of hv4 hz hbc)
        simp only [sendFactsOf, sendOf] at hb
        rw [hany] at hb; cases hb
    obtain ⟨rc, hrc, hrcm⟩ := choose_source_spec (X := X) mem hcfg hs4 hs6 hsA req q.host busy hnb
    cases rc with
    | Err why =>
      have hsend : Udp.send mem s req =
          ok (.Sent (.Refused why), s) := by
        unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]; simp [hracq, hrc]
      refine ⟨some (.Sent (.Refused why)), s,
          { returns := by simp [Udp.call, hsend],
            after := ⟨.step (.send stepF (sendOf req)) (.send (.refused (udpSendRefusalOf why))), q,
                    { factual := hstepFact,
                      step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := ⟨hrcm, rfl⟩, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl }),
                      below := rfl,
                      above := rfl,
                      up := .cons rfl .nil,
                      down := rfl,
                      sim := sim_ups hs (fun i => by rw [handlePort_append]) }, ⟨rfl, fun _ => rfl⟩⟩ }⟩
    | Ok loc =>
      obtain ⟨hssrc, hsok, hres⟩ := hrcm
      have hsmall_req : (Slice.len req.data).val + 8 ≤ Udp.maxLength := by
        obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok req.destination (Slice.len req.data) s.size4_max s.size6_max
        rw [hbfit, Result.ok.injEq] at hb2
        exact hb2v hb2.symm
      have hdata_le_half : req.data.length + req.data.length ≤ Usize.max := by
        have hdl := slice_len_val req.data
        have hmx : 4294967295 ≤ Usize.max := by scalar_tac
        simp only [Udp.maxLength] at hsmall_req
        omega
      obtain ⟨A, hsf⟩ := src_facts hcfg hsok hres
      have hA := hsf.same_ip
      have hmemA := hsf.host
      have hgrpA := hsf.not_group
      have hzeroA := hsf.not_zero
      set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
      have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
      have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
      obtain ⟨sc, hscv⟩ : ∃ sc, UdpEffect.checkOf c.s4 c.s6 c.addrs loc = sc := ⟨_, rfl⟩
      have hsc : check mem.AddressListInst c.s4 c.s6 s.addresses loc = ok sc := by
        rw [UdpEffect.check_eq hsA, hscv]
      obtain ⟨t', bq, hqa⟩ :=
        queue_anywhere_loop_spec (X := X) mem hM hP hRows req.destination loc
          req.dst_port (.Outbound req.src_port sc tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)) req.data n n.val 0#usize s.rows
          (by simp) (by simp) hs.count
          (fun i si _ hi hsi => by
            obtain ⟨es, met, pay, htq⟩ := (hg i si hi hsi).tx
            have hv := htq.view
            have := hv.fitsP
            exact ⟨es, met, pay, { view := hv, room := by omega }⟩)
      have hloop := hqa.loop
      have hcnt' := hqa.row_count
      have hbm := hqa.queued
      cases bq
      · -- Every send queue is busy or too small, or there are zero socket rows: `BufferFull`.
        obtain ⟨hsame, hfull⟩ := hbm
        have hsend : Udp.send mem s req =
            ok (.Sent (.Refused .BufferFull), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none => simp [hracq, hrc, hs4, hs6, hsc, htos0 ht', Udp.queue_anywhere, hs.count, hloop,
              UdpBuild.dfMode_result]
          | some t => simp [hracq, hrc, hs4, hs6, hsc, htos1 t ht', Udp.queue_anywhere, hs.count, hloop,
              UdpBuild.dfMode_result]
        have href_bf : Udp.Host.RefusalAllowed (stepF)
            (sendOf req) .bufferFull := by
          rw [heffBusy]
          by_cases hsc0 : c.slotCount = 0
          · left; simp [hbusydef, hmaxp, hsc0]
          · have hsc_pos : 0 < Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows := by rw [hs.slots]; omega
            rw [udpSlotCount_eq mem.fictionet_corelayerRowsSelf_RowsSocketInst s.rows n hs.count] at hsc_pos
            obtain ⟨k, hk⟩ := List.length_pos_iff_exists_mem.1 hsc_pos
            rw [List.mem_filter, List.mem_range] at hk
            obtain ⟨hkn, hk2⟩ := hk
            obtain ⟨hkb, s0, hs0⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hk2
            let i0 : Usize := UScalar.ofNatCore k hkb
            have hi0v : i0.val = k := UScalar.ofNatCore_val_eq hkb
            obtain ⟨es1, met1, pay1, hfull1⟩ := hfull i0 s0 (by simp) (by omega) hs0
            have hv1 := hfull1.view
            have hcase := hfull1.full
            obtain ⟨es0, met0, pay0, htq0⟩ := (hg i0 s0 (by omega) hs0).tx
            have hv0 := htq0.view
            have hcap0 := htq0.cap
            have hfa0 := htq0.sends
            obtain ⟨rfl, -, rfl⟩ := view_det hv1 hv0
            rcases hcase with hne | hlt
            · left
              have hqne : q.sending ≠ [] := by
                cases es1 with
                | nil => exact absurd rfl hne
                | cons _ _ =>
                  cases hgk : g i0.val with
                  | nil => rw [hgk] at hfa0; cases hfa0
                  | cons x xs =>
                    have hmem : x ∈ (List.range n.val).flatMap g := by
                      rw [List.mem_flatMap]
                      exact ⟨k, List.mem_range.2 hkn, by rw [← hi0v, hgk]; exact List.mem_cons_self⟩
                    intro hnil
                    have := hperm.mem_iff.1 hmem
                    rw [hnil] at this; cases this
              have hne_bool : q.sending.isEmpty = false := by
                cases hqs : q.sending with
                | nil => exact absurd hqs hqne
                | cons _ _ => rfl
              simp [hbusydef, hne_bool]
            · right
              refine ⟨c.cap, by rw [heffF]; rfl, ?_⟩
              rw [hdatalen, slice_len_val]; omega
        have hupBF : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Refused .BufferFull)), out)]) i =
            handlePort ups i := fun i => by rw [handlePort_append]
        have hslots' : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst t' = c.slotCount := by
          rw [udpSlotCount_replace mem.fictionet_corelayerRowsSelf_RowsSocketInst hs.count hcnt' (fun i _ => by simp [hsame]), hs.slots]
        refine ⟨some (.Sent (.Refused .BufferFull)), { s with rows := t' },
            { returns := by simp [Udp.call, hsend],
              after := ⟨.step (.send stepF (sendOf req)) (.send (.refused .bufferFull)), q,
                      { factual := hstepFact,
                        step := (Udp.Host.runStep_step_iff.mpr { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h), step := ⟨href_bf, rfl⟩, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl }),
                        below := rfl,
                        above := rfl,
                        up := .cons rfl .nil,
                        down := rfl,
                        sim := ?_ }, ⟨rfl, hsame⟩⟩ }⟩
        refine sim_frame hs [.rows] [] (by sim_same) (by sim_kept) ?_
        sim_rest
        case count => exact hcnt'
        case slots => exact hslots'
        case ports => exact fun p => by rw [hs.ports p]; simp [BoundAt.rows_iff hsame]
        case apart => exact fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2
        case rows => exact ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact row_congr (hg i si hi hsi) rfl (hupBF i),
                             fun i hi hsi => by rw [hsame] at hsi; rw [hupBF]; exact hgn i hi hsi, hperm⟩
        case boot => exact boot_same hs.boot rfl hsame
      · -- Queued onto row `j`: `.take` event.
        obtain ⟨j, s0, q', hqat⟩ := hbm
        have hjn := hqat.lt
        have hjs0 := hqat.row
        have hpush := hqat.push
        have hrow' := hqat.rows
        set o : fictionet_interface_datagrams.IpSend Unit Unit :=
          (UdpBuild.ipSend loc req.destination PROTOCOL tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment) () ()) with hodef
        have hans : answerUp (some (.Sent (.Sent o (some loc))), out)
            (.taken (sendOf req) (some (toAddress loc))) := by
          refine ⟨sendOf req, { taken := rfl, destination := rfl, tos := ?_, ttl := ?_, df_mode := ?_ }⟩
          · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [hodef, h, sendOf]
          · simp [hodef, sendOf, UdpBuild.explicitDfMode]
        have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) i =
            handlePort ups i := fun i => by rw [handlePort_append]
        have hsend : Udp.send mem s req =
            ok (.Sent (.Sent o (some loc)), { s with rows := t' }) := by
          unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
          cases ht' : req.tos with
          | none =>
              simp [hracq, hrc, hs4, hs6, hsc, htos0 ht', Udp.queue_anywhere, hs.count, hloop, hodef,
                UdpBuild.dfMode_result]
          | some t =>
              simp [hracq, hrc, hs4, hs6, hsc, htos1 t ht', Udp.queue_anywhere, hs.count, hloop, hodef,
                UdpBuild.dfMode_result]
        have h0 := hg j s0 hjn hjs0
        obtain ⟨es0, met0, pay0, htq0⟩ := h0.tx
        have hv0 := htq0.view
        have hcap0 := htq0.cap
        have hfa0 := htq0.sends
        have hover0 : pay0.length + req.data.length ≤ Usize.max := by have := hv0.fitsP; omega
        obtain ⟨b, q1, hpo⟩ := push_tx_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP hv0 loc req.destination req.dst_port
            (.Outbound req.src_port sc tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)) req.data hover0
        have hpush1 := hpo.call
        have htrue1 := hpo.queued
        rw [hpush, Result.ok.injEq, Prod.mk.injEq] at hpush1
        obtain ⟨rfl, rfl⟩ := hpush1
        obtain ⟨at', met', pay', hpq⟩ := htrue1 rfl
        have hpaylen' := hpq.pay_len
        have hv' := hpq.view
        have hkeep := hpq.keeps
        have hread := hpq.reads
        have hsendOf : SendOf c pay'.val (UdpBuild.queueMeta loc req.destination req.dst_port at' (Slice.len req.data) (.Outbound req.src_port sc tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)))
            ⟨sendOf req, some (toAddress loc), false⟩ := by
          refine
            { outbound := ⟨{ srcPort := req.src_port, check := sc, tos := tos, ttl := req.ttl, df := UdpBuild.explicitDfMode req.dont_fragment },
                { entry := rfl, src_port := rfl, tos := ?_, ttl := ?_, df := by simp [sendOf, UdpBuild.explicitDfMode]
                  source := Or.inl
                    { specified := fun hU => by subst hU; exact check_not_unspecified c.s4 c.s6 c.addrs loc hscv,
                      not_revoked := fun hR => by subst hR; exact check_not_revoked c.s4 c.s6 c.addrs loc hscv,
                      resolved := hres,
                      held := hsok.imp id (fun ho => ⟨ho, by
                        rw [(check_held_of_other c.s4 c.s6 c.addrs loc req.destination ho).1] at hscv
                        exact hscv.symm⟩) } }⟩
              destination := rfl, dst_port := rfl, data := ?_, no_options := ⟨hopt_nil, rfl⟩, reported := rfl
              source := hssrc, fits := hsmall_req
              ended := revokedEntry_false rfl (fun hR => by subst hR; exact check_not_revoked c.s4 c.s6 c.addrs loc hscv) }
          · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
          · cases h : req.ttl <;> simp [h, sendOf]
          · rw [hread]; rfl
        have hallow_take : ∃ o : Udp.Host.IpSend,
            Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
          have hipA : Udp.Host.ipAddrs (toAddress loc) (sendOf req).destination = some A := by
            dsimp only [sendOf]
            match loc, req.destination, A, hA with
            | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
            | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
          have hsfits : Udp.Host.SendFits effF (sendOf req) := hbfitv.1 rfl
          have hdf := UdpClause.datagramFits_iff.mp (UdpClause.sendFits_iff.mp hsfits).datagram
          have hchkAddrs : (Udp.Host.sendCtx effF (sendOf req) A).checksumAddrs = A := by
            rw [heffF]
            cases A <;> rfl
          set outBytes : Udp.Bytes :=
            Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩
              (Udp.transmittedChecksum (Udp.computedChecksum A
                (Udp.layout ⟨(sendOf req).srcPort, (sendOf req).dstPort, (sendOf req).data⟩ 0)))
          have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress loc) := by
            rw [heffF]; exact hssrc
          have hinitF : Udp.Host.InitializationSend effF (toAddress loc) (sendOf req).destination = false := by
            simp [Udp.Host.InitializationSend, hzeroA]
          have hsrcOk : Udp.Host.SourceOk effF (toAddress loc) (sendOf req).destination :=
            Or.inl ⟨by rw [heffF]; exact hmemA, hgrpA, hzeroA⟩
          refine ⟨{ ipv6 := !(sendOf req).destination.isV4
                    source := (toAddress loc).octets
                    destination := (sendOf req).destination.octets
                    protocol := Udp.protocolNumber.toNat
                    tos := Udp.Host.sendTos (sendOf req).tos
                    hopLimit := (sendOf req).ttl.map UInt8.toNat
                    dfMode := (sendOf req).dfMode
                    initializing := false
                    options := []
                    payload := outBytes },
            UdpClause.sent_allowed_iff.mpr ⟨toAddress loc,
              { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := hopt_nil.symm, hop_limit := rfl,
                tos := rfl, df_mode := rfl, initializing := hinitF.symm, receiver_limit := rfl,
                source := hssrc', reported_eq := (fun a ha => by rw [Option.some.injEq] at ha; exact ha.symm),
                source_ok := hsrcOk, owns_port := (by rw [heffF]; rfl), fits := hsfits,
                encoded := ⟨A, hipA, UdpClause.encodes_iff.mpr ⟨_,
                  { src_port := hdf.src_port, dst_port := hdf.dst_port, length := hdf.length,
                    octets := rfl, checksum := Or.inl (by rw [hchkAddrs]) }⟩⟩ }⟩⟩
        have hslots' : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst t' = c.slotCount := by
          rw [udpSlotCount_replace mem.fictionet_corelayerRowsSelf_RowsSocketInst hs.count hcnt' (fun i _ => by
            rw [hrow']; by_cases e : i = j
            · subst e; simp only [↓reduceIte]; exact ⟨fun _ => ⟨s0, hjs0⟩, fun _ => ⟨_, rfl⟩⟩
            · simp [e]), hs.slots]
        have nextRows : RowsWithSends mem c { s with rows := t' }
            { q with sending := q.sending ++ [⟨sendOf req, some (toAddress loc), false⟩] }
            (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) n
            (fun i => if i = j.val then g i ++ [⟨sendOf req, some (toAddress loc), false⟩] else g i) := by
          refine ⟨(fun i si hi hsi => ?_), (fun i hi hsi => ?_), ?_⟩
          · rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hrow'] at hsi
            by_cases e : i = j
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              simp only [↓reduceIte]
              refine { handle := (by rw [hup]; exact h0.handle), rx := RxQueue.socket h0.rx rfl rfl rfl rfl, tx := ⟨_, met', pay', { view := hv', cap := (by rw [hpaylen']; exact hcap0), sends := ?_ }⟩ }
              have hkeep_fa : ∀ {l1 : List Meta} {l2 : List Udp.Host.Taken},
                  List.Forall₂ (SendOf c pay0.val) l1 l2 →
                  (∀ e ∈ l1, octetsOf pay'.val e = octetsOf pay0.val e) →
                  List.Forall₂ (SendOf c pay'.val) l1 l2 := by
                intro l1 l2 hfa hk
                induction hfa with
                | nil => exact .nil
                | cons h _ ih =>
                  refine .cons ?_ (ih fun e he => hk e (List.mem_cons_of_mem _ he))
                  exact { h with data := by rw [hk _ List.mem_cons_self]; exact h.data }
              have hfa_app : ∀ {l1 l1' : List Meta}
                  {l2 l2' : List Udp.Host.Taken},
                  List.Forall₂ (SendOf c pay'.val) l1 l2 → List.Forall₂ (SendOf c pay'.val) l1' l2' →
                  List.Forall₂ (SendOf c pay'.val) (l1 ++ l1') (l2 ++ l2') := fun h1 h2 => by
                induction h1 with
                | nil => exact h2
                | cons h _ ih => exact .cons h ih
              exact hfa_app (hkeep_fa hfa0 hkeep) (List.Forall₂.cons hsendOf .nil)
            · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
              rw [ite_eq_right e] at hsi
              simp only [hev, ↓reduceIte]
              exact row_congr (hg i si hi hsi) rfl (hup i)
          · rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hrow'] at hsi
            by_cases e : i = j
            · rw [ite_eq_left e] at hsi; simp at hsi
            · have hev : i.val ≠ j.val := fun ev => e (UScalar.eq_of_val_eq ev)
              rw [ite_eq_right e] at hsi
              simp only [hev, ↓reduceIte]
              obtain ⟨h1, h2⟩ := hgn i hi hsi
              exact ⟨h1, by rw [hup]; exact h2⟩
          · exact (perm_flatMap_set g n.val j.val ⟨sendOf req, some (toAddress loc), false⟩ hjn).trans
              (hperm.append_right _)
        refine ⟨some (.Sent (.Sent o (some loc))), { s with rows := t' },
            { returns := by simp [Udp.call, hsend],
              after := ⟨.take (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req) (some (toAddress loc)),
                { q with sending := q.sending ++ [⟨sendOf req, some (toAddress loc), false⟩] },
                      { factual := by show sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) = facts.sendFacts _ _ _; rw [hsendFacts],
                        step := (Udp.Host.runStep_take_iff.mpr { allowed := hallow_take, host := rfl, sending := rfl, errors := rfl, ephemeral_binds := rfl }),
                        below := rfl,
                        above := rfl,
                        up := .cons hans .nil,
                        down := rfl,
                        sim := ?_ }, ⟨j, s0, q', hjn, hjs0, hrow', nextRows⟩⟩ }⟩
        refine sim_frame hs [.rows] [.sending] (by sim_same) (by sim_kept) ?_
        sim_rest
        case count => exact by rw [show ({ s with rows := t' } : Udp X M P R AD).rows = t' from rfl, hcnt']
        case slots => exact hslots'
        case ports =>
          intro p
          rw [hs.ports p]
          constructor
          · rintro ⟨i, si, hbi, rfl⟩
            have hi := hbi.lt
            have hsi := hbi.row
            have hpi := hbi.bound
            by_cases e : i = j
            · subst e; rw [hjs0, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact ⟨i, { s0 with tx := q' }, { lt := hjn, row := (by rw [hrow']; simp), bound := hpi }, rfl⟩
            · exact ⟨i, si, { lt := hi, row := (by rw [hrow', ite_eq_right e]; exact hsi), bound := hpi }, rfl⟩
          · rintro ⟨i, si, hbi, rfl⟩
            have hi := hbi.lt
            have hsi := hbi.row
            have hpi := hbi.bound
            rw [hrow'] at hsi
            by_cases e : i = j
            · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
              exact ⟨i, s0, { lt := hjn, row := hjs0, bound := hpi }, rfl⟩
            · rw [ite_eq_right e] at hsi
              exact ⟨i, si, { lt := hi, row := hsi, bound := hpi }, rfl⟩
        case apart =>
          intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          rw [hrow'] at hs1 hs2
          by_cases e1 : i1 = j
          · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
            rw [ite_eq_right (Ne.symm hne)] at hs2
            exact hs.apart i1 i2 s0 s2 hi1 hi2 hjs0 hs2 hp1 hp2 hne
          · rw [ite_eq_right e1] at hs1
            by_cases e2 : i2 = j
            · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
              exact hs.apart i1 i2 s1 s0 hi1 hi2 hs1 hjs0 hp1 hp2 hne
            · rw [ite_eq_right e2] at hs2
              exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
        case rows => exact Exists.intro (fun k => if k = j.val then g k ++ [⟨sendOf req, some (toAddress loc), false⟩] else g k) nextRows
        case boot => exact boot_replace hs.boot rfl j s0 { s0 with tx := q' } hjs0 hrow' rfl rfl rfl rfl

theorem send_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hmaxp : facts.maxPorts = some c.slotCount) :
    ∃ x s', Returns (Udp.call mem s now (.Send req) out) (x, s', out)
      (∃ ev q', SendStep mem facts q req x out c s' ups n ev q') := by
  obtain ⟨g, rowView⟩ := hs.rows
  obtain ⟨x, next, sent⟩ :=
    send_sim_from_rows mem hM hP hRows hcfg hs now rowView req out facts hsendFacts hmaxp
  obtain ⟨ev, after, step, _⟩ := sent.after
  exact ⟨x, next, sent.returns, ev, after, step⟩

end UdpLayerSim
