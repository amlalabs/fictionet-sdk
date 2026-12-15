import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Deferred
import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Memory
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Effect.Unsendable
import UdpLayer.Effect.First
import UdpLayer.Lemmas.Sim.ResolutionFailure
import UdpLayer.Lemmas.Sim.HeldRefusal
import RfcFormUdp.ResolutionForm

/-! # Pull keeps `Sim`

`pull_sim`: `Takes.pull` hands up a queued IP SEND refusal under `rfc/udp`'s
`deliverError` rule (RFC 1122 3.4, 4.1.4), or refuses up a queued send that no
longer fits IP's `MMS_S` under its `failSend` rule (RFC 1191 6.2; RFC 8201
5.2), checking its socket's sources again, and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The application-visible event of a pull, with any subsequent transfer
from a failed socket head into the SEND-result slot. -/
inductive PullRun (rows : R) (n reportAt : Usize) (q : Udp.Host.Run) : List (Udp.Host.Ev Msg) → Udp.Host.Run → Prop
  /-- No event. -/
  | none : PullRun rows n reportAt q [] q
  /-- One run step. -/
  | one (e : Udp.Host.Ev Msg) (q' : Udp.Host.Run) (step : Udp.Host.RunStep (Message := Msg) q e q') :
      PullRun rows n reportAt q [e] q'
  /-- Handing up an IP error frees the slot for an owed resolution result. -/
  | refill (reason : StackBoundary.SendRefusal) (cleared : Udp.Host.Run) (popped : TxPop)
      (delivered : Udp.Host.RunStep (Message := Msg) q (.deliverError reason) cleared)
      (room : cleared.errors = [])
      (failed : ∃ i sock, reportAt = i ∧ i.val < n.val ∧
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row rows i = ok (some sock) ∧
        sock.wait_v6 = .Failed ∧ sock.tx.len ≠ 0#usize)
      (removed : cleared.sending = popped.pre ++ ⟨popped.req, popped.rep, popped.ended⟩ :: popped.post) :
      PullRun rows n reportAt q [.deliverError reason]
        { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                       sending := popped.pre ++ popped.post
                       errors := [.addressUnreachable6] }

/-- Deliver the old result, then fill its slot with the debt of the
occurrence removed by the native scan. The two projections identify the
position of that occurrence even when the request and source are equal. -/
theorem pull_refill_resolution {facts : Udp.Host.Facts}
    {before : Udp.Host.RunWithResolution} {reason : StackBoundary.SendRefusal}
    {cleared : Udp.Host.Run} {popped : TxPop}
    (delivered : Udp.Host.RunStep (Message := Msg) before.udp (.deliverError reason) cleared)
    (agrees : before.agrees) (room : cleared.errors = [])
    {pre post : List Udp.Host.PendingSend} {packet : Udp.Host.PendingSend} {token : Nat}
    (position : before.pending = pre ++ packet :: post)
    (failed : packet.resolution = .failed token)
    (earlier : pre.map Udp.Host.PendingSend.taken = popped.pre)
    (later : post.map Udp.Host.PendingSend.taken = popped.post) :
    let mid : Udp.Host.RunWithResolution := { before with udp := cleared }
    let next : Udp.Host.RunWithResolution :=
      { udp := { cleared with host := { cleared.host with sent := cleared.host.sent + 1 }
                              sending := popped.pre ++ popped.post
                              errors := [.addressUnreachable6] }
        pending := pre ++ post }
    Udp.Host.ResolutionEvent.step (Message := Msg) facts before (.ordinary (.deliverError reason)) mid ∧
      Udp.Host.ResolutionEvent.step (Message := Msg) facts mid .refill next := by
  intro mid next
  have kept := (Udp.Host.runStep_deliverError_iff.mp delivered).sending
  have midAgrees : mid.agrees := agrees.trans kept.symm
  refine ⟨⟨agrees, midAgrees, trivial, delivered, rfl⟩, midAgrees, ?_, ?_⟩
  · exact List.map_append.trans (congrArg₂ List.append earlier later)
  · have sending := midAgrees.symm
    change cleared.sending = before.pending.map Udp.Host.PendingSend.taken at sending
    rw [position] at sending
    have refill := Udp.Host.QueueResolutionError.queue cleared packet pre post token failed room sending
    simpa only [mid, next, position, List.map_append, earlier, later] using refill

/-- The events `es` a pull answered with `p` is, from run `q` to `q'`: each
factual, with a possible silent refill, nothing from below, from above or down,
what `p` hands up handed up, `Sim` after it, and nothing taken. -/
structure PullSteps (facts : Udp.Host.Facts) (q : Udp.Host.Run) (p : fictionet_core.layer.Pulled Ab)
    (c : Cfg) (s : Udp X M P R AD) (now : U64) (s' : Udp X M P R AD) (ups : List Up') (n : Usize)
    (es : List (Udp.Host.Ev Msg)) (q' : Udp.Host.Run) : Prop where
  /-- Each event is factual under `facts`. -/
  factual : ∀ e ∈ es, e.Factual facts q
  /-- The visible event and any report refill. -/
  steps : PullRun mem s.rows n s'.send_error_at q es q'
  /-- The events take nothing from below. -/
  below : es.flatMap Udp.Host.Ev.below = []
  /-- The events take nothing from above. -/
  above : es.flatMap Udp.Host.Ev.above = []
  /-- What `p` hands up is the events' up. -/
  up : List.Forall₂ upRel (match (generalizing := false) p with | .Up x => [.record x] | _ => []) (es.flatMap Udp.Host.Ev.up)
  /-- The events give nothing down. -/
  down : es.flatMap Udp.Host.Ev.down = []
  /-- `Sim` after the pull, what `p` hands up handed up. -/
  sim : Sim mem c s' q' (ups ++ (match (generalizing := false) p with | .Up x => [.record x] | _ => [])) n
  /-- The pull takes nothing. -/
  not_taken : p ≠ .Taken
  /-- A record handed up takes a waiting error, or a send taken, off the run. -/
  shrinks : ∀ x, p = .Up x →
    2 * q'.sending.length + q'.errors.length < 2 * q.sending.length + q.errors.length
  /-- Nothing handed up: the rows and `deferred_at` are the selection's (`SelectKept`). -/
  nothing : p = .Nothing → SelectKept mem s s' n now
  /-- A quiet pull has no RFC event. -/
  nothingRun : p = .Nothing → es = [] ∧ q' = q

/-- An upward result with no IP report pending consumes a prepared socket
head during the source and size checks. -/
def PullDequeue (c : Cfg) (s next : Udp X M P R AD) (q after : Udp.Host.Run) (history : List Up')
    (now : U64) (n : Usize) (g : Nat → List Udp.Host.Taken)
    (events : List (Udp.Host.Ev Msg)) (p : fictionet_core.layer.Pulled Ab) : Prop :=
  s.send_error = none → ∀ x, p = .Up x →
    ∃ selected request source ended reason,
      SelectKept mem s selected n now ∧ Sim mem c selected q history n ∧
      events = [refuseEv (sendFactsOf c q.host.ports q.host.bootstrap request) request source ended reason] ∧
      Sim mem c next after history n ∧
      ConsumedSend mem c selected next q after history n g request source ended (fun _ => .None)

/-- `Takes.pull` hands up any queued IP SEND refusal under `rfc/udp`'s
`deliverError` rule (RFC 1122 3.4, 4.1.4), or refuses up a queued send that no
longer fits IP's `MMS_S` under `rfc/udp`'s `failSend` rule (RFC 1191 6.2; RFC
8201 5.2), checking its socket's sources again (`unsendable`), preserving
`Sim`. -/
theorem pull_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ p s', Returns ((Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now) (p, s')
      (∃ es q', PullSteps mem facts q p c s now s' ups n es q' ∧
        PullDequeue mem c s s' q q' ups now n g es p) := by
  cases hse : s.send_error with
  | some f =>
    obtain ⟨delivery, s', q', run, kept, refill, shorter⟩ :=
      pull_pending_ip_refusal_sim mem now hRows hs hse
    refine ⟨.Up (.IpResult (some s.send_error_at) (.Refused f)), s',
      ⟨run, [.deliverError (ipSendRefusalOf f)], q', {
        factual := fun e member => by simp at member; subst e; trivial
        steps := ?_
        below := rfl
        above := rfl
        up := .cons rfl .nil
        down := rfl
        sim := kept
        not_taken := fun impossible => by cases impossible
        shrinks := fun _ _ => shorter
        nothingRun := fun impossible => by cases impossible
        nothing := fun impossible => by cases impossible },
        (fun empty _ _ => by rw [hse] at empty; cases empty)⟩⟩
    rcases refill with rfl | ⟨popped, removed, failed, rfl⟩
    · exact .one _ _ delivery
    · exact .refill _ _ popped delivery rfl failed removed
  | none =>
    obtain ⟨s1, r, hss⟩ :=
      select_sender_spec mem hRows hs now
    have hsel := hss.sel
    have hsim1 := hss.sim
    have hse1 := hss.send_error
    have hm := hss.found
    rcases r with _ | at'
    · refine ⟨.Nothing, s1,
        { returns := ?_,
          after := ⟨[], q,
            { factual := (fun _ h => by cases h),
              steps := .none,
              below := rfl,
              above := rfl,
              up := .nil,
              down := rfl,
              sim := (by simpa using hsim1),
              not_taken := (fun h => by cases h),
              shrinks := (fun _ h => by cases h),
              nothingRun := fun _ => ⟨rfl, rfl⟩
              nothing := fun _ => hss.kept }, (fun _ _ impossible => by cases impossible)⟩ }⟩
      simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
        Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
        hse, bind_ok]
      rw [hsel]; simp
    · obtain ⟨hatn, sock, hsock, hne⟩ := hm
      have selectedView := hss.kept.send_queues mem hRows rowView
      have ⟨hg, _, _⟩ := selectedView
      obtain ⟨es0, met, pay, htq⟩ := (hg at' sock hatn hsock).tx
      have hv := htq.view
      have hfa := htq.sends
      cases es0 with
      | nil =>
        exfalso; apply hne; apply UScalar.eq_of_val_eq; simpa using hv.len
      | cons m rest =>
        have hfr := front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
        have hfirst : Udp.first mem s1 at' = ok (some m) := by
          exact (first_effect mem _ _ _).mpr (.socket hsock hfr)
        have hB := hsim1.boot.mode
        have hBp := hsim1.boot.ports
        have hrow1 : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s1.rows i = ok o := fun i => by
          obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s1.rows i; exact ⟨o, hrowAt.row⟩
        have hunsp : unspecified_source mem m s1.bootstrap = ok (unspecOf m.entry && acquiringOf c.boot) := by
          rw [← UdpLayerMemory.with_boot mem hB]; exact unspecified_source_spec mem c.boot m s1.bootstrap hsim1.bootstrapMode
        by_cases hU : (unspecOf m.entry && acquiringOf c.boot) = true
        · -- Queued from 0.0.0.0 under the bootstrap permission.
          have hus : unspecified_source mem m s1.bootstrap = ok true := by rw [hunsp, hU]
          obtain ⟨b, hb, hbv⟩ : ∃ b, Udp.sendable_unspecified mem s1 m = ok b ∧
              (b = true ↔ (bootOf m.entry && acquiringOf c.boot) = true ∧ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s1.rows n m ∧
                fits_family m.remote m.len s1.size4_max s1.size6_max = ok true) := by
            rw [← UdpLayerMemory.with_boot mem hB]; exact sendable_unspecified_spec mem c.boot s1 hsim1.bootstrapMode m n
              hsim1.count hrow1
          cases b
          · -- Its permission ended, its port's binding no longer holds it, or it no
            -- longer fits: `unsendable` drops it and refuses it up (`failSend`, or
            -- `failEnded` once the permission it was queued under has ended).
            have hs4 := hsim1.config.source4
            have hs6 := hsim1.config.source6
            have hz4 := hsim1.config.size4_max
            have hz6 := hsim1.config.size6_max
            have hA1 := hsim1.config.addresses
            obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s1.rows at'
            have hr' := hrowAt.row
            have hrm := hrowAt.row_mut
            rw [hsock, Result.ok.injEq] at hr'; subst hr'
            obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
            have href := refuse_spec mem s1 at' sock back hrm q' hpop
            have hsim1' : Sim mem c s1 q ups n := hsim1
            obtain ⟨tpop, remain, fifoHead, htpop, poppedRows⟩ :=
              sim_tx_pop_from_rows mem hRows hsim1' selectedView hatn hsock hrm hv hv' s1.turn s1.chosen
                s1.send_error s1.send_error_at q.host.sent q.errors hsim1.errs hsim1.sentBound
                hsim1.config.send_error
            have hsendOf := htpop.send
            have hsplit := htpop.split
            have hsim_pop := htpop.sim
            generalize tpop.req = req at *
            generalize tpop.rep = rep at *
            generalize tpop.ended = ended at *
            generalize tpop.pre = pre at *
            generalize tpop.post = post at *
            dsimp only at hsendOf hsplit hsim_pop
            obtain ⟨ob, hob⟩ := hsendOf.outbound
            have hent := hob.entry
            have hsp := hob.src_port
            have hsrc := hob.source
            have hdest := hsendOf.destination
            have hdp := hsendOf.dst_port
            have hdata := hsendOf.data
            obtain ⟨hopt, -⟩ := hsendOf.no_options
            obtain ⟨hzl, hbsl, hreqsrc⟩ : (toAddress m.local).zero = true ∧
                bootSendOf .Acquiring m.local m.remote = true ∧ req.source = some (toAddress m.local) := by
              rcases hsrc with hcs | hb | hrv
              · exfalso
                have h1 : unspecOf m.entry = true := by
                  simp only [Bool.and_eq_true] at hU; exact hU.1
                rw [hent] at h1
                have hsu := hcs.specified
                have hsr := hcs.not_revoked
                generalize ob.check = sc at h1 hsu hsr
                cases sc <;> simp_all [unspecOf]
              · exact ⟨hb.zero, hb.boot_send, hb.asked⟩
              · exact ⟨hrv.boot.zero, hrv.boot.boot_send, hrv.boot.asked⟩
            set s2 : Udp X M P R AD := { s1 with rows := back (some { sock with tx := q', wait_v6 := .None }) } with hs2def
            have hsim2 : Sim mem c s2 { q with sending := pre ++ post } ups n :=
              hsim_pop
            obtain ⟨o2, back2, hrowAt⟩ := hRows.law.agree s2.rows at'
            have hr2 := hrowAt.row
            have hrm2 := hrowAt.row_mut
            have hr2' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows at' = ok (some { sock with tx := q', wait_v6 := .None }) := by
              have hwrit := hRows.law.write s1.rows at' sock back hrm { sock with tx := q', wait_v6 := .None }
              have hrows := hwrit.rows
              show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { sock with tx := q', wait_v6 := .None })) at' = _
              rw [hrows]; simp
            rw [hr2', Result.ok.injEq] at hr2; subst hr2
            obtain ⟨sock'', hck, hsim3, wait, checkedRows⟩ :=
              sim_check_source_from_rows mem hM hRows hsim2
                (g := fun i => if i = at'.val then remain else g i) poppedRows hatn hr2' hrm2
            have hck' : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst { sock with tx := q', wait_v6 := .None } s2.source4 s2.source6
                s2.addresses = ok sock'' := by
              show Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst { sock with tx := q', wait_v6 := .None } s1.source4 s1.source6
                s2.addresses = ok sock''
              rw [hs4, hs6]; exact hck
            set q_next : Udp.Host.Run := { q with sending := pre ++ post } with hq_next
            have consumed : ConsumedSend mem c s1 { s2 with rows := back2 (some sock'') }
                q q_next ups n g req rep ended (fun _ => .None) := by
              refine ⟨at', sock, sock'', remain, pre, post, hatn, hsock, ?_, wait, fifoHead, hsplit,
                rfl, checkedRows⟩
              intro j
              rw [(hRows.law.write s2.rows at' _ back2 hrm2 sock'').rows j]
              by_cases selected : j = at'
              · simp only [ite_eq_left selected]
              · rw [ite_eq_right selected, hs2def,
                  (hRows.law.write s1.rows at' sock back hrm _).rows j]
                simp only [ite_eq_right selected]
            obtain ⟨fit, hfit, -⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            cases fit
            · -- It no longer fits: `DoesNotFit`.
              have hnotfitF : ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap req) req := by
                have hfit_buf : m.offset.val + m.len.val ≤ pay.length :=
                  UdpRing.layout_bounds hv.layout (UdpQueue.run m)
                    (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
                have hfit_buf' : m.offset.val + m.len.val ≤ pay.val.length := hfit_buf
                have hdatalen : req.data.length = m.len.val := by
                  rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
                have hfam_dst : req.destination.isV4 =
                    (match m.remote with | .V4 _ => true | .V6 _ => false) := by
                  rw [← hdest]; cases m.remote <;> rfl
                have hmms : (sendFactsOf c q.host.ports q.host.bootstrap req).mmsS =
                    (match m.remote with | .V4 _ => s1.size4_max.val | .V6 _ => s1.size6_max.val) := by
                  show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
                  rw [hfam_dst]
                  cases m.remote <;> simp [hz4, hz6]
                exact not_fits_rfc m.remote m.len s1.size4_max s1.size6_max (by rw [hfit]; simp) _ req
                  hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac) (by rw [← hdp]; scalar_tac) rfl rfl
                  hmms
              have hnotfit : ¬ Udp.Host.SendFits
                  (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap req) ended) req := by
                cases ended <;> exact hnotfitF
              have hun : Udp.unsendable mem s1 at' now =
                  ok (.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') }) := by
                exact (unsendable_effect mem _ _ _ _ _).mpr
                  (.checked (.unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hfit) (.dropped href) (.some hrm2 hck'))
              have hsim_next : Sim mem c { s2 with rows := back2 (some sock'') } q_next
                  (ups ++ [.record (.Sent (.Refused .DoesNotFit))]) n :=
                sim_ups hsim3 (fun hd => by rw [handlePort_append])
              refine ⟨.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') },
                  { returns := ?_,
                    after := ⟨[refuseEv (sendFactsOf c q.host.ports q.host.bootstrap req) req rep ended .doesNotFit], q_next,
                            { factual := (fun e he => by
                                simp only [List.mem_singleton] at he; subst he
                                exact refuseEv_factual (by rw [hsendFacts])),
                              steps := .one _ _ (refuseEv_step hsplit hnotfit),
                              below := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).1,
                              above := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).2.1,
                              up := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, refuseEv_up]
                                exact .cons rfl .nil,
                              down := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).2.2,
                              sim := hsim_next,
                              not_taken := (fun h => by cases h),
                              shrinks := (fun _ _ => by simp [q_next, hsplit]),
                              nothingRun := fun h => by cases h
                              nothing := fun h => by cases h },
                      (fun _ _ _ => ⟨s1, req, rep, ended, _, hss.kept, hsim1, rfl, hsim3, consumed⟩)⟩ }⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
                Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
                hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb, hun]
            · -- It fits, so its permission ended or its port's binding no longer holds
              -- it: 0.0.0.0 is no source it may use now, `SourceNotLocal`.
              have hbf : (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap req) ended).bootstrap =
                  false := by
                cases hend : ended
                swap
                · rfl
                have hbo : bootOf m.entry = true :=
                  bootOf_of_not_revoked (by simp only [Bool.and_eq_true] at hU; exact hU.1)
                    (by rw [← hsendOf.ended, hend])
                have hbu : (bootOf m.entry && acquiringOf c.boot) = true := by
                  simp only [Bool.and_eq_true] at hU ⊢; exact ⟨hbo, hU.2⟩
                have hnb : ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst s1.rows n m := fun hbn =>
                  absurd (hbv.2 ⟨hbu, hbn, hfit⟩) (by simp)
                show (sendFactsOf c q.host.ports q.host.bootstrap req).bootstrap = false
                simp only [sendFactsOf]
                rw [Bool.eq_false_iff]
                intro hany
                rw [List.any_eq_true] at hany
                obtain ⟨p, hp, hpp⟩ := hany
                obtain ⟨i, si, hbat, rfl⟩ := (hBp p).1 hp
                have hi := hbat.lt
                have hsi := hbat.row
                have hs0' := hbat.bound
                have hsib := hbat.acquiring
                have hsip : si.port = ob.srcPort := by
                  apply UScalar.eq_of_val_eq
                  rw [hsp]
                  simpa [portOfSock] using hpp
                apply hnb
                refine ⟨hbsl, i, si, hi, hsi, ?_, ?_, hsib⟩
                · rw [hent, hsip]; rfl
                · rw [hent]; show ob.srcPort ≠ 0#u16; rw [← hsip]; exact hs0'
              have hnotlocal : Udp.Host.RefusalAllowed
                  (heldFacts (sendFactsOf c q.host.ports q.host.bootstrap req) ended) req .sourceNotLocal := by
                refine ⟨toAddress m.local, hreqsrc, ?_⟩
                rintro (⟨-, -, hz⟩ | hinit)
                · rw [hzl] at hz; cases hz
                · simp [Udp.Host.InitializationSend, hbf] at hinit
              have hun : Udp.unsendable mem s1 at' now =
                  ok (.Up (.Sent (.Refused .SourceNotLocal)), { s2 with rows := back2 (some sock'') }) := by
                exact (unsendable_effect mem _ _ _ _ _).mpr
                  (.checked (.unspecified ((first_copy_ok mem _ _ _).mpr hfirst) hus hfit) (.dropped href) (.some hrm2 hck'))
              have hsim_next : Sim mem c { s2 with rows := back2 (some sock'') } q_next
                  (ups ++ [.record (.Sent (.Refused .SourceNotLocal))]) n :=
                sim_ups hsim3 (fun hd => by rw [handlePort_append])
              refine ⟨.Up (.Sent (.Refused .SourceNotLocal)), { s2 with rows := back2 (some sock'') },
                  { returns := ?_,
                    after := ⟨[refuseEv (sendFactsOf c q.host.ports q.host.bootstrap req) req rep ended .sourceNotLocal], q_next,
                            { factual := (fun e he => by
                                simp only [List.mem_singleton] at he; subst he
                                exact refuseEv_factual (by rw [hsendFacts])),
                              steps := .one _ _ (refuseEv_step hsplit hnotlocal),
                              below := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).1,
                              above := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).2.1,
                              up := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, refuseEv_up]
                                exact .cons rfl .nil,
                              down := by
                                simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
                                exact (refuseEv_below _ _ _ _ _).2.2,
                              sim := hsim_next,
                              not_taken := (fun h => by cases h),
                              shrinks := (fun _ _ => by simp [q_next, hsplit]),
                              nothingRun := fun h => by cases h
                              nothing := fun h => by cases h },
                      (fun _ _ _ => ⟨s1, req, rep, ended, _, hss.kept, hsim1, rfl, hsim3, consumed⟩)⟩ }⟩
              simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
                Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
                hse, bind_ok]
              rw [hsel]; simp [hfirst, hus, hb, hun]
          · -- Sendable: nothing to pull (prepare will take it).
            refine ⟨.Nothing, s1,
                { returns := ?_,
                  after := ⟨[], q,
                    { factual := (fun _ h => by cases h),
                      steps := .none,
                      below := rfl,
                      above := rfl,
                      up := .nil,
                      down := rfl,
                      sim := (by simpa using hsim1),
                      not_taken := (fun h => by cases h),
                      shrinks := (fun _ h => by cases h),
                      nothingRun := fun _ => ⟨rfl, rfl⟩
                      nothing := fun _ => hss.kept }, (fun _ _ impossible => by cases impossible)⟩ }⟩
            simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
              Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
              hse, bind_ok]
            rw [hsel]; simp [hfirst, hus, hb]
        have hus : unspecified_source mem m s1.bootstrap = ok false := by rw [hunsp]; simpa using hU
        obtain ⟨b, hb, hbv⟩ := sendable_spec mem s1 m
        cases b
        · -- Not sendable: it no longer fits (its source passed when it was queued), so
          -- `unsendable` drops it and refuses it up (`failSend .doesNotFit`).
          generalize hgk : g at'.val = g0 at hfa
          cases hfa with
          | cons hsendOf0 _ =>
          have hs4 := hsim1.config.source4
          have hs6 := hsim1.config.source6
          have hz4 := hsim1.config.size4_max
          have hz6 := hsim1.config.size6_max
          have hA1 := hsim1.config.addresses
          have hf0 : fits_family m.remote m.len s1.size4_max s1.size6_max = ok false := by
            obtain ⟨f, hf, -⟩ := fits_family_ok m.remote m.len s1.size4_max s1.size6_max
            cases f
            · exact hf
            · exfalso
              obtain ⟨ob', hob'⟩ := hsendOf0.outbound
              have hent := hob'.entry
              have hsrc := hob'.source
              have hne := hbv.1
              apply Bool.false_ne_true
              apply hbv.2
              refine ⟨?_, hf⟩
              rcases hsrc with hck | hbs | hrv
              · rcases hck.held with h0 | hoth
                · right; rw [hs4, hs6]; exact h0
                · left; rw [hent, hoth.2]; rfl
              · exfalso; apply hU; rw [hent, hbs.unspecified, hbs.acquiring]; rfl
              · exfalso; apply hU; rw [hent, hrv.revoked, hrv.boot.acquiring]; rfl
          obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s1.rows at'
          have hr' := hrowAt.row
          have hrm := hrowAt.row_mut
          rw [hsock, Result.ok.injEq] at hr'; subst hr'
          obtain ⟨q', hpop, hv'⟩ := pop_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hv
          have href := refuse_spec mem s1 at' sock back hrm q' hpop
          have hsim1' : Sim mem c s1 q ups n := hsim1
          obtain ⟨tpop, remain, fifoHead, htpop, poppedRows⟩ :=
            sim_tx_pop_from_rows mem hRows hsim1' selectedView hatn hsock hrm hv hv' s1.turn s1.chosen
              s1.send_error s1.send_error_at q.host.sent q.errors hsim1.errs hsim1.sentBound
              hsim1.config.send_error
          have hsendOf := htpop.send
          have hsplit := htpop.split
          have hsim_pop := htpop.sim
          generalize tpop.req = req at *
          generalize tpop.rep = rep at *
          generalize tpop.ended = ended at *
          generalize tpop.pre = pre at *
          generalize tpop.post = post at *
          dsimp only at hsendOf hsplit hsim_pop
          have hend : ended = false := hsendOf.not_ended (Bool.eq_false_iff.mpr hU)
          subst hend
          have hnotfit : ¬ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap req) req := by
            obtain ⟨ob'', hob''⟩ := hsendOf.outbound
            have hent := hob''.entry
            have hsp := hob''.src_port
            have hdest := hsendOf.destination
            have hdp := hsendOf.dst_port
            have hdata := hsendOf.data
            obtain ⟨hopt, -⟩ := hsendOf.no_options
            have hfit_buf : m.offset.val + m.len.val ≤ pay.length :=
              UdpRing.layout_bounds hv.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
            have hfit_buf' : m.offset.val + m.len.val ≤ pay.val.length := hfit_buf
            have hdatalen : req.data.length = m.len.val := by
              rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
            have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
              rw [← hdest]; cases m.remote <;> rfl
            have hmms : (sendFactsOf c q.host.ports q.host.bootstrap req).mmsS =
                (match m.remote with | .V4 _ => s1.size4_max.val | .V6 _ => s1.size6_max.val) := by
              show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
              rw [hfam_dst]
              cases m.remote <;> simp [hz4, hz6]
            exact not_fits_rfc m.remote m.len s1.size4_max s1.size6_max (by rw [hf0]; simp) _ req
              hfam_dst hdatalen hopt (by rw [← hsp]; scalar_tac) (by rw [← hdp]; scalar_tac) rfl rfl hmms
          -- The socket's sources are checked again after the drop.
          set s2 : Udp X M P R AD := { s1 with rows := back (some { sock with tx := q', wait_v6 := .None }) } with hs2def
          have hsim2 : Sim mem c s2 { q with sending := pre ++ post } ups n := hsim_pop
          obtain ⟨o2, back2, hrowAt⟩ := hRows.law.agree s2.rows at'
          have hr2 := hrowAt.row
          have hrm2 := hrowAt.row_mut
          have hr2' : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s2.rows at' = ok (some { sock with tx := q', wait_v6 := .None }) := by
            have hwrit := hRows.law.write s1.rows at' sock back hrm { sock with tx := q', wait_v6 := .None }
            have hrows := hwrit.rows
            show mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { sock with tx := q', wait_v6 := .None })) at' = _
            rw [hrows]; simp
          rw [hr2', Result.ok.injEq] at hr2; subst hr2
          obtain ⟨sock'', hck, hsim3, wait, checkedRows⟩ :=
            sim_check_source_from_rows mem hM hRows hsim2
                (g := fun i => if i = at'.val then remain else g i) poppedRows hatn hr2' hrm2
          have hheld : Udp.held_source mem s1 m = ok false :=
            held_source_false_of_unfit _ s1 m c.addrs hA1 hf0
          have haw : Udp.awaits_source mem s1 m = ok false :=
            awaits_source_false _ s1 m hf0
          have hck' : Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst { sock with tx := q', wait_v6 := .None } s2.source4 s2.source6
              s2.addresses = ok sock'' := by
            show Socket.check_source mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst mem.AddressListInst { sock with tx := q', wait_v6 := .None } s1.source4 s1.source6
              s2.addresses = ok sock''
            rw [hs4, hs6]; exact hck
          have hun : Udp.unsendable mem s1 at' now =
              ok (.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') }) := by
            exact (unsendable_effect mem _ _ _ _ _).mpr
              (.checked (.specified ((first_copy_ok mem _ _ _).mpr hfirst) hus hheld haw) (.dropped href) (.some hrm2 hck'))
          set q_next : Udp.Host.Run := { q with sending := pre ++ post } with hq_next
          have consumed : ConsumedSend mem c s1 { s2 with rows := back2 (some sock'') }
              q q_next ups n g req rep false (fun _ => .None) := by
            refine ⟨at', sock, sock'', remain, pre, post, hatn, hsock, ?_, wait, fifoHead, hsplit,
              rfl, checkedRows⟩
            intro j
            rw [(hRows.law.write s2.rows at' _ back2 hrm2 sock'').rows j]
            by_cases selected : j = at'
            · simp only [ite_eq_left selected]
            · rw [ite_eq_right selected, hs2def,
                (hRows.law.write s1.rows at' sock back hrm _).rows j]
              simp only [ite_eq_right selected]
          have hsim_next : Sim mem c { s2 with rows := back2 (some sock'') } q_next
              (ups ++ [.record (.Sent (.Refused .DoesNotFit))]) n :=
            sim_ups hsim3 (fun hd => by rw [handlePort_append])
          refine ⟨.Up (.Sent (.Refused .DoesNotFit)), { s2 with rows := back2 (some sock'') },
              { returns := ?_,
                after := ⟨[.failSend (sendFactsOf c q.host.ports q.host.bootstrap req) req rep .doesNotFit], q_next,
                        { factual := (fun e he => by simp at he; subst he; show sendFactsOf c q.host.ports q.host.bootstrap req = facts.sendFacts _ _ _; rw [hsendFacts]),
                          steps := .one _ _ (Udp.Host.runStep_failSend_iff.mpr { held := ⟨pre, post, hsplit, rfl⟩, step := ⟨hnotfit, rfl⟩, errors := rfl, ephemeral_binds := rfl }),
                          below := rfl,
                          above := rfl,
                          up := .cons rfl .nil,
                          down := rfl,
                          sim := hsim_next,
                          not_taken := (fun h => by cases h),
                          shrinks := (fun _ _ => by simp [q_next, hsplit]),
                          nothingRun := fun h => by cases h
                          nothing := fun h => by cases h },
                      (fun _ _ _ => ⟨s1, req, rep, false, _, hss.kept, hsim1, rfl, hsim3, consumed⟩)⟩ }⟩
          simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
            Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
            hse, bind_ok]
          rw [hsel]; simp [hfirst, hus, hb, hun]
        · -- Sendable: nothing to pull (prepare will take it).
          refine ⟨.Nothing, s1,
              { returns := ?_,
                after := ⟨[], q,
                  { factual := (fun _ h => by cases h),
                    steps := .none,
                    below := rfl,
                    above := rfl,
                    up := .nil,
                    down := rfl,
                    sim := (by simpa using hsim1),
                    not_taken := (fun h => by cases h),
                    shrinks := (fun _ h => by cases h),
                    nothingRun := fun _ => ⟨rfl, rfl⟩
                    nothing := fun _ => hss.kept }, (fun _ _ impossible => by cases impossible)⟩ }⟩
          simp only [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
            Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
            hse, bind_ok]
          rw [hsel]; simp [hfirst, hus, hb]

theorem pull_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) (facts : Udp.Host.Facts)
    (hsendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ p s', Returns ((Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now) (p, s')
      (∃ es q', PullSteps mem facts q p c s now s' ups n es q') := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨p, next, called⟩ :=
    pull_sim_from_rows mem hM hRows hs now facts view hsendFacts
  obtain ⟨events, after, steps, _⟩ := called.after
  exact ⟨p, next, called.returns, events, after, steps⟩

end UdpLayerSim
