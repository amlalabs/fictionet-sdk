import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.SendSource
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Sim.Prepare
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto
import UdpLayer.Record.Build.IpSend
import UdpLayer.Record.Build.Meta

/-! # A send under the bootstrap permission

`send_boot_sim`: a send whose source port's socket holds the bootstrap
permission (`acquiring_of`) is queued from 0.0.0.0 on that socket, marked
`SourceCheck::Unspecified`, as `rfc/udp`'s `take` with the reported source
0.0.0.0, or refused `BufferFull` when that socket's send queue has no room. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The rows read after sending, with the exact slot the native scan chose. -/
def SendQueueUpdate {c : Cfg} (s next : Udp X M P R AD) (before after : Udp.Host.Run)
    (history : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken)
    (event : Udp.Host.Ev Msg) : Prop :=
  match event with
  | .take _ request source =>
    ∃ i sock tx, i.val < n.val ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
        if j = i then ok (some { sock with tx }) else
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) ∧
      RowsWithSends mem c next after history n
        (fun j => if j = i.val then g j ++ [⟨request, source, false⟩] else g j)
  | .step .. => after = before ∧ ∀ i,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
  | _ => False

/-- A send under the bootstrap permission (`acquiring_of` names the socket of
its source port holding it): queued from 0.0.0.0 on that socket, marked
(`SourceCheck::Unspecified`), as `rfc/udp`'s `take` with the reported source
0.0.0.0; or refused `BufferFull` when that socket's send queue has no room. -/
theorem send_boot_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8)
    (facts : Udp.Host.Facts) (hsendFacts : facts.sendFacts = sendFactsOf c)
    (hoptT : core.slice.Slice.is_empty req.options = ok true)
    (hopt_nil : (sendOf req).options = [])
    (hdatalen : (sendOf req).data.length = (Slice.len req.data).val)
    (hbfit : fits_family req.destination (Slice.len req.data) s.size4_max s.size6_max = ok true)
    (hbfitv : true = true ↔ Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req))
      (sendOf req))
    {j : Usize}
    (hracq : Udp.acquiring_of mem
      s req.source req.src_port req.destination = ok (some j))
    (hj : ∃ a sj, AcquiringSender mem c s.rows n req.source req.src_port req.destination j a sj) :
    ∃ x s', Returns (Udp.call mem s now (.Send req) out) (x, s', out)
      (∃ ev q', SendStep mem facts q req x out c s' ups n ev q' ∧
        SendQueueUpdate mem (c := c) s s' q q' (ups ++ [.answer (x, out)]) n g ev) := by
  obtain ⟨a, s0, hacq⟩ := hj
  have hsrc := hacq.src
  have hbs := hacq.boot_send
  have hjn := hacq.lt
  have hjs0 := hacq.row
  have hjp := hacq.port_eq
  have hp0 := hacq.port_ne
  have hjb := hacq.acquiring
  have hcb := hacq.boot
  have hbso := bootSendOf_true hbs
  have hv4a := hbso.v4
  have hza := hbso.zero
  have hbca := hbso.broadcast
  obtain ⟨A, hA⟩ := hbso.same_ip
  have hs4 := hs.config.source4
  have hs6 := hs.config.source6
  have hz4 := hs.config.size4_max
  have hz6 := hs.config.size6_max
  have hsA := hs.config.addresses
  obtain ⟨hg, hgn, hperm⟩ := rowView
  set busy : Bool := !q.sending.isEmpty || facts.maxPorts == some 0 with hbusydef
  set effF : Udp.Host.SendFacts := sendFactsOf c q.host.ports q.host.bootstrap (sendOf req) with heffF
  set stepF : Udp.Host.SendFacts := { effF with sendQueueBusy := busy } with hstepFdef
  have hstepFact : (Udp.Host.Ev.step (Message := Msg) (.send stepF (sendOf req))
      (.send (.refused .bufferFull))).Factual facts q := by
    show stepF = { facts.sendFacts q.host.ports q.host.bootstrap (sendOf req) with sendQueueBusy := busy }
    rw [hstepFdef, heffF, hsendFacts]
  set loc : fictionet_core.addresses.Address := .V4 (core.num.U32.to_be_bytes 0#u32) with hlocdef
  have hlocv : fictionet_core.addresses.Address.v4 0#u32 = ok loc := by
    unfold fictionet_core.addresses.Address.v4; simp [lift, hlocdef]
  have hlocA : toAddress loc = .v4 [0, 0, 0, 0] rfl := by
    simp only [hlocdef, toAddress, Udp.Host.Address.v4.injEq]; exact u32_zero_to_be_bytes
  have haA : toAddress a = .v4 [0, 0, 0, 0] rfl := by
    rcases a with u | u
    · exact (v4_eq_zero_iff u).1 (v4_zero_of hza)
    · simp [toAddress, Udp.Host.Address.isV4] at hv4a
  have hsrcEq : toAddress a = toAddress loc := by rw [haA, hlocA]
  set tos : U8 := match req.tos with | some t => t | none => 0#u8 with htosdef
  have htos0 : req.tos = none → 0#u8 = tos := fun h => by simp [htosdef, h]
  have htos1 : ∀ t, req.tos = some t → t = tos := fun t h => by simp [htosdef, h]
  obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s.rows j
  have hro := hrowAt.row
  have hrm := hrowAt.row_mut
  rw [hjs0, Result.ok.injEq] at hro
  subst hro
  have h0 := hg j s0 hjn hjs0
  obtain ⟨es0, met0, pay0, htq0⟩ := h0.tx
  have hv0 := htq0.view
  have hcap0 := htq0.cap
  have hfa0 := htq0.sends
  have hsmall_req : (Slice.len req.data).val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok req.destination (Slice.len req.data) s.size4_max s.size6_max
    rw [hbfit, Result.ok.injEq] at hb2
    exact hb2v hb2.symm
  have hover0 : pay0.length + req.data.length ≤ Usize.max := by
    have := hv0.fitsP
    have hdl := slice_len_val req.data
    have hmx : 4294967295 ≤ Usize.max := by scalar_tac
    simp only [Udp.maxLength] at hsmall_req
    omega
  set e : Entry := .Outbound req.src_port SourceCheck.Unspecified tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment) with hedef
  obtain ⟨b, q1, hpo⟩ := push_tx_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP hv0 loc req.destination req.dst_port e req.data hover0
  have hpush := hpo.call
  have hfalse := hpo.full
  have htrue := hpo.queued
  have hpush' : Queue.push mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s0.tx loc req.destination req.dst_port
      (Entry.Outbound req.src_port SourceCheck.Unspecified tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment)) req.data =
      ok (b, q1) := by rw [← hedef]; exact hpush
  have hwrit := hRows.law.write s.rows j s0 back hrm { s0 with tx := q1 }
  have hcnt1 := hwrit.count
  have hrow1 := hwrit.rows
  cases b
  · -- No room on the permitted socket's send queue: `BufferFull`.
    obtain ⟨rfl, hfull⟩ := hfalse rfl
    have hsend : Udp.send mem s req =
        ok (.Sent (.Refused .BufferFull), { s with rows := back (some { s0 with tx := s0.tx }) }) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
      simp only [↓reduceIte]
      rw [hracq]
      simp only [bind_ok]
      cases ht' : req.tos with
      | none => simp [hlocv, hrm, htos0 ht', hpush', UdpBuild.dfMode_result]
      | some t => simp [hlocv, hrm, htos1 t ht', hpush', UdpBuild.dfMode_result]
    have href_bf : Udp.Host.RefusalAllowed stepF (sendOf req) .bufferFull := by
      rcases hfull with hne | hlt
      · left
        have hqne : q.sending ≠ [] := by
          cases es0 with
          | nil => exact absurd rfl hne
          | cons _ _ =>
            cases hgk : g j.val with
            | nil => rw [hgk] at hfa0; cases hfa0
            | cons x xs =>
              have hmem : x ∈ (List.range n.val).flatMap g := by
                rw [List.mem_flatMap]
                exact ⟨j.val, List.mem_range.2 hjn, by rw [hgk]; exact List.mem_cons_self⟩
              intro hnil
              have := hperm.mem_iff.1 hmem
              rw [hnil] at this; cases this
        have hne_bool : q.sending.isEmpty = false := by
          cases hqs : q.sending with
          | nil => exact absurd hqs hqne
          | cons _ _ => rfl
        simp [hstepFdef, hbusydef, hne_bool]
      · right
        refine ⟨c.cap, by rw [hstepFdef, heffF]; rfl, ?_⟩
        rw [hdatalen, slice_len_val]; omega
    have hsame : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some { s0 with tx := s0.tx })) i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i := by
      intro i; rw [hrow1]; by_cases e' : i = j <;> simp [e', hjs0]
    have hupBF : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Refused .BufferFull)), out)]) i =
        handlePort ups i := fun i => by rw [handlePort_append]
    refine ⟨some (.Sent (.Refused .BufferFull)), { s with rows := back (some { s0 with tx := s0.tx }) },
        { returns := by simp [Udp.call, hsend],
          after := ⟨.step (.send stepF (sendOf req)) (.send (.refused .bufferFull)), q,
            { factual := hstepFact,
              step := Udp.Host.runStep_step_iff.2
                { send_error_room := (fun _ h => by cases h), unreachable := (fun _ _ _ h => by cases h),
                  step := ⟨href_bf, rfl⟩, sending := (Udp.Host.sending_after_eq_self (fun _ h _ => by cases h) _).symm, errors := rfl, ephemeral_binds := rfl },
              below := rfl,
              above := rfl,
              up := .cons rfl .nil,
              down := rfl,
              sim := ?_ }, ⟨rfl, hsame⟩⟩ }⟩
    refine sim_frame hs [.rows] [] (by sim_same) (by sim_kept) ?_
    sim_rest
    case count => exact by rw [show ({ s with rows := back (some { s0 with tx := s0.tx }) } : Udp X M P R AD).rows = back (some { s0 with tx := s0.tx }) from rfl, hcnt1, hs.count]
    case slots => exact by rw [show ({ s with rows := back (some { s0 with tx := s0.tx }) } : Udp X M P R AD).rows = back (some { s0 with tx := s0.tx }) from rfl,
                          udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hjs0 hrm, hs.slots]
    case ports => exact fun p => by rw [hs.ports p]; simp [BoundAt.rows_iff hsame]
    case apart => exact fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2
    case rows => exact ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact row_congr (hg i si hi hsi) rfl (hupBF i),
                         fun i hi hsi => by rw [hsame] at hsi; rw [hupBF]; exact hgn i hi hsi, hperm⟩
    case boot => exact boot_same hs.boot rfl hsame
  · -- Queued on the permitted socket: `.take`, from 0.0.0.0.
    obtain ⟨at', met', pay', hpq⟩ := htrue rfl
    have hpaylen' := hpq.pay_len
    have hv' := hpq.view
    have hkeep := hpq.keeps
    have hread := hpq.reads
    set o : fictionet_interface_datagrams.IpSend Unit Unit :=
      (UdpBuild.ipSend loc req.destination PROTOCOL tos req.ttl (UdpBuild.explicitDfMode req.dont_fragment) () () (initializing := true)) with hodef
    have hsend : Udp.send mem s req =
        ok (.Sent (.Sent o (some loc)), { s with rows := back (some { s0 with tx := q1 }) }) := by
      unfold Udp.send; dsimp only; rw [hoptT, bind_ok, hbfit]
      simp only [↓reduceIte]
      rw [hracq]
      simp only [bind_ok]
      cases ht' : req.tos with
      | none =>
          simp [hlocv, hrm, htos0 ht', hpush', hodef, UdpBuild.dfMode_result]
      | some t =>
          simp [hlocv, hrm, htos1 t ht', hpush', hodef, UdpBuild.dfMode_result]
    have hans : answerUp (some (.Sent (.Sent o (some loc))), out)
        (.taken (sendOf req) (some (toAddress loc))) := by
      refine ⟨sendOf req, { taken := rfl, destination := rfl, tos := ?_, ttl := ?_, df_mode := ?_ }⟩
      · cases h : req.tos <;> simp [hodef, htosdef, h, sendOf, Udp.Host.sendTos]
      · cases h : req.ttl <;> simp [hodef, h, sendOf]
      · simp [hodef, sendOf, UdpBuild.explicitDfMode]
    have hup : ∀ i, handlePort (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) i =
        handlePort ups i := fun i => by rw [handlePort_append]
    have hssrc : Udp.Host.sendSource (sendFactsOf c [] [] (sendOf req)) (sendOf req) =
        some (toAddress loc) := by
      simp [Udp.Host.sendSource, sendOf, hsrc, hsrcEq]
    have hsendOf : SendOf c pay'.val (UdpBuild.queueMeta loc req.destination req.dst_port at' (Slice.len req.data) e)
        ⟨sendOf req, some (toAddress loc), false⟩ := by
      refine
        { outbound :=
            ⟨{ srcPort := req.src_port, check := SourceCheck.Unspecified, tos := tos, ttl := req.ttl,
                df := UdpBuild.explicitDfMode req.dont_fragment },
              { entry := rfl, src_port := rfl, tos := ?_, ttl := ?_, df := by simp [sendOf, UdpBuild.explicitDfMode]
                source := Or.inr (Or.inl
                  { unspecified := rfl, acquiring := hcb, v4 := by rw [hlocA]; rfl
                    zero := by rw [hlocA]; rfl
                    boot_send := bootSendOf_of (by rw [hlocA]; rfl) (by rw [hlocA]; rfl) hbca
                    asked := by simp [sendOf, hsrc, hsrcEq] }) }⟩
          destination := rfl, dst_port := rfl, data := ?_, no_options := ⟨hopt_nil, rfl⟩, reported := rfl
          source := hssrc, fits := hsmall_req, ended := revokedEntry_false rfl (fun h => nomatch h) }
      · cases h : req.tos <;> simp [htosdef, h, sendOf, Udp.Host.sendTos]
      · cases h : req.ttl <;> simp [h, sendOf]
      · rw [hread]; rfl
    have hboots : effF.bootstrap = true := by
      rw [heffF]
      simp only [sendFactsOf, sendOf, List.any_eq_true, beq_iff_eq]
      refine ⟨portOfSock s0, (hs.boot.ports _).2 ⟨j, s0, { lt := hjn, row := hjs0, bound := (by rw [hjp]; exact hp0), acquiring := hjb, boot := hcb }, rfl⟩, ?_⟩
      simp [portOfSock, hjp]
    have hallow_take : ∃ o : Udp.Host.IpSend,
        Udp.Host.SendAllowed effF (sendOf req) (.sent o (some (toAddress loc))) := by
      have hipA : Udp.Host.ipAddrs (toAddress a) (sendOf req).destination = some A := by
        dsimp only [sendOf]
        match a, req.destination, A, hA with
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
      have hssrc' : Udp.Host.sendSource effF (sendOf req) = some (toAddress a) := by
        simp [Udp.Host.sendSource, sendOf, hsrc]
      have hinitT : Udp.Host.InitializationSend effF (toAddress a) (sendOf req).destination = true := by
        simp [Udp.Host.InitializationSend, hboots, hv4a, hza, sendOf, hbca]
      refine ⟨{ ipv6 := !(sendOf req).destination.isV4
                source := (toAddress a).octets
                destination := (sendOf req).destination.octets
                protocol := Udp.protocolNumber.toNat
                tos := Udp.Host.sendTos (sendOf req).tos
                hopLimit := (sendOf req).ttl.map UInt8.toNat
                dfMode := (sendOf req).dfMode
                initializing := true
                options := []
                payload := outBytes },
        UdpClause.sent_allowed_iff.mpr ⟨toAddress a,
          { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := hopt_nil.symm, hop_limit := rfl,
            tos := rfl, df_mode := rfl, initializing := hinitT.symm, receiver_limit := rfl,
            source := hssrc', reported_eq := (fun a' ha' => by rw [Option.some.injEq] at ha'; rw [← ha', hsrcEq]),
            source_ok := Or.inr hinitT, owns_port := (by rw [heffF]; rfl), fits := hsfits,
            encoded := ⟨A, hipA, UdpClause.encodes_iff.mpr ⟨_,
              { src_port := hdf.src_port, dst_port := hdf.dst_port, length := hdf.length,
                octets := rfl, checksum := Or.inl (by rw [hchkAddrs]) }⟩⟩ }⟩⟩
    have hslots' : Udp.Host.udpSlotCount mem.fictionet_corelayerRowsSelf_RowsSocketInst (back (some { s0 with tx := q1 })) = c.slotCount := by
      rw [udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hjs0 hrm, hs.slots]
    have nextRows : RowsWithSends mem c { s with rows := back (some { s0 with tx := q1 }) }
        { q with sending := q.sending ++ [⟨sendOf req, some (toAddress loc), false⟩] }
        (ups ++ [.answer (some (.Sent (.Sent o (some loc))), out)]) n
        (fun i => if i = j.val then g i ++ [⟨sendOf req, some (toAddress loc), false⟩] else g i) := by
      refine ⟨(fun i si hi hsi => ?_), (fun i hi hsi => ?_), ?_⟩
      · rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · subst e'; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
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
        · have hev : i.val ≠ j.val := fun ev => e' (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e'] at hsi
          simp only [hev, ↓reduceIte]
          exact row_congr (hg i si hi hsi) rfl (hup i)
      · rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · rw [ite_eq_left e'] at hsi; simp at hsi
        · have hev : i.val ≠ j.val := fun ev => e' (UScalar.eq_of_val_eq ev)
          rw [ite_eq_right e'] at hsi
          simp only [hev, ↓reduceIte]
          obtain ⟨h1, h2⟩ := hgn i hi hsi
          exact ⟨h1, by rw [hup]; exact h2⟩
      · exact (perm_flatMap_set g n.val j.val ⟨sendOf req, some (toAddress loc), false⟩ hjn).trans
          (hperm.append_right _)
    refine ⟨some (.Sent (.Sent o (some loc))), { s with rows := back (some { s0 with tx := q1 }) },
        { returns := by simp [Udp.call, hsend],
          after := ⟨.take effF (sendOf req) (some (toAddress loc)), { q with sending := q.sending ++ [⟨sendOf req, some (toAddress loc), false⟩] },
            { factual := by show effF = facts.sendFacts _ _ _; rw [heffF, hsendFacts],
              step := Udp.Host.runStep_take_iff.2
                { allowed := hallow_take, host := rfl, sending := rfl, errors := rfl, ephemeral_binds := rfl },
              below := rfl,
              above := rfl,
              up := .cons hans .nil,
              down := rfl,
              sim := ?_ }, ⟨j, s0, q1, hjn, hjs0, hrow1, nextRows⟩⟩ }⟩
    refine sim_frame hs [.rows] [.sending] (by sim_same) (by sim_kept) ?_
    sim_rest
    case count => exact by rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
                          back (some { s0 with tx := q1 }) from rfl, hcnt1, hs.count]
    case slots => exact hslots'
    case ports =>
      intro p
      rw [hs.ports p]
      constructor
      · rintro ⟨i, si, hb_i, rfl⟩
        have hi := hb_i.lt
        have hsi := hb_i.row
        have hpi := hb_i.bound
        by_cases e' : i = j
        · subst e'; rw [hjs0, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, { s0 with tx := q1 }, { lt := hjn, row := by rw [hrow1]; simp, bound := hpi }, rfl⟩
        · exact ⟨i, si, { lt := hi, row := by rw [hrow1, ite_eq_right e']; exact hsi, bound := hpi }, rfl⟩
      · rintro ⟨i, si, hb_i, rfl⟩
        have hi := hb_i.lt
        have hsi := hb_i.row
        have hpi := hb_i.bound
        rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
          back (some { s0 with tx := q1 }) from rfl, hrow1] at hsi
        by_cases e' : i = j
        · subst e'; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
          exact ⟨i, s0, { lt := hjn, row := hjs0, bound := hpi }, rfl⟩
        · rw [ite_eq_right e'] at hsi
          exact ⟨i, si, { lt := hi, row := hsi, bound := hpi }, rfl⟩
    case apart =>
      intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
      rw [show ({ s with rows := back (some { s0 with tx := q1 }) } : Udp X M P R AD).rows =
        back (some { s0 with tx := q1 }) from rfl, hrow1] at hs1 hs2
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
    case boot => exact boot_replace hs.boot rfl j s0 { s0 with tx := q1 } hjs0 hrow1 rfl rfl rfl rfl

end UdpLayerSim
