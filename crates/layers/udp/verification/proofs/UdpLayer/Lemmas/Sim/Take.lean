import UdpLayer.Lemmas.Sim.Sockets
import UdpLayer.Inv.SendQueues
import UdpLayer.Lemmas.Sim.Arrival
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Effect.Take
import UdpLayer.Inv.Sim.Frame
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Build.Meta
import UdpLayer.Effect.Header
import PzProofs

/-! # `take` keeps `Sim`

`take_sim`: a datagram arrival from IP is `rfc/udp`'s `Step` on `.arrival` and
keeps `Sim`, for any receive buffer capacity `c.cap` meeting the RFC minimum
(`Udp.Host.minReceiveBuffer false ≤ c.cap`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- How `rfc/udp` steps on an arrival as the layer's take answered `a` with
the state `s'`: the step to `host'` on the result `r`, a refusal only when
`rfc/udp` may send Port Unreachable, the answer matching the result, and `s'`
standing for the reading after the step. -/
structure TakeRun (c : Cfg) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (a : fictionet_core.layer.Arrival Ab Rf) (s' : Udp X M P R AD)
    (r : Udp.Host.ArrivalResult) (host' : Udp.Host.State) : Prop where
  /-- `rfc/udp`'s step. -/
  step : Udp.Host.Step (Message := Msg) q.host
    (.arrival { receiveBuffer := some c.cap } (arrivalOf dg)) (.arrival r) host'
  /-- An unclaimed datagram that may draw Port Unreachable is refused. -/
  unclaimed : ∀ pu ctx, r = .unclaimed pu →
    (arrivalOf dg).ctx { receiveBuffer := some c.cap } = some ctx →
    ¬ Udp.Host.IcmpErrorForbidden (arrivalOf dg) ctx.addrs → pu = true
  /-- The answer matches the result. -/
  outcome : match a with
    | .Done => r ≠ .unclaimed true
    | .Refused _ => r = .unclaimed true
    | _ => False
  /-- `s'` stands for the reading after the step. -/
  sim : Sim mem c s' { q with host := host' } ups n

/-- What the layer's take of `dg` from `s` answers (`a`, `s'`): a refusal
carries `dg`, and `rfc/udp` steps on the arrival to match (`TakeRun`). -/
structure TakeOut (c : Cfg) (q : Udp.Host.Run) (ups : List Up') (n : Usize) (s : Udp X M P R AD)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (a : fictionet_core.layer.Arrival Ab Rf) (s' : Udp X M P R AD) : Prop where
  /-- The take answers `a` and `s'`. -/
  take : Udp.take mem s dg = ok (a, s')
  /-- A refusal carries `dg`. -/
  refused : ∀ pu, a = .Refused pu → pu.datagram = dg
  /-- `rfc/udp`'s step on the arrival. -/
  run : ∃ r host', TakeRun mem c q ups n dg a s' r host'
  sendQueues : SameSendQueues mem s.rows s'.rows

/-- A datagram arrival from IP is `rfc/udp`'s `Step` on `.arrival` and keeps
`Sim`, for any configured receive buffer capacity `c.cap` meeting the RFC
minimum (`Udp.Host.minReceiveBuffer false ≤ c.cap`). -/
theorem take_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {c : Cfg} (hcap : Udp.Host.minReceiveBuffer false ≤ c.cap) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n)
    (dg : fictionet_interface_datagrams.Datagram (Slice U8)) (hspec : dg.specific ≠ .Acquiring)
    (delivery : dg.endpoints.delivery dg.link dg.directed_broadcast = ok dg.delivery)
    (directedV6 : Udp.Host.udpEndpointIsV6 dg.endpoints = true → dg.directed_broadcast = false) :
    ∃ a s', TakeOut mem c q ups n s dg a s' := by
  have hacq : acquiring dg.specific = ok false := acquiring_false hspec
  set a := arrivalOf dg with hadef
  set rset : Udp.Host.ReceiveSettings := { receiveBuffer := some c.cap } with hrsetdef
  obtain ⟨src, dst, hao⟩ := addresses_total dg
  have hends := hao.call
  have haddr := hao.from_ip
  obtain ⟨octets, hbin, hbytes⟩ := datagram_total dg
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hctx' : a.ctx rset = some (a.ctxAt rset A) := hctx
  have hdel' : Udp.IpDelivery (a.ctxAt rset A) := arrivalOf_ipDelivery dg _ hctx
  set ctx := a.ctxAt rset A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = Udp.noTunnelPorts := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
  have hqself : ({ q with host := q.host } : Udp.Host.Run) = q := rfl
  rcases r with dd | e
  · have hdlen := hm.within
    have hp := hm.header
    have hlo := hm.length_ok
    have hoc := hm.bytes
    have hcheck := hm.checked
    have hdl := slice_len_val dd.octets
    obtain ⟨s0, hs0, hs0v, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        ({ «end» := Slice.len dd.octets } : core.ops.range.RangeTo Usize) octets
        (by show (Slice.len dd.octets).val ≤ _; rw [hdl]; exact hdlen))
    have hHlen : dd.octets.length = (spec dd.header).length := by
      have := congrArg List.length hoc
      rw [octs_length, Udp.datagramBytes, List.length_take, hbytes, octs_length] at this
      have h2 := hlo.2
      rw [hbytes, octs_length] at h2
      show dd.octets.val.length = _
      omega
    have hs0eq : s0.val = dd.octets.val := by
      apply octs_inj
      rw [hoc, hs0v, hbytes, Udp.datagramBytes, ← List.map_take]
      simp only [List.slice, Nat.sub_zero, List.drop_zero]
      rw [hdl, hHlen]
    obtain ⟨chk, hchk, hcf, hct⟩ := hcheck s0 hs0eq
    have hdec : UdpEffect.TakeDecode dg src dst octets (.Ok dd) :=
      { addrs := hends, datagram := hbin, read := hr }
    cases chk
    · obtain ⟨-, e, he⟩ := hcf rfl
      exact ⟨.Done, s,
          { take := UdpEffect.take_of_run (.bad_checksum hacq hdec hs0
              (UdpEffect.checksum_ok_to_run hchk)),
            refused := (fun _ h => by cases h),
            run := ⟨.reject e false false, q.host, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := Udp.rejectWithoutLogs he }⟩, rfl⟩, unclaimed := (fun _ _ h => by cases h), outcome := (fun h => by cases h), sim := hs }⟩, sendQueues := SameSendQueues.refl hRows _ }⟩
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts rfl rfl
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        exact ⟨.Done, s,
          { take := UdpEffect.take_of_run (.bad_source hacq hdec hs0
              { checksum_run := UdpEffect.checksum_ok_to_run hchk
                source_run := UdpEffect.source_invalid_to_run hsv }),
            refused := (fun _ h => by cases h),
            run := ⟨.reject .invalidSource false false, q.host, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := Udp.rejectWithoutLogs hsvctx }⟩, rfl⟩, unclaimed := (fun _ _ h => by cases h), outcome := (fun h => by cases h), sim := hs }⟩, sendQueues := SameSendQueues.refl hRows _ }⟩
      have hsf : sv = false := by simpa using hst
      subst hsf
      have hval := UdpEffect.TakeValid.mk hdec hs0
        (UdpEffect.checksum_ok_to_run hchk) (UdpEffect.source_invalid_to_run hsv)
      obtain ⟨-, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hpts : UdpEffect.TakePorts dd sport port :=
        { src := by simp [Pz.u16_get, hsportdef],
          dst := by simp [Pz.u16_get, hportdef] }
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), specific6_read dg y, ?_⟩
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]; rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          rcases src with x | x <;> simp only [FromIp] at haddr
          have hnv6 : Udp.Host.udpEndpointIsV6 dg.endpoints = false := by
            have length : a.destination.length = 4 := by
              rw [haddr.2, octs_length]
              exact y.property
            change (arrivalOf dg).destination.length = 4 at length
            rw [arrivalOf_destination_length] at length
            cases family : Udp.Host.udpEndpointIsV6 dg.endpoints with
            | false => rfl
            | true =>
              rw [family, ite_eq_left rfl] at length
              omega
          have hy_dst : a.destination = octs y.val := haddr.2
          have hgrp_iff : (gb || dg.directed_broadcast) = true ↔
              (dg.directed_broadcast = true ∨ a.destination = [255, 255, 255, 255] ∨
                (224 ≤ (a.destination.headD 0).toNat ∧ (a.destination.headD 0).toNat < 240)) := by
            rw [hy_dst]
            obtain ⟨o, hyl⟩ := v4_list y
            have hnum := v4_num y o.b0 o.b1 o.b2 o.b3 hyl
            have hb0 : o.b0.val < 256 := o.b0.bv.isLt
            have hb1 : o.b1.val < 256 := o.b1.bv.isLt
            have hb2 : o.b2.val < 256 := o.b2.bv.isLt
            have hb3 : o.b3.val < 256 := o.b3.bv.isLt
            simp only [Bool.or_eq_true, hgbv, hyl, List.map_cons, List.map_nil, List.headD_cons,
              List.cons.injEq, and_true, tn]
            constructor
            · rintro ((h1 | h2) | h3)
              · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl (all_255 (by omega) (by omega) (by omega) (by omega)))
              · exact Or.inl h3
            · rintro (h3 | ⟨c0, c1, c2, c3⟩ | ⟨h1, h2⟩)
              · exact Or.inr h3
              · have d0 : o.b0.val = 255 := (ueq o.b0 255).1 c0
                have d1 : o.b1.val = 255 := (ueq o.b1 255).1 c1
                have d2 : o.b2.val = 255 := (ueq o.b2 255).1 c2
                have d3 : o.b3.val = 255 := (ueq o.b3 255).1 c3
                exact Or.inl (Or.inr (by omega))
              · exact Or.inl (Or.inl (by omega))
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 z => some (.V4 z)
              | .Unknown => none
              | .Acquiring => none, ?_, ?_⟩
            · have h4 := specific4_read dg y gb hgb
              simp only [hgrp, ↓reduceIte] at h4 ⊢
              exact h4
            · show a.specificDestination = _
              have hgb2 : (dg.directed_broadcast || decide (a.destination = [255, 255, 255, 255]) ||
                  (decide (224 ≤ (a.destination.headD 0).toNat) &&
                   decide ((a.destination.headD 0).toNat < 240))) = true := by
                rcases hgrp_iff.1 hgrp with h | h | ⟨h1, h2⟩
                · simp [h]
                · simp [h]
                · rw [decide_eq_true h1, decide_eq_true h2]; simp
              simp only [a, arrivalOf, Udp.Host.udpArrivalOf, hnv6, Bool.false_eq_true, ↓reduceIte, Prod.snd] at hgb2 ⊢
              rw [ite_eq_left hgb2]
              rcases dg.specific with _ | z | _ | _
              · exact congrArg some (by
                  simp only [a, arrivalOf, Udp.Host.udpArrivalOf, hnv6, Bool.false_eq_true, ↓reduceIte, Prod.snd] at hy_dst
                  exact hy_dst)
              · rfl
              · rfl
              · rfl
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            refine ⟨some (.V4 y), ?_, ?_⟩
            · simpa only [hgrpF, Bool.false_eq_true, ↓reduceIte] using specific4_read dg y gb hgb
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : a.destination = d' := by rw [hy_dst, hA.2]
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := fun h =>
                  hgrp (hgrp_iff.2 (by rw [hd2]; exact h))
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hA.2]; rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfind, hfm⟩ := find_spec (X := X) mem s port sp src sport n hs.count hrow
      have hlk := UdpEffect.TakeLookup.mk hpts (UdpEffect.specific_to_run hspc)
        (UdpEffect.find_to_run hfind)
      let D : Udp.Delivered :=
        { srcPort := Udp.replyPort H.srcPort, dstPort := H.dstPort, data := Udp.datagramData a.bytes H
          addrs := ctx.addrs, checksummed := if H.checksum = 0 then false else true
          specificDestination := ctx.specificDestination }
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ q.host.ports, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, si, hb_i, rfl⟩ := (hs.ports p).1 hpm
          have hin := hb_i.lt
          have hsi := hb_i.row
          have hs0' := hb_i.bound
          have hpa : (portOfSock si).address.map Udp.Host.Address.octets = localOcts si.address :=
            toAddress_octets si.address
          have := (receives_iff ctx si sp hsd src sport (portOfSock si) port D rfl rfl hDsrc hDsp
            rfl rfl hpa hs0').1 hrc
          exact hfm i (by simp) hin si hsi this
        have hclass := arrival_delivery_class dg src dst (by exact ⟨hends, haddr⟩) delivery directedV6
        obtain ⟨u, hu, huv⟩ := unanswerable_spec src dst dg ctx.addrs hA a hclass rfl rfl
        by_cases hut : u = true
        · subst hut
          exact ⟨.Done, s,
          { take := UdpEffect.take_of_run (.unmatched_silent hacq hval hlk
              (UdpEffect.unanswerable_to_run hu)),
            refused := (fun _ h => by cases h),
            run := ⟨.unclaimed false, q.host,
              { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := ⟨⟨D, hD, hun⟩, fun h => by cases h⟩ }⟩, rfl⟩
                unclaimed := fun pu ctx' hpu hctx_in hnf => by
                  rw [hctx', Option.some.injEq] at hctx_in; subst hctx_in
                  exact absurd (huv.1 rfl) hnf
                outcome := fun h => by cases h
                sim := hs }⟩, sendQueues := SameSendQueues.refl hRows _ }⟩
        · have huf : u = false := by simpa using hut
          subst huf
          have hnf : ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs := fun h => by
            have := huv.2 h; cases this
          exact ⟨.Refused { datagram := dg }, s,
          { take := UdpEffect.take_of_run (.unmatched_refused hacq hval hlk
              (UdpEffect.unanswerable_to_run hu)),
            refused := (fun pu h => by cases h; rfl),
            run := ⟨.unclaimed true, q.host, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := ⟨⟨D, hD, hun⟩, fun _ => hnf⟩ }⟩, rfl⟩, unclaimed := (fun pu _ hpu _ _ => by cases hpu; rfl), outcome := rfl, sim := hs }⟩, sendQueues := SameSendQueues.refl hRows _ }⟩
      · -- Matched socket `j`.
        have hjn := hfm.below
        obtain ⟨sj, hsj, hT⟩ := hfm.takes
        obtain ⟨o', back, hrowAt⟩ := hRows.law.agree s.rows j
        have hrow' := hrowAt.row
        have hrm := hrowAt.row_mut
        rw [hsj, Result.ok.injEq] at hrow'; subst hrow'
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hrj := hg j sj hjn hsj
        obtain ⟨es, met, pay, hrq⟩ := hrj.rx
        have hv := hrq.view
        have hpaycap := hrq.cap
        have hdg := hrq.datagrams
        have hes0 := hrq.unbound
        have hheld := hrq.held
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          have hlt16 : (core.num.U16.from_be_bytes dd.header.length).val < 65536 :=
            (core.num.U16.from_be_bytes dd.header.length).bv.isLt
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535; omega
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2; rw [hbytes, octs_length] at this; exact this
        have hs0len : s0.length = (Slice.len dd.octets).val := by
          show s0.val.length = _; rw [hs0eq]; rfl
        obtain ⟨s2, hs2, hs2v', hs2l'⟩ := ok_of_spec
          (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
            ({ start := HEADER } : core.ops.range.RangeFrom Usize) s0
            (by show HEADER.val ≤ s0.length
                rw [hs0len, hdl, hHlen]; rw [UdpLayerSend.header_val]; exact h8))
        have hs2v : s2.val = octets.val.slice HEADER.val (Slice.len dd.octets).val := by
          rw [hs2v', hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.drop_take]
        have hs2l : s2.length = (Slice.len dd.octets).val - HEADER.val := by
          rw [hs2l', hs0len]
        have hs2len : s2.length = (spec dd.header).length - 8 := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; rw [UdpLayerSend.header_val]
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1; rw [List.drop_take, hdl, hHlen]; rw [UdpLayerSend.header_val]
        obtain ⟨opts, hopts, hoptsv⟩ := options_in_spec dg
        have hoptl : opts.length = (optionsOf dg).length := by rw [← hoptsv, octs_length]
        have hpS0 : Udp.parseHeader (octs s0.val) = some H := by
          rw [hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.map_take, parseHeader_take _ _ (by rw [hdl, hHlen]; exact h8), ← hbytes]
          exact hp
        obtain ⟨ch, hcs, hcsv⟩ := checksummed_spec s0 H hpS0
        set m0 : Meta := (UdpBuild.queueMeta dst src sport 0#usize 0#usize (.Datagram sp ch (Slice.len opts))) with hm0def
        obtain ⟨b, q', hpo⟩ := push_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst hM hP hv m0 opts s2
        have hpush := hpo.call
        have hfalse := hpo.full
        have htrue := hpo.queued
        have hsj0 : sj.port ≠ 0#u16 := by rw [hT.port_eq]; exact hT.port_ne
        set p := portOfSock sj with hpdef
        have hpa : p.address.map Udp.Host.Address.octets = localOcts sj.address :=
          toAddress_octets sj.address
        have hpmem : p ∈ q.host.ports := (hs.ports p).2 ⟨j, sj, { lt := hjn, row := hsj, bound := hsj0 }, rfl⟩
        have hrecv : p.Receives D :=
          (receives_iff ctx sj sp hsd src sport p port D rfl rfl hDsrc hDsp rfl rfl hpa hsj0).2 hT
        have htake : Udp.take mem s dg =
            ok (.Done, { s with rows := back (some { sj with rx := q' }) }) :=
          UdpEffect.take_of_run (.matched hacq hval hlk
            (.queued
              { options_run := UdpEffect.options_in_to_run hopts
                checksum_run := UdpEffect.checksummed_to_run hcs }
              hrm
              (.mk hs2 (UdpEffect.queue_push_parts_to_run hpush))))
        cases b
        · -- Receive buffer full or datagram exceeds configured receive buffer: `.lost`.
          obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hlost : q.host.Waiting p ∨ rset.ExceedsBuffer a D := by
            rcases hfull with hes_ne | hover
            · left
              have hf := hheld hsj0
              cases es with
              | nil => exact absurd rfl hes_ne
              | cons e0 _ =>
                have hmem : heldOfEntry sj pay.val e0 ∈
                    q.host.held.filter (fun h => decide (h.port = p)) := by
                  rw [hf]; exact List.mem_cons_self
                rw [List.mem_filter] at hmem
                exact ⟨_, hmem.1, of_decide_eq_true hmem.2⟩
            · right
              have hdlen' : D.data.length = s2.length := by
                rw [← hs2data, octs_length]
              refine ⟨?_, ?_⟩
              · cases D.addrs <;>
                  simp only [Udp.Host.minReceiveBuffer, Bool.false_eq_true, ↓reduceIte] at hcap ⊢ <;>
                  omega
              · change c.cap < (optionsOf dg).length + D.data.length
                omega
          have hwrit := hRows.law.write s.rows j sj back hrm sj
          have hcnt := hwrit.count
          have hrow' := hwrit.rows
          have hsame : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row (back (some sj)) i = mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i := by
            intro i; rw [hrow']; by_cases e : i = j <;> simp [e, hsj]
          refine ⟨.Done, _,
          { take := htake, refused := (fun _ h => by cases h),
            run := ⟨.lost p D, q.host, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := UdpClause.lost_iff.mpr { receive := hD, port_held := hpmem, receives := hrecv, cause := hlost } }⟩, rfl⟩, unclaimed := (fun _ _ h => by cases h), outcome := (fun h => by cases h), sim := ?_ }⟩,
                   sendQueues := SameSendQueues.write hRows hsj hrm rfl }⟩
          refine sim_frame hs [.rows] [] (by sim_same) (by sim_kept) ?_
          sim_rest
          case waits => exact hs.waits.write hRows hsj hrm id
          case count => exact by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows =
                          back (some sj) from rfl, hcnt, hs.count]
          case slots => exact by rw [show ({ s with rows := back (some sj) } : Udp X M P R AD).rows = back (some sj) from rfl,
                                udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hsj hrm, hs.slots]
          case ports => exact fun p' => by rw [hs.ports p']; simp [BoundAt.rows_iff hsame]
          case apart => exact fun i1 i2 s1 s2 hi1 hi2 hs1 hs2 => by rw [hsame] at hs1 hs2; exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2
          case rows => exact ⟨g, fun i si hi hsi => by rw [hsame] at hsi; exact hg i si hi hsi,
                               fun i hi hsi => by rw [hsame] at hsi; exact hgn i hi hsi, hperm⟩
          case boot => exact boot_same hs.boot rfl hsame
        · -- Delivered into `sj.rx`: `Sim` holds with `q.host.held ++ [⟨p, D, a.options, none⟩]`.
          obtain ⟨⟨at', len, gap, met', pay'⟩, hpq⟩ := htrue rfl
          try dsimp only at hpq
          have hlenv := hpq.len_val
          have hpaylen := hpq.pay_len
          have hv' := hpq.view
          have hkeep := hpq.keeps
          have hread := hpq.reads
          set m1 : Meta := { m0 with offset := at', len := len } with hm1def
          set sj1 : Socket M P := { sj with rx := q' } with hsj1def
          have hwrit := hRows.law.write s.rows j sj back hrm sj1
          have hcnt := hwrit.count
          have hrow' := hwrit.rows
          have hDaddrs : ipPair src dst = ctx.addrs := by
            cases hca : ctx.addrs <;> rw [hca] at hA <;>
              rcases src with _ | _ <;> rcases dst with _ | _ <;>
              simp only [SameIp, ipPair] at hA ⊢
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
            · obtain ⟨h1, h2⟩ := hA; subst h1 h2; rfl
          have hnew_held : heldOfEntry sj1 pay'.val m1 = ⟨p, D, a.options, none⟩ := by
            have hkl : optLen m1 = opts.length := by
              simp [optLen, m1, m0, slice_len_val]
            simp only [heldOfEntry, hkl, hread, List.drop_left, List.take_left, hs2data, m1, m0]
            have hopt_eq : octs opts.val = a.options := hoptsv
            rw [hopt_eq]
            refine congrArg (fun d' => (⟨p, d', a.options, none⟩ : Udp.Host.Held)) ?_
            dsimp only [D]
            rw [hDaddrs, ← hsd]
            have hdstp : sj.port.val = H.dstPort := congrArg UScalar.val hT.port_eq
            rw [hdstp]
            cases ch <;> by_cases hz : H.checksum = 0
            · exact absurd (hcsv.1 rfl) (by simp [hz])
            · simp [hz]; rfl
            · simp [hz]; rfl
            · exact absurd (hcsv.2 hz) (by simp)
          have hother : ∀ i si, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some si) →
              si.port ≠ 0#u16 → i ≠ j → portOfSock si ≠ p := by
            intro i si hi hsi hpi e he
            exact hs.apart i j si sj hi hjn hsi hsj hpi hsj0 e (by rw [he]; exact overlaps_refl _)
          refine ⟨.Done, _,
          { take := htake, refused := (fun _ h => by cases h),
            run := ⟨.deliver p D a.options none, { q.host with held := q.host.held ++ [⟨p, D, a.options, none⟩] }, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := UdpClause.deliver_iff.mpr { receive := hD, port_held := hpmem, receives := hrecv, options_eq := rfl, tos_eq := Or.inl rfl } }⟩, rfl⟩, unclaimed := (fun _ _ h => by cases h), outcome := (fun h => by cases h), sim := ?_ }⟩,
                   sendQueues := SameSendQueues.write hRows hsj hrm rfl }⟩
          refine sim_frame hs [.rows] [.held] (by sim_same) (by sim_kept) ?_
          sim_rest
          case waits => exact hs.waits.write hRows hsj hrm id
          case count => exact by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows =
                          back (some sj1) from rfl, hcnt, hs.count]
          case slots => exact by rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1) from rfl,
                                udpSlotCount_row_mut mem.fictionet_corelayerRowsSelf_RowsSocketInst hRows hs.count hsj hrm, hs.slots]
          case ports =>
            intro p'
            rw [hs.ports p']
            constructor
            · rintro ⟨i, si, hb_i, rfl⟩
              have hsi := hb_i.row
              by_cases e : i = j
              · subst e; rw [hsj, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj1, { hb_i with lt := hjn, row := by rw [hrow']; simp }, rfl⟩
              · exact ⟨i, si, { hb_i with row := by rw [hrow', ite_eq_right e]; exact hsi }, rfl⟩
            · rintro ⟨i, si, hb_i, rfl⟩
              have hi := hb_i.lt
              have hsi := hb_i.row
              have hpi := hb_i.bound
              rw [hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                exact ⟨i, sj, { hb_i with lt := hjn, row := hsj }, rfl⟩
              · rw [ite_eq_right e] at hsi; exact ⟨i, si, { hb_i with row := hsi }, rfl⟩
          case apart =>
            intro i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
            rw [hrow'] at hs1 hs2
            by_cases e1 : i1 = j
            · subst e1; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs1; subst hs1
              rw [ite_eq_right (Ne.symm hne)] at hs2
              exact hs.apart i1 i2 sj s2 hi1 hi2 hsj hs2 hp1 hp2 hne
            · rw [ite_eq_right e1] at hs1
              by_cases e2 : i2 = j
              · subst e2; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hs2; subst hs2
                exact hs.apart i1 i2 s1 sj hi1 hi2 hs1 hsj hp1 hp2 hne
              · rw [ite_eq_right e2] at hs2
                exact hs.apart i1 i2 s1 s2 hi1 hi2 hs1 hs2 hp1 hp2 hne
          case heldPorts =>
            intro h hm
            rcases List.mem_append.1 hm with h1 | h2
            · exact hs.heldPorts h h1
            · rw [List.mem_singleton] at h2; subst h2; exact hpmem
          case rows =>
            refine ⟨g, fun i si hi hsi => ?_, fun i hi hsi => ?_, hperm⟩
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · subst e; rw [ite_eq_left rfl, Result.ok.injEq, Option.some.injEq] at hsi; subst hsi
                refine { hrj with rx := ⟨es.map (moved gap) ++ [m1], met', pay', { view := hv', cap := (by rw [hpaylen]; exact hpaycap), datagrams := ?_, unbound := (fun h => absurd h hsj0), held := (fun _ => ?_) }⟩ }
                · intro m' hm'
                  rcases List.mem_append.1 hm' with h1 | h2
                  · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h1
                    obtain ⟨sp', ch', k', hda⟩ := hdg e' he'
                    exact ⟨sp', ch', k', hda.entry, hda.options_le⟩
                  · rw [List.mem_singleton] at h2; subst h2
                    exact ⟨sp, ch, Slice.len opts,
                      { entry := rfl, options_le := by rw [slice_len_val, hlenv]; omega }⟩
                · show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                    (fun h => decide (h.port = p)) = (es.map (moved gap) ++ [m1]).map (heldOfEntry sj1 pay'.val)
                  rw [List.filter_append, List.map_append, List.map_singleton, hnew_held,
                    hheld hsj0]
                  simp only [List.filter_cons, decide_true, ↓reduceIte, List.filter_nil]
                  congr 1
                  rw [List.map_map]
                  apply List.map_congr_left
                  intro e' he'
                  show heldOfEntry sj pay.val e' = heldOfEntry sj1 pay'.val (moved gap e')
                  simp only [heldOfEntry, sj1, portOfSock, hkeep e' he']
                  rfl
              · rw [ite_eq_right e] at hsi
                have hri := hg i si hi hsi
                refine ⟨hri.handle, ?_, hri.tx⟩
                obtain ⟨es', met'', pay'', hrq''⟩ := hri.rx
                have hheld'' := hrq''.held
                refine ⟨es', met'', pay'', { hrq'' with held := (fun hpi => ?_) }⟩
                show (q.host.held ++ [(⟨p, D, a.options, none⟩ : Udp.Host.Held)]).filter
                  (fun h => decide (h.port = portOfSock si)) = _
                rw [List.filter_append, hheld'' hpi]
                have hne := hother i si hi hsi hpi e
                simp [Ne.symm hne]
            · rw [show ({ s with rows := back (some sj1) } : Udp X M P R AD).rows = back (some sj1)
                from rfl, hrow'] at hsi
              by_cases e : i = j
              · rw [ite_eq_left e] at hsi; simp at hsi
              · rw [ite_eq_right e] at hsi; exact hgn i hi hsi
          case boot => exact boot_replace hs.boot rfl j sj sj1 hsj hrow' rfl rfl rfl rfl
  · obtain ⟨-, e', he'⟩ := hm
    exact ⟨.Done, s,
          { take := UdpEffect.take_of_run (.bad_header hacq
              { addrs := hends, datagram := hbin, read := hr }),
            refused := (fun _ h => by cases h),
            run := ⟨.reject e' false false, q.host, { step := ⟨UdpClause.arrivalAllowed_iff.2 ⟨ctx, { ctx_eq := hctx, allowed := Udp.rejectWithoutLogs he' }⟩, rfl⟩, unclaimed := (fun _ _ h => by cases h), outcome := (fun h => by cases h), sim := hs }⟩, sendQueues := SameSendQueues.refl hRows _ }⟩

end UdpLayerSim
