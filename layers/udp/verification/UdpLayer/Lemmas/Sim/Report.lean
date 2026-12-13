import UdpLayer.Lemmas.Sim.Errored
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Sim.Quoted
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Build.Control
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Record.Build.TransportError

/-! # An ICMP error report keeps `Sim`

`report_sim`: an ICMP error IP hands up is `rfc/udp`'s `Step` on `.icmp` (with
`sendTunnelPorts = Udp.noTunnelPorts`) and leaves the layer's state unchanged
(`Sim` kept). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue UdpEffect
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- `rfc/udp`'s step on the ICMP error `e` to the result `r`, and `r`
matching the layer's answer `a`. -/
structure ReportRun (c : Cfg) (q : Udp.Host.Run) (e : fictionet_interface_datagrams.Errored (Slice U8))
    (a : fictionet_core.layer.Arrival Ab Rf) (r : Udp.Host.IcmpResult Msg) : Prop where
  /-- `rfc/udp`'s step. -/
  step : Udp.Host.Step (Message := Msg) q.host
    (.icmp (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e)) (.icmp r) q.host
  /-- The result matches the answer. -/
  answer : match a with
    | .Done => r = .discarded false
    | .Up (.Icmp _ rp e') => icmpOf e' = erroredOf e ∧ r = .passedUp (portOfRec rp) (erroredOf e)
    | _ => False

/-- What the layer's report of the ICMP error `e` from `s` answers (`a`):
`rfc/udp`'s step on the error, its result `r` matching `a`. -/
structure ReportOut (c : Cfg) (q : Udp.Host.Run) (s : Udp X M P R AD)
    (e : fictionet_interface_datagrams.Errored (Slice U8)) (a : fictionet_core.layer.Arrival Ab Rf) : Prop where
  /-- The report answers `a`. -/
  report : Udp.report mem s e = ok a
  /-- `rfc/udp`'s step, its result matching `a`. -/
  run : ∃ r, ReportRun c q e a r

/-- An ICMP error IP hands up is `rfc/udp`'s `Step` on `.icmp` (with
`sendTunnelPorts = Udp.noTunnelPorts`) and leaves the layer's state unchanged
(`Sim` preserved). -/
theorem report_sim
    (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (coherent : DatagramsEffect.CoherentError e) :
    ∃ a, ReportOut mem c q s e a := by
  by_cases hproto : e.protocol = PROTOCOL
  swap
  · refine ⟨.Done,
        { report := (by unfold Udp.report; simp [hproto]), run := ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩ }⟩
    rintro p _ ⟨hp, -⟩
    have hpv : e.protocol.val = PROTOCOL.val := by
      simpa [erroredOf, Udp.Host.udpErroredOf, Udp.protocolNumber, PROTOCOL] using hp
    exact hproto (UScalar.eq_of_val_eq hpv)
  have hprot17 : (erroredOf e).protocol = Udp.protocolNumber.toNat := by
    simp [erroredOf, Udp.Host.udpErroredOf, hproto, PROTOCOL, Udp.protocolNumber]
  obtain ⟨header, hhdr, hhdrv⟩ := errored_header_total e
  obtain ⟨bytes, hbytes, hbytesv⟩ := errored_bytes_total e
  obtain ⟨original, horig_s, horig_sv⟩ := errored_original_header_total e
  obtain ⟨quoted, hquoted, hquotedv⟩ := errored_quoted_total e
  set v6 : Bool := Udp.Host.udpEndpointIsV6 e.control_endpoints with hv6def
  set v4 : Bool := !v6 with hv4def
  have hisv4 : (erroredOf e).isV4 = v4 := by
    simp [hv4def, hv6def, erroredOf, Udp.Host.udpErroredOf, Udp.Host.IcmpError.isV4]
  have hbytes_eq : (erroredOf e).control.bytes = octs bytes.val := by
    simp only [erroredOf, Udp.Host.udpErroredOf, hbytesv]; split <;> rfl
  have horig_eq : (erroredOf e).originalHeader = octs original.val := by
    simp only [erroredOf, Udp.Host.udpErroredOf, horig_sv]; split <;> rfl
  have hquoted_eq : (erroredOf e).quoted = octs quoted.val := by
    simp only [erroredOf, Udp.Host.udpErroredOf, hquotedv]; split <;> rfl
  have hquote : DatagramsEffect.CoherentQuote v4 original e.quoted_endpoints := by
    have quoted := coherent.quote original horig_s
    cases family : e.control_endpoints <;>
      simpa [hv4def, hv6def, family, Udp.Host.udpEndpointIsV6] using quoted
  have hkind := coherent.kind bytes hbytes
  have sameFamily : Udp.Host.udpEndpointIsV6 e.control_endpoints =
      Udp.Host.udpEndpointIsV6 e.quoted_endpoints := by
    generalize e.quoted_endpoints = endpoints at hquote ⊢
    cases hquote with
    | v4 family => simpa only [hv4def, hv6def, Bool.not_eq_true', Udp.Host.udpEndpointIsV6] using family
    | v6 family => simpa only [hv4def, hv6def, Bool.not_eq_false', Udp.Host.udpEndpointIsV6] using family
  have hprotoRead : (e.protocol != PROTOCOL) = false := bne_eq_false_iff_eq.mpr hproto
  have report_eq : Udp.report mem s e = (do
      if v4 && (e.icmp.kind = 4#u8)
      then ok fictionet_core.layer.Arrival.Done
      else
        let (source, destination) ←
          fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints
        let b1 ← Udp.own mem s source
        if b1
        then
          let i := Slice.len quoted
          if i < 4#usize
          then ok fictionet_core.layer.Arrival.Done
          else
            let b2 ← zero_checksum quoted
            if (¬ v4) && b2
            then ok fictionet_core.layer.Arrival.Done
            else
              let i1 ← Slice.index_usize quoted 0#usize
              let i2 ← lift (core.convert.num.FromU16U8.from i1)
              let i3 ← i2 <<< 8#i32
              let i4 ← Slice.index_usize quoted 1#usize
              let i5 ← lift (core.convert.num.FromU16U8.from i4)
              let src_port ← lift (i3 ||| i5)
              let i6 ← Slice.index_usize quoted 2#usize
              let i7 ← lift (core.convert.num.FromU16U8.from i6)
              let i8 ← i7 <<< 8#i32
              let i9 ← Slice.index_usize quoted 3#usize
              let i10 ← lift (core.convert.num.FromU16U8.from i9)
              let dst_port ← lift (i8 ||| i10)
              let o ←
                Udp.sender mem s src_port source destination
                  dst_port
              match o with
              | none => ok fictionet_core.layer.Arrival.Done
              | some «at» =>
                let o1 ←
                  mem.fictionet_corelayerRowsSelf_RowsSocketInst.row
                    s.rows «at»
                match o1 with
                | none => ok fictionet_core.layer.Arrival.Done
                | some s =>
                  let a ←
                    fictionet_interface_datagrams.ErroredSharedASliceU8.source
                      e
                  let a1 ←
                    fictionet_interface_datagrams.ErroredSharedASliceU8.destination
                      e
                  let o2 ←
                    fictionet_interface_datagrams.ErroredSharedASliceU8.specific_destination
                      e
                  let rp ←
                    Socket.receive_port
                      mem.coreconvertAsRefSelf_MetaSliceMetaInst
                      mem.coreconvertAsMutSelf_MetaSliceMetaInst
                      mem.coreconvertAsRefSelf_PayloadSliceU8Inst
                      mem.coreconvertAsMutSelf_PayloadSliceU8Inst
                      s
                  ok (fictionet_core.layer.Arrival.Up
                    (fictionet_interface_datagrams_with_ports.FromUdp.Icmp
                    «at» rp
                    {
                      control :=
                        {
                          source := a,
                          destination := a1,
                          hop_limit := e.hop_limit,
                          fragment_header := e.fragment_header,
                          header,
                          spec_dest := o2,
                          bytes
                        },
                      protocol := e.protocol,
                      original_header := original,
                      quoted,
                      message := e.icmp
                    }))
        else ok fictionet_core.layer.Arrival.Done) := by
    unfold Udp.report
    simp only [hprotoRead, Bool.false_eq_true, ↓reduceIte, hhdr, bind_ok, hbytes, horig_s, hquoted]
    cases hc : e.control_endpoints <;> cases hq : e.quoted_endpoints <;>
      simp only [hc, hq, Udp.Host.udpEndpointIsV6, Bool.true_eq_false, Bool.false_eq_true] at sameFamily
    all_goals
      simp only [hc, hq, bind_ok, uncurry_apply_pair, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, errored_message_total]
      simp only [hv4def, hv6def, hc, Udp.Host.udpEndpointIsV6, Bool.not_true, Bool.not_false]
      rw [← hc, ← hq]
      congr 1
  have htype : (erroredOf e).type = ⟨(bytes.val.headD 0#u8).bv⟩ := by
    simp only [Udp.Host.IcmpError.type, hbytes_eq]
    cases bytes.val with
    | nil => rfl
    | cons b _ => rfl
  have hsq : (v4 && (bytes.val.headD 0#u8 = 4#u8)) =
      Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type := by
    rw [hisv4, htype, Udp.Host.sourceQuench]
    congr 1
    by_cases h4 : bytes.val.headD 0#u8 = 4#u8
    · rw [h4]; rfl
    · have hne : (⟨(bytes.val.headD 0#u8).bv⟩ : UInt8) ≠ 4 := fun eq => h4 (UScalar.eq_of_val_eq (by
        have := congrArg UInt8.toNat eq; simpa [UInt8.toNat] using this))
      rw [decide_eq_false h4, beq_eq_false_iff_ne.2 hne]
  by_cases hq4 : (v4 && (bytes.val.headD 0#u8 = 4#u8)) = true
  · refine ⟨.Done,
        { report := ?_, run := ⟨.discarded false, { step := ⟨Or.inl (by rw [← hsq]; exact hq4), rfl⟩, answer := rfl }⟩ }⟩
    rw [report_eq]
    simp only [hkind, hq4, ↓reduceIte]
  have hq4F : (v4 && (bytes.val.headD 0#u8 = 4#u8)) = false := by simpa using hq4
  have hsqF : Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type = false := by rw [← hsq]; exact hq4F
  obtain ⟨source, hqsrc, hqsrcm⟩ := quoted_source_spec hquote
  obtain ⟨orig, hqs⟩ := hqsrcm
  have horig := hqs.addrs
  have hsrcOct := hqs.source
  have hisv6 := hqs.v6
  have horig_e : (erroredOf e).original = some orig := by
    rw [Udp.Host.IcmpError.original, hisv4, horig_eq]; exact horig
  obtain ⟨destination, hqdst, hdstOct⟩ := quoted_destination_spec hquote horig
  obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg
    hs.config.source4 hs.config.source6 hs.config.addresses source
  have hendpoints : fictionet_interface_datagrams.DatagramEndpoints.addresses e.quoted_endpoints =
      ok (source, destination) := by
    rw [quoted_source_to_run hqsrc, quoted_destination_to_run hqdst]
    cases endpoints : e.quoted_endpoints <;>
      simp only [fictionet_interface_datagrams.DatagramEndpoints.addresses, quotedSource,
        quotedDestination, fictionet_core.addresses.Address.v4, fictionet_core.addresses.Address.v6,
        lift, bind_ok, uncurry_apply_pair]
  have hown_oct : bown = true ↔ orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := by
    rw [hownv, hsrcOct, ← toAddress_octets' source]
    constructor
    · intro h; exact List.mem_map.2 ⟨toAddress source, h, rfl⟩
    · intro h
      obtain ⟨a, ha, hae⟩ := List.mem_map.1 h
      have : a = toAddress source := by
        cases a with
        | v4 bs h4 =>
          cases source with
          | V4 u => simp only [toAddress, Udp.Host.Address.octets] at hae ⊢; subst hae; rfl
          | V6 u =>
            simp only [toAddress, Udp.Host.Address.octets] at hae
            have hl := congrArg List.length hae
            have hu : u.val.length = 16 := u.property
            rw [h4, octs_length, hu] at hl; omega
        | v6 bs h16 =>
          cases source with
          | V4 u =>
            simp only [toAddress, Udp.Host.Address.octets] at hae
            have hl := congrArg List.length hae
            have hu : u.val.length = 4 := u.property
            rw [h16, octs_length, hu] at hl; omega
          | V6 u => simp only [toAddress, Udp.Host.Address.octets] at hae ⊢; subst hae; rfl
      subst this; exact ha
  cases bown
  · refine ⟨.Done,
        { report := ?_, run := ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩ }⟩
    · simp [report_eq, hkind, hq4F, hendpoints, hown]
    · intro p _ hsent
      obtain ⟨_, _, orig', hsent⟩ := UdpClause.sent_iff.mp hsent
      have horig' := hsent.original
      have hmem' := hsent.src_held
      rw [horig_e, Option.some.injEq] at horig'; subst horig'
      have := hown_oct.2 hmem'; cases this
  have hsrcMem : orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := hown_oct.1 rfl
  by_cases h4 : quoted.length < 4
  · have h4v : quoted.val.length < 4 := h4
    refine ⟨.Done,
        { report := ?_, run := ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩ }⟩
    · simp [report_eq, hkind, hq4F, hendpoints, hown, h4v]
    · intro p _ hsent
      obtain ⟨sp, dp, _, hsent⟩ := UdpClause.sent_iff.mp hsent
      have hports := hsent.ports
      simp only [Udp.Host.IcmpError.ports, hquoted_eq] at hports
      have h4v : quoted.val.length < 4 := h4
      generalize quoted.val = l at h4v hports
      refine match l, h4v, hports with
        | _ :: _ :: _ :: _ :: _, h4v, _ => by simp at h4v; omega
        | [], h4v, hports | [_], h4v, hports | [_, _], h4v, hports | [_, _, _], h4v, hports => by
          simp at hports
  have hge4 : 4 ≤ quoted.val.length := by show 4 ≤ quoted.length; omega
  have hlt4F : ¬ Slice.len quoted < 4#usize := by have := slice_len_val quoted; scalar_tac
  have hge4' := hge4
  generalize hqv : quoted.val = l at hge4'
  refine match l, hqv, hge4' with
    | q0 :: q1 :: q2 :: q3 :: qrest, hqv, _ => ?_
    | [], _, hge4' | [_], _, hge4' | [_, _], _, hge4' | [_, _, _], _, hge4' => by simp at hge4'
  have hzc := zero_checksum_spec quoted
  have hzc_eq : (match octs quoted.val with
      | _ :: _ :: _ :: _ :: _ :: _ :: x :: y :: _ => x == 0 && y == 0
      | _ => false) = (erroredOf e).zeroChecksum := by
    simp only [Udp.Host.IcmpError.zeroChecksum, hquoted_eq]
    rfl
  replace hzc : zero_checksum quoted = ok (erroredOf e).zeroChecksum := by rw [← hzc_eq]; exact hzc
  have hi0 : Slice.index_usize quoted 0#usize = ok q0 := by
    rw [index_ok quoted 0#usize (by show 0 < quoted.length; omega)]; simp [hqv]
  have hi1 : Slice.index_usize quoted 1#usize = ok q1 := by
    rw [index_ok quoted 1#usize (by show 1 < quoted.length; omega)]; simp [hqv]
  have hi2 : Slice.index_usize quoted 2#usize = ok q2 := by
    rw [index_ok quoted 2#usize (by show 2 < quoted.length; omega)]; simp [hqv]
  have hi3 : Slice.index_usize quoted 3#usize = ok q3 := by
    rw [index_ok quoted 3#usize (by show 3 < quoted.length; omega)]; simp [hqv]
  have hq0b : (core.convert.num.FromU16U8.from q0).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z0, hz0, hz0v⟩ := shift8 _ hq0b
  rw [core.convert.num.FromU16U8.from_val_eq] at hz0v
  set src_port : U16 := z0 ||| core.convert.num.FromU16U8.from q1 with hspdef
  have hspv : src_port.val = Udp.be16 ⟨q0.bv⟩ ⟨q1.bv⟩ := by
    rw [hspdef, or_low z0 q1 q0.val hz0v, be16_val]
  have hq2b : (core.convert.num.FromU16U8.from q2).val < 256 := by
    rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
  obtain ⟨z2, hz2, hz2v⟩ := shift8 _ hq2b
  rw [core.convert.num.FromU16U8.from_val_eq] at hz2v
  set dst_port : U16 := z2 ||| core.convert.num.FromU16U8.from q3 with hdpdef
  have hdpv : dst_port.val = Udp.be16 ⟨q2.bv⟩ ⟨q3.bv⟩ := by
    rw [hdpdef, or_low z2 q3 q2.val hz2v, be16_val]
  have heports : (erroredOf e).ports = some (src_port.val, dst_port.val) := by
    simp [Udp.Host.IcmpError.ports, hquoted_eq, hqv, hspv, hdpv]
  by_cases hblock : ((!v4) && (erroredOf e).zeroChecksum) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hblock
    obtain ⟨hv4F, hzcT⟩ := hblock
    have hv6T : v6 = true := by rw [hv4def, Bool.not_eq_false'] at hv4F; exact hv4F
    refine ⟨.Done,
        { report := ?_, run := ⟨.discarded false, { step := ⟨Or.inr (Or.inr ?_), rfl⟩, answer := rfl }⟩ }⟩
    · simp [report_eq, hkind, hq4F, hendpoints, hown, hlt4F, hzc, hv4F, hzcT]
    · intro hact
      simp only [Udp.Host.IcmpActOk, horig_e, heports, Udp.IcmpActAllowed, hisv6, hv4F, hzcT,
        Udp.IcmpQuote.Originated] at hact
      obtain ⟨-, hts⟩ := hact rfl trivial trivial
      obtain ⟨_, hts⟩ := UdpClause.tunnelSender_iff.mp hts
      rcases hts.tunnel with htun | htun <;> exact no_tunnel _ htun
  · have hblockF : ((!v4) && (erroredOf e).zeroChecksum) = false := by simpa using hblock
    have hact : Udp.Host.IcmpActOk q.host.ports (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e) := by
      simp only [Udp.Host.IcmpActOk, horig_e, heports, Udp.IcmpActAllowed, hisv6]
      intro hv4_0 hzcT _
      have hv4F : v4 = false := by cases v4 <;> simp_all
      simp [hv4F, hzcT] at hblockF
    have hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
      obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
    obtain ⟨sr, hsender, hsrm⟩ := sender_spec (X := X) mem s src_port
      source destination dst_port n hs.count hR
    rcases sr with _ | at'
    · refine ⟨.Done,
        { report := ?_, run := ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩ }⟩
      · simp [report_eq, hkind, hq4F, hendpoints, hown, hlt4F, hzc, hblockF,
          hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender]
      · intro p hpm hsent
        obtain ⟨sp, dp, orig', hsent⟩ := UdpClause.sent_iff.mp hsent
        have hp' := hsent.ports
        have hpp := hsent.port
        have ho' := hsent.original
        have hpa := hsent.address
        have hprem := hsent.remote
        rw [heports, Option.some.injEq, Prod.mk.injEq] at hp'
        obtain ⟨rfl, rfl⟩ := hp'
        rw [horig_e, Option.some.injEq] at ho'; subst ho'
        obtain ⟨i, si, hb_i, rfl⟩ := (hs.ports p).1 hpm
        have hin := hb_i.lt
        have hsi := hb_i.row
        have hsp0 := hb_i.bound
        have hp_eq : si.port = src_port := UScalar.eq_of_val_eq hpp
        have hp_ne : src_port ≠ 0#u16 := by rw [← hp_eq]; exact hsp0
        obtain ⟨bt, hbt, hbtv⟩ := bound_to_spec si.address source
        have hbtT : bt = true := hbtv.2 (by
          rw [← hsrcOct]
          rcases hpa with hpa | hpa
          · left; cases ha : si.address <;> simp [portOfSock, ha] at hpa ⊢
          · right
            have : localOcts si.address = (portOfSock si).address.map Udp.Host.Address.octets :=
              (toAddress_octets si.address).symm
            rw [this, hpa])
        rw [hbtT] at hbt
        obtain ⟨mr, hmr, hmrv⟩ := matches_remote_spec si.remote destination dst_port
        have hmrT : mr = true := hmrv.2 (by
          rw [← hdstOct]
          cases hrem : si.remote with
          | none => simp [remoteOf]
          | some _ => simpa [portOfSock, remoteOf, hrem] using hprem)
        rw [hmrT] at hmr
        exact hsrm i hin si hsi ⟨hp_eq, hp_ne, hbt, hmr⟩
    · obtain ⟨hatn, s', hsa⟩ := hsrm
      have hs'row := hsa.row
      have hs'p := hsa.port_eq
      have hp0 := hsa.port_ne
      have hbt := hsa.bound
      have hmr := hsa.remote_ok
      obtain ⟨b0, hb0, hb0v⟩ := bound_to_spec s'.address source
      rw [hbt, Result.ok.injEq] at hb0; subst hb0
      obtain ⟨b1, hb1, hb1v⟩ := matches_remote_spec s'.remote destination dst_port
      rw [hmr, Result.ok.injEq] at hb1; subst hb1
      have hs'p0 : s'.port ≠ 0#u16 := by rw [hs'p]; exact hp0
      have hpmem : portOfSock s' ∈ q.host.ports :=
        (hs.ports (portOfSock s')).2 ⟨at', s', { lt := hatn, row := hs'row, bound := hs'p0 }, rfl⟩
      have hsent : (portOfSock s').Sent (hostAddressesOf c) (erroredOf e) := by
        refine UdpClause.sent_iff.mpr ⟨src_port.val, dst_port.val, orig,
          { protocol := hprot17, ports := heports, port := by simp [portOfSock, hs'p],
            original := horig_e, src_held := hsrcMem, address := ?_, remote := ?_ }⟩
        · rcases hb0v.1 rfl with hnone | hsome
          · left; cases ha : s'.address <;> simp [portOfSock, localOcts, ha] at hnone ⊢
          · right
            rw [hsrcOct]
            have : (portOfSock s').address.map Udp.Host.Address.octets = localOcts s'.address :=
              toAddress_octets s'.address
            rw [this, hsome]
        · rw [hdstOct]
          exact hb1v.1 rfl
      have hrp : Socket.receive_port mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s' =
          ok (UdpBuild.receivePort s'.port (address := s'.address) (remote := s'.remote)) := rfl
      obtain ⟨aSrc, haSrc, haSrcV6, haSrcOct⟩ := errored_source_total e
      obtain ⟨aDst, haDst, haDstOct⟩ := errored_destination_total e
      obtain ⟨oSd, hoSd, hoSdOct⟩ := errored_specific_destination_total e
      set err' : fictionet_interface_datagrams.TransportError (Slice U8) Msg :=
        UdpBuild.transportError
          (UdpBuild.control aSrc aDst e.hop_limit e.fragment_header header oSd bytes)
          e.protocol original quoted e.icmp with herr'def
      have herr'_eq : icmpOf err' = erroredOf e := by
        simp only [icmpOf, erroredOf, Udp.Host.udpErroredOf, herr'def, haSrcV6, haSrcOct, haDstOct, hoSdOct,
          hhdrv, hbytesv, horig_sv, hquotedv]
        congr 1
        · congr 1
          · split <;> rfl
          · split <;> rfl
        · split <;> rfl
        · split <;> rfl
      refine ⟨.Up (.Icmp at' (UdpBuild.receivePort s'.port (address := s'.address) (remote := s'.remote)) err'),
        { report := ?_, run := ⟨.passedUp (portOfSock s') (erroredOf e), { step := ⟨UdpClause.passedUp_iff.mpr { whole := rfl, not_quench := hsqF, port_held := hpmem, sent := hsent, act_ok := hact }, rfl⟩, answer := ⟨herr'_eq, rfl⟩ }⟩ }⟩
      have notQuench : ¬ (v4 = true ∧ bytes.val.head?.getD 0#u8 = 4#u8) := by
        simpa using hq4F
      have notBlocked : ¬ (v4 = false ∧ (erroredOf e).zeroChecksum = true) := by
        simpa using hblockF
      simp [report_eq, hkind, hq4F, hendpoints, hown, hlt4F, hzc, notQuench, notBlocked,
        hi0, hi1, hi2, hi3, lift, hz0, hz2, ← hspdef, ← hdpdef, hsender, hs'row,
        haSrc, haDst, hoSd, hrp, herr'def]

end UdpLayerSim
