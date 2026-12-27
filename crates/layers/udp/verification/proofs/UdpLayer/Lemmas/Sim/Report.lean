import UdpLayer.Effect.Report
import UdpLayer.Lemmas.Sim.ErrorReads
import UdpLayer.Lemmas.Sim.Bind
import UdpLayer.Lemmas.Rfc.IpRecord
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Build.Control
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Record.Build.TransportError
import UdpLayer.Effect.Protocol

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
  obtain ⟨answer, ran, runs⟩ := report_spec mem hRows hs.count hs.config.addresses e
  refine ⟨answer, { report := ran, run := ?_ }⟩
  clear ran
  obtain ⟨header, hhdr, hhdrv⟩ := errored_header_total e
  obtain ⟨bytes, hbytes, hbytesv⟩ := errored_bytes_total e
  obtain ⟨original, horig_s, horig_sv⟩ := errored_original_header_total e
  obtain ⟨quoted, source, destination, orig, reads⟩ := error_reads coherent
  obtain ⟨bown, hown, hownv⟩ := own_spec (X := X) mem hcfg
    hs.config.source4 hs.config.source6 hs.config.addresses source
  have hown_oct : bown = true ↔ orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := by
    rw [hownv, reads.source_octets, ← toAddress_octets' source]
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
  cases runs with
  | other_protocol hproto =>
    refine ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩
    rintro p _ ⟨hp, -⟩
    have hpv : e.protocol.val = PROTOCOL.val := by
      simpa [erroredOf, Udp.Host.udpErroredOf, Udp.protocolNumber, UdpLayerSend.protocol_val] using hp
    exact hproto (UScalar.eq_of_val_eq hpv)
  | mixed differ => exact absurd reads.family differ
  | quench isV4 kind =>
    refine ⟨.discarded false, { step := ⟨Or.inl ?_, rfl⟩, answer := rfl }⟩
    rw [reads.quench]
    simp [isV4, kind]
  | elsewhere addresses other =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (addresses.symm.trans reads.endpoints))
    obtain rfl := Library.ok_inj (hown.symm.trans other)
    refine ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩
    intro p _ hsent
    obtain ⟨_, _, orig', hsent⟩ := UdpClause.sent_iff.mp hsent
    have horig' := hsent.original
    have hmem' := hsent.src_held
    rw [reads.original, Option.some.injEq] at horig'; subst horig'
    have := hown_oct.2 hmem'; cases this
  | short read h4 =>
    obtain rfl := Library.ok_inj (reads.octets.symm.trans read)
    refine ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩
    intro p _ hsent
    obtain ⟨sp, dp, _, hsent⟩ := UdpClause.sent_iff.mp hsent
    have hports := hsent.ports
    simp only [Udp.Host.IcmpError.ports, reads.quoted_octets] at hports
    have h4v : quoted.val.length < 4 := h4
    generalize quoted.val = l at h4v hports
    refine match l, h4v, hports with
      | _ :: _ :: _ :: _ :: _, h4v, _ => by simp at h4v; omega
      | [], h4v, hports | [_], h4v, hports | [_, _], h4v, hports | [_, _, _], h4v, hports => by
        simp at hports
  | zero_checksum read long isV6 zero =>
    obtain rfl := Library.ok_inj (reads.octets.symm.trans read)
    have hzcT := Library.ok_inj (reads.zero.symm.trans zero)
    obtain ⟨q0, q1, q2, q3, qrest, hqv⟩ := four_octets long
    have heports : (erroredOf e).ports = some (Udp.be16 ⟨q0.bv⟩ ⟨q1.bv⟩, Udp.be16 ⟨q2.bv⟩ ⟨q3.bv⟩) := by
      simp [Udp.Host.IcmpError.ports, reads.quoted_octets, hqv]
    refine ⟨.discarded false, { step := ⟨Or.inr (Or.inr ?_), rfl⟩, answer := rfl }⟩
    intro hact
    simp only [Udp.Host.IcmpActOk, reads.original, heports, Udp.IcmpActAllowed, reads.version, isV6, hzcT,
      Udp.IcmpQuote.Originated] at hact
    obtain ⟨-, hts⟩ := hact trivial trivial trivial
    obtain ⟨_, hts⟩ := UdpClause.tunnelSender_iff.mp hts
    rcases hts.tunnel with htun | htun <;> exact no_tunnel _ htun
  | @unsent _ _ _ src_port dst_port read sender =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (reads.endpoints.symm.trans read.addresses))
    obtain rfl := Library.ok_inj (reads.octets.symm.trans read.octets)
    obtain ⟨q0, q1, q2, q3, qrest, hqv, hspv, hdpv⟩ := read.ports
    have heports : (erroredOf e).ports = some (src_port.val, dst_port.val) := by
      simp [Udp.Host.IcmpError.ports, reads.quoted_octets, hqv, hspv, hdpv]
    obtain ⟨found, hsender, hsrm⟩ := sender_spec (X := X) mem s src_port
      source destination dst_port n hs.count (fun i => by
        obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩)
    obtain rfl := Library.ok_inj (hsender.symm.trans sender)
    refine ⟨.discarded false, { step := ⟨Or.inr (Or.inl ?_), rfl⟩, answer := rfl }⟩
    intro p hpm hsent
    obtain ⟨sp, dp, orig', hsent⟩ := UdpClause.sent_iff.mp hsent
    have hp' := hsent.ports
    have hpp := hsent.port
    have ho' := hsent.original
    have hpa := hsent.address
    have hprem := hsent.remote
    rw [heports, Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    rw [reads.original, Option.some.injEq] at ho'; subst ho'
    obtain ⟨i, si, hb_i, rfl⟩ := (hs.ports p).1 hpm
    have hin := hb_i.lt
    have hsi := hb_i.row
    have hsp0 := hb_i.bound
    have hp_eq : si.port = src_port := UScalar.eq_of_val_eq hpp
    have hp_ne : src_port ≠ 0#u16 := by rw [← hp_eq]; exact hsp0
    obtain ⟨bt, hbt, hbtv⟩ := bound_to_spec si.address source
    have hbtT : bt = true := hbtv.2 (by
      rw [← reads.source_octets]
      rcases hpa with hpa | hpa
      · left; cases ha : si.address <;> simp [portOfSock, ha] at hpa ⊢
      · right
        have : localOcts si.address = (portOfSock si).address.map Udp.Host.Address.octets :=
          (toAddress_octets si.address).symm
        rw [this, hpa])
    rw [hbtT] at hbt
    obtain ⟨mr, hmr, hmrv⟩ := matches_remote_spec si.remote destination dst_port
    have hmrT : mr = true := hmrv.2 (by
      rw [← reads.destination_octets]
      cases hrem : si.remote with
      | none => simp [remoteOf]
      | some _ => simpa [portOfSock, remoteOf, hrem] using hprem)
    rw [hmrT] at hmr
    exact hsrm i hin si hsi ⟨hp_eq, hp_ne, hbt, hmr⟩
  | @up _ _ _ src_port dst_port at' sock err read sender slot reported =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (reads.endpoints.symm.trans read.addresses))
    obtain rfl := Library.ok_inj (reads.octets.symm.trans read.octets)
    obtain ⟨q0, q1, q2, q3, qrest, hqv, hspv, hdpv⟩ := read.ports
    have heports : (erroredOf e).ports = some (src_port.val, dst_port.val) := by
      simp [Udp.Host.IcmpError.ports, reads.quoted_octets, hqv, hspv, hdpv]
    obtain ⟨found, hsender, hsrm⟩ := sender_spec (X := X) mem s src_port
      source destination dst_port n hs.count (fun i => by
        obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩)
    obtain rfl := Library.ok_inj (hsender.symm.trans sender)
    obtain rfl := Library.ok_inj (hown.symm.trans read.own)
    have hsrcMem : orig.src ∈ (hostAddressesOf c).map Udp.Host.Address.octets := hown_oct.1 rfl
    have hprot17 : (erroredOf e).protocol = Udp.protocolNumber.toNat := by
      simp [erroredOf, Udp.Host.udpErroredOf, read.protocol, UdpLayerSend.protocol_val, Udp.protocolNumber]
    have hsqF : Udp.Host.sourceQuench (erroredOf e).isV4 (erroredOf e).type = false := by
      simpa [reads.quench] using read.not_quench
    have hact : Udp.Host.IcmpActOk q.host.ports (hostAddressesOf c) Udp.noTunnelPorts (erroredOf e) := by
      simp only [Udp.Host.IcmpActOk, reads.original, heports, Udp.IcmpActAllowed, reads.version]
      exact fun v6 zero _ => absurd ⟨v6, by rw [reads.zero, zero]⟩ read.checksum
    obtain ⟨hatn, s', hsa⟩ := hsrm
    obtain rfl := Option.some.inj (Library.ok_inj (hsa.row.symm.trans slot))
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
          original := reads.original, src_held := hsrcMem, address := ?_, remote := ?_ }⟩
      · rcases hb0v.1 rfl with hnone | hsome
        · left; cases ha : s'.address <;> simp [portOfSock, localOcts, ha] at hnone ⊢
        · right
          rw [reads.source_octets]
          have : (portOfSock s').address.map Udp.Host.Address.octets = localOcts s'.address :=
            toAddress_octets s'.address
          rw [this, hsome]
      · rw [reads.destination_octets]
        exact hb1v.1 rfl
    obtain ⟨aSrc, haSrc, haSrcV6, haSrcOct⟩ := errored_source_total e
    obtain ⟨aDst, haDst, haDstOct⟩ := errored_destination_total e
    obtain ⟨oSd, hoSd, hoSdOct⟩ := errored_specific_destination_total e
    obtain rfl := Library.ok_inj (haSrc.symm.trans reported.source)
    obtain rfl := Library.ok_inj (haDst.symm.trans reported.destination)
    obtain rfl := Library.ok_inj (hoSd.symm.trans reported.specific)
    obtain rfl := Library.ok_inj (hhdr.symm.trans reported.header)
    obtain rfl := Library.ok_inj (hbytes.symm.trans reported.bytes)
    obtain rfl := Library.ok_inj (horig_s.symm.trans reported.original)
    obtain ⟨_, read_quoted, quoted_val⟩ := errored_quoted_total e
    obtain rfl := Library.ok_inj (reads.octets.symm.trans read_quoted)
    have herr'_eq : icmpOf err = erroredOf e := by
      rw [reported.copied]
      simp only [icmpOf, erroredOf, Udp.Host.udpErroredOf, haSrcV6, haSrcOct, haDstOct, hoSdOct,
        hhdrv, hbytesv, horig_sv, quoted_val]
      congr 1
      · congr 1
        · split <;> rfl
        · split <;> rfl
      · split <;> rfl
      · split <;> rfl
    exact ⟨.passedUp (portOfSock s') (erroredOf e),
      { step := ⟨UdpClause.passedUp_iff.mpr { whole := rfl, not_quench := hsqF, port_held := hpmem, sent := hsent, act_ok := hact }, rfl⟩
        answer := ⟨herr'_eq, rfl⟩ }⟩

end UdpLayerSim
