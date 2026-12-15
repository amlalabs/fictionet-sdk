import UdpLayer.Lemmas.Sim.Ready
import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Record.Build.IpSend

/-! # Emit and unsent: the send handed to IP

`sendable_ipSend`: a sendable entry, with any valid computed-checksum encoding
of its datagram, is a send `rfc/udp`'s `SendAllowed` allows, and matches
`downRel` both for `emit` and for `unsent`; `sendOf_sendAllowed`: every entry
that fits is an allowed IP send, or, from 0.0.0.0 once its port no longer
holds the bootstrap permission, a `SourceNotLocal` refusal. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- `fictionet_interface_datagrams.length` preserves any length up to 65535. -/
theorem datagrams_length_val {len : Usize} {l : U32} (h : len.val ≤ 65535)
    (hl : fictionet_interface_datagrams.length len = ok l) : l.val = len.val := by
  unfold fictionet_interface_datagrams.length at hl
  simp only [lift, bind_ok] at hl
  have hmax : (UScalar.cast .Usize core.num.U32.MAX).val = 4294967295 := by
    rw [U32.cast_Usize_val_eq]; rfl
  have hng : ¬ (len > UScalar.cast .Usize core.num.U32.MAX) := by
    show ¬ (UScalar.cast .Usize core.num.U32.MAX).val < len.val; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hng), Result.ok.injEq] at hl
  rw [← hl]
  simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

/-- What a queued send that fits gives IP: the pseudo-header addresses `A` of
`addrR` and the destination, its Source Port `sp`, its length, `rfc/udp`'s
`SendFits`, and for its datagram an IP send `rfc/udp` allows that matches
`downRel` both for `.unit` and `.request`. -/
structure SendableOut (c : Cfg) (st : Udp.Host.State) (req : Udp.Host.SendRequest)
    (rep : Option Udp.Host.Address) (addrR : fictionet_core.addresses.Address) (m : Meta)
    (hdLen : Usize) (rq : Rd) (A : Udp.IpAddrs) (sp : U16) : Prop where
  /-- The pseudo-header addresses. -/
  same_ip : SameIp addrR m.remote A
  /-- The Source Port. -/
  src_port : sp.val = req.srcPort
  /-- The datagram's length. -/
  len : hdLen.val = 8 + req.data.length
  /-- `rfc/udp` finds that the send fits. -/
  fits : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req
  /-- The datagram's IP send. -/
  sends : ∀ outBytes : Udp.Bytes,
    outBytes = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum A
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) →
    ∃ o : Udp.Host.IpSend,
      Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep) ∧
      downRel (.request rq) (.send o) ∧
      (∀ raw : List U8, octs raw = outBytes → downRel (.unit rq raw) (.send o))

/-- The send goes from the address its entry resolves to: not an
initialization send, and not under the bootstrap permission. -/
structure ResolvedSend (c : Cfg) (m : Meta) (addrR : fictionet_core.addresses.Address)
    (initializing : Bool) : Prop where
  /-- Not an initialization send. -/
  not_init : initializing = false
  /-- Not from the unspecified address under the bootstrap permission. -/
  not_boot : (unspecOf m.entry && acquiringOf c.boot) = false
  /-- The entry's source resolves to `addrR`. -/
  resolved : resolved m.local c.s4 c.s6 = ok addrR

/-- The send goes from the entry's own address, the unspecified one, as an
initialization send, the send facts granting the bootstrap permission. -/
structure InitSend (c : Cfg) (st : Udp.Host.State) (req : Udp.Host.SendRequest) (m : Meta)
    (addrR : fictionet_core.addresses.Address) (initializing : Bool) : Prop where
  /-- An initialization send. -/
  init : initializing = true
  /-- From the entry's own address. -/
  source : addrR = m.local
  /-- The entry carries the bootstrap mark. -/
  unspec : unspecOf m.entry = true
  /-- The send facts grant the permission. -/
  permitted : (sendFactsOf c st.ports st.bootstrap req).bootstrap = true

/-- A sendable entry, given any valid computed-checksum UDP encoding of its
datagram, satisfies `rfc/udp`'s `SendAllowed` under the configured send facts
(with its reported source) and matches `downRel` both for `.unit`
(`emit`) and `.request` (`unsent`). -/
theorem sendable_ipSend {c : Cfg} {st : Udp.Host.State} {z4 z6 : Usize} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {ended : Bool}
    {addrR : fictionet_core.addresses.Address} {hdLen : Usize} {initializing : Bool} {rq : Rd}
    (hz4 : z4 = c.z4) (hz6 : z6 = c.z6)
    (hcfg : CfgOk c)
    (hfam : fits_family m.remote m.len z4 z6 = ok true)
    (hadd : HEADER + m.len = ok hdLen)
    (hrq : send_of addrR m.remote m.entry hdLen initializing = ok rq)
    (hsend : SendOf c pay m ⟨req, rep, ended⟩) (hfit : m.offset.val + m.len.val ≤ pay.length)
    (hcase : ResolvedSend c m addrR initializing ∨ InitSend c st req m addrR initializing) :
    ∃ (A : Udp.IpAddrs) (sp : U16), SendableOut c st req rep addrR m hdLen rq A sp := by
  set effF := sendFactsOf c st.ports st.bootstrap req with heffF
  obtain ⟨A, hsr⟩ := sendOf_source hcfg effF rfl hsend
  have hA := hsr.same_ip
  obtain ⟨ob, hob⟩ := hsend.outbound
  have hent := hob.entry
  have hsp := hob.src_port
  have htos := hob.tos
  have hhl := hob.ttl
  have hdf := hob.df
  have hdest := hsend.destination
  have hdp := hsend.dst_port
  have hdata := hsend.data
  obtain ⟨hopt, hrl⟩ := hsend.no_options
  have hssrc := hsend.source
  obtain ⟨haddr_eq, hsrcOk, hinit_val⟩ : addrR = m.local ∧
      Udp.Host.SourceOk effF (toAddress m.local) req.destination ∧
      Udp.Host.InitializationSend effF (toAddress m.local) req.destination = initializing := by
    rcases hcase with hrs | his
    · obtain rfl := hrs.not_init
      have hU := hrs.not_boot
      have hres := hrs.resolved
      rcases hsr.verdict with hc | hb | hr
      · rw [hc.resolved, Result.ok.injEq] at hres; exact ⟨hres.symm, hc.source_ok, hc.not_init⟩
      · exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
          rw [hb.unspec, hb.acquiring]; rfl) (by rw [hU]; simp)
      · exact absurd (show (unspecOf m.entry && acquiringOf c.boot) = true by
          rw [hr.unspec, hr.acquiring]; rfl) (by rw [hU]; simp)
    · obtain rfl := his.init
      have hadr := his.source
      have hun := his.unspec
      have hbt := his.permitted
      rcases hsr.verdict with hc | hb | hr
      · have hun' := hc.specified
        rw [hun] at hun'; cases hun'
      · exact ⟨hadr, hb.source_ok, hb.init⟩
      · have hbf := hr.not_permitted
        rw [hbt] at hbf; cases hbf
  subst haddr_eq
  have hdatalen : req.data.length = m.len.val := by
    rw [← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hsmall : m.len.val + 8 ≤ Udp.maxLength := by
    obtain ⟨b2, hb2, hb2v⟩ := fits_family_ok m.remote m.len z4 z6
    rw [hfam, Result.ok.injEq] at hb2; exact hb2v hb2.symm
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdLen_val : hdLen.val = 8 + m.len.val := by
    obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
      simp only [Udp.maxLength] at hsmall; simp only [HEADER]; scalar_tac))
    rw [hadd, Result.ok.injEq] at hi'; subst hi'; rw [hiv', hHv]
  have hdLe : hdLen.val ≤ 65535 := by simp only [Udp.maxLength] at hsmall; omega
  obtain ⟨l, hl_ok⟩ : ∃ l, fictionet_interface_datagrams.length hdLen = ok l := by
    unfold fictionet_interface_datagrams.length; simp only [lift, bind_ok]; split <;> exact ⟨_, rfl⟩
  have hl_val : l.val = hdLen.val := datagrams_length_val hdLe hl_ok
  rw [hent] at hrq; simp [send_of, hl_ok] at hrq; subst hrq
  have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hdest]; cases m.remote <;> rfl
  have hsfits : Udp.Host.SendFits effF req := by
    have hmms : effF.mmsS = (match m.remote with | .V4 _ => z4.val | .V6 _ => z6.val) := by
      rw [heffF]
      show (if req.destination.isV4 then c.z4.val else c.z6.val) = _
      rw [hfam_dst]
      cases m.remote <;> simp [hz4, hz6]
    have hfrag : effF.localFragmentation = false := by
      rw [heffF]; rfl
    have hroute : effF.route = [] := by
      rw [heffF]; rfl
    revert hfam_dst hmms hfam
    cases m.remote with
    | V4 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V4 a) m.len z4 z6
        effF req hfam_dst hdatalen hopt hroute (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) hfrag hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
    | V6 a =>
      intro hfam hfam_dst hmms
      obtain ⟨b3, hb3, hb3v⟩ := UdpLayerSend.fits_family_rfc (.V6 a) m.len z4 z6
        effF req hfam_dst hdatalen hopt hroute (by rw [← hsp]; scalar_tac)
        (by rw [← hdp]; scalar_tac) hfrag hmms
      rw [hfam, Result.ok.injEq] at hb3
      exact hb3v.1 hb3.symm
  have hipA : Udp.Host.ipAddrs (toAddress m.local) req.destination = some A := by
    rw [← hdest]
    match m.local, m.remote, A, hA with
    | .V4 _, .V4 _, .v4 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
    | .V6 _, .V6 _, .v6 _ _ _ _, ⟨h1, h2⟩ => subst h1 h2; rfl
  have hhl_map : req.ttl.map UInt8.toNat = ob.ttl.map (·.val) := by
    rw [← hhl]; cases ob.ttl <;> rfl
  refine ⟨A, ob.srcPort, { same_ip := hA, src_port := hsp, len := by omega, fits := hsfits, sends := fun outBytes hout => ?_ }⟩
  set o : Udp.Host.IpSend :=
    { ipv6 := !req.destination.isV4
      source := (toAddress m.local).octets
      destination := req.destination.octets
      protocol := Udp.protocolNumber.toNat
      tos := Udp.Host.sendTos req.tos
      hopLimit := req.ttl.map UInt8.toNat
      dfMode := req.dfMode
      initializing := Udp.Host.InitializationSend effF (toAddress m.local) req.destination
      options := []
      payload := outBytes } with hodef
  have hout_len : outBytes.length = hdLen.val := by
    rw [hout, Udp.layout_eq, List.length_append, Udp.length_headerBytes]
    simp only [Udp.headerLen]; omega
  have hchkAddrs : (Udp.Host.sendCtx effF req A).checksumAddrs = A := by
    rw [heffF]
    cases A <;> rfl
  have hproto : Udp.protocolNumber.toNat = PROTOCOL.val := by simp only [PROTOCOL]; rfl
  have hipv6 : (!req.destination.isV4) = (match m.remote with | .V4 _ => false | .V6 _ => true) := by
    rw [hfam_dst]; cases m.remote <;> rfl
  have hssrc' : Udp.Host.sendSource effF req = some (toAddress m.local) := by
    rw [heffF]; exact hssrc
  have hmode : req.dfMode = Udp.Host.udpDfMode ob.df := hdf.symm
  refine ⟨o, ?_, ?_, ?_⟩
  · rw [hodef, hout]; exact sendOf_allowed st.ports st.bootstrap hsend hA hsrcOk hsfits
  · exact {
      ipv6 := hipv6, source := toAddress_octets' m.local,
      destination := (by simp only [o]; rw [← hdest, toAddress_octets']), protocol := hproto,
      tos := htos.symm, hop_limit := hhl_map, df_mode := hmode, initializing := hinit_val,
      receiver_limit := rfl, options := rfl, length := (by show l.val = outBytes.length; omega) }
  · intro raw hraw
    exact {
      ipv6 := hipv6, source := toAddress_octets' m.local,
      destination := (by simp only [o]; rw [← hdest, toAddress_octets']), protocol := hproto,
      tos := htos.symm, hop_limit := hhl_map, df_mode := hmode, initializing := hinit_val,
      receiver_limit := rfl, options := rfl, payload := hraw.symm,
      length := (by show l.val = raw.length; rw [← octs_length, hraw]; omega) }

/-- Every entry satisfying `SendOf` that fits is allowed by `rfc/udp` an IP
send, or, from 0.0.0.0 once its port's binding no longer holds the bootstrap
permission, a `SourceNotLocal` refusal. -/
theorem sendOf_sendAllowed {c : Cfg} (hcfg : CfgOk c) {st : Udp.Host.State} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {ended : Bool}
    (hsend : SendOf c pay m ⟨req, rep, ended⟩)
    (hsfits : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req) :
    (∃ o : Udp.Host.IpSend,
      Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep)) ∨
    Udp.Host.RefusalAllowed (sendFactsOf c st.ports st.bootstrap req) req .sourceNotLocal := by
  obtain ⟨A, hsr⟩ := sendOf_source hcfg (sendFactsOf c st.ports st.bootstrap req) rfl hsend
  have hA := hsr.same_ip
  rcases hsr.verdict with hc | hb | hr
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend hA hc.source_ok hsfits⟩
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend hA hb.source_ok hsfits⟩
  · exact Or.inr hr.refusal

end UdpLayerSim
