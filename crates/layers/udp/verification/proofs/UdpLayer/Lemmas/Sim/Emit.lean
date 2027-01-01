import UdpLayer.Effect.SendOf
import UdpLayer.Lemmas.Sim.NextSend
import UdpLayer.Lemmas.Sim.Rel
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Record.Build.IpSend
import UdpLayer.Effect.Header
import DatagramsInterface.Effect.Length
import UdpLayer.Effect.Protocol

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
  obtain ⟨l', hl', hv⟩ := DatagramsEffect.length_val len
  rw [hl, Result.ok.injEq] at hl'
  subst hl'
  omega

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
  /-- The length of the datagram and its IP options. -/
  len : hdLen.val = 8 + ((Udp.Host.optionOctets req).length + req.data.length)
  /-- It fits UDP's Length field. -/
  fits_length : hdLen.val ≤ Udp.maxLength
  /-- `rfc/udp` finds that the send fits. -/
  fits : Udp.Host.SendFits (sendFactsOf c st.ports st.bootstrap req) req
  /-- The datagram's IP send. -/
  sends : ∀ outBytes : Udp.Bytes,
    outBytes = Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩
      (Udp.transmittedChecksum (Udp.computedChecksum (Udp.sourceRouted A (Udp.Host.optionOctets req))
        (Udp.layout ⟨req.srcPort, req.dstPort, req.data⟩ 0))) →
    ∃ o : Udp.Host.IpSend,
      Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep) ∧
      downRel (.request rq) (.send o) ∧
      (∀ raw : List U8, octs raw = Udp.Host.optionOctets req ++ outBytes → downRel (.unit rq raw) (.send o))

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
theorem sendable_ipSend {c : Cfg} {st : Udp.Host.State} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool}
    {addrR : fictionet_core.addresses.Address} {hdLen : Usize} {initializing : Bool} {rq : Rd}
    (hOk : CfgOk c) (hadd : HEADER + m.len = ok hdLen)
    (hrq : send_of addrR m.remote m.entry hdLen initializing = ok rq)
    (hsend : SendOf c pay m ⟨req, rep, slot, ended⟩) (fixed : FixedSend c m ⟨req, rep, slot, ended⟩) (hfit : m.offset.val + m.len.val ≤ pay.length)
    (hcase : ResolvedSend c m addrR initializing ∨ InitSend c st req m addrR initializing) :
    ∃ (A : Udp.IpAddrs) (sp : U16), SendableOut c st req rep addrR m hdLen rq A sp := by
  set effF := sendFactsOf c st.ports st.bootstrap req with heffF
  obtain ⟨A, hsr⟩ := sendOf_source effF hOk rfl hsend fixed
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
  have hopt := fun _ : req.destination.isV4 = true => hsend.options_fit
  have counted := hob.options
  have hssrc := fixed.source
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
  have hdatalen : (Udp.Host.optionOctets req).length + req.data.length = m.len.val := by
    rw [← List.length_append, ← hdata, octs_length, octetsOf, List.length_take, List.length_drop]; omega
  have hsmall := hsend.fits.small
  have hHv : HEADER.val = 8 := UdpLayerSend.header_val
  have hdLen_val : hdLen.val = 8 + m.len.val := by
    obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
      simp only [Udp.maxLength] at hsmall; rw [UdpLayerSend.header_val]; scalar_tac))
    rw [hadd, Result.ok.injEq] at hi'; subst hi'; rw [hiv', hHv]
  have hdLe : hdLen.val ≤ 65535 := by simp only [Udp.maxLength] at hsmall; omega
  obtain ⟨l, hl_min, sends⟩ := UdpEffect.send_of_outbound hdLen
  have hl_val : l.val = hdLen.val := by omega
  rw [hent, sends, Result.ok.injEq] at hrq; subst hrq
  clear sends hl_min
  have hfam_dst : req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← hdest]; cases m.remote <;> rfl
  have hsfits : Udp.Host.SendFits effF req := hsend.sendFits _ _
  have hipA : Udp.Host.ipAddrs (toAddress m.local) req.destination = some A := hdest ▸ hA.ipAddrs
  have hhl_map : req.ttl.map UInt8.toNat = ob.ttl.map (·.val) := by
    rw [← hhl]; cases ob.ttl <;> rfl
  refine ⟨A, ob.srcPort, { same_ip := hA, src_port := hsp, len := by omega, fits_length := by omega, fits := hsfits, sends := fun outBytes hout => ?_ }⟩
  set o : Udp.Host.IpSend :=
    { ipv6 := !req.destination.isV4
      source := (toAddress m.local).octets
      destination := req.destination.octets
      protocol := Udp.protocolNumber.toNat
      tos := Udp.Host.sendTos req.tos
      hopLimit := req.ttl.map UInt8.toNat
      dfMode := req.dfMode
      initializing := Udp.Host.InitializationSend effF (toAddress m.local) req.destination
      options := Udp.Host.optionOctets req
      payload := outBytes } with hodef
  have hout_len : (Udp.Host.optionOctets req).length + outBytes.length = hdLen.val := by
    rw [hout, Udp.layout_eq, List.length_append, Udp.length_headerBytes]
    simp only [Udp.headerLen]; omega
  have hproto : Udp.protocolNumber.toNat = PROTOCOL.val := UdpLayerSend.protocol_val.symm
  have hipv6 : (!req.destination.isV4) = (match m.remote with | .V4 _ => false | .V6 _ => true) := by
    rw [hfam_dst]; cases m.remote <;> rfl
  have hssrc' : Udp.Host.sendSource effF req = some (toAddress m.local) := by
    rw [heffF]; exact hssrc
  have hmode : req.dfMode = Udp.Host.udpDfMode ob.df := hdf.symm
  refine ⟨o, ?_, ?_, ?_⟩
  · rw [hodef, hout]; exact sendOf_allowed st.ports st.bootstrap hsend fixed hA hsrcOk
  · exact {
      ipv6 := hipv6, source := toAddress_octets' m.local,
      destination := (by simp only [o]; rw [← hdest, toAddress_octets']), protocol := hproto,
      tos := htos.symm, hop_limit := hhl_map, df_mode := hmode, initializing := hinit_val,
      receiver_limit := rfl, options := counted.symm,
      length := (by show l.val = (Udp.Host.optionOctets req).length + outBytes.length; omega) }
  · intro raw hraw
    exact {
      ipv6 := hipv6, source := toAddress_octets' m.local,
      destination := (by simp only [o]; rw [← hdest, toAddress_octets']), protocol := hproto,
      tos := htos.symm, hop_limit := hhl_map, df_mode := hmode, initializing := hinit_val,
      receiver_limit := rfl
      options := by rw [List.map_take, hraw]; exact (List.take_left' counted.symm).symm
      payload := by rw [List.map_drop, hraw]; exact (List.drop_left' counted.symm).symm
      length := (by show l.val = raw.length; rw [← octs_length, hraw, List.length_append]; omega) }

/-- Every entry satisfying `SendOf` is allowed by `rfc/udp` an IP
send, or, from 0.0.0.0 once its port's binding no longer holds the bootstrap
permission, a `SourceNotLocal` refusal. -/
theorem sendOf_sendAllowed {c : Cfg} {st : Udp.Host.State} {pay : List U8} {m : Meta}
    {req : Udp.Host.SendRequest} {rep : Option Udp.Host.Address} {slot : Nat} {ended : Bool}
    (hOk : CfgOk c) (hsend : SendOf c pay m ⟨req, rep, slot, ended⟩) (fixed : FixedSend c m ⟨req, rep, slot, ended⟩) :
    (∃ o : Udp.Host.IpSend,
      Udp.Host.SendAllowed (sendFactsOf c st.ports st.bootstrap req) req (.sent o rep)) ∨
    Udp.Host.RefusalAllowed (sendFactsOf c st.ports st.bootstrap req) req .sourceNotLocal := by
  obtain ⟨A, hsr⟩ := sendOf_source (sendFactsOf c st.ports st.bootstrap req) hOk rfl hsend fixed
  have hA := hsr.same_ip
  rcases hsr.verdict with hc | hb | hr
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend fixed hA hc.source_ok⟩
  · exact Or.inl ⟨_, sendOf_allowed st.ports st.bootstrap hsend fixed hA hb.source_ok⟩
  · exact Or.inr hr.refusal

/-- **The send behind a prepared datagram**: the one its socket sends next,
whose permission has not ended, and what it gives IP. -/
theorem Ready.sends {X M P R AD : Type} {mem : memory.Memory X M P R AD} {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} {g : Nat → List Udp.Host.Taken} {hd : fictionet_core.layer.Header Rd}
    (ready : Ready mem s n hd) (sim : Sim mem c s q ups n) (view : RowsWithSends mem c s q ups n g) :
    ∃ sock es met pay m req rep slot source initializing A port,
      NextSend mem c s.rows n g s.chosen sock es met pay m ⟨req, rep, slot, false⟩ ∧
      GoesFrom mem s n m source initializing ∧ HEADER + m.len = ok hd.len ∧
      SendableOut c q.host req rep source m hd.len hd.requested A port := by
  obtain ⟨_, at_, sock, es, met, pay, m, source, initializing, rfl, within, read, queue, place, _, total, asked, _,
    goes⟩ := ready
  obtain ⟨⟨req, rep, slot, ended⟩, next⟩ := next_send_at within read queue place view
  have send := next.send
  obtain rfl : ended = false := by
    rcases goes with ⟨_, own, _⟩ | ⟨_, _, boot, _⟩
    · exact send.not_ended (own c.boot sim.boot.mode)
    · exact send.not_ended_of_boot boot
  have inside : m.offset.val + m.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds queue.layout (UdpQueue.run m) (List.mem_map_of_mem (List.mem_of_getElem? place))
  obtain ⟨A, port, out⟩ := sendable_ipSend (st := q.host) sim.config.cfg_ok total asked send
    next.fixed inside (by
      rcases goes with ⟨own, not_boot, from_⟩ | ⟨init, from_, boot, acquiring, held⟩
      · exact .inl ⟨own, not_boot c.boot sim.boot.mode, by rw [← sim.config.source4, ← sim.config.source6]; exact from_⟩
      · exact .inr ⟨init, from_, unspecOf_of_bootOf_eq boot, bootstrap_of_bootsNow sim acquiring held send _⟩)
  exact ⟨sock, es, met, pay, m, req, rep, _, source, initializing, A, port, next, goes, total, out⟩

end UdpLayerSim
