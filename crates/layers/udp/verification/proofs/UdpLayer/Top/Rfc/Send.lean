import UdpLayer.Effect.SendOf
import UdpLayer.Effect.Emit
import UdpLayer.Lemmas.Rfc.Notation
import UdpLayer.Top.LengthAllowed
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.First
import UdpLayer.Record.Build.IpSend
import UdpLayer.Effect.Header
import UdpLayer.Effect.Protocol
import DatagramsInterface.Effect.Length

/-! # The UDP layer's send against `rfc/udp`

The send theorem of `crates/layers/udp` (`fictionet-layer-udp`), stated as the
translated Rust (`FictionetLayerUdp`) meeting `rfc/udp` (`UdpProtoSpec`,
`UdpHostSpec`) directly, through the scoped notations of
`Lemmas/Rfc/Notation.lean` and `Lemmas/Rfc/Prepare.lean`, which leave no
constant behind. It passes the RFC acceptance test
(`LayerUdpAcceptance.lean`). The layer is generic in its storage, as for
`take_rfc` (`Top/Rfc/Take.lean`).

* `send_rfc` (send). `prepare` drops, from the fronts of the send queues
  it reaches, exactly the datagrams it may not send, each one whose source
  `source_ok` refuses; then it
  gives none exactly when every send queue is empty, or the first datagram
  of the next socket with one (round robin from `turn`). Its SEND asks IP for
  protocol 17 with the TOS and TTL the entry carries, to the entry's
  `remote`, from the interface's address of that
  family (not zero, not a group address, so `SourceOk`, RFC 1122 4.1.3.6,
  holds for a host that has it), and its length is that of the datagram
  `rfc/udp`'s `layout` makes of the queued data, the entry's Source Port and
  its destination port, which
  fits (`SendFits`; RFC 768, RFC 791 3.1, RFC 8200 3), behind the IP options queued with it, whose count it gives
  IP ("UDP MUST pass these options to the IP layer", RFC 1122 4.1.3.2). `emit` on an output of that length writes
  exactly the options and that datagram, with the Checksum field `transmittedChecksum (computedChecksum A ...)` over
  the addresses `A` it gave IP, the last of a source route in place of the destination: never zero, never omitted,
  and an allowed encoding (`Udp.Encodes`).

What the statement assumes, beyond the storage reading back: each queued
datagram to send lies inside its queue's octets, its options among them, is no
longer than the Length fields can say, and is a send (`Entry::Outbound`,
`txInv`). UDP's calls keep that from `Udp::new` on (`udp_meets_rfc_refits`).

This theorem doesn't limit what UDP hands IP to the size IP takes, only to what
the Length field can say: UDP doesn't know the other size. RFC 1122 3.3.3 is
said and proved of the whole stack (`StackAccept.RecordsHold.udpSizes`): a
datagram goes in one packet that its destination takes, unless the host
fragments and the socket lets it (`InOnePiece`), and the socket of one that is
too long is told (`EachTold`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The host's addresses as `send_rfc_core` assumes them: the IPv4 and IPv6
lists `addrs4` and `addrs6`, none of them a group address (and, with no IPv4 source
configured, only the unspecified one), and every queued front datagram from
a source it may use. -/
structure SendAddrs (b : Bootstrap) (lay : Udp X M P R AD) (n : Usize) (addrs4 : Slice U32)
    (addrs6 : Slice U128) : Prop where
  /-- The host's IPv4 addresses are `addrs4`. -/
  ipv4 : mem.AddressListInst.ipv4 lay.addresses = ok addrs4
  /-- The host's IPv6 addresses are `addrs6`. -/
  ipv6 : mem.AddressListInst.ipv6 lay.addresses = ok addrs6
  /-- No IPv4 address is a group address. -/
  v4 : (∀ x ∈ addrs4.val, group4 x = ok false ∧ (lay.source4 = 0#u32 → x = 0#u32))
  /-- No IPv6 address is a group address. -/
  v6 : (∀ x ∈ addrs6.val, group6 x = ok false)
  /-- Every queued front datagram is from a source it may use. -/
  sources : ∀ i s met m, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row lay.rows i = ok (some s) → s.tx.len ≠ 0#usize →
    mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
    (unspecOf m.entry && acquiringOf b) = true ∨
    source_ok m.local m.remote lay.source4 lay.source6 = ok true ∨
      (match (generalizing := false) m.local, m.remote with
        | .V4 u, .V4 _ =>
            core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ addrs4.val
        | .V6 u, .V6 _ =>
            core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ addrs6.val
        | _, _ => False)

/-- The front datagram `m` of the send queue of the socket `s` at row `i`
(below `n`) after `prepare`, which it may not send. -/
structure SendDrop (b : Bootstrap) (n : Usize) (lay lay1 : Udp X M P R AD) (i : Usize)
    (s : Socket M P) (met : Slice Meta) (m : Meta) : Prop where
  /-- The row is below the count. -/
  below : i.val < n.val
  /-- It holds the socket. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row lay1.rows i = ok (some s)
  /-- Its send queue is not empty. -/
  nonempty : s.tx.len ≠ 0#usize
  /-- Its entries. -/
  metas : mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met
  /-- Its front entry is `m`. -/
  front : met.val[s.tx.start.val]? = some m
  /-- Why `m` may not go. -/
  refused : ((unspecOf m.entry && acquiringOf b) = false ∧
      source_ok m.local m.remote lay.source4 lay.source6 = ok false ∨
    (unspecOf m.entry && acquiringOf b) = true ∧
      (bootOf m.entry = false ∨ ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst lay.rows n m))

/-- The datagram `h` `prepare` gives: the front entry `m` (Source Port `sp`,
source check `sc`, `tos`, hop limit `hl`, `df`) of the send queue of the
socket `s` at row `i` (below `n`), its source, that it fits, its length, and
what `emit` writes for it. -/
structure SendGiven (b : Bootstrap) (n : Usize) (lay lay1 : Udp X M P R AD) (now : U64)
    (h : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) (i : Usize)
    (s : Socket M P) (met : Slice Meta) (pay : Slice U8) (m : Meta) (sp : U16) (sc : SourceCheck)
    (tos : U8) (hl : Option U8) (df : fictionet_interface_datagrams.DfMode)
    (opts : fictionet_interface_datagrams.Leading) : Prop where
  /-- The row is below the count. -/
  below : i.val < n.val
  /-- It holds the socket. -/
  row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row lay1.rows i = ok (some s)
  /-- Its send queue is not empty. -/
  nonempty : s.tx.len ≠ 0#usize
  /-- Its entries. -/
  metas : mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met
  /-- Its octets. -/
  payload : mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.tx.payload = ok pay
  /-- Its front entry is `m`. -/
  front : met.val[s.tx.start.val]? = some m
  /-- The entry `m` carries. -/
  entry : m.entry = .Outbound sp sc tos hl df opts
  /-- The type of service asked for. -/
  tos : h.requested.tos = tos
  /-- The hop limit asked for. -/
  hop_limit : h.requested.hop_limit = hl
  /-- The explicit fragment policy given to IP. -/
  df_mode : h.requested.df_mode = df
  /-- The IP options that stand before the datagram, passed to IP (RFC 1122 4.1.3.2). -/
  options : h.requested.options = opts
  /-- The destination. -/
  destination : h.requested.destination = m.remote
  /-- Its source: the one `resolved` gives, or 0.0.0.0 under the bootstrap permission. -/
  source : ((resolved m.local lay.source4 lay.source6 = ok h.requested.source ∧
     (match (generalizing := false) h.requested.source with
       | .V4 u => (core.num.U32.from_be_bytes u = lay.source4 ∧ lay.source4 ≠ 0#u32) ∨
           ∃ v4, mem.AddressListInst.ipv4 lay.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
             core.num.U32.from_be_bytes u ∈ v4.val
       | .V6 u => (core.num.U128.from_be_bytes u = lay.source6 ∧ lay.source6 ≠ 0#u128) ∨
           ∃ v6, mem.AddressListInst.ipv6 lay.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
             core.num.U128.from_be_bytes u ∈ v6.val) ∧
     h.requested.initializing = false ∧
     (∀ f : Udp.Host.SendFacts, (hostAddr h.requested.source) ∈ f.hostAddresses →
       Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))) ∨
    (h.requested.source = m.local ∧ h.requested.initializing = true ∧
     sc = .Unspecified ∧ b = .Acquiring ∧ AcqRow mem.fictionet_corelayerRowsSelf_RowsSocketInst lay.rows n sp ∧
     (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
       Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))))
  /-- `rfc/udp` finds that it fits. -/
  fits : (∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
    req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) →
    (Udp.Host.optionOctets req).length + req.data.length = m.len.val →
    (req.destination.isV4 = true → req.options.length ≤ 40) → req.srcPort < 65536 →
    req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
    f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0 →
    Udp.Host.SendFits f req)
  /-- Its length. -/
  length : h.len.val = opts.len.val + (Udp.layout ⟨sp.val, m.port.val,
              octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0).length
  /-- What `emit` writes for it. -/
  emits : ∃ AD : Udp.IpAddrs, ipOf h.requested.source h.requested.destination AD ∧
    ∀ out : Slice U8, out.length = h.len.val →
      ∃ self2 out',
        Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit { mem with BOOTSTRAP := ok b } lay1 now out = ok (self2, out') ∧
        octs out'.val = octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) ++
            Udp.layout ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
              (Udp.transmittedChecksum (Udp.computedChecksum
                (Udp.sourceRouted AD (octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val)))
                (Udp.layout ⟨sp.val, m.port.val,
                  octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0))) ∧
          Udp.Encodes { addrs := AD, options := octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) }
            ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
            (octs (out'.val.drop opts.len.val))

/-- What `send_rfc_core` says `prepare` gives: the call, the rows untouched,
and none (every send queue empty, or a `SendDrop` front datagram) or a
`SendGiven` datagram. -/
structure SendCoreOut (b : Bootstrap) (lay : Udp X M P R AD) (now : U64) (n : Usize)
    (o : Option (fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)))
    (lay1 : Udp X M P R AD) : Prop where
  /-- The call. -/
  call : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare { mem with BOOTSTRAP := ok b } lay now = ok (o, lay1)
  /-- The rows are untouched. -/
  rows : lay1.rows = lay.rows
  /-- None, or the datagram given. -/
  result : match o with
    | none =>
        (∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row lay1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
        ∃ i s met m, SendDrop mem b n lay lay1 i s met m
    | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
        ∃ i s met pay m sp sc tos hl df opts, SendGiven mem b n lay lay1 now h i s met pay m sp sc tos hl df opts

theorem send_rfc_core
    (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (now : U64) (n : Usize)
    (hM : lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : rowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hq : ∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) →
      s.waiting = 0#usize ∧ txInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx)
    (haddrs : ∃ v4 v6, SendAddrs mem b self n v4 v6) :
    ∃ o self1, SendCoreOut mem b self now n o self1 := by
  -- The notations' matches are elaborated in this file: their lemmas, restated here.
  have hostAddr_eq : ∀ x : fictionet_core.addresses.Address, (hostAddr x) = toAddress x :=
    hostAddr_eq
  have ipOf_eq : ∀ s d AD, (ipOf s d AD) = SameIp s d AD := ipOf_eq
  have hlaw : RowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst := RowsLaw.of_chain _ hRows
  obtain ⟨o, self1, hpo⟩ := prepare_spec mem b (Lawful.of_chain hM) (Lawful.of_chain hP) hlaw n self hmode now hn hse hdef
      (fun i s hi hs => hq i s hi hs)
  have hprep := hpo.call
  have hrows1 := hpo.rows
  have ht1 := hpo.turn
  have hs4 := hpo.source4
  have hs6 := hpo.source6
  have hse1 := hpo.send_error
  have hsea1 := hpo.send_error_at
  have had1 := hpo.addresses
  have hboot1 := hpo.bootstrap
  have hm := hpo.result
  refine ⟨o, self1, { call := hprep, rows := hrows1, result := ?_ }⟩
  rcases o with _ | h
  · rcases hm with hall | ⟨⟨at', s, met, m⟩, hun⟩
    · exact Or.inl hall
    try dsimp only at hun
    have hatn := hun.below
    have hs := hun.row
    have hne := hun.nonempty
    have hmet := hun.metas
    have hmm := hun.front
    refine Or.inr ⟨at', s, met, m, { below := hatn, row := hs, nonempty := hne, metas := hmet, front := hmm, refused := ?_ }⟩
    refine hun.refused.imp (fun ⟨hu, huns⟩ => ⟨hu, ?_⟩) id
    obtain ⟨_, judged, iff_⟩ := sendable_spec ({ mem with BOOTSTRAP := ok b }) self m
    obtain rfl := Library.ok_inj (huns.symm.trans judged)
    obtain ⟨c, hc⟩ := source_ok_ok m.local m.remote self.source4 self.source6
    cases c with
    | false => exact hc
    | true => exact absurd (iff_.2 (.inr hc)) Bool.false_ne_true
  · obtain ⟨⟨at', s, met, m⟩, i, rq, hch'⟩ := hm
    try dsimp only at hch'
    have hch := hch'.chosen
    have hatn := hch'.below
    have hs := hch'.row
    have hne := hch'.nonempty
    have hmet := hch'.metas
    have hmm := hch'.front
    have hi := hch'.length
    have hh := hch'.request
    have hcase := hch'.source
    subst hh
    obtain ⟨pay, -, hpay, -, -⟩ := hP s.tx.payload
    have hne' : s.tx.len.val ≠ 0 := fun e => hne (UScalar.eq_of_val_eq (by simpa using e))
    have hs0 : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows at' = ok (some s) := by rwa [hrows1] at hs
    obtain ⟨noneWaits, hti⟩ := hq at' s hatn hs0
    obtain ⟨-, hst, hk⟩ := hti met pay hmet hpay
    have hst' := hst hne'
    have hmeq : m = met.val[s.tx.start.val]'hst' := by
      rw [List.getElem?_eq_getElem hst', Option.some.injEq] at hmm; exact hmm.symm
    obtain ⟨hfit, hallowed, sp, sc, tos, hl, df, opts, hent, short⟩ := hk 0 (by omega) m
      (by rw [Nat.add_zero, Nat.mod_eq_of_lt hst']; exact hmm)
    obtain ⟨v4, v6, hsa⟩ := haddrs
    set ad : UdpEffect.AddressLists := { v4 := v4, v6 := v6, any_ip := false } with haddef
    have hv4 := hsa.ipv4
    have hv6 := hsa.ipv6
    have hg4 := hsa.v4
    have hg6 := hsa.v6
    have hsrcs := hsa.sources
    obtain ⟨l, -, sends⟩ := UdpEffect.send_of_outbound i
    have hallowed : LengthAllowed m.remote m.len := hallowed
    have counted : (UdpQueue.optionsOf m).val = opts.len.val := by
      simp only [UdpQueue.optionsOf, hent, U8.cast_Usize_val_eq]
    have few : (UdpQueue.optionsOf m).val ≤ m.len.val := counted.trans_le short
    have hsmall := hallowed.small
    have hHv : HEADER.val = 8 := UdpLayerSend.header_val
    have ihv : i.val = 8 + m.len.val := by
      obtain ⟨i', hi', hiv'⟩ := ok_of_spec (Usize.add_spec (x := HEADER) (y := m.len) (by
        simp only [Udp.maxLength] at hsmall; rw [UdpLayerSend.header_val]; scalar_tac))
      rw [hi, Result.ok.injEq] at hi'
      subst hi'
      rw [hiv', hHv]
    have hdatalen : ((pay.val.drop m.offset.val).take m.len.val).length = m.len.val := by
      simp only [List.length_take, List.length_drop]
      have : m.offset.val + m.len.val ≤ pay.val.length := hfit
      omega
    have hfront := at_zero_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx met hmet hne hst'
    rw [← hmeq, ← noneWaits] at hfront
    -- The source IP is given, its facts, and the source `emit` writes.
    obtain ⟨src, init, hrq, hsrcIs, hemitLocal, ⟨AA, hA⟩, hgoal⟩ :
        ∃ src init, rq = (fictionet_interface_datagrams.IpSend.mk src m.remote PROTOCOL tos hl df
            opts l none init : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) ∧
          (src = m.local ∨ resolved m.local self.source4 self.source6 = ok src) ∧
          ((Udp.boots ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
                { self1 with chosen := core.num.Usize.MAX } m = ok false ∧
              resolved m.local self1.source4 self1.source6 = ok src) ∨
            (Udp.boots ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
                { self1 with chosen := core.num.Usize.MAX } m = ok true ∧ src = m.local)) ∧
          (∃ AD, SameIp src m.remote AD) ∧
          ((resolved m.local self.source4 self.source6 = ok src ∧
              (match (generalizing := false) src with
                | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
                    ∃ v4, mem.AddressListInst.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                      core.num.U32.from_be_bytes u ∈ v4.val
                | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
                    ∃ v6, mem.AddressListInst.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                      core.num.U128.from_be_bytes u ∈ v6.val) ∧
              init = false ∧
              (∀ f : Udp.Host.SendFacts, (hostAddr src) ∈ f.hostAddresses →
                Udp.Host.SourceOk f (hostAddr src) (hostAddr m.remote))) ∨
             (src = m.local ∧ init = true ∧ sc = .Unspecified ∧ b = .Acquiring ∧
              AcqRow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n sp ∧
              (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
                Udp.Host.SourceOk f (hostAddr src) (hostAddr m.remote)))) := by
      rcases hcase with ⟨hu, hsend, addrR, haddrR, hrq⟩ | ⟨hu, hbs, hrq⟩
      · rw [hent] at hrq
        rw [sends, Result.ok.injEq] at hrq
        have hus : unspecified_source ({ mem with BOOTSTRAP := ok b } :
            memory.Memory X M P R AD) m self1.bootstrap = ok false := by
          rw [unspecified_source_spec mem b m _ (hboot1 ▸ hmode), hu]
        rw [hs4, hs6] at haddrR
        have hsrc0 : source_ok m.local m.remote self.source4 self.source6 = ok true ∨
            OtherAddr ad m.local m.remote := by
          rcases hsrcs at' s met m hatn hs0 hne hmet hmm with h1 | h1 | h1
          · rw [hu] at h1; cases h1
          · exact Or.inl h1
          · refine Or.inr ((otherAddr_any_ip_off rfl _ _).2 ?_)
            revert h1
            cases m.local <;> cases m.remote <;> first | exact id | rintro ⟨h0, hm⟩
            · exact ⟨h0, Library.ok_inj ((UdpEffect.group4_eq _).symm.trans (hg4 _ hm).1), hm⟩
            · exact ⟨h0, Library.ok_inj ((UdpEffect.group6_eq _).symm.trans (hg6 _ hm)), hm⟩
        have hbo : Udp.boots ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
            { self1 with chosen := core.num.Usize.MAX } m = ok false :=
          UdpLayerSim.boots_false_of _ _ m hus
        refine ⟨addrR, false, hrq.symm, Or.inr haddrR,
          Or.inl ⟨hbo, by rw [hs4, hs6]; exact haddrR⟩, ?_⟩
        · rcases hsrc0 with hsok | hoth
          · obtain ⟨⟨AD, hA⟩, hnum, hgrp, hzero⟩ :=
              source_facts m.local m.remote self.source4 self.source6 hsok addrR haddrR
            refine ⟨⟨AD, hA⟩, Or.inl ⟨haddrR, ?_, rfl, fun f hmem => ?_⟩⟩
            · clear haddrR hA hgrp hzero
              cases addrR <;> exact Or.inl hnum
            · rw [hostAddr_eq] at hmem ⊢
              exact Or.inl ⟨hmem, hgrp, hzero⟩
          · have hof := other_facts m.local m.remote self.source4
              self.source6 ad hoth addrR haddrR
            obtain ⟨AD, hA⟩ := hof.same_ip
            have hmem := hof.held
            have hgrp := hof.not_group
            have hzero := hof.not_zero
            refine ⟨⟨AD, hA⟩, Or.inl ⟨haddrR, ?_, rfl, fun f hmem' => ?_⟩⟩
            · clear haddrR hA hgrp hzero
              cases addrR with
              | V4 u => exact Or.inr ⟨_, hv4, hmem.1, hmem.2.resolve_right (fun h => Bool.noConfusion h.1)⟩
              | V6 u => exact Or.inr ⟨_, hv6, hmem.1, hmem.2.resolve_right (fun h => Bool.noConfusion h.1)⟩
            · rw [hostAddr_eq] at hmem' ⊢
              exact Or.inl ⟨hmem', hgrp, hzero⟩
      · rw [hent] at hrq
        rw [sends, Result.ok.injEq] at hrq
        have hus : unspecified_source ({ mem with BOOTSTRAP := ok b } :
            memory.Memory X M P R AD) m self1.bootstrap = ok true := by
          rw [unspecified_source_spec mem b m _ (hboot1 ▸ hmode), unspecOf_of_bootOf hu]
        have hbso := bootSendOf_true hbs.1
        have hv4 := hbso.v4
        have hz := hbso.zero
        have hbc := hbso.broadcast
        obtain ⟨AA, hA⟩ := hbso.same_ip
        have hn1 : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count ({ self1 with chosen := core.num.Usize.MAX } : Udp X M P R AD).rows =
            ok n := by simp only; rw [hrows1]; exact hn
        have hrow1 : ∀ j, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row ({ self1 with chosen := core.num.Usize.MAX } :
            Udp X M P R AD).rows j = ok o := fun j => by
          obtain ⟨o, _, hrowAt⟩ := hlaw.agree self1.rows j
          have h := hrowAt.row
          exact ⟨o, h⟩
        obtain ⟨c, hc, hcv⟩ := boots_spec mem b
          { self1 with chosen := core.num.Usize.MAX } (by rw [hboot1, hmode]) m n hn1 hrow1
        have hbo : Udp.boots ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
            { self1 with chosen := core.num.Usize.MAX } m = ok true := by
          rw [hc, hcv.2 ⟨hu, hbs⟩]
        have hacq : AcqRow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n sp := by
          have h2 := hbs.2
          rw [hent] at h2
          rw [← hrows1]; exact h2
        have hmark : sc = .Unspecified ∧ b = .Acquiring := by
          rw [hent] at hu
          cases sc <;> cases b <;> simp [bootOf, acquiringOf] at hu ⊢
        refine ⟨m.local, true, hrq.symm, Or.inl rfl,
          Or.inr ⟨hbo, rfl⟩, ⟨AA, hA⟩,
          Or.inr ⟨rfl, rfl, hmark.1, hmark.2, hacq, fun f hf => Or.inr ?_⟩⟩
        · rw [hostAddr_eq, hostAddr_eq]
          simp [Udp.Host.InitializationSend, hf, hv4, hz, hbc]
    subst hrq
    refine ⟨UdpLayerSend.protocol_val,
      at', s, met, pay, m, sp, sc, tos, hl, df, opts,
      { below := hatn, row := hs, nonempty := hne, metas := hmet,
        payload := hpay, front := hmm, entry := hent, tos := rfl, hop_limit := rfl, df_mode := rfl,
        options := rfl, destination := rfl, source := hgoal, fits := ?_, length := ?_, emits := ⟨AA, ?_, ?_⟩ }⟩
    · intro f req h1 h2 h3 h4 h5 h6 hroute h7
      exact (lengthAllowed_iff (h1.trans (by cases m.remote <;> rfl)) h2 h3 hroute h4 h5 h7).1 hallowed
    · show i.val = _
      rw [Udp.layout_eq, List.length_append, Udp.length_headerBytes, octs_length, List.length_drop, hdatalen, ihv]
      simp only [Udp.headerLen]
      omega
    · rw [ipOf_eq]; exact hA
    · intro out hout
      obtain ⟨o', back, hrowAt⟩ := hlaw.agree self1.rows at'
      have hrow' := hrowAt.row
      have hrm := hrowAt.row_mut
      rw [hs, Result.ok.injEq] at hrow'
      subst hrow'
      have hout' : out.length = 8 + m.len.val := by rw [hout]; exact ihv
      obtain ⟨front, ho, hov⟩ := options_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx pay m hpay hfit few
      obtain ⟨d, hd, hdv⟩ := data_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx pay m hpay hfit few
      have hfl : front.length = (UdpQueue.optionsOf m).val := by
        rw [Slice.length, hov, List.length_take, hdatalen]; omega
      have hdl : front.length + d.length = m.len.val := by
        rw [hfl, Slice.length, hdv, List.length_drop, hdatalen]; omega
      obtain ⟨q', hq'⟩ := pop_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst s.tx met hmet hne hst'
      obtain ⟨t1, ht1, -⟩ := ok_of_spec (Usize.add_spec (x := at') (y := 1#usize) (by
        have := n.hBounds; scalar_tac))
      have hfb : ∀ bb, Udp.boots ({ mem with BOOTSTRAP := ok b } :
            memory.Memory X M P R AD) { self1 with chosen := core.num.Usize.MAX } m = ok bb →
          Udp.first_boots ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
            { self1 with chosen := core.num.Usize.MAX } at' = ok bb := by
        intro bb hbb
        have hfirst : Udp.first ({ mem with BOOTSTRAP := ok b } : memory.Memory X M P R AD)
            { self1 with chosen := core.num.Usize.MAX } at' = ok (some m) :=
          (UdpLayerSim.first_effect _ _ _ _).mpr (.socket hs hfront)
        exact UdpLayerSim.first_boots_of _ hfirst hbb
      obtain ⟨out2, hemit, hout_lay⟩ := UdpLayerSim.emit_spec { mem with BOOTSTRAP := ok b } (A := AA)
        { chosen := hch, slot := hrm, next := hfront, entry := ⟨_, _, _, _, _, hent⟩
          sourced := by
            rcases hemitLocal with ⟨normal, localAddress⟩ | ⟨bootstrap, localAddress⟩
            · exact ⟨false, hfb false normal, localAddress⟩
            · exact ⟨true, hfb true bootstrap, congrArg ok localAddress.symm⟩
          addresses := hA, options := ho, counted := hfl, octets := hd, sized := hdl, total := hi, length_eq := ihv
          fits := by omega, after := ht1
          dropped := by rw [noneWaits]; exact (UdpQueue.remove_oldest _ _ _ _ s.tx hne).trans hq' } now hout
      rw [hdv, hov, counted] at hout_lay
      refine ⟨_, out2, hemit, hout_lay, ?_⟩
      rw [List.map_drop (l := out2.val), hout_lay, List.drop_left' (by rw [octs_length, ← counted, ← hov]; exact hfl)]
      exact UdpClause.encodes_layout (by scalar_tac) (by scalar_tac) (by
        simp only [List.length_map, List.length_drop, hdatalen, Udp.maxLength] at hsmall ⊢; omega)

/-- The values `send_rfc`'s datagram arm names: the row `row`, its socket
`sock`, the entries `metas` and octets `octets` of its send queue, its front
entry `entry`, and what that entry carries. -/
structure SendWitness (M P : Type) where
  /-- The row. -/
  row : Usize
  /-- Its socket. -/
  sock : Socket M P
  /-- The send queue's entries. -/
  metas : Slice Meta
  /-- The send queue's octets. -/
  octets : Slice U8
  /-- The front entry. -/
  entry : Meta
  /-- Its Source Port. -/
  src_port : U16
  /-- Its source check. -/
  check : SourceCheck
  /-- Its type of service. -/
  tos : U8
  /-- Its hop limit. -/
  hop_limit : Option U8
  /-- Its IPv4 Don't Fragment policy. -/
  df_mode : fictionet_interface_datagrams.DfMode
  /-- How many octets of IP options its octets begin with. -/
  options : fictionet_interface_datagrams.Leading

/-- `send_rfc_core`'s datagram arm, its values gathered in a `SendWitness`. -/
theorem sendGiven_witness_iff (b : Bootstrap) (n : Usize) (self self1 : Udp X M P R AD) (now : U64)
    (h : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) :
    (∃ i s met pay m sp sc tos hl df opts, SendGiven mem b n self self1 now h i s met pay m sp sc tos hl df opts) ↔
      ∃ w : SendWitness M P, SendGiven mem b n self self1 now h w.row w.sock w.metas w.octets w.entry w.src_port w.check w.tos w.hop_limit w.df_mode w.options := by
  constructor
  · rintro ⟨i, s, met, pay, m, sp, sc, tos, hl, df, opts, hg⟩
    exact ⟨{
      row := i, sock := s, metas := met, octets := pay, entry := m, src_port := sp, check := sc,
      tos := tos, hop_limit := hl, df_mode := df, options := opts }, hg⟩
  · rintro ⟨w, hg⟩
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hg⟩

/-- `send_rfc`'s datagram arm, as its statement spells it out, is `SendGiven`
of a `SendWitness`. -/
theorem send_arm_iff (b : Bootstrap) (n : Usize) (self self1 : Udp X M P R AD) (now : U64)
    (h : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)) :
    (∃ i s met pay m sp sc tos hl df opts, i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows i = ok (some s) ∧
      s.tx.len ≠ 0#usize ∧ mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met ∧
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
      m.entry = .Outbound sp sc tos hl df opts ∧ h.requested.tos = tos ∧ h.requested.hop_limit = hl ∧
      h.requested.df_mode = df ∧ h.requested.options = opts ∧ h.requested.destination = m.remote ∧
      ((resolved m.local self.source4 self.source6 = ok h.requested.source ∧
        (match (generalizing := false) h.requested.source with
          | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
              ∃ v4, mem.AddressListInst.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                core.num.U32.from_be_bytes u ∈ v4.val
          | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
              ∃ v6, mem.AddressListInst.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                core.num.U128.from_be_bytes u ∈ v6.val) ∧
        h.requested.initializing = false ∧
        (∀ f : Udp.Host.SendFacts, (hostAddr h.requested.source) ∈ f.hostAddresses →
          Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))) ∨
       (h.requested.source = m.local ∧ h.requested.initializing = true ∧
        sc = .Unspecified ∧ b = .Acquiring ∧
        (∃ j s, j.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) ∧ s.port = sp ∧
          sp ≠ 0#u16 ∧ s.bootstrap = .Acquiring) ∧
        (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
          Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination)))) ∧
      (∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
        req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) →
        (Udp.Host.optionOctets req).length + req.data.length = m.len.val →
        (req.destination.isV4 = true → req.options.length ≤ 40) → req.srcPort < 65536 →
        req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
        f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0 →
        Udp.Host.SendFits f req) ∧
      h.len.val = opts.len.val + (Udp.layout ⟨sp.val, m.port.val,
              octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0).length ∧
      ∃ A : Udp.IpAddrs, ipOf h.requested.source h.requested.destination A ∧
      ∀ out : Slice U8, out.length = h.len.val →
        ∃ self2 out',
          Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit { mem with BOOTSTRAP := ok b } self1 now out = ok (self2, out') ∧
          octs out'.val = octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) ++
            Udp.layout ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
              (Udp.transmittedChecksum (Udp.computedChecksum
                (Udp.sourceRouted A (octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val)))
                (Udp.layout ⟨sp.val, m.port.val,
                  octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0))) ∧
          Udp.Encodes { addrs := A, options := octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) }
            ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
            (octs (out'.val.drop opts.len.val))) ↔
      ∃ w : SendWitness M P, SendGiven mem b n self self1 now h w.row w.sock w.metas w.octets w.entry w.src_port w.check w.tos w.hop_limit w.df_mode w.options := by
  constructor
  · rintro ⟨i, s, met, pay, m, sp, sc, tos, hl, df, opts, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h9', h10, h11,
      h12, h13, h14⟩
    refine ⟨{
      row := i, sock := s, metas := met, octets := pay, entry := m, src_port := sp, check := sc,
      tos := tos, hop_limit := hl, df_mode := df, options := opts },
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h9', h10, ?_, h12, h13, h14⟩⟩
    rcases h11 with hres | ⟨hs1, hs2, hs3, hs4, hacq, hs6⟩
    · exact Or.inl hres
    · exact Or.inr ⟨hs1, hs2, hs3, hs4, (acqAt_iff _).1 hacq, hs6⟩
  · rintro ⟨w, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h9', h10, h11, h12, h13, h14⟩⟩
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h9', h10, ?_, h12, h13,
      h14⟩
    rcases h11 with hres | ⟨hs1, hs2, hs3, hs4, hacq, hs6⟩
    · exact Or.inl hres
    · exact Or.inr ⟨hs1, hs2, hs3, hs4, (acqAt_iff _).2 hacq, hs6⟩

/-- `send_rfc_core`, stated over the translation and `rfc/udp` alone: a datagram
queued from 0.0.0.0 under the bootstrap permission named by its entry
(`SourceCheck::Unspecified`) and the memory's bound (`Bootstrap::Acquiring`),
and the socket holding the permission named by its rows. -/
theorem send_rfc (b : Bootstrap)
    (self : Udp X M P R AD) (hmode : self.bootstrap.mode = b) (now : U64) (n : Usize)
    (hM : lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst) (hRows : rowsLaw mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n) (hse : self.send_error = none)
    (hdef : self.deferred_at = core.num.U64.MAX)
    (hq : ∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) →
      s.waiting = 0#usize ∧ txInv mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst s.tx)
    (haddrs : ∃ v4 v6, mem.AddressListInst.ipv4 self.addresses = ok v4 ∧
      mem.AddressListInst.ipv6 self.addresses = ok v6 ∧
      (∀ x ∈ v4.val, group4 x = ok false ∧ (self.source4 = 0#u32 → x = 0#u32)) ∧
      (∀ x ∈ v6.val, group6 x = ok false) ∧
      ∀ i s met m, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) → s.tx.len ≠ 0#usize →
        mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met → met.val[s.tx.start.val]? = some m →
        ((∃ sp tos hl df opts, m.entry = .Outbound sp .Unspecified tos hl df opts ∨
            m.entry = .Outbound sp .Revoked tos hl df opts) ∧ b = .Acquiring) ∨
        source_ok m.local m.remote self.source4 self.source6 = ok true ∨
          (match (generalizing := false) m.local, m.remote with
            | .V4 u, .V4 _ =>
                core.num.U32.from_be_bytes u ≠ 0#u32 ∧ core.num.U32.from_be_bytes u ∈ v4.val
            | .V6 u, .V6 _ =>
                core.num.U128.from_be_bytes u ≠ 0#u128 ∧ core.num.U128.from_be_bytes u ∈ v6.val
            | _, _ => False)) :
    ∃ o self1,
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare { mem with BOOTSTRAP := ok b } self now = ok (o, self1) ∧
      self1.rows = self.rows ∧
      match o with
      | none =>
          (∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows i = ok (some s) → s.tx.len = 0#usize) ∨
          ∃ i s met m, i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met ∧
            met.val[s.tx.start.val]? = some m ∧
            (¬ ((∃ sp tos hl df opts, m.entry = .Outbound sp .Unspecified tos hl df opts) ∧ b = .Acquiring) ∧
                source_ok m.local m.remote self.source4 self.source6 = ok false ∨
              ((∃ sp tos hl df opts, m.entry = .Outbound sp .Unspecified tos hl df opts) ∧ b = .Acquiring) ∧
                (∀ sp tos hl df opts, m.entry = .Outbound sp .Unspecified tos hl df opts →
                  ¬ (bootstrap_send .Acquiring m.local m.remote = ok true ∧
                    ∃ j s, j.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) ∧ s.port = sp ∧
                      sp ≠ 0#u16 ∧ s.bootstrap = .Acquiring)) ∨
              ((∃ sp tos hl df opts, m.entry = .Outbound sp .Revoked tos hl df opts) ∧ b = .Acquiring))
      | some h => h.requested.protocol.val = Udp.protocolNumber.toNat ∧
          ∃ i s met pay m sp sc tos hl df opts, i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self1.rows i = ok (some s) ∧
            s.tx.len ≠ 0#usize ∧ mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.tx.meta = ok met ∧
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.tx.payload = ok pay ∧ met.val[s.tx.start.val]? = some m ∧
            m.entry = .Outbound sp sc tos hl df opts ∧ h.requested.tos = tos ∧ h.requested.hop_limit = hl ∧
            h.requested.df_mode = df ∧ h.requested.options = opts ∧ h.requested.destination = m.remote ∧
            ((resolved m.local self.source4 self.source6 = ok h.requested.source ∧
              (match (generalizing := false) h.requested.source with
                | .V4 u => (core.num.U32.from_be_bytes u = self.source4 ∧ self.source4 ≠ 0#u32) ∨
                    ∃ v4, mem.AddressListInst.ipv4 self.addresses = ok v4 ∧ core.num.U32.from_be_bytes u ≠ 0#u32 ∧
                      core.num.U32.from_be_bytes u ∈ v4.val
                | .V6 u => (core.num.U128.from_be_bytes u = self.source6 ∧ self.source6 ≠ 0#u128) ∨
                    ∃ v6, mem.AddressListInst.ipv6 self.addresses = ok v6 ∧ core.num.U128.from_be_bytes u ≠ 0#u128 ∧
                      core.num.U128.from_be_bytes u ∈ v6.val) ∧
              h.requested.initializing = false ∧
              (∀ f : Udp.Host.SendFacts, (hostAddr h.requested.source) ∈ f.hostAddresses →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination))) ∨
             (h.requested.source = m.local ∧ h.requested.initializing = true ∧
              sc = .Unspecified ∧ b = .Acquiring ∧
              (∃ j s, j.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows j = ok (some s) ∧ s.port = sp ∧
                sp ≠ 0#u16 ∧ s.bootstrap = .Acquiring) ∧
              (∀ f : Udp.Host.SendFacts, f.bootstrap = true →
                Udp.Host.SourceOk f (hostAddr h.requested.source) (hostAddr h.requested.destination)))) ∧
            (∀ (f : Udp.Host.SendFacts) (req : Udp.Host.SendRequest),
              req.destination.isV4 = (match m.remote with | .V4 _ => true | .V6 _ => false) →
              (Udp.Host.optionOctets req).length + req.data.length = m.len.val →
              (req.destination.isV4 = true → req.options.length ≤ 40) → req.srcPort < 65536 →
              req.dstPort < 65536 → f.localFragmentation = false → f.route = [] →
              f.mmsS = Udp.Host.lengthLimit req.destination.isV4 0 →
              Udp.Host.SendFits f req) ∧
            h.len.val = opts.len.val + (Udp.layout ⟨sp.val, m.port.val,
              octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0).length ∧
            ∃ A : Udp.IpAddrs, ipOf h.requested.source h.requested.destination A ∧
            ∀ out : Slice U8, out.length = h.len.val →
              ∃ self2 out',
                Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit { mem with BOOTSTRAP := ok b } self1 now out = ok (self2, out') ∧
                octs out'.val = octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) ++
            Udp.layout ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
              (Udp.transmittedChecksum (Udp.computedChecksum
                (Udp.sourceRouted A (octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val)))
                (Udp.layout ⟨sp.val, m.port.val,
                  octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩ 0))) ∧
          Udp.Encodes { addrs := A, options := octs (((pay.val.drop m.offset.val).take m.len.val).take opts.len.val) }
            ⟨sp.val, m.port.val, octs (((pay.val.drop m.offset.val).take m.len.val).drop opts.len.val)⟩
            (octs (out'.val.drop opts.len.val)) := by
  have hU : ∀ e : Entry, (unspecOf e && acquiringOf b) = true ↔
      ((∃ sp tos hl df opts, e = .Outbound sp .Unspecified tos hl df opts ∨
        e = .Outbound sp .Revoked tos hl df opts) ∧ b = .Acquiring) := by
    intro e
    constructor
    · intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      refine ⟨?_, by cases b <;> simp_all [acquiringOf]⟩
      rcases e with ⟨sp, sc, tos, hl, df, opts⟩ | ⟨_, _, _⟩
      · cases sc <;> simp_all [unspecOf]
      · simp [unspecOf] at h1
    · rintro ⟨⟨sp, tos, hl, df, opts, rfl | rfl⟩, rfl⟩ <;> rfl
  have hUb : ∀ e : Entry, (unspecOf e && acquiringOf b) = true → bootOf e = true →
      ((∃ sp tos hl df opts, e = .Outbound sp .Unspecified tos hl df opts) ∧ b = .Acquiring) := by
    intro e h hb
    obtain ⟨⟨sp, tos, hl, df, opts, he | he⟩, hacq⟩ := (hU e).1 h
    · exact ⟨⟨sp, tos, hl, df, opts, he⟩, hacq⟩
    · subst he; simp [bootOf] at hb
  have hUr : ∀ e : Entry, (unspecOf e && acquiringOf b) = true → bootOf e = false →
      ((∃ sp tos hl df opts, e = .Outbound sp .Revoked tos hl df opts) ∧ b = .Acquiring) := by
    intro e h hb
    obtain ⟨⟨sp, tos, hl, df, opts, he | he⟩, hacq⟩ := (hU e).1 h
    · subst he; simp [bootOf] at hb
    · exact ⟨⟨sp, tos, hl, df, opts, he⟩, hacq⟩
  obtain ⟨v4, v6, hv4, hv6, h4, h6, hsrc⟩ := haddrs
  have hsa : SendAddrs mem b self n v4 v6 := {
    ipv4 := hv4, ipv6 := hv6, v4 := h4, v6 := h6,
    sources := fun i s met m hi hs hne hmet hmm => by
      rcases hsrc i s met m hi hs hne hmet hmm with h | h
      · exact Or.inl ((hU _).2 h)
      · exact Or.inr h }
  obtain ⟨o, self1, hco⟩ := send_rfc_core mem b self hmode now n hM hP hRows
    hn hse hdef hq ⟨v4, v6, hsa⟩
  have h3 := hco.result
  refine ⟨o, self1, hco.call, hco.rows, ?_⟩
  rcases o with _ | h
  · rcases h3 with hall | ⟨i, s, met, m, hd⟩
    · exact Or.inl hall
    · refine Or.inr ⟨i, s, met, m, hd.below, hd.row, hd.nonempty, hd.metas, hd.front, ?_⟩
      rcases hd.refused with ⟨hu, hso⟩ | ⟨hu, hbn⟩
      · refine Or.inl ⟨fun ⟨⟨sp, tos, hl, df, opts, he⟩, hacq⟩ => ?_, hso⟩
        have hx' := (hU m.entry).2 ⟨⟨sp, tos, hl, df, opts, Or.inl he⟩, hacq⟩
        rw [hu] at hx'
        cases hx'
      · cases hbo : bootOf m.entry
        · exact Or.inr (Or.inr (hUr _ hu hbo))
        · have hbn' : ¬ BootsNow mem.fictionet_corelayerRowsSelf_RowsSocketInst self.rows n m := by
            rcases hbn with h | h
            · rw [hbo] at h; cases h
            · exact h
          refine Or.inr (Or.inl ⟨hUb _ hu hbo, fun sp tos hl df _ he ⟨hbs, hrow⟩ => hbn' ⟨?_, ?_⟩⟩)
          · rw [bootstrap_send_eq, Result.ok.injEq] at hbs; exact hbs
          · rw [he]
            exact (acqAt_iff _).1 hrow
  · obtain ⟨hp, hgiven⟩ := h3
    exact ⟨hp, (send_arm_iff mem b n self self1 now h).2
      ((sendGiven_witness_iff mem b n self self1 now h).1 hgiven)⟩

#print axioms send_rfc

end UdpLayerRfc
