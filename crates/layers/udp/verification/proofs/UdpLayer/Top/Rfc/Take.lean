import RfcFormUdpViews
import UdpLayer.Lemmas.Rfc.Options
import UdpLayer.Lemmas.Rfc.Sources
import UdpLayer.Lemmas.QueueSend
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Unclaimed
import UdpLayer.Record.Build.PortUnreachable
import UdpLayer.Record.Build.Meta
import UdpLayer.Effect.Take
import UdpLayer.Effect.Header
import PzProofs

/-! # The UDP layer's receive against `rfc/udp`

The receive theorem of `crates/layers/udp` (`fictionet-layer-udp`), stated as the
translated Rust (`FictionetLayerUdp`) meeting `rfc/udp` (`UdpProtoSpec`,
`UdpHostSpec`) directly. The maps between translated values and the spec's
are written inside the statement through the scoped notations of
`Lemmas/Rfc/Notation.lean`, which leave no constant behind. It passes the RFC
acceptance test (`LayerUdpAcceptance.lean`).

The layer is generic in its storage: `M` and `P` hold a queue's entries and
octets, `R` the sockets. The statement holds for every instance that reads
back what it was given (`lawful`: `as_ref` and `as_mut` see one slice, and a
slice of that length written back through `as_mut` is what `as_ref` then
gives) and every `Rows` whose `row` and `row_mut` see the same socket.

* `take_rfc` (receive; `arrive` hands `take` the datagram of an
  `Upward::Transport`, `UdpEffect.arrive_effect`). The layer's host is `rfc/udp`'s host
  with no receive settings (`{}`: no application asked to discard datagrams
  without a checksum, no zero-checksum tunnel port), whose receive ports are
  the bound sockets (port not zero, the socket's local address or every one,
  and the remote it filters on, if any), and in which a socket with a queued datagram has
  one waiting (`State.Waiting`). For every datagram IP hands up
  (`Datagram<&[u8]>` of `crates/interfaces/datagrams`, its addresses and octets read
  in its packet by `addresses` and `datagram`, IP's verdicts and specific
  destination in its fields), `take` does what `ArrivalAllowed` allows:
  - it drops (`Done`, layer unchanged) exactly the datagrams the wire rules
    discard and never accept: a short header, a Length below eight or past
    the octets, a nonzero checksum that does not match, a zero checksum over
    IPv6, and a source RFC 1122 3.2.1.3 and 4.1.3.6 make invalid
    (`InvalidSource`: broadcast, multicast, a directed broadcast, loopback
    from outside);
  - when the datagram is acceptable and no receive port takes it, matching
    sockets against IP's specific destination (RFC 1122 3.2.1.3, 4.1.3.5) and
    the remote a socket filters on (RFC 8085 5), it
    refuses (`Refused`, handing the datagram back for IP to answer with Port
    Unreachable) exactly when RFC 1122 3.2.2 and RFC 4443 2.4 (e) allow an
    ICMP error (`ArrivalRecommended ... (.unclaimed true)`), and otherwise
    drops it silently (`ArrivalRecommended ... (.unclaimed false)`);
  - otherwise it gives the datagram to the first socket that takes it:
    `deliver` with the IP options IP handed up (RFC 1122 4.1.3.2), the
    queue then holding exactly those options then the datagram's data, its
    destination as `local`, its source as `remote`, its source port (zero
    for none, `replyPort`), its specific destination and whether it carried a
    checksum, appended at the back, or, when that
    socket's queue has no room, `lost`, which `rfc/udp` allows only for a
    receive buffer that still holds data the application has not received
    (RFC 8085 5).

What the statement assumes, beyond the storage reading back:
* What IP hands up (`hends`, `hbin`, `hbytes`, `haddr`, `hfacts`): the
  arrival `rfc/udp` reads is the record: its addresses and octets those
  `addresses` and `datagram` read, its verdicts on the source and the
  destination, the link frame's addressing and the specific destination
  those of the record's fields. IP's own consistency of the specific
  destination with the arrival interface (`Udp.IpDelivery`, RFC 1122
  3.2.1.3: an IP-layer rule). The typed delivery agrees with the destination
  and link classification (`hdelivery`).
* The IP options are the record's (`hopt`): the octets of its
  packet after the fixed IPv4 or IPv6 header up to the datagram.
* Each receive queue has at least one entry and room for this datagram's
  options and the largest data (65527 octets): `rfc/udp` allows a loss only
  when the receive buffer still holds data, so an empty queue must take any
  datagram. With a smaller arena `take` drops a datagram into an empty
  queue, which `rfc/udp` does not allow.
* The receive queue positions stay within `usize`.

Not covered here: the SHOULD to log a zero IPv6 checksum discard, ICMP
errors, and the API calls (`Udp::call`); the call form
(`Top/CallForm.lean`) covers the calls. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerRfc

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

theorem take_rfc
    (self : Udp X M P R AD) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address) (octets : Slice U8)
    (st : Udp.Host.State) (a : Udp.Host.Arrival) (n : Usize)
    (hends : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hbin : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok octets)
    (hbytes : a.bytes = octs octets.val)
    (haddr : fromIp src dst a)
    (hfacts : ipFacts dg a)
    (hdelivery :
      (!(match dg.delivery with
        | .Unicast => true
        | .Multicast | .Broadcast => false)) =
      ((match dst with
        | .V4 d => (Udp.Host.Address.v4 (octs d.val) (by simp)).groupAddress
        | .V6 d => (Udp.Host.Address.v6 (octs d.val) (by simp)).groupAddress) ||
        a.directedBroadcast || a.linkBroadcast))
    (hdel : ∀ ctx, a.ctx {} = some ctx → Udp.IpDelivery ctx)
    (hopt : a.options =
      (let fixed := match (generalizing := false) (fictionet_interface_datagrams.Datagram.endpoints dg) with
            | .V4 _ _ => 20
            | .V6 _ _ => 40
         let start := (fictionet_interface_datagrams.Datagram.start dg).val
         let «end» := (fictionet_interface_datagrams.Datagram.end dg).val
         if fixed ≤ start ∧ start ≤ «end» ∧ «end» ≤ (fictionet_interface_datagrams.Datagram.packet dg).length ∧
             «end» - fixed ≤ 65535 then
           octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop fixed).take (start - fixed))
         else []))
    (hspec : dg.specific ≠ .Acquiring)
    (hM : lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hP : lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hR : ∀ i, ∃ o back, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows i = ok (o, back))
    (hn : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok n)
    (hports : ∀ p, p ∈ st.ports ↔ ∃ i s, i.val < n.val ∧ mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) ∧
      s.port ≠ 0#u16 ∧ p.port = s.port.val ∧ p.remote = (remoteOfN s.remote) ∧
      p.address.map Udp.Host.Address.octets = localOf s.address)
    (hwait : ∀ i s p, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) → s.rx.len ≠ 0#usize →
      p ∈ st.ports → p.port = s.port.val → p.remote = (remoteOfN s.remote) →
      p.address.map Udp.Host.Address.octets = localOf s.address → st.Waiting p)
    (hq : ∀ i s, i.val < n.val → mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok (some s) → ∀ met pay,
      mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.rx.meta = ok met → mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.rx.payload = ok pay →
      0 < met.length ∧ a.options.length + (Udp.maxLength - Udp.headerLen) ≤ pay.length ∧
      pay.length + pay.length ≤ Usize.max ∧ met.length + met.length ≤ Usize.max ∧
      s.rx.len.val ≤ met.length ∧ s.rx.tail.val ≤ pay.length ∧
      (s.rx.len.val = 0 → s.rx.tail.val = 0) ∧
      (s.rx.len.val ≠ 0 → s.rx.start.val < met.length ∧
        ∀ j, j < s.rx.len.val → ∀ m ∈ met.val[(s.rx.start.val + j) % met.length]?, m.offset.val ≤ pay.length)) :
    ∃ r self', Udp.take mem self dg =
        ok (r, self') ∧
      ∃ ctx, a.ctx {} = some ctx ∧
      match r with
      | .Up _ => False
      | .Held => False
      | .Refused pu => pu.datagram = dg ∧ self' = self ∧
          Udp.Host.ArrivalRecommended st {} a (.unclaimed true) ∧
          ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e
      | .Done =>
          (self' = self ∧ (∃ e, Udp.Host.ArrivalAllowed st {} a (.reject e false false)) ∧
            ∀ d, ¬ Udp.Receive ctx a.bytes (.accept d)) ∨
          (self' = self ∧ Udp.Host.ArrivalRecommended st {} a (.unclaimed false) ∧
            ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∨
          (∃ i s back p d, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some s) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.lost p d) ∧
            ∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∨
          (∃ i s back p d q, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row_mut self.rows i = ok (some s, back) ∧
            self' = { self with rows := back (some { s with rx := q }) } ∧
            p.port = s.port.val ∧ p.address.map Udp.Host.Address.octets = localOf s.address ∧
            Udp.Host.ArrivalAllowed st {} a (.deliver p d a.options none) ∧
            (∀ e, ¬ Udp.RejectAllowed ctx a.bytes e) ∧
            ∃ (met : Slice Meta) (pay : Slice U8) (at' : Usize) (data : List U8),
              mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref s.rx.meta = ok met ∧ mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref s.rx.payload = ok pay ∧
              octs data = a.options ++ d.data ∧ at'.val + data.length ≤ pay.length ∧
              (let gap := if at'.val < s.rx.tail.val then pay.length - s.rx.tail.val else 0
              ∃ met' pay' m sp c k, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref q.meta = ok met' ∧
                mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref q.payload = ok pay' ∧
                (if gap = 0 then
                  met'.val = met.val.set ((s.rx.start.val + s.rx.len.val) % met.length) m ∧
                  pay'.val = pay.val.setSlice! at'.val data
                else
                  met'.length = met.length ∧ pay'.length = pay.length ∧
                  met'.val[(s.rx.start.val + s.rx.len.val) % met.length]? = some m ∧
                  (pay'.val.drop at'.val).take data.length = data ∧
                  ∀ j, j < s.rx.len.val → ∀ old ∈ met.val[(s.rx.start.val + j) % met.length]?,
                    ∃ moved_m, met'.val[(s.rx.start.val + j) % met.length]? = some moved_m ∧
                      moved_m.local = old.local ∧ moved_m.remote = old.remote ∧ moved_m.port = old.port ∧
                      moved_m.len = old.len ∧ moved_m.entry = old.entry ∧
                      moved_m.offset.val = old.offset.val + gap ∧
                      ((∀ m0 ∈ met.val[s.rx.start.val]?, m0.offset.val ≤ old.offset.val) →
                        old.offset.val + old.len.val ≤ s.rx.tail.val →
                        (pay'.val.drop moved_m.offset.val).take moved_m.len.val =
                        (pay.val.drop old.offset.val).take old.len.val)) ∧
                m.local = dst ∧ m.remote = src ∧ m.offset = at' ∧ m.len.val = data.length ∧
                d.srcPort = (if m.port.val = 0 then none else some m.port.val) ∧
                m.entry = .Datagram sp c k ∧ k.val = a.options.length ∧
                sp.map (fun x => match (generalizing := false) x with
                  | fictionet_core.addresses.Address.V4 y => octs y.val
                  | fictionet_core.addresses.Address.V6 y => octs y.val) = d.specificDestination ∧
                (c = .Checked ↔ d.checksummed = true)) ∧
              q.start = s.rx.start ∧ q.len.val = s.rx.len.val + 1 ∧
              q.tail.val = at'.val + data.length) := by
  -- The notations' matches are elaborated in this file: their lemmas, restated here.
  have fromIp_eq : ∀ s d (a : Udp.Host.Arrival), (fromIp s d a) = FromIp s d a := fromIp_eq
  have localOf_eq : ∀ o : Option fictionet_core.addresses.Address, (localOf o) = localOcts o :=
    localOf_eq
  have remoteOf_eq : ∀ r : Option (fictionet_core.addresses.Address × U16),
      (remoteOfN r) = remoteOf r := remoteOf_eq
  have hacq : acquiring dg.specific = ok false := acquiring_false hspec
  rw [fromIp_eq] at haddr
  obtain ⟨A, hA, hctx⟩ := arrival_ctx src dst a haddr
  have hdel' := hdel _ hctx
  have hipf := ipFacts_iff.1 hfacts
  set ctx := a.ctxAt {} A with hctxdef
  have hrf : ctx.refuseNoChecksum = false := rfl
  have htp : ctx.tunnelPorts = Udp.noTunnelPorts := rfl
  have hctxA : ctx.addrs = A := rfl
  rw [← hctxA] at hA
  have hrow : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row self.rows i = ok o := fun i => by
    obtain ⟨o, _, h, _⟩ := hR i
    exact ⟨o, h⟩
  obtain ⟨r, hr, hm⟩ := verdict ctx src dst hA hrf htp octets
  rw [← hbytes] at hm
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
    obtain ⟨c, hc, hcf, hct⟩ := hcheck s0 hs0eq
    have hdec : UdpEffect.TakeDecode dg src dst octets (.Ok dd) :=
      { addrs := hends, datagram := hbin, read := hr }
    cases c
    · obtain ⟨hno, e, he⟩ := hcf rfl
      refine ⟨.Done, self, UdpEffect.take_of_run (.bad_checksum hacq hdec hs0
        (UdpEffect.checksum_ok_to_run hc)), ctx, hctx, Or.inl ⟨rfl, ⟨e, ctx, hctx, ?_⟩, ?_⟩⟩
      · exact Udp.rejectWithoutLogs he
      · exact hno
    · obtain ⟨sv, hsv, hsvv⟩ := source_invalid_spec src dst dg ctx.addrs hA a.sourceFacts hipf.source_directed_broadcast hipf.from_outside
      have hsvctx : ctx.sourceInvalid = sv := hsvv.symm
      by_cases hst : sv = true
      · subst hst
        refine ⟨.Done, self, UdpEffect.take_of_run (.bad_source hacq hdec hs0
          { checksum_run := UdpEffect.checksum_ok_to_run hc
            source_run := UdpEffect.source_invalid_to_run hsv }), ctx, hctx,
          Or.inl ⟨rfl, ⟨.invalidSource, ctx, hctx, ?_⟩, ?_⟩⟩
        · exact Udp.rejectWithoutLogs hsvctx
        · intro D hD
          obtain ⟨_, hD⟩ := UdpClause.receive_accept_iff.mp hD
          have hs' := hD.source_valid
          rw [hsvctx] at hs'; cases hs'
      have hsf : sv = false := by simpa using hst
      subst hsf
      have hval := UdpEffect.TakeValid.mk hdec hs0
        (UdpEffect.checksum_ok_to_run hc) (UdpEffect.source_invalid_to_run hsv)
      obtain ⟨hnorej, hacc⟩ := hct rfl hsvctx
      set H := spec dd.header with hHdef
      set port := core.num.U16.from_be_bytes dd.header.destination with hportdef
      set sport := core.num.U16.from_be_bytes dd.header.source with hsportdef
      have hpts : UdpEffect.TakePorts dd sport port :=
        { src := by simp [Pz.u16_get, hsportdef],
          dst := by simp [Pz.u16_get, hportdef] }
      have hspc_ex : ∃ sp, specific dst dg = ok sp ∧ ctx.specificDestination = sp.map addrOcts := by
        cases dst with
        | V6 y =>
          refine ⟨some (.V6 y), ?_, ?_⟩
          · by_cases hsd : dg.specific = .Destination
            · exact UdpEffect.specific_of_run (.direct hsd)
            · exact UdpEffect.specific_of_run (.v6 hsd)
          have hd' : Udp.SpecificDestinationValid ctx := hdel'
          rcases src with x | x <;> simp only [FromIp] at haddr
          cases hca : ctx.addrs with
          | v4 _ _ _ _ => rw [hca] at hA; exact False.elim hA
          | v6 _ _ _ _ =>
            rw [hca] at hA
            simp only [Udp.SpecificDestinationValid, hca] at hd'
            rw [hd', ← hA.2]
            rfl
        | V4 y =>
          obtain ⟨gb, hgb, hgbv⟩ := group4_spec (core.num.U32.from_be_bytes y)
          by_cases hgrp : (gb || dg.directed_broadcast) = true
          · refine ⟨match dg.specific with
              | .Destination => some (.V4 y)
              | .Own4 a => some (.V4 a)
              | .Unknown => none
              | .Acquiring => none, ?_, ?_⟩
            · by_cases hsd : dg.specific = .Destination
              · rw [UdpEffect.specific_of_run (.direct hsd), hsd]
              · rw [UdpEffect.specific_of_run (.v4 hsd hgb), hgrp]
                cases dg.specific <;> rfl
            · show a.specificDestination = _
              rw [hipf.specific_destination]
              cases hsd : dg.specific with
              | Destination =>
                rcases src with s1 | s1 <;> simp only [FromIp] at haddr
                rw [haddr.2]; rfl
              | Own4 x => rfl
              | Unknown => rfl
              | Acquiring => exact absurd hsd hspec
          · have hgrpF : (gb || dg.directed_broadcast) = false := by simpa using hgrp
            have hgbF : gb = false := by simp at hgrpF; exact hgrpF.1
            have hdbF : dg.directed_broadcast = false := by simp at hgrpF; exact hgrpF.2
            refine ⟨some (.V4 y), ?_, ?_⟩
            · by_cases hsd : dg.specific = .Destination
              · exact UdpEffect.specific_of_run (.direct hsd)
              · simpa only [hgrpF, Bool.false_eq_true, ↓reduceIte] using
                  UdpEffect.specific_of_run (.v4 hsd hgb)
            · have hd' : Udp.SpecificDestinationValid ctx := hdel'
              rcases src with x | x <;> simp only [FromIp] at haddr
              cases hca : ctx.addrs with
              | v6 _ _ _ _ => rw [hca] at hA; exact False.elim hA
              | v4 _ d' _ _ =>
                rw [hca] at hA
                have hd2 : octs y.val = d' := hA.2
                have hnotg : ¬ (ctx.destinationIsBroadcast = true ∨ d' = [255, 255, 255, 255] ∨
                    (224 ≤ (d'.headD 0).toNat ∧ (d'.headD 0).toNat < 240)) := by
                  have hdb' : ctx.destinationIsBroadcast = false := by
                    show a.directedBroadcast = false; rw [hipf.directed_broadcast]; exact hdbF
                  rw [← hd2]
                  obtain ⟨⟨b0, b1, b2, b3⟩, hyl⟩ := v4_list y
                  have hnum := v4_num y b0 b1 b2 b3 hyl
                  have hlt : ¬ (core.num.U32.from_be_bytes y).val / 268435456 = 14 ∧
                      ¬ (core.num.U32.from_be_bytes y).val = 4294967295 :=
                    ⟨fun h => absurd (hgbv.2 (Or.inl h)) (by simp [hgbF]),
                     fun h => absurd (hgbv.2 (Or.inr h)) (by simp [hgbF])⟩
                  have hb0 : b0.val < 256 := b0.bv.isLt
                  have hb1 : b1.val < 256 := b1.bv.isLt
                  have hb2 : b2.val < 256 := b2.bv.isLt
                  have hb3 : b3.val < 256 := b3.bv.isLt
                  rintro (h | h | ⟨h1, h2⟩)
                  · rw [hdb'] at h; cases h
                  · simp only [hyl, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
                    obtain ⟨e0, e1, e2, e3⟩ := h
                    have c0 : b0.val = 255 := (ueq b0 255).1 e0
                    have c1 : b1.val = 255 := (ueq b1 255).1 e1
                    have c2 : b2.val = 255 := (ueq b2 255).1 e2
                    have c3 : b3.val = 255 := (ueq b3 255).1 e3
                    exact hlt.2 (by omega)
                  · simp only [hyl, List.map_cons, List.headD_cons, tn] at h1 h2
                    exact hlt.1 (by omega)
                simp only [Udp.SpecificDestinationValid, hca, ite_eq_right hnotg] at hd'
                rw [hd', ← hd2]
                rfl
      obtain ⟨sp, hspc, hsd⟩ := hspc_ex
      obtain ⟨fr, hfind, hfm⟩ := find_spec (X := X) mem self port sp src sport n hn hrow
      have hlk := UdpEffect.TakeLookup.mk hpts (UdpEffect.specific_to_run hspc)
        (UdpEffect.find_to_run hfind)
      let D : Udp.Delivered :=
        { srcPort := Udp.replyPort H.srcPort, dstPort := H.dstPort,
          data := Udp.datagramData a.bytes H, addrs := ctx.addrs,
          checksummed := if H.checksum = 0 then false else true,
          specificDestination := ctx.specificDestination }
      have hD : Udp.Receive ctx a.bytes (.accept D) :=
        hacc D rfl rfl (by show Udp.datagramData a.bytes H = _; rw [hbytes]) rfl rfl rfl hdel'
      have hDsrc : D.addrs.src = addrOcts src := sameIp_src hA
      have hDsp : D.srcPort = Udp.replyPort sport.val := rfl
      rcases fr with _ | j
      · have hun : ∀ p ∈ st.ports, ¬ p.Receives D := by
          intro p hpm hrc
          obtain ⟨i, s, hrow⟩ := (portRow_iff _ (rem := fun r => remoteOfN r)
            (loc := fun o => localOf o)).1 ((hports p).1 hpm)
          have := (receives_iff ctx s sp hsd src sport p port D rfl rfl hDsrc hDsp hrow.port
            (by rw [← remoteOf_eq]; exact hrow.remote) (by rw [← localOf_eq]; exact hrow.address)
            hrow.port_ne).1 hrc
          exact hfm i (by simp) hrow.below s hrow.row this
        have deliveryRead : (!UdpEffect.deliveryIsUnicast dg.delivery) =
            ((toAddress dst).groupAddress || a.directedBroadcast || a.linkBroadcast) := by
          cases hd : dg.delivery <;> cases dst <;>
            simpa only [hd, UdpEffect.deliveryIsUnicast, toAddress] using hdelivery
        obtain ⟨u, hu, huv⟩ :=
          unanswerable_spec src dst dg ctx.addrs hA a deliveryRead hipf.source_directed_broadcast hipf.source_anycast
        by_cases hut : u = true
        · subst hut
          refine ⟨.Done, self, UdpEffect.take_of_run (.unmatched_silent hacq hval hlk
            (UdpEffect.unanswerable_to_run hu)), ctx, hctx, Or.inr (Or.inl ⟨rfl, ?_, hnorej⟩)⟩
          exact UdpClause.unclaimedRecommended_iff.2
            ⟨ctx, { ctx_eq := hctx, allowed := ⟨⟨D, hD, hun⟩, fun h => by cases h⟩,
                    unreachable := fun hnf => absurd (huv.1 rfl) hnf }⟩
        have huf : u = false := by simpa using hut
        subst huf
        refine ⟨.Refused (UdpBuild.portUnreachable dg), self,
          UdpEffect.take_of_run (.unmatched_refused hacq hval hlk
            (UdpEffect.unanswerable_to_run hu)), ctx, hctx, rfl, rfl, ?_, hnorej⟩
        have hnf : ¬ Udp.Host.IcmpErrorForbidden a ctx.addrs := fun h => by
          have := huv.2 h; cases this
        exact UdpClause.unclaimedRecommended_iff.2
          ⟨ctx, { ctx_eq := hctx, allowed := ⟨⟨D, hD, hun⟩, fun _ => hnf⟩, unreachable := fun _ => rfl }⟩
      · have hRI : ∀ (s : Socket M P) (p : Udp.Host.ReceivePort), p.port = s.port.val →
            p.remote = remoteOf s.remote →
            p.address.map Udp.Host.Address.octets = localOcts s.address →
            s.port ≠ 0#u16 → (p.Receives D ↔ Takes s port sp src sport) :=
          fun s p h1 h2 h3 h4 =>
            receives_iff ctx s sp hsd src sport p port D rfl rfl hDsrc hDsp h1 h2 h3 h4
        have hDsd : D.specificDestination = sp.map addrOcts := hsd
        clear hsvv hsvctx hipf hfacts hsd
        have hjn := hfm.below
        obtain ⟨s, hsj, hT⟩ := hfm.takes
        obtain ⟨o', back, hrow', hrm⟩ := hR j
        rw [hsj, Result.ok.injEq] at hrow'
        subst hrow'
        obtain ⟨met, -, hmet, -, -⟩ := hM s.rx.meta
        obtain ⟨pay, -, hpay, -, -⟩ := hP s.rx.payload
        have hroom := rxRoom_iff.1 (hq j s hjn hsj met pay hmet hpay)
        -- `omega` below reads these bounds from the context.
        have := hroom.meta_pos
        have := hroom.room
        have := hroom.pay_fit
        have := hroom.meta_fit
        have hHmax : (spec dd.header).length ≤ Udp.maxLength := by
          show (core.num.U16.from_be_bytes dd.header.length).val ≤ 65535
          scalar_tac
        have h8 : Udp.headerLen ≤ (spec dd.header).length := hlo.1
        have hoctl : (spec dd.header).length ≤ octets.length := by
          have := hlo.2
          rw [hbytes, octs_length] at this
          exact this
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
        have hs2len : s2.length = (spec dd.header).length - Udp.headerLen := by
          rw [hs2l]; show (Slice.len dd.octets).val - HEADER.val = _; rw [hdl, hHlen]; rw [UdpLayerSend.header_val]; rfl
        have hs2data : octs s2.val = D.data := by
          show _ = Udp.datagramData a.bytes H
          rw [hs2v, hbytes, Udp.datagramData, Udp.datagramBytes]
          simp only [List.slice, ← List.map_take, ← List.map_drop]
          show _ = List.map _ (List.drop 8 (List.take (core.num.U16.from_be_bytes dd.header.length).val
            octets.val))
          congr 1
          rw [List.drop_take, hdl, hHlen]
          rw [UdpLayerSend.header_val]
        have hs2small : s2.length ≤ Udp.maxLength - Udp.headerLen := by
          rw [hs2len]; omega
        obtain ⟨opts, hopts, readOpts⟩ := options_in_spec dg
        have optionsRead : (optionsOf dg) = a.options := by
          rw [hopt]
          cases h : dg.endpoints <;> simp only [DatagramsEffect.datagramIsIpv6, h, Bool.false_eq_true, ↓reduceIte]
        have hoptsv := readOpts.trans optionsRead
        have hpS0 : Udp.parseHeader (octs s0.val) = some H := by
          rw [hs0v]
          simp only [List.slice, Nat.sub_zero, List.drop_zero]
          rw [List.map_take, parseHeader_take _ _ (by rw [hdl, hHlen]; exact h8), ← hbytes]
          exact hp
        obtain ⟨c, hcs, hcsv⟩ := checksummed_spec s0 H hpS0
        have hoptl : opts.length = a.options.length := by
          rw [← hoptsv, octs_length]
        obtain ⟨b, q', hpo⟩ := UdpQueue.push_parts_raw_spec mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst (Lawful.of_chain hM) (Lawful.of_chain hP) s.rx
          (UdpBuild.queueMeta dst src sport 0#usize 0#usize (.Datagram sp c (Slice.len opts))) opts s2 met pay hmet
          hpay hroom.meta_pos hroom.len_le hroom.tail_le hroom.pay_fit hroom.meta_fit hroom.empty_tail hroom.front
        have hpush := hpo.call
        have hfalse := hpo.full
        have htrue := hpo.queued
        have hs0' : s.port ≠ 0#u16 := by rw [hT.1]; exact hT.2.1
        let p : Udp.Host.ReceivePort := ⟨s.address.map toAddress, s.port.val, remoteOf s.remote⟩
        have hpa : p.address.map Udp.Host.Address.octets = localOcts s.address :=
          toAddress_octets s.address
        have hpmem : p ∈ st.ports :=
          (hports p).2 ((portRow_iff _ (rem := fun r => remoteOfN r) (loc := fun o => localOf o)).2
            ⟨j, s, {
              below := hjn, row := hsj, port_ne := hs0', port := rfl,
              remote := (by show p.remote = remoteOfN s.remote; rw [remoteOf_eq]),
              address := (by
                show p.address.map Udp.Host.Address.octets = localOf s.address
                rw [localOf_eq]; exact hpa) }⟩)
        have hrecv : p.Receives D :=
          (hRI s p rfl rfl hpa hs0').2 hT
        have htake : Udp.take mem self dg =
            ok (.Done, { self with rows := back (some { s with rx := q' }) }) :=
          UdpEffect.take_of_run (.matched hacq hval hlk
            (.queued
              { options_run := UdpEffect.options_in_to_run hopts
                checksum_run := UdpEffect.checksummed_to_run hcs }
              hrm
              (.mk hs2 (UdpEffect.queue_push_parts_to_run hpush))))
        refine ⟨.Done, _, htake, ctx, hctx, Or.inr (Or.inr ?_)⟩
        cases b
        · obtain ⟨rfl, hfull⟩ := hfalse rfl
          have hne : s.rx.len ≠ 0#usize := by
            intro h0
            rcases hfull with h | h | h
            · exact h (by rw [h0]; rfl)
            · omega
            · omega
          refine Or.inl ⟨j, s, back, p, D, hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, UdpClause.lost_iff.mpr
              { receive := hD, port_held := hpmem, receives := hrecv, cause := Or.inl ?_ }⟩, hnorej⟩
          exact hwait j s p hjn hsj hne hpmem rfl (by rw [remoteOf_eq])
            (by rw [localOf_eq]; exact hpa)
        · obtain ⟨at', len, hpqo⟩ := htrue rfl
          have hlenv := hpqo.len_val
          have hat := hpqo.fits
          obtain ⟨met', pay', hmq, hpq, hbody⟩ := hpqo.metas
          have hst := hpqo.start
          have hln := hpqo.len_succ
          have htl := hpqo.tail
          refine Or.inr ⟨j, s, back, p, D, q', hrm, rfl, rfl, by rw [localOf_eq]; exact hpa,
            ⟨ctx, hctx, UdpClause.deliver_iff.mpr
              { receive := hD, port_held := hpmem, receives := hrecv, options_eq := rfl,
                tos_eq := Or.inl rfl }⟩, hnorej, met, pay, at',
            opts.val ++ s2.val, hmet, hpay, ?_, ?_, ?_, hst, hln, ?_⟩
          · rw [List.map_append, hoptsv, hs2data]
          · simp only [List.length_append, Slice.length] at hlenv hat ⊢; omega
          · refine ⟨met', pay', (UdpBuild.queueMeta dst src sport at' len (.Datagram sp c (Slice.len opts))), sp, c,
              Slice.len opts, hmq, hpq, ?_, rfl, rfl, rfl,
              by simp only [List.length_append, Slice.length] at hlenv ⊢; omega,
              rfl, rfl, by rw [slice_len_val, hoptl], ?_, ?_⟩
            · dsimp only at hbody ⊢
              by_cases hg0 : (if at'.val < s.rx.tail.val then pay.length - s.rx.tail.val else 0) = 0
              · simp only [hg0, ↓reduceIte] at hbody ⊢
                exact hbody
              · simp only [hg0, ↓reduceIte] at hbody ⊢
                obtain ⟨hml, hpl, hslot_new, hpay_new, hmoved⟩ := hbody
                refine ⟨hml, hpl, hslot_new, ?_, hmoved⟩
                rw [show (opts.val ++ s2.val).length = len.val by
                  simp only [List.length_append, Slice.length] at hlenv ⊢; omega]
                exact hpay_new
            · rw [hDsd]
              cases sp with
              | none => rfl
              | some x => cases x <;> rfl
            · rw [hcsv]
              show H.checksum ≠ 0 ↔ (if H.checksum = 0 then false else true) = true
              by_cases h0 : H.checksum = 0 <;> simp [h0]
          · rw [htl]; simp only [List.length_append, Slice.length] at hlenv ⊢; omega
  · obtain ⟨hno, e', he'⟩ := hm
    refine ⟨.Done, self, UdpEffect.take_of_run (.bad_header hacq
      { addrs := hends, datagram := hbin, read := hr }), ctx, hctx,
      Or.inl ⟨rfl, ⟨e', ctx, hctx, ?_⟩, ?_⟩⟩
    · exact Udp.rejectWithoutLogs he'
    · exact hno

#print axioms take_rfc

end UdpLayerRfc
