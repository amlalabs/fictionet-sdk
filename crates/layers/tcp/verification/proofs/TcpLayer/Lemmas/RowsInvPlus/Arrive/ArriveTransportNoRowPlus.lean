import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Cookie.OverflowCases
import TcpLayer.Lemmas.Cookie.OverflowTotal
import TcpLayer.Lemmas.RowsInvPlus.Arrive.ArriveTransportClosedWith
import TcpLayer.Step.Data.Arrive.Cookie.ArriveTransportCookieWith
import TcpLayer.Inv.FreeToAnswer

/-! # The first no-row exit over the carried relation, at any cookie key

A segment for which the first lookup finds no row: `take` steps the clock and
asks `cookie_overflow` on the clocked host, which answers one of four things
(`overflow_cases`). `arrive_transport_no_row_waits` takes them over `TcpTopInvPlus`:

* nothing: the CLOSED path (`arrive_transport_closed_waits`) when the owed ring
  has room, else `Untaken` (`arrive_closed_port_untaken_waits`);
* a queued cookie <SYN,ACK>: `arrive_transport_cookie_with`;
* a held confirmation: `arrive_transport_cookie_held_with`;
* the owed ring full at a cookie: `Untaken` with the arena written back
  (`arrive_closed_port_untaken_waits`).

No outcome changes a row, so each is a records step from the rows-same
lemmas (`TcpLayerTopJoin.arrive_with_waits_of_rows_same`). No premise on the cookie key.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopRowsInvPlus TcpLayerTopArriveOver
open TcpLayerScoreboard (ok_inj bind_ok_inv)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowsInvPlusArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem arrive_transport_no_row_waits {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) {traffic : U8}
    (mark : dg.traffic_class = traffic)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : 0 < s.owed_len.val → OwesReply mem s now)
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (srcA, dstA))
    (data : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (hnet_of : network_of srcA dstA = ok (some net))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hsyns : syns_of dg = ok syns)
    (hign : syn_ignored decoded.fields.flags syns net = ok false)
    (hfind : Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok none)
    (hrec_raw : TcpProtoSpec.Received (netOf net) (tcpOcts bytes.val) (.accept seg))
    (hseg_hdr : seg.header =
      { srcPort := UInt16.ofNat decoded.fields.source_port.val
        dstPort := UInt16.ofNat decoded.fields.destination_port.val
        seq := UInt32.ofNat decoded.fields.sequence.val
        ack := UInt32.ofNat decoded.fields.acknowledgment.val
        dataOffset := decoded.fields.data_offset.val
        reserved := decoded.fields.reserved.val
        flags := TcpProtoSpec.Flags.ofNat decoded.fields.flags.val
        window := UInt16.ofNat decoded.fields.window.val
        checksum := UInt16.ofNat decoded.fields.checksum.val
        urgent := UInt16.ofNat decoded.fields.urgent.val })
    (hrep : TcpSegmentRfc.Rep decoded.options seg.options)
    (hbytes_eq : segIn.bytes = tcpOcts bytes.val)
    (hloc_eq : segIn.ip.localAddress = tcpToAddr dstA)
    (hnot_broadcast : segIn.facts.broadcastDestination = false)
    (hbcast_eq : segIn.facts.broadcastDestination =
      ((match dg.delivery with | .Unicast => false | _ => true) ||
        (netSwap (netOf net)).localGroup))
    (hsrcv_eq : segIn.facts.sourceValid =
      ((match dg.source_class with | .Broadcast | .Anycast => false | _ => true) &&
        !(netSwap (netOf net)).remoteGroup))
    (hnet_pair : ∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ =
        some (netSwap (netOf net)))
    (hbelow_eq : tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn))
    (htake_arr : ∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      Tcp.take mem s net bytes syns traffic now s.device_mtu = ok (r, s') →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (free : FreeToAnswer mem s (.Upward (.Transport proto dg)) := by assumption) :
    TcpLayerTopJoin.ArriveWithWaits mem laws config key cookieKey deviceMtu s l h now
      (.Upward (.Transport proto dg)) := by
  have hRel := H.toRel
  obtain ⟨eff, s0, hclk, heq0, -⟩ := TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_none now net bytes
      syns traffic decoded seg
      hRel hfind
    hrec_raw hseg_hdr
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, -, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have heq0' := heq0
  obtain ⟨ho0, hos0, hol0, -, -, -, -, -, -, -, -, -, hcnt0, hrow0, -, hck0, hcsa0⟩ := heq0
  obtain ⟨_, -, rows, -, -⟩ := hRel.witness
  obtain ⟨n, hn, -⟩ := rows.count_ok
  have hci := hRel.clock_inv
  obtain ⟨⟨r, s2⟩, hov⟩ := TcpLayerCookieTotal.cookie_overflow_total (laws := laws) s0 net decoded sg eff deviceMtu
    (hcnt0.trans hn) (by rw [ho0]; exact hci.owed_cap_ok) (by rw [ho0, hos0]; exact hci.owed_start_lt)
    (by rw [ho0, hol0]; exact hci.owed_len_le)
  -- Any clocked twin answers as `s0` does.
  have twin : ∀ {x : Arrived} {t2 : Tcp M Bf Rn Rw Ow},
      cookie.Tcp.cookie_overflow mem s0 net decoded sg eff deviceMtu = ok (some x, t2) →
      ∀ (eff' : U64) (s0' : Tcp M Bf Rn Rw Ow) (sg' : arrive.Seg),
        Tcp.step_clock mem s now = ok (eff', { s with clock := eff' }) →
        TcpRowsEquiv mem s0' { s with clock := eff' } →
        arrive.seg_of decoded (Slice.len bytes) = ok sg' →
        ∃ t2', cookie.Tcp.cookie_overflow mem s0' net decoded sg' eff' deviceMtu = ok (some x, t2') := by
    intro x t2 hx eff' s0' sg' c' e' g'
    obtain rfl := (Prod.mk.inj (ok_inj (hclk.symm.trans c'))).1
    obtain rfl := ok_inj (hsg.symm.trans g')
    obtain ⟨o', os', ol', -, -, -, -, -, -, -, -, -, cnt', row', -, ck', csa'⟩ := e'
    exact TcpLayerCookieCongr.overflow_some_congr (cnt'.trans hcnt0.symm)
      (fun j => (row' j).trans (hrow0 j).symm) (ck'.trans hck0.symm) (csa'.1.trans hcsa0.1.symm)
      (o'.trans ho0.symm) (os'.trans hos0.symm) (ol'.trans hol0.symm) hx
  rcases TcpLayerCookieCongr.overflow_cases (laws := laws) hov with
    ⟨hr, hs2⟩ | hr | ⟨hr, hs2⟩ | ⟨hr, -, -⟩
  · subst hr; rw [hs2] at hov
    have hnone := TcpLayerCookieCongr.overflowNone_of_one hclk heq0' hsg hov
    by_cases room : s.owed_len.val < ((owedLaw laws).view s.owed).length
    · exact arrive_transport_closed_waits now proto dg srcA dstA net bytes syns mark segIn decoded seg H
        hnet_of hdec hsyns hign hfind room hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast
        hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr hnone
    · have full : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
        have := hci.owed_len_le; omega
      exact arrive_closed_port_untaken_waits now proto dg srcA dstA net bytes syns traffic segIn decoded seg H
        hprep hnet_of hdec hign full hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr
        (TcpLayerCookieCongr.overflowUntaken_of_none hnone)
  · subst hr
    refine TcpLayerTopJoin.arrive_with_waits_of_rows_same H fun _ reads rows notBefore due => ?_
    obtain ⟨next, events, arrived, _, same, atTime, onTime⟩ :=
      arrive_transport_cookie_with now proto dg srcA dstA net bytes syns traffic segIn decoded seg hRel
        addresses data hnet_of hdec hsyns hign hfind hrec_raw hseg_hdr hrep hbytes_eq hloc_eq hnot_broadcast
        hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr (twin hov) reads rows notBefore due
    exact ⟨.Done, next, arrived, trivial, .inl ⟨events, same, atTime, onTime,
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · subst hr
    refine TcpLayerTopJoin.arrive_with_waits_of_rows_same H fun _ reads rows notBefore due => ?_
    obtain ⟨next, events, arrived, _, same, atTime, onTime⟩ :=
      TcpLayerStepCookieHeld.arrive_transport_cookie_held_with now proto dg srcA dstA net bytes syns traffic
        segIn decoded seg hRel hnet_of hdec hsyns hign hfind hrec_raw hseg_hdr hbytes_eq hloc_eq
        hnot_broadcast hbcast_eq hsrcv_eq hnet_pair hbelow_eq htake_arr (twin hov)
        reads rows notBefore due
    exact ⟨.Done, next, arrived, trivial, .inl ⟨events, same, atTime, onTime,
      (fun held => by cases held), (fun _ up => by cases up)⟩⟩
  · -- The owed ring is full: a cookie would have been queued otherwise.
    subst hr
    have full : s.owed_len.val = ((owedLaw laws).view s.owed).length := by
      generalize hp : ((some Arrived.Untaken, s2) : Option Arrived × Tcp M Bf Rn Rw Ow) = p at hov
      cases (TcpEffect.Cookie.cookie_overflow_effect mem s0 net decoded sg eff deviceMtu p).mp hov with
      | full _ _ _ _ _ _ _ _ q =>
        by_contra hroom
        have room0 : s0.owed_len.val < ((owedLaw laws).view s0.owed).length := by
          rw [ho0, hol0]
          show s.owed_len.val < ((owedLaw laws).view s.owed).length
          have := hci.owed_len_le; omega
        obtain ⟨_, q', -⟩ := queue_owed_exact (laws := laws) s0 _
          (by rw [ho0]; exact hci.owed_cap_ok) (by rw [ho0, hos0]; exact hci.owed_start_lt) room0
        cases (Prod.mk.inj (ok_inj (q.symm.trans q'))).1
      | _ => cases hp
    have hans : TcpLayerCookieCongr.OverflowUntaken mem laws s now net decoded bytes deviceMtu := by
      intro eff' s0' sg' c' e' g'
      obtain ⟨t2', ht2'⟩ := twin hov eff' s0' sg' c' e' g'
      rcases TcpLayerCookieCongr.overflow_cases (laws := laws) ht2' with
        ⟨h1, -⟩ | h1 | ⟨h1, -⟩ | ⟨-, hv', hs'⟩
      · cases h1
      · cases h1
      · cases h1
      · exact .inr ⟨t2', ht2', hv', hs'⟩
    exact arrive_closed_port_untaken_waits now proto dg srcA dstA net bytes syns traffic segIn decoded seg H
      hprep hnet_of hdec hign full hfind hrec_raw hseg_hdr hbytes_eq hbelow_eq htake_arr hans

#print axioms arrive_transport_no_row_waits

end TcpLayerTopRowsInvPlusArrive
