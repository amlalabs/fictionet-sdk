import TcpLayer.Step.Data.Arrive.Cookie.HeldRel
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch.ArriveTransportUntakenWith
import TcpLayer.Lemmas.Data.Take.FindForCongr

/-! # A held cookie confirmation, as an arrival

`arrive_transport_cookie_held` is the arrival-level form of
`arrive_cookie_held_rel`, shaped like `arrive_transport_cookie`: the first
lookup found no row, `cookie_overflow` answers `Dropped` (held) on every
clocked host with the clocked host's rows, and `take` answers `Dropped` with
the host its phase one left, the relation holding there with the log gaining
`HostEv.cookieHeld` at the call's time. The relation is proved on the clocked
host (`arrive_cookie_held_rel`) and carried to `take`'s host by the rows
equivalence (`tcpTopRel_of_rowsEquiv`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeArriveBase TcpLayerTopHandshakeArriveDispatch

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerStepCookieHeld

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- **A held confirmation, as an arrival** (the premise `hheld` of
`arrive_transport_no_row`). -/
theorem arrive_transport_cookie_held {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (srcA dstA : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (segIn : TcpProtoSpec.SegmentIn)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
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
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s'))
    (hheld : ∀ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) →
      TcpRowsEquiv mem s0 { s with clock := eff } →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      ∃ s2, cookie.Tcp.cookie_overflow mem s0 net decoded sg eff 0#u32 = ok (some .Dropped, s2)) :
    let b : Bl := .Upward (.Transport proto dg)
    let form := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    ∃ next events,
      (tcpTakes mem).arrive s now b = ok (.Done, next) ∧
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (.Dropped, next) ∧
      TcpTopRel mem laws config key cookieKey deviceMtu next (l ++ events) (h ++ [.below b]) ∧
      form.At (form.clock l now) events ∧
      OnTime form l events (form.clock l now) (form.clock l now) := by
  intro b form
  obtain ⟨eff, s0, hclk, heq0, htk_eq⟩ := take_eq_take_general_of_phase1 now net bytes syns ce
    decoded seg hRel (fun _ _ hf _ => by rw [hfind] at hf; cases TcpLayerScoreboard.ok_inj hf) (TcpLayerTopHandshakeArriveDispatch.dueAck_of_none hfind)
    hrec_raw hseg_hdr
  obtain ⟨eff', hclk', heff, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [hclk] at hclk'; obtain ⟨rfl, -⟩ := Prod.mk.inj (TcpLayerScoreboard.ok_inj hclk')
  have heq0_full := heq0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hclk0_eq, hcnt0, hrow0_eq, -, -, -⟩ := heq0
  have hclk0 : Tcp.step_clock mem s0 eff = ok (eff, s0) :=
    TcpLayerStepClock.step_clock_at_clock mem hclk0_eq
  have h4do : 4 * decoded.fields.data_offset.val ≤ bytes.length := by
    have h1 := hrec_raw.2.2.2.1; rw [← hrec_raw.2.2.2.2.2.1, hseg_hdr] at h1
    simpa [Slice.length, tcpOcts] using h1
  have hdo_le : decoded.fields.data_offset.val ≤ 15 := by
    have hph := congrArg TcpProtoSpec.Header.dataOffset (hrec_raw.2.2.2.2.2.1.symm.trans hseg_hdr)
    dsimp only [TcpProtoSpec.parseHeader, TcpProtoSpec.byteAt] at hph
    have hlt : ((tcpOcts bytes.val).getD 12 0).toNat < 256 := UInt8.toNat_lt _
    omega
  obtain ⟨sg, hsg, -, -, gfl, -, -, -, -, -⟩ := seg_of_spec decoded (Slice.len bytes)
    hdo_le (by simpa [Slice.len_val] using h4do)
  have hfind0 : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok none := by
    rw [find_for_congr laws.rows (by
      obtain ⟨_, -, rows, -, -⟩ := hRel.witness
      obtain ⟨n, hn, -⟩ := rows.count_ok
      exact ⟨n, hn⟩) hcnt0 hrow0_eq]; exact hfind
  -- `take`'s host: held, unchanged.
  obtain ⟨s2, hov⟩ := hheld eff s0 sg hclk heq0_full hsg
  obtain ⟨hs2, -⟩ := overflow_dropped hov
  rw [hs2] at hov
  have hign_sg : syn_ignored sg.flags syns net = ok false := by rw [gfl]; exact hign
  have htake_ok : (if ce then Tcp.take_with_ce mem s net bytes syns true now
      else Tcp.take mem s net bytes syns now) = ok (.Dropped, s0) := by
    rw [htk_eq]
    exact TcpLayerTakeGeneral.of_run mem (.kept hclk0 hdec hsg hign_sg (.cookie hfind0 hov))
  have harr := htake_arr .Dropped s0 htake_ok
  -- The relation on the clocked host, then on `take`'s host.
  obtain ⟨sA, hovA⟩ := hheld eff { s with clock := eff } sg hclk
    (tcpRowsEquiv_refl mem _) hsg
  have hfindA : Tcp.find_for mem { s with clock := eff } net decoded.fields.source_port
      decoded.fields.destination_port = ok none :=
    TcpLayerTopDataTake.find_for_congr mem s { s with clock := eff } net _ _ rfl (fun _ => rfl)
      none hfind
  obtain ⟨-, rel, atTime, onTime⟩ :=
    arrive_cookie_held_rel now eff proto dg srcA dstA net bytes syns segIn decoded seg sg hRel heff
      hnet_of hsg hsyns hign hrec_raw hseg_hdr hbytes_eq hloc_eq hnot_broadcast hbcast_eq hsrcv_eq
      hnet_pair hbelow_eq hfindA hovA
  exact ⟨s0, _, harr, htake_ok, tcpTopRel_of_rowsEquiv heq0_full rel, atTime, onTime⟩

end TcpLayerStepCookieHeld
