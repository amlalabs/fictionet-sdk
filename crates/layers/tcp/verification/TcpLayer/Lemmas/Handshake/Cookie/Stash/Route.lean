import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Unstash
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Keep
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Inv
import TcpLayer.Lemmas.Handshake.Cookie.TakeCookieAck
import TcpLayer.Lemmas.Close.Arrive.Common.RunMtuFree
import TcpLayer.Lemmas.Close.Arrive.Common.FlagsOctet
import TcpSegmentRfc.Constants

/-! # A segment no ESTABLISHED row takes: the arrival at the device MTU

`Takes::arrive` takes a segment through `take_with_mtu` at the host's device
MTU (`Tcp.takes_arrive_mtu_eq`). When the row `find_for` names is not
ESTABLISHED (and an ACK-five row has its timer due), every route of
`take_with_mtu` is the general path at the device MTU on a host whose rows
read as the clocked host's (`take_with_mtu_route`):

* MTU 0: `take_with_ce`, the general path at MTU 0 (`take_eq_take_general_of_rows`).
* a SYN at a nonzero MTU: `take_general_with_mtu` on the host itself.
* a segment without SYN on a host that sent no cookie SYN,ACK, or with flags
  other than ACK without RST: `take_with_ce`, whose general path reads no MTU
  (`run_mtu_free`).
* an ACK without SYN and RST once a cookie SYN,ACK was sent: marked CE,
  `take_general_with_mtu` on the host itself; unmarked, `take` with the device
  MTU in `cookie_ack_mtu`, which is the general path at MTU 0 on the host with
  the stash (`take_eq_take_general_of_rows` on that host) and so the general
  path at the device MTU without it (`run_unstash`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeRowSpecs TcpLayerTopHandshakeArriveBase

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type}

/-- **The arrival at the device MTU of a segment no ESTABLISHED row without a
due timer takes is the general path at that MTU** on a host `s0` whose rows
read as the clocked host's. -/
theorem take_with_mtu_route_due {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hest_due : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state = .Established →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
    (hdue_ack : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → TcpLayerTopHandshakeArriveDispatch.AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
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
        urgent := UInt16.ofNat decoded.fields.urgent.val }) :
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (r, final) →
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final) := by
  have devEq : s.device_mtu = deviceMtu := hRel.clock_inv.device_mtu_eq
  have ackZero : s.cookie_ack_mtu = 0#u32 := hRel.clock_inv.cookie_ack_mtu_zero
  obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
  obtain ⟨eff, s0, hclk, heq0, htk⟩ := TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_rows_due
    now net bytes syns ce decoded seg hrows hest_due hdue_ack hrec_raw hseg_hdr
  have ceSplit : Tcp.take_with_ce mem s net bytes syns ce now =
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) := by
    cases ce
    · simp only [TcpLayerTakeWithCe.take_with_ce_eq, Bool.false_eq_true, ↓reduceIte]
    · rfl
  -- The `take_with_ce` route: the general path at MTU 0 on `s0`.
  have viaCe (route : Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu =
        Tcp.take_with_ce mem s net bytes syns ce now)
      (toZero : ∀ r final, TcpLayerTakeGeneral.Run mem s0 net bytes syns ce eff deviceMtu r final →
        TcpLayerTakeGeneral.Run mem s0 net bytes syns ce eff 0#u32 r final) :
      ∃ (eff' : U64) (s0' : Tcp M Bf Rn Rw Ow),
        Tcp.step_clock mem s now = ok (eff', { s with clock := eff' }) ∧
        TcpRowsEquiv mem s0' { s with clock := eff' } ∧
        ∀ r final, Tcp.take_general_with_mtu mem s0' net bytes syns ce eff' deviceMtu = ok (r, final) →
          Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final) :=
    ⟨eff, s0, hclk, heq0, fun r final taken => by
      rw [route, ceSplit, htk]
      exact TcpLayerTakeGeneral.of_run mem
        (toZero r final (TcpLayerTakeGeneral.to_run_with_mtu mem taken))⟩
  -- The general path on the clocked host itself.
  have direct (route : Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu =
        Tcp.take_general_with_mtu mem s net bytes syns ce now deviceMtu) :
      ∃ (eff' : U64) (s0' : Tcp M Bf Rn Rw Ow),
        Tcp.step_clock mem s now = ok (eff', { s with clock := eff' }) ∧
        TcpRowsEquiv mem s0' { s with clock := eff' } ∧
        ∀ r final, Tcp.take_general_with_mtu mem s0' net bytes syns ce eff' deviceMtu = ok (r, final) →
          Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final) :=
    ⟨eff, { s with clock := eff }, hclk, tcpRowsEquiv_refl mem _, fun r final taken => by
      rw [route]
      have same : Tcp.step_clock mem { s with clock := eff } eff = Tcp.step_clock mem s now := by
        rw [hclk]
        exact TcpLayerStepClock.step_clock_at_clock mem rfl
      apply TcpLayerTakeGeneral.of_run_with_mtu mem
      cases TcpLayerTakeGeneral.to_run_with_mtu mem taken with
      | dropped c decode => exact .dropped (same ▸ c) decode
      | ignored c decode seg ignore => exact .ignored (same ▸ c) decode seg ignore
      | kept c decode seg keep found => exact .kept (same ▸ c) decode seg keep found⟩
  have octet := TcpLayerTimeWaitRoute.flags_octet hdec
  obtain ⟨h20, _, _, headerSize, _⟩ := TcpLayerTopCloseArriveUntaken.decode_received_ok_hdr_facts hdec
  obtain ⟨sg, segRead, _⟩ := TcpLayerTopCloseArriveUntaken.seg_of_spec decoded bytes headerSize
  have segFlags : sg.flags = decoded.fields.flags :=
    (TcpLayerArrive.seg_of_facts decoded (Slice.len bytes) sg segRead).2.2.1
  have segOf : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
      arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg' = sg := by
    intro decoded' sg' decode' seg'
    rw [hdec] at decode'
    injection (Result.ok_injective decode') with same
    subst same
    rw [segRead] at seg'
    exact (Result.ok_injective seg').symm
  have long : fictionet_proto_tcp.segment.FIXED_LEN ≤ Slice.len bytes := by
    have fixed : (fictionet_proto_tcp.segment.FIXED_LEN).val = 20 := by
      simp [fictionet_proto_tcp.segment.FIXED_LEN_eq]
    show (fictionet_proto_tcp.segment.FIXED_LEN).val ≤ (Slice.len bytes).val
    rw [fixed, Slice.len_val]; exact h20
  by_cases zero : deviceMtu = 0#u32
  · subst zero
    exact viaCe (by rw [devEq]; exact TcpEffect.Tcp.take_with_mtu_zero mem s net bytes syns ce now)
      (fun _ _ run => run)
  by_cases synClear : decoded.fields.flags &&& arrive.SYN = 0#u8
  · have noSyn : ∀ decoded' sg', fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded') →
        arrive.seg_of decoded' (Slice.len bytes) = ok sg' → sg'.flags &&& arrive.SYN = 0#u8 := by
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg', segFlags]; exact synClear
    have sentEq : s0.cookie_sent_at = s.cookie_sent_at := heq0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have mtuFree (sent : TcpLayerTimeWaitRoute.ConfirmsNone s sg) :
        ∀ r final, TcpLayerTakeGeneral.Run mem s0 net bytes syns ce eff deviceMtu r final →
          TcpLayerTakeGeneral.Run mem s0 net bytes syns ce eff 0#u32 r final := by
      intro r final run
      refine TcpLayerTimeWaitRoute.run_mtu_free mem noSyn ?_ run
      intro decoded' sg' decode' seg'
      rw [segOf decoded' sg' decode' seg']
      unfold TcpLayerTimeWaitRoute.ConfirmsNone; rw [sentEq]; exact sent
    by_cases cookie : s.cookie_sent_at = none
    · exact viaCe
        (TcpEffect.Tcp.take_with_mtu_no_cookie mem s net bytes syns ce now _ long octet synClear cookie)
        (mtuFree (.inl cookie))
    · have sent : s.cookie_sent_at.isSome := Option.ne_none_iff_isSome.mp cookie
      by_cases ack : (decoded.fields.flags &&& (arrive.ACK ||| arrive.RST)) = arrive.ACK
      · cases ce with
        | true =>
          exact direct (by
            rw [devEq]
            exact TcpLayerCookieTakeAck.take_with_mtu_cookie_ack_ce s net bytes syns now deviceMtu
              zero long octet synClear ack sent)
        | false =>
          -- `take` with the device MTU in the stash: the general path at MTU 0 there.
          obtain ⟨eff', s0', hclk', heq', htk'⟩ :=
            TcpLayerTopHandshakeArriveDispatch.take_eq_take_general_of_rows_due (s := stash deviceMtu s)
              now net bytes syns false decoded seg (rowsInv_stash (m := deviceMtu) hrows)
              (fun a r find => hest_due a r ((find_for_stash _ s deviceMtu net _ _).symm.trans find))
              (fun a r find => hdue_ack a r ((find_for_stash _ s deviceMtu net _ _).symm.trans find)) hrec_raw hseg_hdr
          have effEq : eff' = eff := by
            have c1 := hclk
            have c2 := hclk'
            rw [TcpLayerStepClock.step_clock_eq] at c1 c2
            exact (Prod.mk.inj (Library.ok_inj c2)).1.symm.trans (Prod.mk.inj (Library.ok_inj c1)).1
          subst effEq
          have cam : s0'.cookie_ack_mtu = deviceMtu := heq'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have equiv : TcpRowsEquiv mem (stash 0#u32 s0') { s with clock := eff' } := by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, -, h19⟩ :=
              heq'
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
              ackZero.symm, h19⟩
          refine ⟨eff', stash 0#u32 s0', hclk, equiv, fun r final taken => ?_⟩
          have run0 := TcpLayerTakeGeneral.to_run_with_mtu mem taken
          have keepZero : final.cookie_ack_mtu = 0#u32 := run_keep mem run0
          have stashRun := run_unstash mem zero noSyn run0
          have unstash : stash deviceMtu (stash 0#u32 s0') = s0' := by
            show stash deviceMtu s0' = s0'
            rw [← cam]
          rw [unstash] at stashRun
          have taken0 : Tcp.take mem (stash deviceMtu s) net bytes syns now =
              ok (r, stash deviceMtu final) := by
            have e := htk'.trans (TcpLayerTakeGeneral.of_run mem stashRun)
            simpa only [Bool.false_eq_true, ↓reduceIte] using e
          rw [devEq, TcpLayerCookieTakeAck.take_with_mtu_cookie_ack s net bytes syns now deviceMtu zero
            long octet synClear ack sent]
          rw [taken0, bind_ok]
          simp only [uncurry_apply_pair]
          rw [← keepZero]
      · exact viaCe
          (TcpEffect.Tcp.take_with_mtu_cookie_not_ack mem s net bytes syns ce now _ long octet synClear ack)
          (mtuFree (.inr fun bits => ack (by
            rw [← segFlags]; exact TcpLayerTimeWaitRoute.ack_only_of_confirmBits bits)))
  · exact direct (by
      rw [devEq]
      exact TcpEffect.Tcp.take_with_mtu_general mem s net bytes syns ce now deviceMtu zero
        (Or.inr ⟨_, octet, synClear⟩))

/-- `take_with_mtu_route_due` when the segment finds no ESTABLISHED row. -/
theorem take_with_mtu_route {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : TcpProtoSpec.Segment)
    (hRel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hnot_est : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → row.state ≠ .Established)
    (hdue_ack : ∀ at_ row,
      Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port = ok (some at_) →
      SlotSome mem s at_ row → TcpLayerTopHandshakeArriveDispatch.AckFive row.state →
      row.timers.wake.val ≤ max (callTime now) s.clock.val ∧ row.timers.wake < seq.FAR)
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
        urgent := UInt16.ofNat decoded.fields.urgent.val }) :
    ∃ (eff : U64) (s0 : Tcp M Bf Rn Rw Ow),
      Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      ∀ r final, Tcp.take_general_with_mtu mem s0 net bytes syns ce eff deviceMtu = ok (r, final) →
        Tcp.take_with_mtu mem s net bytes syns ce now s.device_mtu = ok (r, final) :=
  take_with_mtu_route_due now net bytes syns ce decoded seg hRel hdec
    (fun at_ row found slot est => absurd est (hnot_est at_ row found slot)) hdue_ack hrec_raw hseg_hdr

end TcpLayerCookieStash
