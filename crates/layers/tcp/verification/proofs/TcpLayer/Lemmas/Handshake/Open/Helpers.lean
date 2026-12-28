import Endpoints
import TcpLayer.Effect.Conn.KarnRttOff
import TcpLayer.Effect.Ring.Clear
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.Trace.CopyIntoFreePreservesLive
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Tcp.BoundOf
import TcpLayer.Effect.Tcp.NetworkOf
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Effect.User.OpenPassive
import TcpLayer.Effect.User.OpenPassiveRefusal
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Conn.IcmpReportNone
import TcpLayer.Effect.Conn.RetransLimitsDefault
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Arrive.ListenAgain

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.OpenPassive` and `TcpHostCall.OpenActive`

Implements two more of the five `MeetsRfc` obligations. Each `OnTime`
comes from its own premise (the old log recoverable at the call's clock), and
each closed incarnation's ACK clause from the new log's own `Recoverable`:
* `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on a `Closed` row with
  `Reset.Owed`, emitting `CallsEv.flushAbort` and preserving `TcpTopRel`.
* `call_open_passive_impl`: complete `CallObl` for `TcpHostCall.OpenPassive`
  (all refusal branches + optional `flush_row_reset` + fresh passive OPEN).
* `call_open_active_impl`: complete `CallObl` for `TcpHostCall.OpenActive`
  (all 7 refusal branches + optional `flush_row_reset` + fresh active OPEN).
-/

/-! The parts, each its own module:

- `TcpLayerTopHandshakeOpenHelpers`: Ends, Bound, Owed, ColdMaskSound and the refusal specs of OPEN
- `TcpLayerTopHandshakeOpenEraseAbort`: eraseFirstAbort list helpers
- `TcpLayerTopHandshakeOpenTsOffset`: the Timestamps offset and TcpTopRel after setting it
- `TcpLayerTopHandshakeOpenFlushReset`: Tcp.flush_row_reset on a CLOSED row with Reset.Owed
- `TcpLayerTopHandshakeOpenPassiveRefused`: OPEN passive refused with the port in use
- `TcpLayerTopHandshakeOpenFreshPassive`: the fresh passive OPEN on a CLOSED slot without a reset
- `TcpLayerTopHandshakeOpenPassive`: the complete CallObl for OpenPassive
- `TcpLayerTopHandshakeOpenFreshActive`: the fresh active OPEN on a CLOSED slot without a reset
- `TcpLayerTopHandshakeOpenActive`: the complete CallObl for OpenActive
-/

/-! # TcpLayerTopHandshakeOpen: Ends, Bound, Owed, ColdMaskSound and the refusal specs of OPEN -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopInv TcpLayerTopAssembly

open TcpLayerTopHandshakeSpecs

open TcpLayerTopHandshakeRowSpecs

open TcpLayerTopHandshakeConnSpecs

open TcpLayerTopHandshakeHostSpecs

open TcpLayerTopHandshakeConnOps

open TcpLayerTopHandshakeArriveBase

open TcpLayerTopHandshakeTrace

open TcpLayerTopHandshakeHostLog



set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeOpen

open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)

/-! ## Pure helpers for `Ends`, `Bound`, `Owed`, `ColdMaskSound`, and `HostReads` cleaning -/

theorem endsToPair_inj {e1 e2 : conn.Ends} (h : endsToPair e1 = endsToPair e2) : e1 = e2 := by
  cases e1 with | mk n1 lp1 rp1 =>
  cases e2 with | mk n2 lp2 rp2 =>
  unfold endsToPair at h
  dsimp only at h
  have hlp : lp1 = lp2 := by
    have := congrArg (fun p => p.localSocket.port) h
    exact (TcpLayerDispatch.u16_ofNat_inj lp1 lp2).mp this
  have hrp : rp1 = rp2 := by
    have := congrArg (fun p => p.remoteSocket.port) h
    exact (TcpLayerDispatch.u16_ofNat_inj rp1 rp2).mp this
  have hn : n1 = n2 := by
    have hla := congrArg (fun p => p.localSocket.address) h
    have hra := congrArg (fun p => p.remoteSocket.address) h
    cases n1 with
    | V4 l1 r1 =>
      cases n2 with
      | V4 l2 r2 =>
        dsimp only at hla hra
        have hl := (TcpLayerDispatch.bv32_inj l1 l2).mp (AddressesRoutes.Address.v4.inj hla)
        have hr := (TcpLayerDispatch.bv32_inj r1 r2).mp (AddressesRoutes.Address.v4.inj hra)
        rw [hl, hr]
      | V6 _ _ => simp at hla
    | V6 l1 r1 =>
      cases n2 with
      | V4 _ _ => simp at hla
      | V6 l2 r2 =>
        dsimp only at hla hra
        have hl := (TcpLayerDispatch.bv128_inj l1 l2).mp (AddressesRoutes.Address.v6.inj hla)
        have hr := (TcpLayerDispatch.bv128_inj r1 r2).mp (AddressesRoutes.Address.v6.inj hra)
        rw [hl, hr]
  rw [hn, hlp, hrp]

theorem boundToAddr_of_bound_of {b : fictionet_interface_streams.tcp.TcpBound} {cb : conn.Bound}
    (h : bound_of b = ok cb) : boundToAddr cb = tcpBoundAddr b := by
  cases b <;> simp only [TcpEffect.bound_of_eq, ok.injEq] at h <;> subst h <;> rfl

theorem network_of_facts {la ra : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} (lp rp : U16)
    (h : network_of la ra = ok (some net)) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    (endsToPair ends).localSocket = ⟨tcpToAddr la, UInt16.ofNat lp.val⟩ ∧
    (endsToPair ends).remoteSocket = ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩ ∧
    HostForm.network (endsToPair ends) = some (netOf net) ∧
    (netOf net).localAddress = tcpToAddr la := by
  cases la with
  | V4 a =>
    cases ra with
    | V4 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩
    | V6 _ => simp [TcpEffect.network_of_eq] at h
  | V6 a =>
    cases ra with
    | V4 _ => simp [TcpEffect.network_of_eq] at h
    | V6 b =>
      simp only [TcpEffect.network_of_eq, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem network_of_spec (la ra : fictionet_core.addresses.Address) :
    ∃ o, network_of la ra = ok o := by
  cases la <;> cases ra <;> simp [TcpEffect.network_of_eq, lift, bind_ok]

def passiveDummyPair (lp : U16) : conn.Bound → Lookup.Pair AddressesRoutes.Address
  | .Any => ⟨⟨.v4 0#32, UInt16.ofNat lp.val⟩, ⟨.v4 0#32, 0⟩⟩
  | .V4 a => ⟨⟨.v4 a.bv, UInt16.ofNat lp.val⟩, ⟨.v4 0#32, 0⟩⟩
  | .V6 a => ⟨⟨.v6 a.bv, UInt16.ofNat lp.val⟩, ⟨.v6 0#128, 0⟩⟩

theorem passiveDummyPair_net (lp : U16) (cb : conn.Bound) :
    ∃ net, HostForm.network (passiveDummyPair lp cb) = some net ∧
      ∀ l, boundToAddr cb = some l → net.localAddress = l := by
  cases cb with
  | Any => exact ⟨.ipv4 0#32 0#32, rfl, fun _ h => by cases h⟩
  | V4 a => exact ⟨.ipv4 a.bv 0#32, rfl, fun l h => by cases h; rfl⟩
  | V6 a => exact ⟨.ipv6 a.bv 0#128, rfl, fun l h => by cases h; rfl⟩

def defaultAgreed : Agreed := { sendMss := 536, rcvShift := 0, sndShift := 0, tsOk := false }

/-- The host's next generation: below `u64::MAX`, `generation + 1` does not
overflow (`Tcp::row_reusable` refuses an OPEN at `u64::MAX`). -/
theorem next_generation_spec {g : U64} (hne : g ≠ core.num.U64.MAX) :
    ∃ g' : U64, g + 1#u64 = ok g' ∧ g'.val = g.val + 1 := by
  have hlt : g.val < U64.max := by
    have hle : g.val ≤ U64.max := by scalar_tac
    have hneq : g.val ≠ U64.max := fun heq => hne (UScalar.eq_of_val_eq (by
      have hm : (core.num.U64.MAX : U64).val = U64.max := by
        simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      omega))
    omega
  obtain ⟨g', hg', hv⟩ := TcpLayerScoreboard.ok_of_spec
    (UScalar.add_spec (x := g) (y := 1#u64) (by scalar_tac))
  exact ⟨g', hg', by rw [hv]; rfl⟩

theorem rowPendingReports_with_enabled {Bf Rn : Type} (r : conn.Conn Bf Rn) (en : conn.ReportSwitch) :
    rowPendingReports { r with settings.reports := en } = rowPendingReports r := rfl

private theorem cold_mask_clear_deferred_tx_rx (m : U8) :
    ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (m.val &&& conn.COLD_TX.val) ∧
    ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (m.val &&& conn.COLD_RX.val) := by
  have htx : conn.COLD_TX = 1#u8 := by simp [conn.COLD_TX_eq]
  have hrx : conn.COLD_RX = 2#u8 := by simp [conn.COLD_RX_eq]
  have hdf : conn.COLD_DEFERRED = 4#u8 := by simp [conn.COLD_DEFERRED_eq]
  constructor
  · rw [htx, hdf]
    change ((m.bv &&& ~~~(4#8)) &&& 1#8).toNat = (m.bv &&& 1#8).toNat
    congr 1; rw [BitVec.and_assoc]
    have h1 : (~~~(4#8) &&& 1#8) = 1#8 := by decide
    rw [h1]
  · rw [hrx, hdf]
    change ((m.bv &&& ~~~(4#8)) &&& 2#8).toNat = (m.bv &&& 2#8).toNat
    congr 1; rw [BitVec.and_assoc]
    have h2 : (~~~(4#8) &&& 2#8) = 2#8 := by decide
    rw [h2]

/-- A passive OPEN of a CLOSED row keeps ISS. -/
theorem open_passive_send_iss {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {port : U16} {bound : conn.Bound}
    {r : core.result.Result Unit user.CallError} {generation : U64}
    (hcl : row.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM row port bound generation = ok (r, row')) :
    row'.send.iss = row.send.iss := by
  simp only [TcpEffect.open_passive_eq, TcpEffect.passiveRow, TcpEffect.open_passive_refusal_eq,
    TcpEffect.openPassiveRefusal] at h
  rw [show row.incarnation.state = .Closed from hcl] at h
  simp only [lift, bind_ok] at h
  rw [TcpEffect.reset_settings_eq, bind_ok] at h
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
  rw [hm, bind_ok, TcpEffect.listen_again_eq, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  rfl

/-- A passive OPEN keeps the ISS, SND.MAX and the count of the initial window, and has no first segment put off. -/
theorem open_passive_first_segments {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {port : U16} {bound : conn.Bound}
    {r : core.result.Result Unit user.CallError} {generation : U64}
    (hcl : row.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM row port bound generation = ok (r, row'))
    (kept : TcpLayerTopInv.InitialNone row.send.iss row.send.max row.send_cold.iw_sent) :
    TcpLayerTopInv.InitialNone row'.send.iss row'.send.max row'.send_cold.iw_sent ∧
      TcpLayerTopInv.DeferredFirst row'.retrans.first_handoff row'.send.una row'.send.max := by
  simp only [TcpEffect.open_passive_eq, TcpEffect.passiveRow, TcpEffect.open_passive_refusal_eq,
    TcpEffect.openPassiveRefusal] at h
  rw [show row.incarnation.state = .Closed from hcl] at h
  simp only [lift, bind_ok] at h
  rw [TcpEffect.reset_settings_eq, bind_ok] at h
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
  rw [hm, bind_ok, TcpEffect.listen_again_eq, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact ⟨kept, fun put => nomatch put⟩

theorem open_passive_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (port : U16) (bound : conn.Bound) (r : core.result.Result Unit user.CallError)
    {generation : U64}
    (hcl : row.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM row port bound generation = ok (r, row')) :
    ColdMaskSound row' ∧
    row'.send.una = row.send.una ∧ row'.send.max = row.send.max ∧
    row'.recv.next = row.recv.next ∧ row'.recv.edge = row.recv.edge ∧
    row'.incarnation.tw_at_far = false ∧
    row'.agreed = row.agreed ∧
    row'.settings = conn.Settings.DEFAULT := by
  simp only [TcpEffect.open_passive_eq, TcpEffect.passiveRow, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal] at h
  rw [show row.incarnation.state = .Closed from hcl] at h
  simp only [lift, bind_ok] at h
  rw [TcpEffect.reset_settings_eq, bind_ok] at h
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { row with orphaned := false }))
  have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
  rw [hm, bind_ok, TcpEffect.listen_again_eq, bind_ok] at h
  have hftw := reopenState_none_spec
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨htx_eq, hrx_eq⟩ := cold_mask_clear_deferred_tx_rx m
  refine ⟨⟨?_, ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro htx
    rw [htx_eq]
    apply hsound.1
    simp only [coldTx, Bool.or_eq_true] at htx ⊢
    rcases htx with (((h1 | h0) | h2) | h3)
    · exact Or.inl (Or.inl (Or.inl h1))
    · simp at h0
    · simp at h2
    · exact Or.inr h3
  · intro hrx
    rw [hrx_eq]
    apply hsound.2
    simp only [coldRx, Bool.or_eq_true] at hrx ⊢
    rcases hrx with ((((((((hr1 | hr2) | hr3) | hr4) | hr5) | hr6) | hr7) | hr8) | hr9) | hr10
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr1))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr2))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr3)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr4))))))
    · simp [hftw] at hr5
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hr6))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hr7)))
    · exact Or.inl (Or.inl (Or.inr hr8))
    · exact Or.inl (Or.inr hr9)
    · exact Or.inr hr10

theorem open_active_extra_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64}
    (hcl : c.state = .Closed)
    (hnext : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT)
    (_href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    ColdMaskSound c' ∧
    rowPendingReports c' = [] ∧
    c'.reports.close = conn.CloseReport.None ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    c'.rtt.rto.val = 1000 ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.keep_alive_from = now ∧
    c'.retrans.retry_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.agreed.send_shift = 0#u8 ∧
    c'.agreed.stamps = conn.Stamps.Off ∧
    c'.keep_alive_owed = conn.KeepAlive.No ∧
    c'.reopen.from_tw = false ∧
    c'.incarnation.tw_at_far = false ∧
    c'.retrans.probe_since = seq.FAR ∧
    c'.has_rx_ack_window = false ∧
    c'.send_cold.urgent_active = false ∧
    c'.probes_unanswered = 0#u8 ∧
    c'.probe_answered = conn.Answered.No ∧
    c'.karn.active = false ∧
    c'.agreed.receive_mss = TcpEffect.deviceMss ends.network 0#u32 ∧
    c'.agreed.ecn = conn.Ecn.Off ∧
    c'.settings = conn.Settings.DEFAULT ∧
    c'.retrans.probe_at = seq.FAR := by
  cases (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | @opened _ s1 _ _ _ _ _ rMss sMss cgRun _ resetSettings _ _ _ _ hs1 mssFor congestionOpened
      refreshColdMask =>
    rw [TcpEffect.reset_settings_eq, TcpEffect.settingsReset] at resetSettings
    obtain rfl := ok_inj resetSettings
    have hs1_facts :
        s1.reports = c.reports ∧
        (RttProofs.config s1.rtt_config).Valid ∧
        s1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
        (RttProofs.tcp s1.rtt).Bounded ∧
        s1.rtt.rto.val = 1000 ∧
        s1.rtt.short_syn_timeout = false ∧
        s1.keep_alive_from = now ∧ s1.retrans.retry_since = now ∧ s1.last_heard = now ∧
        s1.timers.idle = seq.FAR ∧ s1.send.iss = seq.CYCLE ∧
        s1.agreed.send_shift = 0#u8 ∧ s1.agreed.stamps = conn.Stamps.Off ∧
        s1.keep_alive_owed = conn.KeepAlive.No ∧
        s1.retrans.probe_since = seq.FAR ∧
        s1.has_rx_ack_window = false ∧
        s1.send_cold.urgent_active = false ∧
        s1.probes_unanswered = 0#u8 ∧
        s1.probe_answered = conn.Answered.No ∧
        s1.karn.active = false ∧
        s1.agreed.ecn = conn.Ecn.Off ∧ s1.settings = conn.Settings.DEFAULT ∧
        s1.retrans.probe_at = seq.FAR := by
      simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow] at hs1
      obtain ⟨start, urg, hseat, hstartv, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
      have hstart_eq : start = seq.CYCLE :=
        UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
      rw [hseat, bind_ok] at hs1
      simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, TcpEffect.flight_clear_eq,
        bind_ok, TcpEffect.capacity_lawful lw] at hs1
      obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
      rw [hsh, bind_ok] at hs1
      have htc_eq : c.next_rtt_config =
          { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
        rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; rfl
      have htc_cfg : RttProofs.config c.next_rtt_config = RttSpec.Tcp.Config.defaults.val := by
        rw [htc_eq]; rfl
      have htc_val : (RttProofs.config c.next_rtt_config).Valid := by
        rw [htc_cfg]; exact RttSpec.Tcp.Config.defaults.property
      obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec c.next_rtt_config htc_val)
      have hrt_sst : rt.short_syn_timeout = false := by
        unfold fictionet_core.rtt.Tcp.new at hrt; simp only [lift, bind_ok] at hrt
        exact (congrArg fictionet_core.rtt.Tcp.short_syn_timeout (ok_inj hrt)).symm
      rw [hrt, bind_ok] at hs1
      obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
        (by simp [conn.DEFAULT_MSS_V4_eq])
      rw [hcg0, bind_ok] at hs1
      simp only [lift, bind_ok] at hs1
      rw [settle_idle_spec, bind_ok] at hs1
      rw [TcpEffect.start_idle_arm] at hs1
      obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
      rw [harm, bind_ok] at hs1
      have hidle_far : idle1 = seq.FAR := (hcl_far (Or.inl hcl)).2.2
      obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hm1] at hs1
      have hrto_val : rt.rto.val = 1000 := by
        have hr : (RttProofs.tcp rt).rto = (RttProofs.config c.next_rtt_config).initialRto := by
          rw [hrt_eq]; rfl
        have hinit : (RttProofs.config c.next_rtt_config).initialRto = 1000 := by
          rw [htc_cfg]; rfl
        exact hr.trans hinit
      have htc_repr : (RttProofs.config c.next_rtt_config).Representable := by
        rw [htc_cfg]; refine ⟨by decide, by decide, by decide, fun mx hmx => ?_⟩
        simp [RttSpec.Tcp.Config.defaults] at hmx; subst mx; decide
      have hrbnd : (RttProofs.tcp rt).Bounded := by
        rw [hrt_eq]; exact RttSpec.FiniteTcp.initial_bounded ⟨RttProofs.config c.next_rtt_config, htc_val⟩ htc_repr
      obtain rfl := ok_inj hs1
      exact ⟨rfl, htc_val, htc_eq, hrbnd, hrto_val, hrt_sst, rfl, rfl, rfl, hidle_far, hstart_eq,
        rfl, rfl, rfl, rfl, rfl, by simp [conn.SendCold.EMPTY_eq], rfl, rfl,
        congrArg conn.KarnRtt.active conn.KarnRtt.OFF_eq, rfl, rfl, (by rewrite [conn.RetransLimits.DEFAULT_eq]; rfl)⟩
    have hmss : ∃ r_mss s_mss : U64,
        (r_mss, s_mss) = TcpEffect.defaultMssPair ends.network ∧
        s_mss.val ≤ 65535 ∧ r_mss = TcpEffect.deviceMss ends.network 0#u32 := by
      simp only [TcpEffect.defaultMssPair, TcpEffect.deviceMss_zero]
      cases ends.network with
      | V4 _ _ => exact ⟨conn.MSS_V4, conn.DEFAULT_MSS_V4, rfl, by simp [conn.DEFAULT_MSS_V4_eq], rfl⟩
      | V6 _ _ => exact ⟨conn.MSS_V6, conn.DEFAULT_MSS_V6, rfl, by simp [conn.DEFAULT_MSS_V6_eq], rfl⟩
    obtain ⟨r_mss, s_mss, hmss, hsm_le, hrm_le⟩ := hmss
    rw [← hmss] at mssFor
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj mssFor
    obtain ⟨cg, hcg, hcg_mss, -, -, hcg_rec, -, -, -⟩ := congestion_opened_spec _ s1.send.iss .Partial hsm_le
    rw [hcg] at congestionOpened
    obtain rfl := ok_inj congestionOpened
    obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    have hcms := refresh_cold_mask_sound bR bM eR eM _ m hm
    rw [hm] at refreshColdMask
    obtain rfl := ok_inj refreshColdMask
    dsimp only [TcpEffect.synSentRow]
    obtain ⟨_, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23⟩ := hs1_facts
    refine ⟨hcms, by simp [rowPendingReports, conn.IcmpReport.NONE_eq], rfl, f2, f3, f4, f5, f6,
      f7, f8, f9, f10, ?_, f12, f13, f14, rfl, rfl, f15, f16, f17, f18, f19, f20, hrm_le, f21, f22, f23⟩
    refine ⟨by rw [hcg_mss]; exact hsm_le, ?_, ?_⟩
    · rw [hcg_rec, f11]
    · rw [hcg_rec, f11]; simp [seq.CYCLE_eq, seq.LIMIT_eq]

theorem open_active_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.next_rtt_config = c.next_rtt_config := by
  cases (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | @opened _ s1 _ _ _ _ _ _ _ _ _ resetSettings _ _ _ _ hs1 _ _ refreshColdMask =>
    rw [TcpEffect.reset_settings_eq] at resetSettings
    obtain rfl := ok_inj resetSettings
    obtain ⟨_, hrcm0, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hrcm0] at refreshColdMask
    obtain rfl := ok_inj refreshColdMask
    match (TcpEffect.start_sending_effect bR bM eR eM _ _).mp hs1 with
    | .started (settled := settled) (seatIss := hseat) (settleIdle := hsettle)
        (startIdle := hidle) (refreshColdMask := hrcm) .. =>
      obtain ⟨_, hrcm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
      rw [hrcm1] at hrcm
      obtain rfl := ok_inj hrcm
      rw [TcpEffect.start_idle_arm] at hidle
      obtain ⟨_, _, _, _, harm, -⟩ := arm_idle_spec bR bM eR eM (TcpEffect.startedRow settled)
      rw [harm] at hidle
      obtain rfl := ok_inj hidle
      rw [settle_idle_spec] at hsettle
      obtain rfl := ok_inj hsettle
      obtain ⟨_, _, hseat', -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
      rw [hseat'] at hseat
      exact (congrArg (fun row : conn.Conn B E => row.next_rtt_config) (ok_inj hseat)).symm

theorem open_passive_next_rtt_config {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {port : U16} {bound : conn.Bound} {generation : U64}
    {r : core.result.Result Unit user.CallError}
    (hcl : c.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM c port bound generation = ok (r, c')) :
    c'.next_rtt_config = c.next_rtt_config := by
  simp only [TcpEffect.open_passive_eq, TcpEffect.passiveRow, TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal] at h
  rw [show c.incarnation.state = .Closed from hcl] at h
  simp only [lift, bind_ok] at h
  rw [TcpEffect.reset_settings_eq, bind_ok] at h
  obtain ⟨_, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM
    (TcpEffect.passiveInitialState (TcpEffect.settingsReset { c with orphaned := false }))
  rw [hm, bind_ok, TcpEffect.listen_again_eq, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  rfl

theorem open_active_invalid_ack_at {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64) {generation : U64}
    (h : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.incarnation.recv_cold.invalid_ack_at = seq.FAR := by
  match (TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mp h with
  | .opened (startSending := sending) (refreshColdMask := refresh) .. =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ _ refresh
    have initial := TcpEffect.start_sending_invalid_ack_at bR bM eR eM sending
    exact initial

theorem open_passive_refusal_spec {B E : Type} (c : conn.Conn B E) :
    ∃ o, user.Conn.open_passive_refusal c = ok o ∧
      (o = none → c.state = .Closed) ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  simp only [TcpEffect.open_passive_refusal_eq, TcpEffect.openPassiveRefusal]
  cases hst : c.incarnation.state with
  | Closed => exact ⟨none, rfl, (fun _ => hst), (fun _ h => by cases h)⟩
  | Listen => exact ⟨some .RemoteSocketUnspecified, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨some .ConnectionAlreadyExists, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩

theorem open_active_refusal_spec {B E : Type} (c : conn.Conn B E) (ends : conn.Ends) :
    ∃ o, user.Conn.open_active_refusal c ends = ok o ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  refine ⟨_, TcpEffect.open_active_refusal_eq c ends, ?_⟩
  unfold TcpEffect.openActiveRefusal
  cases c.incarnation.state <;> simp
  all_goals split <;> simp

end TcpLayerTopHandshakeOpen
