import TcpLayerTopHandshakeArriveBase
import TcpLayerTopHandshakeConnOps
import TcpLayerTopHandshakeStatusSet
import TcpLayerTopHandshakeOnTime
import TcpLayerTopHandshakeOpenListen
import TcpLayerTopDataRelOnTime
import Entropy

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.OpenPassive` and `TcpHostCall.OpenActive`

Implements two more of the five `Phase1Handshake` obligations. Each `OnTime`
comes from its own premise (the old log recoverable at the call's clock), and
each closed incarnation's ACK clause from the new log's own `Recoverable`:
* `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on a `Closed` row with
  `Reset.Owed`, emitting `CallsEv.flushAbort` and preserving `TcpTopRel`.
* `call_open_passive_refused_port_in_use`: `PortInUse` refusal emitting
  `HostEv.refused ... .portInUse`.
* `call_open_passive_impl`: complete `CallObl` for `TcpHostCall.OpenPassive`
  (all refusal branches + optional `flush_row_reset` + fresh passive OPEN).
* `call_open_active_impl`: complete `CallObl` for `TcpHostCall.OpenActive`
  (all 7 refusal branches + optional `flush_row_reset` + fresh active OPEN).
-/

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
open TcpLayerTopHandshakeOnTime
open TcpLayerTopHandshakeStatusSet

set_option autoImplicit false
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
  cases b <;> simp only [bound_of, ok.injEq] at h <;> subst h <;> rfl

theorem bounds_overlap_symm (a b : conn.Bound) : bounds_overlap a b = bounds_overlap b a := by
  cases a <;> cases b <;> simp [bounds_overlap, eq_comm]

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
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩
    | V6 _ => simp [network_of] at h
  | V6 a =>
    cases ra with
    | V4 _ => simp [network_of] at h
    | V6 b =>
      simp only [network_of, lift, bind_ok, ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem network_of_spec (la ra : fictionet_core.addresses.Address) :
    ∃ o, network_of la ra = ok o := by
  cases la <;> cases ra <;> simp [network_of, lift, bind_ok]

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

theorem wrapping_add_one_of_ne_max (g : U64) (hne : g ≠ core.num.U64.MAX) :
    (core.num.U64.wrapping_add g 1#u64).val = g.val + 1 := by
  have hlt : g.val < U64.max := by
    have hle : g.val ≤ U64.max := by scalar_tac
    have hneq : g.val ≠ U64.max := fun heq => hne (UScalar.eq_of_val_eq (by
      have hm : (core.num.U64.MAX : U64).val = U64.max := by
        simp [core.num.U64.MAX, U64.max_eq, U64.rMax]
      omega))
    omega
  have hwrap : (core.num.U64.wrapping_add g 1#u64).val = (g.val + 1) % 2 ^ 64 := by
    have h : (core.num.U64.wrapping_add g 1#u64).val = ((g.bv : BitVec 64) + (1#64 : BitVec 64)).toNat := rfl
    rw [h, BitVec.toNat_add]
    rfl
  have hmax : U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; norm_num
  rw [hwrap]
  exact Nat.mod_eq_of_lt (by omega)

theorem rowPendingReports_with_enabled {Bf Rn : Type} (r : conn.Conn Bf Rn) (en : conn.ReportSwitch) :
    rowPendingReports { r with settings.reports := en } = rowPendingReports r := rfl

private theorem cold_mask_clear_deferred_tx_rx (m : U8) :
    ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) = (m.val &&& conn.COLD_TX.val) ∧
    ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) = (m.val &&& conn.COLD_RX.val) := by
  have htx : conn.COLD_TX = 1#u8 := by simp [conn.COLD_TX]
  have hrx : conn.COLD_RX = 2#u8 := by simp [conn.COLD_RX]
  have hdf : conn.COLD_DEFERRED = 4#u8 := by simp [conn.COLD_DEFERRED]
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

theorem open_passive_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E) (port : U16) (bound : conn.Bound) (r : core.result.Result Unit user.CallError)
    (hcl : row.state = .Closed)
    (h : user.Conn.open_passive bR bM eR eM row port bound = ok (r, row')) :
    ColdMaskSound row' ∧
    row'.send.una = row.send.una ∧ row'.send.max = row.send.max ∧
    row'.recv.next = row.recv.next ∧ row'.recv.edge = row.recv.edge ∧
    row'.incarnation.tw_at_far = false ∧
    row'.agreed = row.agreed ∧
    row'.settings = conn.Settings.DEFAULT := by
  unfold user.Conn.open_passive user.Conn.open_passive_refusal at h
  rw [show row.incarnation.state = .Closed from hcl] at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, -⟩ := reset_settings_spec bR bM eR eM row
  have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
  rw [hm, bind_ok] at h
  have hftw := reopenState_none_spec
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear at h
  simp only [lift, bind_ok] at h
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
    (c c' : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (hcl : c.state = .Closed)
    (href : user.Conn.open_active_refusal c ends = ok none)
    (h : user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c')) :
    ColdMaskSound c' ∧
    rowPendingReports c' = [] ∧
    c'.reports.close = conn.CloseReport.None ∧
    (RttProofs.config c'.rtt_config).Valid ∧
    c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    c'.rtt.rto.val = 1000 ∧
    c'.rtt.short_syn_timeout = false ∧
    c'.keep_alive_from = now ∧
    c'.outstanding_since = now ∧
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
    c'.agreed.receive_mss.val + 20 ≤ 1480 ∧
    c'.agreed.ecn = conn.Ecn.Off ∧
    c'.settings = conn.Settings.DEFAULT := by
  unfold user.Conn.open_active at h
  rw [href, bind_ok] at h
  obtain ⟨m0, hres, -⟩ := reset_settings_spec bR bM eR eM c
  rw [hres, bind_ok] at h
  obtain ⟨pc, hpc, -⟩ := pseudo_const_spec ends.network
  rw [hpc, bind_ok] at h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv h
  obtain ⟨i4, hi4, h⟩ := bind_ok_inv h
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  rw [hml, bind_ok] at h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1_facts :
      s1.reports = c.reports ∧
      (RttProofs.config s1.rtt_config).Valid ∧
      s1.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
      (RttProofs.tcp s1.rtt).Bounded ∧
      s1.rtt.rto.val = 1000 ∧
      s1.rtt.short_syn_timeout = false ∧
      s1.keep_alive_from = now ∧ s1.outstanding_since = now ∧ s1.last_heard = now ∧
      s1.timers.idle = seq.FAR ∧ s1.send.iss = seq.CYCLE ∧
      s1.agreed.send_shift = 0#u8 ∧ s1.agreed.stamps = conn.Stamps.Off ∧
      s1.keep_alive_owed = conn.KeepAlive.No ∧
      s1.retrans.probe_since = seq.FAR ∧
      s1.has_rx_ack_window = false ∧
      s1.send_cold.urgent_active = false ∧
      s1.probes_unanswered = 0#u8 ∧
      s1.probe_answered = conn.Answered.No ∧
      s1.karn.active = false ∧
      s1.agreed.ecn = conn.Ecn.Off ∧ s1.settings = conn.Settings.DEFAULT := by
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, urg, hseat, hstartv, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    have hstart_eq : start = seq.CYCLE :=
      UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
    rw [hseat, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
    rw [hsh, bind_ok] at hs1
    obtain ⟨tc, htc, htc_cfg⟩ := ok_of_spec RttProofs.config_default_spec
    have htc_val : (RttProofs.config tc).Valid := by
      rw [htc_cfg]; simp [RttSpec.Tcp.Config.Valid]
    have htc_eq : tc = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := by
      unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default at htc
      exact (ok_inj htc).symm
    obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec tc htc_val)
    have hrt_sst : rt.short_syn_timeout = false := by
      unfold fictionet_core.rtt.Tcp.new at hrt; simp only [lift, bind_ok] at hrt
      exact (congrArg fictionet_core.rtt.Tcp.short_syn_timeout (ok_inj hrt)).symm
    rw [htc, bind_ok, hrt, bind_ok] at hs1
    obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4])
    rw [hcg0, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    rw [settle_idle_spec, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
    rw [harm, bind_ok] at hs1
    have hidle_far : idle1 = seq.FAR := (hcl_far (Or.inl hcl)).2.2
    obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm1] at hs1
    have hrto_val : rt.rto.val = 1000 := by
      have hr : (RttProofs.tcp rt).rto = (RttProofs.config tc).initialRto := by
        rw [hrt_eq]; rfl
      have hinit : (RttProofs.config tc).initialRto = 1000 := by
        rw [htc_cfg]
      exact hr.trans hinit
    have htc_repr : (RttProofs.config tc).Representable := by
      rw [htc_cfg]; simp [RttSpec.Tcp.Config.Representable, RttSpec.clockLimit]
    have hrbnd : (RttProofs.tcp rt).Bounded := by
      rw [hrt_eq]; exact RttSpec.FiniteTcp.initial_bounded ⟨RttProofs.config tc, htc_val⟩ htc_repr
    obtain rfl := ok_inj hs1
    exact ⟨rfl, htc_val, htc_eq, hrbnd, hrto_val, hrt_sst, rfl, rfl, rfl, hidle_far, hstart_eq,
      rfl, rfl, rfl, rfl, rfl, by simp [conn.SendCold.EMPTY], rfl, rfl, rfl, rfl, rfl⟩
  have hmss : ∃ r_mss s_mss : U64,
      user.Conn.mss_for bR bM eR eM ends.network = ok (r_mss, s_mss) ∧
      s_mss.val ≤ 65535 ∧ r_mss.val + 20 ≤ 1480 := by
    unfold user.Conn.mss_for
    cases ends.network with
    | V4 _ _ => exact ⟨conn.MSS_V4, conn.DEFAULT_MSS_V4, rfl, by simp [conn.DEFAULT_MSS_V4], by simp [conn.MSS_V4]⟩
    | V6 _ _ => exact ⟨conn.MSS_V6, conn.DEFAULT_MSS_V6, rfl, by simp [conn.DEFAULT_MSS_V6], by simp [conn.MSS_V6]⟩
  obtain ⟨r_mss, s_mss, hmss, hsm_le, hrm_le⟩ := hmss
  rw [hmss, bind_ok, uncurry_apply_pair] at h
  obtain ⟨cg, hcg, hcg_mss, -, -, hcg_rec, -, -, -⟩ := congestion_opened_spec s_mss s1.send.iss .Partial hsm_le
  rw [hcg, bind_ok] at h
  have hrs_ftw := reopenState_none_spec
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  have hcms := refresh_cold_mask_sound bR bM eR eM _ m hm
  rw [hm, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  dsimp only
  obtain ⟨_, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, f21, f22⟩ := hs1_facts
  refine ⟨hcms, by simp [rowPendingReports, conn.IcmpReport.NONE], rfl, f2, f3, f4, f5, f6,
    f7, f8, f9, f10, ?_, f12, f13, f14, hrs_ftw, rfl, f15, f16, f17, f18, f19, f20, hrm_le, f21, f22⟩
  refine ⟨by rw [hcg_mss]; exact hsm_le, ?_, ?_⟩
  · rw [hcg_rec, f11]
  · rw [hcg_rec, f11]; simp [seq.CYCLE, seq.LIMIT]

theorem open_passive_refusal_spec {B E : Type} (c : conn.Conn B E) :
    ∃ o, user.Conn.open_passive_refusal c = ok o ∧
      (o = none → c.state = .Closed) ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  unfold user.Conn.open_passive_refusal
  cases hst : c.incarnation.state with
  | Closed => exact ⟨none, rfl, (fun _ => hst), (fun _ h => by cases h)⟩
  | Listen => exact ⟨some .RemoteSocketUnspecified, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨some .ConnectionAlreadyExists, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩

theorem open_active_refusal_spec {B E : Type} (c : conn.Conn B E) (ends : conn.Ends) :
    ∃ o, user.Conn.open_active_refusal c ends = ok o ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  unfold user.Conn.open_active_refusal
  cases hst : c.incarnation.state with
  | Closed | Listen =>
    simp only [bind_ok, ↓reduceIte]
    rw [unspecified_remote_eq ends.network, bind_ok]
    have hinv : user.invalid_remote ends.network = ok (netOf ends.network).remoteGroup := by
      rw [TcpLayerUser.invalid_remote_eq ends.network]; cases ends.network <;> rfl
    cases (netOf ends.network).remoteUnspecified with
    | true => exact ⟨some .RemoteSocketUnspecified, by simp, (fun e h => by cases h; simp)⟩
    | false =>
      by_cases hp : ends.remote_port = 0#u16
      · exact ⟨some .RemoteSocketUnspecified, by simp [hp], (fun e h => by cases h; simp)⟩
      · rw [hinv]
        cases (netOf ends.network).remoteGroup with
        | true => exact ⟨some .InvalidRemote, by simp [hp], (fun e h => by cases h; simp)⟩
        | false => exact ⟨none, by simp [hp], (fun _ h => by cases h)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨some .ConnectionAlreadyExists, by simp, (fun e h => by cases h; simp)⟩

/-! ## `eraseFirstAbort` list helpers for `step_flush_row_reset_owed` -/

private theorem find?_of_mem_nodup {α : Type} (xs : List (Nat × α)) (nm : Nat) (v : α)
    (hnd : (xs.map Prod.fst).Nodup) (hmem : (nm, v) ∈ xs) :
    xs.find? (fun p => p.1 == nm) = some (nm, v) := by
  induction xs with
  | nil => cases hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hr
    · simp
    · have hne : p.1 ≠ nm := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(nm, v), hr, rfl⟩)
      have hbf : (p.1 == nm) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.find?_cons, hbf]
      exact ih hnd.2 hr

private theorem mem_eraseFirstAbort_iff (xs : List (Nat × QueuedReply)) (nm : Nat)
    (hnd : (xs.map Prod.fst).Nodup) (q : Nat × QueuedReply) :
    q ∈ eraseFirstAbort nm xs ↔ q ∈ xs ∧ q.1 ≠ nm := by
  induction xs with
  | nil => simp [eraseFirstAbort]
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases hpe : p.1 = nm
    · simp only [beq_iff_eq, hpe, ↓reduceIte]
      constructor
      · intro hq
        refine ⟨List.mem_cons_of_mem _ hq, fun hqn => hnd.1 ?_⟩
        rw [hpe]; exact List.mem_map.mpr ⟨q, hq, hqn⟩
      · rintro ⟨hq, hne⟩
        rcases List.mem_cons.mp hq with rfl | hr
        · exact False.elim (hne hpe)
        · exact hr
    · simp only [beq_iff_eq, hpe, ↓reduceIte, List.mem_cons]
      rw [ih hnd.2]
      constructor
      · rintro (rfl | ⟨hr, hne⟩)
        · exact ⟨Or.inl rfl, hpe⟩
        · exact ⟨Or.inr hr, hne⟩
      · rintro ⟨rfl | hr, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, hne⟩

private theorem nodup_eraseFirstAbort (xs : List (Nat × QueuedReply)) (nm : Nat)
    (hnd : (xs.map Prod.fst).Nodup) :
    ((eraseFirstAbort nm xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    unfold eraseFirstAbort
    by_cases hpe : p.1 = nm
    · simp only [beq_iff_eq, hpe, ↓reduceIte]; exact hnd.2
    · simp only [beq_iff_eq, hpe, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨q, hq, hqf⟩ := List.mem_map.mp hmem
      have hqr := ((mem_eraseFirstAbort_iff rest nm hnd.2 q).mp hq).1
      exact List.mem_map.mpr ⟨q, hqr, hqf⟩

private theorem put_address_ok (out : Std.Array U8 40#usize) (pos : Usize)
    (addr : fictionet_core.addresses.Address)
    (hpos : pos.val + (match addr with | .V4 _ => 5 | .V6 _ => 17) ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_address out pos addr = ok (pos', out') ∧
      pos'.val = pos.val + (match addr with | .V4 _ => 5 | .V6 _ => 17) := by
  cases addr with
  | V4 a =>
    have hpos' : pos.val + 5 ≤ 40 := hpos
    have hloop : ∀ k (o : Std.Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
        ∃ o', fictionet_core.endpoints.put_address_loop0 o pos a i = ok o' := by
      intro k; induction k with
      | zero =>
        intro o i hk
        unfold fictionet_core.endpoints.put_address_loop0; rw [loop]
        unfold fictionet_core.endpoints.put_address_loop0.body
        have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
        simp [hnot]
      | succ k ih =>
        intro o i hk
        unfold fictionet_core.endpoints.put_address_loop0; rw [loop]
        unfold fictionet_core.endpoints.put_address_loop0.body
        by_cases hlt : i < 4#usize
        · have hlt_v : i.val < 4 := hlt
          have hb : (do
              let i1 ← Std.Array.index_usize a i
              let i2 ← pos + 1#usize
              let i3 ← i2 + i
              let a1 ← Std.Array.update o i3 i1
              let i4 ← i + 1#usize
              (ok (ControlFlow.cont (a1, i4)) :
                Result (ControlFlow ((Std.Array U8 40#usize) × Usize) (Std.Array U8 40#usize))))
              ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
            step*
          obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
          simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
          exact ih o' i' (by omega)
        · simp [hlt]
    unfold fictionet_core.endpoints.put_address; dsimp only
    obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec out pos 4#u8 (by simp; omega))
    obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
    rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
    exact ⟨p1, o1, rfl, by simpa using hp1v⟩
  | V6 a =>
    have hpos' : pos.val + 17 ≤ 40 := hpos
    have hloop : ∀ k (o : Std.Array U8 40#usize) (i : Usize), 16 - i.val ≤ k →
        ∃ o', fictionet_core.endpoints.put_address_loop1 o pos a i = ok o' := by
      intro k; induction k with
      | zero =>
        intro o i hk
        unfold fictionet_core.endpoints.put_address_loop1; rw [loop]
        unfold fictionet_core.endpoints.put_address_loop1.body
        have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
        simp [hnot]
      | succ k ih =>
        intro o i hk
        unfold fictionet_core.endpoints.put_address_loop1; rw [loop]
        unfold fictionet_core.endpoints.put_address_loop1.body
        by_cases hlt : i < 16#usize
        · have hlt_v : i.val < 16 := hlt
          have hb : (do
              let i1 ← Std.Array.index_usize a i
              let i2 ← pos + 1#usize
              let i3 ← i2 + i
              let a1 ← Std.Array.update o i3 i1
              let i4 ← i + 1#usize
              (ok (ControlFlow.cont (a1, i4)) :
                Result (ControlFlow ((Std.Array U8 40#usize) × Usize) (Std.Array U8 40#usize))))
              ⦃ r => ∃ o' i', r = ControlFlow.cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
            step*
          obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
          simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
          exact ih o' i' (by omega)
        · simp [hlt]
    unfold fictionet_core.endpoints.put_address; dsimp only
    obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec out pos 16#u8 (by simp; omega))
    obtain ⟨o1, ho1⟩ := hloop 16 a1 0#usize (by decide)
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 17#usize) (by scalar_tac))
    rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
    exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_port_ok (out : Std.Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    ∃ pos' out', fictionet_core.endpoints.put_port out pos port = ok (pos', out') ∧
      pos'.val = pos.val + 2 := by
  unfold fictionet_core.endpoints.put_port
  have hb : (do
      let i ← lift (UScalar.cast .U8 port)
      let out1 ← Std.Array.update out pos i
      let i1 ← port >>> 8#i32
      let i2 ← pos + 1#usize
      let i3 ← lift (UScalar.cast .U8 i1)
      let out2 ← Std.Array.update out1 i2 i3
      let i4 ← pos + 2#usize
      ok (i4, out2)) ⦃ r => r.1.val = pos.val + 2 ⦄ := by
    step*
  obtain ⟨⟨p1, out2⟩, hr, hp1⟩ := ok_of_spec hb
  exact ⟨p1, out2, hr, hp1⟩

private theorem prf_short_ok (key : Std.Array U8 32#usize) (msg : Slice U8) (hlen : msg.length < 40) :
    ∃ a, fictionet_core.endpoints.prf
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () key msg = ok a := by
  let lenU : Usize := Slice.len msg
  have hlenU : lenU.val = msg.length := by simp [lenU]
  have hl0 : ∀ k (pad : Std.Array U8 48#usize) (o : Usize), 8 - o.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop0 lenU pad o = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      have hnot : ¬ (o < 8#usize) := by intro h; have : o.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad o hk
      unfold fictionet_core.endpoints.prf_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop0.body
      by_cases hlt : o < 8#usize
      · have hlt_v : o.val < 8 := hlt
        have hb : (do
            let i ← lift (UScalar.cast .U64 lenU)
            let i1 ← 8#usize * o
            let i2 ← i >>> i1
            let i3 ← lift (UScalar.cast .U8 i2)
            let a ← Std.Array.update pad o i3
            let octet1 ← o + 1#usize
            (ok (ControlFlow.cont (a, octet1)) :
              Result (ControlFlow ((Std.Array U8 48#usize) × Usize) (Std.Array U8 48#usize))))
            ⦃ r => ∃ p' o', r = ControlFlow.cont (p', o') ∧ o'.val = o.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', o', hr_eq, ho'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' o' (by omega)
      · simp [hlt]
  have hl1 : ∀ k (pad : Std.Array U8 48#usize) (pos : Usize), lenU.val - pos.val ≤ k →
      ∃ p', fictionet_core.endpoints.prf_loop1 msg lenU pad pos = ok p' := by
    intro k; induction k with
    | zero =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      have hnot : ¬ (pos < lenU) := by intro h; have : pos.val < lenU.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro pad pos hk
      unfold fictionet_core.endpoints.prf_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop1.body
      by_cases hlt : pos < lenU
      · have hlt_v : pos.val < lenU.val := hlt
        have hb : (do
            let i ← Slice.index_usize msg pos
            let i1 ← 8#usize + pos
            let a ← Std.Array.update pad i1 i
            let at1 ← pos + 1#usize
            (ok (ControlFlow.cont (a, at1)) :
              Result (ControlFlow ((Std.Array U8 48#usize) × Usize) (Std.Array U8 48#usize))))
            ⦃ r => ∃ p' pos', r = ControlFlow.cont (p', pos') ∧ pos'.val = pos.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, p', pos', hr_eq, hpos'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih p' pos' (by omega)
      · simp [hlt]
  have hl20 : ∀ (pad : Std.Array U8 48#usize) (done1 : Usize), done1.val < 6 →
      ∀ k (word : U64) (shift : Usize), 8 - shift.val ≤ k →
        ∃ w', fictionet_core.endpoints.prf_loop2_loop0 pad done1 word shift = ok w' := by
    intro pad done1 hdone k; induction k with
    | zero =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      have hnot : ¬ (shift < 8#usize) := by intro h; have : shift.val < 8 := h; omega
      simp [hnot]
    | succ k ih =>
      intro word shift hk
      unfold fictionet_core.endpoints.prf_loop2_loop0; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop0.body
      by_cases hlt : shift < 8#usize
      · have hlt_v : shift.val < 8 := hlt
        have hb : (do
            let i ← 8#usize * done1
            let i1 ← i + shift
            let i2 ← Std.Array.index_usize pad i1
            let i3 ← lift (core.convert.num.FromU64U8.from i2)
            let i4 ← 8#usize * shift
            let i5 ← i3 <<< i4
            let word1 ← lift (word ||| i5)
            let shift1 ← shift + 1#usize
            (ok (ControlFlow.cont (word1, shift1)) :
              Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ w' s', r = ControlFlow.cont (w', s') ∧ s'.val = shift.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, w', s', hr_eq, hs'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih w' s' (by omega)
      · simp [hlt]
  have hl21 : ∀ (blk : Std.Array U8 64#usize) k (st : Std.Array U8 32#usize) (c : Usize), 32 - c.val ≤ k →
      ∃ st', fictionet_core.endpoints.prf_loop2_loop1 st blk c = ok st' := by
    intro blk k; induction k with
    | zero =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      have hnot : ¬ (c < 32#usize) := by intro h; have : c.val < 32 := h; omega
      simp [hnot]
    | succ k ih =>
      intro st c hk
      unfold fictionet_core.endpoints.prf_loop2_loop1; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2_loop1.body
      by_cases hlt : c < 32#usize
      · have hlt_v : c.val < 32 := hlt
        have hb : (do
            let i ← Std.Array.index_usize blk c
            let a ← Std.Array.update st c i
            let copied1 ← c + 1#usize
            (ok (ControlFlow.cont (a, copied1)) :
              Result (ControlFlow ((Std.Array U8 32#usize) × Usize) (Std.Array U8 32#usize))))
            ⦃ r => ∃ s' c', r = ControlFlow.cont (s', c') ∧ c'.val = c.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, s', c', hr_eq, hc'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih s' c' (by omega)
      · simp [hlt]
  have hl2 : ∀ (pad : Std.Array U8 48#usize) (words : Usize), words.val ≤ 6 →
      ∀ k (st : Std.Array U8 32#usize) (d : Usize), words.val - d.val ≤ k →
        ∃ st', fictionet_core.endpoints.prf_loop2
          fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () pad words st d = ok st' := by
    intro pad words hwords k; induction k with
    | zero =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      have hnot : ¬ (d < words) := by intro h; have : d.val < words.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro st d hk
      unfold fictionet_core.endpoints.prf_loop2; rw [loop]
      unfold fictionet_core.endpoints.prf_loop2.body
      by_cases hlt : d < words
      · have hlt_v : d.val < words.val := hlt
        obtain ⟨w, hw⟩ := hl20 pad d (by omega) 8 0#u64 0#usize (by decide)
        obtain ⟨blk, hblk, -⟩ := EntropyProofs.chacha20_block_spec st w
        obtain ⟨st1, hst1⟩ := hl21 blk 32 st 0#usize (by decide)
        obtain ⟨d2, hd2, hd2v⟩ := ok_of_spec (UScalar.add_spec (x := d) (y := 1#usize) (by scalar_tac))
        have h1 : (1#usize : Usize).val = 1 := rfl
        simp only [hlt, ↓reduceIte, hw, bind_ok]
        rw [show fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator.block () st w = ok blk from hblk,
          bind_ok, hst1, bind_ok, hd2, bind_ok]
        simp only [bind_ok]
        exact ih st1 d2 (by omega)
      · simp [hlt]
  unfold fictionet_core.endpoints.prf fictionet_core.endpoints.PRF_MESSAGE
  have hlt40 : lenU < 40#usize := (UScalar.lt_equiv _ _).mpr (by simpa [hlenU] using hlen)
  change ∃ a, (do
    let length ← if lenU < 40#usize then ok lenU else ok 40#usize
    let padded := Std.Array.repeat 48#usize 0#u8
    let padded1 ← fictionet_core.endpoints.prf_loop0 length padded 0#usize
    let padded2 ← fictionet_core.endpoints.prf_loop1 msg length padded1 0#usize
    let i1 ← 8#usize + length
    let words ← core.num.Usize.div_ceil i1 8#usize
    fictionet_core.endpoints.prf_loop2
      fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator () padded2 words key 0#usize) = ok a
  simp only [hlt40, ↓reduceIte, bind_ok]
  obtain ⟨p1, hp1⟩ := hl0 8 (Std.Array.repeat 48#usize 0#u8) 0#usize (by decide)
  rw [hp1, bind_ok]
  obtain ⟨p2, hp2⟩ := hl1 lenU.val p1 0#usize (by omega)
  rw [hp2, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := lenU) (by scalar_tac))
  rw [hi1, bind_ok]
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (UScalar.div_ceil.spec i1 8#usize (by decide))
  have hw_le : w.val ≤ 6 := by
    have h8 : (8#usize : Usize).val = 8 := rfl
    have hi1_le : i1.val ≤ 47 := by omega
    rw [hwv, h8]
    change (i1.val + 8 - 1) / 8 ≤ 6
    omega
  rw [show core.num.Usize.div_ceil i1 8#usize = ok w by rw [core.num.Usize.div_ceil, hw], bind_ok]
  exact hl2 p2 w hw_le w.val key 0#usize (by omega)

theorem ts_offset_spec (key : Std.Array U8 32#usize) (ends : conn.Ends) :
    ∃ v, ts_offset key ends = ok v ∧
      v.val = (tcpTsOffset key
        (match ends.network with
         | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
         | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv)
        (UInt16.ofNat ends.local_port.val)
        (UInt16.ofNat ends.remote_port.val)) % 4294967296 := by
  unfold ts_offset
  obtain ⟨k0, hk0, -⟩ := ok_of_spec (Std.Array.index_usize_spec key 0#usize (by scalar_tac))
  obtain ⟨key1, hkey1, -⟩ := ok_of_spec (Std.Array.update_spec key 0#usize (k0 ^^^ 84#u8) (by scalar_tac))
  obtain ⟨k1, hk1, -⟩ := ok_of_spec (Std.Array.index_usize_spec key1 1#usize (by scalar_tac))
  obtain ⟨key2, hkey2, -⟩ := ok_of_spec (Std.Array.update_spec key1 1#usize (k1 ^^^ 83#u8) (by scalar_tac))
  rw [hk0, bind_ok]; simp only [lift, bind_ok]
  rw [hkey1, bind_ok, hk1, bind_ok, hkey2, bind_ok]
  have htk : tcpTsKey key = key2 := by
    unfold tcpTsKey
    have h0 : ∃ b0, key.index_usize 0#usize = ok b0 := ⟨k0, hk0⟩
    rw [dite_eq_left h0]
    have hb0 : Classical.choose h0 = k0 := ok_inj ((Classical.choose_spec h0).symm.trans hk0)
    rw [hb0]
    have h1 : ∃ k1', key.update 0#usize (k0 ^^^ 84#u8) = ok k1' := ⟨key1, hkey1⟩
    rw [dite_eq_left h1]
    have hk1' : Classical.choose h1 = key1 := ok_inj ((Classical.choose_spec h1).symm.trans hkey1)
    rw [hk1']
    have h2 : ∃ b1, key1.index_usize 1#usize = ok b1 := ⟨k1, hk1⟩
    rw [dite_eq_left h2]
    have hb1 : Classical.choose h2 = k1 := ok_inj ((Classical.choose_spec h2).symm.trans hk1)
    rw [hb1]
    have h3 : ∃ k2', key1.update 1#usize (k1 ^^^ 83#u8) = ok k2' := ⟨key2, hkey2⟩
    rw [dite_eq_left h3]
    exact ok_inj ((Classical.choose_spec h3).symm.trans hkey2)
  have hu16 : ∀ p : U16, (UScalar.mk (UInt16.ofNat p.val).toBitVec : U16) = p := fun p => by
    apply UScalar.eq_of_val_eq
    have hp : p.val < 65536 := by scalar_tac
    exact Nat.mod_eq_of_lt hp
  have hrun : ∀ (a b : fictionet_core.addresses.Address),
      (match a with | .V4 _ => 5 | .V6 _ => 17) + 2 +
        (match b with | .V4 _ => 5 | .V6 _ => 17) + 2 < 40 →
      ∃ v, fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        key2 a ends.local_port b ends.remote_port = ok v := by
    intro a b hsum
    unfold fictionet_core.endpoints.isn_hash; dsimp only
    have h0 : (0#usize : Usize).val = 0 := rfl
    obtain ⟨p1, m1, hm1, hp1⟩ := put_address_ok (Std.Array.repeat 40#usize 0#u8) 0#usize a
      (by cases a <;> simp [h0])
    rw [hm1, bind_ok, uncurry_apply_pair]
    obtain ⟨p2, m2, hm2, hp2⟩ := put_port_ok m1 p1 ends.local_port (by cases a <;> dsimp only at hp1 ⊢ <;> omega)
    rw [hm2, bind_ok, uncurry_apply_pair]
    obtain ⟨p3, m3, hm3, hp3⟩ := put_address_ok m2 p2 b (by cases a <;> cases b <;> dsimp only at hp1 hp2 hsum ⊢ <;> omega)
    rw [hm3, bind_ok, uncurry_apply_pair]
    obtain ⟨p4, m4, hm4, hp4⟩ := put_port_ok m3 p3 ends.remote_port (by cases a <;> cases b <;> dsimp only at hp1 hp2 hp3 hsum ⊢ <;> omega)
    rw [hm4, bind_ok, uncurry_apply_pair]
    have hp4_lt : p4.val < 40 := by cases a <;> cases b <;> dsimp only at hp1 hp2 hp3 hp4 hsum ⊢ <;> omega
    have hs_spec : core.array.Array.index
        (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        m4 { «end» := p4 } ⦃ s => s.length = p4.val ⦄ := by
      step*
    obtain ⟨s, hs, hslen⟩ := ok_of_spec hs_spec
    rw [hs, bind_ok]
    obtain ⟨arr, ha⟩ := prf_short_ok key2 s (by omega)
    rw [ha, bind_ok]
    have hfw : fictionet_core.endpoints.first_word arr ⦃ _ => True ⦄ := by
      unfold fictionet_core.endpoints.first_word
      simp only [lift, bind_ok]
      step*
    obtain ⟨off, hoff, -⟩ := ok_of_spec hfw
    exact ⟨off, hoff⟩
  cases hnet : ends.network with
  | V4 s d =>
    rw [TcpLayerHost.addresses_of_v4, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := hrun (.V4 (core.num.U32.to_be_bytes s)) (.V4 (core.num.U32.to_be_bytes d)) (by dsimp only; omega)
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset tcpIsnOffset
    rw [htk, hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v4 s.bv) = .V4 (core.num.U32.to_be_bytes s) ∧
        tcpCoreAddrOf (.v4 d.bv) = .V4 (core.num.U32.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        key2 (.V4 (core.num.U32.to_be_bytes s)) ends.local_port
        (.V4 (core.num.U32.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]
  | V6 s d =>
    rw [TcpLayerHost.addresses_of_v6, bind_ok, uncurry_apply_pair]
    obtain ⟨v, hv⟩ := hrun (.V6 (core.num.U128.to_be_bytes s)) (.V6 (core.num.U128.to_be_bytes d)) (by dsimp only; omega)
    refine ⟨v, hv, ?_⟩
    unfold tcpTsOffset tcpIsnOffset
    rw [htk, hu16 ends.local_port, hu16 ends.remote_port]
    have hca : tcpCoreAddrOf (.v6 s.bv) = .V6 (core.num.U128.to_be_bytes s) ∧
        tcpCoreAddrOf (.v6 d.bv) = .V6 (core.num.U128.to_be_bytes d) := ⟨rfl, rfl⟩
    dsimp only
    rw [hca.1, hca.2]
    have hex : ∃ v', fictionet_core.endpoints.isn_hash
        fictionet_core.entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        key2 (.V6 (core.num.U128.to_be_bytes s)) ends.local_port
        (.V6 (core.num.U128.to_be_bytes d)) ends.remote_port = ok v' := ⟨v, hv⟩
    rw [dite_eq_left hex]
    have hch : Classical.choose hex = v := ok_inj ((Classical.choose_spec hex).symm.trans hv)
    rw [hch, Nat.mod_eq_of_lt (by scalar_tac)]

theorem ts_offset_ok (key : Std.Array U8 32#usize) (ends : conn.Ends) :
    ∃ v, ts_offset key ends = ok v :=
  let ⟨v, hv, _⟩ := ts_offset_spec key ends; ⟨v, hv⟩

theorem rowMatchesInc_set_ts_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (ts_off : U32) (hm : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l nm { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } } inc := by
  cases hm; constructor <;> assumption

private theorem rowMatchesInc_of_set_ts_offset {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (ts_off : U32)
    (hm : RowMatchesInc lwB lwE l nm { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } } inc) :
    RowMatchesInc lwB lwE l nm row inc := by
  cases hm; constructor <;> assumption

theorem tcpTopRel_set_ts_offset {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {row : conn.Conn Bf Rn} (ts_off : U32)
    (hRel : TcpTopRel mem laws config key s l h)
    (hslot : SlotSome mem s at_ row)
    (hfields : s'.key = s.key ∧ s'.clock = s.clock ∧ s'.owed = s.owed ∧
      s'.owed_len = s.owed_len ∧ s'.owed_start = s.owed_start ∧ s'.turn = s.turn ∧
      s'.deferred_mask = s.deferred_mask ∧ s'.deferred_at = s.deferred_at ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrows_eq : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } })
      else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hts_sync : HasFourTuple row.state →
      let net := match row.ends.network with
        | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
        | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv
      ts_off.val = (tcpTsOffset key net (UInt16.ofNat row.ends.local_port.val)
        (UInt16.ofNat row.ends.remote_port.val)) % 4294967296) :
    TcpTopRel mem laws config key s' l h := by
  obtain ⟨hf_key, hf_clk, hf_owed, hf_olen, hf_ost, hf_turn, hf_dm, hf_da, hf_rep, hf_adv⟩ := hfields
  let row' : conn.Conn Bf Rn := { row with incarnation.send_cold := { row.send_cold with ts_offset := ts_off } }
  have hslot_uniq : ∀ r1 r2, SlotSome mem s at_ r1 → SlotSome mem s at_ r2 → r1 = r2 :=
    fun r1 r2 ⟨_, _, _, h1⟩ ⟨_, _, _, h2⟩ => Option.some.inj (ok_inj (h1.symm.trans h2))
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt] at hn; rw [hrows_eq j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · obtain ⟨n0, hn0, hat, _⟩ := hslot
        exact ⟨n0, hcnt.trans hn0, hat, by rw [hrows_eq at_]; simp [row']⟩
      · exact ⟨n, hcnt.trans hn, hj, by rw [hrows_eq j]; simp [hne, hr]⟩
  have hclk' : ClockInv mem laws config.receive_bytes key s' l :=
    { key_eq := hf_key.trans hRel.clock_inv.key_eq
      non_decreasing := hRel.clock_inv.non_decreasing
      clock_eq := by rw [hf_clk]; exact hRel.clock_inv.clock_eq
      host_time_le := by rw [hf_clk]; exact hRel.clock_inv.host_time_le
      owed_cap_pos := by rw [hf_owed]; exact hRel.clock_inv.owed_cap_pos
      owed_cap_ok := by rw [hf_owed]; exact hRel.clock_inv.owed_cap_ok
      owed_len_le := by rw [hf_olen, hf_owed]; exact hRel.clock_inv.owed_len_le
      owed_start_lt := by rw [hf_ost, hf_owed]; exact hRel.clock_inv.owed_start_lt
      turn_bound := fun n hn hpos => by
        rw [hf_turn]; exact hRel.clock_inv.turn_bound n (hcnt.symm.trans hn) hpos
      deferred_clock := by rw [hf_dm, hf_da, hf_clk]; exact hRel.clock_inv.deferred_clock
      row_now_le := fun i r0 hs0 => by
        rw [hf_clk]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.clock_inv.row_now_le at_ row hslot
        · exact hRel.clock_inv.row_now_le i r0 hs_old }
  have hhq' : HostQueueInv mem laws s' l :=
    { owed_match := by
        obtain ⟨ost, host, hlen, hring, hnd, hab1, hab2⟩ := hRel.host_queue.owed_match
        refine ⟨ost, host, by rw [hf_olen]; exact hlen,
          by rw [hf_olen, hf_owed, hf_ost]; exact hring, hnd, ?_, ?_⟩
        · intro nm entry hmem
          obtain ⟨i, r0, e0, sq, tos, hop, tp, tv, te, hs0, hnm, hrst, hm⟩ := hab1 nm entry hmem
          by_cases hia : i = at_
          · subst i
            have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
            subst r0_eq
            exact ⟨at_, row', e0, sq, tos, hop, tp, tv, te,
              (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hnm, hrst, hm⟩
          · exact ⟨i, r0, e0, sq, tos, hop, tp, tv, te,
              (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hnm, hrst, hm⟩
        · intro i r0 e0 sq tos hop tp tv te hs0 hrst
          rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
          · exact hab2 at_ row e0 sq tos hop tp tv te hslot hrst
          · exact hab2 i r0 e0 sq tos hop tp tv te hs_old hrst
      deferred_rows_sync := fun ⟨i, r0, hs0, hne, hcd⟩ => by
        rw [hf_dm]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨at_, row, hslot, hne, hcd⟩
        · exact hRel.host_queue.deferred_rows_sync ⟨i, r0, hs_old, hne, hcd⟩
      deferred_row_logged := fun i r0 hs0 hne hcd => by
        rw [hf_da]
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.deferred_row_logged at_ row hslot hne hcd
        · exact hRel.host_queue.deferred_row_logged i r0 hs_old hne hcd
      deferred_owed_imp := by rw [hf_dm, hf_olen]; exact hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
      deferred_at_far := by rw [hf_dm, hf_da]; exact hRel.host_queue.deferred_at_far
      reports_owed_sound := fun hf i r0 hs0 => by
        rw [hf_rep] at hf
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.reports_owed_sound hf at_ row hslot
        · exact hRel.host_queue.reports_owed_sound hf i r0 hs_old
      advice_owed_sound := fun hf i r0 hs0 => by
        rw [hf_adv] at hf
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hRel.host_queue.advice_owed_sound hf at_ row hslot
        · exact hRel.host_queue.advice_owed_sound hf i r0 hs_old
      pending_reports_match := by
        obtain ⟨prs, hprs, hnd, hiff1, hiff2⟩ := hRel.host_queue.pending_reports_match
        refine ⟨prs, hprs, hnd, ?_, ?_⟩
        · intro i r0 hs0
          rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
          · exact hiff1 at_ row hslot
          · exact hiff1 i r0 hs_old
        · intro nm rep; rw [hiff2 nm rep]; constructor
          · rintro ⟨i, r0, hs0, hnm, hmem⟩
            by_cases hia : i = at_
            · subst i
              have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
              subst r0_eq
              exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hnm, hmem⟩
            · exact ⟨i, r0, (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hnm, hmem⟩
          · rintro ⟨i, r0, hs0, hnm, hmem⟩
            rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
            · exact ⟨at_, row, hslot, hnm, hmem⟩
            · exact ⟨i, r0, hs_old, hnm, hmem⟩ }
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_iff : ∀ i r0 inc, ActiveRowInc mem laws s' cs l i r0 inc ↔
      (at_ = i ∧ row' = r0 ∧ ActiveRowInc mem laws s cs l at_ row inc) ∨
      (i ≠ at_ ∧ ActiveRowInc mem laws s cs l i r0 inc) := by
    intro i r0 inc; constructor
    · rintro ⟨hs0, hne, hgl, hm⟩
      rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨hia, hs_old⟩
      · exact Or.inl ⟨rfl, rfl, hslot, hne, hgl, rowMatchesInc_of_set_ts_offset ts_off hm⟩
      · exact Or.inr ⟨hia, hs_old, hne, hgl, hm⟩
    · rintro (⟨rfl, rfl, _, hne, hgl, hm⟩ | ⟨hia, hs_old, hne, hgl, hm⟩)
      · exact ⟨(hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne, hgl, rowMatchesInc_set_ts_offset ts_off hm⟩
      · exact ⟨(hslot_cases i r0).mpr (Or.inr ⟨hia, hs_old⟩), hne, hgl, hm⟩
  have howns_iff : ∀ nm inc, ActiveRowOwns mem laws s' l nm inc ↔ ActiveRowOwns mem laws s l nm inc := by
    intro nm inc; constructor
    · rintro ⟨i, r0, hs0, hne, hnm, hm⟩
      rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
      · exact ⟨at_, row, hslot, hne, hnm, rowMatchesInc_of_set_ts_offset ts_off hm⟩
      · exact ⟨i, r0, hs_old, hne, hnm, hm⟩
    · rintro ⟨i, r0, hs0, hne, hnm, hm⟩
      by_cases hia : i = at_
      · subst i
        have r0_eq : r0 = row := hslot_uniq r0 row hs0 hslot
        subst r0_eq
        exact ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩), hne, hnm,
          rowMatchesInc_set_ts_offset ts_off hm⟩
      · exact ⟨i, r0, (hslot_cases i r0).mpr (Or.inr ⟨hia, hs0⟩), hne, hnm, hm⟩
  have hrows' : RowsInv mem laws config key s' cs l :=
    { count_ok := by rw [hcnt]; exact hrows.count_ok
      gen_mono := fun i r0 g hs0 hmem => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.gen_mono at_ row g hslot hmem
        · exact hrows.gen_mono i r0 g hs_old hmem
      cold_mask_sound := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.cold_mask_sound at_ row hslot
        · exact hrows.cold_mask_sound i r0 hs_old
      live_no_reset := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.live_no_reset at_ row hslot hne
        · exact hrows.live_no_reset i r0 hs_old hne
      live_no_close_report := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.live_no_close_report at_ row hslot hne
        · exact hrows.live_no_close_report i r0 hs_old hne
      est_fin_none := fun i r0 hs0 established => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.est_fin_none at_ row hslot established
        · exact hrows.est_fin_none i r0 hs_old established
      rx_shift_eq := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.rx_shift_eq at_ row hslot
        · exact hrows.rx_shift_eq i r0 hs_old
      retrans_limits_wf := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.retrans_limits_wf at_ row hslot
        · exact hrows.retrans_limits_wf i r0 hs_old
      syn_una_iss_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.syn_una_iss_sync at_ row hslot hft
        · exact hrows.syn_una_iss_sync i r0 hs_old hft
      ts_offset_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hts_sync hft
        · exact hrows.ts_offset_sync i r0 hs_old hft
      receive_shift_sync := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.receive_shift_sync at_ row hslot hft
        · exact hrows.receive_shift_sync i r0 hs_old hft
      pre_sync_clean := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.pre_sync_clean at_ row hslot
        · exact hrows.pre_sync_clean i r0 hs_old
      send_max_le_buf := fun i r0 hs0 hft => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hrows.send_max_le_buf at_ row hslot hft
        · exact hrows.send_max_le_buf i r0 hs_old hft
      reopen_no_syn_data := hrows.reopen_no_syn_data
      all_syns_ws := hrows.all_syns_ws
      listen_start_clean := hrows.listen_start_clean
      slot_wf := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · have hw := hrows.slot_wf at_ row hslot
          refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hw.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
          · intro hli
            obtain ⟨hwk, inc, hgl, hm, hg⟩ := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hli
            exact ⟨hwk, inc, hgl, rowMatchesInc_set_ts_offset ts_off hm, hg⟩
          · intro hft
            have hwf := hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
            obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
              h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
              inc, hgl, hm, hg⟩ := hwf
            exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
              h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29,
              inc, hgl, rowMatchesInc_set_ts_offset ts_off hm, hg⟩
        · exact hrows.slot_wf i r0 hs_old
      closed_inc_ended := fun nm hnm inc hinc hnot =>
        hrows.closed_inc_ended nm hnm inc hinc (fun h => hnot ((howns_iff nm inc).mpr h))
      unique_tcb := fun i j r1 r2 hij hs1 hs2 hft1 hft2 => by
        rcases (hslot_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · exact hrows.unique_tcb at_ j row r2 hij hslot hs2' hft1 hft2
        · exact hrows.unique_tcb i at_ r1 row hij hs1' hslot hft1 hft2
        · exact hrows.unique_tcb i j r1 r2 hij hs1' hs2' hft1 hft2
      unique_listen := fun i j r1 r2 hij hs1 hs2 h1 h2 hp => by
        rcases (hslot_cases i r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨_, hs1'⟩ <;>
        rcases (hslot_cases j r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨_, hs2'⟩
        · exact False.elim (hij rfl)
        · exact hrows.unique_listen at_ j row r2 hij hslot hs2' h1 h2 hp
        · exact hrows.unique_listen i at_ r1 row hij hs1' hslot h1 h2 hp
        · exact hrows.unique_listen i j r1 r2 hij hs1' hs2' h1 h2 hp
      reopen_saved_sync := fun i r0 inc ha hftw => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hrows.reopen_saved_sync at_ row inc ha0 hftw
        · exact hrows.reopen_saved_sync i r0 inc ha0 hftw }
  have hnb' : NotBeforeInv mem laws s' cs l :=
    { rto_floor := fun i r0 inc ha hrt => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.rto_floor at_ row inc ha0 hrt
        · exact hnb.rto_floor i r0 inc ha0 hrt
      persist_floor := fun i r0 inc ha hpt => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.persist_floor at_ row inc ha0 hpt
        · exact hnb.persist_floor i r0 inc ha0 hpt
      persist_at_una := fun i r0 inc ha => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.persist_at_una at_ row inc ha0
        · exact hnb.persist_at_una i r0 inc ha0
      time_wait_exact := fun i r0 inc ha htw => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hnb.time_wait_exact at_ row inc ha0 htw
        · exact hnb.time_wait_exact i r0 inc ha0 htw
      time_wait_only := fun i r0 hs0 hne => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.time_wait_only at_ row hslot hne
        · exact hnb.time_wait_only i r0 hs_old hne
      user_timeout_valid := fun i r0 hs0 hut => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.user_timeout_valid at_ row hslot hut
        · exact hnb.user_timeout_valid i r0 hs_old hut
      idle_positive_and_eligible := fun i r0 hs0 hid => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.idle_positive_and_eligible at_ row hslot hid
        · exact hnb.idle_positive_and_eligible i r0 hs_old hid
      idle_deadlines_exact := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.idle_deadlines_exact at_ row hslot
        · exact hnb.idle_deadlines_exact i r0 hs_old
      rtt_min_floor := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.rtt_min_floor at_ row hslot
        · exact hnb.rtt_min_floor i r0 hs_old
      timers_wake_eq := fun i r0 hs0 => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hnb.timers_wake_eq at_ row hslot
        · exact hnb.timers_wake_eq i r0 hs_old }
  have hdue' : DueInv mem laws s' cs l :=
    { owed_conn_replies := fun i r0 inc ha how => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.owed_conn_replies at_ row inc ha0 how
        · exact hdue.owed_conn_replies i r0 inc ha0 how
      active_open_syn_due := fun i r0 inc ha hst hne => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.active_open_syn_due at_ row inc ha0 hst hne
        · exact hdue.active_open_syn_due i r0 inc ha0 hst hne
      fin_queued_ready := fun i r0 inc ha h1 h2 h3 => by
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.fin_queued_ready at_ row inc ha0 h1 h2 h3
        · exact hdue.fin_queued_ready i r0 inc ha0 h1 h2 h3
      ack_deadline_armed := fun i r0 inc idx rx ha h1 h2 h3 => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.ack_deadline_armed at_ row inc idx rx ha0 h1 h2 h3
        · exact hdue.ack_deadline_armed i r0 inc idx rx ha0 h1 h2 h3
      unacked_rto_armed := fun i r0 inc t0 ha he => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.unacked_rto_armed at_ row inc t0 ha0 he
        · exact hdue.unacked_rto_armed i r0 inc t0 ha0 he
      zwp_armed := fun i r0 inc b ha hw hb => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.zwp_armed at_ row inc b ha0 hw hb
        · exact hdue.zwp_armed i r0 inc b ha0 hw hb
      fin_queued_progress := fun i r0 inc ha hfq => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.fin_queued_progress at_ row inc ha0 hfq
        · exact hdue.fin_queued_progress i r0 inc ha0 hfq
      unsent_progress := fun i r0 inc ha hft hns hb hu => by
        rw [hf_clk]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.unsent_progress at_ row inc ha0 hft hns hb hu
        · exact hdue.unsent_progress i r0 inc ha0 hft hns hb hu
      pending_reset_tracked := fun i r0 hs0 hrst => by
        rcases (hslot_cases i r0).mp hs0 with ⟨rfl, rfl⟩ | ⟨_, hs_old⟩
        · exact hdue.pending_reset_tracked at_ row hslot hrst
        · exact hdue.pending_reset_tracked i r0 hs_old hrst
      pending_report_pullable := fun i r0 inc ha hnp => by
        rw [hf_rep]
        rcases (hact_iff i r0 inc).mp ha with ⟨rfl, rfl, ha0⟩ | ⟨_, ha0⟩
        · exact hdue.pending_report_pullable at_ row inc ha0 hnp
        · exact hdue.pending_report_pullable i r0 inc ha0 hnp }
  exact ⟨hRel.kept, hclk', hhq', ⟨cs, hreads, hrows', hnb', hdue'⟩, hRel.no_wire_close⟩

/-! ## `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on `Closed` row with `Reset.Owed` -/

/-- A closed incarnation of a log met its ACK deadlines whenever that same log
can still be finished from its own latest time. -/
private theorem closed_ack_of_recoverable_latest {rb : Usize} {key : Std.Array U8 32#usize}
    {l' : List (CallsEv Msg)} {cs' : Nat → List (Inc Msg)} {nm : Nat} {c : Inc Msg}
    (hR' : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l') cs')
    (hreop : Uniq.AllReopenClean (cs' nm)) (hls : Uniq.AllListenStartClean (cs' nm))
    (hws : Uniq.SynsWsConsistent c.proto)
    (ht' : ∀ e ∈ toHostLog l', ∀ ta, e.time = some ta → ta ≤ (tcpHostForm rb key).latest l')
    (hrec' : (tcpHostForm rb key).Recoverable l' ((tcpHostForm rb key).latest l'))
    (hnm : nm ∈ names (toHostLog l')) (hc : c ∈ cs' nm) (hend : ended c.proto = true) :
    AckDeadlinesOkCalls l' nm c.agreed c.proto ∧ FinishedAckOkCalls l' nm c.agreed c.proto := by
  have hack := Uniq.ackDeadlinesOkCalls_of_recoverable hR' ht' hrec' hnm hreop hls hc hws
  obtain ⟨net, -, -, htr⟩ := (hR'.1 nm hnm).2.2.2.2.2.2.2.2 c hc
  exact ⟨hack, TcpLayerTopDataAlign.finishedAckOkCalls_of_ended_ackDeadlines htr.2.2.2.2.1 hend hack⟩

/-- Every host event of `l ++ [.host he]` is no later than that log's latest
time `t`, when the old ones are and `he` is at `t`. -/
private theorem host_time_le_latest_snoc {rb : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {he : HostEv Msg} {t : Nat}
    (hold : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (hhe : he.time = some t)
    (hlat : (tcpHostForm rb key).latest (l ++ [.host he]) = t) :
    ∀ e ∈ toHostLog (l ++ [.host he]), ∀ ta, e.time = some ta →
      ta ≤ (tcpHostForm rb key).latest (l ++ [.host he]) := by
  intro e he' ta hta
  rw [hlat]
  have hthl : toHostLog (l ++ [.host he]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  rw [hthl, List.mem_append, List.mem_singleton] at he'
  rcases he' with hmem | rfl
  · exact hold e hmem ta hta
  · rw [hhe] at hta; exact Nat.le_of_eq (Option.some.inj hta).symm

theorem step_flush_row_reset_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (ts_p : Bool) (ts_v ts_e : U32)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop ts_p ts_v ts_e)
    (hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
    let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
    ∃ s_fl,
      Tcp.flush_row_reset mem { s with clock := eff } at_ = ok s_fl ∧
      s_fl.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_fl.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_fl.rows j =
        if j = at_ then ok (some row_fl) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      SlotSome mem s_fl at_ row_fl ∧
      TcpTopRel mem laws config key s_fl (l ++ [ev_fl]) h ∧
      OnTime (tcpHostForm config.receive_bytes key) l [ev_fl]
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm_old := slotRecordId at_ row
  let row_fl : conn.Conn Bf Rn := { row with incarnation.state := .Closed, owes := false, reset := .None }
  let ev_fl : CallsEv Msg := .flushAbort t nm_old
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s1.rows at_
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  have ho_eq : o = some row := Option.some.inj (by
    have h1 : o = some row := by
      have : ok o = ok (some row) := ho.symm.trans hrow_s
      exact ok_inj this
    exact congrArg some h1)
  subst ho_eq
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s1.rows at_ row back hmut row_fl
  let s_mid : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row_fl) }
  obtain ⟨s_fl, howe, hf_rows, hf_key, hf_turn, hf_prep, hf_built, hf_rep, hf_adv, hf_dm, hf_da, hf_os,
      hf_cap, -, hf_non⟩ :=
    owe_with_ts_spec laws s_mid hRel.clock_inv.owed_cap_pos hRel.clock_inv.owed_cap_ok
      hRel.clock_inv.owed_start_lt hcap ends (.Reset sq) tos hop ts_p ts_v ts_e
  obtain ⟨hf_len, hf_old_ring, item, hitem_at, hitem_ends, hitem_tos, hitem_hop, hitem_tsp, hitem_tsv, hitem_tse,
      hitem_seq, hitem_ack, hitem_fl⟩ :=
    hf_non (by simp)
  have hflush : Tcp.flush_row_reset mem s1 at_ = ok s_fl := by
    unfold Tcp.flush_row_reset
    rw [hmut, bind_ok, uncurry_apply_pair]
    dsimp only
    rw [hrst, show row.incarnation.state = .Closed from hcl]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact howe
  have hfl_clk : s_fl.clock = eff := TcpLayerTopHandshakeArriveBase.owe_with_ts_clock howe
  have hcnt_fl : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_fl.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
    rw [hf_rows]; exact hcnt1
  have hrow_fl : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_fl.rows j =
      if j = at_ then ok (some row_fl) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hf_rows]; exact hrow1 j
  have hslot_fl : SlotSome mem s_fl at_ row_fl :=
    ⟨n_cnt, hcnt_fl.trans hcnt_s, hat_lt, by rw [hrow_fl at_]; simp⟩
  have hslot_cases : ∀ j rj, SlotSome mem s_fl j rj ↔
      (at_ = j ∧ row_fl = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt_fl] at hn; rw [hrow_fl j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact hslot_fl
      · exact ⟨n, hcnt_fl.trans hn, hj, by rw [hrow_fl j]; simp [hne, hr]⟩
  have hthl : toHostLog (l ++ [ev_fl]) = toHostLog l := by
    rw [toHostLog_append]; simp [toHostLog, ev_fl]
  have hrep_eq : pendingReports (l ++ [ev_fl]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev_fl]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev_fl]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  obtain ⟨ost, host_eq, host_len, host_ring, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  obtain ⟨entry, hentry_mem, hentry_match⟩ := host_ab2 at_ row ends sq tos hop ts_p ts_v ts_e hslot hrst
  have hfind_ab : ost.aborts.find? (fun p => p.1 == nm_old) = some (nm_old, entry) :=
    find?_of_mem_nodup ost.aborts nm_old entry host_nd hentry_mem
  let ost' : OwedState := { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm_old ost.aborts }
  have host'_eq : owedState (l ++ [ev_fl]) = some ost' := by
    unfold owedState; rw [owedFrom_append]
    unfold owedState at host_eq
    rw [host_eq, Option.bind_some]
    simp [owedFrom, HostCalls.owedStep, ev_fl, hfind_ab, ost']
  have hitem_eq : item = abortResetOwed ends sq tos hop ts_p ts_v ts_e := by
    cases item
    simp only [abortResetOwed, Owed.mk.injEq]
    exact ⟨hitem_ends, hitem_seq, hitem_ack, hitem_fl, hitem_tos, hitem_hop, hitem_tsp, hitem_tsv, hitem_tse⟩
  have hKept' : Kept r tcpReading (l ++ [ev_fl]) h := by
    obtain ⟨ha1, _, ha3, -⟩ := hRel.kept.allowed
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    have kup : List.Forall₂ tcpReading.up (ups h) (l.flatMap CallsEv.up) := hRel.kept.up
    have kdn : List.Forall₂ tcpReading.down (downs h) (l.flatMap CallsEv.down) := hRel.kept.down
    refine ⟨⟨by rwa [hthl], by rw [host'_eq]; exact ⟨ost', rfl⟩, by rwa [hrep_eq], hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev_fl]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev_fl]).flatMap CallsEv.below = tookBelow tcpReading [] h
      rw [List.flatMap_append, kb]; simp [ev_fl, CallsEv.below]
    · show (l ++ [ev_fl]).flatMap CallsEv.above = tookAbove tcpReading [] h
      rw [List.flatMap_append, ka]; simp [ev_fl, CallsEv.above]
    · show List.Forall₂ tcpReading.up (ups h) ((l ++ [ev_fl]).flatMap CallsEv.up)
      rw [List.flatMap_append]; simpa [ev_fl, CallsEv.up] using kup
    · show List.Forall₂ tcpReading.down (downs h) ((l ++ [ev_fl]).flatMap CallsEv.down)
      rw [List.flatMap_append]; simpa [ev_fl, CallsEv.down] using kdn
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s_fl cs (l ++ [ev_fl]) j rj c0 →
      j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0 := by
    rintro j rj c0 ⟨hsj, hne, hlast, hrm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · exact False.elim (hne rfl)
    · exact ⟨hja, hsj, hne, hlast, rowMatchesInc_of_toHostLog_eq hthl.symm hrm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s_fl (l ++ [ev_fl]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hrm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j
      obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid,
      rowMatchesInc_of_toHostLog_eq hthl hrm0⟩
  have hrows' : RowsInv mem laws config key s_fl cs (l ++ [ev_fl]) := by
    refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_fl.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hthl] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hrows.gen_mono at_ row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨by simpa [row_fl, coldTx, hcl] using (hrows.cold_mask_sound at_ row hslot).1,
                by simpa [row_fl, coldRx, hcl] using (hrows.cold_mask_sound at_ row hslot).2⟩
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne rfl)
            · exact hrows.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne rfl)
            · exact hrows.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · cases established
            · exact hrows.est_fin_none j rj hsj established
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hrows.rx_shift_eq at_ row hslot
            · exact hrows.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hrows.retrans_limits_wf at_ row hslot
            · exact hrows.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim hft
            · exact hrows.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim hft
            · exact hrows.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim hft
            · exact hrows.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨fun _ => (hrows.pre_sync_clean at_ row hslot).1 hcl,
                (fun h => by cases h), (fun h => by cases h)⟩
            · exact hrows.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim hft
            · exact hrows.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hthl] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hthl] at hn)
          listen_start_clean := fun n hn => hrows.listen_start_clean n (by rwa [hthl] at hn)
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have hwf := hrows.slot_wf at_ row hslot
              have hcl_old := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hcl
              exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                (fun _ => ⟨rfl, hcl_old.2.1, hcl_old.2.2⟩),
                (fun h => by cases h), (fun h => False.elim h)⟩
            · have hwf := hrows.slot_wf j rj hsj
              refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
                exact ⟨hw, c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
              · intro hft
                rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hthl] at hn) c0 hc0
              (fun ho => hnot_own (hown_mpr n c0 ho))
            refine ⟨hend, hrest, fun hrec' => ?_⟩
            have hrec_old : r.Recoverable l (r.latest l) := by
              obtain ⟨tail, hown_t, hfrom_t, hfin_t⟩ := hrec'
              refine ⟨ev_fl :: tail, fun e he => ?_, fun e he ta hta => ?_, ?_⟩
              · rcases List.mem_cons.mp he with rfl | hr
                · exact ⟨rfl, rfl⟩
                · exact hown_t e hr
              · rcases List.mem_cons.mp he with rfl | hr
                · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at hta
                  subst hta; exact ht_ge
                · exact Nat.le_trans ht_ge (by rw [← hlat_eq]; exact hfrom_t e hr ta hta)
              · simpa [List.append_assoc] using hfin_t
            obtain ⟨h1, h2⟩ := hack hrec_old
            exact ⟨ackDeadlinesOkCalls_append_left h1, finishedAckOkCalls_append_left h2⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · exact False.elim hft1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · exact False.elim hft2
              · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · cases hl1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · cases hl2
              · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2
          reopen_saved_sync := fun j rj c0 ha => hrows.reopen_saved_sync j rj c0 (hact_cases j rj c0 ha).2 }
  have hRel' : TcpTopRel mem laws config key s_fl (l ++ [ev_fl]) h := by
    refine
      { kept := hKept'
        no_wire_close := hthl.symm ▸ hRel.no_wire_close
        clock_inv :=
          { key_eq := hf_key.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by rw [hfl_clk]; exact hclk_eq
            host_time_le := fun e he ta hta => by
              rw [hthl] at he; rw [hfl_clk]
              exact Nat.le_trans (hRel.clock_inv.host_time_le e he ta hta) hclk_le
            owed_cap_pos := by rw [hf_cap]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by rw [hf_cap]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by rw [hf_cap, hf_len]; dsimp only [s_mid, s1]; omega
            owed_start_lt := by rw [hf_cap, hf_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              rw [hf_turn]; exact hRel.clock_inv.turn_bound n (hcnt_fl.symm.trans hn) hpos
            deferred_clock := fun hne => by
              rw [hf_da, hfl_clk]; exact Nat.le_trans (hRel.clock_inv.deferred_clock (by rwa [← hf_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              rw [hfl_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le }
        host_queue :=
          { owed_match := by
              refine ⟨ost', host'_eq, by simp [ost', host_len, hf_len, s_mid, s1], ?_,
                nodup_eraseFirstAbort ost.aborts nm_old host_nd, ?_, ?_⟩
              · intro k hk
                rw [hf_len] at hk; dsimp only [s_mid, s1] at hk
                rw [hf_cap, hf_os]
                by_cases hlt : k < s.owed_len.val
                · obtain ⟨it, en, hit, hen, hmat⟩ := host_ring k hlt
                  refine ⟨it, en, ?_, ?_, hmat⟩
                  · rw [hf_old_ring k hlt]; exact hit
                  · simp only [ost']; rw [List.getElem?_append_left (by omega)]; exact hen
                · have hkeq : k = s.owed_len.val := by omega
                  subst k
                  refine ⟨item, entry, hitem_at, ?_, hitem_eq ▸ hentry_match⟩
                  simp only [ost']
                  rw [List.getElem?_append_right (by omega), host_len, Nat.sub_self]; rfl
              · intro nm1 en1 hmem
                obtain ⟨hmem_old, hne_nm⟩ := (mem_eraseFirstAbort_iff ost.aborts nm_old host_nd (nm1, en1)).mp hmem
                obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat'⟩ := host_ab1 nm1 en1 hmem_old
                have hja : j ≠ at_ := by
                  intro heq; subst j
                  obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2)
                  exact hne_nm (hid.symm.trans rfl)
                exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩),
                  hid, hrst', hmat'⟩
              · intro j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
                · cases hrst'
                · obtain ⟨en', hen', hmat'⟩ := host_ab2 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
                  have hne_nm : slotRecordId j rj ≠ nm_old := fun heq =>
                    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
                  exact ⟨en', (mem_eraseFirstAbort_iff ost.aborts nm_old host_nd _).mpr ⟨hen', hne_nm⟩, hmat'⟩
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              rw [hf_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_owed_imp := fun _ => by rw [hf_len]; dsimp only [s_mid, s1]; omega
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) at_ row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) at_ row hslot
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hf_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · exact h2 at_ row hslot
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  by_cases hja : j = at_
                  · subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2)
                    exact ⟨at_, row_fl, hslot_fl, hid, hrp⟩
                  · exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · exact ⟨at_, row, hslot, hid, hrp⟩
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs, by rwa [hthl], hrows', ?_, ?_⟩ }
    · refine
        { rto_floor := fun j rj c0 ha => hnb.rto_floor j rj c0 (hact_cases j rj c0 ha).2
          persist_floor := fun j rj c0 ha => hnb.persist_floor j rj c0 (hact_cases j rj c0 ha).2
          persist_at_una := fun j rj c0 ha => by
            rw [hfl_clk]
            exact (hnb.persist_at_una j rj c0 (hact_cases j rj c0 ha).2).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => hnb.time_wait_exact j rj c0 (hact_cases j rj c0 ha).2
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.time_wait_only at_ row hslot (by rw [hcl]; simp)
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have := hnb.user_timeout_valid at_ row hslot hne; rw [hcl] at this; exact False.elim this.2.1
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have h0 := hnb.idle_positive_and_eligible at_ row hslot hid
              simpa [row_fl, IdleEligibleOrUserTimeoutActive, hcl] using h0
            · exact hnb.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have h0 := hnb.idle_deadlines_exact at_ row hslot
              simpa [row_fl, keepAliveDeadline, userTimeoutDeadline, hcl] using h0
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.rtt_min_floor at_ row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.timers_wake_eq at_ row hslot
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => hdue.owed_conn_replies j rj c0 (hact_cases j rj c0 ha).2
          active_open_syn_due := fun j rj c0 ha => hdue.active_open_syn_due j rj c0 (hact_cases j rj c0 ha).2
          fin_queued_ready := fun j rj c0 ha => hdue.fin_queued_ready j rj c0 (hact_cases j rj c0 ha).2
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx (hact_cases j rj c0 ha).2 hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, by rw [hfl_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
            · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 (hact_cases j rj c0 ha).2 heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hfl_clk]; omega))
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b (hact_cases j rj c0 ha).2 hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by rw [hfl_clk]; omega))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by rw [hfl_clk]; omega))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hdue.fin_queued_progress j rj c0 (hact_cases j rj c0 ha).2 hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by rw [hfl_clk]; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hdue.unsent_progress j rj c0 (hact_cases j rj c0 ha).2 hft hns hpos hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by rw [hfl_clk]; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr rfl)
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rw [hf_rep]; exact hdue.pending_report_pullable j rj c0 (hact_cases j rj c0 ha).2 hnp }
  have hOT : OnTime r l [ev_fl] t t :=
    TcpLayerTopRecoverable.onTime_of_rel_same_host hRel.clock_inv hRel'.clock_inv hRel'.host_queue
      hreads hrows hrows' hthl
      (by rw [hRel.clock_inv.clock_eq]; exact ht_ge)
      (by rw [hfl_clk, hclk_eq, hlat_eq])
      hRel'.kept.allowed.2.2.2.2.1
  exact ⟨s_fl, hflush, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel', hOT⟩

/-! ## `OpenPassive` `PortInUse` refusal (`HostEv.refused ... .portInUse`) -/

theorem call_open_passive_refused_port_in_use {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c))
    (hconf : Tcp.listen_conflicts mem s row lp cb = ok true) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok true := by
    simpa [Tcp.listen_conflicts, s1] using hconf
  have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
      ok ((.Refused .PortInUse, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1]
      simp only [Tcp.host_open_passive, s1, hcb, hrow, hconf1, bind_ok, uncurry_apply_pair,
        core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte])
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let he : HostEv Msg := .refused t aw (tcpBoundAddr bound) .portInUse
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive row lp bound, data, out)),
    .up (.answer (.Refused .PortInUse, out))]
  have hnc : ∀ nm x, he ≠ .conn nm x := fun _ _ hc => by simp [he] at hc
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hnames : names (toHostLog (l ++ [ev])) = names (toHostLog l) := by
    rw [hthl]; exact names_snoc_non_conn _ he hnc
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]
    cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]
    cases pendingReportsFrom [] l <;> rfl
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have hhost_le : ∀ a ∈ toHostLog l, ∀ ta, a.time = some ta → ta ≤ t := fun a ha ta hta =>
    Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta) (by rw [hRel.clock_inv.clock_eq]; exact ht_ge)
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  -- Extract conflicting listener from `listen_conflicts = ok true`
  obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
  obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
  rw [hconf] at hbc; obtain rfl := ok_inj hbc
  obtain ⟨j, rj, _, hsj, hjl, hjp, _⟩ := hbc_iff.mp rfl
  obtain ⟨-, inc_j, hlast_j, hrm_j, -⟩ := (hrows.slot_wf j rj hsj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hjl
  let nm_j := slotRecordId j rj
  have hcur_j : current (cs nm_j) (subLog nm_j (toHostLog l)).length = some (inc_j, inc_j.log) := by
    have hrec_j := hreads.1 nm_j hrm_j.in_names
    have htot : (subLog nm_j (toHostLog l)).length = totalOwn (cs nm_j) := by
      simpa [totalOwn] using congrArg List.length hrec_j.2.2.2.2.2.1
    have hne_cs : cs nm_j ≠ [] := fun h0 => by rw [h0] at hlast_j; cases hlast_j
    let init_j := (cs nm_j).dropLast
    let last_j := (cs nm_j).getLast hne_cs
    have hsp : cs nm_j = init_j ++ [last_j] := (List.dropLast_append_getLast hne_cs).symm
    rw [hsp] at hlast_j
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, Option.some.injEq] at hlast_j
    have hlast_eq : last_j = inc_j := hlast_j
    rw [hlast_eq] at hsp
    rw [htot, hsp, current_append_right init_j [inc_j] (by simp)
      (by rw [totalOwn_append]; omega)]
    have hsub : totalOwn (init_j ++ [inc_j]) - totalOwn init_j = inc_j.own.length := by
      rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
    simp [current, hsub, Conn.log]
  -- Build `HostReads` on `toHostLog l ++ [he]` with `cs`
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hthl]
    obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hlis_all, hto_listen, hpw⟩ := hreads
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro nm hnm
      rw [names_snoc_non_conn _ he hnc] at hnm
      rw [subLog_snoc_non_conn nm _ he hnc]
      exact hrecs nm hnm
    · intro i e hi
      by_cases hlt : i < (toHostLog l).length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact hev_all i e hi
      · have heq : i = (toHostLog l).length := by
          have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
        subst heq
        rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi; rfl
    · constructor
      · intro i nm x hi hop j0 hj0 x' hj'
        have hilt : i < (toHostLog l).length := by
          by_contra hge
          have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
          have heq : i = (toHostLog l).length := by omega
          subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp [he] at hi
        rw [List.getElem?_append_left hilt] at hi
        rw [List.getElem?_append_left (Nat.lt_trans hj0 hilt)] at hj'
        exact hopen_ok.1 i nm x hi hop j0 hj0 x' hj'
      · intro i t0 aw0 la0 hi
        by_cases hlt : i < (toHostLog l).length
        · rw [List.getElem?_append_left hlt] at hi
          rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
          exact hopen_ok.2 i t0 aw0 la0 hi
        · have heq : i = (toHostLog l).length := by
            have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
          subst heq
          rw [List.getElem?_append_right (Nat.le_refl _)] at hi
          simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, he, HostEv.refused.injEq] at hi
          obtain ⟨rfl, rfl, rfl, -⟩ := hi
          rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
          obtain ⟨hlis_ev, _, _, haw_j, -, -⟩ := hrm_j.listen_sync hjl
          have hph_j : phase inc_j.agreed inc_j.proto = .start := by
            rw [hrm_j.phase_eq]; simp [rowPhase, hjl]
          exact ⟨nm_j, hrm_j.in_names, inc_j, inc_j.log, hcur_j, hrm_j.not_ended,
            (by show phase inc_j.agreed inc_j.proto ≠ .synSent; rw [hph_j]; simp),
            (by show phase inc_j.agreed inc_j.proto ≠ .synReceived; rw [hph_j]; simp),
            Or.inl ⟨hph_j, hlis_ev, _, haw_j, by simp [aw, hjp]⟩⟩
    · intro i nm₁ nm₂ p hne hp1
      by_cases hle : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length hle] at hp1 ⊢
        exact huniq_all i nm₁ nm₂ p hne hp1
      · have hge : (toHostLog l ++ [he]).length ≤ i := by simp; omega
        rw [List.take_of_length_le hge] at hp1 ⊢
        have hrec_eq : ∀ n, recordAt cs (toHostLog l ++ [he]) n = recordAt cs (toHostLog l) n := fun n => by
          unfold recordAt; rw [subLog_snoc_non_conn n _ he hnc, awaitsAt_snoc_non_conn n _ he hnc]
        rw [hrec_eq nm₁] at hp1; rw [hrec_eq nm₂]
        have := huniq_all (toHostLog l).length nm₁ nm₂ p hne
        simpa using this (by simpa using hp1)
    · intro i nm x t0 l0 b0 r0 p hi hx hp nm' hne
      have hilt : i < (toHostLog l).length := by
        by_contra hge
        have hlen := (List.getElem?_eq_some_iff.mp hi).1; simp at hlen
        have heq : i = (toHostLog l).length := by omega
        subst heq; rw [List.getElem?_append_right (Nat.le_refl _)] at hi
        simp [he] at hi
      rw [List.getElem?_append_left hilt] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hp ⊢
      exact hact_all i nm x t0 l0 b0 r0 p hi hx hp nm' hne
    · intro i nm₁ nm₂ aw₁ aw₂ hne
      by_cases before : i ≤ (toHostLog l).length
      · rw [List.take_append_of_le_length before]
        exact hlis_all i nm₁ nm₂ aw₁ aw₂ hne
      · have past : (toHostLog l ++ [he]).length ≤ i := by simp; omega
        rw [List.take_of_length_le past]
        have records : ∀ n, recordAt cs (toHostLog l ++ [he]) n =
            recordAt cs (toHostLog l) n := fun n => by
          unfold recordAt
          rw [subLog_snoc_non_conn n _ he hnc, awaitsAt_snoc_non_conn n _ he hnc]
        rw [records nm₁, records nm₂]
        simpa only [List.take_length] using
          hlis_all (toHostLog l).length nm₁ nm₂ aw₁ aw₂ hne
    · intro n named idx inc member ended next
      rw [names_snoc_non_conn _ he hnc] at named
      have original := hto_listen n named idx inc member ended next
      dsimp only at original ⊢
      have blocked := blocked_insert_iff (toHostLog l) [] he hnc cs n
        (((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0)
      simp only [List.append_nil] at blocked
      cases successor : (cs n)[idx + 1]? with
      | none => rw [successor] at original; exact blocked.mpr original
      | some following =>
        rw [successor] at original
        exact ⟨original.1.trans blocked.symm, original.2.trans (not_congr blocked.symm)⟩
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
        rw [List.mem_singleton] at hb; subst hb
        simp only [he, HostEv.time, Option.some.injEq] at htb; subst htb
        exact hhost_le a ha ta hta⟩
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, xs, CallsEv.below, HostEv.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, aw, xs, CallsEv.above, HostEv.above, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      simp only [xs, ups, ev, he, CallsEv.up, HostEv.up, List.flatMap_singleton]
      exact .cons (Or.inl ⟨.portInUse, trivial, rfl⟩) .nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, CallsEv.down, HostEv.down])
  have hrm_mp : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc]; exact a4, a5,
          by rw [hthl, subLog_snoc_non_conn _ _ he hnc]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc]; exact b5, b6, b7⟩ }
  have hrm_mpr : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { hm with
      in_names := by rw [← hnames]; exact hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_non_conn _ _ he hnc] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc] at b5; exact b5, b6, b7⟩ }
  have hact_mp : ∀ i r0 c0, ActiveRowInc mem laws s1 cs (l ++ [ev]) i r0 c0 →
      ActiveRowInc mem laws s cs l i r0 c0 := fun i r0 c0 ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s1 (l ++ [ev]) n c0 := fun n c0 ⟨i, r0, h1, h2, h3, h4⟩ =>
    ⟨i, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have hrows' : RowsInv mem laws config key s1 cs (l ++ [ev]) :=
        { count_ok := hrows.count_ok
          gen_mono := fun i r0 g hs hmem => hrows.gen_mono i r0 g hs (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report
          est_fin_none := hrows.est_fin_none
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf
          syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync
          receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean
          send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hnames] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hnames] at hn)
          listen_start_clean := fun n hn => hrows.listen_start_clean n (by rwa [hnames] at hn)
          slot_wf := fun i r0 hs => by
            have hwf := hrows.slot_wf i r0 hs
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
              exact ⟨hw, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
            · intro hft
              rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                 a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hnames] at hn) c0 hc0
              (fun ho => hna (hown_mpr n c0 ho))
            have hn_old : n ∈ names (toHostLog l) := by rwa [hnames] at hn
            exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
              (hrows.reopen_no_syn_data n hn_old) (hrows.listen_start_clean n hn_old)
              (hrows.all_syns_ws n hn_old c0 hc0)
              (host_time_le_latest_snoc hhost_le rfl hlat_eq) hrec' hn hc0 hend⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i r0 c0 ha => hrows.reopen_saved_sync i r0 c0 (hact_mp i r0 c0 ha) }
  have hRel' : TcpTopRel mem laws config key s1 (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.nonConn (by intro _ _ equal; simp [he] at equal))
        clock_inv :=
          { key_eq := hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := hclk_eq
            host_time_le := fun e he' ta hta => by
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, HostEv.time, Option.some.injEq] at hta; subst hta
                change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            owed_cap_pos := hRel.clock_inv.owed_cap_pos
            owed_cap_ok := hRel.clock_inv.owed_cap_ok
            owed_len_le := hRel.clock_inv.owed_len_le
            owed_start_lt := hRel.clock_inv.owed_start_lt
            turn_bound := hRel.clock_inv.turn_bound
            deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
            row_now_le := fun i r0 hs => Nat.le_trans (hRel.clock_inv.row_now_le i r0 hs) hclk_le }
        host_queue :=
          { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
            deferred_rows_sync := hRel.host_queue.deferred_rows_sync
            deferred_row_logged := fun i r0 hs hne hcd =>
              List.mem_append_left _ (hRel.host_queue.deferred_row_logged i r0 hs hne hcd)
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            advice_owed_sound := hRel.host_queue.advice_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', hrows', ?_, ?_⟩ }
    · exact
        { rto_floor := fun i r0 c0 ha => hnb.rto_floor i r0 c0 (hact_mp i r0 c0 ha)
          persist_floor := fun i r0 c0 ha => hnb.persist_floor i r0 c0 (hact_mp i r0 c0 ha)
          persist_at_una := fun i r0 c0 ha =>
            (hnb.persist_at_una i r0 c0 (hact_mp i r0 c0 ha)).clock_mono hclk_le
          time_wait_exact := fun i r0 c0 ha => hnb.time_wait_exact i r0 c0 (hact_mp i r0 c0 ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i r0 c0 ha => hdue.owed_conn_replies i r0 c0 (hact_mp i r0 c0 ha)
          active_open_syn_due := fun i r0 c0 ha => hdue.active_open_syn_due i r0 c0 (hact_mp i r0 c0 ha)
          fin_queued_ready := fun i r0 c0 ha => hdue.fin_queued_ready i r0 c0 (hact_mp i r0 c0 ha)
          ack_deadline_armed := fun i r0 c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed i r0 c0 idx rx (hact_mp i r0 c0 ha) hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s1]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by omega)⟩)
            · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun i r0 c0 t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i r0 c0 t0 (hact_mp i r0 c0 ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          zwp_armed := fun i r0 c0 b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i r0 c0 b (hact_mp i r0 c0 ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
            · rcases h2 hlt with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          fin_queued_progress := fun i r0 c0 ha hq => by
            rcases hdue.fin_queued_progress i r0 c0 (hact_mp i r0 c0 ha) hq with d1 | d2 | d3 | d4
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (Or.inl d3))
            · exact Or.inr (Or.inr (Or.inr (by dsimp only [s1]; omega)))
          unsent_progress := fun i r0 c0 ha hft hns hpos hum => by
            rcases hdue.unsent_progress i r0 c0 (hact_mp i r0 c0 ha) hft hns hpos hum with d1 | d2 | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl d2)
            · exact Or.inr (Or.inr (by dsimp only [s1]; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i r0 c0 ha => hdue.pending_report_pullable i r0 c0 (hact_mp i r0 c0 ha) }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev, he, CallsEv.time, HostEv.time,
      Option.some.injEq] at ht'
    exact ht'.symm
  have hOT : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads hrows hRel'.clock_inv hRel'.host_queue hreads' hrows'
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      exact Or.inl ⟨rfl, (hact_mp j rj c0 active).2.2.2.in_names⟩
    · intro n hn c0 hc0 hna
      exact Or.inl ⟨by rwa [hnames] at hn, hc0, fun ho => hna (hown_mpr n c0 ho)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  exact ⟨(.Refused .PortInUse, out), s1, [ev], hcall, hRel', hAt, hOT⟩

/-! ## Fresh passive OPEN (`Closed` slot with `reset = None`) -/

private theorem step_fresh_open_passive {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hcb : bound_of bound = ok cb)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_passive
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row lp cb = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key { s_in with rows := back (some row') } (l ++ [ev])
        (h ++ [.above (.call (.OpenPassive at_ lp bound, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨res, row', hop, hop_cl, -, -⟩ := open_passive_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row lp cb
  obtain ⟨rfl, hr'_st, hr'_lp, hr'_rp, hr'_bnd, hr'_op, hr'_gen, hr'_owes, hr'_now, hr'_nag, hr'_idl,
      hr'_ad, hr'_ka, hr'_ut, hr'_kaa, hr'_uta, hr'_ret, hr'_tos, hr'_hl, hr'_ch, hr'_ecn, hr'_cc,
      hr'_ts, hr'_rst, hr'_rep, hr'_tm, hr'_ack, hr'_sfin, hr'_rfin, hr'_sbs, hr'_sbst, hr'_sbl,
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd, hr'_kow, hr'_ftw, hr'_rcfg⟩ := hop_cl hcl
  obtain ⟨hcms', hr'_suna, hr'_smax, hr'_rnxt, hr'_redg, hr'_twf, hr'_ag, hr'_set⟩ :=
    open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row') }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  -- Construct fresh record `nm` and singleton incarnation `inc`
  let nm : Nat := slotRecordId at_ row'
  let aw : Lookup.Awaits AddressesRoutes.Address := ⟨tcpBoundAddr bound, UInt16.ofNat lp.val, none⟩
  let la : Option AddressesRoutes.Address := tcpBoundAddr bound
  let tg : Tagged Msg := ⟨none, some (.passive aw), .entry (.user t (.openPassive la))⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenPassive at_ lp bound, data, out)),
    .up (.answer (.Named { row := at_, generation := row'.generation }, out))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t (.openPassive la))],
      agreed := defaultAgreed, pair := passiveDummyPair lp cb }
  have hinc_log : entries inc.log = [.user t (.openPassive la)] := rfl
  have hinc_proto : inc.proto = [] := rfl
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hr'_gen]; exact wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem
    have hle := hrows.gen_mono at_ row row'.generation hslot hmem
    omega
  have hba_eq : boundToAddr cb = la := boundToAddr_of_bound_of hcb
  obtain ⟨net_p, hnet_p, hnet_la⟩ := passiveDummyPair_net lp cb
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨net_p, hnet_p, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact endpointTraceUntimed_openPassive_singleton config.receive_bytes key net_p defaultAgreed t la
      (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    refine hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by simp [tg, OpensOk, Ev.openCall, aw, la])⟩⟩
      hinc_ok trivial hht_le
      (fun nm' p _ hp => by
        have hst_empty : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = true := rfl
          rw [he0, hp0, hl0]
          cases awaitsAt nm (toHostLog l ++ [he]) <;> rfl
        rw [hst_empty] at hp; cases hp)
      (fun _ aw0 _ _ haw0 haw' => by
        have hnew := TcpLayerTopHandshakeSynRecvListenRules.stateOf_listening_some [inc] 1 _ aw0 haw0
        rw [awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl] at hnew
        obtain rfl := Option.some.inj hnew
        have hno := TcpLayerTopHandshakeOpenListen.passive_open_no_overlap hreads hrows hslot hcl hconf haw'
        rw [hba_eq] at hno
        exact hno)
      (fun _ _ _ _ _ h => by simp [tg] at h)
  -- `Kept`, `ClockInv`, `HostQueueInv`, `RowsInv`, `NotBeforeInv`, `DueInv`
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, aw, la, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := row'.generation }, out)]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row' = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt'] at hn; rw [hrow' j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt, by rw [hrow' at_]; simp⟩
      · exact ⟨n, hcnt'.trans hn, hj, by rw [hrow' j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hsub_nm : subLog nm (toHostLog (l ++ [ev])) = [tg] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.subLog_append, subLog_eq_nil_of_not_mem_names hfresh]
    simp [he, subLog]
  have hrow_nil : rowPendingReports row = [] := by
    obtain ⟨_, _, _, h2, -⟩ := hRel.host_queue.pending_reports_match
    by_contra hne; have := (h2 at_ row hslot).mpr hne; rw [hrep0] at this; cases this
  have hr'_rep_cl : row'.reports.close = conn.CloseReport.None := by
    have hcl0 : row.reports.close = conn.CloseReport.None := by
      cases h : row.reports.close <;> simp [rowPendingReports, h] at hrow_nil ⊢
    rw [hr'_rep]; exact hcl0
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine
      { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        not_ended := by rw [hinc_proto]; rfl
        not_awaiting_rst := by rw [hinc_proto]; rfl
        not_pending_abort := by rw [hinc_proto]; rfl
        no_abort_call := by rw [hinc_log]; rfl
        no_owed_rst := fun _ h => by rw [hinc_proto] at h; cases h
        no_pending_obl := (endpointFinished_openPassive_singleton config.receive_bytes key net_p defaultAgreed t la
          (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
        sent_le_now := fun _ _ => by rw [hinc_proto]; rfl
        pair_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st]; rfl
        listening_eq := by rw [hinc_log, hr'_st]; rfl
        listen_sync := fun _ =>
          ⟨rfl,
           by rw [hinc_log]; rfl,
           hinc_proto,
           by rw [hthl, awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
              simp [aw, hr'_bnd, hr'_lp, hba_eq, la],
           by intro e he0; rw [hinc_log, List.mem_singleton] at he0; subst he0
              rw [hr'_bnd, hba_eq],
           by intro x hx; rw [hsub_nm] at hx; simp [inc] at hx; subst hx; rfl⟩
        syn_sent_syns := fun h => by rw [hr'_st] at h; cases h
        syn_recv_passive := fun h => by rw [hr'_st] at h; cases h
        syn_recv_reopened := fun h => by rw [hr'_st] at h; cases h
        syn_recv_not_resumed := fun h => by rw [hr'_st] at h; cases h
        syn_recv_listen_carried := fun h => by rw [hr'_st] at h; cases h
        agreed_scaling_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        live_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        state_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_called_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_in_closing := fun h => by rw [hr'_st] at h; rcases h with h | h | h | h | h <;> cases h
        fin_sent_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        snd_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        unsent_syn_no_syns := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rcv_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_ack_window_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        early_above_next := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        kept_fin_backed := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rx_urgent_floor := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        agreed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        ts_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        settings_sync := by
          rw [hinc_log]
          simp [nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
            diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall,
            tcpEndpointConfig, conn.Settings.DEFAULT, conn.DEFAULT_R2_MS, hr'_set, hr'_op,
            conn.Conn.nagle, conn.Conn.user_timeout_ms, conn.Conn.keep_alive_ms, conn.Conn.tos,
            conn.Conn.hop_limit, TcpLayerTopTimersTickRow.seq_FAR_nat]
        cong_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ecn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        owed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        receive_mss_ok := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        path_room := fun _ he => by rw [hinc_proto] at he; cases he
        syn_unacked_no_text := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_ack_peer_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ecn_setup_syn_ack := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        urgent_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        alive_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ack_allowance_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        ack_timer_unacked := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        syn_probe_unanswered := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        tw_una_max := fun h => by rw [hr'_st] at h; cases h
        tw_probe_clear := fun h => by rw [hr'_st] at h; cases h
        tw_retransmit_clear := fun h => by rw [hr'_st] at h; cases h
        settings_reads := by
          rw [hinc_log]
          simp [tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
            lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_CHALLENGE_LIMIT,
            conn.DEFAULT_CHALLENGE_INTERVAL_MS]
        retrans_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rto_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        retrans_timer_ge_lastSend := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        last_send_rto := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        karn_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        sent_before := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        written_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        send_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_early_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      simp only [cs', hne_id, ↓reduceIte] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_other_back _ _ _ hne_id hm0⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hr'_rep]
  have assembled : RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧ DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · rcases hmem with hold | heq
              · have := hrows.gen_mono at_ row g hslot hold; omega
              · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
                dsimp only at hinj; rw [hinj]
            · rcases hmem with hold | heq
              · exact hrows.gen_mono j rj g hsj hold
              · exfalso; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hcms'
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rst]; exact hrst
            · exact hrows.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rep_cl
            · exact hrows.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows.est_fin_none j rj hsj established
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rbs]; exact hrows.rx_shift_eq at_ row hslot
            · exact hrows.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_ret]
              unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
              rfl
            · exact hrows.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨(fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨hr'_sfin, hr'_rfin, hr'_rbl,
                  by rw [hr'_redg, hr'_rnxt]; exact (hrows.pre_sync_clean at_ row hslot).1 hcl⟩),
                (fun h => by rw [hr'_st] at h; cases h)⟩
            · exact hrows.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · exact hrows.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              simp [inc] at hcar
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.reopen_no_syn_data n (hn.resolve_right hnn) c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exact ⟨(fun _ h1 => by rw [hinc_proto] at h1; cases h1),
                (fun _ h1 => by rw [hinc_proto] at h1; cases h1)⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.all_syns_ws n (hn.resolve_right hnn) c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso
              have hfr : nextStart inc.toConn = .fresh := rfl
              rw [hfr] at hns; cases hns
            · simp only [cs', hnn, ↓reduceIte] at hc0
              exact hrows.listen_start_clean n (hn.resolve_right hnn) c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · have hwf := hrows.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.2.2.1), (by rw [hr'_sbs]; exact hwf.2.2.2.1),
                (by rw [hr'_er]; exact hwf.2.2.2.2.1), (by rw [hr'_sck]; exact hwf.2.2.2.2.2.1),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
                Or.inl hr'_ka, Or.inl hr'_ut, (by simp [hr'_idl, hr'_ka, hr'_ut]),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨by simp [hr'_tm, conn.Timers.NONE], inc,
                  by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm_new, by omega⟩),
                (fun hft => by rw [hr'_st] at hft; exact False.elim hft)⟩
              · refine ⟨by rw [hr'_rbs]; exact hwf.1.1, by rw [hr'_rbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
              · refine ⟨by rw [hr'_sbs]; exact hwf.2.1.1, by rw [hr'_sbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
              · have hsb := hwf.2.2.2.2.2.2.1
                unfold TcpLayerSackInv.SackBoardInv at hsb ⊢
                rw [hr'_sck, hr'_suna, hr'_smax]; exact hsb
              · exact
                  { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
            · have hwf := hrows.slot_wf j rj hsj
              have hne_id := hslot_ne_nm j rj hja hsj
              refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
                exact ⟨hw, c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
              · intro hft
                rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            have hn_new := hn
            have hc0_new := hc0
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; simp, rfl, hrm_new⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0
              have hn_old := hn.resolve_right hnn
              have hcs : cs' n = cs n := by simp [cs', hnn]
              obtain ⟨hend, hrest, -⟩ := hrows.closed_inc_ended n hn_old c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
                (by rw [hcs]; exact hrows.reopen_no_syn_data n hn_old)
                (by rw [hcs]; exact hrows.listen_start_clean n hn_old)
                (hrows.all_syns_ws n hn_old c0 hc0)
                (host_time_le_latest_snoc (fun a ha ta hta => Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
                  (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)) rfl hlat_eq)
                hrec' hn_new hc0_new hend⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · rw [hr'_st] at hft1; exact False.elim hft1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_st] at hft2; exact False.elim hft2
              · exact hrows.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s at_ lp cb
            rw [hconf] at hbc; obtain rfl := ok_inj hbc
            have hno_conf : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → rj.state = .Listen →
                rj.ends.local_port = lp → bounds_overlap rj.bound cb = ok false := by
              intro j rj hja hsj hjl hjp
              have hov : ∃ b, bounds_overlap rj.bound cb = ok b := by
                cases rj.bound <;> cases cb <;> exact ⟨_, rfl⟩
              obtain ⟨b, hb⟩ := hov
              cases b with
              | false => exact hb
              | true => exact False.elim (by have := hbc_iff.mpr ⟨j, rj, hja, hsj, hjl, hjp, hb⟩; cases this)
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1a, hs1⟩
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨h2a, hs2⟩
              · exact False.elim (hne rfl)
              · rw [hr'_bnd, bounds_overlap_symm]
                exact hno_conf i2 r2 h2a hs2 hl2 (hp.symm.trans hr'_lp)
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_bnd]
                exact hno_conf i1 r1 h1a hs1 hl1 (hp.trans hr'_lp)
              · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
            · rw [hr'_ftw] at hftw; cases hftw
            · have hne_id := hslot_ne_nm j rj hja ha0.1
              have hres := hrows.reopen_saved_sync j rj c0 ha0 hftw
              simpa [cs', hne_id] using hres }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.persist_floor j rj c0 ha0
          persist_at_una := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · dsimp only [s']; rw [hi_clk]
              exact (hnb.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb.time_wait_exact j rj c0 ha0
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨by simp [hr'_tm, conn.Timers.NONE], hr'_twf⟩
            · exact hnb.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne hr'_uta)
            · exact hnb.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tm, conn.Timers.NONE] at hid
            · exact hnb.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · refine ⟨by simp [hr'_tm, conn.Timers.NONE, hr'_kaa, hr'_uta],
                fun _ => hr'_kow,
                fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩,
                fun h => by rw [hr'_idl] at h; cases h⟩
            · exact hnb.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rcfg]; exact hnb.rtt_min_floor at_ row hslot
            · exact hnb.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tm, conn.Timers.NONE]
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
            · exact hdue.owed_conn_replies j rj c0 ha0
          active_open_syn_due := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hdue.active_open_syn_due j rj c0 ha0
          fin_queued_ready := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · exact hdue.fin_queued_ready j rj c0 ha0 hq
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
              · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at heo; cases heo
            · obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hpw; cases hpw
            · obtain ⟨h1, h2⟩ := hdue.zwp_armed j rj c0 b ha0 hpw hlen
              refine ⟨fun heq => ?_, fun hlt => ?_⟩
              · rcases h1 heq with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
              · rcases h2 hlt with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · rcases hdue.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_st] at hft; exact False.elim hft
            · rcases hdue.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr (hr'_rst.trans hrst))
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
        clock_inv :=
          { key_eq := hi_k.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by dsimp only [s']; rw [hi_clk]; exact hclk_eq
            host_time_le := fun e he' ta hta => by
              dsimp only [s']; rw [hi_clk]
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
                subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            owed_cap_pos := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by dsimp only [s']; rw [hi_o, hi_ol]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by dsimp only [s']; rw [hi_o, hi_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              dsimp only [s']; rw [hi_t]; exact hRel.clock_inv.turn_bound n (hcnt'.symm.trans hn) hpos
            deferred_clock := fun hne => by
              dsimp only [s']; rw [hi_da, hi_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by dsimp only [s'] at hne; rwa [← hi_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_now]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) hclk_le
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le }
        host_queue :=
          { owed_match := by
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, by rw [howed_eq]; exact h1, by dsimp only [s']; rw [hi_ol]; exact h2,
                fun k hk => by dsimp only [s'] at hk ⊢; rw [hi_o, hi_os]; exact h3 k (by rwa [← hi_ol]),
                h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
              · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
                exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse',
                  (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rst, hrst] at hrst'; cases hrst'
                · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              dsimp only [s']; rw [hi_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              dsimp only [s']; rw [hi_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              dsimp only [s'] at hne ⊢; rw [hi_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hi_dm])
            deferred_mask_bits := by dsimp only [s']; rw [hi_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              dsimp only [s'] at hz ⊢; rw [hi_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hi_dm])
            reports_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_rep]; exact hrep0
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_ret]; unfold conn.RetransLimits.DEFAULT; rfl
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rep, hpend_eq, hrow_nil, hrep0]; simp
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  have hja : j ≠ at_ := by
                    intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
                  exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · rw [hpend_eq, hrow_nil] at hrp; cases hrp
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs', hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads hrows hRel'.clock_inv hRel'.host_queue hreads' assembled.1
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, prior⟩
      · right
        refine ⟨?_, ?_⟩
        · simp [AckDeadlinesOkCalls, hinc_proto]
        · intro i rx impossible; rw [hinc_proto] at impossible; cases impossible
      · left
        obtain ⟨slot, _, _, matched⟩ := prior
        have distinct := hslot_ne_nm j rj different slot
        exact ⟨by simp only [cs', distinct, ↓reduceIte], matched.in_names⟩
    · intro n named c0 member inactive
      rw [hnames_eq, List.mem_append, List.mem_singleton] at named
      by_cases same : n = nm
      · subst n
        simp only [cs', ↓reduceIte, List.mem_singleton] at member
        subst c0
        exact False.elim (inactive ⟨at_, row',
          (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
          by rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        simp only [cs', same, ↓reduceIte] at member
        exact ⟨named.resolve_right same, member,
          fun active => inactive (hown_mpr n c0 active)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  exact ⟨row', back, ev, hmut, hop, rfl, hRel', forward⟩

/-- A fresh passive OPEN with no reset to flush uses only the actual old
prefix's recovery certificate. Its timing follows the same source step. -/
theorem call_open_passive_fresh {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hcb : bound_of bound = ok cb) (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed) (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX) (hrep : row.reports.pending = false)
    (hconf : Tcp.listen_conflicts mem s at_ lp cb = ok false) :
    CallObl mem laws config key s l h now (.OpenPassive at_ lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) := by
    obtain ⟨_, _, _, found⟩ := hslot
    exact found
  obtain ⟨reuse, reusable, reuse_iff⟩ := row_reusable_spec laws s at_
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨row, read, hgen, hrep, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at reusable
  obtain ⟨refusal, refused, closed, _⟩ := open_passive_refusal_spec row
  have noRefusal : refusal = none := by
    unfold user.Conn.open_passive_refusal at refused
    rw [show row.incarnation.state = .Closed from hcl] at refused
    exact (ok_inj refused).symm
  rw [noRefusal] at refused
  obtain ⟨eff, clock, effective, _, _⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have noConflict : Tcp.listen_conflicts mem s1 at_ lp cb = ok false := by
    simpa [Tcp.listen_conflicts, s1] using hconf
  have reusable1 : Tcp.row_reusable mem s1 at_ = ok true := by
    simpa [Tcp.row_reusable, s1] using reusable
  obtain ⟨flushed, flush, equivalent⟩ := flush_row_reset_none_spec laws.rows s1 at_
    (Or.inr ⟨row, read, hrst⟩)
  obtain ⟨row', back, ev, mutable, opened, atClock, related, forward⟩ :=
    step_fresh_open_passive now eff at_ lp bound cb data out row hRel
      effective equivalent hcb hslot hcl hrst hgen hrep hconf
  let final : Tcp M Bf Rn Rw Ow := { flushed with rows := back (some row') }
  have call : (tcpHostApi mem).call s now (.OpenPassive at_ lp bound, data, out) =
      ok ((.Named { row := at_, generation := row'.generation }, out), final) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call
      rw [clock, bind_ok]
      simp only [uncurry_apply_pair]
      have sameClock : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [sameClock]
      unfold Tcp.host_open_passive
      simp only [hcb, s1, read, noConflict, refused, reusable1, flush, mutable, opened,
        bind_ok, uncurry_apply_pair, core.option.Option.is_none, Option.isNone,
        Bool.false_eq_true, ↓reduceIte]
      rfl)
  refine ⟨(.Named { row := at_, generation := row'.generation }, out), final,
    [ev], call, related, ?_, forward⟩
  intro e member t' time
  obtain rfl := List.mem_singleton.mp member
  exact (Option.some.inj (atClock.symm.trans time)).symm

#print axioms call_open_passive_fresh

/-! ## Complete `CallObl` for `TcpHostCall.OpenPassive` -/

theorem call_open_passive_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.OpenPassive row lp bound, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨cb, hcb, -⟩ := bound_of_spec bound
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
  cases o with
  | none => exact call_open_passive_refused_no_slot now row lp bound data out hRel ho
  | some c =>
    obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
    obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
    obtain ⟨bconf, hconf, -⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
    cases bconf with
    | true => exact call_open_passive_refused_port_in_use now row lp bound cb data out c hRel hcb ho hconf
    | false =>
      obtain ⟨oref, href, href_cl, href_ne⟩ := open_passive_refusal_spec c
      cases oref with
      | some e =>
        exact call_open_passive_refused_conn now row lp bound cb data out c e hRel hcb ho hconf href (href_ne e rfl)
      | none =>
        have hcl : c.state = .Closed := href_cl rfl
        obtain ⟨breus, hreus, hreus_iff⟩ := row_reusable_spec laws s row
        cases breus with
        | false =>
          exact call_open_passive_refused_not_reusable now row lp bound cb data out c hRel hcb ho hconf href hreus
        | true =>
          obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
          rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
          have hrow_lt : row.val < n_cnt.val := by
            by_contra hge
            have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
            rw [ho] at hnone; cases ok_inj hnone
          have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
          obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
          let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
          have hconf1 : Tcp.listen_conflicts mem s1 row lp cb = ok false := by
            simpa [Tcp.listen_conflicts, s1] using hconf
          have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
            simpa [Tcp.row_reusable, s1] using hreus
          cases hrst : c.reset with
          | None =>
            exact call_open_passive_fresh now row lp bound cb data out c hRel
              hcb hslot hcl hrst hgen hrep0 hconf
          | Owed ends sq tos hop ts_p ts_v ts_e =>
            have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
              hrst_cap (by rw [hrst]; simp)
            obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
              step_flush_row_reset_owed now eff row c ends sq tos hop ts_p ts_v ts_e hRel heff hslot hcl hrst hcap
            let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
            let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
            have heff_fl : eff.val = max s_fl.clock.val now.val := by
              rw [hfl_clk, heff]; omega
            have hconf_fl : Tcp.listen_conflicts mem s_fl row lp cb = ok false := by
              obtain ⟨bc, hbc, hbc_iff⟩ := listen_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row lp cb
              cases bc with
              | false => exact hbc
              | true =>
                exfalso
                obtain ⟨j, rj, hjr, hsj, hjl, hjp, hov⟩ := hbc_iff.mp rfl
                obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                obtain ⟨bc0, hbc0, hbc0_iff⟩ := listen_conflicts_spec laws.rows s n_cnt hcnt_s row lp cb
                rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hjl, hjp, hov⟩) (by decide)
            have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
              cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
            obtain ⟨row', back, ev, hmut, hop2, hev_t, hRel', hfw⟩ := step_fresh_open_passive now eff row lp bound cb data out row_fl
              hRel_fl heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
              hcb hslot_fl rfl rfl hgen hrep0 hconf_fl
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
            have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
              have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
              change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
              rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
            rw [hclk_eq_fl] at hev_t hfw
            have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
                ok ((.Named { row := row, generation := row'.generation }, out), s') :=
              tcpHostApi_call_eq (by
                unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]
                unfold Tcp.host_open_passive
                simp only [hcb, s1, ho, hconf1, href, hreus1, hfl, hmut, hop2, bind_ok, uncurry_apply_pair,
                  core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                rfl)
            have hRel_comb : TcpTopRel mem laws config key s' (l ++ [ev_fl, ev])
                (h ++ [.above (.call (.OpenPassive row lp bound, data, out)),
                       .up (.answer (.Named { row := row, generation := row'.generation }, out))]) := by
              simpa [List.append_assoc] using hRel'
            have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
              rcases he' with rfl | rfl
              · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
              · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
            have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
              simpa [List.append_assoc] using hfw (hOT_fl recoverable)
            exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

/-! ## Fresh active OPEN (`Closed` slot with `reset = None`) -/

theorem step_fresh_open_active_with_estimator {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      (mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t) ∧
      ev = .host (.conn (slotRecordId at_ row')
        ⟨none, some (.active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩),
          .entry (.user t (.openActive (some (tcpToAddr la)) false none))⟩) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row
        (back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } })) at_ =
        ok (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto defaultAgreed
          ([.user t (.openActive (some (tcpToAddr la)) false none)] : List (Entry Msg))).estimate := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_adv, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨row', rowFacts, emptyEstimator⟩ := open_active_full_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row ends eff href
  obtain ⟨hoa, hr'_st, hr'_gen, hr'_ends, hr'_op, hr'_now, hr'_owes, _, hr'_txm,
      hr'_ack, hr'_isn, hr'_rst, hr'_repp, hr'_iss, hr'_una, hr'_nxt, hr'_max, hr'_wnd, hr'_mwnd,
      hr'_sfin, hr'_sbs, hr'_sbst, hr'_sbl, hr'_irs, hr'_rnxt, hr'_redg, hr'_rbs, hr'_rbst, hr'_rbl,
      hr'_er, hr'_el, hr'_rfin, hr'_sr, hr'_sl, hr'_nag, hr'_idl, hr'_ad, hr'_ka, hr'_ut, hr'_kaa,
      hr'_uta, _, hr'_r2m, hr'_r2s, hr'_unas, hr'_r1a, hr'_nega, hr'_tos, hr'_hl, hr'_repen,
      hr'_ch, hr'_ecn, hr'_cc, hr'_ts, hr'_rsh_le, hr'_rsh_eq, _, _, hr'_tr, hr'_tp, hr'_ttw, hr'_ta,
      hr'_tw, hr'_cd⟩ := rowFacts
  obtain ⟨hcms', hr'_rep, hr'_rep_cl, hr'_rc_val, hr'_rcfg_eq, hr'_rt_bnd, hr'_rto_eq, hr'_sst,
      hr'_kaf, hr'_os, hr'_lh, hr'_ti, hr'_cgwf, hr'_ss0, hr'_stamps_off, hr'_kow, hr'_ftw, hr'_twf,
      hr'_ps, hr'_hrx, hr'_urg, hr'_prb, hr'_pa, hr'_karn, hr'_rmss_ok, hr'_ag_ecn, hr'_set⟩ :=
    open_active_extra_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) row row' ends eff hcl href hoa
  let row_ts : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  have hr'_rto_lo : 1000 ≤ row'.rtt.rto.val := by omega
  have hr'_rto_hi : row'.rtt.rto.val ≤ 60000 := by omega
  have hr'_ss_le : row'.agreed.send_shift.val ≤ 14 := by simp [hr'_ss0]
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row_ts) }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row_ts
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row_ts) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
    intro j; rw [hrow1 j]; by_cases hja : j = at_ <;> simp [hja, hi_row j]
  -- Clean witness `cs` outside `names (toHostLog l)` so `recordAt cs` is empty for non-names
  obtain ⟨cs0, hreads0, hrows0, hnb0, hdue0⟩ := hRel.witness
  let cs : Nat → List (Inc Msg) := fun n => if n ∈ names (toHostLog l) then cs0 n else []
  have hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs :=
    hostReads_clean hreads0
  have hcs_mem : ∀ n, n ∈ names (toHostLog l) → cs n = cs0 n := fun n hn => by simp [cs, hn]
  -- Fresh record `nm` and singleton incarnation `inc`
  let nm : Nat := slotRecordId at_ row'
  let op : HostForm.Opens := .active (UInt16.ofNat lp.val) ⟨tcpToAddr ra, UInt16.ofNat rp.val⟩
  let uc : UserCall := .openActive (some (tcpToAddr la)) false none
  let tg : Tagged Msg := ⟨none, some op, .entry (.user t uc)⟩
  let he : HostEv Msg := .conn nm tg
  let ev : CallsEv Msg := .host he
  let xs : List LayerEv := [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
    .up (.answer (.Named { row := at_, generation := row'.generation }, out))]
  let inc : Inc Msg :=
    { start := .fresh, carried := [], own := [.entry (.user t uc)],
      agreed := defaultAgreed, pair := endsToPair ends }
  have hinc_log : entries inc.log = [.user t uc] := rfl
  have hinc_proto : inc.proto = [] := rfl
  have hgen_val : row'.generation.val = row.generation.val + 1 := by
    rw [hr'_gen]; exact wrapping_add_one_of_ne_max row.generation hgen
  have hfresh : nm ∉ names (toHostLog l) := by
    intro hmem; have hle := hrows0.gen_mono at_ row row'.generation hslot hmem; omega
  obtain ⟨hp_loc, hp_rem, hp_net, hnet_la⟩ := network_of_facts lp rp hnet
  obtain ⟨-, -, hrem_valid⟩ := open_active_refusal_none_facts row ends href
  have hinc_ok : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
    refine ⟨netOf net, hp_net, (fun e he0 => by simp [inc] at he0; subst he0; trivial), ?_⟩
    exact endpointTraceUntimed_openActive_singleton config.receive_bytes key (netOf net)
      defaultAgreed t (tcpToAddr la) hnet_la hrem_valid
  have hthl : toHostLog (l ++ [ev]) = toHostLog l ++ [he] := by rw [toHostLog_append]; rfl
  have hht_le : ∀ a ∈ toHostLog l, ∀ ta tb, a.time = some ta → tg.ev.time = some tb → ta ≤ tb := by
    intro a ha ta tb hta htb
    simp only [tg, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
      (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)
  -- Prove active-open collision freedom from `connect_conflicts = ok false`
  obtain ⟨bc_c, hbc_c, hbc_c_iff⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s at_ ends
  rw [hconf] at hbc_c; obtain rfl := ok_inj hbc_c
  have hno_tcb_ends : ∀ nm', nm' ≠ nm → endsToPair ends ∉ (recordAt cs (toHostLog l) nm').tcbs := by
    intro nm' _ hmem_tcb
    by_cases hnm'_in : nm' ∈ names (toHostLog l)
    · have hrec' := hreads.1 nm' hnm'_in
      have htot : (subLog nm' (toHostLog l)).length = totalOwn (cs nm') := by
        simpa [totalOwn] using congrArg List.length hrec'.2.2.2.2.2.1
      have hne_cs : cs nm' ≠ [] := by
        obtain ⟨c0, rest, hc0, -⟩ := hrec'.1; rw [hc0]; simp
      let init' := (cs nm').dropLast
      let c_last := (cs nm').getLast hne_cs
      have hsp : cs nm' = init' ++ [c_last] := (List.dropLast_append_getLast hne_cs).symm
      have hcur : current (cs nm') (subLog nm' (toHostLog l)).length = some (c_last, c_last.log) := by
        rw [htot, hsp, current_append_right init' [c_last] (by simp) (by rw [totalOwn_append]; omega)]
        have hsub : totalOwn (init' ++ [c_last]) - totalOwn init' = c_last.own.length := by
          rw [totalOwn_append, totalOwn_cons, totalOwn_nil]; omega
        simp [current, hsub, Conn.log]
      unfold recordAt stateOf at hmem_tcb
      rw [hcur] at hmem_tcb; dsimp only at hmem_tcb
      split at hmem_tcb
      · cases hmem_tcb
      · rename_i hne_end
        have hne_end' : ended c_last.proto = false := by cases h0 : ended c_last.proto <;> simp_all [Conn.proto]
        have hc_in_cs0 : c_last ∈ cs0 nm' := by
          rw [← hcs_mem nm' hnm'_in, hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
        have hown : ActiveRowOwns mem laws s l nm' c_last := by
          by_contra hno
          have hend := (hrows0.closed_inc_ended nm' hnm'_in c_last hc_in_cs0 hno).1
          rw [hend] at hne_end'; cases hne_end'
        obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
        split at hmem_tcb
        · split at hmem_tcb
          · cases hwa : awaitsAt nm' (toHostLog l) <;> simp [hwa] at hmem_tcb
          · rename_i hnot_lis
            split at hmem_tcb
            · simp only [List.mem_singleton] at hmem_tcb
              have hft_j : HasFourTuple rj.state := by
                cases hstj : rj.state with
                | Closed => exact absurd hstj hne_cl
                | Listen => exact absurd (hrm_j.listen_sync hstj).1 hnot_lis
                | _ => trivial
              have hja : j ≠ at_ := by
                intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
              have hends_eq : rj.ends = ends := endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
              exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
            · cases hmem_tcb
        · rename_i hne_st
          simp only [List.mem_singleton] at hmem_tcb
          have hft_j : HasFourTuple rj.state := by
            cases hstj : rj.state with
            | Closed => exact absurd hstj hne_cl
            | Listen =>
              exfalso; apply hne_st
              change (phase c_last.agreed c_last.proto == .start) = true
              rw [hrm_j.phase_eq]; simp [rowPhase, hstj]
            | _ => trivial
          have hja : j ≠ at_ := by
            intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
            obtain rfl := Option.some.inj (ok_inj hr2); rw [hcl] at hft_j; exact hft_j
          have hends_eq : rj.ends = ends := endsToPair_inj ((hrm_j.pair_eq hft_j).trans hmem_tcb.symm)
          exact absurd (hbc_c_iff.mpr ⟨j, rj, hja, hsj, hft_j, hends_eq⟩) (by decide)
    · unfold recordAt stateOf at hmem_tcb
      simp [cs, hnm'_in, current] at hmem_tcb
  let cs' : Nat → List (Inc Msg) := fun n => if n = nm then [inc] else cs n
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hthl]
    refine hostReads_snoc_fresh_conn hreads nm tg inc hfresh rfl rfl rfl
      (fun h => by rw [hinc_proto] at h; cases h)
      ⟨(fun _ h => by cases h), (fun h => by simp [tg, Ev.addressed] at h),
        ⟨(fun _ _ _ h => by simp [tg, Ev.ends] at h), (by
          simp [tg, OpensOk, Ev.openCall, op, uc, inc, ends, hp_loc, hp_rem])⟩⟩
      hinc_ok trivial hht_le
      (fun nm' p hne hp => by
        have hst_eq : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [endsToPair ends] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = false := rfl
          have ha0 : activeOpen inc.log = true := rfl
          rw [he0, hp0, hl0, ha0]; rfl
        rw [hst_eq, List.mem_singleton] at hp; subst hp
        exact hno_tcb_ends nm' hne)
      (fun _ _ _ _ haw _ => by
        have hl_nil : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).listening = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          have hl0 : listens inc.log = false := rfl
          have ha0 : activeOpen inc.log = true := rfl
          rw [he0, hp0, hl0, ha0]; rfl
        rw [hl_nil] at haw; cases haw)
      (fun _ _ _ _ p _ hp nm' hne => by
        rcases hp with hx | rfl
        · cases hx
        · exact hno_tcb_ends nm' hne)
  -- `Kept`, `ClockInv`, `HostQueueInv`, `RowsInv`, `NotBeforeInv`, `DueInv`
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing rfl ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now rfl
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l); exact Nat.max_comm _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState; rw [owedFrom_append]; cases owedFrom OwedState.empty l <;> rfl
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports; rw [pendingReportsFrom_append]; cases pendingReportsFrom [] l <;> rfl
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs', hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd',
      unmatchedIcmpOk_append hRel.kept.allowed.2.2.2.2.1 (by simp [ev]),
      TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl⟩, ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simp [ev, he, tg, xs, CallsEv.below, HostEv.below, Tagged.below, TcpProtoSpec.Ev.below, tookBelow]
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simp [ev, he, tg, op, uc, xs, CallsEv.above, HostEv.above, Tagged.above, TcpProtoSpec.Ev.above, UserCall.toAsk, tookAbove, tcpReading]
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      refine forall₂_append hRel.kept.up ?_
      change List.Forall₂ tcpReading.up
        [Told.answer (.Named { row := at_, generation := row'.generation }, out)]
        [Up.named (tcpNameId { row := at_, generation := row'.generation })]
      exact List.Forall₂.cons rfl List.Forall₂.nil
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simp [xs, downs, ev, he, tg, CallsEv.down, HostEv.down, Tagged.down])
  have hslot_cases : ∀ j rj, SlotSome mem s' j rj ↔
      (at_ = j ∧ row_ts = rj) ∨ (j ≠ at_ ∧ SlotSome mem s j rj) := by
    intro j rj; constructor
    · rintro ⟨n, hn, hj, hr⟩
      rw [hcnt'] at hn; rw [hrow' j] at hr
      by_cases hja : j = at_
      · subst j; simp only [↓reduceIte] at hr; exact Or.inl ⟨rfl, Option.some.inj (ok_inj hr)⟩
      · simp only [hja, ↓reduceIte] at hr; exact Or.inr ⟨hja, n, hn, hj, hr⟩
    · rintro (⟨rfl, rfl⟩ | ⟨hne, n, hn, hj, hr⟩)
      · exact ⟨n_cnt, hcnt'.trans hcnt_s, hat_lt, by rw [hrow' at_]; simp⟩
      · exact ⟨n, hcnt'.trans hn, hj, by rw [hrow' j]; simp [hne, hr]⟩
  have hslot_ne_nm : ∀ j rj, j ≠ at_ → SlotSome mem s j rj → slotRecordId j rj ≠ nm := fun j rj hja _ heq =>
    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
  have hnames_eq : names (toHostLog (l ++ [ev])) = names (toHostLog l) ++ [nm] := by
    rw [hthl, TcpLayerTopHandshakeHostLog.names_append]; rfl
  have hno_obl_new : NoPendingEndpointObligations tcpEndpointConfig defaultAgreed (entries inc.log) false := by
    rw [hinc_log]
    refine ⟨(fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ hi => by cases i <;> simp at hi),
      (fun i _ _ _ _ _ _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi),
      (fun i _ hi => by cases i <;> simp at hi)⟩
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row_ts inc := by
    refine rowMatchesInc_set_ts_offset ts_off
      { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        not_ended := by rw [hinc_proto]; rfl
        not_awaiting_rst := by rw [hinc_proto]; rfl
        not_pending_abort := by rw [hinc_proto]; rfl
        no_abort_call := by rw [hinc_log]; rfl
        no_owed_rst := fun _ h => by rw [hinc_proto] at h; cases h
        no_pending_obl := hno_obl_new
        sent_le_now := fun _ _ => by rw [hinc_proto]; rfl
        pair_eq := fun _ => by rw [hr'_ends]
        phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st, hr'_iss, hr'_max]; rfl
        listening_eq := by rw [hinc_log, hr'_st]; rfl
        listen_sync := fun h => by rw [hr'_st] at h; cases h
        syn_sent_syns := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        syn_recv_passive := fun h => by rw [hr'_st] at h; cases h
        syn_recv_reopened := fun h => by rw [hr'_st] at h; cases h
        syn_recv_not_resumed := fun h => by rw [hr'_st] at h; cases h
        syn_recv_listen_carried := fun h => by rw [hr'_st] at h; cases h
        agreed_scaling_sync := fun _ hns => False.elim (hns hr'_st)
        live_sync := fun _ => ⟨by rw [hinc_log]; rfl, fun _ => rfl⟩
        state_sync := fun _ => by rw [hinc_proto, hr'_st]; exact ⟨rfl, rfl, rfl, rfl⟩
        fin_called_iff := fun _ => by rw [hinc_log]; simp [Entry.closeCall, hr'_sfin]
        fin_in_closing := fun h => by rw [hr'_st] at h; rcases h with h | h | h | h | h <;> cases h
        fin_sent_iff := fun _ =>
          ⟨(fun _ h => by rw [hr'_sfin] at h; cases h),
           (fun _ => by rw [hinc_proto]; rfl)⟩
        snd_sync := fun _ hlt => by rw [hr'_iss, hr'_max] at hlt; omega
        unsent_syn_no_syns := fun _ _ => by rw [hinc_proto]; rfl
        rcv_sync := fun _ hns => False.elim (hns hr'_st)
        rx_ack_window_sync := fun _ => by rw [hinc_proto, hr'_hrx]; rfl
        rx_urgent_sync := fun _ hns => False.elim (hns hr'_st)
        early_above_next := fun _ r hr => by rw [hr'_el] at hr; simp [TcpLayerSackInv.boardOf] at hr
        kept_fin_backed := fun _ queued => by
          have empty : keptPeerFin row' = none := (keptPeerFin_none_iff row').mpr (by
            rintro ⟨_, lower, upper⟩
            rw [hr'_rnxt] at lower
            rw [hr'_redg] at upper
            omega)
          rw [empty] at queued
          cases queued
        rx_urgent_floor := fun _ hns => False.elim (hns hr'_st)
        agreed_sync := fun _ hns => False.elim (hns hr'_st)
        our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        ts_sync := fun _ hon => by rw [hr'_stamps_off] at hon; cases hon
        settings_sync := by
          rw [hinc_log]
          simp [uc, nagleOn, cubicOn, r2Now, r2AboveR1, userTimeoutNow, keepAliveNow, reportsOn,
            diffservNow, ttlNow, openedPassively, settingsNow, Settings.read, lastCall, tcpEndpointConfig,
            hr'_nag, hr'_cc, conn.Cc.DEFAULT, hr'_r2m, hr'_ut, hr'_ka,
            hr'_repen, hr'_tos, hr'_hl, hr'_op, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_R2_MS,
            TcpLayerTopTimersTickRow.seq_FAR_nat]
        cong_sync := fun _ hest => by
          rw [hinc_proto] at hest; simp [established, sndState, withPrefix, withPrefixAux, SndState.init] at hest
        ecn_sync := fun _ =>
          ⟨(fun h => by rw [hinc_proto] at h; simp [ectEver, txs] at h),
           (fun h => by rw [hinc_proto] at h; simp [ecnMayMark, ourSyns, txs] at h),
           (fun h => by rw [hinc_proto] at h; simp [ecnRequired, txs] at h),
           (by rw [hinc_proto, hr'_ecn]; simp [eceOn, rxs, conn.EcnState.OFF]),
           (fun h => by rw [hinc_proto] at h; simp [cwrPending, withPrefix, withPrefixAux] at h),
           (fun h _ => by rw [hr'_ecn] at h; simp [conn.EcnState.OFF] at h),
           (fun h => by
             rw [hr'_una, hr'_max, hr'_ecn] at h
             simp [seq.CYCLE, conn.EcnState.OFF] at h),
           (fun _ h => by rw [hr'_ecn] at h; simp [conn.EcnState.OFF] at h),
           (fun _ i _ _ hi => by rw [hinc_log] at hi; cases i <;> simp at hi)⟩
        owed_sync := fun _ r hr => by rw [hinc_proto] at hr; cases hr
        receive_mss_ok := fun _ => hr'_rmss_ok
        path_room := fun _ he => by rw [hinc_proto] at he; cases he
        syn_unacked_no_text := fun _ _ h => by rw [hr'_st] at h; cases h
        syn_ack_peer_sync := fun _ hst => by rw [hr'_st] at hst; rcases hst with h | h <;> cases h
        ecn_setup_syn_ack := fun _ hecn => by rw [hr'_ag_ecn] at hecn; cases hecn
        urgent_sync := fun _ => by rw [hinc_log]; simp [urgentEndOffset, prefixes, prefixesAux, uc, hr'_urg]
        alive_sync := fun _ =>
          ⟨by rw [hr'_prb]; exact Nat.zero_le _,
           (fun h => by rw [hr'_idl] at h; cases h),
           fun _ => by rw [hinc_proto, hr'_pa]; simp [probesAnswered, withPrefix, withPrefixAux]⟩
        ack_allowance_sync := fun _ hns => False.elim (hns hr'_st)
        ack_timer_unacked := fun _ hns => False.elim (hns hr'_st)
        syn_probe_unanswered := fun _ _ => hr'_pa
        tw_una_max := fun h => by rw [hr'_st] at h; cases h
        tw_probe_clear := fun h => by rw [hr'_st] at h; cases h
        tw_retransmit_clear := fun h => by rw [hr'_st] at h; cases h
        settings_reads := by
          rw [hinc_log]
          simp [uc, tsOfferSetting, challengeLimitNow, challengeIntervalNow, settingsNow, Settings.read,
            lastCall, tcpEndpointConfig, hr'_set, conn.Settings.DEFAULT, conn.DEFAULT_CHALLENGE_LIMIT,
            conn.DEFAULT_CHALLENGE_INTERVAL_MS]
        retrans_sync := fun _ hlt => by rw [hr'_una, hr'_max] at hlt; omega
        rto_sync := fun _ => by
          rw [hinc_log]; dsimp only [inc]
          have hrt1 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).rto = 1000 := rfl
          have hrt2 : (rtoAfter tcpEndpointConfig.rto defaultAgreed ([Entry.user t uc] : List (Entry Msg))).shortSyn = false := rfl
          rw [hrt1, hrt2, hr'_rto_eq, hr'_sst]; exact ⟨le_rfl, rfl⟩
        retrans_timer_ge_lastSend := fun _ hne => False.elim (hne hr'_tr)
        last_send_rto := fun _ _ y _ _ hout _ => by
          rw [hinc_proto] at hout
          simp [outstanding, sndState, withPrefix, withPrefixAux, SndState.init] at hout
        karn_sync := fun _ =>
          ⟨(fun h => by rw [hr'_karn] at h; cases h),
           (fun _ _ _ _ _ _ _ _ _ y h1 h2 _ => by rw [hr'_una] at h1; rw [hr'_max] at h2; omega)⟩
        sent_before := fun _ y h1 h2 => by rw [hr'_sbl] at h2; simp at h2; omega
        written_eq := fun _ => by
          rw [hinc_log]
          simp [uc, written, sendStream, sentNew, prefixes, prefixesAux, textStart, hr'_iss, hr'_una, hr'_max, hr'_sbl]
        send_buf_bytes := fun _ => by
          rw [hinc_log]
          simp [uc, sendStream, textStart, hr'_sfin, hr'_iss, hr'_una, hr'_sbl]
        recv_buf_bytes := fun _ hns => False.elim (hns hr'_st)
        recv_early_bytes := fun _ hns => False.elim (hns hr'_st) }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)]; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact b5, b6, b7⟩ }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { hm with
      in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hm.listen_sync hl
        exact ⟨a1, a2, a3, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a4; exact a4, a5,
          by rw [hthl, subLog_snoc_ne (Ne.symm hne)] at a6; exact a6⟩
      syn_recv_listen_carried := fun hsr hop hftw => by
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hm.syn_recv_listen_carried hsr hop hftw
        exact ⟨b1, b2, b3, b4, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at b5; exact b5, b6, b7⟩ }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row_ts = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs0 l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row_ts = nm from rfl, ↓reduceIte,
        List.getLast?_singleton, Option.some.injEq] at hlast
      exact Or.inl ⟨rfl, rfl, hlast⟩
    · have hne_id := hslot_ne_nm j rj hja hsj
      have hrm_old := hrm_other_back _ _ _ hne_id hm0
      simp only [cs', hne_id, ↓reduceIte, cs, hrm_old.in_names] at hlast
      exact Or.inr ⟨hja, hsj, hne, hlast, hrm_old⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s' (l ++ [ev]) n c0 := by
    rintro n c0 ⟨j, rj, hsj, hne, hid, hm0⟩
    have hja : j ≠ at_ := by
      intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
      obtain rfl := Option.some.inj (ok_inj hr2); exact hne hcl
    have hne_id : n ≠ nm := by rw [← hid]; exact hslot_ne_nm j rj hja hsj
    exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hne, hid, hrm_other n rj c0 hne_id hm0⟩
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    obtain ⟨_, _, _, h2, -⟩ := hRel.host_queue.pending_reports_match
    have hrow_nil : rowPendingReports row = [] := by
      by_contra hne; have ht := (h2 at_ row hslot).mpr hne; rw [hrep0] at ht; cases ht
    exact hr'_rep.trans hrow_nil.symm
  have assembled : RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧ DueInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_⟩
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows0.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · dsimp only [row_ts]
              rcases hmem with hold | heq
              · have := hrows0.gen_mono at_ row g hslot hold; omega
              · have hinj := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
                dsimp only at hinj; rw [hinj]
            · rcases hmem with hold | heq
              · exact hrows0.gen_mono j rj g hsj hold
              · exfalso; exact hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hcms'
            · exact hrows0.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rst.trans hrst
            · exact hrows0.live_no_reset j rj hsj hne
          live_no_close_report := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hr'_rep_cl
            · exact hrows0.live_no_close_report j rj hsj hne
          est_fin_none := fun j rj hsj established => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_st] at established; cases established
            · exact hrows0.est_fin_none j rj hsj established
          rx_shift_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_rbs]; exact hrows0.rx_shift_eq at_ row hslot
            · exact hrows0.rx_shift_eq j rj hsj
          retrans_limits_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · rw [hr'_r2s]
              unfold conn.RetransLimits.DEFAULT conn.MIN_R2_SYN_MS
              rfl
            · exact hrows0.retrans_limits_wf j rj hsj
          syn_una_iss_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨fun _ => by change row'.send.una = row'.send.iss; rw [hr'_una, hr'_iss],
                     fun _ => Or.inl hr'_st⟩
            · exact hrows0.syn_una_iss_sync j rj hsj hft
          ts_offset_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · dsimp only [row_ts]; rw [hr'_ends]; dsimp only [ends]; cases net <;> exact hts_sync
            · exact hrows0.ts_offset_sync j rj hsj hft
          receive_shift_sync := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · dsimp only [row_ts]; rw [hr'_st]; exact hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot)
            · exact hrows0.receive_shift_sync j rj hsj hft
          pre_sync_clean := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨(fun h => by rw [hr'_st] at h; cases h),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ⟨hr'_rfin, hr'_rbl, by rw [hr'_max, hr'_iss]; omega,
                  hr'_rsh_eq.trans (hrows0.rx_shift_eq at_ row hslot), hr'_el⟩)⟩
            · exact hrows0.pre_sync_clean j rj hsj
          send_max_le_buf := fun j rj hsj hft => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · change row'.send.max.val ≤ textStart row' + row'.send_buffer.len.val +
                (match row'.send.fin with
                | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0
                | _ => 0)
              simp [textStart, hr'_max, hr'_iss, hr'_una, hr'_sbl, hr'_sfin]
            · exact hrows0.send_max_le_buf j rj hsj hft
          reopen_no_syn_data := fun n hn c0 hc0 y m hcar => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              simp [inc] at hcar
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.reopen_no_syn_data n hn_old c0 hc0 y m hcar
          all_syns_ws := fun n hn c0 hc0 hnc => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exact ⟨(fun _ h1 => by rw [hinc_proto] at h1; cases h1),
                (fun _ h1 => by rw [hinc_proto] at h1; cases h1)⟩
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.all_syns_ws n hn_old c0 hc0 hnc
          listen_start_clean := fun n hn c0 hc0 hns => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso
              have hfr : nextStart inc.toConn = .fresh := rfl
              rw [hfr] at hns; cases hns
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              exact hrows0.listen_start_clean n hn_old c0 hc0 hns
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · dsimp only [row_ts]
              have hwf := hrows0.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.2.2.1), (by rw [hr'_sbs]; exact hwf.2.2.2.1),
                (by rw [hr'_er]; exact hwf.2.2.2.2.1), (by rw [hr'_sr]; exact hwf.2.2.2.2.2.1),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
                Or.inl hr'_ka, Or.inl hr'_ut, (by
                  change row'.idle = .Off ↔
                    row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR
                  simp [hr'_idl, hr'_ka, hr'_ut]),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun h => by rw [hr'_st] at h; cases h),
                (fun _ => ?_)⟩
              · refine ⟨by rw [hr'_rbs]; exact hwf.1.1, by rw [hr'_rbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_rbst]; exact hpos, fun _ => ⟨by simp [hr'_rbst], by simp [hr'_rbl]⟩⟩
              · refine ⟨by rw [hr'_sbs]; exact hwf.2.1.1, by rw [hr'_sbl]; exact Nat.zero_le _,
                  fun hpos => by rw [hr'_sbst]; exact hpos, fun _ => ⟨by simp [hr'_sbst], by simp [hr'_sbl]⟩⟩
              · exact
                  { len_le := by rw [hr'_sl]; exact Nat.zero_le _
                    apart := by rw [hr'_sl]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_sl] at hx; simp [TcpLayerSackInv.boardOf] at hx }
              · exact
                  { len_le := by rw [hr'_el]; exact Nat.zero_le _
                    apart := by rw [hr'_el]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
                    within := fun x hx => by rw [hr'_el] at hx; simp [TcpLayerSackInv.boardOf] at hx }
              · exact ⟨by rw [hr'_iss], by rw [hr'_iss, hr'_una], by rw [hr'_una, hr'_nxt],
                  by rw [hr'_nxt, hr'_max], by rw [hr'_max]; simp [seq.CYCLE, seq.LIMIT],
                  by rw [hr'_max, hr'_una]; simp, by rw [hr'_wnd]; simp, by rw [hr'_mwnd]; simp,
                  hr'_ss_le, hr'_rsh_le,
                  by rw [hr'_irs], by rw [hr'_irs, hr'_rnxt], by rw [hr'_rnxt, hr'_redg],
                  by rw [hr'_redg, hr'_rnxt]; simp, by rw [hr'_redg, hr'_rnxt]; simp,
                  by rw [hr'_redg]; simp [seq.CYCLE, seq.LIMIT],
                  hr'_rc_val, hr'_rt_bnd, hr'_rto_lo, hr'_rto_hi,
                  by rw [hr'_kaf, hr'_now], by rw [hr'_unas, hr'_now],
                  by rw [hr'_os, hr'_now], by rw [hr'_lh, hr'_now],
                  hr'_txm, hr'_cgwf, (fun _ hfin => by rw [hr'_sfin] at hfin; cases hfin),
                  by rw [hr'_redg, hr'_rnxt]; simp, Or.inl hr'_ps,
                  inc, (by change (cs' nm).getLast? = some inc; simp [cs']), hrm_new, by omega⟩
            · have hwf := hrows0.slot_wf j rj hsj
              have hne_id := hslot_ne_nm j rj hja hsj
              refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
                hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
              · intro hl; obtain ⟨hw, c0, hlast, hm, hgp⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hl
                exact ⟨hw, c0, by simp [cs', hne_id, cs, hm.in_names, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
              · intro hft
                rcases hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft with
                  ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
                  c0, by simp [cs', hne_id, cs, hm.in_names, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            have hn_new := hn
            have hc0_new := hc0
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row_ts, (hslot_cases at_ row_ts).mpr (Or.inl ⟨rfl, rfl⟩),
                by dsimp only [row_ts]; rw [hr'_st]; simp, rfl, hrm_new⟩
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              have hcs : cs' n = cs0 n := by simp [cs', hnn, cs, hn_old]
              obtain ⟨hend, hrest, -⟩ := hrows0.closed_inc_ended n hn_old c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              exact ⟨hend, hrest, fun hrec' => closed_ack_of_recoverable_latest hreads'
                (by rw [hcs]; exact hrows0.reopen_no_syn_data n hn_old)
                (by rw [hcs]; exact hrows0.listen_start_clean n hn_old)
                (hrows0.all_syns_ws n hn_old c0 hc0)
                (host_time_le_latest_snoc (fun a ha ta hta => Nat.le_trans (hRel.clock_inv.host_time_le a ha ta hta)
                  (by rw [hRel.clock_inv.clock_eq]; exact Nat.le_max_right _ _)) rfl hlat_eq)
                hrec' hn_new hc0_new hend⟩
          unique_tcb := fun i1 i2 r1 r2 hne hs1 hs2 hft1 hft2 => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨h1a, hs1⟩
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨h2a, hs2⟩
              · exact False.elim (hne rfl)
              · intro heq; rw [hr'_ends] at heq
                exact absurd (hbc_c_iff.mpr ⟨i2, r2, h2a, hs2, hft2, heq.symm⟩) (by decide)
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · intro heq; rw [hr'_ends] at heq
                exact absurd (hbc_c_iff.mpr ⟨i1, r1, h1a, hs1, hft1, heq⟩) (by decide)
              · exact hrows0.unique_tcb i1 i2 r1 r2 hne hs1 hs2 hft1 hft2
          unique_listen := fun i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp => by
            rcases (hslot_cases i1 r1).mp hs1 with ⟨rfl, rfl⟩ | ⟨-, hs1⟩
            · rw [hr'_st] at hl1; cases hl1
            · rcases (hslot_cases i2 r2).mp hs2 with ⟨rfl, rfl⟩ | ⟨-, hs2⟩
              · rw [hr'_st] at hl2; cases hl2
              · exact hrows0.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp
          reopen_saved_sync := fun j rj c0 ha hftw => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨hja, ha0⟩
            · rw [hr'_ftw] at hftw; cases hftw
            · have hne_id := hslot_ne_nm j rj hja ha0.1
              have hres := hrows0.reopen_saved_sync j rj c0 ha0 hftw
              simpa [cs', hne_id, cs, ha0.2.2.2.in_names] using hres }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tr)
            · exact hnb0.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tp)
            · exact hnb0.persist_floor j rj c0 ha0
          persist_at_una := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tp)
            · dsimp only [s']; rw [hi_clk]
              exact (hnb0.persist_at_una j rj c0 ha0).clock_mono hclk_le
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb0.time_wait_exact j rj c0 ha0
          time_wait_only := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨hr'_ttw, hr'_twf⟩
            · exact hnb0.time_wait_only j rj hsj hne
          user_timeout_valid := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne hr'_uta)
            · exact hnb0.user_timeout_valid j rj hsj hne
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hid hr'_ti)
            · exact hnb0.idle_positive_and_eligible j rj hsj hid
          idle_deadlines_exact := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · dsimp only [row_ts]
              refine ⟨by
                change row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val
                simp [hr'_ti, hr'_kaa, hr'_uta],
                fun _ => hr'_kow,
                fun _ => ⟨hr'_kaa, hr'_uta, hr'_kow⟩,
                fun h => by rw [hr'_idl] at h; cases h⟩
            · exact hnb0.idle_deadlines_exact j rj hsj
          rtt_min_floor := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact ⟨by rw [hr'_rcfg_eq]; simp, hr'_rcfg_eq⟩
            · exact hnb0.rtt_min_floor j rj hsj
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · change row'.timers.wake.val = min row'.timers.retransmit.val
                (min row'.timers.ack.val
                  (min row'.timers.time_wait.val (min row'.timers.persist.val row'.timers.idle.val)))
              simp [hr'_tw, hr'_tr, hr'_ta, hr'_ttw, hr'_tp, hr'_ti]
            · exact hnb0.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hinc_proto] at hc; exact False.elim (hc rfl)
            · exact hdue0.owed_conn_replies j rj c0 ha0
          active_open_syn_due := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro _ _; exact Or.inl hr'_owes
            · exact hdue0.active_open_syn_due j rj c0 ha0
          fin_queued_ready := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · exact hdue0.fin_queued_ready j rj c0 ha0 hq
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue0.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, by dsimp only [s']; rw [hi_clk]; exact hdef.imp ackDeferredBelow_append_left (fun hle => by dsimp only; omega)⟩)
              · exact Or.inr (Or.inr d3)
          unacked_rto_armed := fun j rj c0 t0 ha heo => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at heo; cases heo
            · obtain ⟨hlt, hdisj⟩ := hdue0.unacked_rto_armed j rj c0 t0 ha0 heo
              refine ⟨hlt, ?_⟩
              rcases hdisj with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          zwp_armed := fun j rj c0 b ha hpw hlen => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hpw; cases hpw
            · obtain ⟨h1, h2⟩ := hdue0.zwp_armed j rj c0 b ha0 hpw hlen
              refine ⟨fun heq => ?_, fun hlt => ?_⟩
              · rcases h1 heq with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
              · rcases h2 hlt with d1 | d2 | d3
                · exact Or.inl d1
                · exact Or.inr (Or.inl d2)
                · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          fin_queued_progress := fun j rj c0 ha hq => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hr'_sfin] at hq; cases hq
            · rcases hdue0.fin_queued_progress j rj c0 ha0 hq with d1 | d2 | d3 | d4
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (Or.inl d3))
              · exact Or.inr (Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega)))
          unsent_progress := fun j rj c0 ha hft hns hpos hum => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hns hr'_st)
            · rcases hdue0.unsent_progress j rj c0 ha0 hft hns hpos hum with d1 | d2 | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl d2)
              · exact Or.inr (Or.inr (by dsimp only [s']; rw [hi_clk]; dsimp only; omega))
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr (hr'_rst.trans hrst))
            · exact hdue0.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue0.pending_report_pullable j rj c0 ha0 hnp }
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
        no_wire_close := by
          rw [hthl]
          exact hRel.no_wire_close.append (NoWireClose.conn (by intro _ equal; cases equal))
        clock_inv :=
          { key_eq := hi_k.trans hRel.clock_inv.key_eq
            non_decreasing := hnd'
            clock_eq := by dsimp only [s']; rw [hi_clk]; exact hclk_eq
            host_time_le := fun e he' ta hta => by
              dsimp only [s']; rw [hi_clk]
              rw [hthl, List.mem_append, List.mem_singleton] at he'
              rcases he' with hmem | rfl
              · exact Nat.le_trans (hRel.clock_inv.host_time_le e hmem ta hta) hclk_le
              · simp only [he, tg, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at hta
                subst hta; change t ≤ eff.val; rw [hclk_eq, hlat_eq]
            owed_cap_pos := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_pos
            owed_cap_ok := by dsimp only [s']; rw [hi_o]; exact hRel.clock_inv.owed_cap_ok
            owed_len_le := by dsimp only [s']; rw [hi_o, hi_ol]; exact hRel.clock_inv.owed_len_le
            owed_start_lt := by dsimp only [s']; rw [hi_o, hi_os]; exact hRel.clock_inv.owed_start_lt
            turn_bound := fun n hn hpos => by
              dsimp only [s']; rw [hi_t]; exact hRel.clock_inv.turn_bound n (hcnt'.symm.trans hn) hpos
            deferred_clock := fun hne => by
              dsimp only [s']; rw [hi_da, hi_clk]
              exact Nat.le_trans (hRel.clock_inv.deferred_clock (by dsimp only [s'] at hne; rwa [← hi_dm])) hclk_le
            row_now_le := fun j rj hsj => by
              dsimp only [s']; rw [hi_clk]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · rw [hr'_now]
              · exact Nat.le_trans (hRel.clock_inv.row_now_le j rj hsj) hclk_le }
        host_queue :=
          { owed_match := by
              obtain ⟨ost, h1, h2, h3, h4, h5, h6⟩ := hRel.host_queue.owed_match
              refine ⟨ost, by rw [howed_eq]; exact h1, by dsimp only [s']; rw [hi_ol]; exact h2,
                fun k hk => by dsimp only [s'] at hk ⊢; rw [hi_o, hi_os]; exact h3 k (by rwa [← hi_ol]),
                h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst' => ?_⟩
              · obtain ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
                exact ⟨j, rj, e', sq', tos', hop', tsp', tsv', tse',
                  (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rst, hrst] at hrst'; cases hrst'
                · exact h6 j rj e' sq' tos' hop' tsp' tsv' tse' hsj hrst'
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              dsimp only [s']; rw [hi_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_row_logged := fun j rj hsj hne hcd => by
              dsimp only [s']; rw [hi_da]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact List.mem_append_left _ (hRel.host_queue.deferred_row_logged j rj hsj hne hcd)
            deferred_owed_imp := fun hne => by
              dsimp only [s'] at hne ⊢; rw [hi_ol]; exact hRel.host_queue.deferred_owed_imp (by rwa [← hi_dm])
            deferred_mask_bits := by dsimp only [s']; rw [hi_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by
              dsimp only [s'] at hz ⊢; rw [hi_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hi_dm])
            reports_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hr'_repp
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hi_rep]) j rj hsj
            advice_owed_sound := fun hf j rj hsj => by
              dsimp only [s'] at hf
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hr'_nega
              · exact hRel.host_queue.advice_owed_sound (by rwa [← hi_adv]) j rj hsj
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              have hrow_nil : rowPendingReports row = [] := by
                by_contra hne
                have := (h2 at_ row hslot).mpr hne
                rw [hrep0] at this; cases this
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · have hpt : rowPendingReports row_ts = [] := by
                    change rowPendingReports row' = []; rw [hpend_eq, hrow_nil]
                  rw [hpt]; change row'.reports.pending = true ↔ [] ≠ []; simp [hr'_repp]
                · exact h2 j rj hsj
              · rw [h3 nm1 r1]; constructor
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  have hja : j ≠ at_ := by
                    intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                    obtain rfl := Option.some.inj (ok_inj hr2); rw [hrow_nil] at hrp; cases hrp
                  exact ⟨j, rj, (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrp⟩
                · rintro ⟨j, rj, hsj, hid, hrp⟩
                  rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                  · have hpt : rowPendingReports row_ts = [] := by
                      change rowPendingReports row' = []; rw [hpend_eq, hrow_nil]
                    rw [hpt] at hrp; cases hrp
                  · exact ⟨j, rj, hsj, hid, hrp⟩ }
        witness := ⟨cs', hreads', assembled.1, assembled.2.1, assembled.2.2⟩ }
  have forward : OnTime r l [ev] t t := by
    intro recoverable
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hreads0 hrows0 hRel'.clock_inv hRel'.host_queue hreads' assembled.1
      (fun _ member => List.mem_append_left _ member) ht_ge (Nat.le_of_eq hlat_eq)
    · intro j rj c0 active
      rcases hact_cases j rj c0 active with ⟨rfl, rfl, rfl⟩ | ⟨different, prior⟩
      · right
        refine ⟨?_, ?_⟩
        · simp [AckDeadlinesOkCalls, hinc_proto]
        · intro i rx impossible; rw [hinc_proto] at impossible; cases impossible
      · left
        obtain ⟨slot, _, _, matched⟩ := prior
        have distinct := hslot_ne_nm j rj different slot
        exact ⟨by simp only [cs', distinct, ↓reduceIte, cs, matched.in_names], matched.in_names⟩
    · intro n named c0 member inactive
      rw [hnames_eq, List.mem_append, List.mem_singleton] at named
      by_cases same : n = nm
      · subst n
        simp only [cs', ↓reduceIte, List.mem_singleton] at member
        subst c0
        exact False.elim (inactive ⟨at_, row_ts,
          (hslot_cases at_ row_ts).mpr (Or.inl ⟨rfl, rfl⟩),
          by dsimp only [row_ts]; rw [hr'_st]; simp, rfl, hrm_new⟩)
      · left
        have namedOld := named.resolve_right same
        simp only [cs', same, ↓reduceIte, cs, namedOld] at member
        exact ⟨namedOld, member, fun active => inactive (hown_mpr n c0 active)⟩
    · exact hRel'.kept.allowed.2.2.2.2.1
  have selected : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row_ts) := by
    rw [hrow']
    simp only [↓reduceIte]
  have containment : RttSpec.Precision.ContainsEstimate (RttProofs.tcp row'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto defaultAgreed ([.user t uc] : List (Entry Msg))).estimate := by
    have empty : (RttProofs.tcp row'.rtt).estimate = none := by
      simp only [RttProofs.tcp, emptyEstimator, Option.map_none]
    rw [empty]
    change RttSpec.Precision.ContainsEstimate none none
    trivial
  exact ⟨row', back, ev, ⟨hmut, hoa, rfl, hRel', forward⟩, rfl, selected, containment⟩

private theorem step_fresh_open_active {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none)
    (ts_off : U32)
    (hts_sync : ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296) :
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    ∃ (row' : conn.Conn Bf Rn) (back : Option (conn.Conn Bf Rn) → Rw) (ev : CallsEv Msg),
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s_in.rows at_ = ok (some row, back) ∧
      user.Conn.open_active
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        row ends eff = ok (.Ok (), row') ∧
      ev.time = some t ∧
      TcpTopRel mem laws config key
        { s_in with rows := back (some { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }) }
        (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) ∧
      OnTime r l [ev] t t := by
  obtain ⟨result, back, event, facts, _⟩ := step_fresh_open_active_with_estimator
    now eff at_ la lp ra rp net data out row hRel heff heq_in hnet hslot hcl hrst
    hgen hrep0 hconf href ts_off hts_sync
  exact ⟨result, back, event, facts⟩

#print axioms step_fresh_open_active_with_estimator

/-- A fresh active OPEN with no reset to flush uses the actual prior
history's recovery certificate. The existing source walk supplies the
initial SYN row and its forward timing, including the timestamp offset. -/
theorem call_open_active_fresh {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (data out : Slice U8) (net : fictionet_proto_tcp.segment.Network) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hnet : network_of la ra = ok (some net)) (hslot : SlotSome mem s row c)
    (hcl : c.state = .Closed) (hrst : c.reset = conn.Reset.None)
    (hgen : c.generation ≠ core.num.U64.MAX) (hrep0 : c.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s row
      { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal c
      { network := net, local_port := lp, remote_port := rp } = ok none)
    (howed : Tcp.owed_matches_ends mem s
      { network := net, local_port := lp, remote_port := rp } = ok false) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ho : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows row = ok (some c) := by
    obtain ⟨_, _, _, read⟩ := hslot
    exact read
  obtain ⟨reuse, hreus, reuse_iff⟩ := row_reusable_spec laws s row
  have canReuse : reuse = true := reuse_iff.mpr
    ⟨c, ho, hgen, hrep0, fun impossible => False.elim (impossible hrst)⟩
  rw [canReuse] at hreus
  obtain ⟨eff, hclk, heff, _, _⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by
    simpa [Tcp.connect_conflicts, s1] using hconf
  have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
    simpa [Tcp.row_reusable, s1] using hreus
  have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by
    simpa [Tcp.owed_matches_ends, s1] using howed
  have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
    rw [← show c.incarnation.state = .Closed from hcl]
  obtain ⟨s_fl, hfl, heq_fl⟩ := flush_row_reset_none_spec laws.rows s1 row (Or.inr ⟨c, ho, hrst⟩)
  obtain ⟨ts_off, hts_off, hts_val⟩ := ts_offset_spec s_fl.key ends
  have hts_sync :
      ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
    have hkey_fl : s_fl.key = key := heq_fl.2.2.2.1.trans hRel.clock_inv.key_eq
    rw [hkey_fl] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
  obtain ⟨row', back, ev, hmut, hoa, hev_t, hRel'', hforward⟩ := step_fresh_open_active now eff row la lp ra rp net data out c
    hRel heff heq_fl hnet hslot hcl hrst hgen hrep0 hconf href ts_off hts_sync
  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'') }
  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
      ok ((.Named { row := row, generation := row''.generation }, out), s'') :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows row = ok (some c) := ho
      rw [hs1]
      unfold Tcp.host_open_active
      rw [hnet, bind_ok]; dsimp only
      rw [hends, hrow1, bind_ok]; dsimp only
      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show c.incarnation.state = .Closed from hcl]
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [hc_cl_eq, href, bind_ok]; dsimp only
      rw [hreus1, bind_ok]; simp only [↓reduceIte]
      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hfl, bind_ok, hts_off, bind_ok, hmut, bind_ok]
      simp only [uncurry_apply_pair]
      rw [hoa, bind_ok]
      simp only [bind_ok, uncurry_apply_pair]
      rfl)
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
  have hlat' : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now hev_t
  have hOT : OnTime r l [ev] t t := hforward
  exact ⟨(.Named { row := row, generation := row''.generation }, out), s'', [ev], hcall, hRel'', hAt, hOT⟩

#print axioms call_open_active_fresh

/-! ## Complete `CallObl` for `TcpHostCall.OpenActive` -/

theorem call_open_active_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h) :
    CallObl mem laws config key s l h now (.OpenActive row la lp ra rp, data, out) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨onet, hnet⟩ := network_of_spec la ra
  cases onet with
  | none => exact call_open_active_refused_invalid_remote now row la lp ra rp data out hRel hnet
  | some net =>
    let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
    obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
    cases o with
    | none => exact call_open_active_refused_no_slot now row la lp ra rp data out net hRel hnet ho
    | some c =>
      obtain ⟨cs, -, hrows, -, -⟩ := hRel.witness
      obtain ⟨n_cnt, hcnt_s, -⟩ := hrows.count_ok
      obtain ⟨bconf, hconf, -⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
      cases bconf with
      | true =>
        exact call_open_active_refused_conflicts now row la lp ra rp data out net c hRel hnet ho hconf
      | false =>
        by_cases hlis : c.state = .Listen
        · exact call_open_active_refused_listen now row la lp ra rp data out net c hRel hnet ho hconf hlis
        · obtain ⟨oref, href, href_ne⟩ := open_active_refusal_spec c ends
          cases oref with
          | some e =>
            exact call_open_active_refused_conn now row la lp ra rp data out net c e hRel hnet ho hconf hlis href (href_ne e rfl)
          | none =>
            have hcl : c.state = .Closed :=
              (open_active_refusal_none_facts c ends href).1.resolve_right hlis
            obtain ⟨breus, hreus, hreus_iff⟩ := row_reusable_spec laws s row
            cases breus with
            | false =>
              exact call_open_active_refused_not_reusable now row la lp ra rp data out net c hRel hnet ho hconf hlis href hreus
            | true =>
              obtain ⟨bowed, howed⟩ := owed_matches_ends_spec laws s ends hRel.clock_inv.owed_cap_ok
              cases bowed with
              | true =>
                exact call_open_active_refused_owed_matches now row la lp ra rp data out net c hRel hnet ho hconf hlis href hreus howed
              | false =>
                obtain ⟨c0, hc0, hgen, hrep0, hrst_cap⟩ := hreus_iff.mp rfl
                rw [ho] at hc0; obtain rfl := Option.some.inj (ok_inj hc0)
                have hrow_lt : row.val < n_cnt.val := by
                  by_contra hge
                  have hnone := laws.rows.2.2.1 s.rows n_cnt row hcnt_s (Nat.le_of_not_lt hge)
                  rw [ho] at hnone; cases ok_inj hnone
                have hslot : SlotSome mem s row c := ⟨n_cnt, hcnt_s, hrow_lt, ho⟩
                obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
                let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
                have hconf1 : Tcp.connect_conflicts mem s1 row ends = ok false := by
                  simpa [Tcp.connect_conflicts, s1] using hconf
                have hreus1 : Tcp.row_reusable mem s1 row = ok true := by
                  simpa [Tcp.row_reusable, s1] using hreus
                have howed1 : Tcp.owed_matches_ends mem s1 ends = ok false := by
                  simpa [Tcp.owed_matches_ends, s1] using howed
                have hc_cl_eq : ({ c with incarnation.state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
                  rw [← show c.incarnation.state = .Closed from hcl]
                cases hrst : c.reset with
                | None =>
                  exact call_open_active_fresh now row la lp ra rp data out net c hRel
                    hnet hslot hcl hrst hgen hrep0 hconf href howed
                | Owed ends_o sq tos hop ts_p ts_v ts_e =>
                  have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
                    hrst_cap (by rw [hrst]; simp)
                  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl, hOT_fl⟩ :=
                    step_flush_row_reset_owed now eff row c ends_o sq tos hop ts_p ts_v ts_e hRel heff hslot hcl hrst hcap
                  let row_fl : conn.Conn Bf Rn := { c with incarnation.state := .Closed, owes := false, reset := .None }
                  let ev_fl : CallsEv Msg := .flushAbort t (slotRecordId row c)
                  have heff_fl : eff.val = max s_fl.clock.val now.val := by
                    rw [hfl_clk, heff]; omega
                  have hconf_fl : Tcp.connect_conflicts mem s_fl row ends = ok false := by
                    obtain ⟨bc, hbc, hbc_iff⟩ := connect_conflicts_spec laws.rows s_fl n_cnt (hcnt_fl.trans hcnt_s) row ends
                    cases bc with
                    | false => exact hbc
                    | true =>
                      exfalso
                      obtain ⟨j, rj, hjr, hsj, hft, heq⟩ := hbc_iff.mp rfl
                      obtain ⟨n2, hn2, hj_lt, hrj⟩ := hsj
                      rw [hcnt_fl] at hn2; rw [hrow_fl j] at hrj; simp only [hjr, ↓reduceIte] at hrj
                      obtain ⟨bc0, hbc0, hbc0_iff⟩ := connect_conflicts_spec laws.rows s n_cnt hcnt_s row ends
                      rw [hconf] at hbc0; obtain rfl := ok_inj hbc0
                      exact absurd (hbc0_iff.mpr ⟨j, rj, hjr, ⟨n2, hn2, hj_lt, hrj⟩, hft, heq⟩) (by decide)
                  have href_fl : user.Conn.open_active_refusal row_fl ends = ok none := by
                    unfold user.Conn.open_active_refusal at href ⊢
                    simpa [row_fl, hcl] using href
                  have hs_fl_eq : ({ s_fl with clock := eff } : Tcp M Bf Rn Rw Ow) = s_fl := by
                    cases s_fl; simp at hfl_clk; subst hfl_clk; rfl
                  obtain ⟨ts_off, hts_off, hts_val⟩ := ts_offset_spec s_fl.key ends
                  have hts_sync :
                      ts_off.val = (tcpTsOffset key (netOf net) (UInt16.ofNat lp.val) (UInt16.ofNat rp.val)) % 4294967296 := by
                    rw [hRel_fl.clock_inv.key_eq] at hts_val; dsimp only [ends] at hts_val; cases net <;> exact hts_val
                  obtain ⟨row', back, ev, hmut, hoa, hev_t, hRel'', hfw⟩ := step_fresh_open_active now eff row la lp ra rp net data out row_fl
                    hRel_fl heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
                    hnet hslot_fl rfl rfl hgen hrep0 hconf_fl href_fl ts_off hts_sync
                  let row'' : conn.Conn Bf Rn := { row' with incarnation.send_cold := { row'.send_cold with ts_offset := ts_off } }
                  let s'' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row'') }
                  have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
                    have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
                    change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
                    rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
                  rw [hclk_eq_fl] at hev_t hfw
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                      ok ((.Named { row := row, generation := row''.generation }, out), s'') :=
                    tcpHostApi_call_eq (by
                      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                      have hends : ({ network := net, local_port := lp, remote_port := rp } : conn.Ends) = ends := rfl
                      have hrow1 : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows row = ok (some c) := ho
                      rw [hs1]
                      unfold Tcp.host_open_active
                      rw [hnet, bind_ok]; dsimp only
                      rw [hends, hrow1, bind_ok]; dsimp only
                      simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                      rw [hconf1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [show c.incarnation.state = .Closed from hcl]
                      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hfl, bind_ok, hts_off, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hRel_comb : TcpTopRel mem laws config key s'' (l ++ [ev_fl, ev])
                      (h ++ [.above (.call (.OpenActive row la lp ra rp, data, out)),
                             .up (.answer (.Named { row := row, generation := row''.generation }, out))]) := by
                    simpa [List.append_assoc] using hRel''
                  have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with rfl | rfl
                    · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
                    · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hOT : OnTime r l [ev_fl, ev] t t := fun recoverable => by
                    simpa [List.append_assoc] using hfw (hOT_fl recoverable)
                  exact ⟨(.Named { row := row, generation := row''.generation }, out), s'', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

end TcpLayerTopHandshakeOpen

