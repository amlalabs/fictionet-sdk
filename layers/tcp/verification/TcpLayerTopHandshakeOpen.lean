import TcpLayerTopHandshakeStatusSet
import TcpLayerTopHandshakeOnTime

/-! # Phase 1 (`Handshake`): `CallObl` for `TcpHostCall.OpenPassive` and `TcpHostCall.OpenActive`

Implements two more of the five `Phase1Handshake` obligations (parameterized by
the shared `Recoverable` lemma from `TcpLayerTopRecoverable`):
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
    rowPendingReports { r with reports := { r.reports with enabled := en } } = rowPendingReports r := rfl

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
    ColdMaskSound row' := by
  unfold user.Conn.open_passive user.Conn.open_passive_refusal at h
  rw [hcl] at h
  simp only [lift, bind_ok] at h
  obtain ⟨m, hm, -⟩ := reset_settings_spec bR bM eR eM row
  have hsound := refresh_cold_mask_sound bR bM eR eM _ m hm
  rw [hm, bind_ok] at h
  unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear at h
  simp only [lift, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨htx_eq, hrx_eq⟩ := cold_mask_clear_deferred_tx_rx m
  constructor
  · intro htx
    rw [htx_eq]
    apply hsound.1
    simp only [coldTx, Bool.or_eq_true] at htx ⊢
    rcases htx with (h1 | h0) | h2
    · exact Or.inl (Or.inl h1)
    · simp at h0
    · exact Or.inr h2
  · intro hrx
    rw [hrx_eq]
    apply hsound.2
    simp only [coldRx] at hrx ⊢
    exact hrx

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
    (RttProofs.config c'.rtt_config).Valid ∧
    (RttProofs.tcp c'.rtt).Bounded ∧
    1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
    c'.keep_alive_from = now ∧
    c'.outstanding_since = now ∧
    c'.last_heard = now ∧
    c'.timers.idle = seq.FAR ∧
    CongestionWf c'.congestion c'.cc.cubic ∧
    c'.agreed.send_shift = 0#u8 ∧
    c'.agreed.stamps = conn.Stamps.Off := by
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
  -- Unpack `start_sending` to get `reports`, `rtt_config`, `rtt`, `keep_alive_from`, `timers.idle`, `send.iss`
  have hs1_facts :
      s1.reports = { c.reports with enabled := conn.ReportSwitch.On } ∧
      (RttProofs.config s1.rtt_config).Valid ∧
      (RttProofs.tcp s1.rtt).Bounded ∧
      1000 ≤ s1.rtt.rto.val ∧ s1.rtt.rto.val ≤ 60000 ∧
      s1.keep_alive_from = now ∧ s1.outstanding_since = now ∧ s1.last_heard = now ∧
      s1.timers.idle = seq.FAR ∧ s1.send.iss = seq.CYCLE ∧
      s1.agreed.send_shift = 0#u8 ∧ s1.agreed.stamps = conn.Stamps.Off := by
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, hseat, hstartv⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    have hstart_eq : start = seq.CYCLE :=
      UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
    rw [hseat, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c.recv.buffer.storage))
    rw [hsh, bind_ok] at hs1
    obtain ⟨tc, htc, htc_cfg⟩ := ok_of_spec RttProofs.config_default_spec
    have htc_val : (RttProofs.config tc).Valid := by
      rw [htc_cfg]; simp [RttSpec.Tcp.Config.Valid]
    obtain ⟨rt, hrt, hrt_eq⟩ := ok_of_spec (RttProofs.tcp_new_spec tc htc_val)
    rw [htc, bind_ok, hrt, bind_ok] at hs1
    obtain ⟨cg0, hcg0, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4])
    rw [hcg0, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far⟩ := arm_idle_spec bR bM eR eM _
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
    have hge1000 : 1000 ≤ rt.rto.val := by omega
    have hle60000 : rt.rto.val ≤ 60000 := by omega
    obtain rfl := ok_inj hs1
    exact ⟨rfl, htc_val, hrbnd, hge1000, hle60000, rfl, rfl, rfl, hidle_far, hstart_eq, rfl, rfl⟩
  have hmss : ∃ r_mss s_mss : U64,
      user.Conn.mss_for bR bM eR eM ends.network = ok (r_mss, s_mss) ∧
      s_mss.val ≤ 65535 := by
    unfold user.Conn.mss_for
    cases ends.network with
    | V4 _ _ => exact ⟨conn.MSS_V4, conn.DEFAULT_MSS_V4, rfl, by simp [conn.DEFAULT_MSS_V4]⟩
    | V6 _ _ => exact ⟨conn.MSS_V6, conn.DEFAULT_MSS_V6, rfl, by simp [conn.DEFAULT_MSS_V6]⟩
  obtain ⟨r_mss, s_mss, hmss, hsm_le⟩ := hmss
  rw [hmss, bind_ok, uncurry_apply_pair] at h
  obtain ⟨cg, hcg, hcg_mss, -, -, hcg_rec, -, -, -⟩ := congestion_opened_spec s_mss s1.send.iss .Partial hsm_le
  rw [hcg, bind_ok] at h
  obtain ⟨m, hm, -⟩ := refresh_cold_mask_spec bR bM eR eM _
  have hcms := refresh_cold_mask_sound bR bM eR eM _ m hm
  rw [hm, bind_ok] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  dsimp only
  refine ⟨hcms, by simp [rowPendingReports, conn.IcmpReport.NONE], hs1_facts.2.1, hs1_facts.2.2.1, hs1_facts.2.2.2.1, hs1_facts.2.2.2.2.1,
    hs1_facts.2.2.2.2.2.1, hs1_facts.2.2.2.2.2.2.1, hs1_facts.2.2.2.2.2.2.2.1,
    hs1_facts.2.2.2.2.2.2.2.2.1, ?_, hs1_facts.2.2.2.2.2.2.2.2.2.2.1, hs1_facts.2.2.2.2.2.2.2.2.2.2.2⟩
  refine ⟨by rw [hcg_mss]; exact hsm_le, ?_, ?_⟩
  · rw [hcg_rec, hs1_facts.2.2.2.2.2.2.2.2.2.1]
  · rw [hcg_rec, hs1_facts.2.2.2.2.2.2.2.2.2.1]; simp [seq.CYCLE, seq.LIMIT]

theorem open_passive_refusal_spec {B E : Type} (c : conn.Conn B E) :
    ∃ o, user.Conn.open_passive_refusal c = ok o ∧
      (o = none → c.state = .Closed) ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  unfold user.Conn.open_passive_refusal
  cases hst : c.state with
  | Closed => exact ⟨none, rfl, (fun _ => rfl), (fun _ h => by cases h)⟩
  | Listen => exact ⟨some .RemoteSocketUnspecified, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨some .ConnectionAlreadyExists, rfl, (fun h => by cases h), (fun e h => by cases h; simp)⟩

theorem open_active_refusal_spec {B E : Type} (c : conn.Conn B E) (ends : conn.Ends) :
    ∃ o, user.Conn.open_active_refusal c ends = ok o ∧
      (∀ e, o = some e → e ≠ .PortInUse) := by
  unfold user.Conn.open_active_refusal
  cases hst : c.state with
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

/-! ## `step_flush_row_reset_owed`: `Tcp.flush_row_reset` on `Closed` row with `Reset.Owed` -/

theorem step_flush_row_reset_owed {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (row : conn.Conn Bf Rn)
    (ends : conn.Ends) (sq : U32) (tos : U8) (hop : Option U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.Owed ends sq tos hop)
    (hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    let row_fl : conn.Conn Bf Rn := { row with state := .Closed, owes := false, reset := .None }
    let ev_fl : CallsEv Msg := .flushAbort ((tcpHostForm config.receive_bytes key).clock l now) (slotRecordId at_ row)
    ∃ s_fl,
      Tcp.flush_row_reset mem { s with clock := eff } at_ = ok s_fl ∧
      s_fl.clock = eff ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s_fl.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s_fl.rows j =
        if j = at_ then ok (some row_fl) else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) ∧
      SlotSome mem s_fl at_ row_fl ∧
      TcpTopRel mem laws config key s_fl (l ++ [ev_fl]) h := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  let nm_old := slotRecordId at_ row
  let row_fl : conn.Conn Bf Rn := { row with state := .Closed, owes := false, reset := .None }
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
  obtain ⟨s_fl, howe, hf_rows, hf_key, hf_turn, hf_prep, hf_built, hf_rep, hf_dm, hf_da, hf_os,
      hf_cap, -, hf_non⟩ :=
    owe_with_spec laws s_mid hRel.clock_inv.owed_cap_pos hRel.clock_inv.owed_cap_ok
      hRel.clock_inv.owed_start_lt hcap ends (.Reset sq) tos hop
  obtain ⟨hf_len, hf_old_ring, item, hitem_at, hitem_ends, hitem_tos, hitem_hop, hitem_seq, hitem_ack, hitem_fl⟩ :=
    hf_non (by simp)
  have hflush : Tcp.flush_row_reset mem s1 at_ = ok s_fl := by
    unfold Tcp.flush_row_reset
    rw [hmut, bind_ok, uncurry_apply_pair]
    dsimp only
    rw [hrst, hcl]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    exact howe
  have hfl_clk : s_fl.clock = eff := by
    unfold Tcp.owe_with at howe
    obtain ⟨back_o, hmut_o, -⟩ := (owedLaw laws).as_mut s_mid.owed
    rw [hmut_o, bind_ok] at howe
    simp only [uncurry] at howe
    have hnf : ¬ (s_mid.owed_len >= Slice.len ((owedLaw laws).view s_mid.owed)) := by
      intro hge; have hle : (Slice.len ((owedLaw laws).view s_mid.owed)).val ≤ s_mid.owed_len.val := hge
      rw [Slice.len_val] at hle
      have hcap' : s_mid.owed_len.val < ((owedLaw laws).view s_mid.owed).length := hcap
      omega
    simp only [hnf, ↓reduceIte] at howe
    obtain ⟨_, _, howe⟩ := bind_ok_inv howe
    obtain ⟨_, _, howe⟩ := bind_ok_inv howe
    obtain ⟨_, _, howe⟩ := bind_ok_inv howe
    obtain ⟨_, _, howe⟩ := bind_ok_inv howe
    obtain rfl := ok_inj howe
    rfl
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
  -- Build `TcpTopRel` on `l ++ [ev_fl]` and `h`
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
  -- Step `owedState`
  obtain ⟨ost, host_eq, host_len, host_ring, host_nd, host_ab1, host_ab2⟩ := hRel.host_queue.owed_match
  obtain ⟨entry, hentry_mem, hentry_match⟩ := host_ab2 at_ row ends sq tos hop hslot hrst
  have hfind_ab : ost.aborts.find? (fun p => p.1 == nm_old) = some (nm_old, entry) :=
    find?_of_mem_nodup ost.aborts nm_old entry host_nd hentry_mem
  let ost' : OwedState := { replies := ost.replies ++ [entry], aborts := eraseFirstAbort nm_old ost.aborts }
  have host'_eq : owedState (l ++ [ev_fl]) = some ost' := by
    unfold owedState; rw [owedFrom_append]
    unfold owedState at host_eq
    rw [host_eq, Option.bind_some]
    simp [owedFrom, HostCalls.owedStep, ev_fl, hfind_ab, ost']
  have hitem_eq : item = abortResetOwed ends sq tos hop := by
    cases item
    simp only [abortResetOwed, Owed.mk.injEq]
    exact ⟨hitem_ends, hitem_seq, hitem_ack, hitem_fl, hitem_tos, hitem_hop⟩
  have hKept' : Kept r tcpReading (l ++ [ev_fl]) h := by
    obtain ⟨ha1, _, ha3, -⟩ := hRel.kept.allowed
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    have kup : List.Forall₂ tcpReading.up (ups h) (l.flatMap CallsEv.up) := hRel.kept.up
    have kdn : List.Forall₂ tcpReading.down (downs h) (l.flatMap CallsEv.down) := hRel.kept.down
    refine ⟨⟨by rwa [hthl], by rw [host'_eq]; exact ⟨ost', rfl⟩, by rwa [hrep_eq], hnd'⟩, ?_, ?_, ?_, ?_⟩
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
  have hRel' : TcpTopRel mem laws config key s_fl (l ++ [ev_fl]) h := by
    refine
      { kept := hKept'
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
                obtain ⟨j, rj, e', sq', tos', hop', hsj, hid, hrst', hmat'⟩ := host_ab1 nm1 en1 hmem_old
                have hja : j ≠ at_ := by
                  intro heq; subst j
                  obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2)
                  exact hne_nm (hid.symm.trans rfl)
                exact ⟨j, rj, e', sq', tos', hop', (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩),
                  hid, hrst', hmat'⟩
              · intro j rj e' sq' tos' hop' hsj hrst'
                rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
                · cases hrst'
                · obtain ⟨en', hen', hmat'⟩ := host_ab2 j rj e' sq' tos' hop' hsj hrst'
                  have hne_nm : slotRecordId j rj ≠ nm_old := fun heq =>
                    hja (congrArg fictionet_interface_streams.tcp.TcpName.row (tcpNameId_inj heq))
                  exact ⟨en', (mem_eraseFirstAbort_iff ost.aborts nm_old host_nd _).mpr ⟨hen', hne_nm⟩, hmat'⟩
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              rw [hf_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hne rfl)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
            deferred_owed_imp := fun _ => by rw [hf_len]; dsimp only [s_mid, s1]; omega
            deferred_mask_bits := by rw [hf_dm]; exact hRel.host_queue.deferred_mask_bits
            deferred_at_far := fun hz => by rw [hf_da]; exact hRel.host_queue.deferred_at_far (by rwa [← hf_dm])
            reports_owed_sound := fun hf j rj hsj => by
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) at_ row hslot
              · exact hRel.host_queue.reports_owed_sound (by rwa [← hf_rep]) j rj hsj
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
        witness := ⟨cs, by rwa [hthl], ?_, ?_, ?_⟩ }
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows.count_ok; exact ⟨n, hcnt_fl.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hthl] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hrows.gen_mono at_ row g hslot hmem
            · exact hrows.gen_mono j rj g hsj hmem
          cold_mask_sound := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hrows.cold_mask_sound at_ row hslot
            · exact hrows.cold_mask_sound j rj hsj
          live_no_reset := fun j rj hsj hne => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hne rfl)
            · exact hrows.live_no_reset j rj hsj hne
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hthl] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hthl] at hn)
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
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
                  c0, hlast, rowMatchesInc_of_toHostLog_eq hthl hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hnot_own => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hthl] at hn) c0 hc0
              (fun ho => hnot_own (hown_mpr n c0 ho))
            refine ⟨hend, hrest, fun hrec' => ?_⟩
            -- `Recoverable (l ++ [ev_fl]) t → Recoverable l (r.latest l)` by prepending `ev_fl` to `tail`!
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
              · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 }
    · refine
        { rto_floor := fun j rj c0 ha => hnb.rto_floor j rj c0 (hact_cases j rj c0 ha).2
          persist_floor := fun j rj c0 ha => hnb.persist_floor j rj c0 (hact_cases j rj c0 ha).2
          time_wait_exact := fun j rj c0 ha => hnb.time_wait_exact j rj c0 (hact_cases j rj c0 ha).2
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · have h0 := hnb.idle_positive_and_eligible at_ row hslot hid
              simpa [row_fl, IdleEligibleOrUserTimeoutActive, hcl] using h0
            · exact hnb.idle_positive_and_eligible j rj hsj hid
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact hnb.timers_wake_eq at_ row hslot
            · exact hnb.timers_wake_eq j rj hsj }
    · refine
        { owed_conn_replies := fun j rj c0 ha => hdue.owed_conn_replies j rj c0 (hact_cases j rj c0 ha).2
          active_open_syn_due := fun j rj c0 ha => hdue.active_open_syn_due j rj c0 (hact_cases j rj c0 ha).2
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx (hact_cases j rj c0 ha).2 hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, ackDeferredBelow_append_left hdef⟩)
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
          fin_queued_progress := fun j rj c0 ha => hdue.fin_queued_progress j rj c0 (hact_cases j rj c0 ha).2
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr rfl)
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rw [hf_rep]; exact hdue.pending_report_pullable j rj c0 (hact_cases j rj c0 ha).2 hnp }
  exact ⟨s_fl, hflush, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel'⟩

/-! ## `OpenPassive` `PortInUse` refusal (`HostEv.refused ... .portInUse`) -/

theorem call_open_passive_refused_port_in_use {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (c : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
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
    obtain ⟨hrecs, hev_all, hopen_ok, huniq_all, hact_all, hpw⟩ := hreads
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
          obtain ⟨hlis_ev, _, haw_j⟩ := hrm_j.listen_sync hjl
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
    · rw [List.pairwise_append]
      exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => by
        rw [List.mem_singleton] at hb; subst hb
        simp only [he, HostEv.time, Option.some.injEq] at htb; subst htb
        exact hhost_le a ha ta hta⟩
  have hKept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨⟨⟨cs, hreads'⟩, by rw [howed_eq]; exact hRel.kept.allowed.2.1,
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd'⟩, ?_, ?_, ?_, ?_⟩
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
    { in_names := by rw [hnames]; exact hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc]; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hrm_mpr : ∀ n r0 c0, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hm =>
    { in_names := by rw [← hnames]; exact hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_non_conn _ _ he hnc] at a3; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hact_mp : ∀ i r0 c0, ActiveRowInc mem laws s1 cs (l ++ [ev]) i r0 c0 →
      ActiveRowInc mem laws s cs l i r0 c0 := fun i r0 c0 ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, hrm_mpr _ _ _ h4⟩
  have hown_mpr : ∀ n c0, ActiveRowOwns mem laws s l n c0 →
      ActiveRowOwns mem laws s1 (l ++ [ev]) n c0 := fun n c0 ⟨i, r0, h1, h2, h3, h4⟩ =>
    ⟨i, r0, h1, h2, h3, hrm_mp _ _ _ h4⟩
  have hrec_pre := hrec hRel
  have hRel' : TcpTopRel mem laws config key s1 (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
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
            deferred_owed_imp := hRel.host_queue.deferred_owed_imp
            deferred_mask_bits := hRel.host_queue.deferred_mask_bits
            deferred_at_far := hRel.host_queue.deferred_at_far
            reports_owed_sound := hRel.host_queue.reports_owed_sound
            pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
        witness := ⟨cs, hreads', ?_, ?_, ?_⟩ }
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i r0 g hs hmem => hrows.gen_mono i r0 g hs (by rwa [hnames] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          reopen_no_syn_data := fun n hn => hrows.reopen_no_syn_data n (by rwa [hnames] at hn)
          all_syns_ws := fun n hn => hrows.all_syns_ws n (by rwa [hnames] at hn)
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
                 a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
              exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hrm_mp _ _ _ hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (by rwa [hnames] at hn) c0 hc0
              (fun ho => hna (hown_mpr n c0 ho))
            obtain ⟨h1, h2⟩ := hack hrec_pre
            exact ⟨hend, hrest, fun _ => ⟨ackDeadlinesOkCalls_append_left h1, finishedAckOkCalls_append_left h2⟩⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen }
    · exact
        { rto_floor := fun i r0 c0 ha => hnb.rto_floor i r0 c0 (hact_mp i r0 c0 ha)
          persist_floor := fun i r0 c0 ha => hnb.persist_floor i r0 c0 (hact_mp i r0 c0 ha)
          time_wait_exact := fun i r0 c0 ha => hnb.time_wait_exact i r0 c0 (hact_mp i r0 c0 ha)
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i r0 c0 ha => hdue.owed_conn_replies i r0 c0 (hact_mp i r0 c0 ha)
          active_open_syn_due := fun i r0 c0 ha => hdue.active_open_syn_due i r0 c0 (hact_mp i r0 c0 ha)
          ack_deadline_armed := fun i r0 c0 idx rx ha hidx hna hno => by
            obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed i r0 c0 idx rx (hact_mp i r0 c0 ha) hidx hna hno
            refine ⟨a1, a2, a3, ?_⟩
            rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
            · exact Or.inl d1
            · exact Or.inr (Or.inl ⟨d2a, d2b, ackDeferredBelow_append_left hdef⟩)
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
          fin_queued_progress := fun i r0 c0 ha => hdue.fin_queued_progress i r0 c0 (hact_mp i r0 c0 ha)
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i r0 c0 ha => hdue.pending_report_pullable i r0 c0 (hact_mp i r0 c0 ha) }
  have hAt : r.At t [ev] := fun e he' t' ht' => by
    rw [List.mem_singleton] at he'; subst he'
    simp only [r, Rfc.time, tcpHostForm, HostCalls.form, ev, he, CallsEv.time, HostEv.time,
      Option.some.injEq] at ht'
    exact ht'.symm
  have hOT : OnTime r l [ev] t t := fun _ => by
    change r.Recoverable (l ++ [ev]) t; rw [← hlat_eq]; exact hrec hRel'
  exact ⟨(.Refused .PortInUse, out), s1, [ev], hcall, hRel', hAt, hOT⟩

/-! ## Fresh passive OPEN (`Closed` slot with `reset = None`) -/

private theorem step_fresh_open_passive {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (cb : conn.Bound)
    (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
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
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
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
      hr'_rbs, hr'_rbst, hr'_rbl, hr'_er, hr'_el, hr'_sck, hr'_cd⟩ := hop_cl hcl
  have hr'_send_um : row'.send.una = row.send.una ∧ row'.send.max = row.send.max := by
    have hop' := hop
    unfold user.Conn.open_passive user.Conn.open_passive_refusal at hop'
    rw [hcl] at hop'; simp only [lift, bind_ok] at hop'
    obtain ⟨m0, hm0, -⟩ := reset_settings_spec _ _ _ _ row
    rw [hm0, bind_ok] at hop'
    unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear at hop'
    simp only [lift, bind_ok] at hop'
    obtain ⟨-, heq⟩ := Prod.mk.inj (ok_inj hop')
    rw [← heq]; exact ⟨rfl, rfl⟩
  have hcms' : ColdMaskSound row' := open_passive_cold_mask_sound _ _ _ _ row row' lp cb (.Ok ()) hcl hop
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
          rw [he0, hp0]
          cases awaitsAt nm (toHostLog l ++ [he]) with
          | none => rfl
          | some w => simp only [↓reduceIte]; split <;> rfl
        rw [hst_empty] at hp; cases hp)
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
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd'⟩, ?_, ?_, ?_, ?_⟩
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
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine
      { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        not_ended := by rw [hinc_proto]; rfl
        not_awaiting_rst := by rw [hinc_proto]; rfl
        not_pending_abort := by rw [hinc_proto]; rfl
        no_abort_call := by rw [hinc_log]; rfl
        no_owed_rst := fun _ _ h => by rw [hinc_proto] at h; cases h
        no_pending_obl := (endpointFinished_openPassive_singleton config.receive_bytes key net_p defaultAgreed t la
          (fun l0 hl0 => hnet_la l0 (hba_eq.trans hl0))).2.2.1
        pair_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st]; rfl
        listening_eq := by rw [hinc_log, hr'_st]; rfl
        listen_sync := fun _ =>
          ⟨rfl,
           by rw [hinc_log]; rfl,
           by rw [hthl, awaitsAt_snoc_passive nm (toHostLog l) tg aw rfl rfl]
              simp [aw, hr'_bnd, hr'_lp, hba_eq, la]⟩
        live_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        state_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_called_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        fin_in_closing := fun h => by rw [hr'_st] at h; rcases h with h | h | h | h | h <;> cases h
        fin_sent_iff := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        snd_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        unsent_syn_no_syns := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        rcv_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        agreed_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        ts_sync := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        settings_sync := by
          rw [hinc_log]
          simp [nagleOn, reportsOn, diffservNow, ttlNow, openedPassively,
            lastCall, tcpEndpointConfig, hr'_nag, hr'_rep, hr'_tos, hr'_hl, hr'_op]
        sent_before := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        written_eq := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        send_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_buf_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft
        recv_early_bytes := fun hft => by rw [hr'_st] at hft; exact False.elim hft }
  have hrm_other : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 := fun n r0 c0 hne hm =>
    { in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a3; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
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
  have hrec_pre := hrec hRel
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    unfold rowPendingReports; rw [hr'_rep]
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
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
                h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' hsj hrst' => ?_⟩
              · obtain ⟨j, rj, e', sq', tos', hop', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
                exact ⟨j, rj, e', sq', tos', hop', (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rst, hrst] at hrst'; cases hrst'
                · exact h6 j rj e' sq' tos' hop' hsj hrst'
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              dsimp only [s']; rw [hi_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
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
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              have hrow_nil : rowPendingReports row = [] := by
                by_contra hne
                have := (h2 at_ row hslot).mpr hne
                rw [hrep0] at this; cases this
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
        witness := ⟨cs', hreads', ?_, ?_, ?_⟩ }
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
                rw [hr'_sck, hr'_send_um.1, hr'_send_um.2]; exact hsb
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
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
                  c0, by simp [cs', hne_id, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; simp, rfl, hrm_new⟩
            · simp only [cs', hnn, ↓reduceIte] at hc0
              obtain ⟨hend, hrest, hack⟩ := hrows.closed_inc_ended n (hn.resolve_right hnn) c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              obtain ⟨h1, h2⟩ := hack hrec_pre
              exact ⟨hend, hrest, fun _ => ⟨ackDeadlinesOkCalls_append_left h1, finishedAckOkCalls_append_left h2⟩⟩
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
              · exact hrows.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; simp [hr'_tm, conn.Timers.NONE] at hc
            · exact hnb.persist_floor j rj c0 ha0
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb.time_wait_exact j rj c0 ha0
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · simp [hr'_tm, conn.Timers.NONE] at hid
            · exact hnb.idle_positive_and_eligible j rj hsj hid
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
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, ackDeferredBelow_append_left hdef⟩)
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
          fin_queued_progress := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_sfin] at hc; cases hc
            · exact hdue.fin_queued_progress j rj c0 ha0
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr (hr'_rst.trans hrst))
            · exact hdue.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue.pending_report_pullable j rj c0 ha0 hnp }
  exact ⟨row', back, ev, hmut, hop, rfl, hRel'⟩

/-! ## Complete `CallObl` for `TcpHostCall.OpenPassive` -/

theorem call_open_passive_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize) (lp : U16)
    (bound : fictionet_interface_streams.tcp.TcpBound) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0)) :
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
    | true => exact call_open_passive_refused_port_in_use now row lp bound cb data out c hRel hrec hcb ho hconf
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
            obtain ⟨s_fl, hfl, heq_fl⟩ := flush_row_reset_none_spec laws.rows s1 row (Or.inr ⟨c, ho, hrst⟩)
            obtain ⟨row', back, ev, hmut, hop, hev_t, hRel'⟩ := step_fresh_open_passive now eff row lp bound cb data out c
              hRel hrec heff heq_fl hcb hslot hcl hrst hgen hrep0 hconf
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
            have hcall : (tcpHostApi mem).call s now (.OpenPassive row lp bound, data, out) =
                ok ((.Named { row := row, generation := row'.generation }, out), s') :=
              tcpHostApi_call_eq (by
                unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
                have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
                rw [hs1]
                unfold Tcp.host_open_passive
                simp only [hcb, s1, ho, hconf1, href, hreus1, hfl, hmut, hop, bind_ok, uncurry_apply_pair,
                  core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
                rfl)
            have hAt : r.At t [ev] := fun e he' t' ht' => by
              rw [List.mem_singleton] at he'; subst he'
              change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
            have hlat' : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now hev_t
            have hOT : OnTime r l [ev] t t := fun _ => by
              change r.Recoverable (l ++ [ev]) t; rw [← hlat']; exact hrec hRel'
            exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev], hcall, hRel', hAt, hOT⟩
          | Owed ends sq tos hop =>
            have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
              hrst_cap (by rw [hrst]; simp)
            obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl⟩ :=
              step_flush_row_reset_owed now eff row c ends sq tos hop hRel heff hslot hcl hrst hcap
            let row_fl : conn.Conn Bf Rn := { c with state := .Closed, owes := false, reset := .None }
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
            obtain ⟨row', back, ev, hmut, hop2, hev_t, hRel'⟩ := step_fresh_open_passive now eff row lp bound cb data out row_fl
              hRel_fl hrec heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
              hcb hslot_fl rfl rfl hgen hrep0 hconf_fl
            let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
            have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
              have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
              change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
              rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
            rw [hclk_eq_fl] at hev_t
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
            have hlat_comb : r.latest (l ++ [ev_fl, ev]) = t := by
              have h1 : l ++ [ev_fl, ev] = (l ++ [ev_fl]) ++ [ev] := by simp [List.append_assoc]
              rw [h1]
              have h2 := latest_append_eq_clock (l ++ [ev_fl]) ev now (by rw [hclk_eq_fl]; exact hev_t)
              rwa [hclk_eq_fl] at h2
            have hOT : OnTime r l [ev_fl, ev] t t := fun _ => by
              change r.Recoverable (l ++ [ev_fl, ev]) t; rw [← hlat_comb]; exact hrec hRel_comb
            exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

/-! ## Fresh active OPEN (`Closed` slot with `reset = None`) -/

private theorem step_fresh_open_active {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s_in : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (at_ : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16)
    (net : fictionet_proto_tcp.segment.Network) (data out : Slice U8) (row : conn.Conn Bf Rn)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0))
    (heff : eff.val = max s.clock.val now.val)
    (heq_in : TcpRowsEquiv mem s_in { s with clock := eff })
    (hnet : network_of la ra = ok (some net))
    (hslot : SlotSome mem s at_ row)
    (hcl : row.state = .Closed)
    (hrst : row.reset = conn.Reset.None)
    (hgen : row.generation ≠ core.num.U64.MAX)
    (hrep0 : row.reports.pending = false)
    (hconf : Tcp.connect_conflicts mem s at_ { network := net, local_port := lp, remote_port := rp } = ok false)
    (href : user.Conn.open_active_refusal row { network := net, local_port := lp, remote_port := rp } = ok none) :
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
      TcpTopRel mem laws config key { s_in with rows := back (some row') } (l ++ [ev])
        (h ++ [.above (.call (.OpenActive at_ la lp ra rp, data, out)),
               .up (.answer (.Named { row := at_, generation := row'.generation }, out))]) := by
  let ends : conn.Ends := { network := net, local_port := lp, remote_port := rp }
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  obtain ⟨hi_o, hi_os, hi_ol, hi_k, hi_t, hi_p, hi_b, hi_rep, hi_dm, hi_da, hi_clk, hi_cnt, hi_row⟩ := heq_in
  have ⟨n_cnt, hcnt_s, hat_lt, hrow_s⟩ := hslot
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s_in.rows at_
  have ho_eq : o = some row := ok_inj (ho.symm.trans ((hi_row at_).trans hrow_s))
  subst ho_eq
  obtain ⟨row', hoa, hr'_st, hr'_gen, hr'_ends, hr'_op, hr'_now, hr'_owes, _, hr'_txm,
      hr'_ack, hr'_isn, hr'_rst, hr'_repp, hr'_iss, hr'_una, hr'_nxt, hr'_max, hr'_wnd, hr'_mwnd,
      hr'_sfin, hr'_sbs, hr'_sbst, hr'_sbl, hr'_irs, hr'_rnxt, hr'_redg, hr'_rbs, hr'_rbst, hr'_rbl,
      hr'_er, hr'_el, hr'_rfin, hr'_sr, hr'_sl, hr'_nag, hr'_idl, hr'_ad, hr'_ka, hr'_ut, hr'_kaa,
      hr'_uta, hr'_r1m, hr'_r2m, hr'_r2s, hr'_unas, hr'_r1a, hr'_nega, hr'_tos, hr'_hl, hr'_repen,
      hr'_ch, hr'_ecn, hr'_cc, hr'_ts, hr'_rsh_le, _, _, _, hr'_tr, hr'_tp, hr'_ttw, hr'_ta,
      hr'_tw, hr'_cd⟩ :=
    open_active_ok_spec _ _ _ _ (bufLaw laws) row ends eff href
  obtain ⟨hcms', hr'_rep, hr'_rc_val, hr'_rt_bnd, hr'_rto_lo, hr'_rto_hi, hr'_kaf, hr'_os, hr'_lh,
      hr'_ti, hr'_cgwf, hr'_ss0, hr'_stamps_off⟩ :=
    open_active_extra_spec _ _ _ _ (bufLaw laws) row row' ends eff hcl href hoa
  have hr'_ss_le : row'.agreed.send_shift.val ≤ 14 := by simp [hr'_ss0]
  let s' : Tcp M Bf Rn Rw Ow := { s_in with rows := back (some row') }
  obtain ⟨hcnt1, hrow1⟩ := laws.rows.2.1 s_in.rows at_ row back hmut row'
  have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := hcnt1.trans hi_cnt
  have hrow' : ∀ j, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      if j = at_ then ok (some row') else mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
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
        split at hmem_tcb
        · cases hwa : awaitsAt nm' (toHostLog l) with
          | none => simp [hwa] at hmem_tcb
          | some w => by_cases hl : listens c_last.log = true <;> simp [hwa, hl] at hmem_tcb
        · rename_i hne_st
          simp only [List.mem_singleton] at hmem_tcb
          have hc_in_cs0 : c_last ∈ cs0 nm' := by
            rw [← hcs_mem nm' hnm'_in, hsp]; exact List.mem_append_right _ (List.mem_singleton_self _)
          have hown : ActiveRowOwns mem laws s l nm' c_last := by
            by_contra hno
            have hend := (hrows0.closed_inc_ended nm' hnm'_in c_last hc_in_cs0 hno).1
            rw [hend] at hne_end'; cases hne_end'
          obtain ⟨j, rj, hsj, hne_cl, _, hrm_j⟩ := hown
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
      (fun nm' p _ hp => by
        have hst_empty : (stateOf [inc] 1 (awaitsAt nm (toHostLog l ++ [he]))).tcbs = [] := by
          unfold stateOf
          have hc : current [inc] 1 = some (inc, inc.log) := rfl
          rw [hc]; dsimp only
          have he0 : ended (proj (entries inc.log)) = false := rfl
          have hp0 : phase inc.agreed (proj (entries inc.log)) = .start := rfl
          rw [he0, hp0]
          cases awaitsAt nm (toHostLog l ++ [he]) with
          | none => rfl
          | some w => simp only [↓reduceIte]; split <;> rfl
        rw [hst_empty] at hp; cases hp)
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
      by rw [hrep_eq]; exact hRel.kept.allowed.2.2.1, hnd'⟩, ?_, ?_, ?_, ?_⟩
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
  have hrm_new : RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) nm row' inc := by
    refine
      { in_names := by rw [hnames_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
        not_ended := by rw [hinc_proto]; rfl
        not_awaiting_rst := by rw [hinc_proto]; rfl
        not_pending_abort := by rw [hinc_proto]; rfl
        no_abort_call := by rw [hinc_log]; rfl
        no_owed_rst := fun _ _ h => by rw [hinc_proto] at h; cases h
        no_pending_obl := hno_obl_new
        pair_eq := fun _ => by rw [hr'_ends]
        phase_eq := by rw [hinc_proto]; simp [rowPhase, hr'_st, hr'_iss, hr'_max]; rfl
        listening_eq := by rw [hinc_log, hr'_st]; rfl
        listen_sync := fun h => by rw [hr'_st] at h; cases h
        live_sync := fun _ => ⟨by rw [hinc_log]; rfl, rfl⟩
        state_sync := fun _ => by rw [hinc_proto, hr'_st]; exact ⟨rfl, rfl, rfl⟩
        fin_called_iff := fun _ => by rw [hinc_log]; simp [Entry.closeCall, hr'_sfin]
        fin_in_closing := fun h => by rw [hr'_st] at h; rcases h with h | h | h | h | h <;> cases h
        fin_sent_iff := fun _ =>
          ⟨(fun _ h => by rw [hr'_sfin] at h; cases h),
           (fun _ => by rw [hinc_proto]; rfl)⟩
        snd_sync := fun _ hlt => by rw [hr'_iss, hr'_max] at hlt; omega
        unsent_syn_no_syns := fun _ _ => by rw [hinc_proto]; rfl
        rcv_sync := fun _ hns => False.elim (hns hr'_st)
        agreed_sync := fun _ hns => False.elim (hns hr'_st)
        our_syns_ws := fun _ s1 hs1 => by rw [hinc_proto] at hs1; cases hs1
        ts_sync := fun _ hon => by rw [hr'_stamps_off] at hon; cases hon
        settings_sync := by
          rw [hinc_log]
          simp [uc, nagleOn, reportsOn, diffservNow, ttlNow, openedPassively,
            lastCall, tcpEndpointConfig, hr'_nag, hr'_repen, hr'_tos, hr'_hl, hr'_op]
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
    { in_names := by rw [hnames_eq]; exact List.mem_append_left _ hm.in_names
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)]; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hrm_other_back : ∀ n r0 c0, n ≠ nm → RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) n r0 c0 →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l n r0 c0 := fun n r0 c0 hne hm =>
    { in_names := by
        have hm0 := hm.in_names; rw [hnames_eq, List.mem_append, List.mem_singleton] at hm0
        exact hm0.resolve_right hne
      not_ended := hm.not_ended, not_awaiting_rst := hm.not_awaiting_rst,
      not_pending_abort := hm.not_pending_abort, no_abort_call := hm.no_abort_call,
      no_owed_rst := hm.no_owed_rst, no_pending_obl := hm.no_pending_obl,
      pair_eq := hm.pair_eq, phase_eq := hm.phase_eq, listening_eq := hm.listening_eq,
      listen_sync := fun hl => by
        obtain ⟨a1, a2, a3⟩ := hm.listen_sync hl
        exact ⟨a1, a2, by rw [hthl, awaitsAt_snoc_ne (Ne.symm hne)] at a3; exact a3⟩,
      live_sync := hm.live_sync, state_sync := hm.state_sync,
      fin_called_iff := hm.fin_called_iff, fin_in_closing := hm.fin_in_closing,
      fin_sent_iff := hm.fin_sent_iff, snd_sync := hm.snd_sync,
      unsent_syn_no_syns := hm.unsent_syn_no_syns, rcv_sync := hm.rcv_sync,
      agreed_sync := hm.agreed_sync, our_syns_ws := hm.our_syns_ws, ts_sync := hm.ts_sync,
      settings_sync := hm.settings_sync, sent_before := hm.sent_before, written_eq := hm.written_eq,
      send_buf_bytes := hm.send_buf_bytes, recv_buf_bytes := hm.recv_buf_bytes,
      recv_early_bytes := hm.recv_early_bytes }
  have hact_cases : ∀ j rj c0, ActiveRowInc mem laws s' cs' (l ++ [ev]) j rj c0 →
      (at_ = j ∧ row' = rj ∧ inc = c0) ∨ (j ≠ at_ ∧ ActiveRowInc mem laws s cs0 l j rj c0) := by
    rintro j rj c0 ⟨hsj, hne, hlast, hm0⟩
    rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
    · simp only [cs', show slotRecordId at_ row' = nm from rfl, ↓reduceIte,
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
  have hrec_pre := hrec hRel
  have hpend_eq : rowPendingReports row' = rowPendingReports row := by
    obtain ⟨_, _, _, h2, -⟩ := hRel.host_queue.pending_reports_match
    have hrow_nil : rowPendingReports row = [] := by
      by_contra hne; have ht := (h2 at_ row hslot).mpr hne; rw [hrep0] at ht; cases ht
    exact hr'_rep.trans hrow_nil.symm
  have hRel' : TcpTopRel mem laws config key s' (l ++ [ev]) (h ++ xs) := by
    refine
      { kept := hKept'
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
                h4, fun nm1 en1 hmem => ?_, fun j rj e' sq' tos' hop' hsj hrst' => ?_⟩
              · obtain ⟨j, rj, e', sq', tos', hop', hsj, hid, hrst', hmat⟩ := h5 nm1 en1 hmem
                have hja : j ≠ at_ := by
                  intro heq; subst j; obtain ⟨_, _, _, hr2⟩ := hsj; rw [hrow_s] at hr2
                  obtain rfl := Option.some.inj (ok_inj hr2); rw [hrst] at hrst'; cases hrst'
                exact ⟨j, rj, e', sq', tos', hop', (hslot_cases j rj).mpr (Or.inr ⟨hja, hsj⟩), hid, hrst', hmat⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_rst] at hrst'; cases hrst'
                · exact h6 j rj e' sq' tos' hop' hsj hrst'
            deferred_rows_sync := fun ⟨j, rj, hsj, hne, hcd⟩ => by
              dsimp only [s']; rw [hi_dm]
              rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
              · exact False.elim (hcd hr'_cd)
              · exact hRel.host_queue.deferred_rows_sync ⟨j, rj, hsj, hne, hcd⟩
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
            pending_reports_match := by
              obtain ⟨prs, h1, hnd_p, h2, h3⟩ := hRel.host_queue.pending_reports_match
              have hrow_nil : rowPendingReports row = [] := by
                by_contra hne
                have := (h2 at_ row hslot).mpr hne
                rw [hrep0] at this; cases this
              refine ⟨prs, by rw [hrep_eq]; exact h1, hnd_p, fun j rj hsj => ?_, fun nm1 r1 => ?_⟩
              · rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
                · rw [hr'_repp, hpend_eq, hrow_nil]; simp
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
        witness := ⟨cs', hreads', ?_, ?_, ?_⟩ }
    · refine
        { count_ok := by obtain ⟨n, h1, h2⟩ := hrows0.count_ok; exact ⟨n, hcnt'.trans h1, h2⟩
          gen_mono := fun j rj g hsj hmem => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hmem
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · rcases hmem with hold | heq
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
            · exact hr'_rst
            · exact hrows0.live_no_reset j rj hsj hne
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
          slot_wf := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨hja, hsj⟩
            · have hwf := hrows0.slot_wf at_ row hslot
              refine ⟨?_, ?_, (by rw [hr'_rbs]; exact hwf.2.2.1), (by rw [hr'_sbs]; exact hwf.2.2.2.1),
                (by rw [hr'_er]; exact hwf.2.2.2.2.1), (by rw [hr'_sr]; exact hwf.2.2.2.2.2.1),
                ?_, ?_, (by rw [hr'_ad]; simp), (by rw [hr'_ch]; simp [conn.ChallengeLimit.DEFAULT]),
                Or.inl hr'_ka, Or.inl hr'_ut, (by simp [hr'_idl, hr'_ka, hr'_ut]),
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
                  by rw [hr'_redg, hr'_rnxt]; simp, by rw [hr'_redg]; simp [seq.CYCLE, seq.LIMIT],
                  hr'_rc_val, hr'_rt_bnd, hr'_rto_lo, hr'_rto_hi,
                  by rw [hr'_kaf, hr'_now], by rw [hr'_os, hr'_now], by rw [hr'_lh, hr'_now],
                  hr'_txm, hr'_cgwf, (fun _ hfin => by rw [hr'_sfin] at hfin; cases hfin),
                  inc, by simp [cs', show slotRecordId at_ row' = nm from rfl], hrm_new, by omega⟩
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
                   a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, c0, hlast, hm, hgp⟩
                exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
                  a16, a17, a18, a19, a20, a21, a22, a23, a24, a25,
                  c0, by simp [cs', hne_id, cs, hm.in_names, hlast], hrm_other _ _ _ hne_id hm, hgp⟩
          closed_inc_ended := fun n hn c0 hc0 hna => by
            rw [hnames_eq, List.mem_append, List.mem_singleton] at hn
            by_cases hnn : n = nm
            · subst n; simp only [cs', ↓reduceIte, List.mem_singleton] at hc0; subst hc0
              exfalso; exact hna ⟨at_, row', (hslot_cases at_ row').mpr (Or.inl ⟨rfl, rfl⟩),
                by rw [hr'_st]; simp, rfl, hrm_new⟩
            · have hn_old := hn.resolve_right hnn
              simp only [cs', hnn, ↓reduceIte, cs, hn_old] at hc0
              obtain ⟨hend, hrest, hack⟩ := hrows0.closed_inc_ended n hn_old c0 hc0
                (fun ho => hna (hown_mpr n c0 ho))
              obtain ⟨h1, h2⟩ := hack hrec_pre
              exact ⟨hend, hrest, fun _ => ⟨ackDeadlinesOkCalls_append_left h1, finishedAckOkCalls_append_left h2⟩⟩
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
              · exact hrows0.unique_listen i1 i2 r1 r2 hne hs1 hs2 hl1 hl2 hp }
    · refine
        { rto_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tr)
            · exact hnb0.rto_floor j rj c0 ha0
          persist_floor := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; exact False.elim (hc hr'_tp)
            · exact hnb0.persist_floor j rj c0 ha0
          time_wait_exact := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_st] at hc; cases hc
            · exact hnb0.time_wait_exact j rj c0 ha0
          idle_positive_and_eligible := fun j rj hsj hid => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hid hr'_ti)
            · exact hnb0.idle_positive_and_eligible j rj hsj hid
          timers_wake_eq := fun j rj hsj => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · omega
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
          ack_deadline_armed := fun j rj c0 idx rx ha hidx hna hno => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · rw [hinc_proto] at hidx; cases hidx
            · obtain ⟨a1, a2, a3, hdisj⟩ := hdue0.ack_deadline_armed j rj c0 idx rx ha0 hidx hna hno
              refine ⟨a1, a2, a3, ?_⟩
              rcases hdisj with d1 | ⟨d2a, d2b, hdef⟩ | d3
              · exact Or.inl d1
              · exact Or.inr (Or.inl ⟨d2a, d2b, ackDeferredBelow_append_left hdef⟩)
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
          fin_queued_progress := fun j rj c0 ha => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · intro hc; rw [hr'_sfin] at hc; cases hc
            · exact hdue0.fin_queued_progress j rj c0 ha0
          pending_reset_tracked := fun j rj hsj hnr => by
            rcases (hslot_cases j rj).mp hsj with ⟨rfl, rfl⟩ | ⟨-, hsj⟩
            · exact False.elim (hnr hr'_rst)
            · exact hdue0.pending_reset_tracked j rj hsj hnr
          pending_report_pullable := fun j rj c0 ha hnp => by
            rcases hact_cases j rj c0 ha with ⟨rfl, rfl, rfl⟩ | ⟨-, ha0⟩
            · exact False.elim (hnp hrm_new.no_pending_obl)
            · dsimp only [s']; rw [hi_rep]; exact hdue0.pending_report_pullable j rj c0 ha0 hnp }
  exact ⟨row', back, ev, hmut, hoa, rfl, hRel'⟩

/-! ## Complete `CallObl` for `TcpHostCall.OpenActive` -/

theorem call_open_active_impl {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (row : Usize)
    (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (hrec : ∀ {s0 l0 h0}, TcpTopRel mem laws config key s0 l0 h0 →
      (tcpHostForm config.receive_bytes key).Recoverable l0
        ((tcpHostForm config.receive_bytes key).latest l0)) :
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
                have hc_cl_eq : ({ c with state := conn.State.Closed } : conn.Conn Bf Rn) = c := by
                  cases c; simp at hcl; subst hcl; rfl
                cases hrst : c.reset with
                | None =>
                  obtain ⟨s_fl, hfl, heq_fl⟩ := flush_row_reset_none_spec laws.rows s1 row (Or.inr ⟨c, ho, hrst⟩)
                  obtain ⟨row', back, ev, hmut, hoa, hev_t, hRel'⟩ := step_fresh_open_active now eff row la lp ra rp net data out c
                    hRel hrec heff heq_fl hnet hslot hcl hrst hgen hrep0 hconf href
                  let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                      ok ((.Named { row := row, generation := row'.generation }, out), s') :=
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
                      rw [hcl]; simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hfl, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hAt : r.At t [ev] := fun e he' t' ht' => by
                    rw [List.mem_singleton] at he'; subst he'
                    change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hlat' : r.latest (l ++ [ev]) = t := latest_append_eq_clock l ev now hev_t
                  have hOT : OnTime r l [ev] t t := fun _ => by
                    change r.Recoverable (l ++ [ev]) t; rw [← hlat']; exact hrec hRel'
                  exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev], hcall, hRel', hAt, hOT⟩
                | Owed ends_o sq tos hop =>
                  have hcap : s.owed_len.val < ((owedLaw laws).view s.owed).length :=
                    hrst_cap (by rw [hrst]; simp)
                  obtain ⟨s_fl, hfl, hfl_clk, hcnt_fl, hrow_fl, hslot_fl, hRel_fl⟩ :=
                    step_flush_row_reset_owed now eff row c ends_o sq tos hop hRel heff hslot hcl hrst hcap
                  let row_fl : conn.Conn Bf Rn := { c with state := .Closed, owes := false, reset := .None }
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
                  obtain ⟨row', back, ev, hmut, hoa, hev_t, hRel'⟩ := step_fresh_open_active now eff row la lp ra rp net data out row_fl
                    hRel_fl hrec heff_fl (by rw [hs_fl_eq]; exact tcpRowsEquiv_refl mem s_fl)
                    hnet hslot_fl rfl rfl hgen hrep0 hconf_fl href_fl
                  let s' : Tcp M Bf Rn Rw Ow := { s_fl with rows := back (some row') }
                  have hclk_eq_fl : r.clock (l ++ [ev_fl]) now = t := by
                    have hlat_fl : r.latest (l ++ [ev_fl]) = t := latest_append_eq_clock l ev_fl now rfl
                    change max now.val (r.latest (l ++ [ev_fl])) = max now.val (r.latest l)
                    rw [hlat_fl]; change max now.val (max now.val (r.latest l)) = max now.val (r.latest l); omega
                  rw [hclk_eq_fl] at hev_t
                  have hcall : (tcpHostApi mem).call s now (.OpenActive row la lp ra rp, data, out) =
                      ok ((.Named { row := row, generation := row'.generation }, out), s') :=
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
                      rw [hcl]; simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                      rw [hc_cl_eq, href, bind_ok]; dsimp only
                      rw [hreus1, bind_ok]; simp only [↓reduceIte]
                      rw [howed1, bind_ok]; simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hfl, bind_ok, hmut, bind_ok]
                      simp only [uncurry_apply_pair]
                      rw [hoa, bind_ok]
                      simp only [bind_ok, uncurry_apply_pair]
                      rfl)
                  have hRel_comb : TcpTopRel mem laws config key s' (l ++ [ev_fl, ev])
                      (h ++ [.above (.call (.OpenActive row la lp ra rp, data, out)),
                             .up (.answer (.Named { row := row, generation := row'.generation }, out))]) := by
                    simpa [List.append_assoc] using hRel'
                  have hAt : r.At t [ev_fl, ev] := fun e he' t' ht' => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
                    rcases he' with rfl | rfl
                    · simp [r, Rfc.time, tcpHostForm, HostCalls.form, ev_fl, CallsEv.time] at ht'; exact ht'.symm
                    · change e.time = some t' at ht'; rw [hev_t] at ht'; exact (Option.some.inj ht').symm
                  have hlat_comb : r.latest (l ++ [ev_fl, ev]) = t := by
                    have h1 : l ++ [ev_fl, ev] = (l ++ [ev_fl]) ++ [ev] := by simp [List.append_assoc]
                    rw [h1]
                    have h2 := latest_append_eq_clock (l ++ [ev_fl]) ev now (by rw [hclk_eq_fl]; exact hev_t)
                    rwa [hclk_eq_fl] at h2
                  have hOT : OnTime r l [ev_fl, ev] t t := fun _ => by
                    change r.Recoverable (l ++ [ev_fl, ev]) t; rw [← hlat_comb]; exact hrec hRel_comb
                  exact ⟨(.Named { row := row, generation := row'.generation }, out), s', [ev_fl, ev], hcall, hRel_comb, hAt, hOT⟩

end TcpLayerTopHandshakeOpen

