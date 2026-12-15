import StackProofs.Top.HeadlineJoinSettle
import StackProofs.Top.Glue.PollEgressFrameLower
import StackProofs.Top.Glue.PollLowerRun
import StackProofs.Top.Glue.PollTurnTrace
import TcpLayer.Lemmas.RowsInvPlus.Host.Common
import LinkLayer.Lemmas.Arp.Hint.Coherent

/-! Core building blocks for live per-layer invariants along typed poll runs:
1. Row-agreement transfer of `TcpTopInvPlus`, `OpenResolutionRel`, and
   `OpenResolutionRelWithSettle` using only `RowsAgree` (no row-table equality).
2. RFC-reach extractions for Link (`LinkLayerArp.LinkCoherent` on Ethernet,
   bare-IP MTU preservation) and IP (`IpLayerSend.IpInv`, config MTU, clock
   identification with RFC `latest`).
3. Scheduler-local `StackDriven.Own` transfer across `LowerCall` and settled
   `TurnStepJoinedByRows` steps. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackEffect.Tx (linkMem ipMem)
open StackDriven.Prepare (linkTakes ipTakes ipLayer networkTakes)

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Row-agreement transfer for TCP live invariants -/

section TcpRowsTransfer

variable {M Bf Rn Rw Ow : Type}

/-- Replacing a TCP host's row table with an observationally equivalent table
(`RowsAgree`) preserves `TcpTopInvPlus` without changing the RFC log or history. -/
theorem tcpTopInvPlus_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {h : List TcpLayerTopInv.LayerEv}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    (H : TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopRowsInvPlus.TcpTopInvPlus mem laws config key cookieKey deviceMtu
      { s with rows := rows' } l h := by
  let s' : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow := { s with rows := rows' }
  have hslot : ∀ i r, TcpLayerTopInv.SlotSome mem s' i r ↔ TcpLayerTopInv.SlotSome mem s i r :=
    TcpLayerTopRowsInvPlusHost.slotSome_iff_of_rows (s := s) (s' := s') hAgree.count hAgree.row
  have hClock : TcpLayerTopInv.ClockInv mem laws config.receive_bytes key cookieKey deviceMtu s' l :=
    { key_eq := H.clock_inv.key_eq
      non_decreasing := H.clock_inv.non_decreasing
      clock_eq := H.clock_inv.clock_eq
      host_time_le := H.clock_inv.host_time_le
      owed_cap_pos := H.clock_inv.owed_cap_pos
      owed_cap_ok := H.clock_inv.owed_cap_ok
      owed_len_le := H.clock_inv.owed_len_le
      owed_start_lt := H.clock_inv.owed_start_lt
      turn_bound := fun n hcnt hpos => H.clock_inv.turn_bound n (hAgree.count.symm.trans hcnt) hpos
      deferred_clock := H.clock_inv.deferred_clock
      row_now_le := fun i row hs => H.clock_inv.row_now_le i row ((hslot i row).mp hs)
      row_ecn_hold_clock := fun i row hs =>
        H.clock_inv.row_ecn_hold_clock i row ((hslot i row).mp hs)
      row_fresh_isn := fun i row hs => H.clock_inv.row_fresh_isn i row ((hslot i row).mp hs)
      clock_lt_far := H.clock_inv.clock_lt_far
      cookie_key_sync := H.clock_inv.cookie_key_sync
      cookie_ack_mtu_zero := H.clock_inv.cookie_ack_mtu_zero
      device_mtu_eq := H.clock_inv.device_mtu_eq
      device_mtu_range := H.clock_inv.device_mtu_range }
  have hQueue : TcpLayerTopInv.HostQueueInv mem laws s' l := by
    obtain ⟨ost, host1, host2, host3, host4, host5, host6⟩ := H.host_queue.owed_match
    obtain ⟨prs, hprs1, hprs2, hprs3, hprs4⟩ := H.host_queue.pending_reports_match
    refine
      { owed_match := ⟨ost, host1, host2, host3, host4, ?_, ?_⟩
        deferred_rows_sync := fun ⟨i, row, hs, hst, hcm⟩ =>
          H.host_queue.deferred_rows_sync ⟨i, row, (hslot i row).mp hs, hst, hcm⟩
        deferred_row_logged := fun i row hs hst hcm =>
          H.host_queue.deferred_row_logged i row ((hslot i row).mp hs) hst hcm
        deferred_tw_live := fun i row hs hst hcm =>
          H.host_queue.deferred_tw_live i row ((hslot i row).mp hs) hst hcm
        deferred_owed_imp := H.host_queue.deferred_owed_imp
        deferred_mask_bits := H.host_queue.deferred_mask_bits
        deferred_at_far := H.host_queue.deferred_at_far
        reports_owed_sound := fun hf i row hs =>
          H.host_queue.reports_owed_sound hf i row ((hslot i row).mp hs)
        advice_owed_sound := fun hf i row hs =>
          H.host_queue.advice_owed_sound hf i row ((hslot i row).mp hs)
        pending_reports_match := ⟨prs, hprs1, hprs2,
          fun i row hs => hprs3 i row ((hslot i row).mp hs),
          fun nm r => (hprs4 nm r).trans
            ⟨fun ⟨i, row, hs, hid, hmem⟩ => ⟨i, row, (hslot i row).mpr hs, hid, hmem⟩,
             fun ⟨i, row, hs, hid, hmem⟩ => ⟨i, row, (hslot i row).mp hs, hid, hmem⟩⟩⟩ }
    · intro nm entry hmem
      obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hid, hr, hm⟩ :=
        host5 nm entry hmem
      exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, (hslot i row).mpr hs, hid, hr, hm⟩
    · intro i row ends seqNo tos hop ts_p ts_v ts_e hs hr
      exact host6 i row ends seqNo tos hop ts_p ts_v ts_e ((hslot i row).mp hs) hr
  obtain ⟨cs, hw⟩ := H.witness
  have hw' := TcpLayerTopRowsInvPlusHost.rowsWitnessAt_of_same_rows_same_hostLog
    (s := s) (s' := s') hw hAgree.count hslot rfl (Nat.le_refl _) (fun _ _ hm => hm) id rfl
  exact ⟨H.kept, hClock, hQueue, ⟨cs, hw'⟩, H.no_wire_close, H.no_rtt_cleared, H.open_first⟩

/-- Row-agreement transfer of `OpenResolutionRel`. -/
theorem openResolutionRel_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {l : List (TcpProtoSpec.HostCalls.CallsEv TcpLayerTopInv.Msg)}
    {h : List TcpLayerTopInv.LayerEv}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    (H : TcpLayerTopJoin.OpenResolutionRel mem laws config key cookieKey deviceMtu s l h) :
    TcpLayerTopJoin.OpenResolutionRel mem laws config key cookieKey deviceMtu
      { s with rows := rows' } l h := by
  obtain ⟨base, waits, trace, agrees, accounted⟩ := H
  have hslot := TcpLayerTopRowsInvPlusHost.slotSome_iff_of_rows
    (s := s) (s' := { s with rows := rows' }) hAgree.count hAgree.row
  refine ⟨tcpTopInvPlus_of_rowsAgree hAgree base, waits, trace, agrees, ?_⟩
  intro i row hs hnz
  exact accounted i row ((hslot i row).mp hs) hnz

/-- Row-agreement transfer of `OpenResolutionRelWithSettle`. -/
theorem openResolutionRelWithSettle_of_rowsAgree
    {mem : fictionet_layer_tcp.memory.Memory M Bf Rn Rw Ow}
    {laws : TcpLayerTopInv.TcpStorageLaws mem}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {s : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow}
    {rows' : Rw}
    {log : List TcpLayerTopJoin.TcpSettleEv}
    {h : List TcpLayerTopJoin.LayerEvSettle}
    (hAgree : RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst rows' s.rows)
    (H : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s log h) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu
      { s with rows := rows' } log h := by
  obtain ⟨hk, hBase, baseRel⟩ := H
  exact ⟨hk, hBase, openResolutionRel_of_rowsAgree hAgree baseRel⟩

/-- Transfer `OpenResolutionRelWithSettle` from a joined TCP host state to the
native `SocketSet`'s TCP host state across `RelatedByRows`. -/
theorem openResolutionRelWithSettle_of_relatedByRows
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {tcp : sockets.TcpMemory TM TE B G C O}
    {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst}
    {config : fictionet_layer_tcp.memory.Config}
    {key : Std.Array U8 32#usize}
    {cookieKey : Option TcpCookieKey}
    {deviceMtu : U32}
    {pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {log : List TcpLayerTopJoin.TcpSettleEv}
    {h : List TcpLayerTopJoin.LayerEvSettle}
    (rel : RelatedByRows
      tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
      pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined)
    (H : TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      laws config key cookieKey deviceMtu pt.joined.upper.first log h) :
    TcpLayerTopJoin.OpenResolutionRelWithSettle tcp.fictionet_layer_tcpmemoryMemoryInst
      laws config key cookieKey deviceMtu pt.concrete.sockets.tcp.host log h := by
  have hTcpEq : pt.joined.upper.first =
      { pt.concrete.sockets.tcp.host with rows := pt.joined.upper.first.rows } :=
    congrArg (fun j : Joined R MB TM UM B G C O U P Rows Addr => j.upper.first) rel.2
  have hRestore :
      { pt.joined.upper.first with rows := pt.concrete.sockets.tcp.host.rows } =
        pt.concrete.sockets.tcp.host := by
    rw [hTcpEq]
  rw [← hRestore]
  exact openResolutionRelWithSettle_of_rowsAgree rel.1 H

end TcpRowsTransfer

/-! ## Section 2: Link and IP RFC-reach extractions -/

/-- The three link refinement relations produced by `LinkLayerTop.link_rel_of_deps`:
standard Ethernet (`TopRel`), disabled-IPv6 Ethernet (`DisabledV6EthRel`), and
bare IP (`BareIpRel`). -/
def LinkRelShape
    (Rel₁ : LinkLayerState.ArrayLink → List _root_.Link.Calls.Ev →
      List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
        (fictionet_interface_packets.ToIp (Slice U8))
        (fictionet_interface_packets.Frame U32)
        fictionet_interface_packets.Taken
        fictionet_interface_frames.Device
        fictionet_interface_frames.Device
        fictionet_interface_packets.LinkCall
        fictionet_interface_packets.LinkAnswer
        fictionet_interface_datagrams.SendRefusal) → Prop) : Prop :=
  (∃ c, Rel₁ = LinkLayerTop.TopRel c) ∨
  (∃ c, Rel₁ = LinkLayerDisabledV6Eth.DisabledV6EthRel c) ∨
  (∃ c, Rel₁ = LinkLayerBareIp.BareIpRel c)

/-- On any Ethernet link (`s.medium = .Ethernet`), every `LinkRelShape` relation
implies `LinkLayerArp.LinkCoherent s` (covering both IPv6-capable Ethernet and
disabled-IPv6 Ethernet via `shadowLink`). -/
theorem linkCoherent_of_linkRelShape
    {Rel₁} {s : LinkLayerState.ArrayLink} {l h}
    (shape : LinkRelShape Rel₁) (live : Rel₁ s l h) (eth : s.medium = .Ethernet) :
    LinkLayerArp.LinkCoherent s := by
  rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨q, body⟩ := live
    exact LinkLayerArp.LinkCoherent.of_stateInv body.inv
  · obtain ⟨q, -, -, inv⟩ := live
    exact LinkLayerArp.LinkCoherent.of_unchanged
      (LinkLayerArp.LinkCoherent.of_stateInv inv.shadow) ⟨rfl, rfl, rfl⟩
  · obtain ⟨q, -, -, inv⟩ := live
    rw [inv.medium] at eth
    cases eth

/-- On a bare-IP link (`s.medium = .Ip`), any `LinkRelShape` relation preserves
`device_mtu` and `nd.link_mtu` from the initial link state `s₀`. -/
theorem bareIp_mtu_of_linkRelShape
    {Rel₁} {s₀ s : LinkLayerState.ArrayLink} {l h}
    (shape : LinkRelShape Rel₁) (start : Rel₁ s₀ [] []) (live : Rel₁ s l h)
    (bare : s.medium = .Ip) :
    s.device_mtu = s₀.device_mtu ∧ s.nd.link_mtu = s₀.device_mtu := by
  rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨q, body⟩ := live
    rw [body.inv.medium] at bare
    cases bare
  · obtain ⟨q, -, -, inv⟩ := live
    have hEth : s.medium = .Ethernet := inv.shadow.medium
    rw [hEth] at bare
    cases bare
  · obtain ⟨q₀, -, -, inv₀⟩ := start
    obtain ⟨q, -, -, inv⟩ := live
    have hVal : s.device_mtu.val = s₀.device_mtu.val := by
      rw [← inv.device_mtu_eq.1, inv₀.device_mtu_eq.1]
    have hEq : s.device_mtu = s₀.device_mtu := UScalar.eq_of_val_eq hVal
    exact ⟨hEq, inv.s_mtu.trans hEq⟩

/-- Every `LinkRelShape` relation identifies the native link clock `s.now.val`
with `(_root_.Link.Calls.rfc c).latest l` for its RFC config `c`. -/
theorem link_now_eq_latest_of_linkRelShape
    {Rel₁} {cLink : _root_.Link.Calls.Config}
    {s : LinkLayerState.ArrayLink} {l h}
    (hCfg : (Rel₁ = LinkLayerTop.TopRel cLink) ∨
      (Rel₁ = LinkLayerDisabledV6Eth.DisabledV6EthRel cLink) ∨
      (Rel₁ = LinkLayerBareIp.BareIpRel cLink))
    (live : Rel₁ s l h) :
    s.now.val = (_root_.Link.Calls.rfc cLink).latest l := by
  rcases hCfg with rfl | rfl | rfl
  · obtain ⟨q, body⟩ := live
    rw [← body.inv.clock_eq]
    exact LinkLayerTop.runs_clock_eq_latest body.runs
  · obtain ⟨q, runs, -, inv⟩ := live
    have hClk : q.arp.clock = s.now.val := inv.shadow.clock_eq
    rw [← hClk]
    exact LinkLayerTop.runs_clock_eq_latest runs
  · obtain ⟨q, runs, -, inv⟩ := live
    rw [← inv.clock_eq]
    exact LinkLayerTop.runs_clock_eq_latest runs

/-- Every `LinkRelShape` relation identifies `s.now.val` with the RFC `latest` of
its underlying `_root_.Link.Calls.Config`. -/
theorem link_exists_cfg_now_eq_latest
    {Rel₁} {s : LinkLayerState.ArrayLink} {l h}
    (shape : LinkRelShape Rel₁) (live : Rel₁ s l h) :
    ∃ c, s.now.val = (_root_.Link.Calls.rfc c).latest l := by
  rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨c, link_now_eq_latest_of_linkRelShape (Or.inl rfl) live⟩
  · exact ⟨c, link_now_eq_latest_of_linkRelShape (Or.inr (Or.inl rfl)) live⟩
  · exact ⟨c, link_now_eq_latest_of_linkRelShape (Or.inr (Or.inr rfl)) live⟩

/-- Extract `IpLayerSend.IpInv`, `GatewayOf`, `s.host.config.mtu = ipCfg.mtu`,
and `s.host.now.val = (Whole.whole H ipChoices).latest l` from `IpRelHosts`. -/
theorem ipInv_of_ipRelHosts
    {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : fictionet_layer_ip.memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s : fictionet_layer_ip.Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {l h}
    (live : IpLayerTop.IpRelHosts mem H ipCfg e4 g4 g6 ct s l h) :
    ∃ c e6 q, IpLayerTop.GatewayOf ipCfg c ∧
      IpLayerSend.IpInv mem c e4 e6 g4 g6 s q ∧
      s.host.config.mtu = ipCfg.mtu ∧
      s.host.now.val =
        (FictionetSpec.Ip.Host.Whole.whole H RfcFormIpReading.ipHostChoices).latest l := by
  obtain ⟨c, e6, hGw, q, hAt⟩ := live
  have hMtu : s.host.config.mtu = ipCfg.mtu := by
    rw [hAt.inv.cfgEq, hGw]
  exact ⟨c, e6, q, hGw, hAt.inv, hMtu, hAt.now_eq⟩

/-- Derive `StackDriven.Own.ip_fits_link` purely from RFC reach (`LinkRelShape`
on `s₁` and `IpRelHosts` on `s₂`) together with the initial bare-IP MTU match. -/
theorem ip_fits_link_of_rfc_rels
    {R MB : Usize}
    {Rel₁} {s₀ s₁ : LinkLayerState.ArrayLink} {l₁ h₁}
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {s₂ : StackDriven.IpState R MB} {l₂ h₂}
    (shape : LinkRelShape Rel₁)
    (start₁ : Rel₁ s₀ [] [])
    (live₁ : Rel₁ s₁ l₁ h₁)
    (live₂ : IpLayerTop.IpRelHosts (ipMem R MB) H ipCfg e4 g4 g6 ct s₂ l₂ h₂)
    (initMtu : s₀.medium = .Ip → s₀.device_mtu.val = ipCfg.mtu.val) :
    s₁.medium = .Ip →
      s₁.device_mtu.val = s₂.host.config.mtu.val ∧
      s₁.nd.link_mtu.val = s₂.host.config.mtu.val := by
  intro hBare
  have hStartBare : s₀.medium = .Ip := by
    rcases shape with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨_, body⟩ := live₁
      rw [body.inv.medium] at hBare; cases hBare
    · obtain ⟨_, -, -, inv⟩ := live₁
      have hEth : s₁.medium = .Ethernet := inv.shadow.medium
      rw [hEth] at hBare; cases hBare
    · obtain ⟨_, -, -, inv₀⟩ := start₁
      exact inv₀.medium
  obtain ⟨hDmtu, hLmtu⟩ := bareIp_mtu_of_linkRelShape shape start₁ live₁ hBare
  obtain ⟨_, _, _, -, -, hIpMtu, -⟩ := ipInv_of_ipRelHosts live₂
  rw [hDmtu, hLmtu, hIpMtu]
  exact ⟨initMtu hStartBare, initMtu hStartBare⟩

/-! ## Section 3: RFC clock monotonicity and `StackDriven.Own` transfer -/

/-- If `r.latest l ≤ T` and every event in `es` is at time `t₀ ≤ T`, then
`r.latest (l ++ es) ≤ T`. -/
theorem latest_append_le_of_at {E B U W D : Type} {r : Rfc E B U W D}
    {l es : List E} {t₀ T : Nat} (hAt : r.At t₀ es) (hL : r.latest l ≤ T) (hT : t₀ ≤ T) :
    r.latest (l ++ es) ≤ T := by
  rw [Machines.Calls.latest_append]
  rcases Machines.Calls.latest_le_of_at hAt with hEs | rfl
  · exact Nat.max_le.mpr ⟨hL, Nat.le_trans hEs hT⟩
  · simpa only [Machines.Rfc.latest, Nat.max_zero] using hL

/-- Any `MeetsRfc` `prepare` step at `tick` keeps `r.latest` at or below `T`
whenever `r.latest l ≤ T` and `callTime tick ≤ T`. -/
theorem meetsRfc_prepare_latest_le
    {S Bl Ab Rf Ur Rq Rd N K Q A E B U W D : Type}
    {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {allowLowerWait : Bool} {arrivalEvidence : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence)
    {s s' : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {o : Option (layer.Header Rd)} {tick : U64} {T : Nat}
    (live : Rel s l h)
    (prep : m.LayerInst.prepare s tick = ok (o, s'))
    (hL : r.latest l ≤ T) (hTick : callTime tick ≤ T) :
    ∃ es, Rel s' (l ++ es) h ∧ r.latest (l ++ es) ≤ T := by
  obtain ⟨o', s'', es, hPrep', hRel', hAt, -⟩ := hm.prepare tick live
  have hEq := Library.ok_inj (hPrep'.symm.trans prep)
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl⟩ := hEq
  have hClockLe : r.clock l tick ≤ T := Nat.max_le.mpr ⟨hTick, hL⟩
  exact ⟨es, hRel', latest_append_le_of_at hAt hL hClockLe⟩

/-- Any `MeetsRfc` `emit` step at `tick` (after `prepare`) keeps `r.latest` at
or below `T` whenever `r.latest l ≤ T` and `callTime tick ≤ T`. -/
theorem meetsRfc_emit_latest_le
    {S Bl Ab Rf Ur Rq Rd N K Q A E B U W D : Type}
    {m : layer.Takes S Bl Ab Rf Ur Rq Rd N K} {api : Api S Q A}
    {r : Rfc E B U W D}
    {rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf)}
    {bound : Nat} {back : Rf → Bl → Prop} {backUp : Ur → Ab → Prop}
    {Rel : S → List E → List (Ev Bl Ab Rq Ur Rd Rf Q A N) → Prop}
    {sized : Rq → Nat → Prop} {sizedDown : Rd → Nat → Prop}
    {allowLowerWait : Bool} {arrivalEvidence : Option (Bl → Prop)}
    (hm : MeetsRfc m api r rd bound back backUp Rel sized sizedDown allowLowerWait arrivalEvidence)
    {s s' s'' : S} {l : List E} {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)}
    {hd : layer.Header Rd} {out out' : Slice U8} {tick : U64} {T : Nat}
    (live : Rel s l h)
    (prep : m.LayerInst.prepare s tick = ok (some hd, s'))
    (hLen : out.length = hd.len.val)
    (emitted : m.LayerInst.emit s' tick out = ok (s'', out'))
    (hL : r.latest l ≤ T) (hTick : callTime tick ≤ T) :
    ∃ es es', Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.latest (l ++ es ++ es') ≤ T := by
  obtain ⟨o', s1, es, hPrep', -, hAt1, hSome, -⟩ := hm.prepare tick live
  have hEq1 := Library.ok_inj (hPrep'.symm.trans prep)
  simp only [Prod.mk.injEq] at hEq1
  obtain ⟨rfl, rfl⟩ := hEq1
  have hClock1 : r.clock l tick ≤ T := Nat.max_le.mpr ⟨hTick, hL⟩
  have hLat1 : r.latest (l ++ es) ≤ T := latest_append_le_of_at hAt1 hL hClock1
  obtain ⟨-, -, -, hEmit, -⟩ := hSome hd rfl
  obtain ⟨s2, out2, es', hEmit', -, hRel2, hAt2, -⟩ := hEmit out hLen
  have hEq2 := Library.ok_inj (hEmit'.symm.trans emitted)
  simp only [Prod.mk.injEq] at hEq2
  obtain ⟨rfl, rfl⟩ := hEq2
  have hClock2 : r.clock (l ++ es) tick ≤ T := Nat.max_le.mpr ⟨hTick, hLat1⟩
  exact ⟨es, es', hRel2, latest_append_le_of_at hAt2 hLat1 hClock2⟩

/-- Link `prepare` at `tick` preserves `link.now.val ≤ callTime tick` whenever
`Rel₁` has `LinkRelShape` with RFC config `cLink`. -/
theorem link_prepare_keeps_clock_le
    {Rel₁} {cLink : _root_.Link.Calls.Config}
    {bound : Nat} {back backUp sized sizedDown}
    (hm₁ : MeetsRfc linkTakes StackHeadlineJoin.linkApi (_root_.Link.Calls.rfc cLink)
      _root_.Link.Calls.linkReading bound back backUp Rel₁ sized sizedDown)
    (hCfg : (Rel₁ = LinkLayerTop.TopRel cLink) ∨
      (Rel₁ = LinkLayerDisabledV6Eth.DisabledV6EthRel cLink) ∨
      (Rel₁ = LinkLayerBareIp.BareIpRel cLink))
    {s s' : LinkLayerState.ArrayLink} {l h} {o : Option (layer.Header fictionet_interface_frames.Device)}
    {tick : U64}
    (live : Rel₁ s l h)
    (prep : linkTakes.LayerInst.prepare s tick = ok (o, s'))
    (hClock : s.now.val ≤ callTime tick) :
    ∃ es, Rel₁ s' (l ++ es) h ∧ s'.now.val ≤ callTime tick := by
  have hLat : (_root_.Link.Calls.rfc cLink).latest l ≤ callTime tick := by
    rw [← link_now_eq_latest_of_linkRelShape hCfg live]
    exact hClock
  obtain ⟨es, hRel', hLat'⟩ := meetsRfc_prepare_latest_le hm₁ live prep hLat (Nat.le_refl _)
  refine ⟨es, hRel', ?_⟩
  rw [link_now_eq_latest_of_linkRelShape hCfg hRel']
  exact hLat'

/-- IP `prepare` at `tick` preserves `ip.host.now.val ≤ tick.val` under `IpRelHosts`. -/
theorem ip_prepare_keeps_clock_le
    {R MB : Usize}
    {ipApi : Api (StackDriven.IpState R MB) RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer}
    {H : FictionetSpec.Ip.Host.Whole.Hosts} {ipCfg : fictionet_layer_ip.Config}
    {e4 : List fictionet_layer_ip.Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : FictionetSpec.Ip.Host.Whole.State → Prop}
    {bound : Nat} {back backUp sized sizedDown allowWait arrEv}
    (hm₂ : MeetsRfc (ipTakes R MB) ipApi
      (FictionetSpec.Ip.Host.Whole.whole H RfcFormIpReading.ipHostChoices)
      RfcFormIpReading.ipReading bound back backUp
      (IpLayerTop.IpRelHosts (ipMem R MB) H ipCfg e4 g4 g6 ct)
      sized sizedDown allowWait arrEv)
    {s s' : StackDriven.IpState R MB} {l h}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))} {tick : U64}
    (live : IpLayerTop.IpRelHosts (ipMem R MB) H ipCfg e4 g4 g6 ct s l h)
    (prep : (ipTakes R MB).LayerInst.prepare s tick = ok (o, s'))
    (hClock : s.host.now.val ≤ tick.val) :
    ∃ es, IpLayerTop.IpRelHosts (ipMem R MB) H ipCfg e4 g4 g6 ct s' (l ++ es) h ∧
      s'.host.now.val ≤ tick.val := by
  obtain ⟨-, -, -, -, -, -, hNow⟩ := ipInv_of_ipRelHosts live
  have hLat :
      (FictionetSpec.Ip.Host.Whole.whole H RfcFormIpReading.ipHostChoices).latest l ≤ tick.val := by
    rw [← hNow]; exact hClock
  obtain ⟨es, hRel', hLat'⟩ :=
    meetsRfc_prepare_latest_le hm₂ live prep hLat (Nat.min_le_left _ _)
  obtain ⟨-, -, -, -, -, -, hNow'⟩ := ipInv_of_ipRelHosts hRel'
  exact ⟨es, hRel', by rw [hNow']; exact hLat'⟩

/-- Assemble `StackDriven.Own` on a native `EgressPoint` from its explicitly
separated sources: scheduler-local `link_due`, scheduler-local clock bounds,
and RFC-reach bare-IP MTU consistency (`ip_fits_link_of_rfc_rels`). -/
theorem stackDriven_own_of_parts
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (due : StackDueOk pt.concrete.ifaceState.stack)
    (linkClock : pt.concrete.ifaceState.stack.link.now.val ≤
      callTime pt.concrete.ifaceState.stack.last_now)
    (ipFits : pt.concrete.ifaceState.stack.link.medium = .Ip →
      pt.concrete.ifaceState.stack.link.device_mtu.val =
        pt.concrete.ifaceState.stack.ip.host.config.mtu.val ∧
      pt.concrete.ifaceState.stack.link.nd.link_mtu.val =
        pt.concrete.ifaceState.stack.ip.host.config.mtu.val)
    (ipClock : pt.concrete.ifaceState.stack.ip.host.now.val ≤
      pt.concrete.ifaceState.stack.last_now.val) :
    StackDriven.Own
      (⟨pt.concrete.ifaceState.stack,
        ⟨pt.concrete.sockets.tcp.host, pt.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr) :=
  ⟨due, linkClock, ipFits, ipClock⟩

/-- Any `StackDriven.Own` on a point supplies `PollLowerLive`'s three stack
preconditions (`link_due`, `link.now ≤ last_now`, `ip.host.now ≤ last_now`). -/
theorem lower_preconditions_of_own
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {pt : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (own : StackDriven.Own
      (⟨pt.concrete.ifaceState.stack,
        ⟨pt.concrete.sockets.tcp.host, pt.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr)) :
    StackDueOk pt.concrete.ifaceState.stack ∧
      pt.concrete.ifaceState.stack.link.now.val ≤ pt.concrete.ifaceState.stack.last_now.val ∧
      pt.concrete.ifaceState.stack.ip.host.now.val ≤ pt.concrete.ifaceState.stack.last_now.val :=
  ⟨own.link_due, Nat.le_trans own.link_clock (Nat.min_le_left _ _), own.ip_clock⟩

/-- Transfer `StackDriven.Own` across any `LowerCall` (`.Sent`, `.Full`, or
`.Nothing`) given post-call clock bounds and bare-IP MTU consistency. `link_due`
and `last_now` are preserved unconditionally by `lower_step_keeps_due`. -/
theorem lowerCall_keeps_own
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {driver : device.Device D} {now : time.Instant}
    {tcp : fictionet_layer_tcp.memory.Memory TM B G C O}
    {udp : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    {went : iface.Went} {frame : Option (Slice U8)}
    (ownBefore : StackDriven.Own
      (⟨before.concrete.ifaceState.stack,
        ⟨before.concrete.sockets.tcp.host, before.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr))
    (call : LowerCall driver now tcp udp before went frame after)
    (linkClockAfter : after.concrete.ifaceState.stack.link.now.val ≤
      callTime before.concrete.ifaceState.stack.last_now)
    (ipFitsAfter : after.concrete.ifaceState.stack.link.medium = .Ip →
      after.concrete.ifaceState.stack.link.device_mtu.val =
        after.concrete.ifaceState.stack.ip.host.config.mtu.val ∧
      after.concrete.ifaceState.stack.link.nd.link_mtu.val =
        after.concrete.ifaceState.stack.ip.host.config.mtu.val)
    (ipClockAfter : after.concrete.ifaceState.stack.ip.host.now.val ≤
      before.concrete.ifaceState.stack.last_now.val) :
    after.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now ∧
      StackDriven.Own
        (⟨after.concrete.ifaceState.stack,
          ⟨after.concrete.sockets.tcp.host, after.concrete.sockets.udp.udp⟩⟩ :
          StackDriven.State R MB TM B G C O UM U P Rows Addr) := by
  have hStep : iface.egress.InterfaceOf.lower_step driver before.concrete.ifaceState.stack now
      before.concrete.dev = ok (went, after.concrete.ifaceState.stack, after.concrete.dev) := by
    cases call with
    | idle step _ _ _ _ => exact step
    | denied step _ _ _ _ _ _ => exact step
    | sent step _ _ _ _ _ _ _ => exact step
  obtain ⟨hLast, hDue⟩ := lower_step_keeps_due hStep ownBefore.link_due
  refine ⟨hLast, ?_⟩
  exact ⟨hDue, by rw [hLast]; exact linkClockAfter, ipFitsAfter, by rw [hLast]; exact ipClockAfter⟩

/-- Transfer `StackDriven.Own` across a transport turn step given preserved
`StackDueOk` and `last_now`, post-step clock bounds, and bare-IP MTU consistency. -/
theorem turnStep_keeps_own
    {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
    {before after : EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr}
    (dueAfter : StackDueOk after.concrete.ifaceState.stack)
    (lastNowEq : after.concrete.ifaceState.stack.last_now = before.concrete.ifaceState.stack.last_now)
    (linkClockAfter : after.concrete.ifaceState.stack.link.now.val ≤
      callTime before.concrete.ifaceState.stack.last_now)
    (ipFitsAfter : after.concrete.ifaceState.stack.link.medium = .Ip →
      after.concrete.ifaceState.stack.link.device_mtu.val =
        after.concrete.ifaceState.stack.ip.host.config.mtu.val ∧
      after.concrete.ifaceState.stack.link.nd.link_mtu.val =
        after.concrete.ifaceState.stack.ip.host.config.mtu.val)
    (ipClockAfter : after.concrete.ifaceState.stack.ip.host.now.val ≤
      before.concrete.ifaceState.stack.last_now.val) :
    StackDriven.Own
      (⟨after.concrete.ifaceState.stack,
        ⟨after.concrete.sockets.tcp.host, after.concrete.sockets.udp.udp⟩⟩ :
        StackDriven.State R MB TM B G C O UM U P Rows Addr) :=
  ⟨dueAfter, by rw [lastNowEq]; exact linkClockAfter, ipFitsAfter, by rw [lastNowEq]; exact ipClockAfter⟩

#print axioms tcpTopInvPlus_of_rowsAgree
#print axioms openResolutionRel_of_rowsAgree
#print axioms openResolutionRelWithSettle_of_rowsAgree
#print axioms openResolutionRelWithSettle_of_relatedByRows
#print axioms linkCoherent_of_linkRelShape
#print axioms bareIp_mtu_of_linkRelShape
#print axioms link_now_eq_latest_of_linkRelShape
#print axioms link_exists_cfg_now_eq_latest
#print axioms ipInv_of_ipRelHosts
#print axioms ip_fits_link_of_rfc_rels
#print axioms latest_append_le_of_at
#print axioms meetsRfc_prepare_latest_le
#print axioms meetsRfc_emit_latest_le
#print axioms link_prepare_keeps_clock_le
#print axioms ip_prepare_keeps_clock_le
#print axioms stackDriven_own_of_parts
#print axioms lower_preconditions_of_own
#print axioms lowerCall_keeps_own
#print axioms turnStep_keeps_own

end StackGlue.Poll
