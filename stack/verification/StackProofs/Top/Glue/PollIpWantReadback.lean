import StackProofs.Top.Glue.PollIpHeader
import StackProofs.Top.Glue.PollRelation
import IpLayer.Effect.Ip.Wake
import IpLayer.Top.Join.HostParts

/-! An IP wait arms a wakeup while leaving the request's header decision
in place. It does not give the enclosing chain a resolution token. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open StackDriven.Prepare (networkTakes ipTakes ipLayer ipLearns linkTakes linkTold)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private abbrev ipv4Scan (s : StackDriven.IpState R MB) (wantWake identWake : U64)
    (destination : U32) (now : U64) (rows : Slice Cidr4) (index : Usize) :=
  let h := s.host
  Host.next_hop4_v4_at_loop (ipMem R MB) h.config h.v4 h.v4_len h.v6 h.v6_len h.last4 h.last6
    h.limit h.limit4 h.icmp h.payload_max h.routes4_len h.routes6_len h.now h.last4_until h.last6_until
    h.routes4 h.routes6 wantWake h.redirect4_src h.redirect4_dst h.redirect4_tos h.redirect4_set
    h.redirect4_gw h.groups4_len h.groups6_len h.groups4 h.groups6 h.pmtu6 h.path_mtu_entries h.has_pmtu4
    h.has_pmtu6 h.ident4 identWake h.link_mtu6 h.six h.acquiring4 h.pmtu4 h.address_limits h.route_limits
    destination now rows index

private theorem ipv4_scan_ignores_wake_clocks (s : StackDriven.IpState R MB) (wantWake identWake : U64)
    (destination : U32) (now : U64) (rows : Slice Cidr4) (index : Usize) :
    ipv4Scan s wantWake identWake destination now rows index =
      ipv4Scan s s.host.want_wake s.host.ident4_wake destination now rows index := by
  unfold ipv4Scan
  dsimp only
  conv_lhs => rw [Host.next_hop4_v4_at_loop.eq_def]
  conv_rhs => rw [Host.next_hop4_v4_at_loop.eq_def]
  by_cases within : index < s.host.v4_len
  · simp only [within, ↓reduceIte]
    apply IpLayerTop.bind_congr_fun
    intro cidr
    apply IpLayerTop.bind_congr_fun
    intro mask
    simp only [lift, bind_ok]
    split
    · rfl
    · obtain ⟨next, advance, value⟩ :=
        Library.ok_of_spec (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      simp only [advance, bind_ok]
      change ipv4Scan s wantWake identWake destination now rows next =
        ipv4Scan s s.host.want_wake s.host.ident4_wake destination now rows next
      exact ipv4_scan_ignores_wake_clocks s wantWake identWake destination now rows next
  · simp only [within, ↓reduceIte, Host.gateway4_hop, v4.broadcast_hop4]
termination_by s.host.v4_len.val - index.val
decreasing_by scalar_tac

private theorem header_ignores_wake_clocks (s : StackDriven.IpState R MB)
    (request : IpSend U32 Unit) (wantWake identWake : U64) :
    fictionet_layer_ip.Host.header_for (ipMem R MB)
      { s.host with want_wake := wantWake, ident4_wake := identWake } request =
    fictionet_layer_ip.Host.header_for (ipMem R MB) s.host request := by
  cases dest : request.destination <;> cases src : request.source <;>
    cases hop : request.hop_limit <;>
    simp only [Host.header_for, dest, src, hop, bind_ok, uncurry_apply_pair,
      Host.header4, Host.header_any_ip4, Host.holds4, Host.holds6, Host.hop6_for,
      Host.next_hop4_for_at, Host.next_hop4_v4_at, Host.next_hop6, Host.next_hop6_at,
      Host.payload_max4, Host.payload_max6, Host.route6_for, Host.send_df4,
      v4.Host.any_ip_ours4, v6.Host.any_ip_ours6, v6.Host.own6,
      Host.is_direct4, Host.gateway4_hop, Host.df4, Host.pmtu6_entries, v4.broadcast_hop4]
  all_goals
    have scan (destination : U32) (now : U64) (rows : Slice Cidr4) (index : Usize) :=
      ipv4_scan_ignores_wake_clocks s wantWake identWake destination now rows index
    dsimp only [ipv4Scan] at scan
    simp only [scan]

private theorem ip_want_later_frame {s next : StackDriven.IpState R MB}
    {tick : U64} {request : IpSend U32 Unit}
    (later : fictionet_layer_ip.Host.header_for (ipMem R MB) s.host request = ok .Later)
    (run : (ipLayer R MB).want s tick request = ok next) :
    ∃ wantWake identWake,
      next = { s with host := { s.host with want_wake := wantWake, ident4_wake := identWake } } := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    (ipMem R MB) s tick request = _ at run
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at run
  rw [Machines.call_time_eq, bind_ok, later, bind_ok] at run
  simp only [bind_ok, ↓reduceIte] at run
  obtain ⟨effective, _, run⟩ := Library.bind_ok_inv run
  have afterWake (ownWake : U64)
      (recorded : (do
        let cut ← core.num.U64.MAX - 1000#u64
        if effective < cut then do
          let wake ← effective + 1000#u64
          ok { s with host := { s.host with want_wake := wake, ident4_wake := ownWake } }
        else ok { s with host := { s.host with want_wake := 0#u64, ident4_wake := ownWake } }) = ok next) :
      ∃ wantWake identWake,
        next = { s with host := { s.host with want_wake := wantWake, ident4_wake := identWake } } := by
    obtain ⟨_, _, recorded⟩ := Library.bind_ok_inv recorded
    split at recorded
    · obtain ⟨wake, _, recorded⟩ := Library.bind_ok_inv recorded
      exact ⟨wake, ownWake, (Library.ok_inj recorded).symm⟩
    · exact ⟨0#u64, ownWake, (Library.ok_inj recorded).symm⟩
  cases source : request.source <;> rw [source] at run
  · cases destination : request.destination <;> rw [destination] at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨wait, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨cfg, counts, identWake⟩, read, run⟩ := Library.bind_ok_inv run
      have same : cfg = s.host.config ∧ counts = s.host.path_mtu_entries := by
        cases wait with
        | none =>
          obtain ⟨cfgEq, pairEq⟩ := Library.ok_pair_inj read
          exact ⟨cfgEq.symm, (Prod.mk.inj pairEq).1.symm⟩
        | some _ =>
          obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
          obtain ⟨⟨cfg', _⟩, cfgRead, read⟩ := Library.bind_ok_inv read
          have cfgEq : cfg' = s.host.config := by
            split at cfgRead
            · split at cfgRead
              · obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                obtain ⟨_, _, cfgRead⟩ := Library.bind_ok_inv cfgRead
                exact (Library.ok_pair_inj cfgRead).1.symm
              · exact (Library.ok_pair_inj cfgRead).1.symm
            · exact (Library.ok_pair_inj cfgRead).1.symm
          obtain ⟨_, _, read⟩ := Library.bind_ok_inv read
          obtain ⟨sameCfg, pairEq⟩ := Library.ok_pair_inj read
          exact ⟨sameCfg.symm.trans cfgEq, (Prod.mk.inj pairEq).1.symm⟩
      obtain ⟨rfl, rfl⟩ := same
      change (if effective < identWake then _ else _) = ok next at run
      split at run
      · exact ⟨s.host.want_wake, identWake, (Library.ok_inj run).symm⟩
      · exact afterWake identWake run
    · exact afterWake s.host.ident4_wake run
  · exact afterWake s.host.ident4_wake run

/-- A native IP want can change only the general and IPv4 ID wake clocks,
independently of which header decision triggered it. -/
theorem ip_want_wake_fields {s next : StackDriven.IpState R MB}
    {tick : U64} {request : IpSend U32 Unit}
    (wanted : (ipLayer R MB).want s tick request = ok next) :
    ∃ wantWake identWake,
      next = { s with host := { s.host with want_wake := wantWake, ident4_wake := identWake } } := by
  have run := wanted
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
    (ipMem R MB) s tick request = _ at run
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at run
  rw [Machines.call_time_eq, bind_ok] at run
  obtain ⟨answer, header, run⟩ := Library.bind_ok_inv run
  cases answer with
  | Later => exact ip_want_later_frame header wanted
  | Now _ | Never _ =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
      exact ⟨s.host.want_wake, s.host.ident4_wake, (Library.ok_inj run).symm⟩

/-- The second header read after IP's native wait is still Later. -/
theorem ip_want_later_header {s next : StackDriven.IpState R MB} {tick : U64}
    {request : IpSend U32 Unit}
    (later : (ipLayer R MB).header s request = ok (.Later, s))
    (wanted : (ipLayer R MB).want s tick request = ok next) :
    (ipLayer R MB).header next request = ok (.Later, next) := by
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) s request = _ at later
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at later
  obtain ⟨answer, first, later⟩ := Library.bind_ok_inv later
  cases (Library.ok_pair_inj later).1
  obtain ⟨wantWake, identWake, rfl⟩ := ip_want_later_frame first wanted
  change fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
    (ipMem R MB) _ request = _
  unfold fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header
  rw [header_ignores_wake_clocks s request wantWake identWake, first, bind_ok]

/-- An IP-only retry returns no link resolution token before the next
lower step consumes its shared prepare. -/
theorem network_ip_wait_has_no_resolution
    {s waiting : StackDriven.IpState R MB} {link : StackDriven.LinkState} {tick : U64}
    {request : IpSend U32 Unit} {pending : layer.Pending (Frame U32)}
    (later : (ipLayer R MB).header s request = ok (.Later, s))
    (wanted : (ipLayer R MB).want s tick request = ok waiting) :
    (networkTakes R MB).LayerInst.resolving_v6 ⟨link, waiting, pending⟩ request =
      ok (none, ⟨link, waiting, pending⟩) := by
  change layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6 (ipTakes R MB) (ipLayer R MB)
    linkTakes linkTold (ipLearns R MB) ⟨link, waiting, pending⟩ request = _
  unfold layer.Chain.Insts.Fictionet_coreLayerLayer.resolving_v6
  rw [ip_want_later_header later wanted, bind_ok]
  change (do
    let (token, written) ← (ok (none, waiting) : Result (Option U64 × StackDriven.IpState R MB))
    ok (token, (⟨link, written, pending⟩ : Network R MB))) = _
  simp [Std.bind_tc_eq]

#print axioms ip_want_wake_fields
#print axioms ip_want_later_header
#print axioms network_ip_wait_has_no_resolution

end StackGlue.Poll
