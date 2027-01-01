import IpLayer.Lemmas.Id4.Sends
import IpLayer.Lemmas.Send.Wrap4NoRoutes
import IpLayer.Top.HeaderMost

/-! # IP writes the header of an IPv4 send -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32}
  {g6 : List U128} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {sa da : Std.Array U8 4#usize}

/-- **IP writes the header of an IPv4 send**, whatever the next hop. `may` is what is known of the datagram for each Identification,
each answer of the learned path MTUs and each time. -/
theorem RoutedInv.wraps4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 ip q)
    (aged : q.aged = ip.host.now.val) (source : rq.source = .V4 sa) (destination : rq.destination = .V4 da)
    (held : IpEffect.OneHop4 ip.host (core.num.U32.from_be_bytes sa) →
      e4.any (fun e => decide (e.address = core.num.U32.from_be_bytes sa)) = true) {out : Slice U8}
    {may : Bool → Ipv4Datagram → Prop}
    (written : ∀ floorHeld id at_, ∃ e4' out' dg,
      Ipv4BuiltOfWrite c e4' e6 g4 g6 rq sa da out 0 out' dg floorHeld id at_ ∧ may floorHeld dg) (now : U64) :
    ∃ host out' dg keep e4' floorHeld id at_,
      let sent := { q with sent4 := q.sent4 ++ [(host.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)] }
      Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap mem ip now rq out = ok ({ ip with host }, out') ∧
      host.now.val = max (Machines.callTime now) ip.host.now.val ∧
      Ipv4BuiltOfWrite c e4' e6 g4 g6 rq sa da out 0 out' dg floorHeld id at_ ∧
      may ((q.pmtu4.keep keep).floorHeld (core.num.U32.from_be_bytes da).bv) dg ∧
      (∀ i, keep i = false → (q.pmtu4.entry i).isSome = true →
        Ipv4PmtuIncreaseAllowed host.now.val (q.pmtu4.tooBigAt i) none) ∧
      (∀ req hop frame, IpLayerId4.IdsStep c q (IpLayerId4.hostIds ip.host)
        (.send4 host.now.val 0 req (.sent hop [dg]) [frame] .sent) sent (IpLayerId4.hostIds host)) ∧
      redirOf host = redirOf ip.host ∧ RoutedInv mem c e4 e6 r4 r6 g4 g6 { ip with host } sent := by
  obtain rfl := inv.cfgEq
  obtain ⟨entries, cache, read, -, times⟩ := inv.pmtu4
  have value := ipEff_val now ip.host.now
  have below := inv.nowBelowMax
  obtain ⟨life, duration, bounded⟩ := identification_lifetime_spec mem ip.host
  generalize floor : IpLayerPmtu.floorHeld4 entries ip.host.path_mtu_entries.1.val (core.num.U32.from_be_bytes da)
    (if callNow now > ip.host.now then callNow now else ip.host.now) ip.host.config.path_mtu_expiry_ms.1 = floorHeld
  obtain ⟨id, after, allocation⟩ := allocation4 mem ip.host rq (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da)
    (if callNow now > ip.host.now then callNow now else ip.host.now) ((sendOf rq []).df4 floorHeld) duration bounded
  obtain ⟨e4', out', dg, wrote, may_⟩ := written floorHeld id
    (if callNow now > ip.host.now then callNow now else ip.host.now)
  obtain ⟨last, until_, run, hops, drawn⟩ :=
    wrap4_writes inv.memLaws inv.addr4 cache floor.symm source destination held allocation wrote.write_eq
  generalize (if callNow now > ip.host.now then callNow now else ip.host.now) = eff at *
  have later : ip.host.now.val ≤ eff.val := by omega
  have early : eff.val < U64.max := by omega
  have ids (req hop frame) := IpLayerId4.idsStep_send4 (c := ip.host.config) (q := q)
    (host' := { ip.host with now := eff, last4 := last, last4_until := until_, ident4 := after })
    (q' := { q with sent4 := q.sent4 ++ [(eff.val, (hostOf ip.host.config e4 e6 g4 g6).mdl, dg)] }) (clockMs := 0) (req := req)
    (r := .sent hop [dg]) (frames := [frame]) (u := .sent)
    (tuple := ⟨core.num.U32.from_be_bytes sa, core.num.U32.from_be_bytes da, rq.protocol⟩)
    later early inv.ident4Key rfl (hostOf_mdl_pos ..) (IpLayerId4.waiting_told inv.owed) wrote.df_eq wrote.atomic wrote.key_eq
    wrote.identification_eq drawn
  have key : after.key = ip.host.ident4.key := by
    rcases drawn with ⟨_, same⟩ | ⟨_, _, _, issue⟩
    · rw [same]
    · exact issue.key
  refine ⟨_, out', dg, IpLayerPmtu.keep4At entries eff.val ip.host.config.path_mtu_expiry_ms.1, e4', floorHeld, id, _,
    run, value, wrote,
    ?_, fun i drop some_ => IpLayerPmtu.keep4At_dropped read times i drop some_,
    fun req hop frame => (ids req hop frame).2, rfl, ?_⟩
  · change may ((IpLayerPmtu.estimates4 (q.pmtu4.keep _)).floorHeld _) dg
    rw [IpLayerPmtu.estimates4_keep, read, ← IpLayerPmtu.ipv4CacheAtN_age (aged.le.trans later), ← IpLayerPmtu.ipv4CacheAt_eq_N,
      IpLayerPmtu.ipv4CacheAt_floorHeld]
    subst floor
    exact may_
  · exact routedInv_frame inv [.now, .last4, .last4Until, .ident4] [.sent4] (by ip_frame_same) (by ip_frame_same) (by
      routed_frame_rest
      case last4 =>
        rcases hops with rfl | rfl | ⟨_, _, rfl, noRedirect, _, hop⟩
        · exact inv.last4
        · nofun
        · rintro _ _ ⟨⟩; exact ⟨noRedirect, fun src tos _ own => hop src tos own⟩
      case last4Redir =>
        intro redirect
        rcases hops with rfl | rfl | ⟨_, _, _, noRedirect, _⟩
        · exact inv.last4Redir redirect
        · rfl
        · cases redirect.symm.trans noRedirect
      case routeCache =>
        refine ⟨fun routed => ?_, fun src dst next same => ?_⟩
        · rcases hops with rfl | rfl | ⟨_, _, _, _, noRoute, _⟩
          · exact inv.routeCache.last4_empty routed
          · rfl
          · obtain ⟨_, _, _, take⟩ := inv.routes4Take
            exact absurd (by simpa [noRoute, triedOrder, roundFrom] using take.symm) routed
        · obtain ⟨own, clock, before, rest⟩ := inv.routeCache.last6_valid src dst next same
          exact ⟨own, clock, before.trans later, rest⟩
      case limitLeNow => exact inv.limitLeNow.trans later
      case nowBelowMax => exact early
      case agedLe => exact inv.agedLe.trans later
      case ident4Key => exact key.trans inv.ident4Key)

end IpLayerTop
