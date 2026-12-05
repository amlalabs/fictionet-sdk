import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.Sources

/-! # Query keeps `Sim`

`query_sim`: any IP/transport query (`GET_SRCADDR`, `GET_MAXSIZES`,
`ADVISE_DELIVPROB`) is `rfc/udp`'s query rule and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

/-- Any IP/transport query (`GET_SRCADDR`, `GET_MAXSIZES`, `ADVISE_DELIVPROB`)
is `rfc/udp`'s query rule and keeps `Sim`. -/
theorem query_sim {X M P R AD : Type} (refM : core.convert.AsRef M (Slice Meta))
    (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8))
    (mutP : core.convert.AsMut P (Slice U8)) (rowsI : fictionet_core.layer.Rows R (Socket M P)) (refA : core.convert.AsRef AD memory.Addresses) (BOOT : Result Bootstrap)
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim refM refP rowsI refA BOOT c s q ups n) (now : U64)
    (qy : fictionet_interface_datagrams.Query fictionet_core.addresses.Address) (out : Slice U8) :
    ∃ x s', Udp.call (⟨BOOT, refM, mutM, refP, mutP, rowsI, refA⟩ : memory.Memory X M P R AD) s now
        (.Query qy) out = ok (x, s', out) ∧
      ∃ r, Udp.Host.Step (Message := Msg) q.host (.query (hostViewOf c) (queryOf qy))
          (.reply r) q.host ∧
        answerUp (x, out) (.result (.reply r)) ∧
        Sim refM refP rowsI refA BOOT c s' q (ups ++ [.answer (x, out)]) n := by
  obtain ⟨hs4, hs6, hz4, hz6, hsA, hsU⟩ := hs.config
  cases qy with
  | Advise p l r t =>
    refine ⟨some (.Reply (.Advise p l r t)), s, by simp [Udp.call, Udp.query],
      .advise p (toAddress l) (toAddress r) ⟨t.bv⟩,
      ⟨by simp [Udp.Host.QueryAllowed, queryOf], rfl⟩,
      rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
  | SrcAddr remote tos =>
    cases remote with
    | V4 a =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases h0 : c.s4 = 0#u32
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          by unfold Udp.call Udp.query; rw [hs4, hg]; simp [h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · have hg0 := hcfg.2.1 h0
        refine ⟨some (.Reply (.SrcAddr (some (.V4 (core.num.U32.to_be_bytes c.s4))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v4, lift, hs4, h0, hg0],
          .srcAddr (some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases h0 : c.s6 = 0#u128
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          by unfold Udp.call Udp.query; rw [hs6, hg]; simp [h0],
          .srcAddr none, ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
      · have hg0 := hcfg.2.2.1 h0
        refine ⟨some (.Reply (.SrcAddr (some (.V6 (core.num.U128.to_be_bytes c.s6))))), s,
          by simp [Udp.call, Udp.query, fictionet_core.addresses.Address.v6, lift, hs6, h0, hg0],
          .srcAddr (some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))),
          ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
            Udp.Host.Address.isV4, h0], rfl⟩,
          rfl, sim_ups hs (fun j => by rw [handlePort_append])⟩
  | MaxSizes l remote tos =>
    cases remote with
    | V4 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH4_MAX s.size4_max)), s, by simp [Udp.call, Udp.query],
        .maxSizes 65515 s.size4_max.val,
        ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
          toAddress, Udp.Host.Address.isV4, hz4], rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length4_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩
    | V6 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH6_MAX s.size6_max)), s, by simp [Udp.call, Udp.query],
        .maxSizes 65535 s.size6_max.val,
        ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
          toAddress, Udp.Host.Address.isV4, hz6], rfl⟩,
        by simp [answerUp, replyOf, UdpLayerSend.length6_val],
        sim_ups hs (fun j => by rw [handlePort_append])⟩

end UdpLayerSim
