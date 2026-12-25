import UdpLayer.Effect.Call
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.Sources
import CoreProofs.Effect.Addresses.V4
import CoreProofs.Effect.Addresses.V6

/-! # Query keeps `Sim`

`query_sim`: any IP/transport query (`GET_SRCADDR`, `GET_MAXSIZES`,
`ADVISE_DELIVPROB`) is `rfc/udp`'s query rule and keeps `Sim`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Any IP/transport query (`GET_SRCADDR`, `GET_MAXSIZES`, `ADVISE_DELIVPROB`)
is `rfc/udp`'s query rule and keeps `Sim`. -/
theorem query_sim
    {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    (qy : fictionet_interface_datagrams.Query fictionet_core.addresses.Address) (out : Slice U8) :
    ∃ x s', Returns (Udp.call mem s now (.Query qy) out) (x, s', out)
      (∃ r, HostAnswer mem c q.host (.query (hostViewOf c) (queryOf qy)) (.reply r) q.host
        (x, out) s' q ups n) := by
  have hs4 := hs.config.source4
  have hs6 := hs.config.source6
  have hz4 := hs.config.size4_max
  have hz6 := hs.config.size6_max
  have hsA := hs.config.addresses
  cases qy with
  | Advise p l r t =>
    refine ⟨some (.Reply (.Advise p l r t)), s,
        { returns := UdpEffect.call_query now out (by simp [Udp.query]),
          after := ⟨.advise p (toAddress l) (toAddress r) ⟨t.bv⟩,
                  { step := ⟨by simp [Udp.Host.QueryAllowed, queryOf], rfl⟩,
                    answer := rfl,
                    sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
  | SrcAddr remote tos =>
    cases remote with
    | V4 a =>
      obtain ⟨g, hg, -⟩ := group4_spec c.s4
      by_cases h0 : c.s4 = 0#u32
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          { returns := UdpEffect.call_query now out (by unfold Udp.query; rw [hs4, hg]; simp [h0]),
            after := ⟨.srcAddr none,
                  { step := ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
                      Udp.Host.Address.isV4, h0], rfl⟩,
                    answer := rfl,
                    sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
      · have hg0 := hcfg.s4_not_group h0
        refine ⟨some (.Reply (.SrcAddr (some (.V4 (core.num.U32.to_be_bytes c.s4))))), s,
            { returns := UdpEffect.call_query now out (by
                simp [Udp.query, CoreEffect.Addresses.v4_eq, hs4, h0, hg0]),
              after := ⟨.srcAddr (some (toAddress (.V4 (core.num.U32.to_be_bytes c.s4)))),
                      { step := ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
                          Udp.Host.Address.isV4, h0], rfl⟩,
                        answer := rfl,
                        sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
    | V6 a =>
      obtain ⟨g, hg, -⟩ := group6_spec c.s6
      by_cases h0 : c.s6 = 0#u128
      · refine ⟨some (.Reply (.SrcAddr none)), s,
          { returns := UdpEffect.call_query now out (by unfold Udp.query; rw [hs6, hg]; simp [h0]),
            after := ⟨.srcAddr none,
                  { step := ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
                      Udp.Host.Address.isV4, h0], rfl⟩,
                    answer := rfl,
                    sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
      · have hg0 := hcfg.s6_not_group h0
        refine ⟨some (.Reply (.SrcAddr (some (.V6 (core.num.U128.to_be_bytes c.s6))))), s,
            { returns := UdpEffect.call_query now out (by
                simp [Udp.query, CoreEffect.Addresses.v6_eq, hs6, h0, hg0]),
              after := ⟨.srcAddr (some (toAddress (.V6 (core.num.U128.to_be_bytes c.s6)))),
                      { step := ⟨by simp [Udp.Host.QueryAllowed, hostViewOf, queryOf, toAddress,
                          Udp.Host.Address.isV4, h0], rfl⟩,
                        answer := rfl,
                        sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
  | MaxSizes l remote tos =>
    cases remote with
    | V4 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH4_MAX s.size4_max)), s,
          { returns := UdpEffect.call_query now out (by simp [Udp.query]),
            after := ⟨.maxSizes 65515 s.size4_max.val,
                    { step := ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
                        toAddress, Udp.Host.Address.isV4, hz4], rfl⟩,
                      answer := by simp [answerUp, replyOf, UdpLayerTop.length4_max_val],
                      sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩
    | V6 a =>
      refine ⟨some (.Reply (.MaxSizes LENGTH6_MAX s.size6_max)), s,
          { returns := UdpEffect.call_query now out (by simp [Udp.query]),
            after := ⟨.maxSizes 65535 s.size6_max.val,
                    { step := ⟨by simp [Udp.Host.QueryAllowed, Udp.Host.lengthLimit, hostViewOf, queryOf,
                        toAddress, Udp.Host.Address.isV4, hz6], rfl⟩,
                      answer := by simp [answerUp, replyOf, UdpLayerTop.length6_max_val],
                      sim := sim_ups hs (fun j => by rw [handlePort_append]) }⟩ }⟩

end UdpLayerSim
