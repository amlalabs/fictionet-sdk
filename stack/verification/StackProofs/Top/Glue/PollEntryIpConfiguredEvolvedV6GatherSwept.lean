import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV6Gather
import StackProofs.Top.Glue.PollNativeSweptArrivalGather6

/-! Gathering an IPv6 fragment over `IpEvolvedInv`, whatever stands past its deadline. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c₀ c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}

/-- `v6.gather` on `IpEvolvedInv` with live static routes. -/
theorem v6_gather_evolved_swept {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (inv : IpEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (noTie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = [])
    (now : U64) (t : Nat) (at_ : t = max now.val s.host.now.val) (bounded : t < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (decode : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p =
      ok (.Ok h))
    (fragment : h.tail = .Fragment at_f) (long : 40 ≤ p.length) (version : v6Version (wire p.val) = 6)
    (addressed : Addressed6 (hostOf c e4 e6 g4 g6) (wire p.val))
    (source : h.source.val = v6Src (wire p.val)) (destination : h.destination.val = v6Dst (wire p.val)) :
    ∃ a s', V6GatherSweptPost (IpEvolvedStep c₀) (IpEvolvedInv c e4 e6 r4 r6 g4 g6) c₀ (hostOf c e4 e6 g4 g6)
      (fun eff s1 q0 a s' => FragBody6Evolved c e4 e6 r4 r6 g4 g6 t eff cast p at_f h.field.val s1 q0 a s')
      s st now t cast p h at_f a s' := by
  obtain ⟨eff, eff_eq, eff_val⟩ : ∃ eff : U64, (if now > s.host.now then now else s.host.now) = eff ∧ eff.val = t :=
    ⟨_, rfl, by rw [at_]; split_ifs <;> scalar_tac⟩
  by_cases alone : NoSweep st.q (datagramKey6 (wire p.val) at_f.val) t
  · obtain ⟨a, s', post⟩ := v6_gather_evolved s st.q inv entries unfinished now t at_ bounded cast p h at_f alone
      decode fragment long version addressed source destination
    obtain ⟨s1, q0, pre, first, inv1, entries1, _, body⟩ := post.arrival
    rw [eff_eq] at first body
    refine ⟨a, s', post.gather_ok, eff, s1, q0, pre, eff_val, ?_, inv1, entries1, body⟩
    rcases first with ⟨rfl, rfl, rfl, ⟨why, rfl, rfl⟩ | unexpired⟩ | ⟨owe, sg6, rfl, selected, step, now1, _⟩
    · exact .inl ⟨⟨why, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact .inr (.refl alone (eff_val ▸ unexpired))
    · rw [eff_val] at step selected ⊢
      refine .inr (EvolvedKeyEnds.own6 (owe := owe) ⟨id, (by intro no; cases no), .inr rfl, (fun _ none => by cases none),
        fun gw chosen => by rw [routes6]; exact selected gw chosen, q0, by rw [host]; exact step, rfl⟩
        ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl (by rw [now1, eff_val]) step)
  have read := decode_fragment_props c e4 e6 g4 g6 p h at_f decode fragment
  have absent : ∀ r, (datagramKey6 (wire p.val) at_f.val, r) ∉ st.q.reasm := fun r held => alone (.inl ⟨r, held⟩)
  have wide : 576 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split at this <;> omega
  obtain ⟨s1, st1, pre, all, ends, at1, after⟩ := v6_fragment_swept host routes4 routes6 inv.toNative
    entries unfinished noStale noTie plain4 (eff_val.trans at_) (eff_val ▸ bounded) cast p h at_f long source
    destination read.header_fits read.end_le read.end_eq absent
  rw [eff_val] at ends
  rcases after with ⟨why, dropped⟩ | same
  · exact ⟨.Done, s, dropped, eff, s, st.q, [], eff_val, .inl ⟨⟨why, rfl, rfl⟩, rfl, rfl, rfl⟩, inv, entries, .inl ⟨rfl, rfl, why,
      recv6_dropped read.walk_eq (why.fragDrop6 (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) inv.reassemblyData4 inv.dataRoom.2 read.at_ge_40)⟩⟩
  obtain ⟨a, s', post⟩ := v6_gather_evolved s1 st1.q (all.inv.toEvolved (.inl wide)) all.inv6
    (fun e member => unfinished e (all.swept.reasm_subset e member)) now t (eff_val ▸ at1) bounded cast p h at_f
    (.inr (eff_val ▸ all.not_due)) decode fragment long version addressed source destination
  obtain ⟨s2, q0, pre2, first, inv2, entries2, _, body⟩ := post.arrival
  rw [later_clock_eq at1] at first body
  rcases first with ⟨_, rfl, rfl, _⟩ | ⟨owe, sg6, _, _, step, _⟩
  · exact ⟨a, s', same _ post.gather_ok, eff, _, _, pre, eff_val, .inr ends, inv2, entries2, body⟩
  · obtain ⟨r, facts⟩ := step_expire_reasm6_facts step
    exact absurd facts.timed_out (Nat.not_le_of_lt (all.not_due _ facts.mem))

#print axioms v6_gather_evolved_swept

end StackGlue.Poll
