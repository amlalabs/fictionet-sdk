import StackProofs.Top.Glue.PollEntryIpArriveClockLeaves
import StackProofs.Top.Glue.PollEntryIpNativePrepareExpire
import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeKeyEndsLog
import StackProofs.Top.Glue.PollNativeSweptGather6
import IpLayer.Top.SetNow

/-! What stands past its deadline when an IPv6 fragment arrives, and the fragment after it. -/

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

/-- The clock an arrival may set first leaves the Redirect. -/
theorem redirOf_of_set_now {h h' : StackDifftest.StackHost R MB} {now : U64} {first : Bool}
    (run : (if first then Host.set_now (ipMem R MB) h now else ok h) = ok h') : redirOf h' = redirOf h := by
  split_ifs at run
  · rw [set_now_route_cache_eq] at run; cases Library.ok_inj run; rfl
  · cases Library.ok_inj run; rfl

/-- What `v6.gather` does with a fragment: it drops it first, or ends reassemblies past their deadline, and
then does `Body` in the state after them. -/
structure V6GatherSweptPost (step : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop)
    (Inv : StackDriven.IpState R MB → Whole.State → Prop) (c₀ : Config) (cfg : HostConfig)
    (Body : U64 → StackDriven.IpState R MB → Whole.State →
      fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken →
      StackDriven.IpState R MB → Prop)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (now : U64) (t : Nat)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) fictionet_interface_packets.Taken) (s' : StackDriven.IpState R MB) : Prop where
  run : v6.gather (ipMem R MB) s now cast p h at_f = ok (a, s')
  after_pre : ∃ (eff : U64) (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List IpEvolvedEv), eff.val = t ∧
    EvolvedFragmentEnds step c₀ (DroppedFirst6 cfg st.q (wire p.val) at_f.val ∧ a = .Done ∧ s' = s)
      (datagramKey6 (wire p.val) at_f.val) t s st s1 q0 pre ∧
    Inv s1 q0 ∧ ReasmV6Inv cfg q0.reasm ∧ Body eff s1 q0 a s'

/-- The clock a fragment is judged at. -/
theorem later_clock_eq {now x eff : U64} (at_ : eff.val = max now.val x.val) :
    (if now > x then now else x) = eff := by
  refine UScalar.eq_of_val_eq ?_
  rw [at_]; split_ifs with moved
  · exact (Nat.max_eq_left (Nat.le_of_lt moved)).symm
  · exact (Nat.max_eq_right (Nat.le_of_not_lt moved)).symm

/-- Without a reassembly of the fragment's datagram, every one past its deadline ends, unless the
fragment is dropped before that; then the fragment is gathered as in the state after those ends. -/
theorem v6_fragment_swept {s : StackDriven.IpState R MB} {st : IpEvolvedState}
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (entries : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm)
    (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (noTie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = [])
    {now eff : U64} (at_ : eff.val = max now.val s.host.now.val) (bounded : eff.val < U64.max)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize) (long : 40 ≤ p.length)
    (source : h.source.val = v6Src (wire p.val)) (destination : h.destination.val = v6Dst (wire p.val))
    (fits : at_f.val + 8 ≤ h.end.val) (inside : h.end.val ≤ p.length) (stop : h.end.val = limit6 (wire p.val))
    (absent : ∀ r, (datagramKey6 (wire p.val) at_f.val, r) ∉ st.q.reasm) :
    ∃ s1 st1 pre, NativeExpirePost c₀ c e4 e6 r4 r6 g4 g6 s st eff s1 st1 pre ∧
      EvolvedKeyEnds (IpEvolvedStep c₀) c₀ (datagramKey6 (wire p.val) at_f.val) eff.val s st s1 st1.q pre ∧
      eff.val = max now.val s1.host.now.val ∧
      ((DroppedFirst6 (hostOf c e4 e6 g4 g6) st.q (wire p.val) at_f.val ∧
          v6.gather (ipMem R MB) s now cast p h at_f = ok (.Done, s)) ∨
        ∀ after, v6.gather (ipMem R MB) s1 now cast p h at_f = ok after →
          v6.gather (ipMem R MB) s now cast p h at_f = ok after) := by
  have le : s.host.now.val ≤ eff.val := by rw [at_]; exact Nat.le_max_right _ _
  have mtu : c.mtu = c₀.mtu := UScalar.eq_of_val_eq (congrArg HostConfig.mtu4 host).symm
  obtain ⟨s1, st1, pre, all⟩ := ipNativeEvolvedInv_expire eff mtu host routes4 routes6 inv entries noStale
    noTie unfinished le bounded plain4
  have ends : EvolvedKeyEnds (IpEvolvedStep c₀) c₀ (datagramKey6 (wire p.val) at_f.val) eff.val s st s1 st1.q pre :=
    .sweep absent all.runs all.silent all.none_expired (fun some => by rw [all.now_eq some]) all.swept all.not_due
  have at1 : eff.val = max now.val s1.host.now.val := by
    by_cases none_ : pre = []
    · rw [(ends.none_ended none_).1]; exact at_
    · rw [ends.now_eq none_]; omega
  obtain ⟨_, table⟩ := inv.reasm
  obtain ⟨_, table1⟩ := all.inv.reasm
  refine ⟨s1, st1, pre, all, ends, at1, v6_gather_after_expire (mem := ipMem R MB) cast p h at_f fits inside stop inv.reassemblyData4
    (later_clock_eq at_) (later_clock_eq at1) all.swept.data_max fun f read => ?_⟩
  have key := keyOf_fragmentKey6 long source destination read
  have canonical : KeyCanonical (fragmentKey6 h f) := rfl
  constructor
  · rw [ip_expire_key_run _ _ _ _ _ (reasm_find_absent table canonical (by rw [key]; exact absent)), ite_eq_left rfl]
    exact all.run
  · exact ip_expire_key_none_due table1 all.not_due (reasm_find_absent table1 canonical (by
      rw [key]; exact fun r held => absent r (all.swept.reasm_subset _ held)))

/-- The end of the datagram's own reassembly, as the ends before its fragment. -/
theorem EvolvedKeyEnds.own6 {step : IpEvolvedState → IpEvolvedEv → IpEvolvedState → Prop} {cfg : HostConfig}
    {s s1 : StackDriven.IpState R MB} {st : IpEvolvedState} {q0 : Whole.State} {k : Key} {t : Nat}
    {owe : Option StackBoundary.Frame} {ev : IpEvolvedEv}
    (made : step st ev { st with q := q0 }) (silent : ev.SilentAt c₀ t) (called : ev.reasmEnd = some (t, k))
    (now_eq : s1.host.now.val = t) (model : Whole.Step cfg ipChoices st.q (.expireReasm6 t k owe) q0) :
    EvolvedKeyEnds step c₀ k t s st s1 q0 [ev] := by
  obtain ⟨r, facts⟩ := step_expire_reasm6_facts model
  exact .one made silent now_eq called facts.mem facts.timed_out (by rw [facts.state_eq])

#print axioms v6_fragment_swept

end StackGlue.Poll
