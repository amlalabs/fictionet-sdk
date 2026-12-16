import StackProofs.Top.Glue.PollNativeRoutedLiftHeader
import StackProofs.Top.Glue.PollNativeRoutedArrivalV4Redirect

/-! The actual native whole-datagram IPv4 Redirect delivery as an operative
routed model step after its native settlement prefix. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV4 IpLayerFrontFitting IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

private theorem RoutedRedirect4Post.keepsIPv6Entries
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {t : Nat} {w : List UInt8}
    {link : StackBoundary.LinkCast} {sender : U32} {msg : Slice U8} {h' : StackHost R MB}
    {act : Icmp4Action} {paths : HostPaths} {owed : List StackBoundary.Frame} {sg : Option U32}
    (post : RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 s q t w link sender msg h' act paths owed sg) :
    ∀ entry ∈ paths.routes, entry.key.ipv6 = true → entry ∈ q.paths.routes := by
  intro entry member ipv6
  rcases post.outcome with rejected | ⟨qsrc, qdst, qtos, gw, accepted⟩
  · rwa [rejected.2.1] at member
  · rw [accepted.paths_eq, routedRedirectPaths, List.mem_cons] at member
    rcases member with inserted | kept
    · rw [inserted] at ipv6
      cases ipv6
    · exact (List.mem_filter.mp kept).1

/-- The successful native Redirect handler appends the operative routed event
from the actual settled state, preserving the native still-owed alternative. -/
theorem native_v4_deliver_redirect_routed_step {c₀ : Config} {st : IpEvolvedState} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (cfg : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (initial : st.q = q)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (now : U64) (normalized : callNow now = now) (aged : q.aged = s.host.now.val)
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken_ingress p = ok (some h))
    (hwf : WellFormed4 (wire p.val)) (hwh : Whole4 (wire p.val)) (hclean : Clean4 (wire p.val))
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link))
    (hhl : h.header_len.val = v4HeaderLen (wire p.val)) (htl : h.total_len.val = v4TotalLength (wire p.val))
    (hsrc : h.source.val = v4Src (wire p.val)) (hpr : h.protocol.val = v4Protocol (wire p.val)) (icmp : h.protocol = 1#u8)
    (hmean_ex : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val))
    (h8 : 8 ≤ (payload4 (wire p.val)).length) (hcv : ChecksumVerifies (payload4 (wire p.val)))
    (ht5 : byteAt (payload4 (wire p.val)) 0 = 5) (cast : v4.Cast4) :
    let t := max now.val s.host.now.val
    ∃ host state pre host',
      RoutedArrivalSettlePost c e4 e6 r4 r6 g4 g6 s q now host state pre ∧
      v4.deliver (ipMem R MB) s.host now h { cast := cast, link := link } p = ok (.Done, host') ∧
      ((host' = host ∧ LeftOwed (ipMem R MB) s.host now) ∨
        ∃ host1 msg sg action paths owed,
          host1.now.val = t ∧ redirOf host1 = redirOf s.host ∧ state.owed = [] ∧ wire msg.val = payload4 (wire p.val) ∧
          RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with host := host1 } state t (wire p.val)
            (castOf link) h.source msg host' action paths owed sg ∧
          (∀ gw, sg = some gw → ∃ dst, LongestPrefixRoute4 (r4.map toSpecRoute4) dst t (some gw.bv)) ∧
          Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg none) ipChoices state
            (.icmp4 t (wire p.val) (castOf link) .none action []) { state with paths := paths, owed := owed } ∧
          host'.now.val = t ∧
          IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host' } { state with paths := paths, owed := owed } ∧
          (r4 = [] ∨ NoStaleRoute4 (redirOf host') paths) ∧ host'.limit.last = s.host.limit.last ∧
          IpNativeRoutedStep c₀ g4 g6 { st with q := state }
            (.routedRedirect4 t none (wire p.val) (castOf link) action sg)
            { st with q := { state with paths := paths, owed := owed } }) := by
  dsimp only
  obtain ⟨host, state, pre, host', settled, run, result⟩ :=
    native_v4_deliver_redirect_routed hinv hns now normalized aged link p h taken hwf hwh hclean
      haddr hhl htl hsrc hpr icmp hmean_ex h8 hcv ht5 cast
  refine ⟨host, state, pre, host', settled, run, ?_⟩
  rcases result with left |
    ⟨host1, msg, sg, action, paths, owed, atTime, redirectEq, emptyOwed, msgEq, redirected,
      selected, legacyStep, nowEq, inv, noStale, limitEq⟩
  · exact Or.inl left
  refine Or.inr ⟨host1, msg, sg, action, paths, owed, atTime, redirectEq, emptyOwed, msgEq,
    redirected, selected, legacyStep, nowEq, inv, noStale, limitEq, ?_⟩
  have cfgSettled : ({ st with q := state } : IpEvolvedState).hostConfig c₀ g4 g6 =
      hostOf c e4 e6 g4 g6 := by
    simpa only [IpEvolvedState.hostConfig, IpEvolvedState.hosts, settled.keepsSix, ← initial] using cfg
  have rerouted := redirected.rerouted_static
  rw [atTime] at rerouted
  obtain ⟨_, _, facts⟩ := step_icmp4_facts legacyStep
  unfold IpNativeRoutedStep
  rw [cfgSettled]
  simp only [routes4, routes6]
  exact ⟨facts.icmp_protocol, facts.accepted.1, facts.accepted.2, facts.recv_icmp, selected,
    paths, owed, redirected.answer, rerouted, redirected.keepsIPv6Entries, rfl⟩

/-- Actual fragmented IPv4 Redirect completion, preserving the silent native
completion and deriving the routed event at the reached native host clock. -/
theorem native_v4_reassembled_redirect_routed_step {c₀ : Config} {st : IpEvolvedState} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (cfg : st.hostConfig c₀ g4 g6 = hostOf c e4 e6 g4 g6)
    (routes4 : st.routes4 = r4) (routes6 : st.routes6 = r6)
    (initial : st.q = q)
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    {rCfg : HostConfig} (hto : ∀ k0, timeout rCfg k0 = timeout (hostOf c e4 e6 g4 g6) k0)
    (hreasm : ReasmInv (ipMem R MB) rCfg s.reasm q.reasm)
    (now : U64) (atIdx : Usize) (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : (ipMem R MB).coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : (ipMem R MB).coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length) (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv4 : (ss.val[atIdx.val]'hvl).key.version = .V4) (k : Key) (r : Reassembly) (z : Zero)
    (hmem : (k, r) ∈ q.reasm) (hmatch : SlotMatches rCfg s.reasm.data_max.val bs atIdx.val (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN) (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm_body : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (hredir_full : ∀ ecnVal,
      let body0 := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      let full := reassembledEcn4 z.header body0.length ecnVal ++ body0
      v4Protocol full = 1 ∧ 8 ≤ (payload4 full).length ∧ ChecksumVerifies (payload4 full) ∧ byteAt (payload4 full) 0 = 5) :
    let t := s.host.now.val
    ∃ s', RoutedReassembledRedirectPost c e4 e6 r4 r6 g4 g6 s q now t atIdx k s' ∧
      ((∃ w link, s'.host = s.host ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k }
          (.completeReasm4 k w link .none) { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }) ∨
      ∃ w link sender msg act paths owed sg,
        RoutedRedirect4Post c e4 e6 r4 r6 g4 g6 { s with reasm := s'.reasm }
          { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) }
          t w link sender msg s'.host act paths owed sg ∧
        IpNativeRoutedStep c₀ g4 g6 st (.routedRedirect4 t (some k) w link act sg)
          { st with q := { q with
              paths := paths
              owed := owed
              reasm := q.reasm.filter (fun e => decide (e.1 ≠ k))
              held := if q.held = some k then none else q.held } }) := by
  dsimp only
  obtain ⟨s', post, result⟩ := native_v4_reassembled_redirect_routed_with_packet
    hinv hns hto hreasm now s.host.now.val atIdx hat ss bs hss hbs hvl hgath hv4 k r z hmem hmatch
    htot_ne hfin hreasm_body hredir_full
  refine ⟨s', post, ?_⟩
  rcases result with silent | ⟨w, link, sender, msg, act, paths, owed, sg, redirected, packet⟩
  · exact Or.inl silent
  refine Or.inr ⟨w, link, sender, msg, act, paths, owed, sg, redirected, ?_⟩
  obtain ⟨r₁, n, z₁, body, code, member, key, finished, fits, reassembles, ecn, full,
    linkGroup, protocol, accepted, recv⟩ := packet
  have selected := redirected.route_ok
  have rerouted := redirected.rerouted_static
  have keep := redirected.keepsIPv6Entries
  unfold IpNativeRoutedStep
  rw [cfg]
  simp only [initial, routes4, routes6]
  exact ⟨r₁, n, z₁, body, code, paths, owed, member, key, finished, fits, reassembles, ecn, full,
    linkGroup, protocol, accepted, recv, selected, redirected.answer, rerouted, keep, rfl⟩

end StackGlue.Poll
