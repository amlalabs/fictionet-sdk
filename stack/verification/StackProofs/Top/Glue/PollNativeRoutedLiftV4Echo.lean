import StackProofs.Top.Glue.PollAnyIpEcho4

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

section NativeV4Echo

variable {R MB : Usize}

/-- Exact native Echo Reply execution and its receive-side result. -/
structure NativeV4EchoRoutedPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (w : List UInt8) (link : StackBoundary.LinkCast) (t : Nat)
    (r : Result (IpHostEV4 R MB)) (h' : IpHostEV4 R MB) (times : IpTimes := .steady c) : Prop where
  run : r = ok h'
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  redirect_kept : redirOf h' = redirOf s.host
  outcome :
    (s.host.icmp.len.val = s.host.icmp.count.val ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } q) ∨
    (∃ act owe sg4,
      (∀ gw, sg4 = some gw → ∃ dst4, LongestPrefixRoute4 (r4.map toSpecRoute4) dst4 s.host.now.val (some gw.bv)) ∧
      Answer4 (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices t q.paths w link act owe q.paths ∧
      IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe })

private theorem native_local4_facts {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} (config : NativeConfigOk c e4 e6 g4 g6)
    (dest : U32) (localDest : IsLocal4 e4 dest) :
    ¬ IsBcast4 e4 dest ∧ dest.val / 268435456 < 14 ∧ dest.val / 16777216 ≠ 0 ∧
      dest.val / 16777216 ≠ 127 := by
  obtain ⟨address, member, same⟩ := localDest
  have valid := config.addrs4_ok address member
  have zero := valid.net_ne_zero
  have loopback := valid.net_ne_loopback
  have multicast := valid.net_below_multicast
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (limited | network | ⟨other, present, prefixFit, directedAddress⟩)
  · omega
  · omega
  · exact valid.not_directed other present prefixFit (by omega)

/-- The native Echo Reply uses the actual device MTU and live IPv4 next hop. -/
theorem native_v4_echo_routed {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (h : fictionet_proto_ip.ipv4.Header) (req : fictionet_proto_ip.icmp.Echo) (p : Slice U8)
    (w : List UInt8) (hw_eq : w = wire p.val)
    (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w)
    (allowed : SourceRouteAllowed4 ipChoices w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link)
    (hloc_d : IsLocal4 e4 h.destination)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (h8 : 8 ≤ (payload4 w).length) (hcv : ChecksumVerifies (payload4 w))
    (ht8 : byteAt (payload4 w) 0 = 8) (hc0 : byteAt (payload4 w) 1 = 0)
    (hmean_echo : icmp4Meaning (payload4 w) = some (.echo 0 req.identifier.bv req.sequence.bv ((payload4 w).drop 8)))
    (t : Nat) :
    ∃ h', NativeV4EchoRoutedPost (times := times) c e4 e6 r4 r6 g4 g6 s q w link t (v4.echo (StackEffect.Tx.ipMem R MB) s.host h req p) h' := by
  obtain ⟨_, _, viewAddrs, viewRoutes⟩ := hinv.reading
  have holds : (ipAdmissionView s.host).holds4 h.destination = true := by
    obtain ⟨e, inside, same_⟩ := hloc_d
    unfold IpAdmissionView.holds4
    rw [viewAddrs, List.any_eq_true]
    exact ⟨e, inside, decide_eq_true (UScalar.eq_of_val_eq same_)⟩
  have none_ : (ipAdmissionView s.host).takenFrom4 h.destination h.source = {} := by
    unfold IpAdmissionView.takenFrom4; rw [holds]; simp
  obtain ⟨h', run, limit, now, redirect, outcome⟩ := native_v4_echo_from hinv hns h req p w hw_eq hw hwh hclean
    allowed hp1 link (by unfold IpAdmissionView.sends4; rw [holds]; rfl)
    (by rw [none_, hostConfigTaking_none]; exact haddr) (native_local4_facts hinv.cfgOk h.destination hloc_d)
    hhl htl hsrc hdst d_m hdm hdm_pay h8 hcv ht8 hc0 hmean_echo t
  rw [none_] at outcome
  refine ⟨h', run, limit, now, redirect, outcome.imp_right fun ⟨act, owe, answer, inv⟩ =>
    ⟨act, owe, _, fun gw is_ => ⟨h.source.bv, ?_⟩, by rw [hostConfigTaking_none] at answer; exact answer, inv⟩⟩
  have found := selectRoute4_longest_prefix s.host.routes4.to_slice s.host.routes4_len h.source s.host.now
  have table : s.host.routes4.to_slice.val.take s.host.routes4_len.val = r4 := by
    rw [Array.val_to_slice]; exact hinv.routes4Take
  rw [table, is_] at found
  exact found

end NativeV4Echo

#print axioms native_v4_echo_routed

end StackGlue.Poll
