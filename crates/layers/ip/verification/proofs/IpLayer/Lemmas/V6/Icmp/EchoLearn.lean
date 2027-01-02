import IpLayer.Lemmas.V6.Icmp.Reported
import IpLayer.Lemmas.V6.Learn6
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Top.Routed.Inv

/-! # Applying a Packet Too Big to the path of an Echo Reply -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

open IpLayerV6 IpLayerPathReport IpLayerSend

/-- An answer can allocate fragment identifiers and change the IPv6 cache. -/
abbrev IpLayerV6.AnswerCore6 {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  HostSameCore mem { h with ident6 := out.ident6, pmtu6 := out.pmtu6, has_pmtu6 := out.has_pmtu6 } out

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

theorem _root_.IpLayerPathReport.Learned6.core
    {h out : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {paths : HostPaths}
    (learned : Learned6 mem h q out paths) : AnswerCore6 mem h out := by
  rw [learned.1]
  exact hostSameCore_refl _

theorem RoutedInv.unchanged6 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) :
    Learned6 mem s.host q s.host q.paths :=
  ⟨rfl, rfl, by rw [inv.cfgEq]; exact inv.paths.learned, by rw [inv.cfgEq]; exact inv.pmtu⟩

/-- Taking a packet by a route may widen the acceptance rule. It does not
widen the set of held addresses used to check the quote. -/
theorem RoutedInv.reports (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {now : U64} (clock : now = s.host.now) (aged : q.aged = now.val)
    {cfg : HostConfig} (disc : (q.cfg6 cfg).discover6 = true)
    (path : (q.cfg6 cfg).pmtuPath6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).pmtuPath6)
    (link : (q.cfg6 cfg).mtu6 = (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6)
    {h : fictionet_proto_ip.ipv6.Packet} {at_ : Usize} {p : Slice U8}
    (inside : h.end.val ≤ p.length) (limit : h.end.val = limit6 (wire p.val)) :
    Reports mem s.host cfg q now h at_ p (Learned6 mem s.host q) := by
  subst now
  unfold Reports
  intro m mtu large read
  have own := own6_held inv.addr6 inv.six.held
  have run := echo_path_read own s.host.now h at_ p mtu inside limit (packet_too_big_type read).2
  dsimp only at run
  by_cases local_ : localEchoReplyQuote6 (held6 q) (m.drop 8) = true
  · rw [ite_eq_left local_] at run
    obtain ⟨dst, dest, run⟩ := run
    rw [ite_eq_left (reply_protocol local_)]
    have expiry := inv.expiry6Min
    have floor := inv.pmax.mtu6_floor
    have size := inv.cfgOk.mtu_ge
    obtain ⟨out, paths, ran, learned, effect⟩ :=
      learn6 (h := s.host) (q := q) (q.cfg6 cfg) inv.memLaws aged (by rw [inv.cfgEq]; exact inv.pmtu)
        (by rw [inv.cfgEq]; exact inv.cfgOk.mtu_le) (by rw [inv.cfgEq]; omega) disc
        (path.trans (cfg6_pmtuPath6 c e4 e6 g4 g6 q)) (by rw [link, inv.cfgEq]; exact floor)
        (by rw [link, inv.cfgEq]; exact inv.pmax.mtu6_le) (by rw [link]; split at size <;> omega)
        (link.trans inv.pmax.mtu6_eq) (Whole.key6 (m.drop 8)) dst rfl dest mtu large
    refine ⟨out, paths, run.trans ran, learned, ?_⟩
    simpa only [echoReplyTooBigPaths6, local_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu),
      ipv6MinMtu, large, true_and] using effect
  · rw [ite_eq_right local_] at run
    split
    · refine ⟨_, _, run, inv.unchanged6, ?_⟩
      simp [echoReplyTooBigPaths6, local_]
    · exact run

end IpLayerTop
