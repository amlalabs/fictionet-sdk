import IpLayer.Top.Error4.Send
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4

/-! Native IPv4 Time Exceeded source selection and frame construction over the
full `68..65535` device MTU range (`IpNativeEvolvedInv`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

section NativePrepareV4Send

variable {R MB : Usize}

private theorem step_bind4 {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (hx : x = ok a) (hf : f a = r) : (do let y ← x; f y) = r := by
  rw [hx, bind_ok, hf]

/-- `Host.next_hop4_for` gives the address of the router `Host.next_hop4_for_at` finds at the host's time. -/
theorem next_hop4_for_of_at {s : StackDriven.IpState R MB} {from_ to_ : U32} {tos : U8} {hop : Option U32}
    (run : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ tos s.host.now = ok hop) :
    Host.next_hop4_for (ipMem R MB) s.host from_ to_ tos =
      ok (hop.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) := by
  unfold Host.next_hop4_for; rw [run, bind_ok]
  cases hop with
  | none => rfl
  | some nh => simp only [Option.map_some, (addrOf_v4 nh).1, bind_ok]

/-- Live static-route specification of `v4.source_for_error4` on `IpNativeEvolvedInv`
across all `68..65535` MTUs, certifying that if the chosen source still has no
native next hop then every local IPv4 address has `ConfiguredHop4 ... none`. -/
theorem native_v4_source_for_error4_spec
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (dst src : U32) (hloc_d : IsLocal4 e4 dst) :
    ∃ from_, v4.source_for_error4 (ipMem R MB) s.host dst src = ok from_ ∧
      IsLocal4 e4 from_ ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
        ∀ e ∈ e4, ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8 none) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hopOpt, _, hnh_at⟩ := hinv.next_hop4_lookup dst src 0#u8 s.host.now
    (own_source4_of_held hinv.addr4 hloc_d)
  have hnh : Host.next_hop4_for (ipMem R MB) s.host dst src 0#u8 =
      ok (hopOpt.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) :=
    next_hop4_for_of_at hnh_at
  cases hopOpt with
  | some nh =>
    refine ⟨dst, by unfold v4.source_for_error4; exact step_bind4 hnh rfl, hloc_d, fun hnone => ?_⟩
    exfalso; rw [hnh_at, Result.ok.injEq] at hnone; cases hnone
  | none =>
    have hloop : ∀ (n : Nat) (k : Usize), s.host.v4_len.val - k.val ≤ n →
        ∃ from_,
          v4.source_for_error4_loop (ipMem R MB) s.host.config s.host.v4 s.host.v4_len s.host.v6 s.host.v6_len
            s.host.last4 s.host.last6 s.host.limit s.host.limit4 s.host.icmp
            s.host.payload_max s.host.routes4_len s.host.routes6_len s.host.now s.host.last4_until
            s.host.last6_until s.host.routes4 s.host.routes6 s.host.want_wake s.host.redirect4_src
            s.host.redirect4_dst s.host.redirect4_tos s.host.redirect4_set s.host.redirect4_gw
            s.host.groups4_len s.host.groups6_len s.host.groups4 s.host.groups6 s.host.pmtu6
            s.host.path_mtu_entries s.host.has_pmtu4 s.host.has_pmtu6
            s.host.ident4 s.host.ident4_wake s.host.link_mtu6 s.host.six s.host.acquiring4 s.host.pmtu4
            s.host.address_limits s.host.route_limits dst src s4 k = ok from_ ∧
          IsLocal4 e4 from_ ∧
          (Host.next_hop4_for_at (ipMem R MB) s.host from_ src 0#u8 s.host.now = ok none →
            ∀ e ∈ (s4.val.take s.host.v4_len.val).drop k.val,
              ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now e.address src 0#u8 none) := by
      intro n
      induction n with
      | zero =>
        intro k hk
        rw [v4.source_for_error4_loop]
        have hge : ¬ (k < s.host.v4_len) := by show ¬ (k.val < s.host.v4_len.val); omega
        have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
        exact ⟨dst, by simp only [hge, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
      | succ n ih =>
        intro k hk
        rw [v4.source_for_error4_loop]
        by_cases hlt : k < s.host.v4_len
        · have hklt_v : k.val < s.host.v4_len.val := by scalar_tac
          have hklt_s : k.val < s4.length := by omega
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (Slice.index_usize_spec s4 k hklt_s)
          have hdrop : (s4.val.take s.host.v4_len.val).drop k.val =
              c1 :: (s4.val.take s.host.v4_len.val).drop (k.val + 1) := by
            have hkl : k.val < (s4.val.take s.host.v4_len.val).length := by
              rw [List.length_take]; simp only [Slice.length] at hs4le; omega
            rw [List.drop_eq_getElem_cons hkl, List.getElem_take, hc1v]
          have hc1_mem : c1 ∈ e4 := by
            rw [← hs4eq]; exact List.mem_of_mem_drop (by rw [hdrop]; exact List.mem_cons_self)
          obtain ⟨hop1, hConf1, hnh1_at⟩ := hinv.next_hop4_lookup c1.address src 0#u8 s.host.now
            (own_source4_of_held hinv.addr4 ⟨c1, hc1_mem, rfl⟩)
          have hnh1 : Host.next_hop4_for (ipMem R MB) s.host c1.address src 0#u8 =
              ok (hop1.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) :=
            next_hop4_for_of_at hnh1_at
          cases hop1 with
          | some nh =>
            refine ⟨c1.address, ?_, ⟨c1, hc1_mem, rfl⟩, fun hnone => ?_⟩
            · simp only [hlt, ↓reduceIte]; exact step_bind4 hc1 (step_bind4 hnh1 rfl)
            · exfalso; rw [hnh1_at, Result.ok.injEq] at hnone; cases hnone
          | none =>
            obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
            obtain ⟨from_, hrec, hloc_f, hall_rest⟩ := ih k1 (by rw [hk1v]; scalar_tac)
            refine ⟨from_, ?_, hloc_f, fun hnone e he => ?_⟩
            · simp only [hlt, ↓reduceIte]; exact step_bind4 hc1 (step_bind4 hnh1 (step_bind4 hk1 hrec))
            · rw [hdrop, List.mem_cons] at he
              rcases he with rfl | htail
              · exact hConf1
              · exact hall_rest hnone e (by rw [hk1v]; simpa using htail)
        · have hge : s.host.v4_len.val ≤ k.val := by scalar_tac
          have hnil : (s4.val.take s.host.v4_len.val).drop k.val = [] := by
            rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hs4le; omega
          exact ⟨dst, by simp only [hlt, ↓reduceIte], hloc_d, fun _ e he => by rw [hnil] at he; cases he⟩
    obtain ⟨from_, hrun_l, hloc_f, hall⟩ := hloop s.host.v4_len.val 0#usize (by simp)
    refine ⟨from_, ?_, hloc_f, fun hnone e he => hall hnone e (by simpa [hs4eq] using he)⟩
    unfold v4.source_for_error4
    exact step_bind4 hnh (step_bind4 hs4 hrun_l)

/-- `v4.cut_to_fit` gives the part of an error's quote that is sent, and it fits the host's MTU. -/
theorem native_cut_to_fit {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {host : StackHost R MB} (cfgEq : host.config = c) (cfgOk : RoutedConfigOk c e4 e6 g4 g6)
    {quote : Slice U8} (short : 28 + quote.length ≤ 65535) :
    ∃ data, v4.cut_to_fit host.config.mtu quote = ok data ∧ IpLayerTop.QuoteSent c.mtu.val quote data ∧
      28 + data.length ≤ c.mtu.val := by
  rw [cfgEq]
  exact IpLayerTop.cut_to_fit_sent (by have := (nativeConfigOk_mtu4_ge_68 cfgOk).1; omega) short

/-- Postcondition of `v4.send` for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across all `68..65535` MTUs, for the part `data` of the quote `quote` that fits. -/
structure NativeV4SendPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (quote data : Slice U8)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) (.V4TimeExceeded 1#u8) data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  ident4_wake_eq : h'.ident4_wake = s.host.ident4_wake
  limit_eq : h'.limit = s.host.limit
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧
      (Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧
      ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 (some nh) ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val quote out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.timeExceeded 1 (wire quote.val)) out.payload)

/-- What `v4.send` leaves, from any source, when the host's next hop is `hop`. -/
structure NativeV4IcmpSendHopPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8) (meaning : Icmp4Message)
    (hop : Option U32)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) msg data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  ident4_wake_eq : h'.ident4_wake = s.host.ident4_wake
  limit_eq : h'.limit = s.host.limit
  limit4_eq : h'.limit4 = s.host.limit4
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧ (c.mtu.val < 28 + data.length ∨
      Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧ hop = some nh ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val whole out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes meaning out.payload ∧ out.header.ihl.toNat = 5 ∧
      out.header.totalLength.toNat = 28 + whole.length)

/-- Native IPv4 ICMP transmit path (`v4.send`) from any source, over `IpNativeEvolvedInv`
for Echo Reply, Destination Unreachable, and Time Exceeded. -/
theorem native_v4_icmp_send_hop
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8)
    (sent : IpLayerTop.QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire whole.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
            v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    {hop : Option U32}
    (hnh_at : Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok hop) :
    ∃ h' owe, NativeV4IcmpSendHopPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg whole data meaning hop h' owe := by
  obtain ⟨mtu_ge, mtu_le⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  obtain ⟨h', owe, sent⟩ := v4_send_hop hinv.memLaws hinv.cfgEq (by omega) mtu_le hinv.owed hinv.icmpSizeMtu
    hinv.icmpCountHalf from_ to_ msg sent meaning message hquote_ok hfit_u32 (next_hop4_for_of_at hnh_at)
  refine ⟨h', owe, {
    run := sent.run
    now_eq := by rw [sent.kept]
    want_wake_eq := by rw [sent.kept]
    ident4_wake_eq := by rw [sent.kept]
    limit_eq := by rw [sent.kept]
    limit4_eq := by rw [sent.kept]
    last6_eq := by rw [sent.kept]
    last6_until_eq := by rw [sent.kept]
    pmtu6_eq := by rw [sent.kept]
    has_pmtu6_eq := by rw [sent.kept]
    path_mtu_entries_eq := by rw [sent.kept]
    payload_max_eq := by rw [sent.kept]
    config_eq := by rw [sent.kept]
    redir_eq := by rw [sent.kept]; rfl
    icmp_count_eq := sent.count
    icmp_len_le := sent.len_le hinv.owed
    owe_size := fun f member => (sent.frame.2 f member).1.le
    inv := .of_routed (sent.routed_inv hinv.routed) (by rw [sent.kept]; exact hinv.six.held_assigned)
    outcome := sent.outcome.imp (.imp_right (.imp_right (.imp_left fun no : hop = none => no ▸ hnh_at))) ?_ }⟩
  rintro ⟨nh, f, out, one, next, frame⟩
  exact ⟨nh, f, out, one, next, frame.next_hop, frame.length_eq, frame.tos, frame.carries, frame.unfragmented,
    frame.tos_zero, frame.ttl_eq, frame.protocol_icmp, frame.src_eq, frame.dst_eq, frame.payload_encodes,
    frame.ihl_eq, frame.total_length_eq⟩

/-- Native IPv4 response send with the message and payload encoding carried
through to the queued frame. -/
structure NativeV4IcmpSendPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8) (meaning : Icmp4Message)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.send (ipMem R MB) s.host (from_, to_) msg data = ok h'
  now_eq : h'.now = s.host.now
  want_wake_eq : h'.want_wake = s.host.want_wake
  ident4_wake_eq : h'.ident4_wake = s.host.ident4_wake
  limit_eq : h'.limit = s.host.limit
  last6_eq : h'.last6 = s.host.last6
  last6_until_eq : h'.last6_until = s.host.last6_until
  pmtu6_eq : h'.pmtu6 = s.host.pmtu6
  has_pmtu6_eq : h'.has_pmtu6 = s.host.has_pmtu6
  path_mtu_entries_eq : h'.path_mtu_entries = s.host.path_mtu_entries
  payload_max_eq : h'.payload_max = s.host.payload_max
  config_eq : h'.config = s.host.config
  redir_eq : redirOf h' = redirOf s.host
  icmp_count_eq : h'.icmp.count = s.host.icmp.count
  icmp_len_le : h'.icmp.len.val ≤ s.host.icmp.len.val + 1
  owe_size : ∀ f ∈ owe, f.bytes.length ≤ 28 + data.length
  inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  outcome :
    (owe = [] ∧ (c.mtu.val < 28 + data.length ∨
      Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧
      ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 (some nh) ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      IpLayerTop.CarriesCut c.mtu.val whole out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes meaning out.payload ∧ out.header.ihl.toNat = 5 ∧
      out.header.totalLength.toNat = 28 + whole.length)

/-- The native IPv4 transmit path for Echo Reply, Destination Unreachable
and Time Exceeded uses the same MTU, first-hop and queue checks. -/
theorem native_v4_icmp_send_spec
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (whole data : Slice U8)
    (sent : IpLayerTop.QuoteSent c.mtu.val whole data) (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire whole.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire whole.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire whole.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire whole.val).length ≥ 20 ∧ v4Version (wire whole.val) = 4 ∧
            v4Ihl (wire whole.val) ≥ 5 ∧ (wire whole.val).length ≥ v4HeaderLen (wire whole.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4IcmpSendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg whole data meaning h' owe := by
  obtain ⟨hop, configured, routed⟩ := hinv.next_hop4_lookup from_ to_ 0#u8 s.host.now own
  obtain ⟨h', owe, post⟩ :=
    native_v4_icmp_send_hop hinv from_ to_ msg whole data sent meaning message hquote_ok hfit_u32 routed
  refine ⟨h', owe, { post with outcome := post.outcome.imp_right ?_ }⟩
  rintro ⟨nh, f, out, one, rfl, rest⟩
  exact ⟨nh, f, out, one, configured, rest⟩

/-- Native `v4.send` specification for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across the full `68..65535` device MTU range. -/
theorem native_v4_send_time_exceeded_spec
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (quote data : Slice U8) (sent : IpLayerTop.QuoteSent c.mtu.val quote data)
    (fits : 28 + data.length ≤ c.mtu.val)
    (hquote_ok : (wire quote.val).length ≥ 20 ∧ v4Version (wire quote.val) = 4 ∧
      v4Ihl (wire quote.val) ≥ 5 ∧ (wire quote.val).length ≥ v4HeaderLen (wire quote.val))
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4SendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ quote data h' owe := by
  have hmtu_hi := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).2
  obtain ⟨h', owe, result⟩ := native_v4_icmp_send_spec hinv from_ to_ (.V4TimeExceeded 1#u8) quote data sent
    (.timeExceeded 1 (wire quote.val)) ⟨rfl, rfl⟩ hquote_ok
    (by have : (65535 : Nat) ≤ Usize.max := by clear * -; scalar_tac
        omega) own
  cases result with
  | mk run nowEq wake identWake limit last6 last6Until pmtu6 hasPmtu6 pathEntries payloadMax
      cfg redir count len oweSize inv outcome =>
    refine ⟨h', owe, ⟨run, nowEq, wake, identWake, limit, last6, last6Until, pmtu6, hasPmtu6, pathEntries,
      payloadMax, cfg, redir, count, len, oweSize, inv, ?_⟩⟩
    rcases outcome with empty | ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
      whole, wireTos, ttl, protocol, source, dest, icmp, _, _⟩
    · exact Or.inl ⟨empty.1, empty.2.resolve_left (by omega)⟩
    · exact Or.inr ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
        whole, wireTos, ttl, protocol, source, dest, icmp⟩

end NativePrepareV4Send


#print axioms native_v4_source_for_error4_spec
#print axioms native_v4_icmp_send_spec
#print axioms native_v4_send_time_exceeded_spec

end StackGlue.Poll
