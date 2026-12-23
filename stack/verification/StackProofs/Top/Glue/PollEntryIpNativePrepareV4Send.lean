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
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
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

/-- Postcondition of `v4.send` for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across all `68..65535` MTUs. -/
structure NativeV4SendPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (data : Slice U8)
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
    (owe = [] ∧ (c.mtu.val < 28 + data.length ∨
      Host.next_hop4_for_at (ipMem R MB) s.host from_ to_ 0#u8 s.host.now = ok none ∨
      s.host.icmp.len.val = s.host.icmp.count.val)) ∨
    (∃ nh f out, owe = [f] ∧
      ConfiguredHop4 c e4 r4 (redirOf s.host) s.host.now from_ to_ 0#u8 (some nh) ∧
      f.nextHop = natBytes 4 nh.val ∧ f.bytes.length = 28 + data.length ∧ f.tos = 0 ∧
      Carries4 out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes (.timeExceeded 1 (wire data.val)) out.payload)

/-- Native IPv4 response send with the message and payload encoding carried
through to the queued frame. -/
structure NativeV4IcmpSendPost
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8) (meaning : Icmp4Message)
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
      Carries4 out f ∧ Ipv4Whole out ∧
      out.header.tos.toNat = 0 ∧ out.header.ttl.toNat = c.hop_limit.val ∧
      out.header.protocol.toNat = 1 ∧ out.header.src = from_.bv ∧ out.header.dst = to_.bv ∧
      Icmp4Encodes meaning out.payload ∧ out.header.ihl.toNat = 5 ∧
      out.header.totalLength.toNat = 28 + data.length)

/-- The native IPv4 transmit path for Echo Reply, Destination Unreachable
and Time Exceeded uses the same MTU, first-hop and queue checks. -/
theorem native_v4_icmp_send_spec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (meaning : Icmp4Message)
    (message : match msg with
      | .V4EchoReply e => meaning = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          meaning = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ meaning = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
            v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4IcmpSendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ msg data meaning h' owe := by
  obtain ⟨_, hmtu_hi⟩ := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
  have hcfg := hinv.cfgEq
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (show 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ by step as ⟨x, hx⟩; exact hx)
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  have hinv_nil : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s { q with owed := q.owed ++ [] } := by
    simpa [List.append_nil] using hinv
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, [], {
      run := by
        unfold v4.send; dsimp only
        refine step_bind4 hstep_len (step_bind4 hadd_len ?_)
        simp only [hgt_mtu, ↓reduceIte]
      now_eq := rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, limit_eq := rfl
      last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
      path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
      icmp_count_eq := rfl, icmp_len_le := by omega
      owe_size := fun _ h => (nomatch h), inv := hinv_nil
      outcome := Or.inl ⟨rfl, Or.inl hbig⟩ }⟩
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSizeMtu
    obtain ⟨hopOpt, hConf, hnh_at⟩ := hinv.next_hop4_lookup from_ to_ 0#u8 s.host.now own
    have hnh : Host.next_hop4_for (ipMem R MB) s.host from_ to_ 0#u8 =
        ok (hopOpt.map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) :=
      next_hop4_for_of_at hnh_at
    cases hopOpt with
    | none =>
      refine ⟨s.host, [], {
        run := by
          unfold v4.send; dsimp only
          refine step_bind4 hstep_len (step_bind4 hadd_len ?_)
          simp only [hgt_mtu, ↓reduceIte]
          exact step_bind4 hnh rfl
        now_eq := rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, limit_eq := rfl
        last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
        path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
        icmp_count_eq := rfl, icmp_len_le := by omega
        owe_size := fun _ h => (nomatch h), inv := hinv_nil
        outcome := Or.inl ⟨rfl, Or.inr (Or.inl hnh_at)⟩ }⟩
    | some nh =>
      by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
      · obtain ⟨back, hslot, hback_eq⟩ := slot_full (ipMem R MB) s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hfull
        let h' := { s.host with icmp := back none }
        have hh'_eq : h' = s.host := by simp [h', hback_eq]
        refine ⟨h', [], {
          run := by
            unfold v4.send; dsimp only
            refine step_bind4 hstep_len (step_bind4 hadd_len ?_)
            simp only [hgt_mtu, ↓reduceIte]
            exact step_bind4 hnh (step_bind4 hslot rfl)
          now_eq := by rw [hh'_eq], want_wake_eq := by rw [hh'_eq], ident4_wake_eq := by rw [hh'_eq]
          limit_eq := by rw [hh'_eq], last6_eq := by rw [hh'_eq], last6_until_eq := by rw [hh'_eq]
          pmtu6_eq := by rw [hh'_eq], has_pmtu6_eq := by rw [hh'_eq], path_mtu_entries_eq := by rw [hh'_eq]
          payload_max_eq := by rw [hh'_eq], config_eq := by rw [hh'_eq], redir_eq := by rw [hh'_eq]
          icmp_count_eq := by rw [hh'_eq], icmp_len_le := by rw [hh'_eq]; omega
          owe_size := fun _ h => by cases h
          inv := by rw [hh'_eq]; exact hinv_nil
          outcome := Or.inl ⟨rfl, Or.inr (Or.inr hfull)⟩ }⟩
      · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by have := hinv.owed.len_le; omega
        obtain ⟨place, back, hslotPost⟩ :=
          slot_push (ipMem R MB) hinv.memLaws s.host.icmp q.owed hinv.owed hinv.icmpCountHalf hlt_c
        have hslot := hslotPost.run; have hplen := hslotPost.slot_length; have hback_all := hslotPost.write_back
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [hlenU_val] using hfit_sz
        obtain ⟨out0, back0, hidx0, hwin_out0⟩ := slice_to_mut_ok place { «end» := lenU } (by dsimp only; scalar_tac)
        have hout0_len := hwin_out0.length_eq; have hback0 := hwin_out0.back_eq
        obtain ⟨s_d, back1, hidx1, hwin_s_d⟩ := slice_from_mut_ok out0 { start := 28#usize } (by dsimp only; scalar_tac)
        have hsd_len := hwin_s_d.length_eq; have hback1 := hwin_s_d.back_eq
        have hsd_eq_d : s_d.length = data.length := by
          have h28 : ({ start := 28#usize } : core.ops.range.RangeFrom Usize).start.val = 28 := rfl
          rw [hsd_len, h28, hout0_len, hlenU_val]; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, hlenU_val] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by simpa [Slice.length, hlenU_val] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨s2, back2, hidx2, hwin_s2⟩ := slice_from_mut_ok out1 { start := 20#usize } (by dsimp only; scalar_tac)
        have hs2_eq := hwin_s2.val_eq; have hs2_len := hwin_s2.length_eq; have hback2 := hwin_s2.back_eq
        have hs2_len_eq : s2.length = 8 + data.length := by
          have h20 : ({ start := 20#usize } : core.ops.range.RangeFrom Usize).start.val = 20 := rfl
          rw [hs2_len, h20, hout1_len]; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by rw [hs2_eq, List.drop_drop]; simpa using hout1_drop28
        obtain ⟨s3, hw_icmp⟩ := v4_icmp_write_ok msg s2 (by omega) (by
          cases msg with
          | V4EchoReply _ => trivial
          | V4DestinationUnreachable _ mtu =>
            cases mtu with
            | Unused => exact message.1
            | Mtu _ => exact message
          | V4TimeExceeded _ => exact message.1
          | _ => exact message)
        obtain ⟨_, _, _, hwr_i⟩ := IcmpWrite.written _ s2 hw_icmp
        have hlen3_s2 : s3.length = s2.length := hwr_i.length_eq
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨ok_s, s6, hseal, hsealed⟩ := IcmpChecksum.sealed4 s3
        have hwf_msg : match ({ checksum := 0#u16, message := msg } : fictionet_proto_ip.icmp.Header).message with
            | .V4DestinationUnreachable _ _ | .V4Redirect _ _ | .V4TimeExceeded _ =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q
            | .V4ParameterProblem c p =>
                let q := (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8
                (q.length ≥ 20 ∧ v4Version q = 4 ∧ v4Ihl q ≥ 5 ∧ q.length ≥ v4HeaderLen q) ∨
                (c.val = 0 ∧ p.val = 0 ∧ V4BadIhlReportable q)
            | .V4TimestampRequest _ | .V4TimestampReply _ => s2.length = 20
            | .V4InformationRequest _ | .V4InformationReply _ => s2.length = 8
            | _ => True := by
          have hq_eq : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg <;> simp only [hq_eq] at message hquote_ok ⊢
          all_goals trivial
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (8#usize, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (8#usize, ok_s), s6) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨_, hlen6, _, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨s5, back3, hidx3, hwin_s5⟩ := slice_from_mut_ok out2 { start := 20#usize } (by dsimp only; scalar_tac)
        have hs5_eq := hwin_s5.val_eq; have hback3 := hwin_s5.back_eq
        have hs5_is_s3 : s5 = s3 := by
          apply Slice.ext
          have h20 : ({ start := 20#usize } : core.ops.range.RangeFrom Usize).start.val = 20 := rfl
          rw [hs5_eq, h20, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hback2]]
          have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
          have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        rw [← hs5_is_s3] at hseal
        let out3 := back3 s6
        have hout3_len : out3.length = 28 + data.length := by
          have : out3.val.length = out2.val.length := by simp [out3, hback3, List.length_setSlice!]
          simpa [Slice.length, hout2_len] using this
        have hout3_drop20 : out3.val.drop 20 = s6.val := by
          rw [show out3.val = out2.val.setSlice! 20 s6.val by simp [out3, hback3]]
          have h1 : s6.val.length = 8 + data.length := by simpa [Slice.length] using hlen6.trans hs2_len_eq
          have h2 : out2.val.length = 28 + data.length := by simpa [Slice.length] using hout2_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨out4, dg, hw4, hwr4⟩ := Ipv4Write.header_written out3 og4 (by omega) (by omega)
        have hpay_eq : dg.payload = wire s6.val := by
          rw [hwr4.payload_eq, ← wire_eq, ← wire_drop, hout3_drop20]
        have hx_eq : Icmp4Encodes meaning dg.payload := by
          rw [hpay_eq]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp)
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp)
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply e =>
            simp only at message; subst message
            simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable code mtu =>
            cases mtu with
            | Unused =>
              obtain ⟨_, hxe⟩ := message; subst hxe
              simpa [wire, hd8, hbv8] using henc_i
            | Mtu _ => simp at message
          | V4TimeExceeded code =>
            obtain ⟨_, hxe⟩ := message; subst hxe
            simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at message
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hwr4.length_eq.trans hout3_len
          unfold List.setSlice!
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hlen_le_pl]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, hplace1_take]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hwr4.length_eq.trans hout3_len
        have hlen_new : icmp'.len.val = s.host.icmp.len.val + 1 := by
          have h1 := howes'.frames_len; have h2 := hinv.owed.frames_len; simp at h1; omega
        have hinv' : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6
            { s with host := { s.host with icmp := icmp' } } { q with owed := q.owed ++ [f] } := {
          hinv with
          pmax := hinv.pmax.frame rfl rfl rfl
          routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
          owed := howes'
          icmpCountHalf := by show icmp'.count.val + icmp'.count.val ≤ Usize.max; rw [hcnt_eq']; exact hinv.icmpCountHalf
          icmpSizeMtu := by show c.mtu.val ≤ icmp'.size.val; rw [hsz_eq']; exact hinv.icmpSizeMtu
          icmpSizeMax := by show icmp'.size.val ≤ 65535; rw [hsz_eq']; exact hinv.icmpSizeMax
          owedWire := fun g hg => by
            rcases List.mem_append.mp hg with hg | hg
            · exact hinv.owedWire g hg
            · simp only [List.mem_singleton] at hg; subst hg; exact ⟨by omega, rfl⟩
          ringFrozen := by show q.ring = icmp'.count.val; rw [hcnt_eq']; exact hinv.ringFrozen }
        refine ⟨{ s.host with icmp := icmp' }, [f], {
          run := ?_
          now_eq := rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, limit_eq := rfl
          last6_eq := rfl, last6_until_eq := rfl, pmtu6_eq := rfl, has_pmtu6_eq := rfl
          path_mtu_entries_eq := rfl, payload_max_eq := rfl, config_eq := rfl, redir_eq := rfl
          icmp_count_eq := hcnt_eq'
          icmp_len_le := by show icmp'.len.val ≤ s.host.icmp.len.val + 1; omega
          owe_size := fun g hg => by simp only [List.mem_singleton] at hg; subst hg; omega
          inv := hinv'
          outcome := Or.inr ⟨nh, f, dg, rfl, hConf, rfl, hf_len, rfl,
            ⟨hwr4.encodes, hwr4.tos_eq.symm⟩, ⟨hwr4.offset_zero, hwr4.mf_clear⟩,
            hwr4.tos_eq, hwr4.ttl_eq, hwr4.protocol_eq,
            BitVec.eq_of_toNat_eq hwr4.src_eq, BitVec.eq_of_toNat_eq hwr4.dst_eq, hx_eq,
            hwr4.ihl_eq, hwr4.total_length_eq.trans hout3_len⟩ }⟩
        unfold v4.send; dsimp only
        refine step_bind4 hstep_len ?_
        refine step_bind4 hadd_len ?_
        refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
        refine step_bind4 hnh ?_
        refine step_bind4 hslot ?_
        refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
        refine step_bind4 hidx0 ?_
        refine step_bind4 hidx1 ?_
        refine step_bind4 hcopy ?_
        refine step_bind4 (by rw [hhdr4]; exact hidx2) ?_
        refine step_bind4 hw_icmp ?_
        refine step_bind4 (a := (true, s3)) (by
          change (do let b1 ← (match (8#usize).val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
          exact bind_ok true _) ?_
        refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
        refine step_bind4 (by rw [hhdr4]; exact hidx3) ?_
        refine step_bind4 hseal ?_
        refine step_bind4 (by rw [hcfg]; unfold v4.ICMP; exact hw4) ?_
        refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
        exact step_bind4 hpush rfl

/-- Native `v4.send` specification for ICMPv4 Time Exceeded (code 1) on
`IpNativeEvolvedInv` across the full `68..65535` device MTU range. -/
theorem native_v4_send_time_exceeded_spec
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (from_ to_ : U32) (data : Slice U8)
    (hquote_ok : (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
      v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val))
    (hfit_u32 : 28 + data.length ≤ Usize.max)
    (own : OwnSource4 (ipMem R MB) s.host from_) :
    ∃ h' owe, NativeV4SendPost c e4 e6 r4 r6 g4 g6 s q from_ to_ data h' owe := by
  obtain ⟨h', owe, result⟩ := native_v4_icmp_send_spec hinv from_ to_ (.V4TimeExceeded 1#u8) data
    (.timeExceeded 1 (wire data.val)) ⟨rfl, rfl⟩ hquote_ok hfit_u32 own
  cases result with
  | mk run nowEq wake identWake limit last6 last6Until pmtu6 hasPmtu6 pathEntries payloadMax
      cfg redir count len oweSize inv outcome =>
    refine ⟨h', owe, ⟨run, nowEq, wake, identWake, limit, last6, last6Until, pmtu6, hasPmtu6, pathEntries,
      payloadMax, cfg, redir, count, len, oweSize, inv, ?_⟩⟩
    rcases outcome with empty | ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
      whole, wireTos, ttl, protocol, source, dest, icmp, _, _⟩
    · exact Or.inl empty
    · exact Or.inr ⟨nh, f, out, frames, hop, nextHop, length, tos, carries,
        whole, wireTos, ttl, protocol, source, dest, icmp⟩

end NativePrepareV4Send


#print axioms native_v4_source_for_error4_spec
#print axioms native_v4_icmp_send_spec
#print axioms native_v4_send_time_exceeded_spec

end StackGlue.Poll
