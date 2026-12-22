import Library
import Table
import IpLayer.Effect.Configured
import IpLayer.Lemmas.Build.Loopback
import NetProofs.Lemmas.Configured.InitialFields
import NetProofs.Lemmas.Configured.LinkInitialFields
import NetProofs.Lemmas.Configured.StackNew
import NetProofs.Lemmas.InstallRoutes
import StackProofs.Lemmas.StackMemory
import StackProofs.Lemmas.IpLimits
import StackProofs.Effect.Stack.New
import FictionetStack.Groups.Stack_configure_loop0
import StackProofs.Effect.Stack.ConfigureLoops
import StackProofs.Effect.Stack.FreshIp
import StackProofs.Effect.Stack.SyncLinkDue

/-! # Configured stack constructor readback -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open TableProofs (ok_of_spec)

set_option autoImplicit false

namespace NetTopCore

private abbrev bind_eq_ok_elim := @Library.bind_ok_inv

abbrev IpMem (R MB : Usize) := StackEffect.stackMem R MB

abbrev ArrayIp (R MB : Usize) := StackEffect.StackIp R MB

abbrev ArrayIpArenas (R MB : Usize) := StackEffect.StackIpArenas R MB

/-- Empty slice helper for `Ip.build` initial address and multicast group lists. -/
def emptySlice (α : Type) : Slice α :=
  Slice.from [] (by simp)

/-- Configured zeroed IP arenas. -/
abbrev stackIpArenas (R MB : Usize) := StackEffect.stackIpArenas R MB

theorem set_ipv4_broadcasts_noop_on_fresh (link : ArrayLink)
    (hblen : link.broadcasts_len = 0#usize)
    (hnb : link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR)
    (hnbu : link.neighbours_used = 0#usize)
    (harp : link.arp_due = core.num.U64.MAX)
    (broadcasts : Slice U32) (hempty : broadcasts.val = []) :
    fictionet_layer_link.Link.set_ipv4_broadcasts LinkMem link broadcasts =
      ok link := by
  have hno_nb : fictionet_layer_link.NO_NEIGHBOUR.address = 0#u32 ∧
      fictionet_layer_link.NO_NEIGHBOUR.kept = .Empty ∧
      fictionet_layer_link.NO_NEIGHBOUR.want = .No := by
    unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl, rfl⟩
  have hlen_nb : ∀ (l : ArrayLink),
      fictionet_layer_link.Link.neighbours_len LinkMem l = ok 8#usize := by
    intro l
    unfold fictionet_layer_link.Link.neighbours_len
    change (do let s ← ok l.neighbours.to_slice; ok (Slice.len s)) = ok 8#usize
    simp only [Std.bind_ok, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, Std.Array.val_to_slice, l.neighbours.property]
  have hloop0 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop0
      link.broadcasts_capacity broadcasts link.ipv4_broadcasts.to_slice 0#usize =
      ok (link.ipv4_broadcasts.to_slice, 0#usize) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop0]
    have hlen0 : Slice.len broadcasts = 0#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, hempty]
    rw [hlen0]
    simp
  have hback_id : LinkLayerState.arrayMutBack link.ipv4_broadcasts link.ipv4_broadcasts.to_slice =
      link.ipv4_broadcasts := by
    apply Std.Array.ext
    simp [Std.Array.val_to_slice, link.ipv4_broadcasts.property]
  have hloop1 : fictionet_layer_link.Link.set_ipv4_broadcasts_loop1 LinkMem
      link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
      link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
      link.neighbour_hint link.keep_ms link.unreachable_ms link.resolution_serial link.nd link.owed link.owed_start
      link.owed_len link.owed_up link.owed_up_start link.owed_up_len link.upward_notices
      link.now link.due link.arp_due link.deferred link.last_deferral link.prior_deferral 0#usize =
      ok (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
          link.ipv4_broadcasts, link.broadcasts_capacity, 0#usize, link.neighbours, 0#usize,
          link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd, link.owed,
          link.owed_start, link.owed_len, link.owed_up, link.owed_up_start, link.owed_up_len,
          link.upward_notices, link.now, link.due, link.arp_due, link.deferred, link.last_deferral,
          link.prior_deferral) := by
    rw [fictionet_layer_link.Link.set_ipv4_broadcasts_loop1]
    simp
  have htrim : ∀ (l : ArrayLink), l.neighbours_used = 0#usize →
      fictionet_layer_link.Link.trim_neighbours LinkMem l = ok l := by
    intro l hu0
    unfold fictionet_layer_link.Link.trim_neighbours
    change (do let s ← ok l.neighbours.to_slice; let i ← fictionet_layer_link.Link.trim_neighbours_loop l.neighbours_used s; ok { l with neighbours_used := i }) = ok l
    simp only [Std.bind_ok, hu0]
    rw [fictionet_layer_link.Link.trim_neighbours_loop]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, Result.ok.injEq]
    cases l
    simp_all
  have hloop_arp : ∀ (rem : Nat) (idx : Usize), idx.val + rem = 8 →
      fictionet_layer_link.Link.next_arp_loop LinkMem
        link.medium link.receive_limit link.device_mtu link.address link.addresses link.addresses_len
        link.ipv4_broadcasts link.broadcasts_capacity 0#usize link.neighbours 0#usize
        link.neighbour_hint link.keep_ms link.unreachable_ms link.resolution_serial link.nd link.owed link.owed_start
        link.owed_len link.owed_up link.owed_up_start link.owed_up_len link.upward_notices
        link.now link.due link.arp_due link.deferred link.last_deferral link.prior_deferral 8#usize
        core.num.U64.MAX idx = ok core.num.U64.MAX := by
    intro rem
    induction rem with
    | zero =>
      intro idx hsum
      have hnot : ¬ (idx < 8#usize) := by intro hlt; have : idx.val < 8 := hlt; omega
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp [hnot]
    | succ rem ih =>
      intro idx hsum
      have hlt8 : idx.val < 8 := by omega
      have hlt_u : idx < 8#usize := hlt8
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec
        (Slice.index_usize_spec link.neighbours.to_slice idx
          (by simp [Slice.length, Std.Array.val_to_slice, link.neighbours.property]; exact hlt8))
      have hn1v' : n1 = link.neighbours.val[idx.val]'(by rw [link.neighbours.property]; exact hlt8) := by
        simpa [Std.Array.val_to_slice] using hn1v
      have hn1_eq : n1 = fictionet_layer_link.NO_NEIGHBOUR := by
        have hget : link.neighbours.val[idx.val]? = some n1 := by
          rw [List.getElem?_eq_getElem (by rw [link.neighbours.property]; exact hlt8), hn1v']
        rw [hnb, List.getElem?_replicate] at hget
        simp only [hlt8, ↓reduceIte, Option.some.injEq] at hget
        exact hget.symm
      obtain ⟨idx1, hidx1, hidx1v⟩ := ok_of_spec
        (Usize.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have hidx1_eq : idx1.val = idx.val + 1 := by
        have h1 : (1#usize : Usize).val = 1 := rfl; omega
      have href_nb : Std.Array.Insts.CoreConvertAsRefSlice.as_ref link.neighbours =
          ok link.neighbours.to_slice := rfl
      rw [fictionet_layer_link.Link.next_arp_loop]
      simp only [hlt_u, ↓reduceIte]
      rw [href_nb, Std.bind_ok, hn1, Std.bind_ok, hn1_eq, hno_nb.2.1, hno_nb.2.2]
      simp only [Std.bind_ok, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hidx1]
      exact ih idx1 (by omega)
  unfold fictionet_layer_link.Link.set_ipv4_broadcasts fictionet_layer_link.Link.next_arp
  have hmut : LinkMem.coreconvertAsMutSelf_AddressesSliceU32Inst.as_mut link.ipv4_broadcasts =
      ok (link.ipv4_broadcasts.to_slice, LinkLayerState.arrayMutBack link.ipv4_broadcasts) := rfl
  rw [hmut, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [hloop0, Std.bind_ok]
  simp only [Std.uncurry_apply_pair, hback_id, hnbu]
  rw [hloop1, Std.bind_ok]
  simp only [Std.uncurry_apply_pair]
  rw [htrim _ rfl, Std.bind_ok, hlen_nb, Std.bind_ok, hloop_arp 8 0#usize rfl]
  cases link
  simp_all

abbrev ArrayIpHost (R MB : Usize) :=
  fictionet_layer_ip.Host (IpArena R MB)
    (Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (Std.Array fictionet_layer_ip.Cidr6 4#usize)
    (Std.Array fictionet_layer_ip.routes.Route4 8#usize)
    (Std.Array fictionet_layer_ip.routes.Route6 8#usize)
    (Std.Array fictionet_layer_ip.reasm.Slot 4#usize)
    (Std.Array U8 R)
    (Std.Array fictionet_layer_ip.icmp.Message 4#usize)
    (Std.Array U8 MB) (Std.Array fictionet_layer_ip.PathMtu4 61#usize) (Std.Array fictionet_layer_ip.Pmtu6 61#usize)

theorem config_gw6_zero_id (c : fictionet_layer_ip.Config) (h : c.gateway6 = 0#u128) :
    { c with gateway6 := 0#u128 } = c := by
  cases c; dsimp only at h; subst h; rfl

theorem host_v4_zero_id {R MB : Usize} (h : ArrayIpHost R MB) (hv4 : h.v4_len = 0#usize) :
    { h with v4_len := 0#usize } = h := by
  cases h; dsimp only at hv4; subst hv4; rfl

theorem host_v6_zero_id {R MB : Usize} (h : ArrayIpHost R MB) (hv6 : h.v6_len = 0#usize) :
    { h with v6_len := 0#usize } = h := by
  cases h; dsimp only at hv6; subst hv6; rfl

theorem host_gw6_zero_id {R MB : Usize} (h : ArrayIpHost R MB)
    (hgw6 : h.config.gateway6 = 0#u128)
    (hl6 : h.last6 = (0#u128, 0#u128, none))
    (hl6u : h.last6_until = core.num.U64.MAX) :
    { h with
      config := { h.config with gateway6 := 0#u128 },
      last6 := (0#u128, 0#u128, none),
      last6_until := core.num.U64.MAX } = h := by
  cases h
  dsimp only at hgw6 hl6 hl6u ⊢
  rw [config_gw6_zero_id _ hgw6, hl6, hl6u]

private theorem ip_new_initial_six {R MB : Usize} {limits : fictionet_layer_ip.memory.Limits}
    (mtu : Usize) (ip : ArrayIp R MB)
    (hnew : fictionet_layer_ip.Ip.new (IpMem R MB) (stackIpConfig mtu false) limits (stackIpArenas R MB) =
      ok (some ip)) :
    ip.host.six.len = 0#usize ∧
    ip.host.six.gateway = 0#u128 ∧
    ip.host.six.router = 0#u128 ∧
    ip.host.six.changes = 0#u64 := by
  cases (IpEffect.ip_new_effect (IpMem R MB) _ _ _ _).mp hnew with
  | created _ _ _ _ hostNew _ hostEq _ =>
    obtain ⟨_, host⟩ := (IpEffect.host_new_effect (IpMem R MB) _ _ _ _ _ _ _ _).mp hostNew
    rw [hostEq, host.outEq]
    simp [IpEffect.hostNewState, fictionet_layer_ip.NO_CONFIGURED6, stackIpConfig]

private theorem host_hold6_empty {R MB : Usize} (h : ArrayIpHost R MB) (dep : Bool)
    (hlen : h.six.len = 0#usize) :
    fictionet_layer_ip.Host.hold6 (IpMem R MB) h dep = ok h := by
  unfold fictionet_layer_ip.Host.hold6
  rw [fictionet_layer_ip.Host.hold6_loop]
  have hlt : ¬ (0#usize < h.six.len) := by rw [hlen]; exact lt_irrefl _
  simp only [hlt, ↓reduceIte, Std.bind_ok]
  rfl

private theorem ip_configure6_empty_on_fresh {R MB : Usize} (ip : ArrayIp R MB)
    (hv6 : ip.host.v6_len = 0#usize)
    (hicmp : ip.host.icmp.len = 0#usize)
    (hcfg_gw6 : ip.host.config.gateway6 = 0#u128)
    (hl6 : ip.host.last6 = (0#u128, 0#u128, none))
    (hl6u : ip.host.last6_until = core.num.U64.MAX)
    (hslen : ip.host.six.len = 0#usize)
    (hsgw : ip.host.six.gateway = 0#u128)
    (hsrt : ip.host.six.router = 0#u128)
    (hsch : ip.host.six.changes = 0#u64) :
    fictionet_layer_ip.Ip.configure6 (IpMem R MB) ip 0#u64
        (emptySlice fictionet_layer_ip.Cidr6) 0#u128 =
      ok { ip with host := { ip.host with six := { ip.host.six with changes := 1#u64 } } } := by
  unfold fictionet_layer_ip.Ip.configure6
  have hcfg6_eq : fictionet_layer_ip.CONFIGURED6 = ok 8#usize := by
    unfold fictionet_layer_ip.CONFIGURED6 fictionet_layer_ip.ADDRESSES
    obtain ⟨v, hv, hvv⟩ := ok_of_spec
      (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [hv, Result.ok.injEq]
    exact UScalar.eq_of_val_eq (by simpa using hvv)
  have hloop : fictionet_layer_ip.Ip.configure6_loop (emptySlice fictionet_layer_ip.Cidr6)
      ip.host.six ip.host.six 0#usize = ok (ip.host.six, 0#usize) := by
    rw [fictionet_layer_ip.Ip.configure6_loop]
    have hlen0 : Slice.len (emptySlice fictionet_layer_ip.Cidr6) = 0#usize :=
      UScalar.eq_of_val_eq (by simp [emptySlice, Slice.len])
    rw [hlen0, hcfg6_eq]
    simp
  rw [hloop, Std.bind_ok]
  change fictionet_layer_ip.Ip.apply6 (IpMem R MB)
    { ip with host := { ip.host with six := { ip.host.six with len := 0#usize, gateway := 0#u128 } } }
    0#u64 = _
  have hsix_id : ({ ip.host.six with len := 0#usize, gateway := 0#u128 } :
      fictionet_layer_ip.Configured6) = ip.host.six := by
    cases h6 : ip.host.six
    simp only [h6] at hslen hsgw
    subst hslen; subst hsgw; rfl
  have hip_id : ({ ip with host := { ip.host with six := { ip.host.six with len := 0#usize, gateway := 0#u128 } } } :
      ArrayIp R MB) = ip := by
    rw [hsix_id]
  rw [hip_id]
  unfold fictionet_layer_ip.Ip.apply6
  rw [host_v6_zero_id ip.host hv6, host_hold6_empty ip.host false hslen, Std.bind_ok,
    host_hold6_empty ip.host true hslen, Std.bind_ok]
  simp only [hsgw, hsrt, hicmp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
  have hadd : core.num.U64.wrapping_add ip.host.six.changes 1#u64 = 1#u64 := by
    rw [hsch]; decide
  simp only [lift, hadd, Std.bind_ok, Result.ok.injEq]
  cases ip with
  | mk hst rsm =>
    cases hst
    dsimp only at hcfg_gw6 hl6 hl6u ⊢
    rw [config_gw6_zero_id _ hcfg_gw6, hl6, hl6u]

private theorem stack_copied_preserves {R MB : Usize} (s self1 : Stack R MB)
    (hc : Stack.copied s = ok self1) :
    self1.link = s.link ∧ self1.ip = s.ip ∧ self1.last_now = s.last_now := by
  unfold Stack.copied at hc
  iterate 8 obtain ⟨_, _, hc⟩ := bind_eq_ok_elim hc
  have hself1_eq := Library.ok_inj hc
  rw [← hself1_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Read the actual configured limits and initialization results from a successful
stack constructor: `Stack.new` runs `Ip.configured` and then `Ip.configure6` on
empty IPv6 input, incrementing `six.changes` to `1`. -/
theorem stack_new_readback_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium)
    (address : Std.Array U8 6#usize)
    (mtu : Usize)
    (sources : fictionet_layer_link.Sources)
    (st : Stack R MB)
    (start : Stack.new R MB medium address mtu sources 0#u64 = ok (some st)) :
    (∃ larenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok larenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        larenas medium address sources (UScalar.cast .U32 mtu) = ok (some st.link)) ∧
    st.last_now = 0#u64 ∧
    ∃ ip ip_cfg limits, StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu ∧
      fictionet_layer_ip.Ip.new (IpMem R MB) (stackIpConfig mtu false) limits (stackIpArenas R MB) =
        ok (some ip) ∧
      fictionet_layer_ip.Ip.configured (IpMem R MB) ip = ok ip_cfg ∧
      fictionet_layer_ip.Ip.configure6 (IpMem R MB) ip_cfg 0#u64
        (emptySlice fictionet_layer_ip.Cidr6) 0#u128 = ok st.ip ∧
      st.ip = { ip_cfg with host := { ip_cfg.host with six := { ip_cfg.host.six with changes := 1#u64 } } } ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true := by
  rw [StackEffect.new_eq] at start
  obtain ⟨maxMtu, _, start⟩ := bind_eq_ok_elim start
  obtain ⟨maxUsize, _, start⟩ := bind_eq_ok_elim start
  split at start
  · simp at start
  · obtain ⟨mtu32, hmtu32, start⟩ := bind_eq_ok_elim start
    simp only [lift, Result.ok.injEq] at hmtu32
    subst hmtu32
    obtain ⟨o_link, hll, start⟩ := bind_eq_ok_elim start
    cases o_link with
    | none => simp at start
    | some link =>
      simp only at start
      obtain ⟨o_ip, hipl, start⟩ := bind_eq_ok_elim start
      cases o_ip with
      | none => simp at start
      | some ip =>
        simp only at start
        unfold link_layer at hll
        obtain ⟨larenas, hlarenas, hlink_new⟩ := bind_eq_ok_elim hll
        obtain ⟨hl_alen, hl_bcast, hl_nb, hl_nbu, hl_own, hl_rt, hl_up, hl_now, hl_arp⟩ :=
          link_new_initial_fields larenas medium address sources (UScalar.cast .U32 mtu) link hlink_new
        obtain ⟨validatedLimits, validatedComputed, limitsValid⟩ :=
          StackDifftest.configuredIpLimits_valid_of_ip_layer hipl
        obtain ⟨limits, config, computed, fits, messageFits, configRead, hipl⟩ :=
          StackDifftest.configuredIpLimits_of_ip_layer hipl
        have sameLimits : validatedLimits = limits :=
          Library.ok_inj (validatedComputed.symm.trans computed)
        subst validatedLimits
        have configEq : config = stackIpConfig mtu false :=
          Library.ok_inj (configRead.symm.trans (show fictionet_layer_ip.Config.new mtu =
            ok (stackIpConfig mtu false) from rfl))
        subst config
        obtain ⟨hip_v4, hip_v6, hip_cfg, hip_icmp, hip_r4, hip_r6, hip_l4, hip_l4u, hip_l6, hip_l6u⟩ :=
          ip_new_initial_fields mtu ip hipl
        obtain ⟨hip_slen, hip_sgw, hip_srt, hip_sch⟩ := ip_new_initial_six mtu ip hipl
        have hadv : fictionet_layer_link.Link.advance LinkMem link 0#u64 = ok link := by
          unfold fictionet_layer_link.Link.advance
          rw [Machines.call_time_eq, Machines.callNow_of_lt (by simp [U64.max_eq])]
          simp [hl_now]
        rw [hadv] at start
        simp only [Std.bind_ok] at start
        obtain ⟨⟨accepted, stack_out⟩, hconf, start⟩ := bind_eq_ok_elim start
        change ok (some stack_out) = ok (some st) at start
        simp only [Result.ok.injEq, Option.some.injEq] at start
        subst start
        rw [fictionet_stack.Stack.configure] at hconf
        have himax_eq : fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT = ok 8#usize := by
          unfold fictionet_layer_ip.given.IFACE_MAX_ADDR_COUNT fictionet_layer_ip.ADDRESSES
          obtain ⟨v, hv, hvv⟩ := ok_of_spec
            (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
          rw [hv, Result.ok.injEq]
          exact UScalar.eq_of_val_eq (by simpa using hvv)
        have hcount0 : address_count 0#usize = ok 0#usize := by
          unfold address_count
          rw [himax_eq, Std.bind_ok]
          have h8 : (0#usize < 8#usize) = true := by decide
          simp only [h8, ↓reduceIte]
        have hidx_empty : ∀ {α : Type} (a : Std.Array α 8#usize),
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
              ok (emptySlice α) := by
          intro α a
          have hidx : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := 0#usize } =
              core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize } a.to_slice := rfl
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              a.to_slice (by simp [Slice.length, Std.Array.val_to_slice]))
          rw [hidx, hs0]
          congr 1
          apply Aeneas.Std.Slice.ext
          rw [hs0v.1]
          simp [emptySlice, List.slice]
        have hvalid_empty : fictionet_layer_ip.Ip.addrs_valid (IpMem R MB)
            (emptySlice fictionet_layer_ip.Cidr4) (emptySlice fictionet_layer_ip.Cidr6) = ok true := by
          unfold fictionet_layer_ip.Ip.addrs_valid
          have hl0 : fictionet_layer_ip.Ip.addrs_valid_loop0 (emptySlice fictionet_layer_ip.Cidr4) true
              0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop0]
            simp [emptySlice, Slice.len]
          have hl1 : fictionet_layer_ip.Ip.addrs_valid_loop1 (emptySlice fictionet_layer_ip.Cidr6) true
              0#usize = ok true := by
            rw [fictionet_layer_ip.Ip.addrs_valid_loop1]
            simp [emptySlice, Slice.len]
          rw [hl0, Std.bind_ok, hl1]
        rw [hcount0, Std.bind_ok, Std.bind_ok, hidx_empty, Std.bind_ok, hidx_empty, Std.bind_ok,
          hvalid_empty, Std.bind_ok] at hconf
        simp only [↓reduceIte] at hconf
        have hc0 : Stack.configure_loop0 link = ok
            (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
             link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
             link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd,
             link.owed, link.owed_start, link.owed_len, link.owed_up, link.owed_up_start,
             link.owed_up_len, link.upward_notices, link.now, link.due, link.arp_due, link.deferred,
             link.last_deferral, link.prior_deferral) := by
          rw [StackEffect.configure_loop0_eq]
          simp [hl_alen]
        rw [StackGlue.Poll.take_redirect4_unset ip 0#u64 (StackGlue.Poll.ip_new_redirect_unset hipl), Std.bind_ok] at hconf
        simp only [Std.uncurry_apply_pair] at hconf
        obtain ⟨⟨m0, rlim0, dmtu0, a0, a1, i0, a2, ibc0, ibl0, a3, nbu0, nbh0, i1, i_unr, serial0, n0, a4, i2, i3, a5, i4, i5, unot0, i6, i7, i8, d0, d1, d2⟩, hc0_call, hconf⟩ :=
          bind_eq_ok_elim hconf
        have hc1 : Stack.configure_loop1
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR4) 0#usize
            ip.host link (Std.Array.repeat 4#usize 0#u32) 0#usize 0#usize =
            ok (ip.host, link, Std.Array.repeat 4#usize 0#u32, 0#usize) := by
          rw [StackEffect.configure_loop1_eq]
          simp
        obtain ⟨⟨host0, link0, bcast1, bcastCount⟩, hc1_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [hc0, Result.ok.injEq] at hc0_call
        rcases hc0_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl⟩
        rw [host_v4_zero_id ip.host hip_v4, hc1, Result.ok.injEq] at hc1_call
        rcases hc1_call with ⟨rfl, rfl, rfl, rfl⟩
        obtain ⟨bcastSlice, hbcast_slice, hconf⟩ := bind_eq_ok_elim hconf
        have hbcast_empty : bcastSlice.val = [] := by
          have hidx : core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice U32)) (Std.Array.repeat 4#usize 0#u32)
              { «end» := 0#usize } =
              core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := 0#usize }
                (Std.Array.repeat 4#usize 0#u32).to_slice := rfl
          rw [hidx] at hbcast_slice
          obtain ⟨s0, hs0, hs0v⟩ := ok_of_spec
            (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := 0#usize }
              (Std.Array.repeat 4#usize 0#u32).to_slice
              (by simp [Slice.length, Std.Array.val_to_slice]))
          rw [hs0, Result.ok.injEq] at hbcast_slice
          rw [← hbcast_slice]
          simpa using hs0v.1
        obtain ⟨link1, hbcast_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [set_ipv4_broadcasts_noop_on_fresh link hl_bcast hl_nb hl_nbu hl_arp bcastSlice hbcast_empty,
          Result.ok.injEq] at hbcast_call
        subst hbcast_call
        have hc3 : Stack.configure_loop2
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize = ok
            (link.medium, link.receive_limit, link.device_mtu, link.address, link.addresses, link.addresses_len,
             link.ipv4_broadcasts, link.broadcasts_capacity, link.broadcasts_len,
             link.neighbours, link.neighbours_used, link.neighbour_hint, link.keep_ms, link.unreachable_ms, link.resolution_serial, link.nd.own,
             link.nd.own_len, link.nd.cache, link.nd.routers,
             link.nd.base_reachable_ms, link.nd.reachable_ms, link.nd.retrans_ms,
             link.nd.cur_hop_limit, link.nd.link_mtu, link.nd.dad_transmits,
             link.nd.solicitations, link.nd.solicit_at,
             link.nd.random, link.nd.nonces, link.nd.generation, link.nd.router_told, link.nd.router_next, link.nd.dests, link.nd.enabled,
             link.nd.enabled_at, link.nd.rs_delay, link.nd.last_rs, link.nd.ns_unheld,
             link.nd.dest_next, link.owed, link.owed_start, link.owed_len,
             link.owed_up, link.owed_up_start, link.owed_up_len, link.upward_notices, link.now, link.due,
             link.arp_due, link.deferred, link.last_deferral, link.prior_deferral) := by
          rw [StackEffect.configure_loop2_eq]
          simp [hl_own]
        obtain ⟨⟨m1, rlim1, dmtu1, a6, a7, i9, a8, ibc1, ibl1, a9, nbu1, nbh1, i10, i10_unr, serial1, a10, i11, a11, a12, i12, i13, i14, i15,
                 i16, i17, l, i18, i19, i20, i21, i21_rt, i21_rn, a13, e, i22, i23, w1, w2, i24, a14, i25,
                 i26, a15, i27, i28, unot1, i29, i30, i31, d3, d4, d5⟩, hc3_call, hconf⟩ :=
          bind_eq_ok_elim hconf
        rw [hc3, Result.ok.injEq] at hc3_call
        rcases hc3_call with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hc2 : Stack.configure_loop3
            (Std.Array.repeat 8#usize fictionet_layer_ip.NO_CIDR6) 0#u64 0#usize link 0#usize =
            ok link := by
          rw [StackEffect.configure_loop3_eq]
          simp
        obtain ⟨link2, hc2_call, hconf⟩ := bind_eq_ok_elim hconf
        rw [hc2, Result.ok.injEq] at hc2_call
        subst hc2_call
        obtain ⟨host1, hinstall, hconf⟩ := bind_eq_ok_elim hconf
        rw [NetInstallRoutes.install_routes_none_id ip.host hip_r4 hip_r6 hip_l4 hip_l4u
          hip_l6 hip_l6u, Result.ok.injEq] at hinstall
        subst hinstall
        obtain ⟨ip_cfg, hip_configured, hconf⟩ := bind_eq_ok_elim hconf
        change fictionet_layer_ip.Ip.configured (IpMem R MB) ip = ok ip_cfg at hip_configured
        have hip_cfg_props :
            ip_cfg.host.v6_len = 0#usize ∧
            ip_cfg.host.icmp.len = 0#usize ∧
            ip_cfg.host.config = stackIpConfig mtu false ∧
            ip_cfg.host.last6 = (0#u128, 0#u128, none) ∧
            ip_cfg.host.last6_until = core.num.U64.MAX ∧
            ip_cfg.host.six.len = 0#usize ∧
            ip_cfg.host.six.gateway = 0#u128 ∧
            ip_cfg.host.six.router = 0#u128 ∧
            ip_cfg.host.six.changes = 0#u64 := by
          obtain ⟨_, configured⟩ := IpEffect.configured_to_run _ _ _ hip_configured
          rw [configured.outEq]
          exact ⟨hip_v6, hip_icmp, hip_cfg, rfl, rfl, hip_slen, hip_sgw, hip_srt, hip_sch⟩
        obtain ⟨hcfg_v6, hcfg_icmp, hcfg_c, hcfg_l6, hcfg_l6u, hcfg_slen, hcfg_sgw, hcfg_srt, hcfg_sch⟩ :=
          hip_cfg_props
        have hcfg_gw6 : ip_cfg.host.config.gateway6 = 0#u128 := by rw [hcfg_c]; rfl
        have hgateway : fictionet_layer_ip.Ip.set_gateway4 (IpMem R MB) ip_cfg 0#u64 fictionet_layer_ip.given.Routing.NONE.gateway4 none =
            ok ip_cfg := by
          obtain ⟨_, configured⟩ := IpEffect.configured_to_run _ _ _ hip_configured
          have unset : ip_cfg.host.redirect4_set = false := by rw [configured.outEq]; rfl
          have written : ({ ip_cfg.host with
              config := { ip_cfg.host.config with gateway4 := fictionet_layer_ip.given.Routing.NONE.gateway4 }
              last4 := (0#u32, none)
              last4_until := core.num.U64.MAX } : ArrayIpHost R MB) = ip_cfg.host := by
            rw [configured.outEq, ← show ip.host.config.gateway4 = fictionet_layer_ip.given.Routing.NONE.gateway4 by
              rw [hip_cfg]; unfold fictionet_layer_ip.given.Routing.NONE; rfl]
            rfl
          unfold fictionet_layer_ip.Ip.set_gateway4
          refine Library.bind_eq_ok.mpr ⟨(none, ip_cfg.host),
            StackGlue.Poll.take_redirect4_unset ip_cfg 0#u64 unset, ?_⟩
          refine Library.bind_eq_ok.mpr ⟨none, rfl, ?_⟩
          refine Library.bind_eq_ok.mpr ⟨({ ip_cfg.host with
              config := { ip_cfg.host.config with gateway4 := fictionet_layer_ip.given.Routing.NONE.gateway4 }
              last4 := (0#u32, none)
              last4_until := core.num.U64.MAX } : ArrayIpHost R MB), rfl, ?_⟩
          refine Library.bind_eq_ok.mpr ⟨ip_cfg.host,
            by rw [written]; exact StackGlue.Poll.revalidate_empty_owed ip_cfg 0#u64 .V4 hcfg_icmp, ?_⟩
          rfl
        obtain ⟨ip_gw, hip_gw, hconf⟩ := bind_eq_ok_elim hconf
        have hgw_eq : ip_gw = ip_cfg := Library.ok_inj (hip_gw.symm.trans hgateway)
        subst ip_gw
        rw [Std.bind_ok] at hconf
        obtain ⟨ip_c6, hip_c6, hconf⟩ := bind_eq_ok_elim hconf
        have hnone6 : fictionet_layer_ip.given.Routing.NONE.gateway6 = 0#u128 := by unfold fictionet_layer_ip.given.Routing.NONE; rfl
        rw [hnone6] at hip_c6
        change fictionet_layer_ip.Ip.configure6 (IpMem R MB) ip_cfg 0#u64
          (emptySlice fictionet_layer_ip.Cidr6) 0#u128 = ok ip_c6 at hip_c6
        have hip_c6_eq : ip_c6 =
            { ip_cfg with host := { ip_cfg.host with six := { ip_cfg.host.six with changes := 1#u64 } } } := by
          have hrun := ip_configure6_empty_on_fresh ip_cfg hcfg_v6 hcfg_icmp hcfg_gw6 hcfg_l6 hcfg_l6u
            hcfg_slen hcfg_sgw hcfg_srt hcfg_sch
          exact Library.ok_inj (hip_c6.symm.trans hrun)
        obtain ⟨self1, hcopied, hconf⟩ := bind_eq_ok_elim hconf
        obtain ⟨hself1_link, hself1_ip, hself1_now⟩ := stack_copied_preserves _ self1 hcopied
        rw [StackEffect.sync_link_due_eq] at hconf
        have hst_fields : stack_out.link = self1.link ∧ stack_out.ip = self1.ip ∧ stack_out.last_now = self1.last_now := by
          by_cases hlt_due : self1.link.due < self1.link.arp_due
          · simp only [hlt_due, ↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hconf
            rw [← hconf.2]; exact ⟨rfl, rfl, rfl⟩
          · simp only [hlt_due, ↓reduceIte, Std.bind_ok, Result.ok.injEq, Prod.mk.injEq] at hconf
            rw [← hconf.2]; exact ⟨rfl, rfl, rfl⟩
        rw [hst_fields.1, hself1_link, hst_fields.2.1, hself1_ip, hst_fields.2.2, hself1_now]
        exact ⟨⟨larenas, hlarenas, hlink_new⟩, rfl,
          ip, ip_cfg, limits, computed, fits, messageFits, hipl, hip_configured, hip_c6, hip_c6_eq, limitsValid⟩


/-- Read the initialization and actual limits through the facade's loopback
update: `netStackNew` runs `Ip.configured` and `Ip.configure6` on empty IPv6
input, leaving `six.changes = 1`. -/
theorem net_stack_new_readback_parts {R MB : Usize}
    (medium : fictionet_layer_link.Medium) (address : Std.Array U8 6#usize) (mtu : Usize)
    (loopback : Bool) (sources : fictionet_layer_link.Sources) (stack : Stack R MB)
    (run : netStackNew R MB medium address mtu loopback sources = ok (some stack)) :
    (∃ arenas,
      fictionet_layer_link.memory.ArenasArraysArrayU324ArrayNeighbour8ArrayOwn4ArrayNeighbour68ArrayRouter62ArrayDest68ArrayOwed8ArrayOwedUp32.arrays =
        ok arenas ∧
      fictionet_layer_link.Link.new LinkMem fictionet_layer_link.memory.Config.DEFAULT
        arenas medium address sources (UScalar.cast .U32 mtu) = ok (some stack.link)) ∧
    stack.last_now = 0#u64 ∧
    ∃ ip ip_cfg limits, StackDifftest.configuredIpLimits R MB = ok limits ∧
      fictionet_layer_ip.memory.reassembles limits mtu = ok true ∧
      ¬ limits.message_bytes < mtu ∧
      fictionet_layer_ip.Ip.new (IpMem R MB) (stackIpConfig mtu loopback) limits (stackIpArenas R MB) =
        ok (some ip) ∧
      fictionet_layer_ip.Ip.configured (IpMem R MB) ip = ok ip_cfg ∧
      stack.ip = { ip_cfg with host := { ip_cfg.host with six := { ip_cfg.host.six with changes := 1#u64 } } } ∧
      fictionet_layer_ip.memory.limits_valid limits mtu = ok true := by
  obtain ⟨before, create, finish⟩ := netStackNew_loopback run
  subst stack
  obtain ⟨link, now, ip, ip_cfg, limits, computed, fits, messageFits, formed, configured, _, ipEq, limitsValid⟩ :=
    stack_new_readback_parts medium address mtu sources before create
  have form := IpLayerBuild.ip_new_with_loopback (IpMem R MB) (stackIpConfig mtu false)
    limits (stackIpArenas R MB) ip loopback formed
  have cfg : { stackIpConfig mtu false with loopback } = stackIpConfig mtu loopback := rfl
  rw [cfg] at form
  have finishCfg := IpLayerBuild.ip_configured_with_loopback (IpMem R MB) ip ip_cfg loopback configured
  have ipEqLoop : IpLayerBuild.withLoopback before.ip loopback =
      { IpLayerBuild.withLoopback ip_cfg loopback with
        host := { (IpLayerBuild.withLoopback ip_cfg loopback).host with
          six := { (IpLayerBuild.withLoopback ip_cfg loopback).host.six with changes := 1#u64 } } } := by
    rw [ipEq]
    rfl
  exact ⟨link, now, IpLayerBuild.withLoopback ip loopback, IpLayerBuild.withLoopback ip_cfg loopback,
    limits, computed, fits, messageFits, form, finishCfg, ipEqLoop, limitsValid⟩

end NetTopCore
