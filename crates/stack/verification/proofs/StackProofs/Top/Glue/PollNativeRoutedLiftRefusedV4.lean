import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollEntryIpConfigNative
import IpLayer.Lemmas.V4.Refused
import IpLayer.Top.Routes.HeldAddress4
import IpLayer.Top.Admission.Class4
import IpLayer.Top.Routes.Select4
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuRefuse
import StackProofs.Top.Glue.PollEntryIpNativePrepareV4Send
import StackProofs.Top.Glue.PollNativeRefusedReason4

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact native transport refusal over the reached routed state, with the packet and
any ICMP reply recorded in the host transition. The reply goes from the address the datagram
asked for, held or only taken in. -/
structure NativeV4RefusedRoutedPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused)
    (h' : StackHost R MB) (owe : List StackBoundary.Frame) : Prop where
  run : v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h'
  step : Whole.Step (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q
    (.handBack4 now.val (wire p.val) (castOf cast)
      (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
    { q with owed := q.owed ++ owe }
  inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe }
  limit_last : h'.limit.last = s.host.limit.last
  now_kept : h'.now = s.host.now
  ids : IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds h')
  message : now = s.host.now → (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
    RefusedMessage4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) r4 r6 q now.val (wire p.val) (castOf cast)
      s.host.limit4 h'.limit4 owe

/-- With nothing taken in, the step is the configured host's. -/
theorem NativeV4RefusedRoutedPost.plain
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    {now : U64} {cast : fictionet_interface_packets.LinkCast} {p : Slice U8} {why : Refused}
    {h' : StackHost R MB} {owe : List StackBoundary.Frame}
    (post : NativeV4RefusedRoutedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h' owe)
    (none_ : takenFor4 s.host (wire p.val) = {}) :
    Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
      (.handBack4 now.val (wire p.val) (castOf cast)
        (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
      { q with owed := q.owed ++ owe } := by
  cases why <;>
  · have step := post.step
    unfold hostTaking4 at step
    rw [none_, hostConfigTaking_none] at step
    exact step

/-- Unconditional native `v4.refused` on `IpNativeRoutedInv` with arbitrary live static
routes `r4`/`r6`. Because `HandBack4` is independent of next-hop selection, every
refusal step is a plain `.normal (.handBack4 ...)` step with zero route caveats. -/
theorem native_v4_refused_routed
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (now : U64) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (why : Refused) :
    ∃ h' owe, NativeV4RefusedRoutedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h' owe := by
  let cfg := hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)
  have hB (x : U32) : broadcastTo4 cfg (natBytes 4 x.val) = true ↔ IsBcast4 e4 x :=
    broadcastTo4_hostOf_iff c e4 e6 g4 g6 x
  have hb4 (x : U32) : cfg.broadcast4 (natBytes 4 x.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val := broadcast4_hostOf_iff c e4 e6 g4 g6 x
  have hV (x : U32) : validSource4 cfg (natBytes 4 x.val) = true ↔
      ¬ ((x.val / 268435456 = 14 ∨ x.val = 4294967295) ∨ x.val / 16777216 = 127 ∨
        ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val) := validSource4_hostOf_iff c e4 e6 g4 g6 x
  have hnone : ∀ (h' : StackHost R MB),
      v4.refused (StackEffect.Tx.ipMem R MB) s.host now cast p why = ok h' →
      IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } q →
      h'.limit.last = s.host.limit.last → h'.now = s.host.now → h'.ident4 = s.host.ident4 →
      (now = s.host.now → (r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) →
        RefusedMessage4 cfg r4 r6 q now.val (wire p.val) (castOf cast) s.host.limit4 h'.limit4 []) →
      ∃ h'' owe, NativeV4RefusedRoutedPost c e4 e6 r4 r6 g4 g6 s q now cast p why h'' owe := fun h' hr hi hl hn same hm =>
    ⟨h', [], {
      run := hr, step := ⟨Or.inl rfl, by simp⟩, inv := by simpa using hi, limit_last := hl, now_kept := hn
      message := hm, ids := .undrawn (IpLayerId4.hostIds_idle same (congrArg UScalar.val hn).ge) nofun }⟩
  have hnothing {after : icmp.Limit} (reason : Handed4 cfg (wire p.val) → ∀ past, ErrorsCounted s.host.limit4 now.val past → _)
      (counted : ∀ past, ErrorsCounted s.host.limit4 now.val past → ErrorsCounted after now.val past) :
      RefusedMessage4 cfg r4 r6 q now.val (wire p.val) (castOf cast) s.host.limit4 after [] :=
    { silent := fun _ => reason, counted := counted, routed := fun _ no => (by cases no), from_ := fun _ no => (by cases no), one := Nat.zero_le _ }
  have hquiet (reason : Handed4 cfg (wire p.val) → ∀ past, ErrorsCounted s.host.limit4 now.val past → _) :
      RefusedMessage4 cfg r4 r6 q now.val (wire p.val) (castOf cast) s.host.limit4 s.host.limit4 [] :=
    hnothing reason fun _ counted => counted
  have ran := v4_refused_runs (ipMem R MB) s.host now cast p why
  generalize refusedIs : v4.refused (ipMem R MB) s.host now cast p why = refused at ran
  cases ran with
  | unread no =>
    exact hnone s.host refusedIs hinv rfl rfl rfl fun _ _ =>
      hquiet fun handed _ _ => (no ⟨handed.well_formed, handed.clean⟩).elim
  | icmp is_ =>
    exact hnone s.host refusedIs hinv rfl rfl rfl fun _ _ =>
      hquiet fun handed _ _ => (handed.not_icmp is_).elim
  | @reported h dslice hinfo hp1 hdslice_w hdslice_len =>
    obtain ⟨ac, hac, _, _, hours, _, _⟩ := class4_hostTaking4 hinv hinfo cast
    have ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := hinfo
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; unfold v4.ICMP; rfl))
    have rated {limit : icmp.Limit} (bounded : limit.tokens.val ≤ 10) :
        IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := { s.host with limit4 := limit } } q :=
      { hinv with pmax := hinv.pmax.frame rfl rfl rfl
                  routeCache := ⟨hinv.routeCache.last4_empty, hinv.routeCache.last6_valid⟩
                  limit4 := bounded }
    have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := slice4_word (by have := hwf.1; omega) hdst
    have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := slice4_word (by have := hwf.1; omega) hsrc
    have hview := hinv.reading.1.next_hop4_run h.destination h.source 0#u8 s.host.now
    have hhop := next_hop4_for_of_at hview
    generalize hopIs : (ipAdmissionView s.host).nextHop4 s.host.now h.destination h.source 0#u8 = hop at hhop hview
    have hordered (hown : cfg.local4 (destination4 (wire p.val)) = true) (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (y : List UInt8) :
        OrderedFirstHopWithStatic cfg r4 r6 q.paths s.host.now.val
          ⟨false, natBytes 4 h.destination.val, natBytes 4 h.source.val, 0⟩ y ↔
        ∃ next, hop = some next ∧ y = natBytes 4 next.val := by
      rw [← hopIs]
      exact hostTaking4_orderedFirstHop (tos := 0#u8) hinv noStale (word4_of hsrc).symm (by rw [← hdst_nb]; exact hown)
    have answer := v4_report_runs (now := now) (d := dslice)
        (.V4DestinationUnreachable (unreachableCode why) .Unused) hac
      (hinv.routed.path_room4 h.source) (by rw [hinv.cfgEq]; have := (nativeConfigOk_mtu4_ge_68 hinv.cfgOk).1; omega)
      (fun icmp => absurd icmp hp1) hhop hinv.limit4
    rw [← refusedIs] at answer
    generalize hran : v4.refused (ipMem R MB) s.host now cast p why = result at answer
    cases answer with
    | silent stays =>
      refine hnone s.host hran hinv rfl rfl rfl fun clock noStale => hquiet fun handed _ _ => ?_
      by_cases may : ac = .Ours ∧ cast = .Unicast ∧ h.source.val / 2 ^ 24 ≠ 0 ∧ h.source.val / 2 ^ 28 ≠ 15
      swap
      · exact (refused4_not_allowed hinv hinfo hours may handed).elim
          (fun forbidden => .inl (.inl forbidden)) fun other => .inr (other.imp id .inl)
      by_cases first : h.fragment_offset = 0#u16
      swap
      · refine .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))))
        rw [(datagram4_header_eq (wire p.val) hwf).fragment_offset, ← hfo]
        exact fun zero => first (UScalar.eq_of_val_eq zero)
      by_cases room : s.host.icmp.len.val < s.host.icmp.count.val
      swap
      · exact .inr (.inr (.inr (.inr (.inl (by rw [hinv.ringFrozen, State.messages, hinv.owed.messages]; exact Nat.le_of_not_lt room)))))
      refine .inr (.inr (.inr (.inr (.inr ?_))))
      rintro ⟨y, leads⟩
      rw [hdst_nb, hsrc_nb, clock] at leads
      obtain ⟨next, found, _⟩ := (hordered (hours.mp may.1).2.1 noStale y).mp leads
      subst found
      exact stays ⟨may.1 ▸ hac, may.2.1, may.2.2.1, may.2.2.2, first, fun icmp => absurd icmp hp1, ⟨_, hhop⟩, room⟩
    | held leaves bounded counted =>
      exact hnone _ hran (rated bounded) rfl rfl rfl fun _ _ =>
        hnothing (fun _ past before => .inr (.inr (.inr (.inl (counted past before).2)))) fun past before =>
          (counted past before).1
    | @sent limit s1 cut _ leaves bounded counted hsent quoted path fits within =>
      rw [hinv.cfgEq] at hsent quoted within
      let host1 := { s.host with limit4 := limit }
      have hinv1 : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := host1 } q := rated bounded
      obtain ⟨haddr, hown, hcast_nb⟩ := hours.mp (Library.ok_inj (hac.symm.trans leaves.ours))
      change Addressed4 cfg (wire p.val) (castOf cast) at haddr
      change cfg.local4 (destination4 (wire p.val)) = true at hown
      have hs_nz24 : h.source.val / 2 ^ 24 ≠ 0 := leaves.source_not_zero
      have hs28_n15 : h.source.val / 2 ^ 28 ≠ 15 := leaves.source_not_class_e
      have hfo_w : v4FragmentOffset (wire p.val) = 0 := by rw [← hfo, leaves.first_fragment]; rfl
      obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := hostTaking4_local hinv hwf.1 hown
      rw [show wireDestination4 (wire p.val) = h.destination from word4_of hdst] at hnb_d hlt14_d hne0_d hne127_d
      have hhas : hop ≠ none := by
        rintro rfl
        obtain ⟨_, goes⟩ := leaves.hop
        simp [hhop] at goes
      have hdg := datagram4_header_eq (wire p.val) hwf
      have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
        V4HeaderTrustedFields.spec
          { len_ge_20 := hdg.well_formed.fields.len_ge_20, version_4 := hdg.well_formed.fields.version_4
            ihl_ge_5 := hdg.well_formed.fields.ihl_ge_5
            len_ge_header := by
              have := hdg.well_formed.fields.header_le_total; have := hdg.well_formed.fields.total_le_len
              unfold v4HeaderLen; omega
            checksum_ok := hdg.well_formed.fields.checksum_ok }
      have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := hdslice_w ▸ quoted.quote
      have routed : Host.next_hop4_for_at (ipMem R MB) host1 h.destination h.source 0#u8 host1.now = ok hop := by
        rw [← hopIs]; exact hinv1.reading.1.next_hop4_run h.destination h.source 0#u8 s.host.now
      have mtu := nativeConfigOk_mtu4_ge_68 hinv.cfgOk
      obtain ⟨h', owe, hsend⟩ := v4_send_hop hinv1.memLaws hinv1.cfgEq (by omega) hinv1.owed hinv1.icmpSizeMax
        hinv1.icmpCountHalf h.destination h.source (.V4DestinationUnreachable (unreachableCode why) .Unused) hsent
        (.destinationUnreachable (unreachableCode why).bv none (wire s1.val))
        ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ (quote_header hquote htrust_d)
        (by have : 65535 ≤ Usize.max := (by clear * -; scalar_tac); omega) path (by omega) within (next_hop4_for_of_at routed)
      have hlim_last : h'.limit.last = s.host.limit.last := by rw [hsend.kept]
      have hnow_kept : h'.now = s.host.now := by rw [hsend.kept]
      have hsendInv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with owed := q.owed ++ owe } :=
        .of_routed (hsend.routed_inv hinv1.routed) (by rw [hsend.kept]; exact hinv1.six.held_assigned)
      have ids := hsend.ids hinv1.owed hinv1.routed.ident4Key hinv1.nowBelowMax
      rcases hsend.one fits (by have := hinv1.icmpSizeMtu; omega) with ⟨_, nowhere | full⟩ | ⟨nh, f, out, rfl, hopSome, sent⟩
      · exact (hhas nowhere).elim
      · exact absurd full (Nat.ne_of_lt leaves.room)
      · have hnext := sent.next_hop
        have hcar := sent.carries
        have hwhole_o := sent.unfragmented
        have htos_o := sent.tos_zero
        have httl_o := sent.ttl_eq
        have hpr_o := sent.protocol_icmp
        have hsrc_bv := sent.src_eq
        have hdst_bv := sent.dst_eq
        have hx_o := sent.payload_encodes
        have h20w : 20 ≤ (wire p.val).length := hwf.1
        have hmessage (clock : now = s.host.now) (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) :
            RefusedMessage4 cfg r4 r6 q now.val (wire p.val) (castOf cast) s.host.limit4 h'.limit4 [f] := by
          have hlimit4 : h'.limit4 = limit := by rw [hsend.kept]
          refine { silent := (fun no => by cases no), counted := fun past before => ?_, routed := fun g inside => ?_
                   from_ := fun g inside => ?_, one := le_rfl }
          · rw [hlimit4]
            exact counted past before
          · obtain rfl := List.mem_singleton.mp inside
            refine ⟨?_, ?_⟩
            · obtain ⟨_, carried, _⟩ := hcar.key
              have long : 20 ≤ g.bytes.length := by
                by_contra short
                exact carried.1.1 .truncated (.inl (by omega))
              exact by_contra fun other => carried.1.1 .badVersion ⟨by omega, other⟩
            · rw [key4_of_carriesCut hcar, clock]
              unfold Whole.key4Datagram
              rw [hsrc_bv, hdst_bv, htos_o]
              exact (hordered hown noStale g.nextHop).mpr ⟨nh, hopSome, hnext⟩
          · obtain rfl := List.mem_singleton.mp inside
            have key := key4_of_carriesCut hcar
            unfold Whole.key4Datagram at key
            rw [hsrc_bv] at key
            have size := sent.length_eq
            have cut_ := hsent.length_le.trans quoted.short
            exact ⟨(congrArg PathKey.source key).trans hdst_nb.symm, by omega⟩
        have haddr_d : Addressed4 cfg (datagram4 (wire p.val)) (castOf cast) := by
          unfold Addressed4 at haddr ⊢; rw [hdg.source_bytes, hdg.destination_bytes]; exact haddr
        obtain ⟨d_orig, hdm_d, hacc_d⟩ := hostDelivery4_accept cfg (datagram4 (wire p.val))
          (castOf cast) hdg.well_formed haddr_d (hdg.clean hclean)
        simp only [Ipv4HostDelivery, ↓reduceIte] at hacc_d
        have hfo_orig : d_orig.header.fragmentOffset = 0 := by
          unfold ipv4Meaning at hdm_d; dsimp only at hdm_d
          split at hdm_d
          · split at hdm_d
            · cases hdm_d; exact BitVec.eq_of_toNat_eq (by simp [hdg.fragment_offset, hfo_w])
            · cases hdm_d
          · cases hdm_d
        have hvs := Addressed4.valid_source haddr
        rw [hsrc_nb, hV] at hvs
        have hdst_b_f : broadcastTo4 cfg (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, hB]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (fun a => cfg.broadcast4 (natBytes 4 a.toNat) = true)
            ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 cfg (destination4 (wire p.val))⟩ := by
          unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
          simp only [Bool.false_eq_true, false_and, or_false, hdst_b_f, hdg.protocol, hdg.fragment_offset, hfo_w, hdg.src, hdg.dst]
          have hdst_bv : (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat = h.destination.val := by
            rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]
          have hsrc_bv : (BitVec.ofNat 32 (v4Src (wire p.val))).toNat = h.source.val := by
            rw [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
          rintro (⟨h1, _, _⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
          · exact hp1v h1
          · cases hbc
          · unfold v4IsMulticast at hmc; rw [hdst_bv] at hmc; omega
          · unfold v4IsLimitedBroadcast at hlim; rw [hdst_bv] at hlim; exact hnb_d (Or.inl hlim)
          · unfold v4IsThisNetwork at h0d; rw [hdst_bv] at h0d; omega
          · cases cast <;> simp [castOf] at hlb hcast_nb
          · exact hfnz rfl
          · unfold v4IsThisNetwork at h0s; rw [hsrc_bv] at h0s; omega
          · unfold v4IsLoopback at h127s; rw [hsrc_bv] at h127s; exact hvs (Or.inr (Or.inl h127s))
          · rw [hsrc_bv, hb4] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims; exact hvs (Or.inl (Or.inr (by omega)))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (Or.inl (by omega)))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces
            exact hs28_n15 hces.1
        have hsrc_o : out.header.src.toNat = h.destination.val := by
          rw [hsrc_bv, UScalar.bv_toNat]
        have hdst_o : out.header.dst.toNat = h.source.val := by
          rw [hdst_bv, UScalar.bv_toNat]
        have hown_src : (hostAddresses cfg).ownAddress out.header.src := by
          show cfg.local4 (natBytes 4 out.header.src.toNat) = true
          rw [hsrc_o, ← hdst_nb]; exact hown
        have hndir_dst : ¬ (hostAddresses cfg).directedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 (wire p.val)))) := by
          rw [hdg.dst]
          show ¬ cfg.broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat) = true
          rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination), hb4]
          intro h1; exact hnb_d (Or.inr (Or.inr h1))
        have hmay_send : Ipv4HostMaySend (hostAddresses cfg) false true false out :=
          Ipv4HostMaySendFields.spec
            { ttl_ne := by rw [httl_o]; have := hinv.cfgOk.hop_limit_pos; omega
              source_ok := Or.inl ⟨hown_src,
                by unfold v4IsThisNetwork; rw [hsrc_o]; omega,
                by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
                by show ¬ cfg.broadcast4 (natBytes 4 out.header.src.toNat) = true
                   rw [hsrc_o, hb4]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
                by unfold v4IsMulticast; rw [hsrc_o]; omega⟩
              dest_not_this_network := by unfold v4IsThisNetwork; rw [hdst_o]; omega
              loopback_off_network := fun _ =>
                ⟨by unfold v4IsLoopback; rw [hsrc_o]; omega,
                 by unfold v4IsLoopback; rw [hdst_o]; intro h1; exact hvs (Or.inr (Or.inl h1))⟩
              link_broadcast_ok := fun h => by cases h }
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) :=
          BitVec.eq_of_toNat_eq (by rw [hdst_o, hdg.src, BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
        obtain ⟨part, hcut_reply, hcar_reply⟩ := carries4Reply_of_carriesCut (e4 := e4) (e6 := e6) (g4 := g4)
          (g6 := g6) q.paths hcar (hdslice_w ▸ quoted) (hsendInv.owedWire f (by simp)).1
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 cfg (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable (unreachableCode .Protocol).bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hdg.protocol]; exact hp1v, by simp [errorContext4, hdg.protocol], wire s1.val, rfl⟩
          exact ⟨h', [f], {
            run := hran.trans hsend.run
            step := ⟨Or.inr ⟨out, part, _, hcut_reply, hcar_reply, ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src,
              hmay_send, hwhole_o, hcar.1, hpr_o, hdst_out, hx_o, herr_for, hquote⟩⟩, rfl⟩
            inv := hsendInv, limit_last := hlim_last, now_kept := hnow_kept, ids, message := hmessage }⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 cfg (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable (unreachableCode .Port).bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          exact ⟨h', [f], {
            run := hran.trans hsend.run
            step := ⟨Or.inr ⟨out, part, _, hcut_reply, hcar_reply, ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src,
              hmay_send, hwhole_o, hcar.1, hpr_o, hdst_out, hx_o, herr_for, hquote⟩⟩, rfl⟩
            inv := hsendInv, limit_last := hlim_last, now_kept := hnow_kept, ids, message := hmessage }⟩

end StackGlue.Poll
