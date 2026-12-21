import StackProofs.Top.Glue.PollAnyIpRedirect4Model
import StackProofs.Top.Glue.PollAnyIpNextHopWithin4
import StackProofs.Top.Glue.PollAnyIpV4Arrival
import StackProofs.Top.Glue.RedirectLowGateway

/-! # An IPv4 Redirect, with `any_ip` on or off

Native code looks up the next hop of the quoted source, held or taken in. It follows the
Redirect only for a gateway on a network of an address it holds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Each owed message as it was, or with the first hop the host has at `clock` from that
message's own source, held or taken in. -/
def ReroutedTaking (cfg : HostConfig) (r4 : List routes.Route4) (view : IpAdmissionView) (clock : U64)
    (paths : HostPaths) (owed owed' : List StackBoundary.Frame) : Prop :=
  List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧ (f'.nextHop = f.nextHop ∨
    ∃ src dst : U32, FirstHop (hostConfigTaking (hostConfigWithStatic cfg (selectRoute4 r4 dst clock) none)
      (view.takenFrom4 src dst)) paths (Whole.frameKey f) f'.nextHop)) owed owed'

theorem reroutedTaking_refl (cfg : HostConfig) (r4 : List routes.Route4) (view : IpAdmissionView) (clock : U64)
    (paths : HostPaths) (owed : List StackBoundary.Frame) : ReroutedTaking cfg r4 view clock paths owed owed := by
  induction owed with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ⟨rfl, rfl, .inl rfl⟩ ih

/-- What `v4.handle_redirect` did, as a step of the host that counts `asked`, the address the
Redirect came to, and the source it quotes when that is taken in at the stored clock. A
gateway on no network of a held address is let go: an address only taken in has none. -/
def RoutedRedirectTaken (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8) (asked : TakenAddress)
    (times : IpTimes := .steady c) : Prop :=
  ∃ (h' : StackHost R MB) (act : Icmp4Action) (paths : HostPaths) (owed : List StackBoundary.Frame) (qsrc qdst : U32),
    v4.handle_redirect (ipMem R MB) s.host sender msg = ok h' ∧ h'.now = s.host.now ∧
    h'.limit.last = s.host.limit.last ∧
    ((ipAdmissionView s.host).takenFrom4 qsrc qdst = {} ∨
      source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val ∧ v4Dst ((payload4 w).drop 8) = qdst.val) ∧
    (Answer4 (redirectHost (hostConfigWithStatic (hostOf c e4 e6 g4 g6) (selectRoute4 r4 qdst s.host.now) none) asked
        ((ipAdmissionView s.host).takenFrom4 qsrc qdst)) ipChoices t q.paths w link act [] paths ∨
      (asked ≠ {} ∨ (ipAdmissionView s.host).takenFrom4 qsrc qdst ≠ {}) ∧
        act = .discard ∧ paths = q.paths ∧ ∃ gw : U32, gw.val = be32 (payload4 w) 4 ∧
        ¬ ∃ l, (hostOf c e4 e6 g4 g6).local4 l = true ∧ sameNet4 (hostOf c e4 e6 g4 g6) l (natBytes 4 gw.val) = true) ∧
    IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := paths, owed := owed } ∧
    ReroutedTaking (hostOf c e4 e6 g4 g6) r4 (ipAdmissionView s.host) s.host.now paths q.owed owed ∧
    (r4 = [] ∨ NoStaleRoute4 (redirOf h') paths) ∧
    ∀ e ∈ paths.routes, e.key.ipv6 = true → e ∈ q.paths.routes

/-- The destination a wider host delivers the datagram to. -/
theorem specDest_taking {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {asked : TakenAddress} (no6 : asked.v6 = none) (plain : asked.v4 = none → asked = {})
    (free : ∀ d, asked.v4 = some d → (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = false)
    {w : List UInt8} (long : 20 ≤ w.length) {link : StackBoundary.LinkCast}
    (haddr : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6) asked) w link)
    {d : Ipv4Datagram} (meaning : ipv4Meaning w = some d) :
    ∃ spec, SpecDest (hostConfigTaking (hostOf c e4 e6 g4 g6) asked) false (destination4 w) spec ∧
      ((∃ a, (hostAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) asked)).ownAddress a) →
        (hostAddresses (hostConfigTaking (hostOf c e4 e6 g4 g6) asked)).ownAddress (addr4 (spec.getD []))) ∧
      (¬ (v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d.header.dst ∨
        v4IsMulticast d.header.dst) ∧ ¬ v4IsThisNetwork d.header.dst → addr4 (spec.getD []) = d.header.dst) := by
  cases is : asked.v4 with
  | none =>
    obtain rfl := plain is
    rw [hostConfigTaking_none] at haddr ⊢
    exact specDest_choice c e4 e6 g4 g6 w long link haddr d meaning
  | some a =>
    obtain ⟨v4, connected, v6⟩ := asked
    obtain rfl : v4 = some a := is
    obtain rfl : v6 = none := no6
    have same_ := hostOf_withTaken4 (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6) (free a rfl)
    have choice := specDest_choice (ownSources c) (withTaken4 e4 a) e6 g4 g6 w long link
      (by rw [same_]; exact haddr) d meaning
    rw [same_] at choice
    exact choice

theorem native_v4_redirect_taking {times : IpTimes}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State}
    (hinv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) {asked : TakenAddress}
    (no6 : asked.v6 = none) (plain : asked.v4 = none → asked = {})
    (free : ∀ d, asked.v4 = some d → (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = false)
    (haddr : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6) asked) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) :
    RoutedRedirectTaken (times := times) c e4 e6 r4 r6 g4 g6 s q t w link sender msg asked := by
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ := specDest_taking no6 plain free hw.1 haddr hdm
  let mem := ipMem R MB
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  let cfg := hostOf c e4 e6 g4 g6
  let view := ipAdmissionView s.host
  obtain ⟨reads, viewCfg, viewAddrs, viewRoutes⟩ := hinv.reading
  let wide : Option U32 → TakenAddress → HostConfig := fun sg quoted =>
    redirectHost (hostConfigWithStatic cfg sg none) asked quoted
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val :=
    fun i hi => by rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hm⟩ := meaning4_fields w hw hclean.1
    rw [← Option.some.inj (hm.meaning.symm.trans hdm), hm.src_eq]
  have hsrc_nb : source4 w = natBytes 4 sender.val := source4_eq_natBytes_of_be32 (by have := hw.1; omega) hsender
  have hia_ok : ∀ sg quoted, IcmpAccepted4 (wide sg quoted) w link := fun sg quoted =>
    ⟨⟨hw, hwh, addressed4_wider (cfg := hostConfigTaking (hostConfigWithStatic cfg sg none) asked) haddr, hclean⟩, hp1, fun _ => by
      unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩
  -- What the wider host delivers the Redirect to, whatever source it quotes.
  have hspecs : ∀ (sg : Option U32) (a b : U32),
      SpecDest (wide sg (view.takenFrom4 a b)) false (destination4 w) spec_c ∧
      ((∃ x, (hostAddresses (wide sg (view.takenFrom4 a b))).ownAddress x) →
        (hostAddresses (wide sg (view.takenFrom4 a b))).ownAddress (addr4 (spec_c.getD []))) := by
    intro sg a b
    have holder : (view.takenFrom4 a b).v4.isSome = true → ∃ x : BitVec 32, cfg.local4 (natBytes 4 x.toNat) = true := by
      intro some_
      unfold IpAdmissionView.takenFrom4 at some_
      split at some_
      · rename_i both
        simp only [Bool.and_eq_true] at both
        have takes := both.1
        unfold IpAdmissionView.takes4 at takes
        simp only [Bool.and_eq_true] at takes
        obtain ⟨router, held⟩ : ∃ router, view.holds4 router = true := by
          have found := takes.2
          cases selected : selectRoute4 view.routes4 a view.stored with
          | none => rw [selected] at found; cases found
          | some router => rw [selected] at found; exact ⟨router, found⟩
        refine ⟨router.bv, ?_⟩
        rw [UScalar.bv_toNat, local4_hostOf_iff]
        unfold IpAdmissionView.holds4 at held
        rw [viewAddrs] at held
        obtain ⟨e, inside, same_⟩ := List.any_eq_true.mp held
        exact ⟨e, inside, congrArg UScalar.val (of_decide_eq_true same_)⟩
      · cases some_
    have more : ∀ x, (hostConfigTaking cfg asked).local4 x = true → (wide sg (view.takenFrom4 a b)).local4 x = true :=
      fun x own => by
        show ((hostConfigTaking cfg asked).local4 x || (view.takenFrom4 a b).names4 x) = true
        rw [own]; rfl
    refine ⟨?_, fun ⟨x, own⟩ => ?_⟩
    · unfold SpecDest at hspec_c ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hspec_c ⊢
      change if (broadcastTo4 (hostConfigTaking cfg asked) (destination4 w) || multicast4 (destination4 w)) = true then _ else _
      split at hspec_c
      · rename_i far
        rw [ite_eq_left far]
        refine ⟨fun x is => more x (hspec_c.1 x is), fun none_ x => ?_⟩
        have empty := hspec_c.2 none_
        show ((hostConfigTaking cfg asked).local4 x || (view.takenFrom4 a b).names4 x) = false
        rw [empty x, Bool.false_or, TakenAddress.names4]
        cases is : (view.takenFrom4 a b).v4 with
        | none => rfl
        | some q4 =>
          obtain ⟨y, held⟩ := holder (by rw [is]; rfl)
          have := empty (natBytes 4 y.toNat)
          change (cfg.local4 _ || asked.names4 _) = false at this
          rw [held] at this; cases this
      · rename_i near
        rw [ite_eq_right near]; exact hspec_c
    · refine more _ (hown_c ?_)
      have either : ((hostConfigTaking cfg asked).local4 (natBytes 4 x.toNat) ||
        (view.takenFrom4 a b).names4 (natBytes 4 x.toNat)) = true := own
      rcases (Bool.or_eq_true _ _).mp either with mine | named
      · exact ⟨x, mine⟩
      · obtain ⟨y, held⟩ := holder (by
          unfold TakenAddress.names4 at named
          cases is : (view.takenFrom4 a b).v4 with
          | none => rw [is] at named; cases named
          | some _ => rfl)
        exact ⟨y, by show (cfg.local4 _ || _) = true; rw [held]; rfl⟩
  have none0 : view.takenFrom4 0#u32 0#u32 = {} ∨
      source4 ((payload4 w).drop 8) = natBytes 4 (0#u32).val ∧ v4Dst ((payload4 w).drop 8) = (0#u32).val := by
    refine .inl ?_
    have no : unicastSource4 0#u32 = false := by decide
    unfold IpAdmissionView.takenFrom4 IpAdmissionView.takes4
    rw [no]; simp
  -- Nothing happens: the two ways to say so.
  have hkept : ∀ (a b : U32), (view.takenFrom4 a b = {} ∨
        source4 ((payload4 w).drop 8) = natBytes 4 a.val ∧ v4Dst ((payload4 w).drop 8) = b.val) → ∀ (act : Icmp4Action), v4.handle_redirect mem s.host sender msg = ok s.host →
      (Answer4 (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) ipChoices t q.paths w link act [] q.paths ∨
        (asked ≠ {} ∨ view.takenFrom4 a b ≠ {}) ∧ act = .discard ∧ q.paths = q.paths ∧ ∃ gw : U32, gw.val = be32 (payload4 w) 4 ∧
          ¬ ∃ l, cfg.local4 l = true ∧ sameNet4 cfg l (natBytes 4 gw.val) = true) →
      RoutedRedirectTaken (times := times) c e4 e6 r4 r6 g4 g6 s q t w link sender msg asked := fun a b tie act run answer =>
    ⟨s.host, act, q.paths, q.owed, a, b, run, rfl, rfl, tie, answer, hinv, reroutedTaking_refl _ _ _ _ _ _, hns,
      fun _ there _ => there⟩
  have hdiscard : ∀ (a b : U32), (∃ e, Icmp4HasError d_m.payload e) →
      Answer4 (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) ipChoices t q.paths w link .discard [] q.paths :=
    fun _ _ ⟨e, he⟩ => ⟨fun _ => ⟨d_m, hdm, fun no => (no e he).elim, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have hanswer : ∀ (a b : U32) (act : Icmp4Action) (paths : HostPaths) (code : U8) (gw : U32),
      icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) →
      (act = .discard ∧ paths = q.paths ∧ ((quotedProtocol ((payload4 w).drop 8) = none ∨ 3 < code.val) ∨
          ¬ FirstHop (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) q.paths
            ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
              v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 d_m.header.src.toNat) ∨
          ¬ ∃ l, (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)).local4 l = true ∧
            sameNet4 (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) l (natBytes 4 gw.bv.toNat) = true) ∨
        act = .updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3) ∧
          code.val ≤ 3 ∧ quotedProtocol ((payload4 w).drop 8) ≠ none ∧
          RedirectReceived4 (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) q.paths (source4 w)
            ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
              v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 gw.bv.toNat) paths) →
      (∀ e, ¬ Icmp4HasError d_m.payload e) →
      Answer4 (wide (selectRoute4 r4 b s.host.now) (view.takenFrom4 a b)) ipChoices t q.paths w link act [] paths := by
    intro a b act paths code gw meaning why clean
    obtain ⟨specOk, ownOk⟩ := hspecs (selectRoute4 r4 b s.host.now) a b
    refine ⟨fun _ => ⟨d_m, hdm, fun _ => Answer4ResponseFields.spec (now := t) {
      x := _, dest_spec := spec_c, meaning := meaning, spec_dest := specOk, frag_reply := false
      received_at := none, transmitted_at := none, received_clock := 0, transmitted_clock := 0
      allowed := ⟨ownOk, hdst_c, meaning, ?_⟩, outcome := ?_ }, fun ⟨e, he⟩ => (clean e he).elim⟩,
      fun no => (no (hia_ok _ _)).elim⟩
    · rcases why with ⟨rfl, _, quote | hop | net⟩ | ⟨rfl, small, quote, _⟩
      · exact .inr (.inr ⟨quote.imp id fun h => by simpa using h, rfl⟩)
      · exact .inr (.inl ⟨.inr hop, rfl⟩)
      · exact .inr (.inl ⟨.inl net, rfl⟩)
      · exact .inl ⟨by simpa using small, quote, rfl⟩
    · rcases why with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, received⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, received⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · have hlt28_m : msg.length < 28 := by scalar_tac
    refine hkept 0#u32 0#u32 none0 _ (by unfold v4.handle_redirect; simp [hlt28]) (.inl (hdiscard _ _ ⟨.shortQuote, ?_⟩))
    rw [hdm_pay]
    unfold Icmp4HasError icmpType; dsimp only
    have hq_len : ((payload4 w).drop 8).length = msg.length - 8 := by rw [List.length_drop, hmlen]
    rw [ht5]; refine ⟨by decide, by omega, ?_⟩
    simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
    rw [hq_len]; exact lt_of_lt_of_le (by omega) (le_max_left 20 _)
  have hge28 : 28 ≤ msg.length := by scalar_tac
  obtain ⟨code, hcode, hcodev⟩ := slice_idx_ok msg 1#usize 1 rfl (by omega)
  have hcode_b : byteAt (payload4 w) 1 = code.val := by rw [hbyte 1 (by omega), hcodev]
  have hmean5_raw : icmp4Meaning d_m.payload = some (.redirect code.bv (BitVec.ofNat 32 (be32 (payload4 w) 4)) ((payload4 w).drop 8)) := by
    rw [hdm_pay]; unfold icmp4Meaning icmp4MinLength icmpType icmpCode; rw [ht5, hcode_b]
    rw [(BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt code)]; rfl) : BitVec.ofNat 8 code.val = code.bv)]
    simp [show ¬ (payload4 w).length < 8 by omega]
  by_cases hcode3 : code > 3#u8
  · have hcgt3 : 3 < code.val := by scalar_tac
    have run : v4.handle_redirect mem s.host sender msg = ok s.host := by
      unfold v4.handle_redirect; simp only [hlt28, hcode, hcode3, ↓reduceIte, bind_ok]
    by_cases bad : ∃ e, Icmp4HasError d_m.payload e
    · exact hkept 0#u32 0#u32 none0 _ run (.inl (hdiscard _ _ bad))
    · obtain ⟨gw, gwIs⟩ : ∃ gw : U32, gw.bv = BitVec.ofNat 32 (be32 (payload4 w) 4) := ⟨⟨_⟩, rfl⟩
      exact hkept 0#u32 0#u32 none0 _ run (.inl (hanswer _ _ .discard q.paths code gw (by rw [gwIs]; exact hmean5_raw)
        (.inl ⟨rfl, rfl, .inl (.inr hcgt3)⟩) fun e he => bad ⟨e, he⟩))
  have hcode_le3 : code.val ≤ 3 := by scalar_tac
  obtain ⟨g0, g1, g2, g3, hg0, hg1, hg2, hg3, hgw_val⟩ := slice_be32_ok msg hmsg 4#usize 5#usize 6#usize 7#usize 4 rfl rfl rfl rfl (by omega)
  let gw : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [g0, g1, g2, g3])
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) msg { start := 8#usize } ⦃ sl =>
        sl.val = msg.val.drop 8 ∧ sl.length = msg.length - 8 ⦄ by step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by rw [hqs_eq, ← hmsg, wire_drop]
  have hqs_20 : 20 ≤ qs.length := by omega
  have hqs_byte : ∀ i (hi : i < qs.length), byteAt ((payload4 w).drop 8) i =
      (qs.val[i]'(by simpa [Slice.length] using hi)).val :=
    fun i hi => by rw [← hqs_w, byteAt_wire qs.val i (by simpa [Slice.length] using hi)]
  obtain ⟨qb0, hqb0, hqb0v⟩ := slice_idx_ok qs 0#usize 0 rfl (by omega)
  obtain ⟨qver, hqver, hqverv⟩ := ok_of_spec (show qb0 >>> 4#i32 ⦃ v => v.val = qb0.val >>> 4 ⦄ by step as ⟨v, hv, _⟩; exact hv)
  have hqver_w : qver.val = v4Version ((payload4 w).drop 8) := by
    rw [hqverv, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_w : (qb0 &&& 15#u8).val = v4Ihl ((payload4 w).drop 8) := by
    rw [UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    unfold v4Ihl; rw [hqs_byte 0 (by omega), hqb0v]
  have hqihl_lt16 : (UScalar.cast .Usize (qb0 &&& 15#u8) : Usize).val < 16 := by
    rw [U8.cast_Usize_val_eq, hqihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨qhl, hqhl, hqhlv⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (qb0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  have hqhl_w : qhl.val = v4HeaderLen ((payload4 w).drop 8) := by rw [hqhlv, U8.cast_Usize_val_eq, hqihl_w]; rfl
  have hq_len_w : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  have hmean5 : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)) := by
    rw [hmean5_raw, ← hgw_val, (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt gw)]; rfl) : BitVec.ofNat 32 gw.val = gw.bv)]
  let redirTail : U32 → U32 → U8 → Result (StackHost R MB) := fun qsrc qdst qtos => do
    let o ← Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now
    match o with
    | none => ok s.host
    | some hop =>
      if hop != sender then ok s.host else do
        let i21 ← redirStage1 mem s.host qsrc qdst qtos; let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
        ok { s.host with
          last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
          redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw }
  let redirBody : Result (StackHost R MB) := do
    let b ← v4.on_arrival_net mem s.host gw
    if b then
      let i13a ← gw >>> 24#i32
      let i14a ← gw >>> 28#i32
      if (i13a = 0#u32) || (i14a = 14#u32) then ok s.host else
        let b2 ← v4.broadcast_hop4 mem s.host gw
        if b2 then ok s.host else
          let q_tos ← Slice.index_usize qs 1#usize
          let i13 ← Slice.index_usize qs 12#usize; let i14 ← Slice.index_usize qs 13#usize; let i15 ← Slice.index_usize qs 14#usize; let i16 ← Slice.index_usize qs 15#usize
          let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
          let i17 ← Slice.index_usize qs 16#usize; let i18 ← Slice.index_usize qs 17#usize; let i19 ← Slice.index_usize qs 18#usize; let i20 ← Slice.index_usize qs 19#usize
          let q_dst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i17, i18, i19, i20]))
          let b1 ← Host.is_direct4 mem s.host q_src q_dst; if b1 then ok s.host else redirTail q_src q_dst q_tos
    else ok s.host
  have hpre_eq : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host else redirBody) := by
    unfold v4.handle_redirect
    simp only [hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw, redirBody, redirTail]; rfl
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · have hrun0 : v4.handle_redirect mem s.host sender msg = ok s.host := by rw [hpre_eq]; simp only [hbadq, ↓reduceIte]
    have badQuote (quote : quotedProtocol ((payload4 w).drop 8) = none) :
        RoutedRedirectTaken (times := times) c e4 e6 r4 r6 g4 g6 s q t w link sender msg asked := by
      by_cases bad : ∃ e, Icmp4HasError d_m.payload e
      · exact hkept 0#u32 0#u32 none0 _ hrun0 (.inl (hdiscard _ _ bad))
      · exact hkept 0#u32 0#u32 none0 _ hrun0 (.inl (hanswer _ _ .discard q.paths code gw hmean5
          (.inl ⟨rfl, rfl, .inl (.inl quote)⟩) fun e he => bad ⟨e, he⟩))
    simp only [Bool.or_eq_true] at hbadq
    rcases hbadq with ((h1 | h2) | h3) | h4
    · exfalso; have : qs.length < 20 := by scalar_tac
      omega
    · have hne4 : v4Version ((payload4 w).drop 8) ≠ 4 := fun h => by
        have : qver = 4#u8 := UScalar.eq_of_val_eq (by rw [hqver_w, h]; rfl); simp [this] at h2
      exact badQuote (by unfold quotedProtocol; simp [hne4])
    · have hlt5 : v4Ihl ((payload4 w).drop 8) < 5 := by have : (qb0 &&& 15#u8).val < 5 := by scalar_tac
                                                        omega
      exact badQuote (by unfold quotedProtocol; simp [show ¬ v4Ihl ((payload4 w).drop 8) ≥ 5 by omega])
    · have hlt_hl : ((payload4 w).drop 8).length < v4HeaderLen ((payload4 w).drop 8) := by have : qs.length < qhl.val := by scalar_tac
                                                                                           omega
      refine hkept 0#u32 0#u32 none0 _ hrun0 (.inl (hdiscard _ _ ⟨.shortQuote, ?_⟩))
      rw [hdm_pay]; unfold Icmp4HasError icmpType; dsimp only; rw [ht5]; refine ⟨by decide, by omega, ?_⟩
      simp only [show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte]
      exact lt_of_lt_of_le hlt_hl (le_max_right 20 _)
  have hbadq_f : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = false :=
    Bool.eq_false_iff.mpr hbadq
  simp only [Bool.or_eq_true, not_or] at hbadq
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : qver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbadq.1.1.2); rw [← hqver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by have : ¬ (qb0 &&& 15#u8).val < 5 := fun h => hbadq.1.2 (by scalar_tac); omega
  have hqp_some : quotedProtocol ((payload4 w).drop 8) ≠ none := by
    unfold quotedProtocol; have hc1 : ((payload4 w).drop 8).length ≥ 20 := by omega
    simp only [hc1, hv4_q, hihl5_q, and_self, ↓reduceIte]; intro h; cases h
  have hno_err : ∀ e, ¬ Icmp4HasError d_m.payload e := by
    intro e he; rw [hdm_pay] at he
    have hhl_le_q : v4HeaderLen ((payload4 w).drop 8) ≤ ((payload4 w).drop 8).length := by
      have : ¬ qs.length < qhl.val := fun h => hbadq.2 (decide_eq_true (by simpa [Slice.len_val] using h))
      omega
    cases e with
    | truncated => unfold Icmp4HasError icmpType at he; rw [ht5, hmlen, show icmp4MinLength 5 = 8 by decide] at he; omega
    | badChecksum => exact he.2 hcv
    | trailingOctets => unfold Icmp4HasError icmp4FixedLength icmpType at he; rw [ht5] at he; simp at he
    | undefinedCode => unfold Icmp4HasError icmp4CodeZeroTypes icmpType at he; rw [ht5] at he; simp at he
    | shortQuote =>
      unfold Icmp4HasError icmpType at he
      simp only [ht5, show ¬ (5 = 12 ∧ icmpCode (payload4 w) = 0 ∧ byteAt (payload4 w) 4 = 0 ∧ v4Ihl ((payload4 w).drop 8) = 4) by omega, ↓reduceIte] at he
      omega
  -- From here every answer is the update, or says that the sender is not the first hop.
  obtain ⟨qtos, hqtos, hqtosv⟩ := slice_idx_ok qs 1#usize 1 rfl (by omega)
  obtain ⟨s0, s1, s2, s3, hs0, hs1, hs2, hs3, hqsrc_be⟩ := slice_be32_ok qs hqs_w 12#usize 13#usize 14#usize 15#usize 12 rfl rfl rfl rfl (by omega)
  obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, hqdst_be⟩ := slice_be32_ok qs hqs_w 16#usize 17#usize 18#usize 19#usize 16 rfl rfl rfl rfl (by omega)
  let qsrc : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [s0, s1, s2, s3])
  let qdst : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [d0, d1, d2, d3])
  have hqtos_w : v4Tos ((payload4 w).drop 8) = qtos.val := by unfold v4Tos; rw [hqs_byte 1 (by omega), hqtosv]
  have hqsrc_w : source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val := source4_eq_natBytes_of_be32 (by omega) hqsrc_be
  have hqdst_v : v4Dst ((payload4 w).drop 8) = qdst.val := hqdst_be.symm
  have hqdst_bv : (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat = qdst.val := by
    rw [hqdst_v, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt qdst)]
  let kq : PathKey := redirectPathKey qsrc qdst qtos
  let sg := selectRoute4 r4 qdst s.host.now
  let quoted := view.takenFrom4 qsrc qdst
  have quotedFree : ∀ d, quoted.v4 = some d → cfg.local4 (natBytes 4 d.val) = false := by
    intro d is
    simp only [quoted] at is
    unfold IpAdmissionView.takenFrom4 at is
    split at is
    · rename_i both
      obtain rfl := Option.some.inj is
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
      refine Bool.eq_false_iff.mpr fun held => ?_
      rw [local4_hostOf_iff] at held
      obtain ⟨e, inside, same_⟩ := held
      have holds : view.holds4 qsrc = true := by
        unfold IpAdmissionView.holds4
        rw [show view.addresses4 = e4 from viewAddrs, List.any_eq_true]
        exact ⟨e, inside, decide_eq_true (UScalar.eq_of_val_eq same_)⟩
      rw [holds] at both; cases both.2
    · cases is
  have freeStatic : ∀ d, asked.v4 = some d → (hostConfigWithStatic cfg sg none).local4 (natBytes 4 d.val) = false := free
  have keyIs : (⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
      v4Tos ((payload4 w).drop 8)⟩ : PathKey) = ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ := by
    rw [hqsrc_w, hqdst_bv, hqtos_w]
  have gwIs : natBytes 4 gw.bv.toNat = natBytes 4 gw.val := by rw [UScalar.bv_toNat]
  -- On-link at the wider host, the Redirect is not acceptable there, and any outcome is allowed.
  have update : ∀ paths, (paths = q.paths ∨ Redirected q.paths (source4 w) kq (natBytes 4 gw.val) paths) →
      (direct4 (wide sg quoted) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = true ∨ bcastHop4 e4 gw = true ∨
        (gw.val / 2 ^ 24 = 0 ∨ gw.val / 2 ^ 28 = 14) ∨ Redirected q.paths (source4 w) kq (natBytes 4 gw.val) paths) →
      Answer4 (wide sg quoted) ipChoices t q.paths w link
        (.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3)) []
        paths := by
    intro paths either why
    refine hanswer qsrc qdst _ paths code gw hmean5 (.inr ⟨rfl, hcode_le3, hqp_some, ?_⟩) hno_err
    rw [keyIs, gwIs]
    refine ⟨fun acceptable => ?_, fun _ => either⟩
    rcases why with near | wideGateway | low | done
    · have far := acceptable.2.2.1
      change direct4 (wide sg quoted) _ _ = false at far
      rw [near] at far; cases far
    · have far := acceptable.2.2.1
      have legal := acceptable.2.2.2.2.1
      have heldFar : direct4 cfg (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false := by
        refine Bool.eq_false_iff.mpr fun near => ?_
        have one : direct4 (hostConfigTaking (hostConfigWithStatic cfg sg none) quoted) (natBytes 4 qsrc.val)
            (natBytes 4 qdst.val) = true := by
          have := direct4_redirectHost (cfg := hostConfigWithStatic cfg sg none) (asked := quoted) (quoted := {})
            (source := natBytes 4 qsrc.val) (destination := natBytes 4 qdst.val) (fun d is => ?_)
            (by rw [hostConfigTaking_none]; exact near)
          · unfold redirectHost at this; rw [hostConfigTaking_none] at this; exact this
          · exact quotedFree d is
        have := direct4_redirectHost freeStatic one
        change direct4 (wide sg quoted) _ _ = false at far
        rw [show direct4 (wide sg quoted) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = true from this] at far; cases far
      have quiet := bcastHop4_false_of_legal (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6)
        (k := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩) (g := gw) legal rfl heldFar
      rw [quiet] at wideGateway; cases wideGateway
    · exact absurd acceptable (StackGlue.Redirect.low_gateway_unacceptable (by scalar_tac) low)
    · exact done
  have quoteIs : view.takenFrom4 qsrc qdst = {} ∨
      source4 ((payload4 w).drop 8) = natBytes 4 qsrc.val ∧ v4Dst ((payload4 w).drop 8) = qdst.val :=
    .inr ⟨hqsrc_w, hqdst_v⟩
  have keepPath : ∀ act, v4.handle_redirect mem s.host sender msg = ok s.host →
      Answer4 (wide sg quoted) ipChoices t q.paths w link act [] q.paths →
      RoutedRedirectTaken (times := times) c e4 e6 r4 r6 g4 g6 s q t w link sender msg asked :=
    fun act run answer => hkept qsrc qdst quoteIs act run (.inl answer)
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    have run : v4.handle_redirect mem s.host sender msg = ok s.host := by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon]
    by_cases plain : asked = {} ∧ view.takenFrom4 qsrc qdst = {}
    · refine keepPath .discard run (hanswer qsrc qdst .discard q.paths code gw hmean5 (.inl ⟨rfl, rfl, .inr (.inr ?_)⟩) hno_err)
      dsimp only [wide]
      rw [plain.1, plain.2, redirectHost_none, UScalar.bv_toNat]
      exact hbon_spec rfl
    · exact hkept qsrc qdst quoteIs .discard run (.inr ⟨not_and_or.mp plain, rfl, rfl, gw, hgw_val, hbon_spec rfl⟩)
  | true =>
  obtain ⟨top, htop, htopv⟩ := ok_of_spec (show gw >>> 24#i32 ⦃ v => v.val = gw.val >>> 24 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  obtain ⟨nib, hnib, hnibv⟩ := ok_of_spec (show gw >>> 28#i32 ⦃ v => v.val = gw.val >>> 28 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  by_cases hlow : top = 0#u32 ∨ nib = 14#u32
  · have low : gw.val / 2 ^ 24 = 0 ∨ gw.val / 2 ^ 28 = 14 := by
      rw [Nat.shiftRight_eq_div_pow] at htopv hnibv
      rcases hlow with h | h <;> subst h
      · exact .inl (by rw [← htopv]; rfl)
      · exact .inr (by rw [← hnibv]; rfl)
    exact keepPath _ (by rcases hlow with h | h <;> simp [hpre_eq, redirBody, hbon, htop, hnib, h])
      (update q.paths (.inl rfl) (.inr (.inr (.inl low))))
  simp only [not_or] at hlow
  obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
  rw [hs4eq] at hbb_eq
  cases bb with
  | true =>
    exact keepPath _ (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon, htop, hnib, hbb]) (update q.paths (.inl rfl) (.inr (.inl hbb_eq.symm)))
  | false =>
  have hgw_nb : bcastHop4 e4 gw = false := hbb_eq.symm
  obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec (is_direct4_taken_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst
    (reads.takes4_run qsrc))
  rw [hinv.stored, hs4eq] at hbdir_eq
  replace hbdir_eq : bdir = (direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) ||
      (view.takes4 qsrc && takenDirect4 e4 qsrc qdst)) := hbdir_eq
  have hstep_dir : v4.handle_redirect mem s.host sender msg = if bdir then ok s.host else redirTail qsrc qdst qtos := by
    rw [hpre_eq, hbadq_f]; simp only [Bool.false_eq_true, ↓reduceIte, redirBody, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hqtos, hs0, hs1, hs2, hs3,
      hd0, hd1, hd2, hd3, hbdir, lift, bind_ok, qsrc, qdst]
  -- What is on-link natively is on-link at the wider host.
  have offLink : direct4 (wide sg quoted) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = false →
      bdir = false ∧ ∀ hop, FirstHop (wide sg quoted) q.paths
        ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ hop ↔
        ∃ next, view.nextHop4 s.host.now qsrc qdst qtos = some next ∧ hop = natBytes 4 next.val := by
    intro far
    have near : ¬ direct4 (wide sg quoted) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) = true := by rw [far]; simp
    have oneFar : direct4 (hostConfigTaking (hostConfigWithStatic cfg sg none) quoted) (natBytes 4 qsrc.val)
        (natBytes 4 qdst.val) = false :=
      Bool.eq_false_iff.mpr fun one => near (direct4_redirectHost freeStatic one)
    have nativeFar : bdir = false := by
      refine Bool.eq_false_iff.mpr fun yes => ?_
      rw [yes] at hbdir_eq
      rcases (Bool.or_eq_true _ _).mp hbdir_eq.symm with held | taken
      · have := direct4_redirectHost (cfg := hostConfigWithStatic cfg sg none) (asked := quoted) (quoted := {})
          (source := natBytes 4 qsrc.val) (destination := natBytes 4 qdst.val) (fun d is => quotedFree d is)
          (by rw [hostConfigTaking_none]; exact held)
        unfold redirectHost at this; rw [hostConfigTaking_none] at this
        rw [oneFar] at this; cases this
      · simp only [Bool.and_eq_true] at taken
        have nothold : view.holds4 qsrc = false := by
          have net := taken.2
          unfold takenDirect4 at net
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at net
          unfold IpAdmissionView.holds4
          rw [show view.addresses4 = e4 from viewAddrs]
          exact net.1
        have is : quoted = { v4 := some qsrc, connected := true } := by
          show view.takenFrom4 qsrc qdst = _
          unfold IpAdmissionView.takenFrom4
          rw [taken.1, nothold, show view.addresses4 = e4 from viewAddrs, taken.2]; rfl
        rw [is, direct4_takingSource] at oneFar
        simp at oneFar
    have hopIs : ∀ hop, FirstHop (wide sg quoted) q.paths ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ hop ↔
        ∃ next, view.nextHop4 s.host.now qsrc qdst qtos = some next ∧ hop = natBytes 4 next.val := by
      intro hop
      have heldIff := firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6)
        hinv.paths hinv.redirUsable hns sg (fun empty => by show selectRoute4 r4 _ _ = none; rw [empty]; rfl)
        qsrc qdst qtos hop
      have takenIff := nextHop4_firstHop_within (view := view) (e6 := e6) (g4 := g4) (g6 := g6) (clock := s.host.now)
        (paths := q.paths) (hop := hop) (source := qsrc) (destination := qdst) (tos := qtos)
        viewCfg viewAddrs viewRoutes (by rw [reads.redirect4]; exact heldIff)
      exact (firstHop_redirectHost freeStatic far).trans takenIff
    exact ⟨nativeFar, hopIs⟩
  have hnh_at : Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now = ok (view.nextHop4 s.host.now qsrc qdst qtos) :=
    reads.next_hop4_run _ _ _ _
  have srcIs : natBytes 4 d_m.header.src.toNat = natBytes 4 sender.val := by
    rw [hdm_src, hsrc_nb, addr4_natBytes sender, UScalar.bv_toNat]
  have letGo : (bdir = true ∨ view.nextHop4 s.host.now qsrc qdst qtos ≠ some sender) →
      v4.handle_redirect mem s.host sender msg = ok s.host →
      RoutedRedirectTaken (times := times) c e4 e6 r4 r6 g4 g6 s q t w link sender msg asked := fun why run => by
    cases near : direct4 (wide sg quoted) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) with
    | true => exact keepPath _ run (update q.paths (.inl rfl) (.inl near))
    | false =>
      obtain ⟨nativeFar, hopIs⟩ := offLink near
      have other := why.resolve_left (by rw [nativeFar]; simp)
      refine keepPath .discard run (hanswer qsrc qdst .discard q.paths code gw hmean5 (.inl ⟨rfl, rfl, .inr (.inl ?_)⟩) hno_err)
      rw [keyIs, srcIs]
      intro first
      obtain ⟨next, is, same_⟩ := (hopIs _).mp first
      rw [UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) same_)] at other
      exact other is
  cases bdir with
  | true => exact letGo (.inl rfl) (by rw [hstep_dir]; rfl)
  | false =>
  cases hhop : view.nextHop4 s.host.now qsrc qdst qtos with
  | none => exact letGo (.inr (by rw [hhop]; simp)) (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, bind_ok])
  | some hop =>
  by_cases hne : hop != sender
  · exact letGo (.inr (by rw [hhop]; simp [bne_iff_ne.mp hne]))
      (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok])
  -- The sender is the first hop: the Redirect is followed.
  have senderIs : hop = sender := by by_contra h; exact hne (bne_iff_ne.mpr h)
  subst senderIs
  let kold : PathKey := redirectPathKey s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
  let hNoRedir : StackHost R MB := { s.host with redirect4_set := false }
  let view0 : IpAdmissionView := { view with redirect4 := none }
  have reads0 : IpAdmissionReads mem hNoRedir view0 :=
    ⟨reads.config, reads.stored, by simp [view0, hNoRedir, redirOf], reads.addresses4, reads.addresses6, reads.routes4,
      reads.routes6⟩
  -- The messages of a path that another Redirect held go back to that path's own first hop.
  obtain ⟨i21, owed1, hi21, hc21, hsz21, howes21, hwire21, hback⟩ : ∃ (i21 : _) (owed1 : _),
      redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧ i21.count = s.host.icmp.count ∧ i21.size = s.host.icmp.size ∧
      Owes mem i21 owed1 ∧ (∀ f ∈ owed1, f.bytes.length ≤ c.mtu.val ∧ f.tos = 0) ∧
      (owed1 = q.owed ∨ ∃ back : U32,
        ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) ∧
        view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back ∧
        owed1 = q.owed.map (rerouteFrame kold (natBytes 4 back.val))) := by
    by_cases hrep : (s.host.redirect4_set &&
        (((s.host.redirect4_src != qsrc) || (s.host.redirect4_dst != qdst)) || (s.host.redirect4_tos != qtos))) = true
    · have hst1 : redirStage1 mem s.host qsrc qdst qtos = (do
          let o ← Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos s.host.now
          match o with
          | none => ok s.host.icmp
          | some back => icmp.Icmp.reroute4 mem s.host.icmp s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos back) := by
        unfold redirStage1; simp only [hrep, ↓reduceIte]; rfl
      have run0 : Host.next_hop4_for_at mem hNoRedir s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
          s.host.now = ok (view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos) :=
        reads0.next_hop4_run _ _ _ _
      have apart : ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) := by
        rintro ⟨h1, h2, h3⟩
        rw [h1, h2, h3] at hrep; simp at hrep
      cases ho1 : view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos with
      | none => exact ⟨s.host.icmp, q.owed, by rw [hst1, run0, ho1, bind_ok], rfl, rfl, hinv.owed, hinv.owedWire, .inl rfl⟩
      | some back =>
        obtain ⟨i21, hr1⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed s.host.redirect4_src s.host.redirect4_dst
          s.host.redirect4_tos back hinv.owed hinv.icmpCountHalf
        exact ⟨i21, q.owed.map (rerouteFrame kold (natBytes 4 back.val)), by rw [hst1, run0, ho1, bind_ok]; exact hr1.run,
          hr1.count_eq, hr1.size_eq, hr1.owes, fun f' hf' => by
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
            exact ⟨by rw [rerouteFrame_bytes]; exact (hinv.owedWire f hf).1,
              by rw [rerouteFrame_tos]; exact (hinv.owedWire f hf).2⟩, .inr ⟨back, apart, rfl, rfl⟩⟩
    · exact ⟨s.host.icmp, q.owed, by unfold redirStage1; simp [Bool.eq_false_iff.mpr hrep], rfl, rfl, hinv.owed,
        hinv.owedWire, .inl rfl⟩
  obtain ⟨i22, hr2⟩ := reroute4_spec mem hinv.memLaws i21 owed1 qsrc qdst qtos gw howes21 (by rw [hc21]; exact hinv.icmpCountHalf)
  let h' : StackHost R MB := { s.host with
    last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
    redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw }
  let st' : HostPaths := routedRedirectPaths q.paths kq gw
  let owed' : List StackBoundary.Frame := owed1.map (rerouteFrame kq (natBytes 4 gw.val))
  have hp' : ConfiguredPaths c (redirOf h') st' := by
    refine ⟨hinv.paths.failed, hinv.paths.learned, ?_, ?_, ?_⟩
    · intro e he v6; simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
      rcases he with rfl | ⟨horig, _⟩
      · cases v6
      · exact hinv.paths.entries6 e horig v6
    · intro e he v4; simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
      rcases he with rfl | ⟨_, hv6⟩
      · exact Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩
      · rw [hv6] at v4; cases v4
    · intro rs rd rt rg hro; simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
      obtain ⟨rfl, rfl, rfl, rfl⟩ : qsrc = rs ∧ qdst = rd ∧ qtos = rt ∧ gw = rg :=
        ⟨congrArg Prod.fst hro, congrArg (fun x => x.2.1) hro, congrArg (fun x => x.2.2.1) hro, congrArg (fun x => x.2.2.2) hro⟩
      exact routedRedirectPaths_route_hit q.paths kq gw
  have hno_stale' : NoStaleRoute4 (redirOf h') st' := fun e he hv4 => by
    simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨_, hv6⟩
    · exact ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩
    · rw [hv6] at hv4; cases hv4
  have hinv' : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
    { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl, last4 := fun _ _ hl => by simp [h'] at hl
      last4Redir := fun _ => rfl, redirGateway := fun _ => hgw_nb
      routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩, owed := hr2.owes, paths := hp'
      icmpCountHalf := by show i22.count.val + i22.count.val ≤ _; rw [hr2.count_eq, hc21]; exact hinv.icmpCountHalf
      icmpSizeMtu := by show c.mtu.val ≤ i22.size.val; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMtu
      icmpSizeMax := by show i22.size.val ≤ 65535; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeMax
      owedWire := fun f' hf' => by obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'; exact ⟨by rw [rerouteFrame_bytes]; exact (hwire21 f hf).1, by rw [rerouteFrame_tos]; exact (hwire21 f hf).2⟩
      ringFrozen := by show q.ring = i22.count.val; rw [hr2.count_eq, hc21]; exact hinv.ringFrozen }
  have hred_ok : Redirected q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
    RedirectedFields.spec {
      route_set := routedRedirectPaths_route_hit q.paths kq gw
      routes_from := fun e he => by
        simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
        rcases he with rfl | ⟨hm, _⟩
        · exact Or.inr rfl
        · exact Or.inl hm
      failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
  have followed : v4.handle_redirect mem s.host hop msg = ok h' := by
    rw [hstep_dir]
    simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok]
    rw [hi21, bind_ok, hr2.run, bind_ok]
  -- The first hops after it, from any source.
  let view1 : IpAdmissionView := { view with redirect4 := redirOf h' }
  have firstAfter : ∀ (src dst : U32) (tos : U8) (next : U32), view1.nextHop4 s.host.now src dst tos = some next →
      FirstHop (hostConfigTaking (hostConfigWithStatic cfg (selectRoute4 r4 dst s.host.now) none) (view.takenFrom4 src dst))
        st' ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 next.val) := by
    intro src dst tos next is
    have heldIff := firstHop_hostConfigWithStatic_iff_hop4WithStatic_routed (e6 := e6) (g4 := g4) (g6 := g6) (r4 := r4)
      hp' hinv'.redirUsable (Or.inr hno_stale') (selectRoute4 r4 dst s.host.now)
      (fun empty => by show selectRoute4 r4 _ _ = none; rw [empty]; rfl) src dst tos (natBytes 4 next.val)
    have takenIff := nextHop4_firstHop_within (view := view1) (e6 := e6) (g4 := g4) (g6 := g6) (clock := s.host.now)
      (paths := st') (hop := natBytes 4 next.val) (source := src) (destination := dst) (tos := tos)
      viewCfg viewAddrs viewRoutes heldIff
    exact takenIff.mpr ⟨next, is, rfl⟩
  have apartLink := (Bool.or_eq_false_iff.mp hbdir_eq.symm)
  have newHop : view1.nextHop4 s.host.now qsrc qdst qtos = some gw := by
    unfold IpAdmissionView.nextHop4
    rw [show view1.takes4 qsrc = view.takes4 qsrc from rfl, show view1.addresses4 = e4 from viewAddrs, apartLink.2]
    have far : direct4 (hostOf { c with reassembly_timeout_ms := times.stored } e4 [] [] []) (natBytes 4 qsrc.val)
        (natBytes 4 qdst.val) = false := by
      rw [← direct4_indep _ e4 e6 g4 g6]; exact apartLink.1
    unfold hop4WithStatic
    rw [show view1.config = { c with reassembly_timeout_ms := times.stored } from viewCfg]
    simp [far, view1, redirOf, h', gatewayHop4, hgw_nb]
  have oldHop : ∀ back : U32,
      ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) →
      view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back →
      view1.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back := by
    intro back other is
    rw [← is]
    have other' : ¬ (qsrc = s.host.redirect4_src ∧ qdst = s.host.redirect4_dst ∧ qtos = s.host.redirect4_tos) :=
      fun ⟨h1, h2, h3⟩ => other ⟨h1.symm, h2.symm, h3.symm⟩
    unfold IpAdmissionView.nextHop4 hop4WithStatic
    simp only [view1, view0, redirOf, h', ↓reduceIte, other']
    rfl
  have rerouted : ReroutedTaking cfg r4 view s.host.now st' q.owed owed' := by
    have onNew : ∀ f, OnPath4 f kq → FirstHop (hostConfigTaking (hostConfigWithStatic cfg sg none) quoted) st'
        (Whole.frameKey f) (natBytes 4 gw.val) := fun f on => by
      rw [frameKey_of_onPath4_routed on]; exact firstAfter _ _ _ _ newHop
    rcases hback with same_ | ⟨back, other, is, same_⟩
    · show List.Forall₂ _ q.owed (owed1.map _)
      rw [same_]
      induction q.owed with
      | nil => exact .nil
      | cons f rest ih =>
        refine .cons ⟨rerouteFrame_bytes _ _ _, rerouteFrame_tos _ _ _, ?_⟩ ih
        by_cases on : OnPath4 f kq
        · exact .inr ⟨qsrc, qdst, by rw [rerouteFrame_of _ _ _ on]; exact onNew f on⟩
        · exact .inl (by rw [rerouteFrame_of_not _ _ _ on])
    · show List.Forall₂ _ q.owed (owed1.map _)
      rw [same_]
      induction q.owed with
      | nil => exact .nil
      | cons f rest ih =>
        refine .cons ⟨by rw [rerouteFrame_bytes, rerouteFrame_bytes], by rw [rerouteFrame_tos, rerouteFrame_tos], ?_⟩ ih
        by_cases on2 : OnPath4 (rerouteFrame kold (natBytes 4 back.val) f) kq
        · have on2f : OnPath4 f kq := by unfold OnPath4 at on2 ⊢; rw [rerouteFrame_bytes] at on2; exact on2
          exact .inr ⟨qsrc, qdst, by rw [rerouteFrame_of _ _ _ on2]; exact onNew f on2f⟩
        · rw [rerouteFrame_of_not _ _ _ on2]
          by_cases on1 : OnPath4 f kold
          · refine .inr ⟨s.host.redirect4_src, s.host.redirect4_dst, ?_⟩
            rw [rerouteFrame_of _ _ _ on1, frameKey_of_onPath4_routed on1]
            exact firstAfter _ _ _ _ (oldHop back other is)
          · exact .inl (by rw [rerouteFrame_of_not _ _ _ on1])
  exact ⟨h', _, st', owed', qsrc, qdst, followed, rfl, rfl, quoteIs, .inl (update st' (.inr hred_ok) (.inr (.inr (.inr hred_ok)))), hinv',
    rerouted, .inr hno_stale', fun e there six => by
      simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at there
      rcases there with rfl | ⟨old, _⟩
      · cases six
      · exact old⟩

#print axioms native_v4_redirect_taking

end StackGlue.Poll
