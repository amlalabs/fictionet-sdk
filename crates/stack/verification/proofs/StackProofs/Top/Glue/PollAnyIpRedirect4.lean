import StackProofs.Top.Glue.PollAnyIpRedirect4Model
import StackProofs.Top.Glue.PollAnyIpNextHopWithin4
import StackProofs.Top.Glue.PollAnyIpV4Arrival
import IpLayer.Top.Admission.Taken4AsHeld
import StackProofs.Top.Glue.PollAnyIpV4ArrivalHost
import StackProofs.Top.Glue.PollNativeRoutedV4Redirect
import IpLayer.Top.Reroute4

/-! # An IPv4 Redirect, with `any_ip` on or off

Native code follows exactly the Redirects that are acceptable for the host that counts the
addresses it only takes in (`redirectHost_acceptable`), and every other one changes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble IpLayerV4 IpLayerReroute IpLayerRedirect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole Machines Machines.Calls
open StackEffect.Tx (ipMem)
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

/-- Each owed message as it was, or with the first hop the host has at `clock` from that
message's own source, held or taken in. The rest of a datagram that has begun to leave stays as it was. -/
def ReroutedTaking (cfg : HostConfig) (r4 : List routes.Route4) (view : IpAdmissionView) (clock : U64)
    (paths : HostPaths) (owed owed' : List StackBoundary.Frame) : Prop :=
  ∃ others, owed' = owed.takeWhile laterFragment ++ others ∧ List.Forall₂ (fun f f' => f'.bytes = f.bytes ∧ f'.tos = f.tos ∧
      (f'.nextHop = f.nextHop ∨
    ∃ src dst : U32, FirstHop (hostConfigTaking (hostConfigWithStatic cfg (selectRoute4 r4 dst clock) none)
      (view.takenFrom4 src dst)) paths (Whole.frameKey f) f'.nextHop)) (owed.dropWhile laterFragment) others

theorem reroutedTaking_refl (cfg : HostConfig) (r4 : List routes.Route4) (view : IpAdmissionView) (clock : U64)
    (paths : HostPaths) (owed : List StackBoundary.Frame) : ReroutedTaking cfg r4 view clock paths owed owed :=
  ⟨_, List.takeWhile_append_dropWhile.symm, List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, .inl rfl⟩⟩

/-- The addresses that the event of the Redirect `w` counts, read from the host: `asked` for the
datagram itself, and the quoted source and destination and the gateway when it only takes them in. -/
def _root_.IpLayerTop.IpAdmissionView.redirectTaking (view : IpAdmissionView) (arrived : U64) (asked : TakenAddress) (w : List UInt8) :
    RedirectTaking :=
  let quote := (payload4 w).drop 8
  { arrived, asked
    quoted := if quotedProtocol quote = none ∨ bcast4 view.addresses4 (wireSource4 quote) = true then {}
      else view.takenFrom4 (wireSource4 quote) (wireDestination4 quote)
    destination := view.takenFrom4 (wireDestination4 quote) (wireDestination4 quote)
    gateway := view.takenFrom4 (redirectGateway4 w) (redirectGateway4 w) }

/-- What `v4.handle_redirect` did, as a step of the host that counts `asked`, the address the
Redirect came to, and the quoted source and destination and the gateway when it takes them in at
the stored clock. -/
def RoutedRedirectTaken (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState im) (q : Whole.State) (t : Nat) (w : List UInt8)
    (link : StackBoundary.LinkCast) (sender : U32) (msg : Slice U8) (arrived : U64) (asked : TakenAddress) : Prop :=
  ∃ (h' : StackHost im) (act : Icmp4Action) (paths : HostPaths) (owed : List StackBoundary.Frame),
    v4.handle_redirect (ipMem im) s.host sender msg = ok h' ∧ h'.now = s.host.now ∧
    h'.limit.last = s.host.limit.last ∧ h'.ident4 = s.host.ident4 ∧
    Answer4 (redirectHost (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
        (selectRoute4 r4 (wireDestination4 ((payload4 w).drop 8)) s.host.now) none)
      ((ipAdmissionView s.host).redirectTaking arrived asked w)) ipChoices t q.paths q.pmtu4 (emtu4Of (redirectHost (hostConfigWithStatic (hostOf c e4 e6 g4 g6)
        (selectRoute4 r4 (wireDestination4 ((payload4 w).drop 8)) s.host.now) none)
      ((ipAdmissionView s.host).redirectTaking arrived asked w)) q.reassembly_data4 - 20) w link act [] paths ∧
    IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := paths, owed := owed } ∧
    ReroutedTaking (hostOf c e4 e6 g4 g6) r4 (ipAdmissionView s.host) s.host.now paths q.owed owed ∧
    (r4 = [] ∨ NoStaleRoute4 (redirOf h') paths) ∧
    ∀ e ∈ paths.routes, e.key.ipv6 = true → e ∈ q.paths.routes

/-- The destination a wider host delivers the datagram to. -/
theorem specDest_taking {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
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

/-- A host with more addresses of its own, and none of them its first, delivers the datagram to
the same address. -/
theorem specDest_wider {cfg wide : HostConfig} {destination : List UInt8} {spec : Option (List UInt8)}
    (broadcasts : wide.broadcast4 = cfg.broadcast4) (more : ∀ x, cfg.local4 x = true → wide.local4 x = true)
    (first : ∀ x, wide.local4 x = true → cfg.local4 x = true ∨ ∃ y : BitVec 32, cfg.local4 (natBytes 4 y.toNat) = true)
    (choice : SpecDest cfg false destination spec)
    (own : (∃ a, (hostAddresses cfg).ownAddress a) → (hostAddresses cfg).ownAddress (addr4 (spec.getD []))) :
    SpecDest wide false destination spec ∧
      ((∃ a, (hostAddresses wide).ownAddress a) → (hostAddresses wide).ownAddress (addr4 (spec.getD []))) := by
  refine ⟨?_, fun ⟨x, mine⟩ => more _ (own ((first _ mine).elim (fun held => ⟨x, held⟩) id))⟩
  unfold SpecDest at choice ⊢
  have same : broadcastTo4 wide destination = broadcastTo4 cfg destination := by unfold broadcastTo4; rw [broadcasts]
  simp only [Bool.false_eq_true, ↓reduceIte, same] at choice ⊢
  split at choice
  · rename_i far
    rw [ite_eq_left far]
    refine ⟨fun x is => more x (choice.1 x is), fun none_ x => Bool.eq_false_iff.mpr fun mine => ?_⟩
    rcases first x mine with held | ⟨y, held⟩
    · rw [choice.2 none_ x] at held; cases held
    · rw [choice.2 none_ _] at held; cases held
  · rename_i near
    rw [ite_eq_right near]; exact choice

theorem native_v4_redirect_taking
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState im} {q : Whole.State}
    (hinv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s q)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hclean : Clean4 w) (hp1 : v4Protocol w = 1)
    (link : StackBoundary.LinkCast) {asked : TakenAddress}
    (no6 : asked.v6 = none) (plain : asked.v4 = none → asked = {})
    (sent : ∀ d, asked.v4 = some d → (ipAdmissionView s.host).holds4 d = false ∧ (ipAdmissionView s.host).sends4 d = true)
    (haddr : Addressed4 (hostConfigTaking (hostOf c e4 e6 g4 g6) asked) w link)
    (d_m : Ipv4Datagram) (hdm : ipv4Meaning w = some d_m) (hdm_pay : d_m.payload = payload4 w)
    (sender : U32) (hsender : sender.val = v4Src w)
    (msg : Slice U8) (hmsg : wire msg.val = payload4 w)
    (h8 : 8 ≤ msg.length) (hcv : ChecksumVerifies (payload4 w))
    (ht5 : byteAt (payload4 w) 0 = 5) (t : Nat) (arrived : U64) :
    RoutedRedirectTaken c e4 e6 r4 r6 g4 g6 s q t w link sender msg arrived asked := by
  let mem := ipMem im
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  let cfg := hostOf c e4 e6 g4 g6
  let view := ipAdmissionView s.host
  obtain ⟨reads, viewCfg, viewAddrs, viewRoutes⟩ := hinv.reading
  have own (d : U32) : cfg.local4 (natBytes 4 d.val) = view.holds4 d := by
    rw [hostOf_local4, IpAdmissionView.holds4, viewAddrs]
    congr 1
    funext cidr
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h.symm), fun h => by rw [h]⟩
  obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
    specDest_taking no6 plain (fun d is => (own d).trans (sent d is).1) hw.1 haddr hdm
  let sg := selectRoute4 r4 (wireDestination4 ((payload4 w).drop 8)) s.host.now
  let taking := view.redirectTaking arrived asked w
  let wide : HostConfig := redirectHost (hostConfigWithStatic cfg sg none) taking
  have hmlen : (payload4 w).length = msg.length := by rw [← hmsg, wire_length]
  have hbyte : ∀ i (hi : i < msg.length), byteAt (payload4 w) i = (msg.val[i]'(by simpa [Slice.length] using hi)).val :=
    fun i hi => by rw [← hmsg, byteAt_wire msg.val i (by simpa [Slice.length] using hi)]
  have hdm_src : d_m.header.src = addr4 (source4 w) := by
    obtain ⟨d', _, hm⟩ := meaning4_fields w hw hclean.1
    rw [← Option.some.inj (hm.meaning.symm.trans hdm), hm.src_eq]
  have hsrc_nb : source4 w = natBytes 4 sender.val := source4_eq_natBytes_of_be32 (by have := hw.1; omega) hsender
  have hia_ok : IcmpAccepted4 wide w link :=
    ⟨⟨hw, hwh, addressed4_wider (addressed4_wider (addressed4_wider
      (cfg := hostConfigTaking (hostConfigWithStatic cfg sg none) asked) haddr)), hclean⟩, hp1, fun _ => by
      unfold control4; exact ⟨hcv, by rw [hmlen]; exact h8, Or.inl ⟨by unfold icmpError4; rw [ht5]; rfl, by rw [ht5]; decide⟩⟩⟩
  -- What takes an address in holds another, so the choice of the destination stays.
  have holder {a b : U32} (some_ : (view.takenFrom4 a b).v4.isSome = true) :
      ∃ x : BitVec 32, cfg.local4 (natBytes 4 x.toNat) = true := by
    unfold IpAdmissionView.takenFrom4 at some_
    split at some_
    · rename_i both
      simp only [Bool.and_eq_true] at both
      have takes := both.1
      unfold IpAdmissionView.takes4 at takes
      simp only [Bool.and_eq_true] at takes
      have found := takes.2
      cases selected : selectRoute4 view.tried4 a view.stored with
      | none => rw [selected] at found; cases found
      | some router =>
        rw [selected] at found
        exact ⟨router.bv, by rw [UScalar.bv_toNat, own]; exact found⟩
    · cases some_
  have named {taken : TakenAddress} {x : List UInt8} (is : taken.names4 x = true) : taken.v4.isSome = true := by
    unfold TakenAddress.names4 at is
    cases some_ : taken.v4 with
    | none => rw [some_] at is; cases is
    | some _ => rfl
  obtain ⟨specOk, ownOk⟩ : SpecDest wide false (destination4 w) spec_c ∧
      ((∃ a, (hostAddresses wide).ownAddress a) → (hostAddresses wide).ownAddress (addr4 (spec_c.getD []))) := by
    refine specDest_wider (cfg := hostConfigTaking cfg asked) rfl (fun x mine => ?_) (fun x mine => ?_) hspec_c hown_c
    · show ((((hostConfigTaking cfg asked).local4 x || _) || _) || _) = true
      rw [mine]; rfl
    · have either : ((((hostConfigTaking cfg asked).local4 x || taking.gateway.names4 x) ||
        taking.destination.names4 x) || taking.quoted.names4 x) = true := mine
      simp only [Bool.or_eq_true] at either
      have held (h : ∃ y : BitVec 32, cfg.local4 (natBytes 4 y.toNat) = true) :
          ∃ y : BitVec 32, (hostConfigTaking cfg asked).local4 (natBytes 4 y.toNat) = true := by
        obtain ⟨y, h⟩ := h
        exact ⟨y, by show (cfg.local4 _ || _) = true; rw [h]; rfl⟩
      rcases either with ((old | gateway) | destination) | quoted
      · exact .inl old
      · exact .inr (held (holder (named gateway)))
      · exact .inr (held (holder (named destination)))
      · refine .inr (held ?_)
        have some_ := named quoted
        change (if _ then _ else _ : TakenAddress).v4.isSome = true at some_
        split at some_
        · cases some_
        · exact holder some_
  -- Nothing happens.
  have hkept (act : Icmp4Action) (run : v4.handle_redirect mem s.host sender msg = ok s.host)
      (answer : Answer4 wide ipChoices t q.paths q.pmtu4 (emtu4Of wide q.reassembly_data4 - 20) w link act [] q.paths) :
      RoutedRedirectTaken c e4 e6 r4 r6 g4 g6 s q t w link sender msg arrived asked :=
    ⟨s.host, act, q.paths, q.owed, run, rfl, rfl, rfl, answer, hinv, reroutedTaking_refl _ _ _ _ _ _, hns, fun _ there _ => there⟩
  have hdiscard : (∃ e, Icmp4HasError d_m.payload e) →
      Answer4 wide ipChoices t q.paths q.pmtu4 (emtu4Of wide q.reassembly_data4 - 20) w link .discard [] q.paths :=
    fun ⟨e, he⟩ => ⟨fun _ => ⟨d_m, hdm, fun no => (no e he).elim, fun _ => ⟨rfl, rfl, rfl⟩⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩
  -- An answer to a Redirect without an error of its own: none, for a quote that cannot be read,
  -- or the update of the routes.
  have hanswer (act : Icmp4Action) (paths : HostPaths) (code : U8) (gw : U32)
      (meaning : icmp4Meaning d_m.payload = some (.redirect code.bv gw.bv ((payload4 w).drop 8)))
      (why : (act = .discard ∧ paths = q.paths ∧ (quotedProtocol ((payload4 w).drop 8) = none ∨ 3 < code.val)) ∨
        act = .updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3) ∧
          code.val ≤ 3 ∧ quotedProtocol ((payload4 w).drop 8) ≠ none ∧
          RedirectKept4 wide ipChoices q.paths (source4 w)
            ⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
              v4Tos ((payload4 w).drop 8)⟩ (natBytes 4 gw.bv.toNat) paths)
      (clean : ∀ e, ¬ Icmp4HasError d_m.payload e) :
          Answer4 wide ipChoices t q.paths q.pmtu4 (emtu4Of wide q.reassembly_data4 - 20) w link act [] paths := by
    refine ⟨fun _ => ⟨d_m, hdm, fun _ => ⟨_, spec_c, meaning, specOk, none, none, 0, 0,
      ⟨ownOk, hdst_c, meaning, ?_⟩, ?_⟩, fun ⟨e, he⟩ => (clean e he).elim⟩,
      fun no => (no hia_ok).elim⟩
    · rcases why with ⟨rfl, _, quote⟩ | ⟨rfl, small, quote, _⟩
      · exact .inr (.inr ⟨quote.imp id fun h => by simpa using h, rfl⟩)
      · exact .inl ⟨by simpa using small, quote, rfl⟩
    · rcases why with ⟨rfl, rfl, _⟩ | ⟨rfl, _, _, received⟩
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, received⟩
  by_cases hlt28 : Slice.len msg < 28#usize
  · have hlt28_m : msg.length < 28 := by scalar_tac
    refine hkept _ (by unfold v4.handle_redirect; simp [hlt28]) (hdiscard ⟨.shortQuote, ?_⟩)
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
    · exact hkept _ run (hdiscard bad)
    · obtain ⟨gw, gwIs⟩ : ∃ gw : U32, gw.bv = BitVec.ofNat 32 (be32 (payload4 w) 4) := ⟨⟨_⟩, rfl⟩
      exact hkept _ run (hanswer .discard q.paths code gw (by rw [gwIs]; exact hmean5_raw)
        (.inl ⟨rfl, rfl, .inr hcgt3⟩) fun e he => bad ⟨e, he⟩)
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
  let redirTail : U32 → U32 → U8 → Result (StackHost im) := fun qsrc qdst qtos => do
    let o ← Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now
    match o with
    | none => ok s.host
    | some hop =>
      if hop != sender then ok s.host else do
        let o1 ← Host.route4_at mem s.host qdst s.host.now
        match o1 with
        | none => ok s.host
        | some router =>
          let i21 ← redirStage1 mem s.host qsrc qdst qtos; let i22 ← icmp.Icmp.reroute4 mem i21 qsrc qdst qtos gw
          ok { s.host with
            last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX, redirect4_src := qsrc,
            redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw,
            redirect4_router := router }
  let redirBody : Result (StackHost im) := do
    let b ← v4.on_arrival_net mem s.host gw
    if b then
      let i13a ← gw >>> 24#i32
      let i14a ← gw >>> 28#i32
      if (i13a = 0#u32) || (i14a = 14#u32) then ok s.host else
        let b2 ← v4.broadcast_hop4 mem s.host gw
        if b2 then ok s.host else if gw = sender then ok s.host else do
          let b3 ← Host.sends_from4 mem s.host gw
          if b3 then ok s.host else
            let q_tos ← Slice.index_usize qs 1#usize
            let i13 ← Slice.index_usize qs 12#usize; let i14 ← Slice.index_usize qs 13#usize; let i15 ← Slice.index_usize qs 14#usize; let i16 ← Slice.index_usize qs 15#usize
            let q_src ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i13, i14, i15, i16]))
            let b4 ← Host.sends_from4 mem s.host q_src
            if b4 then
              let i17 ← Slice.index_usize qs 16#usize; let i18 ← Slice.index_usize qs 17#usize; let i19 ← Slice.index_usize qs 18#usize; let i20 ← Slice.index_usize qs 19#usize
              let q_dst ← lift (core.num.U32.from_be_bytes (Array.make 4#usize [i17, i18, i19, i20]))
              let b1 ← Host.is_direct4 mem s.host q_src q_dst
              if b1 then ok s.host else
                let b5 ← v4.Host.any_ip_ours4 mem s.host q_dst
                if b5 then ok s.host else redirTail q_src q_dst q_tos
            else ok s.host
    else ok s.host
  have hpre_eq : v4.handle_redirect mem s.host sender msg =
      (if (((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)
       then ok s.host else redirBody) := by
    unfold v4.handle_redirect
    simp only [hlt28, hcode, hcode3, hg0, hg1, hg2, hg3, hqs, hqb0, hqver, hqhl, lift, bind_ok, ↓reduceIte, gw, redirBody, redirTail]; rfl
  by_cases hbadq : ((((Slice.len qs < 20#usize) || (qver != 4#u8)) || ((qb0 &&& 15#u8) < 5#u8)) || (Slice.len qs < qhl)) = true
  · have hrun0 : v4.handle_redirect mem s.host sender msg = ok s.host := by rw [hpre_eq]; simp only [hbadq, ↓reduceIte]
    have badQuote (quote : quotedProtocol ((payload4 w).drop 8) = none) :
        RoutedRedirectTaken c e4 e6 r4 r6 g4 g6 s q t w link sender msg arrived asked := by
      by_cases bad : ∃ e, Icmp4HasError d_m.payload e
      · exact hkept _ hrun0 (hdiscard bad)
      · exact hkept _ hrun0 (hanswer .discard q.paths code gw hmean5
          (.inl ⟨rfl, rfl, .inl quote⟩) fun e he => bad ⟨e, he⟩)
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
      refine hkept _ hrun0 (hdiscard ⟨.shortQuote, ?_⟩)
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
  -- From here every answer is the update, of an acceptable Redirect, or changes nothing.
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
  have srcIs : wireSource4 ((payload4 w).drop 8) = qsrc :=
    UScalar.eq_of_val_eq (by
      show (BitVec.ofNat 32 (v4Src _)).toNat = _
      rw [BitVec.toNat_ofNat, show v4Src ((payload4 w).drop 8) = qsrc.val from hqsrc_be.symm, Nat.mod_eq_of_lt (u32_lt qsrc)])
  have dstIs : wireDestination4 ((payload4 w).drop 8) = qdst := UScalar.eq_of_val_eq hqdst_bv
  have gatewayIs : redirectGateway4 w = gw :=
    UScalar.eq_of_val_eq (by
      show (BitVec.ofNat 32 (be32 (payload4 w) 4)).toNat = _
      rw [BitVec.toNat_ofNat, ← hgw_val, Nat.mod_eq_of_lt (u32_lt gw)])
  have sgIs : sg = selectRoute4 r4 qdst s.host.now := by simp only [sg, dstIs]
  have keyIs : (⟨false, source4 ((payload4 w).drop 8), natBytes 4 (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))).toNat,
      v4Tos ((payload4 w).drop 8)⟩ : PathKey) = ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ := by
    rw [hqsrc_w, hqdst_bv, hqtos_w]
  have hopIs : ∀ hop, FirstHop (hostConfigTaking (hostConfigWithStatic cfg sg none) (view.takenFrom4 qsrc qdst)) q.paths
        ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ hop ↔
      ∃ next, view.nextHop4 s.host.now qsrc qdst qtos = some next ∧ hop = natBytes 4 next.val := by
    intro hop
    rw [sgIs]
    have heldIff := firstHop_hostConfigWithStatic_iff_hop4Routed (e6 := e6) (g4 := g4) (g6 := g6)
      hinv.paths (redirUnicast_of_host hinv.redirGateway) hns (selectRoute4 r4 qdst s.host.now) (fun empty => by rw [empty]; rfl) qsrc qdst qtos hop
    exact nextHop4_firstHop_within (view := view) (e6 := e6) (g4 := g4) (g6 := g6) (clock := s.host.now)
      (paths := q.paths) (hop := hop) (source := qsrc) (destination := qdst) (tos := qtos)
      viewCfg viewAddrs viewRoutes (by rw [reads.redirect4]; exact heldIff)
  -- The tests of native code are what makes the Redirect acceptable.
  have acceptable := redirectHost_acceptable (cfg := hostConfigWithStatic cfg sg none) (view := view) (taken := taking)
    (paths := q.paths) (source := qsrc) (destination := qdst) (sender := sender) (gateway := gw) (tos := qtos.val) own
    (fun far => by
      rw [show view.addresses4 = e4 from viewAddrs]
      exact ⟨fun legal => bcastHop4_false_of_legal (c := c) (e4 := e4) (e6 := e6) (g4 := g4) (g6 := g6)
        (k := ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩) legal rfl far,
        fun narrow => legal_of_not_bcastHop4 c e4 e6 g4 g6 _ rfl gw narrow⟩)
    (by show (if _ then _ else _ : TakenAddress) = _
        rw [srcIs, dstIs]; simp only [hqp_some, false_or])
    (by show view.takenFrom4 _ _ = _; rw [dstIs]) (by show view.takenFrom4 _ _ = _; rw [gatewayIs]) sent
  rw [← hsrc_nb] at acceptable
  have update (paths : HostPaths) (received : RedirectKept4 wide ipChoices q.paths (source4 w)
      ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val) paths) :
      Answer4 wide ipChoices t q.paths q.pmtu4 (emtu4Of wide q.reassembly_data4 - 20) w link
        (.updateRoute (BitVec.ofNat 32 (v4Dst ((payload4 w).drop 8))) gw.bv (code.bv.toNat = 1 ∨ code.bv.toNat = 3)) []
        paths :=
    hanswer _ paths code gw hmean5 (.inr ⟨rfl, hcode_le3, hqp_some, by rw [keyIs, UScalar.bv_toNat]; exact received⟩) hno_err
  have refuse (run : v4.handle_redirect mem s.host sender msg = ok s.host)
      (no : ¬ RedirectAcceptable4 wide q.paths (source4 w) ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
        (natBytes 4 gw.val)) :
      RoutedRedirectTaken c e4 e6 r4 r6 g4 g6 s q t w link sender msg arrived asked :=
    hkept _ run (update q.paths (redirect_let_go no))
  obtain ⟨bon, hbon, hbon_spec⟩ := ok_of_spec (on_arrival_net_spec mem c e4 e6 g4 g6 s.host s4 hs4 hs4le hs4eq gw)
  cases bon with
  | false =>
    refine refuse (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon]) fun yes => ?_
    have near := (acceptable.mp yes).1
    change cfg.onNet4 _ = true at near
    rw [← hbon_spec] at near; cases near
  | true =>
  obtain ⟨top, htop, htopv⟩ := ok_of_spec (show gw >>> 24#i32 ⦃ v => v.val = gw.val >>> 24 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  obtain ⟨nib, hnib, hnibv⟩ := ok_of_spec (show gw >>> 28#i32 ⦃ v => v.val = gw.val >>> 28 ⦄ by
    step as ⟨v, hv, _⟩; exact hv)
  rw [Nat.shiftRight_eq_div_pow] at htopv hnibv
  by_cases hlow : top = 0#u32 ∨ nib = 14#u32
  · refine refuse (by rcases hlow with h | h <;> simp [hpre_eq, redirBody, hbon, htop, hnib, h]) fun yes => ?_
    obtain ⟨_, zero, multicast, _⟩ := acceptable.mp yes
    rcases hlow with h | h <;> subst h
    · exact zero (by rw [← htopv]; rfl)
    · exact multicast (by rw [← hnibv]; rfl)
  simp only [not_or] at hlow
  obtain ⟨bb, hbb, hbb_eq⟩ := ok_of_spec (broadcast_hop4_spec mem s.host s4 hs4 hs4le gw)
  rw [hs4eq, ← show view.addresses4 = e4 from viewAddrs] at hbb_eq
  cases bb with
  | true =>
    refine refuse (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon, htop, hnib, hbb]) fun yes => ?_
    have narrow := (acceptable.mp yes).2.2.2.1
    rw [← hbb_eq] at narrow; cases narrow
  | false =>
  by_cases hself : gw = sender
  · exact refuse (by subst hself; rw [hpre_eq, hbadq_f]; simp [redirBody, hbon, htop, hnib, hbb])
      fun yes => (acceptable.mp yes).2.2.2.2.1 hself
  have hours : Host.sends_from4 mem s.host gw = ok (view.sends4 gw) := reads.sends4_run gw
  cases gone : view.sends4 gw with
  | true =>
    rw [gone] at hours
    refine refuse (by rw [hpre_eq, hbadq_f]; simp [redirBody, hbon, htop, hnib, hbb, hours]) fun yes => ?_
    have no := (acceptable.mp yes).2.2.2.2.2.1
    rw [gone] at no; cases no
  | false =>
  rw [gone] at hours
  have hsent : Host.sends_from4 mem s.host qsrc = ok (view.sends4 qsrc) := reads.sends4_run qsrc
  cases sends : view.sends4 qsrc with
  | false =>
    rw [sends] at hsent
    refine refuse ?_ fun yes => ?_
    · rw [hpre_eq, hbadq_f]
      simp only [Bool.false_eq_true, ↓reduceIte, redirBody, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself,
        hours, hqtos, hs0, hs1, hs2, hs3, hsent, lift, bind_ok, qsrc]
    · have yes := (acceptable.mp yes).2.2.2.2.2.2.1
      rw [sends] at yes; cases yes
  | true =>
  rw [sends] at hsent
  obtain ⟨bdir, hbdir, hbdir_eq⟩ := ok_of_spec (is_direct4_taken_spec mem s.host e6 g4 g6 s4 hs4 hs4le qsrc qdst
    (reads.takes4_run qsrc))
  rw [hinv.cfgEq, hs4eq] at hbdir_eq
  replace hbdir_eq : bdir = (direct4 (hostOf c e4 e6 g4 g6) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) ||
      (view.takes4 qsrc && takenDirect4 e4 qsrc qdst)) := hbdir_eq
  have hown : v4.Host.any_ip_ours4 mem s.host qdst = ok (view.takes4 qdst) := reads.takes4_run qdst
  have hstep_dir : v4.handle_redirect mem s.host sender msg =
      if bdir then ok s.host else if view.takes4 qdst then ok s.host else redirTail qsrc qdst qtos := by
    rw [hpre_eq, hbadq_f]; simp only [Bool.false_eq_true, ↓reduceIte, redirBody, hbon, htop, hnib, hlow, decide_false, Bool.or_false, hbb, hself, hours, hqtos, hs0, hs1, hs2, hs3, hsent,
      hd0, hd1, hd2, hd3, hbdir, hown, lift, bind_ok, qsrc, qdst]
  have hnh_at : Host.next_hop4_for_at mem s.host qsrc qdst qtos s.host.now = ok (view.nextHop4 s.host.now qsrc qdst qtos) :=
    reads.next_hop4_run _ _ _ _
  have farIs : (direct4 (hostConfigWithStatic cfg sg none) (natBytes 4 qsrc.val) (natBytes 4 qdst.val) ||
      (view.takes4 qsrc && takenDirect4 view.addresses4 qsrc qdst)) = bdir := by
    rw [hbdir_eq, show view.addresses4 = e4 from viewAddrs]; rfl
  cases bdir with
  | true =>
    refine refuse (by rw [hstep_dir]; rfl) fun yes => ?_
    have far := (acceptable.mp yes).2.2.2.2.2.2.2.1
    rw [farIs] at far; cases far
  | false =>
  cases taken : view.takes4 qdst with
  | true =>
    refine refuse (by rw [hstep_dir, taken]; rfl) fun yes => ?_
    have untaken := (acceptable.mp yes).2.2.2.2.2.2.2.2.1
    rw [taken] at untaken; cases untaken
  | false =>
  rw [taken] at hstep_dir
  have senderHop (yes : RedirectAcceptable4 wide q.paths (source4 w)
      ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val)) :
      view.nextHop4 s.host.now qsrc qdst qtos = some sender := by
    obtain ⟨next, is, same_⟩ := (hopIs _).mp (acceptable.mp yes).2.2.2.2.2.2.2.2.2
    rw [is, UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) (hsrc_nb.symm.trans same_))]
  cases hhop : view.nextHop4 s.host.now qsrc qdst qtos with
  | none =>
    refine refuse (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, bind_ok]) fun yes => ?_
    have is := senderHop yes
    rw [hhop] at is; cases is
  | some hop =>
  by_cases hne : hop != sender
  · refine refuse (by rw [hstep_dir]; simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok])
      fun yes => bne_iff_ne.mp hne ?_
    have is := senderHop yes
    rw [hhop] at is; exact Option.some.inj is
  -- The sender is the first hop: the Redirect is followed.
  have senderIs : hop = sender := by by_contra h; exact hne (bne_iff_ne.mpr h)
  subst senderIs
  have accepted : RedirectAcceptable4 wide q.paths (source4 w)
      ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩ (natBytes 4 gw.val) :=
    acceptable.mpr ⟨hbon_spec.symm, fun h => hlow.1 (UScalar.eq_of_val_eq (htopv.trans h)),
      fun h => hlow.2 (UScalar.eq_of_val_eq (hnibv.trans h)), hbb_eq.symm, hself, gone, sends, farIs, taken,
      (hopIs _).mpr ⟨hop, hhop, hsrc_nb⟩⟩
  -- It stands in the place of the router that the routes give.
  have off := Library.ok_inj ((reads.direct4_run qsrc qdst).symm.trans hbdir)
  obtain ⟨far, remote⟩ := Bool.or_eq_false_iff.mp off
  obtain ⟨router, gives⟩ : ∃ router, staticOrDefault4 (ipAdmissionView s.host).config (ipAdmissionView s.host).addresses4
      (selectRoute4 (ipAdmissionView s.host).tried4 qdst s.host.now) = some router := by
    refine Option.ne_none_iff_exists'.mp fun none_ => ?_
    have no := (IpAdmissionView.nextHop4_far far).symm.trans hhop
    rw [hop4Routed_routes remote fun _ _ is => (by cases none_.symm.trans is), none_] at no
    cases no
  have held := RoutedRedirect.of_view (view := ipAdmissionView s.host) sends hbb_eq.symm gives off
  have routed := gives
  rw [viewCfg, viewAddrs, viewRoutes] at held routed
  have marked : MarkedFor wide q.paths (source4 w) ⟨false, natBytes 4 qsrc.val, natBytes 4 qdst.val, qtos.val⟩
      (natBytes 4 router.val) :=
    .of_firstHop accepted.2.2.1 (defaultGateways_of_routed (e6 := e6) (g4 := g4) (g6 := g6) (sgIs ▸ routed))
      (fun e found plain => by
        obtain ⟨empty, _, goes⟩ := hinv.paths.plain4 hns rfl found plain
        rw [goes, (staticOrDefault4_none_eq_some.mp (held.default empty)).2.2])
      accepted.2.2.2.1
  let kold : PathKey := redirectPathKey s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos
  let hNoRedir : StackHost im := { s.host with redirect4_set := false }
  let view0 : IpAdmissionView := { view with redirect4 := none }
  have reads0 : IpAdmissionReads mem hNoRedir view0 :=
    { reads with redirect4 := by simp [view0, hNoRedir, redirOf], router4 := reads.router4 }
  -- The messages of a path that another Redirect held go back to that path's own first hop.
  obtain ⟨i21, first, hi21, hc21, hmost21, hsz21, howes21, bytes1, tos1, hback⟩ :
      ∃ (i21 : _) (first : StackBoundary.Frame → StackBoundary.Frame),
      redirStage1 mem s.host qsrc qdst qtos = ok i21 ∧ i21.count = s.host.icmp.count ∧ i21.most = s.host.icmp.most ∧ i21.size = s.host.icmp.size ∧
      Owes mem i21 (moveOwed first q.owed) ∧ (∀ f, (first f).bytes = f.bytes) ∧ (∀ f, (first f).tos = f.tos) ∧
      (first = id ∨ ∃ back : U32,
        ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) ∧
        view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back ∧
        first = rerouteFrame kold (natBytes 4 back.val)) := by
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
      | none => exact ⟨s.host.icmp, id, by rw [hst1, run0, ho1, bind_ok], rfl, rfl, rfl, moveOwed_id.symm ▸ hinv.owed, fun _ => rfl,
          fun _ => rfl, .inl rfl⟩
      | some back =>
        obtain ⟨i21, hr1⟩ := reroute4_spec mem hinv.memLaws s.host.icmp q.owed s.host.redirect4_src s.host.redirect4_dst
          s.host.redirect4_tos back hinv.owed hinv.icmpCountHalf
        exact ⟨i21, rerouteFrame kold (natBytes 4 back.val), by rw [hst1, run0, ho1, bind_ok]; exact hr1.run,
          hr1.count_eq, hr1.most_eq, hr1.size_eq, hr1.owes, rerouteFrame_bytes _ _, rerouteFrame_tos _ _, .inr ⟨back, apart, rfl, rfl⟩⟩
    · exact ⟨s.host.icmp, id, by unfold redirStage1; simp [Bool.eq_false_iff.mpr hrep], rfl, rfl, rfl,
        moveOwed_id.symm ▸ hinv.owed, fun _ => rfl, fun _ => rfl, .inl rfl⟩
  obtain ⟨i22, hr2⟩ := reroute4_spec mem hinv.memLaws i21 _ qsrc qdst qtos gw howes21 (by rw [hc21]; exact hinv.icmpCountHalf)
  have owes2 := hr2.owes
  rw [moveOwed_then bytes1] at owes2
  let h' : StackHost im := { s.host with
    last4 := (0#u32, none), icmp := i22, last4_until := core.num.U64.MAX,
    redirect4_src := qsrc, redirect4_dst := qdst, redirect4_tos := qtos, redirect4_set := true, redirect4_gw := gw,
    redirect4_router := router }
  let st' : HostPaths := routedRedirectPaths q.paths kq gw router
  let owed' : List StackBoundary.Frame := moveOwed (rerouteFrame kq (natBytes 4 gw.val) ∘ first) q.owed
  have octets : owed'.map (·.bytes) = q.owed.map (·.bytes) :=
    moveOwed_bytes fun f => by simp only [Function.comp_apply, rerouteFrame_bytes, bytes1]
  have hp' : RoutedPaths c (redirOf h') h'.redirect4_router st' := by
    refine ⟨hinv.paths.failed, hinv.paths.learned, ?_, ?_, ?_⟩
    · intro e he v6; simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
      rcases he with rfl | ⟨horig, _⟩
      · cases v6
      · exact hinv.paths.entries6 e horig v6
    · intro e he v4; simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
      rcases he with rfl | ⟨_, hv6⟩
      · exact Or.inl ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl, rfl⟩
      · rw [hv6] at v4; cases v4
    · intro rs rd rt rg hro; simp only [redirOf, h', ↓reduceIte, Option.some.injEq] at hro
      obtain ⟨rfl, rfl, rfl, rfl⟩ : qsrc = rs ∧ qdst = rd ∧ qtos = rt ∧ gw = rg :=
        ⟨congrArg Prod.fst hro, congrArg (fun x => x.2.1) hro, congrArg (fun x => x.2.2.1) hro, congrArg (fun x => x.2.2.2) hro⟩
      exact routedRedirectPaths_route_hit q.paths kq gw router
  have hno_stale' : NoStaleRoute4 (redirOf h') st' := fun e he hv4 => by
    simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
    rcases he with rfl | ⟨_, hv6⟩
    · exact ⟨qsrc, qdst, qtos, gw, by simp [redirOf, h'], rfl, rfl⟩
    · rw [hv6] at hv4; cases hv4
  have hinv' : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 { s with host := h' } { q with paths := st', owed := owed' } :=
    { hinv with
      pmax := hinv.pmax.frame rfl rfl rfl, last4 := fun _ _ hl => by simp [h'] at hl
      last4Redir := fun _ => rfl, redirGateway := fun _ => held
      routeCache := ⟨fun _ => rfl, hinv.routeCache.last6_valid⟩, owed := owes2, paths := hp'
      icmpCountHalf := by show i22.count.val + i22.count.val ≤ _; rw [hr2.count_eq, hc21]; exact hinv.icmpCountHalf
      icmpSizeData := by show i22.size.val = _; rw [hr2.size_eq, hsz21]; exact hinv.icmpSizeData
      owedWire := moveOwed_forall hinv.owedWire fun f there => by
        simpa only [Function.comp_apply, rerouteFrame_bytes, rerouteFrame_tos, bytes1, tos1] using hinv.owedWire f there
      ringFrozen := by show q.ring = i22.most.val; rw [hr2.most_eq, hmost21]; exact hinv.ringFrozen
      placesFrozen := by show i22.count.val = _; rw [hr2.count_eq, hc21]; exact hinv.placesFrozen
      waits := (IpLayerQueue.taken_kept (octets ▸ .refl _)).trans hinv.waits }
  have hred_ok : Host.Redirected wide q.paths (source4 w) kq (natBytes 4 gw.val) st' :=
    RedirectedFields.spec {
      marked
      route_set := routedRedirectPaths_route_hit q.paths kq gw router
      routes_from := fun e he => by
        simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at he
        rcases he with rfl | ⟨hm, _⟩
        · exact Or.inr rfl
        · exact Or.inl hm
      failed_eq := rfl, paths_eq := rfl, positive_kept := Or.inl rfl }
  have only_ : ∀ e ∈ st'.routes, e.key.ipv6 = false → st'.route kq = some e := fun e there v4 => by
    simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at there
    rcases there with rfl | old
    · exact routedRedirectPaths_route_hit q.paths kq gw router
    · rw [old.2] at v4; cases v4
  have routeRun : Host.route4_at mem s.host qdst s.host.now = ok (some router) :=
    (reads.route4_run ..).trans (congrArg ok gives)
  have followed : v4.handle_redirect mem s.host hop msg = ok h' := by
    rw [hstep_dir]
    simp only [Bool.false_eq_true, ↓reduceIte, redirTail, hnh_at, hhop, hne, bind_ok, routeRun]
    rw [hi21, bind_ok, hr2.run, bind_ok]
  -- The first hops after it, from any source.
  let view1 : IpAdmissionView := { view with redirect4 := redirOf h', router4 := router }
  have firstAfter : ∀ (src dst : U32) (tos : U8) (next : U32), view1.nextHop4 s.host.now src dst tos = some next →
      FirstHop (hostConfigTaking (hostConfigWithStatic cfg (selectRoute4 r4 dst s.host.now) none) (view.takenFrom4 src dst))
        st' ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 next.val) := by
    intro src dst tos next is
    have heldIff := firstHop_hostConfigWithStatic_iff_hop4Routed (e6 := e6) (g4 := g4) (g6 := g6) (r4 := r4)
      hp' (redirUnicast_of_host hinv'.redirGateway) (Or.inr hno_stale') (selectRoute4 r4 dst s.host.now)
      (fun empty => by show selectRoute4 r4 _ _ = none; rw [empty]; rfl) src dst tos (natBytes 4 next.val)
    have takenIff := nextHop4_firstHop_within (view := view1) (e6 := e6) (g4 := g4) (g6 := g6) (clock := s.host.now)
      (paths := st') (hop := natBytes 4 next.val) (source := src) (destination := dst) (tos := tos)
      viewCfg viewAddrs viewRoutes heldIff
    exact takenIff.mpr ⟨next, is, rfl⟩
  have newHop : view1.nextHop4 s.host.now qsrc qdst qtos = some gw :=
    (IpAdmissionView.nextHop4_far (view := view1) far).trans ((hop4Routed_redirect remote gives).trans
      (ite_eq_right (Bool.eq_false_iff.mp hbb_eq.symm)))
  have oldHop : ∀ back : U32,
      ¬ (s.host.redirect4_src = qsrc ∧ s.host.redirect4_dst = qdst ∧ s.host.redirect4_tos = qtos) →
      view0.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back →
      view1.nextHop4 s.host.now s.host.redirect4_src s.host.redirect4_dst s.host.redirect4_tos = some back := by
    intro back other is
    rw [← is]
    have other' : ¬ (qsrc = s.host.redirect4_src ∧ qdst = s.host.redirect4_dst ∧ qtos = s.host.redirect4_tos) :=
      fun ⟨h1, h2, h3⟩ => other ⟨h1.symm, h2.symm, h3.symm⟩
    unfold IpAdmissionView.nextHop4 hop4WithStatic
    simp only [view1, view0, redirOf, h', ↓reduceIte, other', ite_self]
    rfl
  have rerouted : ReroutedTaking cfg r4 view s.host.now st' q.owed owed' := by
    have onNew : ∀ f, OnPath4 f kq → FirstHop (hostConfigTaking (hostConfigWithStatic cfg (selectRoute4 r4 qdst s.host.now) none) (view.takenFrom4 qsrc qdst)) st'
        (Whole.frameKey f) (natBytes 4 gw.val) := fun f on => by
      rw [frameKey_of_onPath4_routed on]; exact firstAfter _ _ _ _ newHop
    refine ⟨_, rfl, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun f _ => ?_)⟩
    simp only [Function.comp_apply, rerouteFrame_bytes, rerouteFrame_tos, bytes1, tos1, true_and]
    by_cases on : OnPath4 f kq
    · refine .inr ⟨qsrc, qdst, ?_⟩
      rw [rerouteFrame_of _ _ _ (by unfold OnPath4 at on ⊢; rwa [bytes1])]
      exact onNew f on
    · rw [rerouteFrame_of_not _ _ _ (by unfold OnPath4 at on ⊢; rwa [bytes1])]
      rcases hback with rfl | ⟨back, other, is, rfl⟩
      · exact .inl rfl
      · by_cases old : OnPath4 f kold
        · refine .inr ⟨s.host.redirect4_src, s.host.redirect4_dst, ?_⟩
          rw [rerouteFrame_of _ _ _ old, frameKey_of_onPath4_routed old]
          exact firstAfter _ _ _ _ (oldHop back other is)
        · exact .inl (by rw [rerouteFrame_of_not _ _ _ old])
  exact ⟨h', _, st', owed', followed, rfl, rfl, rfl, update st' (redirect_followed accepted hred_ok only_), hinv',
    rerouted, .inr hno_stale', fun e there six => by
      simp only [st', routedRedirectPaths, List.mem_cons, List.mem_filter] at there
      rcases there with rfl | ⟨old, _⟩
      · cases six
      · exact old⟩

#print axioms native_v4_redirect_taking

end StackGlue.Poll
