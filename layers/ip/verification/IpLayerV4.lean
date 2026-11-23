import IpLayerSend
import Ipv4Decode
import Ipv4Rejoin
import IcmpHeaderRfc

/-! # IPv4 receive, ICMPv4, and refusal of the IP layer against `rfc/ip`

Proves:
* `taken_spec`: `v4.taken p` accepts iff `WellFormed4 (wire p.val) ∧ Clean4 (wire p.val)`;
* `addressed4_spec`: `v4.Host.addressed4` matches `Addressed4 (hostOf c e4 e6)`;
* `v4_send_spec`: `v4.send` builds an `Ipv4Encodes` + `Icmp4Encodes` frame satisfying
  `Carries4` and `OwedFrameOk`, preserving `IpInv`;
* `v4_arrive_spec`: `v4.arrive` refines `Whole.Step.recv4` / `Whole.Step.icmp4` (and
  uses `Calls.Owes` room when the ICMP queue is full on an Echo Request);
* `v4_refused_spec`: `v4.refused` refines `Whole.Step.handBack4` (`HandBack4`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV4

open scoped Classical

/-! ## `castOf` and upward reading for IPv4 -/

/-- The `rfc/ip` link classification of `LinkCast`. -/
def castOf : fictionet_interface_packets.LinkCast → StackBoundary.LinkCast
  | .Unicast => .unicast
  | .Multicast => .multicast
  | .Broadcast => .broadcast

/-- The `rfc/ip` specific destination read off the layer's `Specific`. -/
def specOf (dst : List UInt8) : fictionet_interface_datagrams.Specific → Option (List UInt8)
  | .Destination => some dst
  | .Own4 a => some (wire a.val)
  | .Unknown => none

/-- How an IPv4 `Datagram (Slice U8)` stands for `rfc/ip`'s `Received`. -/
def ReadDatagram4 (d : fictionet_interface_datagrams.Datagram (Slice U8))
    (r : FictionetSpec.Ip.Host.Received) : Prop :=
  let w := wire d.packet.val
  r.source = source4 w ∧
  r.destination = destination4 w ∧
  r.specificDestination = specOf (destination4 w) d.specific ∧
  r.bytes = slice w d.start.val (d.end.val - d.start.val) ∧
  r.options = passedOptions4 w ∧
  r.tos = UInt8.ofNat (v4Tos w) ∧
  r.replyAllowed = d.reply_allowed ∧
  r.directedBroadcast = d.directed_broadcast ∧
  r.link = castOf d.link ∧
  r.sourceDirectedBroadcast = d.source_directed_broadcast ∧
  r.fromOutside = d.from_outside ∧
  r.sourceAnycast = d.source_anycast

/-- How an IPv4 `Errored (Slice U8)` stands for `rfc/ip`'s `Error`. -/
def ReadError4 (e : fictionet_interface_datagrams.Errored (Slice U8))
    (r : FictionetSpec.Ip.Host.Error) : Prop :=
  let w := wire e.packet.val
  let bytes := slice w e.start.val (e.end.val - e.start.val)
  20 ≤ e.start.val ∧
  e.start.val + 8 ≤ e.upper.val ∧
  e.upper.val ≤ e.end.val ∧
  e.end.val = e.packet.length ∧
  byteAt w 0 / 16 = 4 ∧
  r.control.ipv6 = false ∧
  r.control.source = source4 w ∧
  r.control.destination = destination4 w ∧
  r.control.hopLimit = e.hop_limit.val ∧
  r.control.fragmentHeader = e.fragment_header ∧
  r.control.header = slice w 0 e.start.val ∧
  r.control.specDest = specOf (destination4 w) e.specific ∧
  r.control.bytes = bytes ∧
  r.protocol = e.protocol.val ∧
  r.originalHeader = slice w (e.start.val + 8) (e.upper.val - (e.start.val + 8)) ∧
  r.quoted = slice w e.upper.val (e.end.val - e.upper.val) ∧
  r.message = .v4 (icmp4Message bytes)

/-- How an IPv4 `Up` record stands for `Whole.Up`. -/
def ReadUp4 :
    fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)) →
    Whole.Up → Prop
  | .Upward (.Transport pr d), .upward (.transport pr' r) =>
      pr.val = pr' ∧ ReadDatagram4 d r
  | .Upward (.Error pr e), .upward (.error pr' r) =>
      pr.val = pr' ∧ ReadError4 e r
  | _, _ => False

/-! ## `v4.taken`: `ipv4.decode p .Deliver` = `WellFormed4 ∧ Clean4` -/

private theorem wire_drop_take_20 (p : List U8) (hl : Nat) :
    (wire (p.take hl)).drop 20 = slice (wire p) 20 (hl - 20) := by
  rw [wire_take]
  simp only [slice]
  rw [List.drop_take]

private theorem frameIpv4Options_tlv_len_aux (n : Nat) :
    ∀ (area : Bytes), area.length ≤ n →
    ∀ (pos p t len : Nat) (d : Bytes),
      (p, RawOption.tlv t len d) ∈ (frameIpv4Options pos area).items →
      len ≥ 2 ∧ d.length = len - 2 := by
  induction n with
  | zero =>
    intro area hlen pos p t len d hmem
    have : area = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [frameIpv4Options] at hmem
  | succ n ih =>
    intro area hlen pos p t len d hmem
    cases area with
    | nil => simp [frameIpv4Options] at hmem
    | cons b rest =>
      unfold frameIpv4Options at hmem
      split_ifs at hmem with h0 h1
      · simp at hmem
      · simp only [List.mem_cons] at hmem
        rcases hmem with h | h
        · cases h
        · exact ih rest (by simp at hlen; omega) (pos + 1) p t len d h
      · cases rest with
        | nil => simp at hmem
        | cons l bs =>
          dsimp only at hmem
          split at hmem
          · simp at hmem
          · simp only [List.mem_cons] at hmem
            rcases hmem with h | h
            · injection h with _ hraw; injection hraw with _ hlen_eq hd_eq
              subst hlen_eq; subst hd_eq
              simp only [List.length_take]
              omega
            · exact ih (bs.drop (l.toNat - 2)) (by simp at hlen ⊢; omega) (pos + l.toNat) p t len d h

private theorem decodeIpv4Option_incompleteRoute (pos : Nat) (r : RawOption)
    (htlv : ∀ t len d, r = .tlv t len d → len ≥ 2 ∧ d.length = len - 2)
    (hok : ipv4OptionErrors pos r = []) :
    (decodeIpv4Option r).incompleteRoute = Ipv4Options.openRoute r := by
  cases r with
  | single k =>
    cases k <;> simp [decodeIpv4Option, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
  | tlv t len d =>
    obtain ⟨hge2, hdlen⟩ := htlv t len d rfl
    unfold decodeIpv4Option
    by_cases h130 : t = 130 ∧ len = 11
    · simp [h130, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
    · by_cases h136 : t = 136 ∧ len = 4
      · simp [h130, h136, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
      · by_cases h148 : t = 148
        · simp [h130, h136, h148, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
        · by_cases h68 : t = 68
          · simp [h130, h136, h148, h68, Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
          · by_cases h131 : t = 131
            · subst h131
              have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                unfold ipv4OptionErrors at hok; dsimp only at hok
                by_contra hbad
                split_ifs at hok <;> simp_all
              have hrl : routeLen (addrList (d.drop 1)) = len := by
                unfold routeLen addrList
                simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                omega
              simp only [h130, h136, h148, h68, ↓reduceIte,
                Ipv4Option.incompleteRoute, Ipv4Options.openRoute, true_or, true_and, hrl]
            · by_cases h137 : t = 137
              · subst h137
                have hroute : len ≥ 3 ∧ (len - 3) % 4 = 0 := by
                  unfold ipv4OptionErrors at hok; dsimp only at hok
                  by_contra hbad
                  split_ifs at hok <;> simp_all
                have hrl : routeLen (addrList (d.drop 1)) = len := by
                  unfold routeLen addrList
                  simp only [List.length_map, List.length_range, List.length_drop, hdlen]
                  omega
                simp only [h130, h136, h148, h68, h131, ↓reduceIte,
                  Ipv4Option.incompleteRoute, Ipv4Options.openRoute, or_true, true_and, hrl]
              · by_cases h7 : t = 7
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]
                · simp [h130, h136, h148, h68, h131, h137, h7,
                    Ipv4Option.incompleteRoute, Ipv4Options.openRoute]

private theorem interpretAll_any_incompleteRoute (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (hi : interpretAll items = .ok os)
    (htlv : ∀ pos t len d, (pos, RawOption.tlv t len d) ∈ items → len ≥ 2 ∧ d.length = len - 2) :
    os.any (fun o => o.2.incompleteRoute) = items.any (fun i => Ipv4Options.openRoute i.2) := by
  induction items generalizing os with
  | nil => simp [interpretAll] at hi; subst hi; rfl
  | cons hd tl ih =>
    rcases hd with ⟨pos, r⟩
    unfold interpretAll at hi
    simp only [Bind.bind, Except.bind] at hi
    cases h1 : interpretIpv4Option pos r with
    | error e => rw [h1] at hi; cases hi
    | ok o =>
      rw [h1] at hi
      cases h2 : interpretAll tl with
      | error e => rw [h2] at hi; cases hi
      | ok rest =>
        rw [h2] at hi; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hi
        subst os
        have hok : ipv4OptionErrors pos r = [] ∧ o = decodeIpv4Option r := by
          unfold interpretIpv4Option at h1
          cases he : ipv4OptionErrors pos r with
          | nil => rw [he] at h1; injection h1 with ho; exact ⟨rfl, ho.symm⟩
          | cons e es => rw [he] at h1; cases h1
        have hhd := decodeIpv4Option_incompleteRoute pos r
          (fun t len d hr => htlv pos t len d (by rw [← hr]; exact List.mem_cons_self)) hok.1
        rw [← hok.2] at hhd
        simp only [List.any_cons, hhd]
        congr 1
        exact ih rest h2 (fun p t len d hm => htlv p t len d (List.mem_cons_of_mem _ hm))

private theorem ipv4OptionErrors_ts_false (pos : Nat) (r : RawOption)
    (h : ipv4OptionErrors pos r false true = []) :
    ipv4OptionErrors pos r false false = [] := by
  unfold ipv4OptionErrors at h ⊢
  cases r with
  | single _ => rfl
  | tlv t len d =>
    dsimp only at h ⊢
    split_ifs at h ⊢
    all_goals simp_all

private theorem interpretAll_ts_false (items : List (Nat × RawOption))
    (os : List (Nat × Ipv4Option)) (h : interpretAll items false true = .ok os) :
    interpretAll items false false = .ok os := by
  induction items generalizing os with
  | nil => exact h
  | cons hd tl ih =>
    rcases hd with ⟨pos, r⟩
    unfold interpretAll at h ⊢
    simp only [Bind.bind, Except.bind] at h ⊢
    cases h1 : interpretIpv4Option pos r false true with
    | error e => rw [h1] at h; cases h
    | ok o =>
      rw [h1] at h
      have h1' : interpretIpv4Option pos r false false = .ok o := by
        unfold interpretIpv4Option at h1 ⊢
        cases he : ipv4OptionErrors pos r false true with
        | cons _ _ => rw [he] at h1; cases h1
        | nil =>
          rw [he] at h1
          rw [ipv4OptionErrors_ts_false pos r he]
          exact h1
      rw [h1']
      cases h2 : interpretAll tl false true with
      | error e => rw [h2] at h; cases h
      | ok rest =>
        rw [h2] at h
        rw [ih rest h2]
        exact h

private theorem ipv4Meaning_sending_eq_recv_no_opts (b : Bytes) (hhl : v4HeaderLen b = 20) :
    ipv4Meaning b true true = ipv4Meaning b false true := by
  unfold ipv4Meaning
  rw [hhl]
  have hf : (frameIpv4Options 20 (slice b 20 (20 - 20))).items = [] := by
    simp only [Nat.sub_self, slice, List.take_zero]
    rw [frameIpv4Options]
  simp only [hf, interpretAll]

private theorem options_fault_none_iff (w : List UInt8) (hw : WellFormed4 w) :
    Clean4 w ↔
      (frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))).error = none ∧
      ∀ pos o, (pos, o) ∈ (frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))).items →
        ipv4OptionErrors pos o = [] ∧ Ipv4Options.openRoute o = false := by
  have harea : (header4 w).drop 20 = slice w 20 (v4HeaderLen w - 20) := by
    unfold header4 v4HeaderLen slice
    rw [List.drop_take]
  unfold Clean4 optionsFault4 routeOpen4
  rw [harea, optionFault_none_iff]
  set f := frameIpv4Options 20 (slice w 20 (v4HeaderLen w - 20))
  have htlv : ∀ pos t len d, (pos, RawOption.tlv t len d) ∈ f.items → len ≥ 2 ∧ d.length = len - 2 :=
    fun pos t len d hm => frameIpv4Options_tlv_len_aux _ _ (le_refl _) 20 pos t len d hm
  constructor
  · rintro ⟨⟨herr, os, hos⟩, hro⟩
    have hro' : os.any (fun o => o.2.incompleteRoute) = false := by
      simp only [hos] at hro; exact hro
    rw [interpretAll_any_incompleteRoute f.items os hos htlv] at hro'
    have herrs := (Ipv4Decode.interpret_iff f.items).mp ⟨os, hos⟩
    refine ⟨herr, fun pos o hmem => ⟨herrs pos o hmem, ?_⟩⟩
    rw [List.any_eq_false] at hro'
    exact Bool.eq_false_iff.mpr (fun ht => hro' (pos, o) hmem ht)
  · rintro ⟨herr, hall⟩
    obtain ⟨os, hos⟩ := (Ipv4Decode.interpret_iff f.items).mpr (fun pos o hmem => (hall pos o hmem).1)
    refine ⟨⟨herr, os, hos⟩, ?_⟩
    simp only [hos]
    rw [interpretAll_any_incompleteRoute f.items os hos htlv, List.any_eq_false]
    rintro ⟨pos, o⟩ hmem ht
    have := (hall pos o hmem).2
    rw [this] at ht; cases ht

private theorem options_ok_deliver_spec (p : Slice U8) (hl : Usize)
    (h20 : 20 ≤ hl.val) (h60 : hl.val ≤ 60) (hpl : hl.val ≤ p.length) :
    fictionet_proto_ip.ipv4.options_ok p hl .Deliver ⦃ b =>
      b = true ↔
        (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).error = none ∧
        ∀ pos o, (pos, o) ∈ (frameIpv4Options 20 (slice (wire p.val) 20 (hl.val - 20))).items →
          ipv4OptionErrors pos o = [] ∧ Ipv4Options.openRoute o = false ⦄ := by
  unfold fictionet_proto_ip.ipv4.options_ok
  split
  · rename_i hle
    have e : hl.val = 20 := by
      have : hl.val ≤ 20 := by
        have := hle; simp [fictionet_proto_ip.ipv4.HEADER_MIN] at this; scalar_tac
      omega
    simp only [WP.spec_ok, e, Nat.sub_self, slice, List.take_zero, true_iff]
    exact ⟨by simp [frameIpv4Options], fun _ _ h => by simp [frameIpv4Options] at h⟩
  · unfold fictionet_proto_ip.ipv4.options_checked
    step as ⟨s, back, hs, hslen, hback⟩
    step as ⟨src, hsrc, hsrclen⟩
    step as ⟨s2, hs2⟩
    have hheld : (back s2).val.take hl.val = p.val.take hl.val := by
      have hlen : src.val.length = hl.val := by simpa [Slice.length] using hsrclen
      rw [hback, hs2, hsrc]
      have e : (p.val.slice 0 hl.val) = p.val.take hl.val := by simp [List.slice]
      rw [e]
      have := Ipv4Decode.take_setSlice (Std.Array.repeat 60#usize 0#u8).val (p.val.take hl.val)
        (by simp; omega)
      simpa [show (p.val.take hl.val).length = hl.val by simp; omega] using this
    have harea : (Ipv4Options.hb (back s2) hl.val).drop 20 = slice (wire p.val) 20 (hl.val - 20) := by
      have := Ipv4Decode.area_eq p.val hl.val (back s2) hheld
      simpa [wire] using this
    have hc := Ipv4Options.contents_deliver (back s2) hl h20 h60
    rw [harea] at hc
    apply WP.spec_bind hc
    intro r ⟨hr, hiff⟩
    rcases hr with rfl | rfl
    · simp only [WP.spec_ok, true_iff]
      exact hiff.mp rfl
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      intro h; have := hiff.mpr h; cases this

/-- `v4.taken p` accepts iff `WellFormed4 (wire p.val) ∧ Clean4 (wire p.val)`,
returning every decoded IPv4 header field and `V4HeaderTrusted`. -/
theorem taken_spec (p : Slice U8) :
    v4.taken p ⦃ r =>
      match r with
      | none => ¬ (WellFormed4 (wire p.val) ∧ Clean4 (wire p.val))
      | some h =>
          WellFormed4 (wire p.val) ∧ Clean4 (wire p.val) ∧
          V4HeaderTrusted (wire p.val) ∧
          (∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val)) ∧
          h.header_len.val = v4HeaderLen (wire p.val) ∧
          h.total_len.val = v4TotalLength (wire p.val) ∧
          h.tos.val = v4Tos (wire p.val) ∧
          h.identification.val = v4Identification (wire p.val) ∧
          h.dont_fragment = v4DF (wire p.val) ∧
          h.more_fragments = v4MF (wire p.val) ∧
          h.fragment_offset.val = v4FragmentOffset (wire p.val) ∧
          h.ttl.val = v4Ttl (wire p.val) ∧
          h.protocol.val = v4Protocol (wire p.val) ∧
          h.source.val = v4Src (wire p.val) ∧
          h.destination.val = v4Dst (wire p.val) ⦄ := by
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hmin : fictionet_proto_ip.ipv4.HEADER_MIN = 20#usize := by
    unfold fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  unfold v4.taken
  have hdec_step :
      fictionet_proto_ip.ipv4.decode p fictionet_proto_ip.ip.Direction.Deliver =
      (if Slice.len p < 20#usize then ok (.Err .Truncated)
       else do
         let w0 ← fictionet_proto_ip.ipv4.be32 p 0#usize
         let i1 ← w0 >>> 24#i32
         let first ← lift (UScalar.cast .U8 i1)
         if first != 69#u8 then fictionet_proto_ip.ipv4.decode_other p first .Deliver
         else fictionet_proto_ip.ipv4.decode p .Receive) := by
    by_cases h20' : Slice.len p < 20#usize
    · unfold fictionet_proto_ip.ipv4.decode; rw [hmin]; simp only [h20', ↓reduceIte]
    · have hp20' : 20 ≤ p.length := by scalar_tac
      obtain ⟨w0, hw0, _⟩ := ok_of_spec (Ipv4Decode.be32_spec p 0#usize (by scalar_tac))
      obtain ⟨i1, hi1, _⟩ := ok_of_spec (show w0 >>> 24#i32 ⦃ r => r.val = w0.val >>> 24 ⦄ by
        step as ⟨r, hr, _⟩; exact hr)
      have hlhs : fictionet_proto_ip.ipv4.decode p .Deliver =
          (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
           then fictionet_proto_ip.ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
           else fictionet_proto_ip.ipv4.decode p .Receive) := by
        by_cases h69 : ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
        · unfold fictionet_proto_ip.ipv4.decode; rw [hmin]
          simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69]
        · conv_lhs => unfold fictionet_proto_ip.ipv4.decode
          conv_rhs => rw [ite_eq_right_iff.mpr (fun h => absurd h h69)]; unfold fictionet_proto_ip.ipv4.decode
          rw [hmin]
          simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, h69, Bool.false_eq_true]
      have hrhs : (if Slice.len p < 20#usize then ok (.Err .Truncated)
           else do
             let w0 ← fictionet_proto_ip.ipv4.be32 p 0#usize
             let i1 ← w0 >>> 24#i32
             let first ← lift (UScalar.cast .U8 i1)
             if first != 69#u8 then fictionet_proto_ip.ipv4.decode_other p first .Deliver
             else fictionet_proto_ip.ipv4.decode p .Receive) =
          (if ((UScalar.cast .U8 i1 : U8) != 69#u8) = true
           then fictionet_proto_ip.ipv4.decode_other p (UScalar.cast .U8 i1) .Deliver
           else fictionet_proto_ip.ipv4.decode p .Receive) := by
        simp only [h20', ↓reduceIte, hw0, hi1, lift, bind_ok, bind_tc_ok]
      exact hlhs.trans hrhs.symm
  rw [hdec_step]
  by_cases h20 : Slice.len p < 20#usize
  · simp only [h20, ↓reduceIte, bind_ok, WP.spec_ok]
    intro ⟨hw, _⟩; have := hw.1; rw [hlen] at this; scalar_tac
  simp only [h20, ↓reduceIte]
  have hp20 : 20 ≤ p.length := by scalar_tac
  obtain ⟨w0, hw0, hw0v⟩ := ok_of_spec (Ipv4Decode.be32_spec p 0#usize (by scalar_tac))
  change w0.val = be32 (wire p.val) 0 at hw0v
  rw [hw0, bind_ok]
  step as ⟨sh, hsh, _⟩
  simp only [lift, bind_ok]
  set b0 : U8 := UScalar.cast .U8 sh
  have hb0v : b0.val = byteAt (wire p.val) 0 := by
    have hshv : sh.val = be32 (wire p.val) 0 / 2 ^ 24 := by
      rw [hsh, hw0v, Nat.shiftRight_eq_div_pow]
    have hdiv : be32 (wire p.val) 0 / 2 ^ 24 = byteAt (wire p.val) 0 := by
      unfold be32 beNat
      rw [show List.range 4 = [0, 1, 2, 3] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      have hb0 := Ipv6Write.byteAt_lt (wire p.val) 0
      have hb1 := Ipv6Write.byteAt_lt (wire p.val) 1
      have hb2 := Ipv6Write.byteAt_lt (wire p.val) 2
      have hb3 := Ipv6Write.byteAt_lt (wire p.val) 3
      omega
    have hlt256 : byteAt (wire p.val) 0 < 256 := Ipv6Write.byteAt_lt (wire p.val) 0
    rw [show b0.val = sh.val % 2 ^ UScalarTy.U8.numBits from UScalar.cast_val_eq .U8 sh,
      hshv, hdiv]
    exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt256)
  by_cases h69 : b0 != 69#u8
  · simp only [h69, ↓reduceIte]
    unfold fictionet_proto_ip.ipv4.decode_other
    rw [hmin]
    step as ⟨ver, hver, _⟩
    have hverv : ver.val = byteAt (wire p.val) 0 / 16 := by
      rw [hver, hb0v, Nat.shiftRight_eq_div_pow]
    by_cases hv4 : ver != 4#u8
    · simp only [hv4, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have h4 : ver = 4#u8 := UScalar.eq_of_val_eq (by rw [hverv, hw.2.1]; rfl)
      simp [h4] at hv4
    simp only [hv4, Bool.false_eq_true, ↓reduceIte]
    have hv4eq : byteAt (wire p.val) 0 / 16 = 4 := by
      have hveq : ver = 4#u8 := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hv4)
      rw [← hverv, hveq]; rfl
    simp only [lift, bind_ok]
    have hlow_lt : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
      rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    obtain ⟨hl, hhl_op, hhl⟩ := ok_of_spec (show (UScalar.cast .Usize (b0 &&& 15#u8) : Usize) * 4#usize ⦃ x =>
        x.val = (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val * 4 ⦄ by
      step as ⟨x, hx⟩; exact hx)
    rw [hhl_op, bind_ok]
    have hihl : v4Ihl (wire p.val) = b0.val % 16 := by unfold v4Ihl; rw [hb0v]
    have hhlv : hl.val = v4HeaderLen (wire p.val) := by
      rw [hhl, U8.cast_Usize_val_eq, UScalar.val_and, v4HeaderLen, hihl]
      rw [show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have hhl60 : hl.val ≤ 60 := by
      rw [hhlv]; unfold v4HeaderLen v4Ihl; omega
    by_cases hbad_ihl : hl < 20#usize
    · simp only [hbad_ihl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩; have := hw.2.2.1; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_ihl, ↓reduceIte]
    have hhl20 : 20 ≤ hl.val := by scalar_tac
    have hihl5 : 5 ≤ v4Ihl (wire p.val) := by unfold v4HeaderLen at hhlv; omega
    by_cases htrunc_hl : Slice.len p < hl
    · simp only [htrunc_hl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.1; have := hw.2.2.2.2.1
      rw [hlen] at this; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [htrunc_hl, ↓reduceIte]
    have hpl_hl : hl.val ≤ p.length := by scalar_tac
    step as ⟨hdr, hhdr⟩
    have hhdrlen : hdr.length = hl.val := by
      simp [Slice.length, hhdr, List.slice, show hl.val ≤ p.val.length from by simpa [Slice.length] using hpl_hl]
    have hhdr_w : wire hdr.val = header4 (wire p.val) := by
      rw [hhdr, wire_eq]
      unfold header4
      simp only [List.slice, slice, wire, List.drop_zero, List.map_take, hhlv, v4HeaderLen, Nat.sub_zero]
    obtain ⟨ck, hck, hck_spec⟩ := ok_of_spec (IpCodecWire.checksum_verifies hdr)
    rw [hck, bind_ok]
    by_cases hbad_ck : ck != 0#u16
    · simp only [hbad_ck, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have hck0 : ck = 0#u16 := UScalar.eq_of_val_eq (by
        have := hck_spec.mpr (by change ChecksumVerifies (wire hdr.val); rw [hhdr_w]; exact hw.2.2.2.2.2)
        rw [this]; rfl)
      simp [hck0] at hbad_ck
    simp only [hbad_ck, Bool.false_eq_true, ↓reduceIte]
    have hck_ok : ChecksumVerifies (header4 (wire p.val)) := by
      have hck0 : ck.val = 0 := by simpa using hbad_ck
      rw [← hhdr_w]; exact hck_spec.mp hck0
    obtain ⟨tl16, htl16, htl16v⟩ := ok_of_spec (Ipv4Decode.be16_spec p 2#usize (by scalar_tac))
    rw [htl16, bind_ok]
    set tl : Usize := UScalar.cast .Usize tl16
    have htlv : tl.val = v4TotalLength (wire p.val) := by
      have htl_eq : tl.val = tl16.val := by dsimp only [tl]; scalar_tac
      rw [htl_eq]; simpa [v4TotalLength, wire] using htl16v
    by_cases hbad_tl : tl < hl
    · simp only [hbad_tl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.1; unfold v4HeaderLen at hhlv; scalar_tac
    simp only [hbad_tl, ↓reduceIte]
    have hhl_le_tl : v4Ihl (wire p.val) * 4 ≤ v4TotalLength (wire p.val) := by
      unfold v4HeaderLen at hhlv; scalar_tac
    by_cases htrunc_tl : Slice.len p < tl
    · simp only [htrunc_tl, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨hw, _⟩
      have := hw.2.2.2.2.1; rw [hlen] at this; scalar_tac
    simp only [htrunc_tl, ↓reduceIte]
    have htl_le_p : v4TotalLength (wire p.val) ≤ (wire p.val).length := by
      rw [hlen]; scalar_tac
    have hwf : WellFormed4 (wire p.val) :=
      ⟨by rw [hlen]; exact hp20, hv4eq, hihl5, hhl_le_tl, htl_le_p, hck_ok⟩
    obtain ⟨optok, hoptok, hopt_iff⟩ := ok_of_spec (options_ok_deliver_spec p hl hhl20 hhl60 hpl_hl)
    rw [hoptok, bind_ok]
    rw [hhlv] at hopt_iff
    by_cases hopt : optok = true
    · simp only [hopt, ↓reduceIte]
      have hclean : Clean4 (wire p.val) := (options_fault_none_iff (wire p.val) hwf).mpr (hopt_iff.mp hopt)
      obtain ⟨h, hh, hf1, hf2, hf⟩ := ok_of_spec (Ipv4Decode.fields_spec p hl tl hp20)
      rw [hh, bind_ok, bind_ok, WP.spec_ok]
      have htrust : V4HeaderTrusted (wire p.val) := ⟨hwf.1, hwf.2.1, hwf.2.2.1, by rw [← hhlv]; omega, hck_ok⟩
      have hmean : ∃ d, ipv4Meaning (wire p.val) = some d ∧ d.payload = payload4 (wire p.val) := by
        obtain ⟨herr, hall⟩ := hopt_iff.mp hopt
        have hhi : ∃ os, interpretAll (frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20))).items = .ok os := by
          exact (Ipv4Decode.interpret_iff _).mpr (fun pos o hmem => (hall pos o hmem).1)
        obtain ⟨os, hos⟩ := hhi
        unfold ipv4Meaning
        have hcond : (wire p.val).length ≥ 20 ∧ v4Ihl (wire p.val) ≥ 5 ∧
            v4HeaderLen (wire p.val) ≤ v4TotalLength (wire p.val) ∧
            v4TotalLength (wire p.val) ≤ (wire p.val).length ∧
            (frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20))).error = none :=
          ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, herr⟩
        simp only [hcond, and_self, ↓reduceIte, hos]
        refine ⟨_, rfl, ?_⟩
        rfl
      obtain ⟨f1, f2, _, f4, f5, f6, f7, f8, _, f10, f11⟩ := hf
      refine ⟨hwf, hclean, htrust, hmean, ?_, ?_, f1, f2, f4, f5, f6, f7, f8, f10, f11⟩
      · rw [hf1, hhlv]
      · rw [hf2, htlv]
    · simp only [hopt, Bool.false_eq_true, ↓reduceIte, bind_ok, WP.spec_ok]
      intro ⟨_, hclean⟩
      exact hopt (hopt_iff.mpr ((options_fault_none_iff (wire p.val) hwf).mp hclean))
  · simp only [h69, Bool.false_eq_true, ↓reduceIte]
    have hb0_69 : byteAt (wire p.val) 0 = 69 := by
      have heq : b0 = 69#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr h69)
      rw [← hb0v, heq]; rfl
    have hihl_5 : v4Ihl (wire p.val) = 5 := by unfold v4Ihl; rw [hb0_69]
    have hhl_20 : v4HeaderLen (wire p.val) = 20 := by unfold v4HeaderLen; rw [hihl_5]
    have hframe_empty : frameIpv4Options 20 (slice (wire p.val) 20 (v4HeaderLen (wire p.val) - 20)) =
        { items := [], error := none, padStart := 20, padding := [] } := by
      rw [hhl_20]; simp [slice, frameIpv4Options]
    obtain ⟨r, hr, hspec⟩ := ok_of_spec (Ipv4Decode.ipv4_header_decode p)
    rw [hr, bind_ok]
    cases r with
    | Ok h =>
      simp only [WP.spec_ok]
      obtain ⟨_, htrust, hhl_tl, htl_len, ⟨d, hmd, hdp⟩, fhl, ftl, f1, f2, _, f4, f5, f6, f7, f8, _, f10, f11⟩ := hspec
      have hwf : WellFormed4 (wire p.val) :=
        ⟨htrust.1, htrust.2.1, htrust.2.2.1, hhl_tl, htl_len, htrust.2.2.2.2⟩
      have hclean : Clean4 (wire p.val) :=
        (options_fault_none_iff (wire p.val) hwf).mpr ⟨by rw [hframe_empty], fun _ _ hm => by rw [hframe_empty] at hm; cases hm⟩
      have hdp' : d.payload = payload4 (wire p.val) := by
        rw [hdp, fhl, ftl]; rfl
      exact ⟨hwf, hclean, htrust, ⟨d, hmd, hdp'⟩, fhl, ftl, f1, f2, f4, f5, f6, f7, f8, f10, f11⟩
    | Err e =>
      simp only [WP.spec_ok]
      intro ⟨hwf, _⟩
      obtain ⟨_, herr⟩ := hspec
      cases e with
      | Truncated =>
        change Ipv4HasError (wire p.val) .truncated at herr
        unfold Ipv4HasError at herr
        rcases herr with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
        · have := hwf.1; omega
        · have := hwf.2.2.2.1; have := hwf.2.2.2.2.1; unfold v4HeaderLen at *; omega
        · have := hwf.2.2.2.2.1; omega
      | BadVersion =>
        change Ipv4HasError (wire p.val) .badVersion at herr
        exact herr.2 hwf.2.1
      | BadIhl =>
        change Ipv4HasError (wire p.val) .badIhl at herr
        have := herr.2; have := hwf.2.2.1; omega
      | BadChecksum =>
        change Ipv4HasError (wire p.val) .badChecksum at herr
        have hck_w : ChecksumVerifies ((wire p.val).take (v4HeaderLen (wire p.val))) := hwf.2.2.2.2.2
        exact herr.2.2.2 hck_w
      | BadTotalLength =>
        change Ipv4HasError (wire p.val) .badTotalLength at herr
        have := herr.2; have := hwf.2.2.2.1; unfold v4HeaderLen at *; omega
      | Option =>
        obtain ⟨q, hq⟩ := herr
        rcases hq with h | h | h | h | h <;>
          (change Ipv4HasError (wire p.val) _ at h; dsimp only [Ipv4HasError, Ipv4OptionsError] at h; rw [hframe_empty] at h; simp at h)

/-! ## `v4.Host.addressed4` against `Addressed4 (hostOf c e4 e6)` -/

/-- The source is bad for IPv4 arrival against `e4`. -/
def SrcBad4 (e4 : List Cidr4) (s d : U32) : Prop :=
  14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127 ∨
    ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val

/-- The destination is one of `e4`'s addresses. -/
def IsLocal4 (e4 : List Cidr4) (d : U32) : Prop :=
  ∃ e ∈ e4, e.address.val = d.val

/-- The destination is a broadcast `e4` takes. -/
def IsBcast4 (e4 : List Cidr4) (d : U32) : Prop :=
  d.val = 4294967295 ∨ d.val = 0 ∨ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val

private theorem broadcast_of_spec (e : Cidr4) :
    v4.broadcast_of e ⦃ o =>
      match o with
      | none => ¬ e.«prefix».val < 31
      | some b => e.«prefix».val < 31 ∧ b.bv = directed e ⦄ := by
  unfold v4.broadcast_of
  by_cases h31 : e.«prefix» >= 31#u8
  · simp only [h31, ↓reduceIte, WP.spec_ok]; scalar_tac
  · simp only [h31, ↓reduceIte]
    have hlt : e.«prefix».val < 31 := by scalar_tac
    obtain ⟨m, hm, hmbv⟩ := ok_of_spec (mask4_spec e.«prefix»)
    rw [hm, bind_ok, lift, bind_ok, lift, bind_ok, lift, bind_ok, WP.spec_ok]
    refine ⟨hlt, ?_⟩
    unfold directed
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hmbv]

private def classify4F (cast : v4.Cast4) (e : Cidr4) (d : U32) : v4.Cast4 :=
  match cast with
  | .Not =>
      if e.address = d then .Ours
      else if e.«prefix».val < 31 ∧ directed e = d.bv then .Broadcast
      else .Not
  | c => c

private theorem classify4_spec (cast : v4.Cast4) (e : Cidr4) (d : U32) :
    v4.classify4 cast e d ⦃ r => r = classify4F cast e d ⦄ := by
  unfold v4.classify4
  cases cast with
  | Ours | Broadcast | Multicast => simp [classify4F]
  | Not =>
    simp only [bind_ok, ↓reduceIte]
    by_cases ha : e.address = d
    · simp [ha, classify4F]
    · simp only [ha, ↓reduceIte]
      obtain ⟨o, ho, hov⟩ := ok_of_spec (broadcast_of_spec e)
      rw [ho, bind_ok]
      cases o with
      | none => simp [classify4F, ha, hov]
      | some b =>
        obtain ⟨hlt, hbv⟩ := hov
        by_cases hbd : b = d
        · have hd : directed e = d.bv := by rw [← hbv, hbd]
          simp [classify4F, ha, hlt, hd, hbd]
        · have hd : directed e ≠ d.bv := fun h => hbd (UScalar.eq_of_val_eq (by show b.bv.toNat = d.bv.toNat; rw [hbv, h]))
          simp [classify4F, ha, hlt, hd, hbd]

private def final4F (cast : v4.Cast4) (link : fictionet_interface_packets.LinkCast) : v4.Cast4 :=
  match cast, link with
  | .Ours, .Broadcast => .Not
  | c, _ => c

private theorem addressed4_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (hany : host.config.any_ip = false)
    (s d : U32) (link : fictionet_interface_packets.LinkCast)
    (a : Slice Cidr4) (hle : host.v4_len.val ≤ a.length) :
    ∀ (n : Nat) (at' : Usize) (cast : v4.Cast4), host.v4_len.val - at'.val ≤ n →
      v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.identification host.limit host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 s d link cast a at' ⦃ r =>
        r =
          if ∃ e ∈ (a.val.take host.v4_len.val).drop at'.val, e.«prefix».val < 31 ∧ directed e = s.bv then .Not
          else final4F (((a.val.take host.v4_len.val).drop at'.val).foldl (fun c e => classify4F c e d) cast) link ⦄ := by
  intro n
  induction n with
  | zero =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    have hge : ¬ at' < host.v4_len := by scalar_tac
    have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp only [hge, ↓reduceIte, hnil, List.not_mem_nil, false_and, exists_false, List.foldl_nil]
    cases cast <;> cases link <;> simp [final4F, v4.Host.any_ip_ours4, hany]
  | succ n ih =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    by_cases hlt : at' < host.v4_len
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at'.val < host.v4_len.val := by scalar_tac
      have hdrop : (a.val.take host.v4_len.val).drop at'.val =
          a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) ::
          (a.val.take host.v4_len.val).drop (at'.val + 1) := by
        have hlt_t : at'.val < (a.val.take host.v4_len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; omega
        rw [List.drop_eq_getElem_cons hlt_t, List.getElem_take]
      step as ⟨e, he⟩
      have he_eq : e = a.val[at'.val]'(by have := hle; simp [Slice.length] at this; omega) := by
        simpa [getElem!_pos, Slice.length] using he
      obtain ⟨o, ho, hov⟩ := ok_of_spec (broadcast_of_spec e)
      rw [ho, bind_ok]
      cases o with
      | none =>
        obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
        rw [hc1, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 c1 (by scalar_tac))
        intro r hr
        rw [hr, hat1, hc1v, hdrop, ← he_eq]
        simp [hov]
      | some b =>
        obtain ⟨hp31, hbv⟩ := hov
        by_cases hbs : b = s
        · simp only [hbs, ↓reduceIte, WP.spec_ok]
          rw [hdrop, ← he_eq]
          have hdir : directed e = s.bv := by rw [← hbv, hbs]
          have hex : ∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv := ⟨e, List.mem_cons_self, hp31, hdir⟩
          simp only [hex, ↓reduceIte]
        · simp only [hbs, ↓reduceIte]
          have hdir : directed e ≠ s.bv := fun h => hbs (UScalar.eq_of_val_eq (by show b.bv.toNat = s.bv.toNat; rw [hbv, h]))
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
          rw [hc1, bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 c1 (by scalar_tac))
          intro r hr
          rw [hr, hat1, hc1v, hdrop, ← he_eq]
          have hmem_iff : (∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv) ↔
              (∃ x ∈ (a.val.take host.v4_len.val).drop (at'.val + 1),
              x.«prefix».val < 31 ∧ directed x = s.bv) := by
            simp [hdir]
          simp only [hmem_iff, List.foldl_cons]
    · simp only [hlt, ↓reduceIte]
      have hge : host.v4_len.val ≤ at'.val := by scalar_tac
      have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      simp only [hnil, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.foldl_nil]
      cases cast <;> cases link <;> simp [final4F, v4.Host.any_ip_ours4, hany]

private theorem foldl_classify4_keep (l : List Cidr4) (d : U32) (c : v4.Cast4) (hne : c ≠ .Not) :
    l.foldl (fun acc e => classify4F acc e d) c = c := by
  induction l generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have : classify4F c x d = c := by cases c <;> simp_all [classify4F]
    rw [this]; exact ih c hne

private theorem foldl_classify4_not (l : List Cidr4) (d : U32)
    (H : ∀ e ∈ l, ∀ f ∈ l, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat) :
    l.foldl (fun acc e => classify4F acc e d) .Not =
      if ∃ e ∈ l, e.address.val = d.val then .Ours
      else if ∃ e ∈ l, e.«prefix».val < 31 ∧ (directed e).toNat = d.val then .Broadcast
      else .Not := by
  induction l with
  | nil => simp
  | cons e t ih =>
    have Ht : ∀ x ∈ t, ∀ y ∈ t, y.«prefix».val < 31 → x.address.val ≠ (directed y).toNat :=
      fun x hx y hy => H x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    rw [List.foldl_cons]
    by_cases ha : e.address = d
    · have hstep : classify4F .Not e d = .Ours := by simp [classify4F, ha]
      rw [hstep, foldl_classify4_keep t d .Ours (by simp)]
      have hex : ∃ x ∈ e :: t, x.address.val = d.val := ⟨e, List.mem_cons_self, by rw [ha]⟩
      simp only [hex, ↓reduceIte]
    · have hav : e.address.val ≠ d.val := fun h => ha (UScalar.eq_of_val_eq h)
      by_cases hb : e.«prefix».val < 31 ∧ directed e = d.bv
      · have hstep : classify4F .Not e d = .Broadcast := by simp [classify4F, ha, hb]
        rw [hstep, foldl_classify4_keep t d .Broadcast (by simp)]
        have hbv : (directed e).toNat = d.val := by rw [hb.2]; rfl
        have hno : ¬ ∃ x ∈ e :: t, x.address.val = d.val := by
          rintro ⟨x, hx, hxv⟩
          exact H x hx e List.mem_cons_self hb.1 (by rw [hxv, hbv])
        have hyes : ∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val :=
          ⟨e, List.mem_cons_self, hb.1, hbv⟩
        simp only [hno, hyes, ↓reduceIte]
      · have hstep : classify4F .Not e d = .Not := by simp [classify4F, ha, hb]
        rw [hstep, ih Ht]
        have hbv : ¬ (e.«prefix».val < 31 ∧ (directed e).toNat = d.val) := by
          rintro ⟨h1, h2⟩
          exact hb ⟨h1, BitVec.eq_of_toNat_eq (by rw [h2]; rfl)⟩
        have h1 : (∃ x ∈ e :: t, x.address.val = d.val) ↔ ∃ x ∈ t, x.address.val = d.val := by simp [hav]
        have h2 : (∃ x ∈ e :: t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val) ↔
            ∃ x ∈ t, x.«prefix».val < 31 ∧ (directed x).toNat = d.val := by simp [hbv]
        simp only [h1, h2]

/-- Functional specification of `v4.Host.addressed4` under `ConfigOk`. -/
theorem addressed4_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (hok : ConfigOk c e4 e6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (hany : host.config.any_ip = false)
    (s d : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host s d link ⦃ r =>
      r =
        if SrcBad4 e4 s d then .Not
        else if IsLocal4 e4 d then final4F .Ours link
        else if IsBcast4 e4 d then .Broadcast
        else if d.val = 3758096385 then .Multicast
        else .Not ⦄ := by
  unfold v4.Host.addressed4
  step as ⟨i, hi, _⟩
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2, _⟩
  have eiv : i.val = s.val / 268435456 := by rw [hi, Nat.shiftRight_eq_div_pow]
  have ei1v : i1.val = s.val / 16777216 := by rw [hi1, Nat.shiftRight_eq_div_pow]
  have ei2v : i2.val = d.val / 16777216 := by rw [hi2, Nat.shiftRight_eq_div_pow]
  by_cases hbad : ((i >= 14#u32) || (i1 = 127#u32)) || (i2 = 127#u32)
  · simp only [hbad, ↓reduceIte, WP.spec_ok]
    have hsb : SrcBad4 e4 s d := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with (h | h) | h
      · left; rw [← eiv]; scalar_tac
      · right; left; rw [← ei1v, h]; rfl
      · right; right; left; rw [← ei2v, h]; rfl
    simp [hsb]
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
    have hnb : ¬ (14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127) := by
      rintro (h | h | h)
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; left; scalar_tac)
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; right; exact UScalar.eq_of_val_eq (by rw [ei1v, h]; rfl))
      · exact hbad (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; exact UScalar.eq_of_val_eq (by rw [ei2v, h]; rfl))
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    have hown_facts : ∀ e ∈ e4, e.address.val ≠ 4294967295 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 3758096385 := by
      intro e he
      obtain ⟨_, h0, _, h224, _⟩ := hok.2.2.1 e he
      omega
    have hdir_ne : ∀ e ∈ e4, ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat :=
      fun e he f hf hp => (hok.2.2.1 e he).2.2.2.2 f hf hp
    have hrun : ∀ (c0 : v4.Cast4),
        (do
          let addresses ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
          v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
            host.last4 host.last6 host.identification host.limit host.icmp host.payload_max
            host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
            host.routes4 host.routes6 s d link c0 addresses 0#usize) ⦃ r =>
          r =
            if ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val then .Not
            else final4F (e4.foldl (fun acc e => classify4F acc e d) c0) link ⦄ := by
      intro c0
      rw [hs4, bind_ok]
      apply WP.spec_mono (addressed4_loop_spec mem host hany s d link s4 hs4le host.v4_len.val 0#usize c0 (by simp))
      intro r hr
      rw [hr]
      have hdrop0 : (s4.val.take host.v4_len.val).drop (0#usize : Usize).val = e4 := by
        simp [hs4eq]
      rw [hdrop0]
      have hiff : (∃ e ∈ e4, e.«prefix».val < 31 ∧ directed e = s.bv) ↔
          (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) := by
        constructor <;> rintro ⟨e, he, hp, hd⟩ <;> refine ⟨e, he, hp, ?_⟩
        · rw [hd]; rfl
        · exact BitVec.eq_of_toNat_eq (by rw [hd]; rfl)
      by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
      · simp [hiff.mpr hsb', hsb']
      · simp [mt hiff.mp hsb', hsb']
    by_cases hbc0 : (d = core.num.U32.MAX) || (d = 0#u32)
    · simp only [hbc0, ↓reduceIte, bind_ok]
      apply WP.spec_mono (hrun .Broadcast)
      intro r hr
      have hd0m : d.val = 4294967295 ∨ d.val = 0 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbc0
        rcases hbc0 with h | h <;> [left; right] <;> rw [h]
        · exact hmax
        · rfl
      have hnot_loc : ¬ IsLocal4 e4 d := by
        rintro ⟨e, he, h⟩
        rcases hd0m with e1 | e1
        · exact (hown_facts e he).1 (h.trans e1)
        · exact (hown_facts e he).2.1 (h.trans e1)
      have hbcast : IsBcast4 e4 d := by
        rcases hd0m with e1 | e1 <;> [exact Or.inl e1; exact Or.inr (Or.inl e1)]
      rw [hr, foldl_classify4_keep e4 d .Broadcast (by simp)]
      by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
      · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
        simp [hsb', hsb]
      · have hnsb : ¬ SrcBad4 e4 s d := by
          unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
        simp [hsb', hnsb, hnot_loc, hbcast, final4F]
    · simp only [hbc0, Bool.false_eq_true, ↓reduceIte]
      have hnd0m : d.val ≠ 4294967295 ∧ d.val ≠ 0 := by
        constructor <;> intro h <;> apply hbc0 <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
        · left; exact UScalar.eq_of_val_eq (by rw [h, hmax])
        · right; exact UScalar.eq_of_val_eq (by rw [h]; rfl)
      by_cases hmc : d = 3758096385#u32
      · rw [ite_eq_left_iff.mpr (fun h => absurd hmc h), bind_ok]
        apply WP.spec_mono (hrun .Multicast)
        intro r hr
        have hdv : d.val = 3758096385 := by rw [hmc]; rfl
        have hnot_loc : ¬ IsLocal4 e4 d := by
          rintro ⟨e, he, h⟩; exact (hown_facts e he).2.2 (h.trans hdv)
        have hnot_bc : ¬ IsBcast4 e4 d := by
          rintro (h | h | ⟨e, he, hp, h⟩)
          · omega
          · omega
          · have hlt224 := (hok.2.2.1 e he).2.2.2.1
            by_cases hp0 : e.«prefix».val = 0
            · have : (directed e).toNat = 4294967295 := by simp [directed, maskOf, hp0]
              omega
            · have hbit1 : (directed e)[1] = true := by
                simp only [directed, BitVec.getElem_or, BitVec.getElem_not]
                have hm1 : (maskOf e.«prefix».val)[1] = false := by
                  unfold maskOf
                  have hne0 : ¬ e.«prefix».val = 0 := hp0
                  have hlt32 : ¬ e.«prefix».val ≥ 32 := by omega
                  simp only [hne0, hlt32, ↓reduceIte, BitVec.getElem_shiftLeft]
                  have : (1 : Nat) < 32 - e.«prefix».val := by omega
                  simp [this]
                simp [hm1]
              have hb1 : (directed e).toNat.testBit 1 = true := by
                have htb : (directed e)[1] = (directed e).toNat.testBit 1 := BitVec.getElem_eq_testBit_toNat _ _ (by omega)
                rw [← htb]; exact hbit1
              rw [h, hdv] at hb1
              have htb : Nat.testBit 3758096385 1 = false := by decide
              rw [htb] at hb1; cases hb1
        rw [hr, foldl_classify4_keep e4 d .Multicast (by simp)]
        by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
        · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, hnot_loc, hnot_bc, hdv, ↓reduceIte, final4F]
      · simp only [hmc, ↓reduceIte, bind_ok]
        apply WP.spec_mono (hrun .Not)
        intro r hr
        have hnmc : d.val ≠ 3758096385 := fun h => hmc (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [hr, foldl_classify4_not e4 d hdir_ne]
        by_cases hsb' : ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val
        · have hsb : SrcBad4 e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 e4 s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, ↓reduceIte]
          by_cases hloc : IsLocal4 e4 d
          · have hloc' : ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
          · have hloc' : ¬ ∃ e ∈ e4, e.address.val = d.val := hloc
            simp only [hloc, hloc', ↓reduceIte]
            have hbc_iff : IsBcast4 e4 d ↔ ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val := by
              unfold IsBcast4; simp [hnd0m.1, hnd0m.2]
            by_cases hbc : IsBcast4 e4 d
            · simp only [hbc, hbc_iff.mp hbc, ↓reduceIte, final4F]
            · simp only [hbc, mt hbc_iff.mpr hbc, hnmc, ↓reduceIte, final4F]

private theorem broadcast4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (x : U32) :
    (hostOf c e4 e6).broadcast4 (natBytes 4 x.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val := by
  simp only [hostOf, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hp, hbytes⟩
    exact ⟨e, he, hp, (natBytes4_inj x.val (directed e).toNat (u32_lt x) (directed e).isLt hbytes).symm⟩
  · rintro ⟨e, he, hp, hv⟩
    exact ⟨e, he, hp, by rw [hv]⟩

private theorem local4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (x : U32) :
    (hostOf c e4 e6).local4 (natBytes 4 x.val) = true ↔ IsLocal4 e4 x := by
  simp only [hostOf, IsLocal4, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hbytes⟩
    exact ⟨e, he, (natBytes4_inj x.val e.address.val (u32_lt x) (u32_lt e.address) hbytes).symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by rw [hv]⟩

private theorem groups4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (x : U32) :
    (hostOf c e4 e6).groups4 (natBytes 4 x.val) = true ↔ x.val = 3758096385 := by
  have hall : ([224, 0, 0, 1] : List UInt8) = natBytes 4 3758096385 := by decide
  simp only [hostOf, beq_iff_eq, hall]
  exact ⟨fun h => natBytes4_inj x.val 3758096385 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

private theorem zero4_natBytes (x : U32) : zero4 (natBytes 4 x.val) = true ↔ x.val = 0 := by
  have h0 : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
  simp only [zero4, beq_iff_eq, h0]
  exact ⟨fun h => natBytes4_inj x.val 0 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

private theorem limited4_natBytes (x : U32) : limited4 (natBytes 4 x.val) = true ↔ x.val = 4294967295 := by
  have hm : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
  simp only [limited4, beq_iff_eq, hm]
  exact ⟨fun h => natBytes4_inj x.val 4294967295 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

private theorem loopback4_natBytes (x : U32) : loopback4 (natBytes 4 x.val) = true ↔ x.val / 16777216 = 127 := by
  unfold loopback4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp

private theorem multicast4_natBytes (x : U32) : multicast4 (natBytes 4 x.val) = true ↔ x.val / 268435456 = 14 := by
  unfold multicast4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

private theorem classE4_natBytes (x : U32) : classE4 (natBytes 4 x.val) = true ↔ 15 ≤ x.val / 268435456 := by
  unfold classE4
  have hlt := u32_lt x
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

private theorem broadcastTo4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (d : U32) :
    broadcastTo4 (hostOf c e4 e6) (natBytes 4 d.val) = true ↔ IsBcast4 e4 d := by
  unfold broadcastTo4 IsBcast4
  simp only [Bool.or_eq_true, limited4_natBytes, zero4_natBytes, broadcast4_hostOf_iff]
  tauto

private theorem validSource4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (s : U32) :
    validSource4 (hostOf c e4 e6) (natBytes 4 s.val) = true ↔
      ¬ (14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨
        ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) := by
  unfold validSource4
  have hlt := u32_lt s
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    limited4_natBytes, broadcast4_hostOf_iff, multicast4_natBytes, loopback4_natBytes, classE4_natBytes]
  constructor
  · rintro ⟨⟨⟨⟨hnlim, hnbc⟩, hnmc⟩, hnlb⟩, hne⟩
    rintro (h14 | h127 | hdir)
    · have : s.val / 268435456 = 14 ∨ 15 ≤ s.val / 268435456 := by omega
      rcases this with h | h
      · exact hnmc h
      · exact hne h
    · exact hnlb h127
    · exact hnbc hdir
  · intro h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro hlim; exact h (Or.inl (by omega))
    · intro hdir; exact h (Or.inr (Or.inr hdir))
    · intro hmc; exact h (Or.inl (by omega))
    · intro hlb; exact h (Or.inr (Or.inl hlb))
    · intro he; exact h (Or.inl (by omega))

private theorem destined4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (d : U32) :
    destined4 (hostOf c e4 e6) (natBytes 4 d.val) = true ↔
      d.val / 16777216 ≠ 127 ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ d.val = 3758096385) := by
  unfold destined4
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    loopback4_natBytes, local4_hostOf_iff, broadcastTo4_hostOf_iff, groups4_hostOf_iff, multicast4_natBytes]
  constructor
  · rintro ⟨h127, (hl | hb) | ⟨_, hg⟩⟩
    · exact ⟨h127, Or.inl hl⟩
    · exact ⟨h127, Or.inr (Or.inl hb)⟩
    · exact ⟨h127, Or.inr (Or.inr hg)⟩
  · rintro ⟨h127, hl | hb | hg⟩
    · exact ⟨h127, Or.inl (Or.inl hl)⟩
    · exact ⟨h127, Or.inl (Or.inr hb)⟩
    · exact ⟨h127, Or.inr ⟨by omega, hg⟩⟩

private theorem local4_facts (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) (d : U32) (hl : IsLocal4 e4 d) :
    ¬ IsBcast4 e4 d ∧ d.val / 268435456 < 14 ∧ d.val / 16777216 ≠ 0 ∧ d.val / 16777216 ≠ 127 := by
  obtain ⟨e, he, hv⟩ := hl
  obtain ⟨_, h0, h127, h224, hnd⟩ := hok.2.2.1 e he
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (h1 | h2 | ⟨f, hf, hp, hd⟩)
  · omega
  · omega
  · exact hnd f hf hp (by omega)

/-- `addressed4` returns non-`Not` iff `Addressed4 (hostOf c e4 e6)` holds. -/
theorem addressed4_iff_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) (w : List UInt8) (hw : 20 ≤ w.length)
    (s d : U32) (hs : s.val = v4Src w) (hd : d.val = v4Dst w)
    (link : fictionet_interface_packets.LinkCast) :
    let cast :=
      if SrcBad4 e4 s d then v4.Cast4.Not
      else if IsLocal4 e4 d then final4F .Ours link
      else if IsBcast4 e4 d then .Broadcast
      else if d.val = 3758096385 then .Multicast
      else .Not
    (cast ≠ .Not ↔ Addressed4 (hostOf c e4 e6) w (castOf link)) ∧
    (cast = .Ours ↔ Addressed4 (hostOf c e4 e6) w (castOf link) ∧ IsLocal4 e4 d ∧ link ≠ .Broadcast) ∧
    (cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6) w (castOf link) ∧ IsBcast4 e4 d ∧ ¬ IsLocal4 e4 d) ∧
    (cast = .Multicast ↔ Addressed4 (hostOf c e4 e6) w (castOf link) ∧ d.val = 3758096385 ∧ ¬ IsLocal4 e4 d ∧ ¬ IsBcast4 e4 d) := by
  have hsrc_eq : source4 w = natBytes 4 s.val := by
    have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
    have h := natBytes_addr4 (source4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (source4 w) 0 4 = s.val := by
      rw [hs]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt s)]
  have hdst_eq : destination4 w = natBytes 4 d.val := by
    have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have h := natBytes_addr4 (destination4 w) h4
    rw [← h]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have hbe : beNat (destination4 w) 0 4 = d.val := by
      rw [hd]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [hbe, Nat.mod_eq_of_lt (u32_lt d)]
  have haddr : Addressed4 (hostOf c e4 e6) w (castOf link) ↔
      ¬ SrcBad4 e4 s d ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ d.val = 3758096385) ∧
      (link = .Broadcast → IsBcast4 e4 d ∨ d.val / 268435456 = 14) := by
    unfold Addressed4 SrcBad4
    rw [hsrc_eq, hdst_eq, destined4_hostOf_iff, validSource4_hostOf_iff,
      Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
    have hlink : castOf link = .broadcast ↔ link = .Broadcast := by cases link <;> simp [castOf]
    rw [hlink]
    constructor
    · rintro ⟨⟨hd127, hdest⟩, hvs, hbc⟩
      refine ⟨?_, hdest, hbc⟩
      rintro (h14 | hs127 | hd | hdir)
      · exact hvs (Or.inl h14)
      · exact hvs (Or.inr (Or.inl hs127))
      · exact hd127 hd
      · exact hvs (Or.inr (Or.inr hdir))
    · rintro ⟨hnsb, hdest, hbc⟩
      refine ⟨⟨fun h => hnsb (Or.inr (Or.inr (Or.inl h))), hdest⟩, ?_, hbc⟩
      rintro (h14 | hs127 | hdir)
      · exact hnsb (Or.inl h14)
      · exact hnsb (Or.inr (Or.inl hs127))
      · exact hnsb (Or.inr (Or.inr (Or.inr hdir)))
  dsimp only
  by_cases hsb : SrcBad4 e4 s d
  · simp [hsb, haddr]
  · by_cases hloc : IsLocal4 e4 d
    · obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 hok d hloc
      cases link <;> simp [hsb, hloc, final4F, haddr, hnb, show ¬ d.val / 268435456 = 14 by omega]
    · by_cases hbc : IsBcast4 e4 d
      · simp [hsb, hloc, hbc, haddr]
      · by_cases hmc : d.val = 3758096385
        · simp [hsb, hloc, hbc, hmc, haddr]
        · simp [hsb, hloc, hbc, hmc, haddr]

/-! ## `v4.send` specification -/

private theorem drop_setSlice_same {α : Type} (l s : List α) (n : Nat) (h : n + s.length ≤ l.length) :
    (l.setSlice! n s).drop n = s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have h1 : (l.take n).length = n := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  simp [Nat.min_eq_left (by omega : s.length ≤ l.length - n)]

private theorem v4_icmp_write_ok (msg : fictionet_proto_ip.icmp.Message) (s2 : Slice U8)
    (hlen8 : 8 ≤ s2.length)
    (hmsg : match msg with
      | .V4EchoReply _ => True
      | .V4DestinationUnreachable code .Unused => code.val = 2 ∨ code.val = 3
      | _ => False) :
    ∃ o', fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2 =
      ok ((core.result.Result.Ok 8#usize : core.result.Result Usize fictionet_proto_ip.icmp.Error), o') := by
  have hbr : ∀ {α ε} (x : α),
      core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok x : core.result.Result α ε) =
        ok (.Continue x) := fun _ => rfl
  have hge8 : ¬ Slice.len s2 < 8#usize := by scalar_tac
  cases msg with
  | V4EchoReply e =>
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 0#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4EchoReply e) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 0#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4EchoReply e) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4EchoReply e) = ok (.V4, 0#u8, 0#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 0#u8 0#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4EchoReply e)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4EchoReply e)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 0#u8
              let out2 ← Slice.update out1 1#usize 0#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4EchoReply e) out3
              ok (core.result.Result.Ok val, out4)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)
      | .Break res => do
        let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
          (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
        ok (r3, s2)) = ok (.Ok 8#usize, o4)
    rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
    exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
      rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | V4DestinationUnreachable code mtu =>
    cases mtu with
    | Mtu _ => exact False.elim hmsg
    | Unused =>
      have hcode_le : code.val ≤ 15 := by rcases hmsg with h | h <;> omega
      obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 3#u8 ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho])
      obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize code ⦃ o => o.length = s2.length ⦄ by
        step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
      obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
      obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4DestinationUnreachable code .Unused) o3 (by
        simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
        have : o3.val.length = o3.length := rfl; omega))
      refine ⟨o4, ?_⟩
      unfold fictionet_proto_ip.icmp.write
      have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code = ok (.Ok ()) := by
        unfold fictionet_proto_ip.icmp.check_sent_code
        exact ite_eq_left_iff.mpr (fun h => absurd (show code ≤ 15#u8 by exact hcode_le) h)
      have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused) = ok (.Ok ()) := by
        rcases hmsg with h | h
        · rw [show code = 2#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
        · rw [show code = 3#u8 from UScalar.eq_of_val_eq (by rw [h]; rfl)]; rfl
      have hsl : fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused) = ok (.Ok 8#usize) := rfl
      rw [show fictionet_proto_ip.icmp.kind_and_code (.V4DestinationUnreachable code .Unused) = ok (.V4, 3#u8, code) from rfl, bind_ok]
      change (do
        let r ← fictionet_proto_ip.icmp.check_sent_code .V4 3#u8 code
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue _ => do
          let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4DestinationUnreachable code .Unused)
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | .Continue _ => do
            let r2 ← fictionet_proto_ip.icmp.sent_length (.V4DestinationUnreachable code .Unused)
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val =>
              if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
              else do
                let out1 ← Slice.update s2 0#usize 3#u8
                let out2 ← Slice.update out1 1#usize code
                let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
                let out4 ← fictionet_proto_ip.icmp.put_fields (.V4DestinationUnreachable code .Unused) out3
                ok (core.result.Result.Ok val, out4)
            | .Break res => do
              let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
                (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
              ok (r3, s2)
          | .Break res => do
            let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
              (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
            ok (r3, s2)
        | .Break res => do
          let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
            (core.convert.FromSame fictionet_proto_ip.icmp.Error) res
          ok (r3, s2)) = ok (.Ok 8#usize, o4)
      rw [hcc, bind_ok, hbr, bind_ok, hcm, bind_ok, hbr, bind_ok, hsl, bind_ok, hbr, bind_ok]
      exact Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hge8)) (by
        rw [ho1, bind_ok, ho2, bind_ok, ho3, bind_ok, ho4, bind_ok])
  | _ => exact False.elim hmsg

/-- `v4::send`: builds a whole ICMPv4 message inside an IPv4 header and queues
it in `host.icmp`. Preserves `IpInv` on every branch and, whenever a
frame is queued, yields the exact `Ipv4Datagram` + `OwedFrameOk` + `Carries4`. -/
theorem v4_send_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 s q)
    (hsz2 : 2 ≤ s.host.icmp.size.val)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit1280 : 28 + data.length ≤ 1280)
    (hfh_ok : to_ ≠ 0#u32 ∧
      linkLocal4 (natBytes 4 from_.val) = false ∧
      linkLocal4 (natBytes 4 to_.val) = false ∧
      (hostOf c e4 e6).broadcast4 (natBytes 4 to_.val) = false ∧
      (e4.any fun e => decide (e.address.bv &&& maskOf e.«prefix».val = to_.bv &&& maskOf e.«prefix».val)) =
        ((hostOf c e4 e6).local4 (natBytes 4 from_.val) &&
         sameNet4 (hostOf c e4 e6) (natBytes 4 from_.val) (natBytes 4 to_.val)) ∧
      ∀ e ∈ e4, e.address.bv &&& maskOf e.«prefix».val = to_.bv &&& maskOf e.«prefix».val →
        to_.bv ||| maskOf e.«prefix».val ≠ BitVec.allOnes 32) :
    ∃ h', v4.send mem s.host (from_, to_) msg data = ok h' ∧
      h'.config = s.host.config ∧ h'.v4 = s.host.v4 ∧ h'.v4_len = s.host.v4_len ∧
      h'.v6 = s.host.v6 ∧ h'.v6_len = s.host.v6_len ∧ h'.last4 = s.host.last4 ∧
      h'.limit = s.host.limit ∧ h'.payload_max = s.host.payload_max ∧
      (((hop4Of c.gateway4 e4 to_ = none ∨ s.host.icmp.len.val = s.host.icmp.count.val ∨
          s.host.icmp.size.val < 28 + data.length) ∧
        IpInv mem c e4 e6 { s with host := h' } q) ∨
       (∃ nh f out,
         hop4Of c.gateway4 e4 to_ = some nh ∧
         s.host.icmp.len.val < s.host.icmp.count.val ∧
         28 + data.length ≤ s.host.icmp.size.val ∧
         Carries4 out f ∧
         Ipv4Whole out ∧
         out.header.ihl.toNat = 5 ∧
         out.header.tos.toNat = 0 ∧
         out.header.totalLength.toNat = 28 + data.length ∧
         out.header.df = false ∧
         out.header.mf = false ∧
         out.header.fragmentOffset.toNat = 0 ∧
         out.header.ttl.toNat = c.hop_limit.val ∧
         out.header.protocol.toNat = 1 ∧
         out.header.src = from_.bv ∧
         out.header.dst = to_.bv ∧
         out.header.options = [] ∧
         Icmp4Encodes x out.payload ∧
         f.nextHop = natBytes 4 nh.val ∧
         f.bytes.length = 28 + data.length ∧
         f.tos = 0 ∧
         OwedFrameOk c e4 e6 f ∧
         IpInv mem c e4 e6 { s with host := h' } (q.owe q.paths (some f)))) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg : s.host.config = c := hinv.cfgEq
  have hadd_c : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := by
    have hmul := hinv.owed.2.2.2.1
    have h2 : s.host.icmp.count.val * 2 ≤ s.host.icmp.count.val * s.host.icmp.size.val :=
      Nat.mul_le_mul_left _ hsz2
    omega
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    have h : 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ := by step as ⟨x, hx⟩; exact hx
    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  let lenU : Usize := UScalar.ofNat (28 + data.length) (by scalar_tac)
  have hadd_len : 28#usize + Slice.len data = ok lenU := by
    have h : 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ := by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length]
    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨hop, hhop, hhop_eq⟩ := ok_of_spec (next_hop4_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 to_)
  rw [hcfg, hs4eq] at hhop_eq
  have hv4_send_let : v4.send mem s.host (from_, to_) msg data = (do
      let i ← v4.HEADER + 8#usize
      let i1 := Slice.len data
      let length ← i + i1
      let o ← Host.next_hop4 mem s.host to_
      match o with
      | none => ok s.host
      | some hop =>
        let i2 ← lift (core.num.U16.wrapping_add s.host.identification 1#u16)
        let (o1, slot_back) ← icmp.Icmp.slot mem s.host.icmp
        match o1 with
        | none =>
          let i3 := slot_back none
          ok { s.host with identification := i2, icmp := i3 }
        | some place =>
          let i3 := Slice.len place
          if length > i3
          then
            let i4 := slot_back o1
            ok { s.host with identification := i2, icmp := i4 }
          else
            let (out, index_mut_back) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) place
                { «end» := length }
            let (s0, index_mut_back1) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out
                { start := i }
            let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s0 data
            let out1 := index_mut_back1 s1
            let (s2, index_mut_back2) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out1
                { start := v4.HEADER }
            let (r, s3) ←
              fictionet_proto_ip.icmp.write { checksum := 0#u16, message := msg } s2
            let (b, s4) ←
              match r with
              | core.result.Result.Ok i4 =>
                do
                let b1 ← match i4.val with
                           | 8 => ok true
                           | _ => ok false
                ok (b1, s3)
              | core.result.Result.Err _ => ok (false, s3)
            if b
            then
              let out2 := index_mut_back2 s4
              let (s5, index_mut_back3) ←
                core.slice.index.Slice.index_mut
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out2
                  { start := v4.HEADER }
              let (_, s6) ← fictionet_proto_ip.icmp.seal4 s5
              let out3 := index_mut_back3 s6
              let (b1, out4) ←
                fictionet_proto_ip.ipv4.write out3
                  { tos := 0#u8, identification := s.host.identification,
                    dont_fragment := false, ttl := s.host.config.hop_limit,
                    protocol := v4.ICMP, source := from_, destination := to_ }
              if b1
              then
                let place1 := index_mut_back out4
                let i4 := slot_back (some place1)
                let i5 ← icmp.Icmp.push mem i4 length hop
                ok { s.host with identification := i2, icmp := i5 }
              else
                let place1 := index_mut_back out4
                let i4 := slot_back (some place1)
                ok { s.host with identification := i2, icmp := i4 }
            else
              let out2 := index_mut_back2 s4
              let place1 := index_mut_back out2
              let i4 := slot_back (some place1)
              ok { s.host with identification := i2, icmp := i4 }) := rfl
  cases hcase : hop4Of c.gateway4 e4 to_ with
  | none =>
    rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
    refine ⟨s.host, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨Or.inl rfl, hinv⟩⟩
    rw [hv4_send_let]; simp only [hstep_len, bind_ok, hadd_len, hhop]
  | some nh =>
    rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
    let id' := core.num.U16.wrapping_add s.host.identification 1#u16
    by_cases hfull : s.host.icmp.len.val = s.host.icmp.count.val
    · obtain ⟨back, hslot, hback_eq⟩ :=
        slot_full mem s.host.icmp q.owed hinv.owed hadd_c hfull
      let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with identification := id', icmp := back none }
      have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
        { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
          pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
          last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm,
          owed := by simpa [h', hback_eq] using hinv.owed,
          icmpSize := by simpa [h', hback_eq] using hinv.icmpSize,
          owedOk := hinv.owedOk, limit := hinv.limit, paths := hinv.paths,
          sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
      refine ⟨h', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨Or.inr (Or.inl hfull), hinv'⟩⟩
      rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
      rw [hadd_len, bind_ok, hhop, bind_ok]
      simp only [lift, bind_ok, hslot]; rfl
    · have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := by
        have := hinv.owed.2.2.1; omega
      obtain ⟨place, back, hslot, hplen, hback_all⟩ :=
        slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hadd_c hlt_c
      by_cases hsmall : s.host.icmp.size.val < 28 + data.length
      · have hgt : lenU > Slice.len place := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with identification := id', icmp := back (some place) }
        obtain ⟨howes', _, hsz_eq', _, _, _⟩ := hback_all place hplen
        have hinv' : IpInv mem c e4 e6 { s with host := h' } q :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm, owed := howes',
            icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
            owedOk := hinv.owedOk, limit := hinv.limit, paths := hinv.paths,
            sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
        refine ⟨h', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨Or.inr (Or.inr hsmall), hinv'⟩⟩
        rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
        rw [hadd_len, bind_ok, hhop, bind_ok]
        simp only [lift, bind_ok, hslot]
        exact ite_eq_left_iff.mpr (fun h => absurd hgt h)
      · have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := by omega
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        -- Step through the slice writes into `place[0..lenU]`:
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [lenU] using hfit_sz
        obtain ⟨⟨out0, back0⟩, hidx0, hout0_eq, hout0_len, hback0⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
              place { «end» := lenU } ⦃ p =>
              p.1.val = place.val.slice 0 lenU.val ∧ p.1.length = lenU.val ∧
              ∀ s', (p.2 s').val = place.val.setSlice! 0 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        obtain ⟨⟨s_d, back1⟩, hidx1, hsd_eq, hsd_len, hback1⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out0 { start := 28#usize } ⦃ p =>
              p.1.val = out0.val.drop 28 ∧ p.1.length = out0.length - 28 ∧
              ∀ s', (p.2 s').val = out0.val.setSlice! 28 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hsd_eq_d : s_d.length = data.length := by rw [hsd_len, hout0_len]; simp [lenU]
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by
            simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, lenU] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by
            simpa [Slice.length, lenU] using hout0_len
          rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
        obtain ⟨⟨s2, back2⟩, hidx2, hs2_eq, hs2_len, hback2⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out1 { start := 20#usize } ⦃ p =>
              p.1.val = out1.val.drop 20 ∧ p.1.length = out1.length - 20 ∧
              ∀ s', (p.2 s').val = out1.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs2_len_eq : s2.length = 8 + data.length := by rw [hs2_len, hout1_len]; omega
        have hs2_drop8 : s2.val.drop 8 = data.val := by
          rw [hs2_eq, List.drop_drop]; simpa using hout1_drop28
        -- `icmp.write` + `icmp.seal4` via `IcmpWrite.write_ok_cases` + `IcmpWrite.icmp4_write_seal`:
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
          cases msg <;> simp only [hq_eq] at hmsg_ok hquote_ok ⊢
          all_goals trivial
        obtain ⟨⟨r_w, s3⟩, hw_icmp, hwrite_ok⟩ := ok_of_spec
          (IcmpWrite.write_ok_cases { checksum := 0#u16, message := msg } s2)
        -- `icmp.write` succeeds with `Ok 8#usize` for our allowed `msg`s!
        have hr_w_ok : ∃ nw : Usize, r_w = .Ok nw ∧ nw.val = 8 ∧ s3.length = s2.length := by
          cases r_w with
          | Ok nw =>
            obtain ⟨_, _, _, _, _, _, _, hnf, _, hs3l, _⟩ := hwrite_ok
            refine ⟨nw, rfl, ?_, hs3l⟩
            cases msg with
            | V4EchoReply e => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | V4DestinationUnreachable code mtu =>
              cases mtu with
              | Unused => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
              | Mtu _ => simp at hmsg_ok
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable code mtu =>
                cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | _ => simp at hmsg_ok)
            rw [ho'] at hw_icmp
            have heq : (core.result.Result.Ok 8#usize, o') = (core.result.Result.Err err, s3) := by
              simpa only [Result.ok.injEq] using hw_icmp
            exact absurd (Prod.mk.inj heq).1 (fun h => by cases h)
        obtain ⟨nw, rfl, hnw8, hlen3_s2⟩ := hr_w_ok
        have hlen3_eq : s3.length = 8 + data.length := hlen3_s2.trans hs2_len_eq
        obtain ⟨⟨ok_s, s6⟩, hseal, hlen3, _, _⟩ := ok_of_spec (IcmpChecksum.icmp4_seal s3)
        have hws := IcmpWrite.icmp4_write_seal { checksum := 0#u16, message := msg } s2 hwf_msg
        rw [hw_icmp, bind_ok] at hws
        change (do let (ok', o') ← fictionet_proto_ip.icmp.seal4 s3; ok (core.result.Result.Ok (nw, ok'), o')) ⦃ _ ⦄ at hws
        rw [hseal, bind_ok] at hws
        change ok (core.result.Result.Ok (nw, ok_s), s6) ⦃ _ ⦄ at hws
        rw [WP.spec_ok] at hws
        obtain ⟨hoks, hlen6, hdrop_i, henc_i⟩ := hws
        let out2 := back2 s3
        have hout2_len : out2.length = 28 + data.length := by
          have : out2.val.length = out1.val.length := by simp [out2, hback2, List.length_setSlice!]
          simpa [Slice.length, hout1_len] using this
        obtain ⟨⟨s5, back3⟩, hidx3, hs5_eq, hs5_len, hback3⟩ := ok_of_spec (show
            core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
              out2 { start := 20#usize } ⦃ p =>
              p.1.val = out2.val.drop 20 ∧ p.1.length = out2.length - 20 ∧
              ∀ s', (p.2 s').val = out2.val.setSlice! 20 s'.val ⦄ by
          step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
        have hs5_is_s3 : s5 = s3 := by
          have hs5_v : s5.val = s3.val := by
            rw [hs5_eq, show out2.val = out1.val.setSlice! 20 s3.val by simp [out2, hback2]]
            have h1 : s3.val.length = 8 + data.length := by simpa [Slice.length] using hlen3_eq
            have h2 : out1.val.length = 28 + data.length := by simpa [Slice.length] using hout1_len
            rw [drop_setSlice_same _ _ _ (by omega), List.drop_eq_nil_of_le (by omega), List.append_nil]
          have listn_len : ∀ {n : Nat} (x : Data.ListN.ListN U8 n), x.toList.length = n := by
            intro n x
            induction x with
            | nil => rfl
            | cons _ _ ih => simp [Data.ListN.ListN.toList, ih]
          have listn_eq : ∀ {n : Nat} {x y : Data.ListN.ListN U8 n}, x.toList = y.toList → x = y := by
            intro n x y
            induction x with
            | nil => cases y; intro _; rfl
            | cons a xs ih =>
              cases y with
              | cons b ys =>
                intro h
                simp only [Data.ListN.ListN.toList, List.cons.injEq] at h
                rw [h.1, ih h.2]
          cases s5 with | mk l5 a5 b5 =>
          cases s3 with | mk l3 a3 b3 =>
          have hl : l5 = l3 := by
            rw [← listn_len a5, ← listn_len a3]
            exact congrArg List.length hs5_v
          subst hl
          have ha : a5 = a3 := listn_eq hs5_v
          subst ha; rfl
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
        -- Write the IPv4 header via `Ipv4Write.ipv4_header_write`:
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := s.host.identification, dont_fragment := false,
            ttl := c.hop_limit, protocol := 1#u8, source := from_, destination := to_ }
        obtain ⟨⟨bw4, out4⟩, hw4, hbw4_spec⟩ := ok_of_spec (Ipv4Write.ipv4_header_write out3 og4)
        have hbw4_t : bw4 = true := by
          cases bw4 with
          | false => exact False.elim (hbw4_spec.2 ⟨by omega, by omega⟩)
          | true => rfl
        subst hbw4_t
        dsimp only at hbw4_spec
        obtain ⟨_, _, hlen4, hdrop4, dg, henc4, hfields4⟩ := hbw4_spec
        obtain ⟨hihl4, htot4, htos4, hid4, _, hdf4, hmf4, hfo4, httl4, hpr4, hsrc4, hdst4, hopts4, hpay4⟩ := hfields4
        -- Check `Icmp4Encodes x dg.payload`:
        have hpay_eq : dg.payload = wire s6.val := by
          rw [hpay4, ← wire_eq, ← wire_drop, hout3_drop20]
        have hx_eq : Icmp4Encodes x dg.payload := by
          rw [hpay_eq]
          have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
          have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
          have hd8 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) s2.val).drop 8 = wire data.val := by
            rw [← List.map_drop, hs2_drop8]; rfl
          cases msg with
          | V4EchoReply e =>
            simp only at hmsg_ok; subst hmsg_ok
            simpa [wire, hd8, hbv16] using henc_i
          | V4DestinationUnreachable code mtu =>
            cases mtu with
            | Unused =>
              obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
              simpa [wire, hd8, hbv8] using henc_i
            | Mtu _ => simp at hmsg_ok
          | _ => simp at hmsg_ok
        -- Push frame into ICMP queue:
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, lenU] using hlen4.trans hout3_len
          unfold List.setSlice!
          have hle_p : lenU.val ≤ place.val.length := hlen_le_pl
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hle_p]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', _, hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [lenU] using hfit_sz)
        have htake_eq : wire (place1.val.take lenU.val) = wire out4.val := by rw [hplace1_take]
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, htake_eq]
        rw [hf_eq] at howes'
        -- `OwedFrameOk c e4 e6 f`:
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hlen4.trans hout3_len
        have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
          rintro ⟨_, h6⟩
          have hv4_b : v4Version f.bytes = 4 := by
            by_contra hne
            have h1 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out4.val).length ≥ 1 := by
              change f.bytes.length ≥ 1; omega
            exact henc4.1 .badVersion ⟨h1, hne⟩
          unfold v4Version at hv4_b; omega
        have hkey4_f : Whole.key4 f.bytes = ⟨false, natBytes 4 from_.val, natBytes 4 to_.val, 0⟩ := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          have hlen_ge20 : 20 ≤ f.bytes.length := by omega
          have hsrc_f : source4 f.bytes = natBytes 4 from_.val := by
            have h4 : (source4 f.bytes).length = 4 := by simp [source4, slice]; omega
            have hb_src : v4Src f.bytes = from_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hsrc4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Src f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 12 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (source4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (source4 f.bytes) 0 4 = v4Src f.bytes := by
              unfold source4 v4Src be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_src, Nat.mod_eq_of_lt (u32_lt from_)]
          have hdst_f : destination4 f.bytes = natBytes 4 to_.val := by
            have h4 : (destination4 f.bytes).length = 4 := by simp [destination4, slice]; omega
            have hb_dst : v4Dst f.bytes = to_.val := by
              unfold ipv4Meaning at hmd; dsimp only at hmd
              split at hmd
              · split at hmd
                · cases hmd
                  have h1 := hdst4
                  simp only [BitVec.toNat_ofNat] at h1
                  have hlt : v4Dst f.bytes < 2 ^ 32 := IpLayerWire.beNat_lt f.bytes 16 4
                  rw [Nat.mod_eq_of_lt hlt] at h1
                  exact h1
                · cases hmd
              · cases hmd
            rw [← natBytes_addr4 (destination4 f.bytes) h4]
            congr 1; simp only [addr4, BitVec.toNat_ofNat]
            have hbe : beNat (destination4 f.bytes) 0 4 = v4Dst f.bytes := by
              unfold destination4 v4Dst be32
              simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp [List.getElem?_take, List.getElem?_drop]
            rw [hbe, hb_dst, Nat.mod_eq_of_lt (u32_lt to_)]
          have htos_f : v4Tos f.bytes = 0 := by
            unfold ipv4Meaning at hmd; dsimp only at hmd
            split at hmd
            · split at hmd
              · cases hmd
                have h1 := htos4
                simp only [BitVec.toNat_ofNat] at h1
                have hlt : v4Tos f.bytes < 256 := Ipv4Decode.byteAt_lt f.bytes 1
                rw [Nat.mod_eq_of_lt hlt] at h1
                exact h1
              · cases hmd
            · cases hmd
          simp [Whole.key4, hsrc_f, hdst_f, htos_f]
        have hhl_f : v4HeaderLen f.bytes = 20 := by
          have hmd : ipv4Meaning f.bytes true = some dg := henc4.2.2.2.2
          unfold ipv4Meaning at hmd; dsimp only at hmd
          split at hmd
          · split at hmd
            · cases hmd
              have h1 := hihl4
              simp only [BitVec.toNat_ofNat] at h1
              have hlt : v4Ihl f.bytes < 16 := by
                unfold v4Ihl; have := Ipv4Decode.byteAt_lt f.bytes 0; omega
              rw [Nat.mod_eq_of_lt hlt] at h1
              unfold v4HeaderLen; omega
            · cases hmd
          · cases hmd
        have howed_f : OwedFrameOk c e4 e6 f := by
          unfold OwedFrameOk
          have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
            decide_eq_false hnot6
          refine ⟨by omega, rfl, fun _ => ⟨dg, by rw [← ipv4Meaning_sending_eq_recv_no_opts _ hhl_f]; exact henc4.2.2.2.2, hmf4, hfo4⟩, fun st hst => ?_⟩
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
          have hfh := firstHop4_of_hop4 c e4 e6 st hst from_ to_ 0
            hfh_ok.1 hfh_ok.2.1 hfh_ok.2.2.1 hfh_ok.2.2.2.1 hfh_ok.2.2.2.2.1 hfh_ok.2.2.2.2.2
          rw [hcase] at hfh
          exact hfh
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with identification := id', icmp := icmp' }
        have hinv' : IpInv mem c e4 e6 { s with host := h' } (q.owe q.paths (some f)) :=
          { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
            pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
            last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm,
            owed := by simpa [State.owe, h'] using howes',
            icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
            owedOk := by
              intro fr hfr
              simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
              rcases hfr with hm | rfl
              · exact hinv.owedOk fr hm
              · exact howed_f
            limit := hinv.limit, paths := hinv.paths, sent4Unique := hinv.sent4Unique,
            noIpsec := hinv.noIpsec, defaults := hinv.defaults }
        have hcar4 : Carries4 dg f := ⟨henc4, by dsimp only [f]; rw [htos4]; rfl⟩
        have hwhole_dg : Ipv4Whole dg := ⟨hfo4, hmf4⟩
        have hsend_eq : v4.send mem s.host (from_, to_) msg data = ok h' := by
          have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
              x = ok a → f a = r → (do let y ← x; f y) = r := by
            intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
          rw [hv4_send_let]
          refine step_bind hstep_len ?_
          refine step_bind hadd_len ?_
          refine step_bind hhop ?_
          refine step_bind (show lift (core.num.U16.wrapping_add s.host.identification 1#u16) =
              ok (core.num.U16.wrapping_add s.host.identification 1#u16) from rfl) ?_
          refine step_bind hslot ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hngt)) ?_
          refine step_bind hidx0 ?_
          refine step_bind hidx1 ?_
          refine step_bind hcopy ?_
          refine step_bind (by rw [hhdr4]; exact hidx2) ?_
          refine step_bind hw_icmp ?_
          refine step_bind (a := (true, s3)) (by
            change (do let b1 ← (match nw.val with | 8 => ok true | _ => ok false); ok (b1, s3)) = ok (true, s3)
            rw [hnw8]; exact bind_ok true _) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind (by rw [hhdr4]; exact hidx3) ?_
          refine step_bind hseal ?_
          refine step_bind (by
            rw [hcfg, hicmp_n]
            exact hw4) ?_
          refine Eq.trans (ite_eq_left_iff.mpr (fun h => absurd rfl h)) ?_
          refine step_bind hpush ?_
          rfl
        refine ⟨h', hsend_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr
          ⟨nh, f, dg, rfl, hlt_c, hfit_sz, hcar4, hwhole_dg,
            hihl4, htos4,
            by rw [htot4, hout3_len], hdf4, hmf4, hfo4,
            httl4, hpr4,
            BitVec.eq_of_toNat_eq (by simpa using hsrc4),
            BitVec.eq_of_toNat_eq (by simpa using hdst4), hopts4, hx_eq,
            rfl, hf_len, rfl, howed_f, hinv'⟩⟩

/-! ## `v4.arrive` and `v4.refused` -/

/-- Exact, honest arrival conditions for IPv4 datagrams in non-reassembling mode
(`reasm.count = 0`), capturing the real gaps between `layers/ip` and `rfc/ip`:
* Non-fragmented (`Whole4`);
* For accepted ICMPv4 (`v4Protocol = 1`, `Accepted4`, `ValidIcmp`):
  - Error messages (types 3, 11, 12) carry defined codes (so `icmp.read` accepts them);
  - Error messages quoting an IPv4 header with `quotedProtocol q = some pr` carry the
    whole quoted header (`v4HeaderLen q ≤ q.length`) and `pr ≠ 1` (since `v4.quoted`
    passes up any protocol, whereas `hostOf.upper4 1 = false`);
  - Echo Requests addressed to our own unicast address (`dst` local, `link ≠ .broadcast`,
    `src / 2^24 ≠ 0`) have no Source Route option (for `ReturnRouteRule`), a valid next
    hop (`hop4Of ≠ none`), and meet `firstHop4_of_hop4`'s non-link-local / uniform-subnet
    preconditions for the reply;
  - Redirects (`type = 5`) either fail RFC 1122 3.2.2.2 validation or do not come from a
    cached route's current gateway (since `layers/ip` discards Redirects). -/
def Arrive4Ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (st : HostPaths)
    (w : List UInt8) (link : StackBoundary.LinkCast) : Prop :=
  (WellFormed4 w ∧ Clean4 w → Whole4 w) ∧
  (IcmpAccepted4 (hostOf c e4 e6) w link →
    let m := payload4 w
    let kind := byteAt m 0
    let code := byteAt m 1
    let q := m.drop 8
    (kind = 3 → code ≤ 15) ∧
    (kind = 11 → code ≤ 1) ∧
    (kind = 12 → code ≤ 2) ∧
    (kind = 3 ∨ kind = 11 ∨ kind = 12 →
      ∀ pr, quotedProtocol q = some pr → v4HeaderLen q ≤ q.length ∧ pr ≠ 1) ∧
    (kind = 8 → code = 0) ∧
    (kind = 8 → (hostOf c e4 e6).local4 (destination4 w) = true →
      link ≠ .broadcast → v4Src w / 16777216 ≠ 0 →
      (∀ d, ipv4Meaning w = some d →
        ∀ o ∈ d.header.options, ¬ (match o with | .looseSourceRoute .. | .strictSourceRoute .. => True | _ => False)) ∧
      let dst32 : U32 := UScalar.ofNat (v4Dst w) (by have := IpLayerWire.beNat_lt w 16 4; unfold v4Dst be32; change beNat w 16 4 ≤ 4294967295; omega)
      let src32 : U32 := UScalar.ofNat (v4Src w) (by have := IpLayerWire.beNat_lt w 12 4; unfold v4Src be32; change beNat w 12 4 ≤ 4294967295; omega)
      (hop4Of c.gateway4 e4 src32).isSome = true ∧
      linkLocal4 (natBytes 4 dst32.val) = false ∧
      linkLocal4 (natBytes 4 src32.val) = false ∧
      (hostOf c e4 e6).broadcast4 (natBytes 4 src32.val) = false ∧
      (e4.any fun e => decide (e.address.bv &&& maskOf e.«prefix».val = src32.bv &&& maskOf e.«prefix».val)) =
        ((hostOf c e4 e6).local4 (natBytes 4 dst32.val) &&
         sameNet4 (hostOf c e4 e6) (natBytes 4 dst32.val) (natBytes 4 src32.val)) ∧
      ∀ e ∈ e4, e.address.bv &&& maskOf e.«prefix».val = src32.bv &&& maskOf e.«prefix».val →
        src32.bv ||| maskOf e.«prefix».val ≠ BitVec.allOnes 32) ∧
    (kind = 5 →
      code > 3 ∨ quotedProtocol q = none ∨
      ¬ (∃ l, (hostOf c e4 e6).local4 l = true ∧ sameNet4 (hostOf c e4 e6) l (slice m 4 4) = true) ∨
      ¬ FirstHop (hostOf c e4 e6) st ⟨false, source4 q, natBytes 4 (v4Dst q), v4Tos q⟩
        (natBytes 4 (addr4 (source4 w)).toNat)))

/-- Honest routing condition on `v4.refused` when an ICMPv4 Destination Unreachable
reply is actually queued (for `OwedFrameOk`). -/
def Refused4Ok (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (w : List UInt8) : Prop :=
  WellFormed4 w → Clean4 w → v4Protocol w ≠ 1 →
  (hostOf c e4 e6).local4 (destination4 w) = true →
  v4Src w / 16777216 ≠ 0 →
  let dst32 : U32 := UScalar.ofNat (v4Dst w) (by have := IpLayerWire.beNat_lt w 16 4; unfold v4Dst be32; change beNat w 16 4 ≤ 4294967295; omega)
  let src32 : U32 := UScalar.ofNat (v4Src w) (by have := IpLayerWire.beNat_lt w 12 4; unfold v4Src be32; change beNat w 12 4 ≤ 4294967295; omega)
  linkLocal4 (natBytes 4 dst32.val) = false ∧
  linkLocal4 (natBytes 4 src32.val) = false ∧
  (hostOf c e4 e6).broadcast4 (natBytes 4 src32.val) = false ∧
  (e4.any fun e => decide (e.address.bv &&& maskOf e.«prefix».val = src32.bv &&& maskOf e.«prefix».val)) =
    ((hostOf c e4 e6).local4 (natBytes 4 dst32.val) &&
     sameNet4 (hostOf c e4 e6) (natBytes 4 dst32.val) (natBytes 4 src32.val)) ∧
  ∀ e ∈ e4, e.address.bv &&& maskOf e.«prefix».val = src32.bv &&& maskOf e.«prefix».val →
    src32.bv ||| maskOf e.«prefix».val ≠ BitVec.allOnes 32

private theorem datagram_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (hok : ConfigOk c e4 e6)
    (hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hp1 : v4Protocol w ≠ 1)
    (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (hcast_ne : cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6) w (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6) w (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6) w (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg, v4.datagram mem host h cast link pkt = ok dg ∧
      ∃ spec interfaces, SpecDest (hostOf c e4 e6) false (destination4 w) spec ∧
        InterfaceAddresses (hostOf c e4 e6) false interfaces ∧
        ReadDatagram4 dg (received4 (hostOf c e4 e6) w (castOf link) spec interfaces) := by
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have hsrc_w : source4 (datagram4 w) = source4 w := by
    unfold datagram4 source4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst_w : destination4 (datagram4 w) = destination4 w := by
    unfold datagram4 destination4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hhdr_w : header4 (datagram4 w) = header4 w := by
    have hihl_d : v4Ihl (datagram4 w) = v4Ihl w := by
      unfold v4Ihl datagram4; simp [byteAt, List.getElem?_take, show 0 < v4TotalLength w by omega]
    unfold header4; unfold v4HeaderLen at hhl_le
    rw [hihl_d, datagram4, List.take_take, Nat.min_eq_left hhl_le]
  have htos_w : v4Tos (datagram4 w) = v4Tos w := by
    unfold v4Tos datagram4; simp [byteAt, List.getElem?_take, show 1 < v4TotalLength w by omega]
  have hpay_w : slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w := by
    unfold datagram4 payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_le
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hopt_w : passedOptions4 (datagram4 w) = passedOptions4 w := by
    unfold passedOptions4; rw [hhdr_w]
  -- Evaluate `v4.specific` and `v4.may_report4`:
  have hhl_u32 : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w := by
    rw [UScalar.cast_val_eq, hhl]; exact Nat.mod_eq_of_lt (by
      unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
      change v4Ihl w * 4 < 4294967296; omega)
  have htl_u32 : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
    rw [UScalar.cast_val_eq, htl]; exact Nat.mod_eq_of_lt (by
      have := IpLayerWire.beNat_lt w 2 2; unfold v4TotalLength be16
      change beNat w 2 2 < 4294967296; omega)
  obtain ⟨mr, hmr, hmr_eq⟩ : ∃ mr, v4.may_report4 h.source cast link = ok mr ∧
      mr = mayReport4 (hostOf c e4 e6) w (castOf link) := by
    unfold v4.may_report4
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hsrc_nb : source4 w = natBytes 4 h.source.val := by
      have h4 : (source4 w).length = 4 := by simp [source4, slice]; omega
      rw [← natBytes_addr4 (source4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (source4 w) 0 4 = h.source.val := by
        rw [hsrc]; unfold source4 v4Src be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hsh : singleHost4 (hostOf c e4 e6) (source4 w) = (s24 != 0#u32) := by
      have hvs := haddr.2.1
      unfold validSource4 at hvs
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
      unfold singleHost4
      simp only [hvs.1.1.1.1, hvs.1.1.1.2, hvs.1.1.2, hvs.1.2, hvs.2, Bool.not_false, Bool.and_true]
      rw [hsrc_nb]
      have hb0 : byteAt (natBytes 4 h.source.val) 0 = h.source.val / 2 ^ 24 := by
        have := u32_lt h.source; simp [natBytes, byteAt]; omega
      rw [hb0, ← hs24v]
      by_cases hz : s24 = 0#u32
      · subst hz; decide
      · have hnz : s24.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        have h1 : (s24.val != 0) = true := bne_iff_ne.mpr hnz
        have h2 : (s24 != 0#u32) = true := bne_iff_ne.mpr hz
        rw [h1, h2]
    have hmay_eq : mayReport4 (hostOf c e4 e6) w (castOf link) =
        (!(broadcastTo4 (hostOf c e4 e6) (natBytes 4 h.destination.val)) &&
         !(multicast4 (natBytes 4 h.destination.val)) &&
         (castOf link != .broadcast) && (s24 != 0#u32)) := by
      unfold mayReport4
      rw [hsh, hdst_nb, show (v4Protocol w == 1) = false by simpa using hp1,
        show (v4FragmentOffset w == 0) = true by simpa using hwh.2]
      simp [Bool.and_assoc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, hnl⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 hok h.destination hloc
      have hbf : broadcastTo4 (hostOf c e4 e6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      cases link with
      | Unicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Multicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Broadcast => exact absurd rfl hnl
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      have hbt : broadcastTo4 (hostOf c e4 e6) (natBytes 4 h.destination.val) = true :=
        (broadcastTo4_hostOf_iff c e4 e6 h.destination).mpr hbi
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hbt]⟩
    | Multicast =>
      have hmt : multicast4 (natBytes 4 h.destination.val) = true := by
        -- From `Addressed4` + `¬ IsLocal4` + `¬ IsBcast4`, destination is `224.0.0.1`
        have hd_dest := haddr.1
        rw [hdst_nb, destined4_hostOf_iff] at hd_dest
        have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; by_cases hlb : link = .Broadcast
          · have hlt := (local4_facts c e4 e6 hok h.destination hl)
            have := haddr.2.2 (by rw [hlb]; rfl)
            rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
            rcases this with h1 | h2
            · exact hlt.1 h1
            · omega
          · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
        have hnb : ¬ IsBcast4 e4 h.destination := by
          intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
        rcases hd_dest.2 with hl | hb | hm
        · exact absurd hl hnl
        · exact absurd hb hnb
        · rw [multicast4_natBytes, hm]
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hmt]⟩
  -- Evaluate `v4.specific`:
  obtain ⟨sp, hsp, hspec_ok⟩ : ∃ sp, v4.specific mem host (match cast with | .Ours => true | _ => false) = ok sp ∧
      SpecDest (hostOf c e4 e6) false (destination4 w) (specOf (destination4 w) sp) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    unfold v4.specific
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 hok h.destination hloc
      refine ⟨.Destination, by simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf, Bool.or_self]
    | Broadcast | Multicast =>
      have hbm : (broadcastTo4 (hostOf c e4 e6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp rfl).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : link = .Broadcast
             · have hlt := local4_facts c e4 e6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; omega)
      by_cases hlen0 : host.v4_len > 0#usize
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0, hs4, bind_ok]
        have h0lt : 0 < s4.length := by scalar_tac
        obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
        rw [he0, bind_ok, lift, bind_ok]
        refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address), rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]
        refine ⟨e0, ?_, rfl⟩
        rw [← hs4eq]
        have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
        have hmem := List.getElem_mem h0t
        simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
      · simp only [Bool.false_eq_true, ↓reduceIte, hlen0]
        refine ⟨.Unknown, rfl, ?_⟩
        unfold SpecDest specOf
        simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
        have he4_nil : e4 = [] := by
          have hz : host.v4_len.val = 0 := by scalar_tac
          rw [← hs4eq, hz]; simp
        simp [hostOf, he4_nil]
  -- `directed_broadcast` equality:
  let isBc : Bool := match cast with | .Broadcast => true | _ => false
  have hdir_eq : ((hostOf c e4 e6).broadcast4 (destination4 w) || zero4 (destination4 w)) =
      (isBc && (h.destination != core.num.U32.MAX)) := by
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    have hmax : core.num.U32.MAX.val = 4294967295 := by decide
    rw [hdst_nb, Bool.eq_iff_iff, Bool.or_eq_true, Bool.and_eq_true,
      broadcast4_hostOf_iff, zero4_natBytes]
    have hne_max : (h.destination != core.num.U32.MAX) = true ↔ h.destination.val ≠ 4294967295 := by
      simp only [bne_iff_ne]
      exact ⟨fun h e => h (UScalar.eq_of_val_eq (by rw [e, hmax])), fun h e => h (by rw [e, hmax])⟩
    rw [hne_max]
    dsimp only [isBc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, _, _, _⟩ := local4_facts c e4 e6 hok h.destination hloc
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      simp only [true_and]
      constructor
      · rintro (⟨e, he, hp, hd⟩ | h0)
        · intro hm; exact hdir_nm e he hp (hd.trans hm)
        · omega
      · intro hnm
        rcases hbi with h1 | h2 | h3
        · exact absurd h1 hnm
        · exact Or.inr h2
        · exact Or.inl h3
    | Multicast =>
      have hnb : ¬ IsBcast4 e4 h.destination := by
        intro hb; have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; exact (local4_facts c e4 e6 hok h.destination hl).1 hb
        have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
  -- Source is not a directed broadcast (from `validSource4`):
  have hsdb : (hostOf c e4 e6).broadcast4 (source4 w) = false := by
    have hvs := haddr.2.1
    unfold validSource4 at hvs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
    exact hvs.1.1.1.2
  obtain ⟨ifaces, hifaces⟩ := interfaceAddresses_exist (hostOf c e4 e6) (hostOf_valid c e4 e6 hok) false
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt, start := UScalar.cast .U32 h.header_len, «end» := UScalar.cast .U32 h.total_len,
      specific := sp, link := link, reply_allowed := mr,
      directed_broadcast := (isBc && (h.destination != core.num.U32.MAX)),
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  refine ⟨dg, ?_, specOf (destination4 w) sp, ifaces, hspec_ok, hifaces, ?_⟩
  · unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Ours | Broadcast | Multicast =>
      simp only [bind_ok, lift, hsp, hmr, dg, isBc]
  · unfold ReadDatagram4 received4; simp only [dg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, trivial, trivial⟩
    · rw [hpkt, hsrc_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hdst_w]
    · rw [hpkt, hhl_u32, htl_u32, hpay_w]
    · rw [hpkt, hopt_w]
    · rw [hpkt, htos_w]
    · exact hmr_eq.symm
    · exact hdir_eq
    · exact hsdb

/-! ## `v4.message_of` and `v4.quoted` -/

private theorem errorQuote4_icmp4Message_ne (m : Bytes)
    (h3 : byteAt m 0 ≠ 3) (h11 : byteAt m 0 ≠ 11) (h12 : byteAt m 0 ≠ 12) :
    errorQuote4 (icmp4Message m) = none := by
  unfold icmp4Message errorQuote4
  generalize byteAt m 0 = t at h3 h11 h12 ⊢
  match t with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | _ + 17 => rfl
  | 3 => exact absurd rfl h3
  | 11 => exact absurd rfl h11
  | 12 => exact absurd rfl h12

private theorem icmp4Meaning_cases (m : Bytes) (x : Icmp4Message) (h : icmp4Meaning m = some x) :
    4 ≤ m.length ∧
    match x with
    | .echoReply c .. => 8 ≤ m.length ∧ byteAt m 0 = 0 ∧ c.toNat = byteAt m 1
    | .destinationUnreachable c _ q => 8 ≤ m.length ∧ byteAt m 0 = 3 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .sourceQuench c q => 8 ≤ m.length ∧ byteAt m 0 = 4 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .redirect c g q => 8 ≤ m.length ∧ byteAt m 0 = 5 ∧ c.toNat = byteAt m 1 ∧ g = BitVec.ofNat 32 (be32 m 4) ∧ q = m.drop 8
    | .echo c .. => 8 ≤ m.length ∧ byteAt m 0 = 8 ∧ c.toNat = byteAt m 1
    | .timeExceeded c q => 8 ≤ m.length ∧ byteAt m 0 = 11 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .parameterProblem c _ q => 8 ≤ m.length ∧ byteAt m 0 = 12 ∧ c.toNat = byteAt m 1 ∧ q = m.drop 8
    | .timestamp .. => 8 ≤ m.length ∧ byteAt m 0 = 13
    | .timestampReply .. => 8 ≤ m.length ∧ byteAt m 0 = 14
    | .informationRequest .. => 8 ≤ m.length ∧ byteAt m 0 = 15
    | .informationReply .. => 8 ≤ m.length ∧ byteAt m 0 = 16
    | .unknown ty .. => ty.toNat = byteAt m 0 ∧ byteAt m 0 ≠ 0 ∧ byteAt m 0 ≠ 3 ∧ byteAt m 0 ≠ 4 ∧
        byteAt m 0 ≠ 5 ∧ byteAt m 0 ≠ 8 ∧ byteAt m 0 ≠ 11 ∧ byteAt m 0 ≠ 12 ∧ byteAt m 0 ≠ 13 ∧
        byteAt m 0 ≠ 14 ∧ byteAt m 0 ≠ 15 ∧ byteAt m 0 ≠ 16 := by
  have hmin4 : 4 ≤ icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength; split <;> [omega; split <;> omega]
  unfold icmp4Meaning at h
  by_cases hlt : m.length < icmp4MinLength (icmpType m)
  · simp [hlt] at h
  simp only [hlt, ↓reduceIte] at h
  have hge_min : icmp4MinLength (icmpType m) ≤ m.length := by omega
  refine ⟨by omega, ?_⟩
  have hcode : (BitVec.ofNat 8 (icmpCode m)).toNat = byteAt m 1 := by
    unfold icmpCode; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 1)]
  have htype_b : (BitVec.ofNat 8 (icmpType m)).toNat = byteAt m 0 := by
    unfold icmpType; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Ipv4Decode.byteAt_lt m 0)]
  unfold icmpType at h hge_min
  by_cases h0 : byteAt m 0 = 0
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h0] at hge_min; omega, h0, hcode⟩
  simp only [h0, ↓reduceIte] at h
  by_cases h3 : byteAt m 0 = 3
  · simp only [h3, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h3] at hge_min; omega, h3, hcode, rfl⟩
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : byteAt m 0 = 4
  · simp only [h4, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h4] at hge_min; omega, h4, hcode, rfl⟩
  simp only [h4, ↓reduceIte] at h
  by_cases h5 : byteAt m 0 = 5
  · simp only [h5, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h5] at hge_min; omega, h5, hcode, rfl, rfl⟩
  simp only [h5, ↓reduceIte] at h
  by_cases h8 : byteAt m 0 = 8
  · simp only [h8, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h8] at hge_min; omega, h8, hcode⟩
  simp only [h8, ↓reduceIte] at h
  by_cases h11 : byteAt m 0 = 11
  · simp only [h11, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h11] at hge_min; omega, h11, hcode, rfl⟩
  simp only [h11, ↓reduceIte] at h
  by_cases h12 : byteAt m 0 = 12
  · simp only [h12, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h12] at hge_min; omega, h12, hcode, rfl⟩
  simp only [h12, ↓reduceIte] at h
  by_cases h13 : byteAt m 0 = 13
  · simp only [h13, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h13] at hge_min; omega, h13⟩
  simp only [h13, ↓reduceIte] at h
  by_cases h14 : byteAt m 0 = 14
  · simp only [h14, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h14] at hge_min; omega, h14⟩
  simp only [h14, ↓reduceIte] at h
  by_cases h15 : byteAt m 0 = 15
  · simp only [h15, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h15] at hge_min; omega, h15⟩
  simp only [h15, ↓reduceIte] at h
  by_cases h16 : byteAt m 0 = 16
  · simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
    exact ⟨by simp [icmp4MinLength, h16] at hge_min; omega, h16⟩
  simp only [h16, ↓reduceIte, Option.some.injEq] at h; cases h
  exact ⟨htype_b, h0, h3, h4, h5, h8, h11, h12, h13, h14, h15, h16⟩

private def IsV4IcmpMsg : fictionet_proto_ip.icmp.Message → Prop
  | .V6DestinationUnreachable _ | .V6PacketTooBig _ | .V6TimeExceeded _
  | .V6ParameterProblem _ _ | .V6EchoRequest _ | .V6EchoReply _ | .V6Unknown _ _ => False
  | _ => True

private theorem icmp_read_v4_not_v6 (ms : Slice U8) (rd : fictionet_proto_ip.icmp.Header)
    (h : fictionet_proto_ip.icmp.read .V4 ms = ok (.Ok rd)) :
    4 ≤ ms.length ∧ IsV4IcmpMsg rd.message := by
  have hspec : fictionet_proto_ip.icmp.read .V4 ms ⦃ r =>
      match r with | .Ok hd => 4 ≤ ms.length ∧ IsV4IcmpMsg hd.message | .Err _ => True ⦄ := by
    unfold fictionet_proto_ip.icmp.read
    dsimp only
    split
    · rw [WP.spec_ok]; trivial
    · step as ⟨k, hk⟩
      step as ⟨c, hc⟩
      have hcc : ∃ r, fictionet_proto_ip.icmp.check_received_code .V4 k c = ok r := by
        unfold fictionet_proto_ip.icmp.check_received_code
        dsimp only
        split <;> first | exact ⟨_, rfl⟩ | (split <;> exact ⟨_, rfl⟩)
      obtain ⟨rc, hrc⟩ := hcc
      rw [hrc, bind_ok]
      cases rc with
      | Err _ => dsimp only; rw [WP.spec_ok]; trivial
      | Ok _ =>
        dsimp only
        have hhl_tot : ∃ ln, fictionet_proto_ip.icmp.header_length .V4 k = ok ln ∧
            4 ≤ ln.val ∧
            (k.val = 0 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 8 ∨
             k.val = 11 ∨ k.val = 12 ∨ k.val = 15 ∨ k.val = 16 → 8 ≤ ln.val) ∧
            (k.val = 13 ∨ k.val = 14 → 20 ≤ ln.val) := by
          unfold fictionet_proto_ip.icmp.header_length
          dsimp only
          split <;>
          · refine ⟨_, rfl, by decide, ?_, ?_⟩
            · intro hk_or
              first
              | decide
              | (exfalso; rcases hk_or with h0 | h3 | h4 | h5 | h8 | h11 | h12 | h15 | h16 <;>
                  first | (have : k = 0#u8 := UScalar.eq_of_val_eq h0; contradiction)
                        | (have : k = 3#u8 := UScalar.eq_of_val_eq h3; contradiction)
                        | (have : k = 4#u8 := UScalar.eq_of_val_eq h4; contradiction)
                        | (have : k = 5#u8 := UScalar.eq_of_val_eq h5; contradiction)
                        | (have : k = 8#u8 := UScalar.eq_of_val_eq h8; contradiction)
                        | (have : k = 11#u8 := UScalar.eq_of_val_eq h11; contradiction)
                        | (have : k = 12#u8 := UScalar.eq_of_val_eq h12; contradiction)
                        | (have : k = 15#u8 := UScalar.eq_of_val_eq h15; contradiction)
                        | (have : k = 16#u8 := UScalar.eq_of_val_eq h16; contradiction))
            · intro hk_or
              first
              | decide
              | (exfalso; rcases hk_or with h13 | h14 <;>
                  first | (revert h13; decide)
                        | (revert h14; decide)
                        | (have : k = 13#u8 := UScalar.eq_of_val_eq h13; contradiction)
                        | (have : k = 14#u8 := UScalar.eq_of_val_eq h14; contradiction))
        obtain ⟨ln, hln, hln4, hln8, hln20⟩ := hhl_tot
        rw [hln, bind_ok]
        split
        · rw [WP.spec_ok]; trivial
        · rename_i hge
          have hge_ln : ln.val ≤ ms.length := by scalar_tac
          have h4 : 4 ≤ ms.length := by omega
          have h4v : 4 ≤ ms.val.length := by simpa [Slice.length] using h4
          have hbe_any : ∀ off : Usize, off.val + 1 < ms.length →
              fictionet_proto_ip.icmp.be16 ms off ⦃ _ => True ⦄ := fun off ho => by
            unfold fictionet_proto_ip.icmp.be16
            have ho' : off.val + 1 < ms.val.length := by simpa [Slice.length] using ho
            step as ⟨_, _⟩; simp only [lift, bind_ok]
            step as ⟨_, _, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
          obtain ⟨ck, hck, _⟩ := ok_of_spec (hbe_any 2#usize (by scalar_tac))
          rw [hck, bind_ok]
          have hrm : fictionet_proto_ip.icmp.read_message .V4 ms ⦃ m => IsV4IcmpMsg m ⦄ := by
            unfold fictionet_proto_ip.icmp.read_message
            step as ⟨c', _⟩
            step as ⟨k', hk'⟩
            have hk_eq : k' = k := by rw [hk', hk]
            have hecho_any : 8 ≤ ms.length → fictionet_proto_ip.icmp.echo_at ms ⦃ _ => True ⦄ := fun h8 => by
              unfold fictionet_proto_ip.icmp.echo_at
              step with hbe_any 4#usize (by scalar_tac) as ⟨_⟩
              step with hbe_any 6#usize (by scalar_tac) as ⟨_⟩
            have hbe32 : ∀ off : Usize, off.val + 3 < ms.length →
                fictionet_proto_ip.icmp.be32 ms off ⦃ _ => True ⦄ := fun off ho => by
              unfold fictionet_proto_ip.icmp.be32
              have ho' : off.val + 3 < ms.val.length := by simpa [Slice.length] using ho
              step as ⟨_, _⟩; simp only [lift, bind_ok]
              step as ⟨_, _, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩
              step as ⟨_, _, _⟩
              step as ⟨_, _⟩; step as ⟨_, _⟩
              step as ⟨_, _, _⟩
              step as ⟨_, _⟩; step as ⟨_, _⟩
            have hts : 20 ≤ ms.length → fictionet_proto_ip.icmp.timestamp_at ms ⦃ _ => True ⦄ := fun h20 => by
              unfold fictionet_proto_ip.icmp.timestamp_at
              step with hecho_any (by omega) as ⟨_⟩
              step with hbe32 8#usize (by scalar_tac) as ⟨_⟩
              step with hbe32 12#usize (by scalar_tac) as ⟨_⟩
              step with hbe32 16#usize (by scalar_tac) as ⟨_⟩
            split
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              step with hecho_any h8 as ⟨_⟩; simp [IsV4IcmpMsg]
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              step with hbe_any 6#usize (by scalar_tac) as ⟨v⟩
              have hnhm : fictionet_proto_ip.icmp.next_hop_mtu c' v ⦃ _ => True ⦄ := by
                unfold fictionet_proto_ip.icmp.next_hop_mtu; split <;> (rw [WP.spec_ok]; trivial)
              step with hnhm as ⟨_⟩; simp [IsV4IcmpMsg]
            · rw [WP.spec_ok]; trivial
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              have h8v : 8 ≤ ms.val.length := by simpa [Slice.length] using h8
              step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; simp [IsV4IcmpMsg]
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              step with hecho_any h8 as ⟨_⟩; simp [IsV4IcmpMsg]
            · rw [WP.spec_ok]; trivial
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              have h8v : 8 ≤ ms.val.length := by simpa [Slice.length] using h8
              step as ⟨_, _⟩; simp [IsV4IcmpMsg]
            · have h20 : 20 ≤ ms.length := by have := hln20 (by rw [← hk_eq]; decide); omega
              step with hts h20 as ⟨_⟩; simp [IsV4IcmpMsg]
            · have h20 : 20 ≤ ms.length := by have := hln20 (by rw [← hk_eq]; decide); omega
              step with hts h20 as ⟨_⟩; simp [IsV4IcmpMsg]
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              step with hecho_any h8 as ⟨_⟩; simp [IsV4IcmpMsg]
            · have h8 : 8 ≤ ms.length := by have := hln8 (by rw [← hk_eq]; decide); omega
              step with hecho_any h8 as ⟨_⟩; simp [IsV4IcmpMsg]
            · rw [WP.spec_ok]; trivial
          apply WP.spec_bind hrm
          intro m hm
          rw [WP.spec_ok]; exact ⟨h4, hm⟩
  rw [h, WP.spec_ok] at hspec
  exact hspec

private theorem message_of_spec (h : fictionet_proto_ip.ipv4.Header) (d : Slice U8)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hhl_tl : v4HeaderLen w ≤ v4TotalLength w) (htl_d : v4TotalLength w ≤ w.length) :
    v4.message_of h d ⦃ r =>
      match r with
      | none => ¬ ChecksumVerifies (payload4 w) ∨ (payload4 w).length < 8 ∨
          ((byteAt (payload4 w) 0 = 13 ∨ byteAt (payload4 w) 0 = 14) ∧ (payload4 w).length < 20) ∨
          Icmp4HasError (payload4 w) .undefinedCode
      | some msg =>
          ChecksumVerifies (payload4 w) ∧ 4 ≤ (payload4 w).length ∧
          let m := payload4 w
          let t := byteAt m 0
          let c := byteAt m 1
          let q := m.drop 8
          (match msg with
           | .V4EchoRequest e => 8 ≤ m.length ∧ t = 8 ∧ c = 0 ∧
               icmp4Meaning m = some (.echo 0 e.identifier.bv e.sequence.bv q)
           | .V4DestinationUnreachable cd _ => 8 ≤ m.length ∧ t = 3 ∧ cd.val = c ∧
               errorQuote4 (icmp4Message m) = some q ∧
               ∃ mtu, icmp4Meaning m = some (.destinationUnreachable cd.bv mtu q)
           | .V4TimeExceeded cd => 8 ≤ m.length ∧ t = 11 ∧ cd.val = c ∧
               errorQuote4 (icmp4Message m) = some q ∧
               icmp4Meaning m = some (.timeExceeded cd.bv q)
           | .V4ParameterProblem cd ptr => 8 ≤ m.length ∧ t = 12 ∧ cd.val = c ∧
               errorQuote4 (icmp4Message m) = some q ∧
               icmp4Meaning m = some (.parameterProblem cd.bv ptr.bv q)
           | .V4EchoReply _ => t = 0 ∧ errorQuote4 (icmp4Message m) = none
           | .V4SourceQuench => t = 4 ∧ errorQuote4 (icmp4Message m) = none
           | .V4Redirect _ _ => t = 5 ∧ errorQuote4 (icmp4Message m) = none
           | .V4TimestampRequest _ => t = 13 ∧ errorQuote4 (icmp4Message m) = none
           | .V4TimestampReply _ => t = 14 ∧ errorQuote4 (icmp4Message m) = none
           | .V4InformationRequest _ => t = 15 ∧ errorQuote4 (icmp4Message m) = none
           | .V4InformationReply _ => t = 16 ∧ errorQuote4 (icmp4Message m) = none
           | .V4Unknown ty _ => ty.val = t ∧ t ≠ 0 ∧ t ≠ 3 ∧ t ≠ 4 ∧ t ≠ 5 ∧ t ≠ 8 ∧
               t ≠ 11 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 16 ∧
               errorQuote4 (icmp4Message m) = none
           | _ => False) ⦄ := by
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  unfold v4.message_of
  obtain ⟨ms, hms, hms_eq, hms_len⟩ := ok_of_spec (show
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
        { start := h.header_len, «end» := h.total_len } ⦃ s =>
        s.val = d.val.slice h.header_len.val h.total_len.val ∧
        s.length = h.total_len.val - h.header_len.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  rw [hms, bind_ok]
  have hms_w : wire ms.val = payload4 w := by
    rw [hms_eq, hw_eq]
    unfold payload4 slice
    rw [hhl, htl]; unfold v4HeaderLen
    simp only [List.slice, wire_take, wire_drop, hw_eq]
  obtain ⟨ck, hck, hck_iff⟩ := ok_of_spec (IpCodecWire.checksum_verifies ms)
  rw [hck, bind_ok]
  by_cases hck_nz : ck != 0#u16
  · simp only [hck_nz, ↓reduceIte, WP.spec_ok]
    left; intro hcv
    have h0 : ck = 0#u16 := UScalar.eq_of_val_eq (hck_iff.mpr (by change ChecksumVerifies (wire ms.val); rw [hms_w]; exact hcv))
    simp [h0] at hck_nz
  · simp only [hck_nz, Bool.false_eq_true, ↓reduceIte]
    have hcv : ChecksumVerifies (payload4 w) := by
      have h0 : ck = 0#u16 := (bne_eq_false_iff_eq).mp (Bool.eq_false_iff.mpr hck_nz)
      rw [← hms_w]; exact hck_iff.mp (by rw [h0]; rfl)
    obtain ⟨r, hr, hread⟩ := ok_of_spec (IcmpHeaderRfc.icmp4_header_decode ms)
    rw [hr, bind_ok]
    rw [show List.map (fun (x : U8) => UInt8.ofBitVec x.bv) ms.val = payload4 w from hms_w] at hread
    cases r with
    | Err e =>
      dsimp only; rw [WP.spec_ok]
      rcases hread with ⟨rfl, htr⟩ | ⟨rfl, herr⟩
      · unfold Icmp4HasError icmp4MinLength icmpType at htr
        by_cases h1314 : byteAt (payload4 w) 0 = 13 ∨ byteAt (payload4 w) 0 = 14
        · simp only [h1314, ↓reduceIte] at htr
          exact Or.inr (Or.inr (Or.inl ⟨h1314, htr⟩))
        · simp only [h1314, ↓reduceIte] at htr
          split at htr <;> exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr herr))
    | Ok rd =>
      dsimp only; rw [WP.spec_ok]
      obtain ⟨_, hmean_ok⟩ := hread
      obtain ⟨hms4, hnv6_rd⟩ := icmp_read_v4_not_v6 ms rd hr
      have h4_all : 4 ≤ (payload4 w).length := by rw [← hms_w, wire_length]; exact hms4
      have hbv8 : ∀ u : U8, BitVec.ofNat 8 u.val = u.bv := fun u =>
        BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u8_lt u)])
      have hbv16 : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u =>
        BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt (u16_lt u)])
      cases hm : rd.message with
      | V4EchoRequest e =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, h8, ht8, hc0⟩ := icmp4Meaning_cases _ _ hmean_ok
        refine ⟨hcv, h4_all, h8, ht8, by simpa using hc0.symm, ?_⟩
        rw [hbv16 e.identifier, hbv16 e.sequence] at hmean_ok
        exact hmean_ok
      | V4DestinationUnreachable cd mtu =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, h8, ht3, hcd, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        have hcd' : cd.val = byteAt (payload4 w) 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt cd)] at hcd; exact hcd
        refine ⟨hcv, h4_all, h8, ht3, hcd', by unfold icmp4Message errorQuote4; rw [ht3]; rfl, ?_⟩
        rw [hbv8 cd] at hmean_ok; exact ⟨_, hmean_ok⟩
      | V4TimeExceeded cd =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, h8, ht11, hcd, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        have hcd' : cd.val = byteAt (payload4 w) 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt cd)] at hcd; exact hcd
        refine ⟨hcv, h4_all, h8, ht11, hcd', by unfold icmp4Message errorQuote4; rw [ht11]; rfl, ?_⟩
        rw [hbv8 cd] at hmean_ok; exact hmean_ok
      | V4ParameterProblem cd ptr =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, h8, ht12, hcd, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        have hcd' : cd.val = byteAt (payload4 w) 1 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt cd)] at hcd; exact hcd
        refine ⟨hcv, h4_all, h8, ht12, hcd', by unfold icmp4Message errorQuote4; rw [ht12]; rfl, ?_⟩
        rw [hbv8 cd, hbv8 ptr] at hmean_ok; exact hmean_ok
      | V4EchoReply e =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht0, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht0, by unfold icmp4Message errorQuote4; rw [ht0]; rfl⟩
      | V4SourceQuench =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht4, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht4, by unfold icmp4Message errorQuote4; rw [ht4]; rfl⟩
      | V4Redirect _ _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht5, _⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht5, by unfold icmp4Message errorQuote4; rw [ht5]; rfl⟩
      | V4TimestampRequest _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht13⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht13, by unfold icmp4Message errorQuote4; rw [ht13]; rfl⟩
      | V4TimestampReply _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht14⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht14, by unfold icmp4Message errorQuote4; rw [ht14]; rfl⟩
      | V4InformationRequest _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht15⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht15, by unfold icmp4Message errorQuote4; rw [ht15]; rfl⟩
      | V4InformationReply _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, _, ht16⟩ := icmp4Meaning_cases _ _ hmean_ok
        exact ⟨hcv, h4_all, ht16, by unfold icmp4Message errorQuote4; rw [ht16]; rfl⟩
      | V4Unknown ty _ =>
        rw [hm] at hmean_ok; dsimp only at hmean_ok
        obtain ⟨_, hty, hne0, hne3, hne4, hne5, hne8, hne11, hne12, hne13, hne14, hne15, hne16⟩ :=
          icmp4Meaning_cases _ _ hmean_ok
        have hty' : ty.val = byteAt (payload4 w) 0 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt ty)] at hty; exact hty
        exact ⟨hcv, h4_all, hty', hne0, hne3, hne4, hne5, hne8, hne11, hne12, hne13, hne14, hne15, hne16,
          errorQuote4_icmp4Message_ne _ hne3 hne11 hne12⟩
      | V6DestinationUnreachable _ | V6PacketTooBig _ | V6TimeExceeded _
      | V6ParameterProblem _ _ | V6EchoRequest _ | V6EchoReply _ | V6Unknown _ _ =>
        rw [hm] at hnv6_rd; exact False.elim hnv6_rd

private theorem quoted_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (hok : ConfigOk c e4 e6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hw : WellFormed4 w) (hfr : arrived.fragments = false)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (httl : h.ttl.val = v4Ttl w) (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (h8 : 8 ≤ (payload4 w).length)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6) w (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6) w (castOf arrived.link) ∧ IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6) w (castOf arrived.link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    v4.quoted mem host h arrived d ⦃ r =>
      let q := (payload4 w).drop 8
      match r with
      | none => quotedProtocol q = none ∨ q.length < v4HeaderLen q
      | some up =>
          ∃ pr spec te,
            quotedProtocol q = some pr ∧
            SpecDest (hostOf c e4 e6) false (destination4 w) spec ∧
            (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te)) ∧
            ReadUp4 up (.upward (.error pr (error4 w spec q))) ⦄ := by
  have hdl : d.length = w.length := by rw [hw_eq, wire_length]
  have hhl_tl : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have htl_d : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have hpay_len : (payload4 w).length = v4TotalLength w - v4HeaderLen w := by
    unfold payload4 slice; simp; unfold v4HeaderLen at hhl_tl ⊢; omega
  have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
  have hhl60 : h.header_len.val ≤ 60 := by
    rw [hhl]; unfold v4HeaderLen; have : v4Ihl w < 16 := (by unfold v4Ihl; omega); omega
  unfold v4.quoted
  step as ⟨i8, hi8⟩
  obtain ⟨qs, hqs, hqs_eq, hqs_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeUsizeSlice.index
        { start := i8, «end» := h.total_len } d ⦃ s =>
        s.val = d.val.slice i8.val h.total_len.val ∧
        s.length = h.total_len.val - i8.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  rw [hqs, bind_ok]
  have hqs_w : wire qs.val = (payload4 w).drop 8 := by
    rw [hqs_eq, hw_eq, hi8, hhl, htl]
    unfold payload4 slice v4HeaderLen
    unfold v4HeaderLen at hhl_tl hhl
    simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
    rw [← hw_eq]; congr 1
  obtain ⟨oq, hoq, hq_spec⟩ := ok_of_spec (Ipv4Rejoin.ipv4_quoted qs)
  rw [hoq, bind_ok]
  rw [show List.map (fun (x : U8) => UInt8.ofBitVec x.bv) qs.val = (payload4 w).drop 8 from hqs_w] at hq_spec
  cases oq with
  | none =>
    simp only [WP.spec_ok]
    simpa [← hqs_w, wire_length, Slice.length] using hq_spec
  | some orig =>
    dsimp only
    obtain ⟨hqp, hohl, hohl_le⟩ := hq_spec
    have h20 : 20 ≤ w.length := hw.1
    have hhl_ge20 : 20 ≤ h.header_len.val := by
      rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
    have htl_lt : h.total_len.val < 65536 := by
      rw [htl]; unfold v4TotalLength be16; exact beNat_lt w 2 2
    have hi2_le : i8.val + orig.header_len.val ≤ h.total_len.val := by
      have : qs.length = h.total_len.val - i8.val := hqs_len
      omega
    obtain ⟨hs_pkt, hpkt_op, hpkt_eq, hpkt_len⟩ := ok_of_spec (show
        core.slice.index.SliceIndexRangeToUsizeSlice.index
          { «end» := h.total_len } d ⦃ s => s.val = d.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
      step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
    obtain ⟨i2, hi2_op, hi2_v⟩ := ok_of_spec (Usize.add_spec (x := i8) (y := orig.header_len) (by scalar_tac))
    have hcast_u32 : ∀ (u : Usize), u.val < 65536 → (UScalar.cast .U32 u : U32).val = u.val := by
      intro u hu
      rw [UScalar.cast_val_eq]
      have : (65536 : Nat) ≤ 2 ^ UScalarTy.U32.numBits := by decide
      exact Nat.mod_eq_of_lt (by omega)
    have hi1_v : (UScalar.cast .U32 h.header_len : U32).val = h.header_len.val :=
      hcast_u32 h.header_len (by omega)
    have hi3_v : (UScalar.cast .U32 i2 : U32).val = i2.val :=
      hcast_u32 i2 (by omega)
    have hi4_v : (UScalar.cast .U32 h.total_len : U32).val = h.total_len.val :=
      hcast_u32 h.total_len htl_lt
    have hpkt_w : wire hs_pkt.val = w.take h.total_len.val := by
      rw [hpkt_eq, hw_eq]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, wire_take]
    have hdst_nb : destination4 w = natBytes 4 h.destination.val := by
      have h4 : (destination4 w).length = 4 := by simp [destination4, slice]; omega
      rw [← natBytes_addr4 (destination4 w) h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
      have hbe : beNat (destination4 w) 0 4 = h.destination.val := by
        rw [hdst]; unfold destination4 v4Dst be32
        simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [List.getElem?_take, List.getElem?_drop]
      rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
    -- SpecDest via `v4.specific`:
    obtain ⟨sp, hsp_eval, hsp_ok⟩ :
        ∃ sp : fictionet_interface_datagrams.Specific,
          (do
            let b ← match arrived.cast with | .Ours => ok true | _ => ok false
            v4.specific mem host b) = ok sp ∧
          SpecDest (hostOf c e4 e6) false (destination4 w) (specOf (destination4 w) sp) := by
      cases hcc : arrived.cast with
      | Not => exact absurd hcc hcast_ne
      | Ours =>
        obtain ⟨_, hloc, _⟩ := hours.mp hcc
        obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 hok h.destination hloc
        refine ⟨.Destination, by unfold v4.specific; simp, ?_⟩
        unfold SpecDest specOf
        rw [hdst_nb]
        have hbf : broadcastTo4 (hostOf c e4 e6) (natBytes 4 h.destination.val) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
        have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
        simp [hbf, hmf]
      | Broadcast | Multicast =>
        have hbm : (broadcastTo4 (hostOf c e4 e6) (destination4 w) || multicast4 (destination4 w)) = true := by
          rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
          first
          | exact Or.inl (hbc.mp hcc).2.1
          | (have hd_dest := haddr.1
             rw [hdst_nb, destined4_hostOf_iff] at hd_dest
             have hnl : ¬ IsLocal4 e4 h.destination := by
               intro hl; by_cases hlb : arrived.link = .Broadcast
               · have hlt := local4_facts c e4 e6 hok h.destination hl
                 have := haddr.2.2 (by rw [hlb]; rfl)
                 rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
                 rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
               · have := hours.mpr ⟨haddr, hl, hlb⟩; rw [hcc] at this; cases this
             have hnb : ¬ IsBcast4 e4 h.destination := by
               intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; rw [hcc] at this; cases this
             rcases hd_dest.2 with hl | hb | hm
             · exact absurd hl hnl
             · exact absurd hb hnb
             · right; omega)
        by_cases hlen0 : host.v4_len > 0#usize
        · have h0lt : 0 < s4.length := by scalar_tac
          obtain ⟨e0, he0, he0v⟩ := ok_of_spec (Slice.index_usize_spec s4 0#usize h0lt)
          refine ⟨.Own4 (core.num.U32.to_be_bytes e0.address),
            by unfold v4.specific; simp [hlen0, hs4, he0, lift], ?_⟩
          unfold SpecDest specOf
          simp only [Bool.false_eq_true, ↓reduceIte, hbm, u32_to_be_bytes_wire]
          refine ⟨fun a ha => ?_, fun h => by cases h⟩
          injection ha with ha; subst ha
          rw [local4_hostOf_iff]
          refine ⟨e0, ?_, rfl⟩
          rw [← hs4eq]
          have h0t : 0 < (s4.val.take host.v4_len.val).length := by simp [Slice.length] at hs4le ⊢; scalar_tac
          have hmem := List.getElem_mem h0t
          simpa [he0v, getElem!_pos, List.getElem_take, h0lt] using hmem
        · refine ⟨.Unknown, by unfold v4.specific; simp [hlen0], ?_⟩
          unfold SpecDest specOf
          simp only [Bool.false_eq_true, ↓reduceIte, hbm]
          refine ⟨(fun _ h => by cases h), fun _ a => ?_⟩
          have he4_nil : e4 = [] := by
            have hz : host.v4_len.val = 0 := by scalar_tac
            rw [← hs4eq, hz]; simp
          simp [hostOf, he4_nil]
    have hq_pr : v4Protocol ((payload4 w).drop 8) = orig.protocol.val := by
      unfold quotedProtocol at hqp
      split_ifs at hqp
      · exact Option.some.inj hqp
    have hsrc_w' : source4 (wire hs_pkt.val) = source4 w := by
      rw [hpkt_w]; unfold source4 slice
      rw [List.drop_take, List.take_take]
      congr 1; omega
    have hdst_w' : destination4 (wire hs_pkt.val) = destination4 w := by
      rw [hpkt_w]; unfold destination4 slice
      rw [List.drop_take, List.take_take]
      congr 1; omega
    have hb0_w' : byteAt (wire hs_pkt.val) 0 / 16 = 4 := by
      rw [hpkt_w]; unfold byteAt
      rw [List.getElem?_take_of_lt (by omega)]
      exact hw.2.1
    have hhdr_w' : slice (wire hs_pkt.val) 0 h.header_len.val = header4 w := by
      rw [hpkt_w]; unfold header4 slice
      rw [List.drop_zero, List.take_take, hhl]
      unfold v4HeaderLen at hhl_tl ⊢
      congr 1; omega
    have hpay_w' : slice (wire hs_pkt.val) h.header_len.val (h.total_len.val - h.header_len.val) = payload4 w := by
      rw [hpkt_w]; unfold payload4 slice
      rw [List.drop_take, List.take_take, hhl, htl]
      unfold v4HeaderLen at hhl_tl ⊢
      congr 1; omega
    have hpkt_wlen : (wire hs_pkt.val).length = h.total_len.val := by
      rw [wire_length]; exact hpkt_len
    have hpay_drop : (wire hs_pkt.val).drop h.header_len.val = payload4 w := by
      rw [← hpay_w']
      unfold slice
      rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen])]
    have hoh_w' : slice (wire hs_pkt.val) (h.header_len.val + 8) (i2.val - (h.header_len.val + 8)) =
        ((payload4 w).drop 8).take (v4Ihl ((payload4 w).drop 8) * 4) := by
      have hlen_sub : i2.val - (h.header_len.val + 8) = v4Ihl ((payload4 w).drop 8) * 4 := by
        rw [hi2_v, hi8, hohl]; unfold v4HeaderLen; omega
      rw [hlen_sub, ← hpay_drop, List.drop_drop]; rfl
    have hqd_w' : slice (wire hs_pkt.val) i2.val (h.total_len.val - i2.val) =
        ((payload4 w).drop 8).drop (v4Ihl ((payload4 w).drop 8) * 4) := by
      have hi2_eq : i2.val = h.header_len.val + 8 + v4Ihl ((payload4 w).drop 8) * 4 := by
        rw [hi2_v, hi8, hohl]; unfold v4HeaderLen; rfl
      unfold slice
      rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen]), hi2_eq, ← hpay_drop,
        List.drop_drop, List.drop_drop]
    have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
        let te : fictionet_interface_datagrams.Errored (Slice U8) :=
          { packet := hs_pkt,
            start := UScalar.cast .U32 h.header_len,
            upper := UScalar.cast .U32 i2,
            «end» := UScalar.cast .U32 h.total_len,
            protocol := orig.protocol,
            hop_limit := h.ttl,
            fragment_header := arrived.fragments,
            specific := sp' }
        let up : fictionet_interface_datagrams.Up
            (fictionet_interface_datagrams.Datagram (Slice U8))
            (fictionet_interface_datagrams.Errored (Slice U8)) :=
          .Upward (.Error orig.protocol te)
        (∃ pr spec te',
          quotedProtocol ((payload4 w).drop 8) = some pr ∧
          SpecDest (hostOf c e4 e6) false (destination4 w) spec ∧
          (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te')) ∧
          ReadUp4 up (.upward (.error pr (error4 w spec ((payload4 w).drop 8))))) := by
      intro sp' hsp'
      subst hsp'
      refine ⟨orig.protocol.val, specOf (destination4 w) sp', _, hqp, hsp_ok, ⟨orig.protocol, rfl, rfl⟩, rfl, ?_⟩
      unfold ReadError4 error4 control4
      dsimp only
      rw [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w']
      exact ⟨hhl_ge20, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, httl.symm, hfr.symm,
        rfl, rfl, rfl, hq_pr, rfl, rfl, rfl⟩
    rw [hpkt_op, bind_ok]; simp only [lift, bind_ok]
    rw [hi2_op, bind_ok]
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl
    | Broadcast | Multicast =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl

/-! ## `v4.arrive` refinement -/

private theorem specDest_choice (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hok : ConfigOk c e4 e6) (w : List UInt8) (hw : 20 ≤ w.length) (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6) w link) (d : Ipv4Datagram) (hdm : ipv4Meaning w = some d) :
    ∃ spec, SpecDest (hostOf c e4 e6) false (destination4 w) spec ∧
      (e4 ≠ [] → (hostAddresses (hostOf c e4 e6)).ownAddress (addr4 (spec.getD []))) ∧
      (let dstBM := v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses (hostOf c e4 e6)).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
       ¬ dstBM ∧ ¬ v4IsThisNetwork d.header.dst → addr4 (spec.getD []) = d.header.dst) := by
  have hdl : (destination4 w).length = 4 := by simp [destination4, slice]; omega
  have hdst_d : d.header.dst = addr4 (destination4 w) := by
    unfold ipv4Meaning at hdm; dsimp only at hdm
    split at hdm
    · split at hdm
      · cases hdm
        unfold addr4 destination4
        rw [beNat_slice4]; rfl
      · cases hdm
    · cases hdm
  by_cases hbm : (broadcastTo4 (hostOf c e4 e6) (destination4 w) || multicast4 (destination4 w)) = true
  · cases he4 : e4 with
    | nil =>
      rw [he4] at hbm
      refine ⟨none, ?_, fun h => absurd rfl h, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        exact ⟨(fun _ h => by cases h), fun _ a => by simp [hostOf]⟩
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c [] e6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
    | cons e0 es =>
      rw [he4] at hbm
      refine ⟨some (natBytes 4 e0.address.val), ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        refine ⟨fun a ha => ?_, (fun h => by cases h)⟩
        injection ha with ha; subst ha
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · intro _
        show (hostOf c (e0 :: es) e6).local4 (natBytes 4 (addr4 (natBytes 4 e0.address.val)).toNat) = true
        rw [addr4_natBytes e0.address, UScalar.bv_toNat]
        rw [local4_hostOf_iff]; exact ⟨e0, List.mem_cons_self, rfl⟩
      · dsimp only; intro ⟨hnbm, _⟩
        exfalso; apply hnbm
        rw [hdst_d]
        simp only [Bool.or_eq_true, broadcastTo4] at hbm
        have hnat := natBytes_addr4 (destination4 w) hdl
        rcases hbm with ((hlim | hzer) | hdir) | hmc
        · left; unfold v4IsLimitedBroadcast
          unfold limited4 at hlim; simp only [beq_iff_eq] at hlim
          have : addr4 (destination4 w) = BitVec.ofNat 32 4294967295 := by rw [hlim]; decide
          rw [this]; rfl
        · right; left; unfold v4IsZeroBroadcast
          unfold zero4 at hzer; simp only [beq_iff_eq] at hzer
          have : addr4 (destination4 w) = BitVec.ofNat 32 0 := by rw [hzer]; decide
          rw [this]; rfl
        · right; right; left
          show (hostOf c (e0 :: es) e6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
  · have hbm_f : (broadcastTo4 (hostOf c e4 e6) (destination4 w) || multicast4 (destination4 w)) = false :=
      Bool.eq_false_iff.mpr hbm
    have hloc : (hostOf c e4 e6).local4 (destination4 w) = true := by
      have hd := haddr.1
      unfold destined4 at hd
      simp only [Bool.or_eq_false_iff] at hbm_f
      simp [hbm_f.1, hbm_f.2] at hd
      exact hd.2
    refine ⟨some (destination4 w), ?_, ?_, fun _ => hdst_d.symm⟩
    · unfold SpecDest; simp [hbm_f]
    · intro _
      show (hostOf c e4 e6).local4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
      rw [natBytes_addr4 _ hdl]; exact hloc

private theorem valid_icmp4_meaning (m : List UInt8) (h8 : 8 ≤ m.length)
    (hk : (icmpError4 (byteAt m 0) = true ∧ byteAt m 0 ≠ 4) ∨ byteAt m 0 = 0 ∨ byteAt m 0 = 8 ∨
      ((byteAt m 0 = 13 ∨ byteAt m 0 = 14) ∧ 20 ≤ m.length) ∨
      ((byteAt m 0 = 17 ∨ byteAt m 0 = 18) ∧ 12 ≤ m.length)) :
    ∃ x, icmp4Meaning m = some x := by
  have hmin : ¬ m.length < icmp4MinLength (icmpType m) := by
    unfold icmp4MinLength icmpType
    split
    · rename_i h13
      rcases hk with ⟨he, _⟩ | h | h | ⟨_, h20⟩ | ⟨h, _⟩
      · simp [icmpError4] at he; omega
      · omega
      · omega
      · omega
      · omega
    · split
      · rename_i h17
        rcases hk with ⟨he, _⟩ | h | h | ⟨h, _⟩ | ⟨_, h12⟩
        · simp [icmpError4] at he; omega
        · omega
        · omega
        · omega
        · omega
      · omega
  unfold icmp4Meaning
  simp only [hmin, ↓reduceIte]
  by_cases h0 : icmpType m = 0; · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h3 : icmpType m = 3; · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : icmpType m = 4; · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : icmpType m = 5; · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h8' : icmpType m = 8; · simp [h8']
  simp only [h8', ↓reduceIte]
  by_cases h11 : icmpType m = 11; · simp [h11]
  simp only [h11, ↓reduceIte]
  by_cases h12 : icmpType m = 12; · simp [h12]
  simp only [h12, ↓reduceIte]
  by_cases h13 : icmpType m = 13; · simp [h13]
  simp only [h13, ↓reduceIte]
  by_cases h14 : icmpType m = 14; · simp [h14]
  simp only [h14, ↓reduceIte]
  by_cases h15 : icmpType m = 15; · simp [h15]
  simp only [h15, ↓reduceIte]
  by_cases h16 : icmpType m = 16; · simp [h16]
  simp only [h16, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem match_cast_not : ∀ (c : v4.Cast4), c ≠ .Not →
    (match c with
     | .Ours => ok false
     | .Broadcast => ok false
     | .Multicast => ok false
     | .Not => ok true) = ok false
  | .Ours, _ => rfl
  | .Broadcast, _ => rfl
  | .Multicast, _ => rfl
  | .Not, h => absurd rfl h

/-- IPv4 arrival refinement (`v4.arrive`). Either takes the arrival with a
`Whole.Step` (`recv4` or `icmp4`) preserving `IpInv`, OR (on an Echo Request when
the ICMP queue is full) leaves the state with `IpInv` unchanged and `Owes` holding
(the built-in room disjunct of `Calls.MeetsRfc.arrive`). -/
theorem v4_arrive_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (hne4 : e4 ≠ [])
    (hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 s q)
    (hsz1280 : s.host.icmp.size.val = 1280)
    (hcnt_pos : 0 < s.host.icmp.count.val)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (hok_arr : Arrive4Ok c e4 e6 q.paths (wire p.val) (castOf link)) :
    ∃ a s', v4.arrive mem s now link p = ok (a, s') ∧
      (match a with | .Refused _ | .Held => False | _ => True) ∧
      ((∃ e q',
          Whole.Step (hostOf c e4 e6) ipChoices q e q' ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))] ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).above e = [] ∧
          (match a with
           | .Done => (Whole.whole (hostOf c e4 e6) ipChoices).up e = []
           | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6) ipChoices).up e = [u'] ∧ ReadUp4 u u'
           | _ => False) ∧
          (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
          ((Whole.whole (hostOf c e4 e6) ipChoices).time e = none ∨
           (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t) ∧
          IpInv mem c e4 e6 s' q' ∧
          s'.host.limit.last = s.host.limit.last ∧
          q'.sent4 = q.sent4 ∧
          q'.errors6 = q.errors6) ∨
       (a = .Done ∧ 0 < s.host.icmp.len.val ∧
        IpInv mem c e4 e6 s' q ∧ s'.host.limit.last = s.host.limit.last)) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hcfg : s.host.config = c := hinv.cfgEq
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none =>
    have hna : ¬ Accepted4 (hostOf c e4 e6) (wire p.val) (castOf link) := fun ha =>
      htaken ⟨ha.1, ha.2.2.2⟩
    refine ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok], trivial, Or.inl ?_⟩
    refine ⟨.recv4 (wire p.val) (castOf link) .none, q,
      ⟨fun h => hna h.1, fun h => hna h.2, fun h => h.1 hinv.noIpsec, rfl⟩,
      rfl, rfl, rfl, rfl, Or.inl rfl, hinv, rfl, rfl, rfl⟩
  | some h =>
    obtain ⟨hwf, hclean, htrust, hmean_ex, hhl, htl, htos, hid, hdf, hmf, hfo, httl, hpr, hsrc, hdst⟩ := htaken
    obtain ⟨cast, hcast, hcast_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]; exact hinv.defaults.1) h.source h.destination link)
    have haddr_iff := addressed4_iff_spec c e4 e6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst link
    rw [← hcast_eq] at haddr_iff
    obtain ⟨hne_not, hours, hbc, hmc⟩ := haddr_iff
    by_cases hcast_not : cast = .Not
    · have hna : ¬ Accepted4 (hostOf c e4 e6) (wire p.val) (castOf link) := fun ha =>
        (hne_not.mpr ha.2.2.1) hcast_not
      refine ⟨.Done, s, by unfold v4.arrive; rw [hot, bind_ok]; dsimp only; rw [hcast, bind_ok]; simp [hcast_not],
        trivial, Or.inl ?_⟩
      refine ⟨.recv4 (wire p.val) (castOf link) .none, q,
        ⟨fun h => hna h.1, fun h => hna h.2, fun h => h.1 hinv.noIpsec, rfl⟩,
        rfl, rfl, rfl, rfl, Or.inl rfl, hinv, rfl, rfl, rfl⟩
    · have hcast_ne : cast ≠ .Not := hcast_not
      have haddr : Addressed4 (hostOf c e4 e6) (wire p.val) (castOf link) := hne_not.mp hcast_ne
      have hwh : Whole4 (wire p.val) := hok_arr.1 ⟨hwf, hclean⟩
      have hacc : Accepted4 (hostOf c e4 e6) (wire p.val) (castOf link) := ⟨hwf, hwh, haddr, hclean⟩
      have hnf : v4.is_fragment h = ok false := by
        unfold v4.is_fragment
        have h1 : h.more_fragments = false := hmf.trans hwh.1
        have h2 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by rw [hfo, hwh.2]; rfl)
        simp [h1, h2]
      have hmatch_f := match_cast_not cast hcast_ne
      -- Dispatch on `h.protocol = 1` vs `≠ 1`:
      have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
      by_cases hp1 : h.protocol = 1#u8
      · -- ICMPv4 path (`v4.icmp`)!
        have hp1v : v4Protocol (wire p.val) = 1 := by rw [← hpr, hp1]; rfl
        -- `v4.arrive` steps to `v4.icmp`:
        have harr_eq : v4.arrive mem s now link p = (do
            let (a, h1) ← v4.icmp mem s.host now { cast := cast, link := link, fragments := false } p
            ok (a, { s with host := h1 })) := by
          unfold v4.arrive v4.deliver
          rw [hot, bind_ok]; dsimp only
          rw [hcast, bind_ok]
          cases hcc : cast with
          | Not => exact absurd hcc hcast_ne
          | Ours | Broadcast | Multicast =>
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hnf, hicmp_n, hp1]
        -- Helper to build a quiet `Whole.Step.icmp4`:
        obtain ⟨d_m, hdm, hdm_pay⟩ := hmean_ex
        obtain ⟨spec_c, hspec_c, hown_c, hdst_c⟩ :=
          specDest_choice c e4 e6 hinv.cfgOk (wire p.val) hwf.1 (castOf link) haddr d_m hdm
        -- Evaluate `v4.message_of h p`:
        obtain ⟨om, hom, hm_spec⟩ := ok_of_spec
          (message_of_spec h p (wire p.val) rfl hhl htl hwf.2.2.2.1 hwf.2.2.2.2.1)
        -- Helper for discarding / quiet ICMPv4 when `v4.icmp` returns `(.Done, s.host)`:
        have hquiet :
            (∀ (hia : IcmpAccepted4 (hostOf c e4 e6) (wire p.val) (castOf link)),
              RecvIcmp4 (hostOf c e4 e6) (wire p.val) (castOf link) .none ∧
              ∀ c0 id0 sq0 data0, icmp4Meaning d_m.payload = some (.echo c0 id0 sq0 data0) →
                (v4IsLimitedBroadcast d_m.header.dst ∨ v4IsZeroBroadcast d_m.header.dst ∨
                 (hostAddresses (hostOf c e4 e6)).directedBroadcast d_m.header.dst ∨
                 v4IsMulticast d_m.header.dst) ∨ v4IsThisNetwork d_m.header.src) →
            ∃ e q', Whole.Step (hostOf c e4 e6) ipChoices q e q' ∧
              (Whole.whole (hostOf c e4 e6) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))] ∧
              (Whole.whole (hostOf c e4 e6) ipChoices).above e = [] ∧
              (Whole.whole (hostOf c e4 e6) ipChoices).up e = [] ∧
              (Whole.whole (hostOf c e4 e6) ipChoices).down e = [] ∧
              ((Whole.whole (hostOf c e4 e6) ipChoices).time e = none ∨
               (Whole.whole (hostOf c e4 e6) ipChoices).time e = some t) ∧
              IpInv mem c e4 e6 s q' ∧ s.host.limit.last = s.host.limit.last ∧ q'.sent4 = q.sent4 ∧ q'.errors6 = q.errors6 := by
          intro hq_hyp
          by_cases hia : IcmpAccepted4 (hostOf c e4 e6) (wire p.val) (castOf link)
          · obtain ⟨hri, hecho_dis⟩ := hq_hyp hia
            have ⟨_, _, hvi⟩ := hia
            obtain ⟨_, h8, hkind⟩ := hvi none
            obtain ⟨x, hx⟩ := valid_icmp4_meaning (payload4 (wire p.val)) h8 hkind
            rw [← hdm_pay] at hx
            -- Build `(act, paths)` with `owe = [], paths = q.paths`:
            have hact : ∃ act, Answer4 (hostOf c e4 e6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
              cases hx_case : x with
              | echo c0 id0 sq0 data0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inr ⟨rfl, ?_⟩⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
                rcases hecho_dis c0 id0 sq0 data0 hx with hd | hs
                · exact Or.inl hd
                · exact Or.inr (Or.inl hs)
              | echoReply c0 id0 sq0 data0 =>
                rw [hx_case] at hx
                refine ⟨.toIcmpUser (.echoReply c0 id0 sq0 data0), fun _ =>
                  ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                    ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | destinationUnreachable c0 m0 q0 =>
                rw [hx_case] at hx
                have hmc3 := icmp4Meaning_cases (payload4 (wire p.val)) (.destinationUnreachable c0 m0 q0) (by rw [← hdm_pay]; exact hx)
                obtain ⟨_, _, ht3, _, hqeq⟩ := hmc3
                have hq_none : quotedProtocol q0 = none := by
                  by_contra hne
                  cases hqp : quotedProtocol q0 with
                  | none => exact hne hqp
                  | some pr =>
                    have hpr_ne1 : pr ≠ 1 := ((hok_arr.2 hia).2.2.2.1 (Or.inl ht3) pr (by rw [← hqeq]; exact hqp)).2
                    have heq4 : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some q0 := by
                      unfold icmp4Message errorQuote4; simp [ht3, hqeq]
                    exact hri ⟨hia, q0, pr, heq4, hqp, by simp [hostOf, hpr_ne1]⟩
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, by simp [hq_none]⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | timeExceeded c0 q0 =>
                rw [hx_case] at hx
                have hmc11 := icmp4Meaning_cases (payload4 (wire p.val)) (.timeExceeded c0 q0) (by rw [← hdm_pay]; exact hx)
                obtain ⟨_, _, ht11, _, hqeq⟩ := hmc11
                have hq_none : quotedProtocol q0 = none := by
                  by_contra hne
                  cases hqp : quotedProtocol q0 with
                  | none => exact hne hqp
                  | some pr =>
                    have hpr_ne1 : pr ≠ 1 := ((hok_arr.2 hia).2.2.2.1 (Or.inr (Or.inl ht11)) pr (by rw [← hqeq]; exact hqp)).2
                    have heq4 : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some q0 := by
                      unfold icmp4Message errorQuote4; simp [ht11, hqeq]
                    exact hri ⟨hia, q0, pr, heq4, hqp, by simp [hostOf, hpr_ne1]⟩
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, by simp [hq_none]⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | parameterProblem c0 ptr0 q0 =>
                rw [hx_case] at hx
                have hmc12 := icmp4Meaning_cases (payload4 (wire p.val)) (.parameterProblem c0 ptr0 q0) (by rw [← hdm_pay]; exact hx)
                obtain ⟨_, _, ht12, _, hqeq⟩ := hmc12
                have hq_none : quotedProtocol q0 = none := by
                  by_contra hne
                  cases hqp : quotedProtocol q0 with
                  | none => exact hne hqp
                  | some pr =>
                    have hpr_ne1 : pr ≠ 1 := ((hok_arr.2 hia).2.2.2.1 (Or.inr (Or.inr ht12)) pr (by rw [← hqeq]; exact hqp)).2
                    have heq4 : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some q0 := by
                      unfold icmp4Message errorQuote4; simp [ht12, hqeq]
                    exact hri ⟨hia, q0, pr, heq4, hqp, by simp [hostOf, hpr_ne1]⟩
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, by simp [hq_none]⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | sourceQuench c0 q0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | redirect c0 g0 q0 =>
                rw [hx_case] at hx
                have hmc5 := icmp4Meaning_cases (payload4 (wire p.val)) (.redirect c0 g0 q0) (by rw [← hdm_pay]; exact hx)
                obtain ⟨_, _, ht5, hc0, hg0_eq, hq0⟩ := hmc5
                have hg0 : natBytes 4 g0.toNat = slice (payload4 (wire p.val)) 4 4 := by
                  have hlen_s : (slice (payload4 (wire p.val)) 4 4).length = 4 := by
                    simp [slice]; omega
                  rw [← natBytes_addr4 (slice (payload4 (wire p.val)) 4 4) hlen_s]
                  congr 1; rw [hg0_eq]; unfold addr4
                  rw [beNat_slice4]
                have hdm_src : d_m.header.src = addr4 (source4 (wire p.val)) := by
                  obtain ⟨d', _, hdm', _, _, _, hsrc'⟩ := meaning4 (wire p.val) hwf hclean.1
                  have : d' = d_m := Option.some.inj (hdm'.symm.trans hdm)
                  rw [← this, hsrc']
                have hred := (hok_arr.2 hia).2.2.2.2.2.2 ht5
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, ?_⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
                rcases hred with hc3 | hqnone | hnotarr | hgwne
                · exact Or.inr (Or.inr ⟨Or.inr (by omega), rfl⟩)
                · exact Or.inr (Or.inr ⟨Or.inl (by rw [hq0]; exact hqnone), rfl⟩)
                · refine Or.inr (Or.inl ⟨Or.inl ?_, rfl⟩)
                  dsimp only; rw [hg0]; exact hnotarr
                · refine Or.inr (Or.inl ⟨Or.inr ?_, rfl⟩)
                  dsimp only; rw [hdm_src, hq0]
                  have hv4dst_lt : v4Dst ((payload4 (wire p.val)).drop 8) < 2 ^ 32 := by
                    unfold v4Dst be32; exact IpLayerWire.beNat_lt _ 16 4
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv4dst_lt]
                  exact hgwne
              | timestamp c0 id0 sq0 o0 r0 t0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inr ⟨rfl, Or.inl rfl⟩⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | timestampReply c0 id0 sq0 o0 r0 t0 =>
                rw [hx_case] at hx
                refine ⟨.toIcmpUser (.timestampReply c0 id0 sq0 o0 r0 t0), fun _ =>
                  ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                    ⟨fun _ => hown_c hne4, hdst_c, hx, rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | informationRequest c0 id0 sq0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | informationReply c0 id0 sq0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, Or.inl rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
              | unknown t0 c0 rest0 =>
                rw [hx_case] at hx
                refine ⟨.discard, fun _ => ⟨d_m, _, spec_c, hdm, hx, hspec_c, false, none, none, 0, 0,
                  ⟨fun _ => hown_c hne4, hdst_c, hx, rfl⟩, rfl, rfl⟩,
                  fun h => absurd hia h⟩
            obtain ⟨act, hans⟩ := hact
            refine ⟨.icmp4 t (wire p.val) (castOf link) .none act [], q,
              ⟨hp1v, hacc, hri, q.paths, hans, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, Or.inr rfl, hinv, rfl, rfl, rfl⟩
          · refine ⟨.icmp4 t (wire p.val) (castOf link) .none .discard [], q,
              ⟨hp1v, hacc, fun h => hia h.1, q.paths,
                ⟨fun h => absurd h hia, fun _ => ⟨rfl, rfl, rfl⟩⟩, by cases q; simp⟩,
              rfl, rfl, rfl, rfl, Or.inr rfl, hinv, rfl, rfl, rfl⟩
        have hr4z : s.host.routes4_len = 0#usize := hinv.defaults.2.1
        -- Now dispatch on `om` (result of `v4.message_of h p`):
        cases om with
        | none =>
          have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
            rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
            simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
            rw [hom, bind_ok]; dsimp only
            simp only [bind_ok]; cases s; rfl
          refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
          apply hquiet
          intro hia
          -- `hm_spec` says `¬ ChecksumVerifies ∨ len < 8 ∨ ((t=13∨14) ∧ len<20) ∨ Icmp4HasError .undefinedCode`!
          have ⟨_, _, hvi⟩ := hia
          obtain ⟨hck, h8, hkind⟩ := hvi none
          change 8 ≤ (payload4 (wire p.val)).length at h8
          have hcv : ChecksumVerifies (payload4 (wire p.val)) := hck
          rcases hm_spec with hncv | hlt8 | ⟨ht1314, hlt20⟩ | hundef
          · exact absurd hcv hncv
          · exact absurd h8 (by omega)
          · exfalso
            change (icmpError4 (byteAt (payload4 (wire p.val)) 0) = true ∧ byteAt (payload4 (wire p.val)) 0 ≠ 4) ∨
              byteAt (payload4 (wire p.val)) 0 = 0 ∨ byteAt (payload4 (wire p.val)) 0 = 8 ∨
              ((byteAt (payload4 (wire p.val)) 0 = 13 ∨ byteAt (payload4 (wire p.val)) 0 = 14) ∧ 20 ≤ (payload4 (wire p.val)).length) ∨
              ((byteAt (payload4 (wire p.val)) 0 = 17 ∨ byteAt (payload4 (wire p.val)) 0 = 18) ∧ 12 ≤ (payload4 (wire p.val)).length) at hkind
            rcases hkind with ⟨he, _⟩ | ht0 | ht8 | ⟨_, h20⟩ | ⟨ht1718, _⟩
            · simp [icmpError4] at he; omega
            · omega
            · omega
            · omega
            · omega
          · -- `Icmp4HasError .undefinedCode` is false for types 3, 11, 12, and ruled out for type 8 by `Arrive4Ok`!
            have h8c := (hok_arr.2 hia).2.2.2.2.1
            have hne3 : byteAt (payload4 (wire p.val)) 0 ≠ 3 := fun e => by
              unfold Icmp4HasError icmp4CodeZeroTypes icmpType at hundef; simp [e] at hundef
            have hne11 : byteAt (payload4 (wire p.val)) 0 ≠ 11 := fun e => by
              unfold Icmp4HasError icmp4CodeZeroTypes icmpType at hundef; simp [e] at hundef
            have hne12 : byteAt (payload4 (wire p.val)) 0 ≠ 12 := fun e => by
              unfold Icmp4HasError icmp4CodeZeroTypes icmpType at hundef; simp [e] at hundef
            have hne8 : byteAt (payload4 (wire p.val)) 0 ≠ 8 := fun e => by
              have hc := h8c e; unfold Icmp4HasError icmpType icmpCode at hundef; omega
            refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
            · rintro ⟨_, q0, pr0, heq4, _, _⟩
              rw [errorQuote4_icmp4Message_ne _ hne3 hne11 hne12] at heq4; cases heq4
            · have hmce := icmp4Meaning_cases (payload4 (wire p.val)) (.echo c0 id0 sq0 data0) (by rw [← hdm_pay]; exact he)
              exact absurd hmce.2.2.1 hne8
        | some msg =>
          obtain ⟨hcv, h4_m, hmsg_info⟩ := hm_spec
          have h20w : 20 ≤ (wire p.val).length := hwf.1
          have h20p : 20 ≤ p.val.length := by simpa [wire_length] using h20w
          cases msg with
          | V4EchoRequest req =>
            obtain ⟨h8, ht8, hc0, hmean_echo⟩ := hmsg_info
            cases hcc : cast with
            | Not => exact absurd hcc hcast_ne
            | Broadcast =>
              have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
                rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
                simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                rw [hom, bind_ok]; dsimp only
                rw [hcc]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; cases s; rfl
              refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
              apply hquiet
              intro hia
              refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
              · rintro ⟨_, q0, pr0, heq4, _, _⟩
                rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
              · left
                have hdm_dst : d_m.header.dst = h.destination.bv := by
                  obtain ⟨d', _, hdm', _, _, hdst', _⟩ := meaning4 (wire p.val) hwf hclean.1
                  have : d' = d_m := Option.some.inj (hdm'.symm.trans hdm)
                  rw [← this, hdst']
                  unfold addr4 destination4
                  rw [beNat_slice4]
                  exact BitVec.eq_of_toNat_eq (by
                    simp only [BitVec.toNat_ofNat, show be32 (wire p.val) 16 = v4Dst (wire p.val) from rfl,
                      ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]; rfl)
                rw [hdm_dst]
                obtain ⟨_, hbi, _⟩ := hbc.mp hcc
                rcases hbi with h1 | h2 | ⟨e, he, hp, hd⟩
                · left; unfold v4IsLimitedBroadcast; simpa using h1
                · right; left; unfold v4IsZeroBroadcast; simpa using h2
                · right; right; left
                  show (hostOf c e4 e6).broadcast4 (natBytes 4 h.destination.val) = true
                  rw [broadcast4_hostOf_iff]; exact ⟨e, he, hp, hd⟩
            | Multicast =>
              have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
                rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
                simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                rw [hom, bind_ok]; dsimp only
                rw [hcc]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; cases s; rfl
              refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
              apply hquiet
              intro hia
              refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
              · rintro ⟨_, q0, pr0, heq4, _, _⟩
                rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
              · left
                have hdm_dst : d_m.header.dst = h.destination.bv := by
                  obtain ⟨d', _, hdm', _, _, hdst', _⟩ := meaning4 (wire p.val) hwf hclean.1
                  have : d' = d_m := Option.some.inj (hdm'.symm.trans hdm)
                  rw [← this, hdst']
                  unfold addr4 destination4
                  rw [beNat_slice4]
                  exact BitVec.eq_of_toNat_eq (by
                    simp only [BitVec.toNat_ofNat, show be32 (wire p.val) 16 = v4Dst (wire p.val) from rfl,
                      ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]; rfl)
                rw [hdm_dst]
                obtain ⟨_, hmc_d, _, _⟩ := hmc.mp hcc
                right; right; right; unfold v4IsMulticast
                simp only [UScalar.bv_toNat, hmc_d]; decide
            | Ours =>
              obtain ⟨_, hloc_d, hnl_b⟩ := hours.mp hcc
              -- Evaluate `v4.echo`:
              obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
                step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
              by_cases hs0 : s24 = 0#u32
              · have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
                  rw [harr_eq]; unfold v4.icmp v4.echo
                  rw [hot, bind_ok]; dsimp only
                  simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                  rw [hom, bind_ok]; dsimp only; rw [hcc]
                  simp only [bind_ok, ↓reduceIte, hs24, hs0]; cases s; rfl
                refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
                apply hquiet
                intro hia
                refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
                · rintro ⟨_, q0, pr0, heq4, _, _⟩
                  rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                · right
                  have hsrc_dm : d_m.header.src.toNat = h.source.val := by
                    unfold ipv4Meaning at hdm; dsimp only at hdm
                    split at hdm
                    · split at hdm
                      · cases hdm; simp only [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
                      · cases hdm
                    · cases hdm
                  unfold v4IsThisNetwork; rw [hsrc_dm]
                  have : h.source.val / 2 ^ 24 = 0 := by rw [← hs24v, hs0]; rfl
                  omega
              · -- Real Echo Request to `.Ours` with `h.source / 2^24 ≠ 0`!
                have hsnz : h.source.val / 16777216 ≠ 0 := fun e => hs0 (UScalar.eq_of_val_eq (by rw [hs24v]; change h.source.val / 16777216 = 0; exact e))
                have hia : IcmpAccepted4 (hostOf c e4 e6) (wire p.val) (castOf link) := by
                  refine ⟨hacc, hp1v, fun sp => ⟨hcv, h8, Or.inr (Or.inr (Or.inl ht8))⟩⟩
                have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
                  have h4 : (destination4 (wire p.val)).length = 4 := by simp [destination4, slice]; omega
                  rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
                  have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
                    rw [hdst]; unfold destination4 v4Dst be32
                    simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                    simp [List.getElem?_take, List.getElem?_drop]
                  rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
                have hdst_loc : (hostOf c e4 e6).local4 (destination4 (wire p.val)) = true := by
                  rw [hdst_nb, local4_hostOf_iff]; exact hloc_d
                have hnl_c : castOf link ≠ .broadcast := by cases link <;> simp [castOf] at hnl_b ⊢
                have hecho_ok := (hok_arr.2 hia).2.2.2.2.2.1 ht8 hdst_loc hnl_c (by rw [← hsrc]; exact hsnz)
                have hsrc_u : UScalar.ofNat (v4Src (wire p.val)) (by have := IpLayerWire.beNat_lt (wire p.val) 12 4; unfold v4Src be32; change beNat (wire p.val) 12 4 ≤ 4294967295; omega) = h.source :=
                  UScalar.eq_of_val_eq (by rw [hsrc]; simp)
                have hdst_u : UScalar.ofNat (v4Dst (wire p.val)) (by have := IpLayerWire.beNat_lt (wire p.val) 16 4; unfold v4Dst be32; change beNat (wire p.val) 16 4 ≤ 4294967295; omega) = h.destination :=
                  UScalar.eq_of_val_eq (by rw [hdst]; simp)
                rw [hsrc_u, hdst_u] at hecho_ok
                obtain ⟨hno_sr, hhop_some, hnll_d, hnll_s, hndb_s, hnet_s, hnot_all1_s⟩ := hecho_ok
                -- Step through `v4.echo`'s slice & truncation (`room = 1252`):
                have hhl60 : h.header_len.val ≤ 60 := by
                  rw [hhl]; unfold v4HeaderLen; have : v4Ihl (wire p.val) < 16 := (by unfold v4Ihl; omega); omega
                have hhl_tl := hwf.2.2.2.1
                have htl_le := hwf.2.2.2.2.1
                have htl_pl : v4TotalLength (wire p.val) ≤ p.val.length := by simpa [wire_length] using htl_le
                have hpay_len : (payload4 (wire p.val)).length = v4TotalLength (wire p.val) - v4HeaderLen (wire p.val) := by
                  unfold payload4 slice; simp only [List.length_take, List.length_drop, wire_length]
                  unfold v4HeaderLen at hhl_tl ⊢; omega
                have hhl8_le : h.header_len.val + 8 ≤ h.total_len.val := by omega
                obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ x => x.val = h.header_len.val + 8 ⦄ by
                  step as ⟨x, hx⟩; exact hx)
                obtain ⟨data, hdata, hdata_eq, hdata_len⟩ := ok_of_spec (show
                    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
                      { start := i1, «end» := h.total_len } ⦃ s =>
                      s.val = p.val.slice i1.val h.total_len.val ∧ s.length = h.total_len.val - i1.val ⦄ by
                  step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
                have hdata_w : wire data.val = (payload4 (wire p.val)).drop 8 := by
                  rw [hdata_eq, hi1v, hhl, htl]; unfold payload4 slice v4HeaderLen
                  unfold v4HeaderLen at hhl_tl hhl
                  simp only [List.slice, wire_take, wire_drop, List.drop_drop, List.drop_take]
                  congr 1
                -- Compute `room = 1252#usize` from `s.host.icmp.size.val = 1280` and `s.host.payload_max = (1260, 1240)`:
                have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
                have hslot_eq : core.num.Usize.saturating_sub s.host.icmp.size v4.HEADER = 1260#usize := by
                  apply UScalar.eq_of_val_eq
                  rw [CodecMeaning.usize_sat_sub_val, hsz1280, hhdr4]; rfl
                have hroom_eq : core.num.Usize.saturating_sub 1260#usize 8#usize = 1252#usize := by
                  apply UScalar.eq_of_val_eq
                  rw [CodecMeaning.usize_sat_sub_val]; rfl
                -- Obtain `data1` (truncated to at most 1252 bytes):
                obtain ⟨data1, hdata1_eval, hdata1_le, hdata1_rel⟩ :
                    ∃ data1 : Slice U8,
                      (if Slice.len data > 1252#usize then
                        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data { «end» := 1252#usize }
                       else ok data) = ok data1 ∧
                      data1.length ≤ 1252 ∧
                      (if data.length ≤ 1252 then wire data1.val = wire data.val
                       else wire data1.val <+: wire data.val ∧ data1.length = 1252) := by
                  by_cases hbig : Slice.len data > 1252#usize
                  · have hgt : 1252 < data.length := by
                      have h1 : (1252#usize : Usize).val < (Slice.len data).val := hbig
                      simpa [Slice.len, Slice.length] using h1
                    obtain ⟨d1, hd1, hd1_eq, hd1_len⟩ := ok_of_spec (show
                        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                          { «end» := 1252#usize } ⦃ s => s.val = data.val.slice 0 1252 ∧ s.length = 1252 ⦄ by
                      step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
                    refine ⟨d1, by simp only [hbig, ↓reduceIte, hd1], by omega, ?_⟩
                    simp only [show ¬ data.length ≤ 1252 by omega, ↓reduceIte]
                    refine ⟨?_, hd1_len⟩
                    rw [hd1_eq, List.slice, List.drop_zero, wire_take]
                    exact List.take_prefix 1252 (wire data.val)
                  · have hle : data.length ≤ 1252 := by
                      have h1 : ¬ ((1252#usize : Usize).val < (Slice.len data).val) := hbig
                      change ¬ 1252 < data.length at h1; omega
                    exact ⟨data, by simp only [hbig, ↓reduceIte], hle, by simp only [hle, ↓reduceIte]⟩
                -- Run `v4_send_spec` on `(h.destination, h.source)`, `V4EchoReply req`, `data1`:
                have hsrc_nz : h.source ≠ 0#u32 := fun e => hsnz (by rw [e]; rfl)
                obtain ⟨h', hv4s, _, _, _, _, _, _, hlim', _, hsend_res⟩ :=
                  v4_send_spec mem c e4 e6 s q hinv (by omega) h.destination h.source (.V4EchoReply req) data1
                    (.echoReply 0 req.identifier.bv req.sequence.bv (wire data1.val)) rfl trivial
                    (by omega) ⟨hsrc_nz, hnll_d, hnll_s, hndb_s, hnet_s, hnot_all1_s⟩
                have harr_final : v4.arrive mem s now link p = ok (.Done, { s with host := h' }) := by
                  rw [harr_eq]; unfold v4.icmp v4.echo
                  rw [hot, bind_ok]; dsimp only
                  simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                  rw [hom, bind_ok, hcc]
                  simp only [bind_ok, ↓reduceIte, hs24, hs0, hi1, hdata, lift, hslot_eq]
                  have hpmax_eq : s.host.payload_max = (1260#u32, 1240#u32) := hinv.pmax
                  rw [hpmax_eq]
                  have hcast1260 : (UScalar.cast .Usize 1260#u32 : Usize) = 1260#usize :=
                    UScalar.eq_of_val_eq (by simp)
                  let A := fictionet_core.layer.Arrival
                    (fictionet_interface_datagrams.Up
                      (fictionet_interface_datagrams.Datagram (Slice U8))
                      (fictionet_interface_datagrams.Errored (Slice U8)))
                    fictionet_interface_packets.Taken
                  have hmid : (do
                    let most ← if UScalar.cast UScalarTy.Usize 1260#u32 < 1260#usize then ok (UScalar.cast UScalarTy.Usize 1260#u32) else ok 1260#usize
                    let data1 ← if data.len > core.num.Usize.saturating_sub most 8#usize then
                        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) data
                          { «end» := core.num.Usize.saturating_sub most 8#usize }
                      else ok data
                    v4.send mem s.host (h.destination, h.source) (.V4EchoReply req) data1) = ok h' := by
                    rw [hcast1260, ite_eq_right_iff.mpr (fun h => absurd h (by decide)), bind_ok,
                      hroom_eq, hdata1_eval, bind_ok, hv4s]
                  refine Eq.trans (congrArg (fun (x : Result (A × Host M A4 A6 R4 R6 Sl Re Ms Mb)) =>
                      do let (a, h1) ← x; ok (a, ({ host := h1, reasm := s.reasm } : Ip M A4 A6 R4 R6 Sl Re Ms Mb)))
                    (congrArg (fun (x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb)) =>
                      do let host1 ← x; ok ((.Done : A), host1)) hmid)) ?_
                  rw [bind_ok]; exact bind_ok _ _
                rcases hsend_res with ⟨hfail, hinv'⟩ |
                  ⟨nh, f, out, hnh, hlt_c, hfit_sz, hcar, hwhole_o, hihl_o, htos_o, htot_o, hdf_o, hmf_o,
                   hfo_o, httl_o, hpr_o, hsrc_o, hdst_o, hopts_o, hx_o, hf_nh, hf_len, hf_tos, howed_f, hinv'⟩
                · -- Must be queue full (`hop4Of ≠ none` and `28 + data1.length ≤ 1280 = icmp.size`)!
                  rcases hfail with hnone | hfull | hsmall
                  · simp [hnone] at hhop_some
                  · exact ⟨.Done, { s with host := h' }, harr_final, trivial,
                      Or.inr ⟨rfl, by omega, hinv', congrArg icmp.Limit.last hlim'⟩⟩
                  · omega
                · -- Reply frame `f` queued! Build `Whole.Step.icmp4 ... .none (.reply out) (some f)`!
                  have hspec_eq : spec_c = some (destination4 (wire p.val)) := by
                    obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 hinv.cfgOk h.destination hloc_d
                    have hbf : broadcastTo4 (hostOf c e4 e6) (destination4 (wire p.val)) = false :=
                      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb)
                    have hmf_d : multicast4 (destination4 (wire p.val)) = false :=
                      Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, multicast4_natBytes]; omega)
                    unfold SpecDest at hspec_c
                    simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf_d, Bool.or_self] at hspec_c
                    exact hspec_c
                  have hspec_bv : addr4 (spec_c.getD []) = h.destination.bv := by
                    rw [hspec_eq]; simp only [Option.getD_some]
                    rw [hdst_nb, addr4_natBytes h.destination]
                  have hdm_src : d_m.header.src = h.source.bv := by
                    unfold ipv4Meaning at hdm; dsimp only at hdm
                    split at hdm
                    · split at hdm
                      · cases hdm; exact BitVec.eq_of_toNat_eq (by simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
                      · cases hdm
                    · cases hdm
                  have hvs := haddr.2.1
                  have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
                    have h4 : (source4 (wire p.val)).length = 4 := by simp [source4, slice]; omega
                    rw [← natBytes_addr4 _ h4]; congr 1; simp only [addr4, BitVec.toNat_ofNat]
                    have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
                      rw [hsrc]; unfold source4 v4Src be32
                      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
                      simp [List.getElem?_take, List.getElem?_drop]
                    rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
                  rw [hsrc_nb, validSource4_hostOf_iff] at hvs
                  have hrep : EchoReplyFor (addr4 (spec_c.getD []))
                      (some (min (hostOf c e4 e6).mtu4 (q.paths.sendLimit (hostOf c e4 e6) (key4Datagram out)))) d_m out := by
                    rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
                    simp only [hostOf, hinv.cfgOk.1, min_self]
                    refine ⟨⟨f.bytes, hcar.1⟩, hwhole_o, by rw [httl_o]; exact hinv.cfgOk.2.1,
                      by unfold v4IsThisNetwork; rw [hdm_src]; change ¬ h.source.val / 2 ^ 24 = 0; omega,
                      by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega,
                      by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127; omega,
                      by unfold v4IsLimitedBroadcast; rw [hdst_o]; change ¬ h.source.val = 4294967295; omega,
                      by unfold v4IsMulticast; rw [hdst_o]; simp only [UScalar.bv_toNat]; omega,
                      by unfold v4IsClassE; rw [hdst_o]; simp only [UScalar.bv_toNat]; omega,
                      0, req.identifier.bv, req.sequence.bv, (payload4 (wire p.val)).drop 8, wire data1.val,
                      by rw [hdm_pay]; exact hmean_echo,
                      by rw [hsrc_o, hspec_bv], hpr_o, hx_o, ?_, ?_⟩
                    · -- Truncation condition against `n = 1280`:
                      have hdl_eq : ((payload4 (wire p.val)).drop 8).length = data.length := by
                        rw [← hdata_w, wire_length]
                      rw [hihl_o, hdl_eq]
                      by_cases hle : data.length ≤ 1252
                      · simp only [show 5 * 4 + 8 + data.length ≤ 1280 by omega, ↓reduceIte]
                        simp only [hle, ↓reduceIte] at hdata1_rel
                        rw [hdata1_rel, hdata_w]
                      · simp only [show ¬ 5 * 4 + 8 + data.length ≤ 1280 by omega, ↓reduceIte]
                        simp only [hle, ↓reduceIte] at hdata1_rel
                        exact ⟨by rw [← hdata_w]; exact hdata1_rel.1, by rw [htot_o, hdata1_rel.2]⟩
                    · -- `ReturnRouteRule d_m out` (no source route in `d_m.header.options`):
                      unfold ReturnRouteRule
                      have hnsr : d_m.header.options.find? Ipv4Option.isSourceRoute = none := by
                        rw [List.find?_eq_none]
                        intro o ho
                        have hno := hno_sr d_m hdm o ho
                        cases o <;> simp [Ipv4Option.isSourceRoute] at hno ⊢
                      rw [hnsr]
                      exact hdst_o.trans hdm_src.symm
                  have hri_none : RecvIcmp4 (hostOf c e4 e6) (wire p.val) (castOf link) .none := by
                    rintro ⟨_, q0, pr0, heq4, _, _⟩
                    rw [errorQuote4_icmp4Message_ne _ (by omega) (by omega) (by omega)] at heq4; cases heq4
                  obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 hinv.cfgOk h.destination hloc_d
                  have hmay_send_echo : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6)) false true false out := by
                    refine ⟨by rw [httl_o]; have := hinv.cfgOk.2.1; omega,
                      Or.inl ⟨by rw [hsrc_o]; show (hostOf c e4 e6).local4 (natBytes 4 h.destination.val) = true
                                 rw [local4_hostOf_iff]; exact hloc_d,
                        by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
                        by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
                        by rw [hsrc_o]; show ¬ (hostOf c e4 e6).broadcast4 (natBytes 4 h.destination.val) = true
                           rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
                        by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
                      by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega,
                      fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
                        by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127
                           intro h1; exact hvs (Or.inr (Or.inl h1))⟩,
                      fun h => by cases h⟩
                  have hndir_echo : ¬ (hostAddresses (hostOf c e4 e6)).directedBroadcast out.header.dst := by
                    rw [hdst_o]; show ¬ (hostOf c e4 e6).broadcast4 (natBytes 4 h.source.val) = true
                    rw [broadcast4_hostOf_iff]; intro h1; exact hvs (Or.inr (Or.inr h1))
                  have hans : Answer4 (hostOf c e4 e6) ipChoices t q.paths (wire p.val) (castOf link) (.reply out) [f] q.paths :=
                    ⟨fun _ => ⟨d_m, .echo 0 req.identifier.bv req.sequence.bv ((payload4 (wire p.val)).drop 8),
                      spec_c, hdm, by rw [hdm_pay]; exact hmean_echo, hspec_c, false, none, none, 0, 0,
                      ⟨fun _ => hown_c hne4, hdst_c, by rw [hdm_pay]; exact hmean_echo,
                        Or.inl ⟨out, rfl, hmay_send_echo, hndir_echo, hrep⟩⟩,
                      Or.inl ⟨f, rfl, hcar, by
                        rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
                        simp only [hostOf, hinv.cfgOk.1, min_self]
                        exact howed_f.1⟩,
                      (fun h => by cases h), rfl⟩, fun h => absurd hia h⟩
                  refine ⟨.Done, { s with host := h' }, harr_final, trivial, Or.inl ?_⟩
                  refine ⟨.icmp4 t (wire p.val) (castOf link) .none (.reply out) [f],
                    q.owe q.paths (some f), ⟨hp1v, hacc, hri_none, q.paths, hans, rfl⟩,
                    rfl, rfl, rfl, rfl, Or.inr rfl, hinv', congrArg icmp.Limit.last hlim', rfl, rfl⟩
          | V4DestinationUnreachable cd mtu | V4TimeExceeded cd | V4ParameterProblem cd ptr =>
            -- All 3 ICMPv4 error kinds go through `v4.quoted`!
            have h8 : 8 ≤ (payload4 (wire p.val)).length := hmsg_info.1
            obtain ⟨ou, hou, hq_out⟩ := ok_of_spec
              (quoted_spec mem c e4 e6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq h
                { cast := cast, link := link, fragments := false } p (wire p.val) rfl hwf rfl
                hhl htl httl hsrc hdst h8 hcast_ne haddr hours hbc)
            -- Evaluate `v4.arrive` on the error branch:
            cases ou with
            | none =>
              have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
                rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
                simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                rw [hom, bind_ok]; dsimp only
                simp only [v4.error_kind, bind_ok, ↓reduceIte, hou]; cases s; rfl
              refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
              apply hquiet
              intro hia
              have hq_none : quotedProtocol ((payload4 (wire p.val)).drop 8) = none := by
                rcases hq_out with hn | hlt
                · exact hn
                · cases hqp : quotedProtocol ((payload4 (wire p.val)).drop 8) with
                  | none => rfl
                  | some pr =>
                    have htype : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                        byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
                      first
                      | exact Or.inl hmsg_info.2.1
                      | exact Or.inr (Or.inl hmsg_info.2.1)
                      | exact Or.inr (Or.inr hmsg_info.2.1)
                    have hfit := ((hok_arr.2 hia).2.2.2.1 htype pr hqp).1
                    omega
              refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
              · rintro ⟨_, q0, pr0, heq4, hqp0, _⟩
                have hqeq : q0 = (payload4 (wire p.val)).drop 8 := by
                  have h1 : errorQuote4 (icmp4Message (payload4 (wire p.val))) = some ((payload4 (wire p.val)).drop 8) :=
                    hmsg_info.2.2.2.1
                  rw [h1] at heq4; injection heq4 with hq; exact hq.symm
                rw [hqeq, hq_none] at hqp0; cases hqp0
              · have hmce := icmp4Meaning_cases (payload4 (wire p.val)) (.echo c0 id0 sq0 data0) (by rw [← hdm_pay]; exact he)
                have := hmce.2.2.1; have := hmsg_info.2.1; omega
            | some up =>
              obtain ⟨pr, spec_e, te, hqp, hsp_e, hup_eq, hrup⟩ := hq_out
              have hv_res : v4.arrive mem s now link p = ok (.Up up, s) := by
                rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
                simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
                rw [hom, bind_ok]; dsimp only
                simp only [v4.error_kind, bind_ok, ↓reduceIte, hou]; cases s; rfl
              have htype : byteAt (payload4 (wire p.val)) 0 = 3 ∨
                  byteAt (payload4 (wire p.val)) 0 = 11 ∨ byteAt (payload4 (wire p.val)) 0 = 12 := by
                first
                | exact Or.inl hmsg_info.2.1
                | exact Or.inr (Or.inl hmsg_info.2.1)
                | exact Or.inr (Or.inr hmsg_info.2.1)
              have hia : IcmpAccepted4 (hostOf c e4 e6) (wire p.val) (castOf link) := by
                refine ⟨hacc, hp1v, fun sp => ⟨hcv, h8, Or.inl ⟨?_, ?_⟩⟩⟩
                · change icmpError4 (byteAt (payload4 (wire p.val)) 0) = true
                  rcases htype with e | e | e <;> simp [icmpError4, e]
                · change byteAt (payload4 (wire p.val)) 0 ≠ 4; omega
              have hpr_ne1 : pr ≠ 1 := ((hok_arr.2 hia).2.2.2.1 htype pr hqp).2
              have hri_err : RecvIcmp4 (hostOf c e4 e6) (wire p.val) (castOf link)
                  (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) :=
                ⟨hia, by simp [hostOf, hpr_ne1], (payload4 (wire p.val)).drop 8, hmsg_info.2.2.2.1, hqp,
                  spec_e, hsp_e, rfl⟩
              -- `Answer4` with `.toTransport pr x` (and `TooBigReceived4` has `st' = st` since `discover4 = false`):
              have hans : ∃ act, Answer4 (hostOf c e4 e6) ipChoices t q.paths (wire p.val) (castOf link) act [] q.paths := by
                first
                | (obtain ⟨_, ht3, _, _, mtu', hmn⟩ := hmsg_info
                   have _ : byteAt (payload4 (wire p.val)) 0 = 3 := ht3
                   refine ⟨.toTransport pr (.destinationUnreachable cd.bv mtu' ((payload4 (wire p.val)).drop 8)),
                     fun _ => ⟨d_m, _, spec_c, hdm, by rw [hdm_pay]; exact hmn, hspec_c, false, none, none, 0, 0,
                       ⟨fun _ => hown_c hne4, hdst_c, by rw [hdm_pay]; exact hmn, by simp [hqp]⟩, rfl, ?_⟩,
                     fun h => absurd hia h⟩
                   split_ifs
                   · unfold TooBigReceived4; simp [hostOf]
                   · rfl)
                | (obtain ⟨_, ht11, _, _, hmn⟩ := hmsg_info
                   have _ : byteAt (payload4 (wire p.val)) 0 = 11 := ht11
                   refine ⟨.toTransport pr (.timeExceeded cd.bv ((payload4 (wire p.val)).drop 8)),
                     fun _ => ⟨d_m, _, spec_c, hdm, by rw [hdm_pay]; exact hmn, hspec_c, false, none, none, 0, 0,
                       ⟨fun _ => hown_c hne4, hdst_c, by rw [hdm_pay]; exact hmn, by simp [hqp]⟩, rfl, rfl⟩,
                     fun h => absurd hia h⟩)
                | (obtain ⟨_, ht12, _, _, hmn⟩ := hmsg_info
                   have _ : byteAt (payload4 (wire p.val)) 0 = 12 := ht12
                   refine ⟨.toTransport pr (.parameterProblem cd.bv ptr.bv ((payload4 (wire p.val)).drop 8)),
                     fun _ => ⟨d_m, _, spec_c, hdm, by rw [hdm_pay]; exact hmn, hspec_c, false, none, none, 0, 0,
                       ⟨fun _ => hown_c hne4, hdst_c, by rw [hdm_pay]; exact hmn, by simp [hqp]⟩, rfl, rfl⟩,
                     fun h => absurd hia h⟩)
              obtain ⟨act, hans⟩ := hans
              refine ⟨.Up up, s, hv_res, trivial, Or.inl ?_⟩
              refine ⟨.icmp4 t (wire p.val) (castOf link) (.error pr (error4 (wire p.val) spec_e ((payload4 (wire p.val)).drop 8))) act [],
                q, ⟨hp1v, hacc, hri_err, q.paths, hans, by cases q; simp⟩,
                rfl, rfl, ⟨_, rfl, hrup⟩, rfl, Or.inr rfl, hinv, rfl, rfl, rfl⟩
          | V4EchoReply _ | V4SourceQuench | V4Redirect _ _ | V4TimestampRequest _
          | V4TimestampReply _ | V4InformationRequest _ | V4InformationReply _ | V4Unknown _ _ =>
            have hv_res : v4.arrive mem s now link p = ok (.Done, s) := by
              rw [harr_eq]; unfold v4.icmp; rw [hot, bind_ok]; dsimp only
              simp only [hr4z, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
              rw [hom, bind_ok]; dsimp only
              simp only [v4.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]; cases s; rfl
            refine ⟨.Done, s, hv_res, trivial, Or.inl ?_⟩
            apply hquiet
            intro hia
            refine ⟨?_, fun c0 id0 sq0 data0 he => ?_⟩
            · rintro ⟨_, q0, pr0, heq4, _, _⟩
              have hne_q : errorQuote4 (icmp4Message (payload4 (wire p.val))) = none := by
                first | exact hmsg_info.2 | exact hmsg_info.2.2.2.2.2.2.2.2.2.2.2.2
              rw [hne_q] at heq4; cases heq4
            · have hmce := icmp4Meaning_cases (payload4 (wire p.val)) (.echo c0 id0 sq0 data0) (by rw [← hdm_pay]; exact he)
              have ht8 := hmce.2.2.1
              have hne8 : byteAt (payload4 (wire p.val)) 0 ≠ 8 := by
                have := hmsg_info.1; omega
              exact absurd ht8 hne8
          | V6DestinationUnreachable _ | V6PacketTooBig _ | V6TimeExceeded _
          | V6ParameterProblem _ _ | V6EchoRequest _ | V6EchoReply _ | V6Unknown _ _ =>
            exact False.elim hmsg_info
      · -- Non-ICMPv4 transport delivery (`v4.datagram`)!
        have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
        obtain ⟨pkt, hpkt_op, hpkt_eq, _⟩ := ok_of_spec (show
            core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
              { «end» := h.total_len } ⦃ s => s.val = p.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
          step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
        have hpkt_w : wire pkt.val = datagram4 (wire p.val) := by
          rw [hpkt_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
        obtain ⟨dg, hdg, spec_d, ifaces, hsp_d, hif_d, hrdg⟩ :=
          datagram_spec mem c e4 e6 hinv.cfgOk hdir_nm s.host s4 hs4 hs4le hs4eq h cast link pkt
            (wire p.val) hwf hwh hp1v hpkt_w hhl htl hsrc hdst hcast_ne haddr hours hbc
        have hv_res : v4.arrive mem s now link p =
            ok (.Up (.Upward (.Transport h.protocol dg)), s) := by
          unfold v4.arrive v4.deliver
          rw [hot, bind_ok]; dsimp only; rw [hcast, bind_ok]
          cases hcc : cast with
          | Not => exact absurd hcc hcast_ne
          | Ours | Broadcast | Multicast =>
            rw [hcc] at hdg
            simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hnf, hicmp_n, hp1, hpkt_op, hdg]
            cases s; rfl
        refine ⟨.Up (.Upward (.Transport h.protocol dg)), s, hv_res, trivial, Or.inl ?_⟩
        refine ⟨.recv4 (wire p.val) (castOf link) (.transport (v4Protocol (wire p.val))
            (received4 (hostOf c e4 e6) (wire p.val) (castOf link) spec_d ifaces)), q,
          ⟨⟨hacc, rfl, hp1v, by simp [hostOf, hp1v], spec_d, ifaces, hsp_d, hif_d, rfl⟩,
            fun h => hp1v h.1, fun h => h.1 hinv.noIpsec, rfl⟩,
          rfl, rfl, ⟨_, rfl, hpr, hrdg⟩, rfl, Or.inl rfl, hinv, rfl, rfl, rfl⟩

/-! ## `v4.refused` refinement -/

private theorem datagram4_header_eq (w : List UInt8) (hw : WellFormed4 w) :
    (datagram4 w).length = v4TotalLength w ∧
    WellFormed4 (datagram4 w) ∧
    (Clean4 w → Clean4 (datagram4 w)) ∧
    v4HeaderLen (datagram4 w) = v4HeaderLen w ∧
    v4TotalLength (datagram4 w) = v4TotalLength w ∧
    v4Protocol (datagram4 w) = v4Protocol w ∧
    v4FragmentOffset (datagram4 w) = v4FragmentOffset w ∧
    v4Src (datagram4 w) = v4Src w ∧
    v4Dst (datagram4 w) = v4Dst w ∧
    source4 (datagram4 w) = source4 w ∧
    destination4 (datagram4 w) = destination4 w := by
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  have h20 : 20 ≤ v4TotalLength w := by have := hw.2.2.1; unfold v4HeaderLen at hhl_le; omega
  have hlen_d : (datagram4 w).length = v4TotalLength w := by unfold datagram4; simp [htl_le]
  have hba : ∀ i < 20, byteAt (datagram4 w) i = byteAt w i := fun i hi => by
    unfold datagram4 byteAt; simp [List.getElem?_take, show i < v4TotalLength w by omega]
  have hihl : v4Ihl (datagram4 w) = v4Ihl w := by unfold v4Ihl; rw [hba 0 (by omega)]
  have hhl : v4HeaderLen (datagram4 w) = v4HeaderLen w := by unfold v4HeaderLen; rw [hihl]
  have htl : v4TotalLength (datagram4 w) = v4TotalLength w := by
    unfold v4TotalLength be16 beNat
    simp [List.range_succ, hba 2 (by omega), hba 3 (by omega)]
  have hpr : v4Protocol (datagram4 w) = v4Protocol w := by unfold v4Protocol; rw [hba 9 (by omega)]
  have hfo : v4FragmentOffset (datagram4 w) = v4FragmentOffset w := by
    unfold v4FragmentOffset be16 beNat
    simp [List.range_succ, hba 6 (by omega), hba 7 (by omega)]
  have hsrc : v4Src (datagram4 w) = v4Src w := by
    unfold v4Src be32 beNat
    simp [List.range_succ, hba 12 (by omega), hba 13 (by omega), hba 14 (by omega), hba 15 (by omega)]
  have hdst : v4Dst (datagram4 w) = v4Dst w := by
    unfold v4Dst be32 beNat
    simp [List.range_succ, hba 16 (by omega), hba 17 (by omega), hba 18 (by omega), hba 19 (by omega)]
  have hhdr : header4 (datagram4 w) = header4 w := by
    unfold header4; rw [hihl]; unfold datagram4; unfold v4HeaderLen at hhl_le
    rw [List.take_take, Nat.min_eq_left hhl_le]
  have hsrc4 : source4 (datagram4 w) = source4 w := by
    unfold source4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hdst4 : destination4 (datagram4 w) = destination4 w := by
    unfold destination4 datagram4 slice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hwf_d : WellFormed4 (datagram4 w) :=
    ⟨by rw [hlen_d]; exact h20, by rw [hba 0 (by omega)]; exact hw.2.1,
     by rw [hihl]; exact hw.2.2.1, by rw [hihl, htl]; exact hw.2.2.2.1,
     by rw [htl, hlen_d], by rw [hhdr]; exact hw.2.2.2.2.2⟩
  have hcl_d : Clean4 w → Clean4 (datagram4 w) := by
    intro hc; unfold Clean4 optionsFault4 routeOpen4 at hc ⊢; rw [hhdr]; exact hc
  exact ⟨hlen_d, hwf_d, hcl_d, hhl, htl, hpr, hfo, hsrc, hdst, hsrc4, hdst4⟩

private def mayReport4Bool (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u : U32) : Bool :=
  (match a with | .Ours => true | _ => false) &&
  (match l with | .Broadcast => false | _ => true) &&
  (u != 0#u32)

private theorem mayReport4Bool_elim (a : v4.Cast4) (l : fictionet_interface_packets.LinkCast) (u : U32)
    (h : mayReport4Bool a l u = true) : a = .Ours ∧ l ≠ .Broadcast ∧ u ≠ 0#u32 := by
  unfold mayReport4Bool at h
  cases a <;> cases l <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, bne_iff_ne] at h
  all_goals first | cases h | exact ⟨rfl, (fun e => by cases e), h⟩

/-- IPv4 transport refusal refinement (`v4.refused`): refines `Whole.Step.handBack4`
(`HandBack4` with `Icmp4ErrorResponse`), preserving `IpInv` and `LimitInv`. -/
theorem v4_refused_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 s q)
    (hsz2 : 2 ≤ s.host.icmp.size.val)
    (now : U64) (t : Nat) (cast : fictionet_interface_packets.LinkCast)
    (p : Slice U8) (why : Refused)
    (hok_ref : Refused4Ok c e4 e6 (wire p.val)) :
    ∃ h' owe, v4.refused mem s.host now cast p why = ok h' ∧
      Whole.Step (hostOf c e4 e6) ipChoices q
        (.handBack4 t (wire p.val) (castOf cast)
          (match why with | .Protocol => .noTransport | .Port => .noPort) owe)
        { q with owed := q.owed ++ owe } ∧
      IpInv mem c e4 e6 { s with host := h' } { q with owed := q.owed ++ owe } ∧
      h'.limit.last.val ≤ max s.host.limit.last.val now.val := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  have hlen : (wire p.val).length = p.length := by simp [Slice.length]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  let hb : Whole.HandBack := match why with | .Protocol => .noTransport | .Port => .noPort
  have hnone : ∀ (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb),
      v4.refused mem s.host now cast p why = ok h' →
      IpInv mem c e4 e6 { s with host := h' } q →
      h'.limit.last.val ≤ max s.host.limit.last.val now.val →
      ∃ h'' owe, v4.refused mem s.host now cast p why = ok h'' ∧
        Whole.Step (hostOf c e4 e6) ipChoices q (.handBack4 t (wire p.val) (castOf cast) hb owe)
          { q with owed := q.owed ++ owe } ∧
        IpInv mem c e4 e6 { s with host := h'' } { q with owed := q.owed ++ owe } ∧
        h''.limit.last.val ≤ max s.host.limit.last.val now.val := by
    intro h' heq hinv' hlim'
    refine ⟨h', [], heq, ⟨Or.inl rfl, rfl⟩, ?_, hlim'⟩
    have : { q with owed := q.owed ++ [] } = q := by cases q; simp
    rw [this]; exact hinv'
  obtain ⟨ot, hot, htaken⟩ := ok_of_spec (taken_spec p)
  cases ot with
  | none =>
    exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]) hinv (Nat.le_max_left _ _)
  | some h =>
    obtain ⟨hwf, hclean, _, _, hhl, htl, _, _, _, _, hfo, _, hpr, hsrc, hdst⟩ := htaken
    by_cases hp1 : h.protocol = 1#u8
    · exact hnone s.host (by unfold v4.refused; rw [hot, bind_ok]; simp [hicmp_n, hp1])
        hinv (Nat.le_max_left _ _)
    have hp1v : v4Protocol (wire p.val) ≠ 1 := fun e => hp1 (UScalar.eq_of_val_eq (by rw [hpr, e]; rfl))
    obtain ⟨dslice, hdslice, hdslice_eq, hdslice_len⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl =>
          sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl⟩
      exact ⟨hsl, by simp [Slice.length, hsl, List.slice, show h.total_len.val ≤ p.val.length from by
        have := hwf.2.2.2.2.1; rw [hlen] at this; rw [htl]; simpa [Slice.length] using this]⟩)
    have hdslice_w : wire dslice.val = datagram4 (wire p.val) := by
      rw [hdslice_eq, htl]; unfold datagram4; simp [List.slice, wire_take]
    let codeU : U8 := match why with | .Protocol => 2#u8 | .Port => 3#u8
    have href_step : v4.refused mem s.host now cast p why =
        v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) := by
      unfold v4.refused
      rw [hot, bind_ok]; dsimp only
      simp only [hicmp_n, hp1, ↓reduceIte, bind_ok, hdslice]
      cases why <;> simp [codeU, bind_ok]
    obtain ⟨ac, hac, hac_eq⟩ := ok_of_spec
      (addressed4_spec mem c e4 e6 hinv.cfgOk s.host s4 hs4 hs4le hs4eq (by rw [hinv.cfgEq]; exact hinv.defaults.1) h.source h.destination cast)
    have haddr_iff := addressed4_iff_spec c e4 e6 hinv.cfgOk (wire p.val) hwf.1 h.source h.destination hsrc hdst cast
    rw [← hac_eq] at haddr_iff
    obtain ⟨hne_not, hours, _, _⟩ := haddr_iff
    -- Evaluate `v4.may_report4 h.source ac cast`:
    obtain ⟨s24, hs24, hs24v⟩ := ok_of_spec (show h.source >>> 24#i32 ⦃ r => r.val = h.source.val / 2 ^ 24 ⦄ by
      step as ⟨r, hr, _⟩; rw [hr, Nat.shiftRight_eq_div_pow])
    have hmay_eval : v4.may_report4 h.source ac cast = ok (mayReport4Bool ac cast s24) := by
      unfold v4.may_report4 mayReport4Bool
      cases ac <;> cases cast <;> simp [hs24, bind_ok]
    by_cases hmay : mayReport4Bool ac cast s24 = false
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay]; rfl)
        hinv (Nat.le_max_left _ _)
    have hmay_t : mayReport4Bool ac cast s24 = true := Bool.eq_true_of_not_eq_false hmay
    obtain ⟨hac_ours, hcast_nb, hs24_nz⟩ := mayReport4Bool_elim ac cast s24 hmay_t
    have hsnz : h.source.val / 16777216 ≠ 0 := fun e => hs24_nz (UScalar.eq_of_val_eq (by rw [hs24v]; change h.source.val / 16777216 = 0; exact e))
    have hsrc_nz : h.source ≠ 0#u32 := fun e => hsnz (by rw [e]; rfl)
    obtain ⟨haddr, hloc_d, _⟩ := hours.mp hac_ours
    by_cases hfo_nz : h.fragment_offset != 0#u16
    · exact hnone s.host (by rw [href_step]; unfold v4.report; rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]; simp only [bind_ok, ↓reduceIte, hfo_nz])
        hinv (Nat.le_max_left _ _)
    have hfo0 : h.fragment_offset = 0#u16 := UScalar.eq_of_val_eq (by simpa using hfo_nz)
    have hfo_w : v4FragmentOffset (wire p.val) = 0 := by rw [← hfo, hfo0]; rfl
    have hhl_le_dl : h.header_len.val ≤ dslice.length := by rw [hdslice_len, hhl, htl]; exact hwf.2.2.2.1
    obtain ⟨spay, hspay, _, _⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) dslice
          { start := h.header_len } ⦃ sl =>
          sl.val = dslice.val.drop h.header_len.val ∧
          sl.length = dslice.length - h.header_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
    obtain ⟨bq, hbq⟩ : ∃ bq, v4.is_query spay = ok bq := by
      obtain ⟨r, hr, _⟩ := ok_of_spec (IcmpHeaderRfc.icmp4_header_decode spay)
      unfold v4.is_query; rw [hr, bind_ok]
      cases r with
      | Err _ => exact ⟨_, rfl⟩
      | Ok hd => dsimp only; cases hd.message <;> exact ⟨_, rfl⟩
    -- Run `icmp.Limit.take`:
    obtain ⟨allowed, lim', hlim_ok, hlast_eq, hlim_inv, _⟩ :=
      limit_take_spec s.host.limit q.errors6 now hinv.limit
    let host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb := { s.host with limit := lim' }
    have hinv1 : IpInv mem c e4 e6 { s with host := host1 } q :=
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        last4 := hinv.last4, last6 := hinv.last6, noReasm := hinv.noReasm, owed := hinv.owed,
        icmpSize := hinv.icmpSize, owedOk := hinv.owedOk, limit := hlim_inv,
        paths := hinv.paths, sent4Unique := hinv.sent4Unique, noIpsec := hinv.noIpsec, defaults := hinv.defaults }
    have hrep_lim : v4.report mem s.host now cast h dslice (.V4DestinationUnreachable codeU .Unused) =
        if allowed then do
          let i1 ← h.header_len + 8#usize
          let quoted ← if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1
          let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice { «end» := quoted }
          v4.send mem host1 (h.destination, h.source) (.V4DestinationUnreachable codeU .Unused) s1
        else ok host1 := by
      unfold v4.report
      rw [hac, bind_ok, hmay_eval, bind_ok, hmay_t]
      simp only [bind_ok, ↓reduceIte, hfo_nz, hspay, hbq, hicmp_n, hp1, Bool.false_and, hlim_ok]
      rfl
    cases allowed with
    | false =>
      exact hnone host1 (by rw [href_step, hrep_lim]; rfl) hinv1 (by rw [hlast_eq])
    | true =>
      have hhl60 : h.header_len.val ≤ 60 := by
        rw [hhl]; unfold v4HeaderLen
        have : v4Ihl (wire p.val) < 16 := by unfold v4Ihl; omega
        omega
      have hhl8_le : h.header_len.val + 8 ≤ (68#usize : Usize).val := by
        change h.header_len.val + 8 ≤ 68; omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (show h.header_len + 8#usize ⦃ x => x.val = h.header_len.val + 8 ⦄ by
        step as ⟨x, hx⟩; exact hx)
      let qlen : Usize := if Slice.len dslice < i1 then Slice.len dslice else i1
      have hqlen_eq : (if Slice.len dslice < i1 then ok (Slice.len dslice) else ok i1) = ok qlen := by
        dsimp only [qlen]; split_ifs <;> rfl
      have hqlen_val : qlen.val = min dslice.length (h.header_len.val + 8) := by
        dsimp only [qlen]; split_ifs with hlt
        · have h1 : dslice.length < i1.val := hlt
          have h2 : (Slice.len dslice).val = dslice.length := rfl
          rw [hi1v] at h1; rw [h2]; omega
        · have h1 : ¬ dslice.length < i1.val := hlt
          rw [hi1v] at h1 ⊢; omega
      have hqlen_le : qlen.val ≤ dslice.length := by rw [hqlen_val]; exact Nat.min_le_left _ _
      obtain ⟨s1, hs1, hs1_eq, hs1_len⟩ := ok_of_spec (show
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) dslice
            { «end» := qlen } ⦃ sl =>
            sl.val = dslice.val.slice 0 qlen.val ∧ sl.length = qlen.val ⦄ by
        step as ⟨sl, hsl, hsll⟩; exact ⟨hsl, hsll⟩)
      have hs1_le68 : s1.length ≤ 68 := by rw [hs1_len, hqlen_val]; omega
      -- Extract `Refused4Ok` facts:
      have h20w : 20 ≤ (wire p.val).length := hwf.1
      have hdst_nb : destination4 (wire p.val) = natBytes 4 h.destination.val := by
        have h4 : (destination4 (wire p.val)).length = 4 := by
          unfold destination4 slice; simp only [List.length_take, List.length_drop]; omega
        rw [← natBytes_addr4 (destination4 (wire p.val)) h4]
        apply congrArg (natBytes 4)
        simp only [addr4, BitVec.toNat_ofNat]
        have hbe : beNat (destination4 (wire p.val)) 0 4 = h.destination.val := by
          rw [hdst]; unfold destination4 v4Dst be32
          simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [List.getElem?_take, List.getElem?_drop]
        rw [hbe, Nat.mod_eq_of_lt (u32_lt h.destination)]
      have hsrc_nb : source4 (wire p.val) = natBytes 4 h.source.val := by
        have h4 : (source4 (wire p.val)).length = 4 := by
          unfold source4 slice; simp only [List.length_take, List.length_drop]; omega
        rw [← natBytes_addr4 (source4 (wire p.val)) h4]
        apply congrArg (natBytes 4)
        simp only [addr4, BitVec.toNat_ofNat]
        have hbe : beNat (source4 (wire p.val)) 0 4 = h.source.val := by
          rw [hsrc]; unfold source4 v4Src be32
          simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp [List.getElem?_take, List.getElem?_drop]
        rw [hbe, Nat.mod_eq_of_lt (u32_lt h.source)]
      have hdst_loc : (hostOf c e4 e6).local4 (destination4 (wire p.val)) = true := by
        rw [hdst_nb, local4_hostOf_iff]; exact hloc_d
      have href_fh := hok_ref hwf hclean hp1v hdst_loc (by rw [← hsrc]; exact hsnz)
      have hsrc_u : UScalar.ofNat (v4Src (wire p.val)) (by have := IpLayerWire.beNat_lt (wire p.val) 12 4; unfold v4Src be32; change beNat (wire p.val) 12 4 ≤ 4294967295; omega) = h.source :=
        UScalar.eq_of_val_eq (by rw [hsrc]; simp)
      have hdst_u : UScalar.ofNat (v4Dst (wire p.val)) (by have := IpLayerWire.beNat_lt (wire p.val) 16 4; unfold v4Dst be32; change beNat (wire p.val) 16 4 ≤ 4294967295; omega) = h.destination :=
        UScalar.eq_of_val_eq (by rw [hdst]; simp)
      rw [hsrc_u, hdst_u] at href_fh
      obtain ⟨hnll_d, hnll_s, hndb_s, hnet_s, hnot_all1_s⟩ := href_fh
      have hs1_qok : (wire s1.val).length ≥ 20 ∧ v4Version (wire s1.val) = 4 ∧
          v4Ihl (wire s1.val) ≥ 5 ∧ (wire s1.val).length ≥ v4HeaderLen (wire s1.val) := by
        have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
          rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
        have hhl_le_q : v4HeaderLen (wire p.val) ≤ qlen.val := by
          have := hwf.2.2.2.1; rw [hqlen_val, hdslice_len, hhl, htl]; omega
        have hlen_s1 : (wire s1.val).length = qlen.val := by rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len]
        have h20_q : 20 ≤ qlen.val := by have := hwf.2.2.1; unfold v4HeaderLen at hhl_le_q; omega
        have hb0 : byteAt (wire s1.val) 0 = byteAt (wire p.val) 0 := by
          rw [hs1_take]; unfold datagram4 byteAt
          have htl_pos : 0 < v4TotalLength (wire p.val) := by have := hwf.2.2.1; have := hwf.2.2.2.1; unfold v4HeaderLen at *; omega
          simp [List.getElem?_take, show 0 < qlen.val by omega, htl_pos]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · unfold v4Version; rw [hb0]; exact hwf.2.1
        · unfold v4Ihl; rw [hb0]; exact hwf.2.2.1
        · unfold v4HeaderLen v4Ihl; rw [hb0, hlen_s1]; exact hhl_le_q
      obtain ⟨h', hv4s, _, _, _, _, _, _, hlim', _, hsend_res⟩ :=
        v4_send_spec mem c e4 e6 { s with host := host1 } q hinv1 hsz2 h.destination h.source
          (.V4DestinationUnreachable codeU .Unused) s1
          (.destinationUnreachable codeU.bv none (wire s1.val))
          ⟨by cases why <;> [exact Or.inl rfl; exact Or.inr rfl], rfl⟩ hs1_qok (by omega)
          ⟨hsrc_nz, hnll_d, hnll_s, hndb_s, hnet_s, hnot_all1_s⟩
      have href_final : v4.refused mem s.host now cast p why = ok h' := by
        rw [href_step, hrep_lim]
        simp only [↓reduceIte, hi1, bind_ok, hqlen_eq, hs1, hv4s]
      have hlim_le : h'.limit.last.val ≤ max s.host.limit.last.val now.val := by
        rw [hlim', show host1.limit = lim' from rfl, hlast_eq]
      rcases hsend_res with ⟨_, hinv'⟩ |
        ⟨nh, f, out, _, _, _, hcar, hwhole_o, _, _, _, _, _, _, httl_o, hpr_o, hsrc_o, hdst_o, _, hx_o,
         _, _, _, howed_f, hinv'⟩
      · exact hnone h' href_final hinv' hlim_le
      · -- Frame `f` queued! Prove `HandBack4` (`Icmp4ErrorResponse`)!
        obtain ⟨hd_len, hwf_d, hcl_d, hhl_d, htl_d, hpr_d, hfo_d, hsrc_d, hdst_d, hsrc4_d, hdst4_d⟩ :=
          datagram4_header_eq (wire p.val) hwf
        have htrust_d : V4HeaderTrusted (datagram4 (wire p.val)) :=
          ⟨hwf_d.1, hwf_d.2.1, hwf_d.2.2.1, by have := hwf_d.2.2.2.1; have := hwf_d.2.2.2.2.1; unfold v4HeaderLen; omega,
           hwf_d.2.2.2.2.2⟩
        have haddr_d : Addressed4 (hostOf c e4 e6) (datagram4 (wire p.val)) (castOf cast) := by
          unfold Addressed4 at haddr ⊢; rw [hsrc4_d, hdst4_d]; exact haddr
        obtain ⟨d_orig, hdm_d, hacc_d⟩ := hostDelivery4_accept (hostOf c e4 e6) (datagram4 (wire p.val))
          (castOf cast) hwf_d haddr_d (hcl_d hclean)
        simp only [Ipv4HostDelivery, ↓reduceIte] at hacc_d
        have hfo_orig : d_orig.header.fragmentOffset = 0 := by
          unfold ipv4Meaning at hdm_d; dsimp only at hdm_d
          split at hdm_d
          · split at hdm_d
            · cases hdm_d; exact BitVec.eq_of_toNat_eq (by simp [hfo_d, hfo_w])
            · cases hdm_d
          · cases hdm_d
        obtain ⟨hnb_d, hlt14_d, hne0_d, hne127_d⟩ := local4_facts c e4 e6 hinv.cfgOk h.destination hloc_d
        have hvs := haddr.2.1
        rw [hsrc_nb, validSource4_hostOf_iff] at hvs
        have hdst_b_f : broadcastTo4 (hostOf c e4 e6) (destination4 (wire p.val)) = false :=
          Bool.eq_false_iff.mpr (by rw [ne_eq, hdst_nb, broadcastTo4_hostOf_iff]; exact hnb_d)
        have hnsupp : ¬ Icmp4ErrorSuppressed false
            (fun a => (hostOf c e4 e6).broadcast4 (natBytes 4 a.toNat) = true)
            ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6) (destination4 (wire p.val))⟩ := by
          unfold Icmp4ErrorSuppressed Icmp4ErrorForbidden Ipv4Arrival.linkLayerBroadcast
          simp only [Bool.false_eq_true, false_and, or_false, hdst_b_f, hpr_d, hfo_d, hfo_w, hsrc_d, hdst_d]
          have hdst_bv : (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat = h.destination.val := by
            rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination)]
          have hsrc_bv : (BitVec.ofNat 32 (v4Src (wire p.val))).toNat = h.source.val := by
            rw [BitVec.toNat_ofNat, ← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)]
          rintro (⟨h1, _, _⟩ | hbc | hmc | hlim | h0d | hlb | hfnz | h0s | h127s | hdir_s | hlims | hmcs | hces)
          · exact hp1v h1
          · cases hbc
          · unfold v4IsMulticast at hmc; rw [hdst_bv] at hmc; omega
          · unfold v4IsLimitedBroadcast at hlim; rw [hdst_bv] at hlim
            exact hnb_d (Or.inl hlim)
          · unfold v4IsThisNetwork at h0d; rw [hdst_bv] at h0d; omega
          · cases cast <;> simp [castOf] at hlb hcast_nb
          · exact hfnz rfl
          · unfold v4IsThisNetwork at h0s; rw [hsrc_bv] at h0s; omega
          · unfold v4IsLoopback at h127s; rw [hsrc_bv] at h127s; exact hvs (Or.inr (Or.inl h127s))
          · rw [hsrc_bv, broadcast4_hostOf_iff] at hdir_s; exact hvs (Or.inr (Or.inr hdir_s))
          · unfold v4IsLimitedBroadcast at hlims; rw [hsrc_bv] at hlims
            exact hvs (Or.inl (by omega))
          · unfold v4IsMulticast at hmcs; rw [hsrc_bv] at hmcs; exact hvs (Or.inl (by omega))
          · unfold v4IsClassE at hces; rw [hsrc_bv] at hces; exact hvs (Or.inl (by omega))
        have hown_src : (hostAddresses (hostOf c e4 e6)).ownAddress out.header.src := by
          rw [hsrc_o]
          show (hostOf c e4 e6).local4 (natBytes 4 h.destination.val) = true
          rw [local4_hostOf_iff]; exact hloc_d
        have hndir_dst : ¬ (hostAddresses (hostOf c e4 e6)).directedBroadcast (BitVec.ofNat 32 (v4Dst (datagram4 (wire p.val)))) := by
          rw [hdst_d]
          show ¬ (hostOf c e4 e6).broadcast4 (natBytes 4 (BitVec.ofNat 32 (v4Dst (wire p.val))).toNat) = true
          rw [BitVec.toNat_ofNat, ← hdst, Nat.mod_eq_of_lt (u32_lt h.destination), broadcast4_hostOf_iff]
          intro h1; exact hnb_d (Or.inr (Or.inr h1))
        have hmay_send : Ipv4HostMaySend (hostAddresses (hostOf c e4 e6)) false true false out := by
          refine ⟨by rw [httl_o]; have := hinv.cfgOk.2.1; omega,
            Or.inl ⟨hown_src,
              by unfold v4IsThisNetwork; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 0; omega,
              by unfold v4IsLimitedBroadcast; rw [hsrc_o]; intro e; exact hnb_d (Or.inl (by simpa using e)),
              by rw [hsrc_o]; show ¬ (hostOf c e4 e6).broadcast4 (natBytes 4 h.destination.val) = true
                 rw [broadcast4_hostOf_iff]; intro h1; exact hnb_d (Or.inr (Or.inr h1)),
              by unfold v4IsMulticast; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 28 = 14; omega⟩,
            by unfold v4IsThisNetwork; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 0; omega,
            fun _ => ⟨by unfold v4IsLoopback; rw [hsrc_o]; change ¬ h.destination.val / 2 ^ 24 = 127; omega,
              by unfold v4IsLoopback; rw [hdst_o]; change ¬ h.source.val / 2 ^ 24 = 127
                 intro h1; exact hvs (Or.inr (Or.inl h1))⟩,
            fun h => by cases h⟩
        have hdst_out : out.header.dst = BitVec.ofNat 32 (v4Src (datagram4 (wire p.val))) := by
          rw [hdst_o, hsrc_d]; exact BitVec.eq_of_toNat_eq (by
            simp [← hsrc, Nat.mod_eq_of_lt (u32_lt h.source)])
        have hquote : Icmp4Quote (datagram4 (wire p.val)) (wire s1.val) := by
          have hs1_take : wire s1.val = (datagram4 (wire p.val)).take qlen.val := by
            rw [hs1_eq, ← hdslice_w]; simp [List.slice, wire_take]
          refine ⟨by rw [hs1_take]; exact List.take_prefix _ _, ?_⟩
          rw [wire_length, show s1.val.length = s1.length from rfl, hs1_len, hqlen_val,
            hd_len, hhl_d, hhl, hdslice_len, htl]
        cases why with
        | Protocol =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              (datagram4 (wire p.val)) .protocolUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by rw [hpr_d]; exact hp1v,
              by simp [errorContext4, hpr_d], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noTransport ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6) (destination4 (wire p.val))⟩
              .protocolUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], href_final,
            ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
              simp only [hostOf, hinv.cfgOk.1, min_self]
              exact howed_f.1⟩, herr_resp⟩, rfl⟩,
            hinv', hlim_le⟩
        | Port =>
          have herr_for : Icmp4ErrorFor
              (errorContext4 (hostOf c e4 e6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              (datagram4 (wire p.val)) .portUnreachable (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨⟨d_orig, hdm_d, hacc_d, hfo_orig⟩, by simp [errorContext4], wire s1.val, rfl⟩
          have herr_resp : Icmp4ErrorResponse
              (errorContext4 (hostOf c e4 e6) (fun n => decide (n ≠ v4Protocol (wire p.val) ∨ HandBack.noPort ≠ .noTransport)))
              ⟨datagram4 (wire p.val), castOf cast, broadcastTo4 (hostOf c e4 e6) (destination4 (wire p.val))⟩
              .portUnreachable out (.destinationUnreachable codeU.bv none (wire s1.val)) :=
            ⟨Or.inl htrust_d, (fun h _ => by cases h), hnsupp, hndir_dst, hown_src, hmay_send,
              hwhole_o, ⟨f.bytes, hcar.1⟩, hpr_o, hdst_out, hx_o, herr_for, hquote⟩
          exact ⟨h', [f], href_final,
            ⟨Or.inr ⟨out, _, Or.inl ⟨f, rfl, hcar, by
              rw [sendLimit_hostOf c e4 e6 q.paths hinv.cfgOk]
              simp only [hostOf, hinv.cfgOk.1, min_self]
              exact howed_f.1⟩, herr_resp⟩, rfl⟩,
            hinv', hlim_le⟩

end IpLayerV4

#print axioms IpLayerV4.v4_arrive_spec
#print axioms IpLayerV4.v4_refused_spec


