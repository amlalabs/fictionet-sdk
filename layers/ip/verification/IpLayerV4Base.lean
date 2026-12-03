import IpLayerSend
import Ipv4Decode
import Ipv4Rejoin
import IcmpHeaderRfc
import IpLayerReplySlot
import IpLayerSourceRoute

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
  | .Acquiring => none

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

theorem slice_idx_ok (s : Slice U8) (k : Usize) (n : Nat) (hkn : k.val = n) (hk : n < s.length) :
    ∃ b, Slice.index_usize s k = ok b ∧ b = s.val[n]'(by simpa [Slice.length] using hk) := by
  have hk' : k.val < s.val.length := by simpa [Slice.length, hkn] using hk
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (show Slice.index_usize s k ⦃ b => b = s.val[k.val]'hk' ⦄ by
    step with Slice.index_usize_spec s k hk' as ⟨b, hb⟩; exact hb)
  exact ⟨b, hb, hbv.trans (by congr 1)⟩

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

theorem options_fault_none_iff (w : List UInt8) (hw : WellFormed4 w) :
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

/-- The source is bad for IPv4 arrival against `e4`; off a loopback link (`lb = false`)
one of this host's own addresses is a bad source too (`v4::Host::addressed4`). -/
def SrcBad4 (lb : Bool) (e4 : List Cidr4) (s d : U32) : Prop :=
  14 ≤ s.val / 268435456 ∨ s.val / 16777216 = 127 ∨ d.val / 16777216 = 127 ∨
    (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
    (lb = false ∧ ∃ e ∈ e4, e.address.val = s.val)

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
    unfold directed RfcFormIpReading.ipDirected
    simp only [UScalar.bv_or, UScalar.bv_and, UScalar.bv_not, hmbv]

private def acquisitionBroadcast (s d : U32) (e : Cidr4) : Bool :=
  decide (e.«prefix».val < 31 ∧ ((directed e).toNat = s.val ∨ (directed e).toNat = d.val))

/-- The acquisition scan rejects a directed broadcast source or destination. -/
theorem acquired4_loop_spec (len : Usize) (src dst : U32) (addresses : Slice Cidr4)
    (fits : len.val ≤ addresses.length) :
    ∀ (fuel : Nat) (i : Usize), len.val - i.val ≤ fuel →
      v4.Host.acquired4_loop len src dst addresses i ⦃ b =>
        b = !(((addresses.val.take len.val).drop i.val).any (acquisitionBroadcast src dst)) ⦄ := by
  intro fuel
  induction fuel with
  | zero =>
    intro i left
    rw [v4.Host.acquired4_loop]
    have past : ¬ i < len := by scalar_tac
    have empty : (addresses.val.take len.val).drop i.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]
      omega
    simp [past, empty, WP.spec_ok]
  | succ fuel ih =>
    intro i left
    rw [v4.Host.acquired4_loop]
    by_cases live : i < len
    · simp only [live, ↓reduceIte]
      have iFits : i.val < addresses.length := by scalar_tac
      have iTake : i.val < (addresses.val.take len.val).length := by
        rw [List.length_take]; unfold Slice.length at fits; scalar_tac
      have take : (addresses.val.take len.val).drop i.val =
          addresses.val[i.val] :: (addresses.val.take len.val).drop (i.val + 1) := by
        rw [List.drop_eq_getElem_cons iTake, List.getElem_take]
      step with Slice.index_usize_spec addresses i iFits as ⟨entry, read⟩
      step with broadcast_of_spec entry as ⟨broadcast, shape⟩
      have step_next (skip : acquisitionBroadcast src dst entry = false) :
          (do
            let next ← i + 1#usize
            v4.Host.acquired4_loop len src dst addresses next) ⦃ b =>
              b = !(((addresses.val.take len.val).drop i.val).any (acquisitionBroadcast src dst)) ⦄ := by
        simp only [take, List.any_cons, ← read, skip, Bool.false_or]
        step as ⟨next, nextVal⟩
        rw [← nextVal]
        exact ih next (by omega)
      cases broadcast with
      | none =>
        simp only
        exact step_next (by simp [acquisitionBroadcast, shape])
      | some b =>
        obtain ⟨narrow, value⟩ := shape
        have matchesSrc : b = src ↔ (directed entry).toNat = src.val := by
          rw [← value]
          exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
        have matchesDst : b = dst ↔ (directed entry).toNat = dst.val := by
          rw [← value]
          exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
        have gate : ((b = src) || (b = dst)) =
            acquisitionBroadcast src dst entry := by
          apply Bool.eq_iff_iff.mpr
          simp [acquisitionBroadcast, matchesSrc, matchesDst, narrow]
        simp only [gate]
        cases conflict : acquisitionBroadcast src dst entry
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact step_next conflict
        · simp [conflict, take, ← read, WP.spec_ok]
    · have empty : (addresses.val.take len.val).drop i.val = [] := by
        rw [List.drop_eq_nil_iff, List.length_take]
        have : ¬ i.val < len.val := live
        omega
      simp [live, empty, WP.spec_ok]

theorem unicast4_native (dst : U32) :
    routes.is_unicast4 dst = ok (decide
      (dst.val / 2 ^ 24 ≠ 0 ∧ dst.val / 2 ^ 24 ≠ 127 ∧ dst.val / 2 ^ 28 < 14)) := by
  unfold routes.is_unicast4
  obtain ⟨s, run, val, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 24#i32) (by decide) (by decide))
  obtain ⟨t, run', val', _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := dst) (y := 28#i32) (by decide) (by decide))
  rw [Nat.shiftRight_eq_div_pow] at val val'
  rw [run, bind_ok, run', bind_ok]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have h0 : s = 0#u32 ↔ s.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have h127 : s = 127#u32 ↔ s.val = 127 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  simp only [Ne, h0, h127]
  change (s.val ≠ 0 ∧ s.val ≠ 127) ∧ t.val < 14 ↔ _
  rw [val, val', and_assoc]
  rfl

/-- The native acquisition gate reads the configured mode, unicast link,
whole UDP header and source and destination broadcast checks. -/
theorem acquired4_gate {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length) :
    v4.Host.acquired4 mem host h link = ok
      (decide ((match host.acquiring4 with | .No => false | .OnLink => true) = true ∧
        link = .Unicast ∧ h.protocol.val = 17 ∧ h.more_fragments = false ∧
        h.fragment_offset.val = 0 ∧ h.destination.val / 2 ^ 24 ≠ 0 ∧
        h.destination.val / 2 ^ 24 ≠ 127 ∧ h.destination.val / 2 ^ 28 < 14 ∧
        h.source.val / 2 ^ 28 < 14 ∧ h.source.val / 2 ^ 24 ≠ 127) &&
        !(addresses.val.take host.v4_len.val).any (acquisitionBroadcast h.source h.destination)) := by
  unfold v4.Host.acquired4
  have frag : v4.is_fragment h = ok (h.more_fragments || (h.fragment_offset != 0#u16)) := rfl
  obtain ⟨high, highRun, highVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 28#i32) (by decide) (by decide))
  obtain ⟨octet, octetRun, octetVal, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 24#i32) (by decide) (by decide))
  have highValue : high.val = h.source.val / 2 ^ 28 := by
    rw [highVal, Nat.shiftRight_eq_div_pow]
    rfl
  have octetValue : octet.val = h.source.val / 2 ^ 24 := by
    rw [octetVal, Nat.shiftRight_eq_div_pow]
    rfl
  have proto : fictionet_layer_ip.UDP.val = 17 := by
    unfold fictionet_layer_ip.UDP
    rfl
  have offset : h.fragment_offset = 0#u16 ↔ h.fragment_offset.val = 0 :=
    ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  have notLoop : octet = 127#u32 ↔ h.source.val / 2 ^ 24 = 127 := by
    rw [← octetValue]
    exact ⟨fun eq => congrArg UScalar.val eq, fun eq => UScalar.eq_of_val_eq eq⟩
  obtain ⟨scan, scanRun, scanVal⟩ := ok_of_spec
    (acquired4_loop_spec host.v4_len h.source h.destination addresses fits host.v4_len.val
      0#usize (by simp))
  have loopResult : v4.Host.acquired4_loop host.v4_len h.source h.destination addresses 0#usize =
      ok (!(addresses.val.take host.v4_len.val).any (acquisitionBroadcast h.source h.destination)) := by
    simpa [scanVal] using scanRun
  cases mode : host.acquiring4 <;> cases frame : link <;>
    simp [mode, frame, bind_ok, frag, unicast4_native, highRun, octetRun, read, loopResult,
      proto, offset, notLoop, highValue, Bool.or_assoc, Bool.decide_and]
  split
  · rename_i bad
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [Bool.and_eq_true]
    intro protoGood unfragmented offsetZero validDst dstNotLoop dstUnicast srcUnicast srcNotLoop
    exfalso
    rcases bad with p | (mf | nonzero) | ni | si | lp
    · exact p protoGood
    · rw [unfragmented] at mf; cases mf
    · exact nonzero offsetZero
    · exact (Nat.not_le_of_gt dstUnicast) (ni validDst dstNotLoop)
    · exact (Nat.not_le_of_gt srcUnicast) si
    · exact srcNotLoop lp
  · rename_i good
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    push Not at good
    have mfFalse : h.more_fragments = false := Bool.eq_false_iff.mpr good.2.1.1
    tauto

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
  | Ours | Broadcast | Multicast | Acquiring => simp [classify4F]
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

def IsGroup4 (g4 : List U32) (d : U32) : Prop :=
  d.val = 3758096385 ∨ d ∈ g4

private def final4F (g4 : List U32) (d : U32) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) : v4.Cast4 :=
  match cast, link with
  | .Ours, .Broadcast => .Not
  | .Not, _ => if d.val / 268435456 = 14 ∧ d ∈ g4 then .Multicast else .Not
  | c, _ => c

private theorem directed_not_mcast (e : Cidr4) (h224 : e.address.val / 16777216 < 224)
    (hp : e.«prefix».val < 31) : (directed e).toNat / 268435456 ≠ 14 := by
  intro h14
  by_cases hp4 : e.«prefix».val < 4
  · -- Bit 28 of `maskOf prefix` is 0, so bit 28 of `directed e` is 1, making `/ 2^28` odd!
    have hbit28 : (directed e)[28] = true := by
      unfold directed RfcFormIpReading.ipDirected
      simp only [BitVec.getElem_or, BitVec.getElem_not]
      have hm28 : (maskOf e.«prefix».val)[28] = false := by
        unfold maskOf RfcFormIpReading.ipMask4
        by_cases hp0 : e.«prefix».val = 0
        · simp [hp0]
        · have hlt32 : ¬ e.«prefix».val ≥ 32 := by omega
          simp only [hp0, hlt32, ↓reduceIte, BitVec.getElem_shiftLeft]
          have : (28 : Nat) < 32 - e.«prefix».val := by omega
          simp [this]
      simp [hm28]
    have htb : (directed e).toNat.testBit 28 = true := by
      rw [← BitVec.getElem_eq_testBit_toNat _ 28 (by omega)]; exact hbit28
    rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 28 : Nat) = 268435456 from rfl, h14] at htb
    cases htb
  · -- `prefix ≥ 4`: top 4 bits of `maskOf prefix` are all 1, so top 4 bits of `directed e` = top 4 bits of `e.address` < 14!
    have hm_hi : (maskOf e.«prefix».val).toNat / 268435456 = 15 := by
      unfold maskOf RfcFormIpReading.ipMask4
      have hne0 : e.«prefix».val ≠ 0 := by omega
      have hlt32 : ¬ e.«prefix».val ≥ 32 := by omega
      simp only [hne0, hlt32, ↓reduceIte]
      have hshift : (32 - e.«prefix».val) ≤ 28 := by omega
      have hval : (BitVec.allOnes 32 <<< (32 - e.«prefix».val)).toNat =
          (4294967295 * 2 ^ (32 - e.«prefix».val)) % 2 ^ 32 := by
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [hval]
      have hpow : 2 ^ (32 - e.«prefix».val) ∣ 268435456 := by
        refine ⟨2 ^ (28 - (32 - e.«prefix».val)), ?_⟩
        rw [← Nat.pow_add, show (32 - e.«prefix».val) + (28 - (32 - e.«prefix».val)) = 28 by omega]
      have htop : ∀ k ≤ 28, (4294967295 * 2 ^ k) % 4294967296 / 268435456 = 15 := by
        intro k hk
        have hlt : 2 ^ k ≤ 268435456 := Nat.pow_le_pow_right (by omega) hk
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        have hmod : (4294967295 * 2 ^ k) % 4294967296 = 4294967296 - 2 ^ k := by
          have : 4294967295 * 2 ^ k = (2 ^ k - 1) * 4294967296 + (4294967296 - 2 ^ k) := by
            have := Nat.mul_sub_right_distrib (2 ^ k) 1 4294967296; omega
          rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      exact htop (32 - e.«prefix».val) hshift
    have hnot_lo : (~~~ maskOf e.«prefix».val).toNat < 268435456 := by
      have h1 : (~~~ maskOf e.«prefix».val).toNat = 2 ^ 32 - 1 - (maskOf e.«prefix».val).toNat := BitVec.toNat_not
      have h2 := (maskOf e.«prefix».val).isLt
      omega
    have hand_le : (e.address.bv &&& maskOf e.«prefix».val).toNat ≤ e.address.val := by
      rw [BitVec.toNat_and]; exact Nat.and_le_left
    have hor_le : (directed e).toNat ≤
        (e.address.bv &&& maskOf e.«prefix».val).toNat + (~~~ maskOf e.«prefix».val).toNat := by
      unfold directed RfcFormIpReading.ipDirected
      rw [BitVec.toNat_or]
      exact Nat.or_le_add
    have : e.address.val < 14 * 268435456 := by omega
    have h13 : (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 ≤ 13 := by omega
    have hdisj : (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 * 268435456 + 268435456 ≤ 14 * 268435456 := by omega
    have hdir_top : (directed e).toNat / 268435456 = (e.address.bv &&& maskOf e.«prefix».val).toNat / 268435456 := by
      unfold directed RfcFormIpReading.ipDirected
      have hb : ∀ i, 28 ≤ i → i < 32 →
          (e.address.bv &&& maskOf e.«prefix».val ||| ~~~ maskOf e.«prefix».val).toNat.testBit i =
          (e.address.bv &&& maskOf e.«prefix».val).toNat.testBit i := by
        intro i hi1 hi2
        rw [BitVec.toNat_or, Nat.testBit_or]
        have hnot_lo' : (~~~ maskOf e.«prefix».val).toNat < 2 ^ 28 := hnot_lo
        have h0 : (~~~ maskOf e.«prefix».val).toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hnot_lo' (Nat.pow_le_pow_right (by omega) hi1))
        simp only [h0, Bool.or_false]
      have heq_div : ∀ a b : Nat, a < 2 ^ 32 → b < 2 ^ 32 →
          (∀ i, 28 ≤ i → i < 32 → a.testBit i = b.testBit i) → a / 268435456 = b / 268435456 := by
        intro a b ha hb hbits
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 4
        · rw [show (268435456 : Nat) = 2 ^ 28 from rfl, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
          rw [Nat.add_comm]; exact hbits (28 + j) (by omega) (by omega)
        · have h1 : a / 268435456 < 2 ^ j := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ j))
          have h2 : b / 268435456 < 2 ^ j := lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ j))
          rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
      exact heq_div _ _ (BitVec.isLt _) (BitVec.isLt _) hb
    omega

private theorem addressed4_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (g4 : List U32)
    (hany : host.config.any_ip = false)
    {sg : Slice U32} (hsg : mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref host.groups4 = ok sg)
    (hg4le : host.groups4_len.val ≤ sg.length)
    (hg4eq : sg.val.take host.groups4_len.val = g4)
    (s d : U32) (link : fictionet_interface_packets.LinkCast)
    (a : Slice Cidr4) (hle : host.v4_len.val ≤ a.length) :
    ∀ (n : Nat) (at' : Usize) (cast : v4.Cast4), host.v4_len.val - at'.val ≤ n →
      v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len host.address_limits
        host.last4 host.last4_source host.identification host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.route_limits host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.multicast_groups host.groups6 host.pmtu6 host.path_mtu_entries host.learned_pmtu host.link_mtu6 host.acquiring4 host.pmtu4 host.random s d link cast a at' ⦃ r =>
        r =
          if ∃ e ∈ (a.val.take host.v4_len.val).drop at'.val,
              (e.«prefix».val < 31 ∧ directed e = s.bv) ∨ (e.address = s ∧ host.config.loopback = false) then .Not
          else final4F g4 d (((a.val.take host.v4_len.val).drop at'.val).foldl (fun c e => classify4F c e d) cast) link ⦄ := by
  have hbase : ∀ (cast : v4.Cast4),
      (do
        let b2 ← match cast with | .Ours => ok true | .Broadcast => ok false | .Multicast => ok false | .Not => ok false | .Acquiring => ok false
        if b2 then
          let b3 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
          if b3 then ok v4.Cast4.Not else ok v4.Cast4.Ours
        else
          let b3 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
          if b3 then
            let i15 ← d >>> 28#i32
            if i15 = 14#u32 then
              let b4 ← Host.has_group4 mem host d
              if b4 then ok v4.Cast4.Multicast
              else
                let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
                if b5 then
                  if host.config.any_ip then
                    let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                    if b6 then ok cast
                    else do
                      let b7 ← v4.Host.any_ip_ours4 mem host d
                      if b7 then ok v4.Cast4.Ours else ok cast
                  else ok cast
                else ok cast
            else
              let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
              if b5 then
                if host.config.any_ip then
                  let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                  if b6 then ok cast
                  else do
                    let b7 ← v4.Host.any_ip_ours4 mem host d
                    if b7 then ok v4.Cast4.Ours else ok cast
                else ok cast
              else ok cast
          else
            let b5 ← match cast with | .Ours => ok false | .Broadcast => ok false | .Multicast => ok false | .Not => ok true | .Acquiring => ok false
            if b5 then
              if host.config.any_ip then
                let b6 ← match link with | .Unicast => ok false | .Multicast => ok false | .Broadcast => ok true
                if b6 then ok cast
                else do
                  let b7 ← v4.Host.any_ip_ours4 mem host d
                  if b7 then ok v4.Cast4.Ours else ok cast
              else ok cast
            else ok cast) ⦃ r => r = final4F g4 d cast link ⦄ := by
    intro cast
    cases cast with
    | Ours => cases link <;> simp [final4F, WP.spec_ok]
    | Broadcast => simp [final4F, WP.spec_ok]
    | Multicast => simp [final4F, WP.spec_ok]
    | Acquiring => simp [final4F, WP.spec_ok]
    | Not =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨i15, hi15, _⟩
      have hi15v : i15.val = d.val / 268435456 := by rw [hi15, Nat.shiftRight_eq_div_pow]
      by_cases h14 : i15 = 14#u32
      · have hd14 : d.val / 268435456 = 14 := by rw [← hi15v, h14]; rfl
        simp only [h14, ↓reduceIte]
        step with host_has_group4_spec mem host d hsg hg4le as ⟨b4, hb4⟩
        rw [hg4eq] at hb4
        have hb4_iff : b4 = true ↔ d ∈ g4 := by
          rw [hb4, List.any_eq_true]; simp [eq_comm]
        by_cases hmem : d ∈ g4
        · have hb4t : b4 = true := hb4_iff.mpr hmem
          simp [hb4t, final4F, hd14, hmem, WP.spec_ok]
        · have hb4f : b4 = false := Bool.eq_false_iff.mpr (mt hb4_iff.mp hmem)
          simp [hb4f, hany, final4F, hd14, hmem, WP.spec_ok]
      · have hnd14 : d.val / 268435456 ≠ 14 := fun h => h14 (UScalar.eq_of_val_eq (by rw [hi15v, h]; rfl))
        simp [h14, hany, final4F, hnd14, WP.spec_ok]
  have hhost_eta : Host.mk host.config host.v4 host.v4_len host.v6 host.v6_len host.address_limits host.last4 host.last4_source host.identification host.last6
      host.limit host.limit4 host.icmp host.payload_max host.routes4_len
      host.routes6_len host.route_limits host.now host.last4_until host.last6_until host.routes4 host.routes6
      host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set
      host.redirect4_gw host.groups4_len host.groups6_len host.groups4 host.multicast_groups host.groups6 host.pmtu6 host.path_mtu_entries host.learned_pmtu host.link_mtu6 host.acquiring4 host.pmtu4 host.random = host := by
    cases host; rfl
  intro n
  induction n with
  | zero =>
    intro at' cast hn
    rw [v4.Host.addressed4_loop.eq_def]
    have hge : ¬ at' < host.v4_len := by scalar_tac
    have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp only [hge, ↓reduceIte, hnil, List.not_mem_nil, false_and, exists_false, List.foldl_nil, hhost_eta]
    exact hbase cast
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
      have hskip : ∀ (P : Cidr4 → Prop) (rest : List Cidr4), ¬ P e →
          ((∃ x ∈ e :: rest, P x) ↔ ∃ x ∈ rest, P x) := by
        intro P rest hPe
        constructor
        · rintro ⟨x, hx, hpx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hpx hPe
          · exact ⟨x, hx', hpx⟩
        · rintro ⟨x, hx, hpx⟩
          exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩
      cases o with
      | none =>
        dsimp only
        split
        · rename_i hc
          have hown : e.address = s ∧ host.config.loopback = false := by simpa using hc
          simp only [WP.spec_ok]
          rw [hdrop, ← he_eq]
          have hex : ∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false) :=
            ⟨e, List.mem_cons_self, Or.inr hown⟩
          simp only [hex, ↓reduceIte]
        · rename_i hc
          have hown : ¬ (e.address = s ∧ host.config.loopback = false) := by simpa using hc
          obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
          rw [hc1, bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 c1 (by scalar_tac))
          intro r hr
          rw [hr, hat1, hc1v, hdrop, ← he_eq]
          have hmem_iff : (∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false)) ↔
              (∃ x ∈ (a.val.take host.v4_len.val).drop (at'.val + 1),
              (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false)) :=
            hskip _ _ (by rintro (⟨h1, _⟩ | h2); exacts [hov h1, hown h2])
          simp only [hmem_iff, List.foldl_cons]
      | some b =>
        obtain ⟨hp31, hbv⟩ := hov
        by_cases hbs : b = s
        · simp only [hbs, ↓reduceIte, WP.spec_ok]
          rw [hdrop, ← he_eq]
          have hdir : directed e = s.bv := by rw [← hbv, hbs]
          have hex : ∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
              (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false) :=
            ⟨e, List.mem_cons_self, Or.inl ⟨hp31, hdir⟩⟩
          simp only [hex, ↓reduceIte]
        · simp only [hbs, ↓reduceIte]
          have hdir : directed e ≠ s.bv := fun h => hbs (UScalar.eq_of_val_eq (by show b.bv.toNat = s.bv.toNat; rw [hbv, h]))
          split
          · rename_i hc
            have hown : e.address = s ∧ host.config.loopback = false := by simpa using hc
            simp only [WP.spec_ok]
            rw [hdrop, ← he_eq]
            have hex : ∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
                (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false) :=
              ⟨e, List.mem_cons_self, Or.inr hown⟩
            simp only [hex, ↓reduceIte]
          · rename_i hc
            have hown : ¬ (e.address = s ∧ host.config.loopback = false) := by simpa using hc
            obtain ⟨c1, hc1, hc1v⟩ := ok_of_spec (classify4_spec cast e d)
            rw [hc1, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 c1 (by scalar_tac))
            intro r hr
            rw [hr, hat1, hc1v, hdrop, ← he_eq]
            have hmem_iff : (∃ x ∈ e :: (a.val.take host.v4_len.val).drop (at'.val + 1),
                (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false)) ↔
                (∃ x ∈ (a.val.take host.v4_len.val).drop (at'.val + 1),
                (x.«prefix».val < 31 ∧ directed x = s.bv) ∨ (x.address = s ∧ host.config.loopback = false)) :=
              hskip _ _ (by rintro (⟨_, h1⟩ | h2); exacts [hdir h1, hown h2])
            simp only [hmem_iff, List.foldl_cons]
    · simp only [hlt, ↓reduceIte]
      have hge : host.v4_len.val ≤ at'.val := by scalar_tac
      have hnil : (a.val.take host.v4_len.val).drop at'.val = [] := by
        apply List.drop_eq_nil_of_le; simp; omega
      simp only [hnil, List.not_mem_nil, false_and, exists_false, ↓reduceIte, List.foldl_nil, hhost_eta]
      exact hbase cast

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

/-- Functional specification of `v4.Host.addressed4` under universal-MTU `ConfigOk`. -/
theorem addressed4_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    {sg : Slice U32} (hsg : mem.coreconvertAsRefSelf_Groups4SliceU32Inst.as_ref host.groups4 = ok sg)
    (hg4le : host.groups4_len.val ≤ sg.length) (hg4eq : sg.val.take host.groups4_len.val = g4)
    (hany : host.config.any_ip = false)
    (s d : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host s d link ⦃ r =>
      r =
        if SrcBad4 host.config.loopback e4 s d then .Not
        else if IsLocal4 e4 d then final4F g4 d .Ours link
        else if IsBcast4 e4 d then .Broadcast
        else if IsGroup4 g4 d then .Multicast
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
    have hsb : SrcBad4 host.config.loopback e4 s d := by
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
      obtain ⟨_, h0, _, h224, _, _⟩ := hok.2.2.2.2.2.1 e he
      omega
    have hdir_ne : ∀ e ∈ e4, ∀ f ∈ e4, f.«prefix».val < 31 → e.address.val ≠ (directed f).toNat :=
      fun e he f hf hp => (hok.2.2.2.2.2.1 e he).2.2.2.2.2 f hf hp
    have hg4_14 : ∀ g ∈ g4, g.val / 268435456 = 14 := fun g hg => (hok.2.2.2.2.2.2.2.1 g hg).1
    have hrun : ∀ (c0 : v4.Cast4),
        (do
          let addresses ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4
          v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len host.address_limits
            host.last4 host.last4_source host.identification host.last6 host.limit host.limit4 host.icmp host.payload_max
            host.routes4_len host.routes6_len host.route_limits host.now host.last4_until host.last6_until
            host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
            host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
            host.groups4 host.multicast_groups host.groups6 host.pmtu6 host.path_mtu_entries host.learned_pmtu host.link_mtu6 host.acquiring4 host.pmtu4 host.random s d link c0 addresses 0#usize) ⦃ r =>
          r =
            if (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
              (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val) then .Not
            else final4F g4 d (e4.foldl (fun acc e => classify4F acc e d) c0) link ⦄ := by
      intro c0
      rw [hs4, bind_ok]
      apply WP.spec_mono (addressed4_loop_spec mem host g4 hany hsg hg4le hg4eq s d link s4 hs4le host.v4_len.val 0#usize c0 (by simp))
      intro r hr
      rw [hr]
      have hdrop0 : (s4.val.take host.v4_len.val).drop (0#usize : Usize).val = e4 := by
        simp [hs4eq]
      rw [hdrop0]
      have hiff : (∃ e ∈ e4, (e.«prefix».val < 31 ∧ directed e = s.bv) ∨
            (e.address = s ∧ host.config.loopback = false)) ↔
          ((∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
            (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val)) := by
        constructor
        · rintro ⟨e, he, ⟨hp, hd⟩ | ⟨ha, hl⟩⟩
          · exact Or.inl ⟨e, he, hp, by rw [hd]; rfl⟩
          · exact Or.inr ⟨hl, e, he, by rw [ha]⟩
        · rintro (⟨e, he, hp, hd⟩ | ⟨hl, e, he, ha⟩)
          · exact ⟨e, he, Or.inl ⟨hp, BitVec.eq_of_toNat_eq (by rw [hd]; rfl)⟩⟩
          · exact ⟨e, he, Or.inr ⟨UScalar.eq_of_val_eq ha, hl⟩⟩
      by_cases hsb' : (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
          (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val)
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
      by_cases hsb' : (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
            (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val)
      · have hsb : SrcBad4 host.config.loopback e4 s d := Or.inr (Or.inr (Or.inr hsb'))
        simp [hsb', hsb]
      · have hnsb : ¬ SrcBad4 host.config.loopback e4 s d := by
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
          · exact directed_not_mcast e (hok.2.2.2.2.2.1 e he).2.2.2.1 hp (by omega)
        have hgrp : IsGroup4 g4 d := Or.inl hdv
        rw [hr, foldl_classify4_keep e4 d .Multicast (by simp)]
        by_cases hsb' : (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
            (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val)
        · have hsb : SrcBad4 host.config.loopback e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 host.config.loopback e4 s d := by
            unfold SrcBad4; rintro (h | h | h | h) <;> [exact hnb (Or.inl h); exact hnb (Or.inr (Or.inl h)); exact hnb (Or.inr (Or.inr h)); exact hsb' h]
          simp only [hsb', hnsb, hnot_loc, hnot_bc, hgrp, ↓reduceIte, final4F]
      · simp only [hmc, ↓reduceIte, bind_ok]
        apply WP.spec_mono (hrun .Not)
        intro r hr
        have hnmc : d.val ≠ 3758096385 := fun h => hmc (UScalar.eq_of_val_eq (by rw [h]; rfl))
        rw [hr, foldl_classify4_not e4 d hdir_ne]
        by_cases hsb' : (∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val) ∨
            (host.config.loopback = false ∧ ∃ e ∈ e4, e.address.val = s.val)
        · have hsb : SrcBad4 host.config.loopback e4 s d := Or.inr (Or.inr (Or.inr hsb'))
          simp only [hsb', hsb, ↓reduceIte]
        · have hnsb : ¬ SrcBad4 host.config.loopback e4 s d := by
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
            · simp only [hbc, mt hbc_iff.mpr hbc, ↓reduceIte, final4F]
              by_cases hmem : d ∈ g4
              · have hd14 : d.val / 268435456 = 14 := hg4_14 d hmem
                have hgrp : IsGroup4 g4 d := Or.inr hmem
                simp [hd14, hmem, hgrp]
              · have hngrp : ¬ IsGroup4 g4 d := by unfold IsGroup4; simp [hnmc, hmem]
                simp [hmem, hngrp]

theorem broadcast4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 x.val) = true ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = x.val := by
  rw [hostOf_broadcast4]
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hp, hbytes⟩
    exact ⟨e, he, hp, (natBytes4_inj x.val (directed e).toNat (u32_lt x) (directed e).isLt hbytes).symm⟩
  · rintro ⟨e, he, hp, hv⟩
    exact ⟨e, he, hp, by rw [hv]⟩

theorem local4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).local4 (natBytes 4 x.val) = true ↔ IsLocal4 e4 x := by
  rw [hostOf_local4]
  simp only [IsLocal4, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, hbytes⟩
    exact ⟨e, he, (natBytes4_inj x.val e.address.val (u32_lt x) (u32_lt e.address) hbytes).symm⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨e, he, by rw [hv]⟩

theorem groups4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (x : U32) :
    (hostOf c e4 e6 g4 g6).groups4 (natBytes 4 x.val) = true ↔ IsGroup4 g4 x := by
  have hall : ([224, 0, 0, 1] : List UInt8) = natBytes 4 3758096385 := by decide
  rw [hostOf_groups4]
  simp only [IsGroup4, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hall]
  constructor
  · rintro (h | ⟨g, hg, hbytes⟩)
    · exact Or.inl (natBytes4_inj x.val 3758096385 (u32_lt x) (by omega) h)
    · have hv := natBytes4_inj x.val g.val (u32_lt x) (u32_lt g) hbytes
      exact Or.inr (UScalar.eq_of_val_eq hv ▸ hg)
  · rintro (h | hx)
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨x, hx, rfl⟩

theorem zero4_natBytes (x : U32) : zero4 (natBytes 4 x.val) = true ↔ x.val = 0 := by
  have h0 : ([0, 0, 0, 0] : List UInt8) = natBytes 4 0 := by decide
  simp only [zero4, beq_iff_eq, h0]
  exact ⟨fun h => natBytes4_inj x.val 0 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

theorem limited4_natBytes (x : U32) : limited4 (natBytes 4 x.val) = true ↔ x.val = 4294967295 := by
  have hm : ([255, 255, 255, 255] : List UInt8) = natBytes 4 4294967295 := by decide
  simp only [limited4, beq_iff_eq, hm]
  exact ⟨fun h => natBytes4_inj x.val 4294967295 (u32_lt x) (by omega) h, fun h => by rw [h]⟩

theorem loopback4_natBytes (x : U32) : loopback4 (natBytes 4 x.val) = true ↔ x.val / 16777216 = 127 := by
  unfold loopback4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp

theorem multicast4_natBytes (x : U32) : multicast4 (natBytes 4 x.val) = true ↔ x.val / 268435456 = 14 := by
  unfold multicast4
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    have := u32_lt x
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

theorem classE4_natBytes (x : U32) : classE4 (natBytes 4 x.val) = true ↔ 15 ≤ x.val / 268435456 := by
  unfold classE4
  have hlt := u32_lt x
  have h0 : byteAt (natBytes 4 x.val) 0 = x.val / 16777216 := by
    simp [natBytes, byteAt]; omega
  rw [h0]; simp; omega

theorem broadcastTo4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (d : U32) :
    broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔ IsBcast4 e4 d := by
  unfold broadcastTo4 IsBcast4
  simp only [Bool.or_eq_true, limited4_natBytes, zero4_natBytes, broadcast4_hostOf_iff]
  tauto

theorem validSource4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (s : U32) :
    validSource4 (hostOf c e4 e6 g4 g6) (natBytes 4 s.val) = true ↔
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

theorem destined4_hostOf_iff (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (hok : ConfigOk c e4 e6 g4 g6) (d : U32) :
    destined4 (hostOf c e4 e6 g4 g6) (natBytes 4 d.val) = true ↔
      d.val / 16777216 ≠ 127 ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) := by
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
    · refine ⟨h127, Or.inr ⟨?_, hg⟩⟩
      rcases hg with h | hm
      · omega
      · exact (hok.2.2.2.2.2.2.2.1 d hm).1

theorem local4_facts (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (d : U32) (hl : IsLocal4 e4 d) :
    ¬ IsBcast4 e4 d ∧ d.val / 268435456 < 14 ∧ d.val / 16777216 ≠ 0 ∧ d.val / 16777216 ≠ 127 := by
  obtain ⟨e, he, hv⟩ := hl
  obtain ⟨_, h0, h127, h224, _, hnd⟩ := hok.2.2.2.2.2.1 e he
  refine ⟨?_, by omega, by omega, by omega⟩
  rintro (h1 | h2 | ⟨f, hf, hp, hd⟩)
  · omega
  · omega
  · exact hnd f hf hp (by omega)

/-- `addressed4` returns non-`Not` iff `Addressed4 (hostOf c e4 e6 g4 g6)` holds. -/
theorem addressed4_iff_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (w : List UInt8) (hw : 20 ≤ w.length)
    (s d : U32) (hs : s.val = v4Src w) (hd : d.val = v4Dst w)
    (link : fictionet_interface_packets.LinkCast) :
    let cast :=
      if SrcBad4 c.loopback e4 s d then v4.Cast4.Not
      else if IsLocal4 e4 d then final4F g4 d .Ours link
      else if IsBcast4 e4 d then .Broadcast
      else if IsGroup4 g4 d then .Multicast
      else .Not
    (cast ≠ .Not ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link)) ∧
    (cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 d ∧ link ≠ .Broadcast) ∧
    (cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 d ∧ ¬ IsLocal4 e4 d) ∧
    (cast = .Multicast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsGroup4 g4 d ∧ ¬ IsLocal4 e4 d ∧ ¬ IsBcast4 e4 d) := by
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
  have hgrp_14 : IsGroup4 g4 d → d.val / 268435456 = 14 := by
    rintro (h | hm)
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 d hm).1
  have haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ↔
      ¬ SrcBad4 c.loopback e4 s d ∧ (IsLocal4 e4 d ∨ IsBcast4 e4 d ∨ IsGroup4 g4 d) ∧
      (link = .Broadcast → IsBcast4 e4 d ∨ d.val / 268435456 = 14) := by
    unfold Addressed4 SrcBad4
    rw [hsrc_eq, hdst_eq, destined4_hostOf_iff c e4 e6 g4 g6 hok, validSource4_hostOf_iff,
      Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
    have hlink : castOf link = .broadcast ↔ link = .Broadcast := by cases link <;> simp [castOf]
    rw [hlink]
    constructor
    · rintro ⟨⟨hd127, hdest⟩, hvs, hbc⟩
      refine ⟨?_, hdest, hbc⟩
      rintro (h14 | hs127 | hd | hdir | hown)
      · exact hvs (Or.inl h14)
      · exact hvs (Or.inr (Or.inl hs127))
      · exact hd127 hd
      · exact hvs (Or.inr (Or.inr hdir))
      · -- NOT PROVED (false as typed): `addressed4` drops a datagram from one of the host's own
        -- addresses off a loopback (native fix fd1a6c8841, Linux `fib_validate_source`), but the
        -- spec's `Addressed4` (`validSource4`) admits such a source.
        -- RULING calls.md #4 (2026-12-03): Linux. Own source address off loopback is dropped (fib_validate_source); spec validSource4/Addressed4 take it as a profile clause; rfc/ip/DEVIATIONS.md entry, kind Adds a limit.
        sorry
    · rintro ⟨hnsb, hdest, hbc⟩
      refine ⟨⟨fun h => hnsb (Or.inr (Or.inr (Or.inl h))), hdest⟩, ?_, hbc⟩
      rintro (h14 | hs127 | hdir)
      · exact hnsb (Or.inl h14)
      · exact hnsb (Or.inr (Or.inl hs127))
      · exact hnsb (Or.inr (Or.inr (Or.inr (Or.inl hdir))))
  dsimp only
  by_cases hsb : SrcBad4 c.loopback e4 s d
  · simp [hsb, haddr]
  · by_cases hloc : IsLocal4 e4 d
    · obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok d hloc
      cases link <;> simp [hsb, hloc, final4F, haddr, hnb, show ¬ d.val / 268435456 = 14 by omega]
    · by_cases hbc : IsBcast4 e4 d
      · simp [hsb, hloc, hbc, haddr]
      · by_cases hmc : IsGroup4 g4 d
        · simp [hsb, hloc, hbc, hmc, haddr, hgrp_14 hmc]
        · simp [hsb, hloc, hbc, hmc, haddr]

/-! ## `v4.send` specification -/

theorem drop_setSlice_same {α : Type} (l s : List α) (n : Nat) (h : n + s.length ≤ l.length) :
    (l.setSlice! n s).drop n = s ++ l.drop (n + s.length) := by
  unfold List.setSlice!
  have h1 : (l.take n).length = n := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.drop_append_of_le_length (by omega)]
  simp [Nat.min_eq_left (by omega : s.length ≤ l.length - n)]

theorem v4_icmp_write_ok (msg : fictionet_proto_ip.icmp.Message) (s2 : Slice U8)
    (hlen8 : 8 ≤ s2.length)
    (hmsg : match msg with
      | .V4EchoReply _ => True
      | .V4DestinationUnreachable code .Unused => code.val = 2 ∨ code.val = 3
      | .V4TimeExceeded code => code.val = 1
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
  | V4TimeExceeded code =>
    have hcode1 : code = 1#u8 := UScalar.eq_of_val_eq (by rw [hmsg]; rfl)
    subst hcode1
    obtain ⟨o1, ho1, ho1l⟩ := ok_of_spec (show Slice.update s2 0#usize 11#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho])
    obtain ⟨o2, ho2, ho2l⟩ := ok_of_spec (show Slice.update o1 1#usize 1#u8 ⦃ o => o.length = s2.length ⦄ by
      step as ⟨o, ho⟩; simp [Slice.length, ho, ho1l])
    obtain ⟨o3, ho3, _, ho3l⟩ := ok_of_spec (IcmpChecksum.put16_spec o2 2#usize 0#u16 (by scalar_tac))
    obtain ⟨o4, ho4, _, _⟩ := ok_of_spec (IcmpWrite.put_fields_spec (.V4TimeExceeded 1#u8) o3 (by
      simp only [IcmpWrite.fieldsOf, Wire.beBytes, List.length_append, List.length_cons, List.length_nil]
      have : o3.val.length = o3.length := rfl; omega))
    refine ⟨o4, ?_⟩
    unfold fictionet_proto_ip.icmp.write
    have hcc : fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8 = ok (.Ok ()) := by
      unfold fictionet_proto_ip.icmp.check_sent_code
      exact ite_eq_left_iff.mpr (fun h => absurd (le_refl 1#u8) h)
    have hcm : fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8) = ok (.Ok ()) := rfl
    have hsl : fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8) = ok (.Ok 8#usize) := rfl
    rw [show fictionet_proto_ip.icmp.kind_and_code (.V4TimeExceeded 1#u8) = ok (.V4, 11#u8, 1#u8) from rfl, bind_ok]
    change (do
      let r ← fictionet_proto_ip.icmp.check_sent_code .V4 11#u8 1#u8
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ => do
        let r1 ← fictionet_proto_ip.icmp.check_next_hop_mtu (.V4TimeExceeded 1#u8)
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | .Continue _ => do
          let r2 ← fictionet_proto_ip.icmp.sent_length (.V4TimeExceeded 1#u8)
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | .Continue val =>
            if Slice.len s2 < val then ok (core.result.Result.Err fictionet_proto_ip.icmp.Error.Length, s2)
            else do
              let out1 ← Slice.update s2 0#usize 11#u8
              let out2 ← Slice.update out1 1#usize 1#u8
              let out3 ← fictionet_proto_ip.icmp.put16 out2 2#usize 0#u16
              let out4 ← fictionet_proto_ip.icmp.put_fields (.V4TimeExceeded 1#u8) out3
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

/-- `v4::send`: builds an atomic (`DF=1, ID=0`) ICMPv4 message inside an IPv4 header
and queues it in `host.icmp`. Preserves `IpInv` on every branch and, whenever a
frame is queued, yields the exact `Ipv4Datagram` + `OwedFrameOk` + `Carries4`
(unconditionally via `firstHop4_of_hop4For`, with zero routing side-conditions). -/
theorem v4_send_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (from_ to_ : U32) (msg : fictionet_proto_ip.icmp.Message) (data : Slice U8)
    (x : Icmp4Message)
    (hmsg_ok : match msg with
      | .V4EchoReply e => x = .echoReply 0 e.identifier.bv e.sequence.bv (wire data.val)
      | .V4DestinationUnreachable code .Unused => (code.val = 2 ∨ code.val = 3) ∧
          x = .destinationUnreachable code.bv none (wire data.val)
      | .V4TimeExceeded code => code.val = 1 ∧ x = .timeExceeded code.bv (wire data.val)
      | _ => False)
    (hquote_ok : match msg with
      | .V4DestinationUnreachable _ _ | .V4TimeExceeded _ | .V4ParameterProblem _ _ =>
          (wire data.val).length ≥ 20 ∧ v4Version (wire data.val) = 4 ∧
          v4Ihl (wire data.val) ≥ 5 ∧ (wire data.val).length ≥ v4HeaderLen (wire data.val)
      | _ => True)
    (hfit_u32 : 28 + data.length ≤ Usize.max) :
    ∃ h', v4.send mem s.host (from_, to_) msg data = ok h' ∧
      h'.config = s.host.config ∧ h'.v4 = s.host.v4 ∧ h'.v4_len = s.host.v4_len ∧
      h'.v6 = s.host.v6 ∧ h'.v6_len = s.host.v6_len ∧ h'.last4 = s.host.last4 ∧
      h'.last6 = s.host.last6 ∧ h'.limit = s.host.limit ∧ h'.limit4 = s.host.limit4 ∧
      h'.now = s.host.now ∧ h'.payload_max = s.host.payload_max ∧
      h'.redirect4_src = s.host.redirect4_src ∧ h'.redirect4_dst = s.host.redirect4_dst ∧
      h'.redirect4_tos = s.host.redirect4_tos ∧ h'.redirect4_set = s.host.redirect4_set ∧
      h'.redirect4_gw = s.host.redirect4_gw ∧ h'.groups4_len = s.host.groups4_len ∧
      h'.groups6_len = s.host.groups6_len ∧ h'.groups4 = s.host.groups4 ∧
      h'.groups6 = s.host.groups6 ∧ h'.want_wake = s.host.want_wake ∧
      h'.icmp.count = s.host.icmp.count ∧
      (((c.mtu.val < 28 + data.length ∨
          hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = none ∨
          ¬ ReplyRoom s.host.icmp) ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' } q) ∨
       (∃ nh f out,
         28 + data.length ≤ c.mtu.val ∧
         hop4For c e4 (redirOf s.host) from_ to_ 0#u8 = some nh ∧
         s.host.icmp.len.val < s.host.icmp.count.val ∧
         Carries4 out f ∧
         Ipv4Whole out ∧
         out.header.ihl.toNat = 5 ∧
         out.header.tos.toNat = 0 ∧
         out.header.totalLength.toNat = 28 + data.length ∧
         out.header.identification.toNat = 0 ∧
         out.header.df = true ∧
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
         OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f ∧
         IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)))) := by
  obtain ⟨s4, hs4, hs4le, hs4eq⟩ := hinv.addr4
  obtain ⟨hmtu_lo, hmtu_hi⟩ := hostOf_mtu4_ge_576 hinv.cfgOk
  have hcfg : s.host.config = c := hinv.cfgEq
  have hadd_c : s.host.icmp.count.val + s.host.icmp.count.val ≤ Usize.max := hinv.icmpCountHalf
  have hhdr4 : v4.HEADER = 20#usize := by unfold v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN; rfl
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  have hstep_len : v4.HEADER + 8#usize = ok 28#usize := by
    rw [hhdr4]
    have h : 20#usize + 8#usize ⦃ x => x.val = 28 ⦄ := by step as ⟨x, hx⟩; exact hx
    obtain ⟨x, hx, hxv⟩ := ok_of_spec h
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hxv
  obtain ⟨lenU, hadd_len, hlenU_val⟩ := ok_of_spec
    (show 28#usize + Slice.len data ⦃ x => x.val = 28 + data.length ⦄ by
      step as ⟨x, hx⟩; rw [hx]; simp [Slice.len, Slice.length])
  have hv4_send_let : v4.send mem s.host (from_, to_) msg data = (do
      let i ← v4.HEADER + 8#usize
      let i1 := Slice.len data
      let length ← i + i1
      if length > s.host.config.mtu then ok s.host
      else
        let o ← Host.next_hop4_for mem s.host from_ to_ 0#u8
        match o with
        | none => ok s.host
        | some hop =>
          let (o1, slot_back) ← icmp.Icmp.reply_slot mem s.host.icmp
          match o1 with
          | none => let i2 := slot_back none; ok { s.host with icmp := i2 }
          | some place =>
            let i2 := Slice.len place
            if length > i2 then let i3 := slot_back o1; ok { s.host with icmp := i3 }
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
                | core.result.Result.Ok i3 =>
                  do
                  let b1 ← match i3.val with
                             | 8 => ok true
                             | _ => ok false
                  ok (b1, s3)
                | core.result.Result.Err _ => ok (false, s3)
              if b then
                let out2 := index_mut_back2 s4
                let (s5, index_mut_back3) ←
                  core.slice.index.Slice.index_mut
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out2
                    { start := v4.HEADER }
                let (_, s6) ← fictionet_proto_ip.icmp.seal4 s5
                let out3 := index_mut_back3 s6
                let (b1, out4) ←
                  fictionet_proto_ip.ipv4.write out3
                    { tos := 0#u8, identification := 0#u16,
                      dont_fragment := true, ttl := s.host.config.hop_limit,
                      protocol := v4.ICMP, source := from_, destination := to_ }
                if b1 then
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  let i4 ← icmp.Icmp.push mem i3 length hop
                  ok { s.host with icmp := i4 }
                else
                  let place1 := index_mut_back out4
                  let i3 := slot_back (some place1)
                  ok { s.host with icmp := i3 }
              else
                let out2 := index_mut_back2 s4
                let place1 := index_mut_back out2
                let i3 := slot_back (some place1)
                ok { s.host with icmp := i3 }) := rfl
  by_cases hgt_mtu : lenU > s.host.config.mtu
  · have hbig : c.mtu.val < 28 + data.length := by rw [hcfg] at hgt_mtu; scalar_tac
    refine ⟨s.host, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inl ⟨Or.inl hbig, hinv⟩⟩
    rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
    rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte]
  · have hle_mtu : 28 + data.length ≤ c.mtu.val := by rw [hcfg] at hgt_mtu; scalar_tac
    have hfit_sz : 28 + data.length ≤ s.host.icmp.size.val := Nat.le_trans hle_mtu hinv.icmpSize.1
    obtain ⟨hop, hhop, hhop_eq⟩ := ok_of_spec
      (next_hop4_for_spec mem s.host s4 hs4 hs4le hinv.defaults.2.1 from_ to_ 0#u8)
    rw [hcfg, hs4eq] at hhop_eq
    cases hcase : hop4For c e4 (redirOf s.host) from_ to_ 0#u8 with
    | none =>
      rw [hcase] at hhop_eq; simp only [Option.map_none] at hhop_eq; subst hhop_eq
      refine ⟨s.host, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Or.inl ⟨Or.inr (Or.inl rfl), hinv⟩⟩
      rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
      rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok]
    | some nh =>
      rw [hcase] at hhop_eq; simp only [Option.map_some] at hhop_eq; subst hhop_eq
      by_cases hfull : ¬ ReplyRoom s.host.icmp
      · obtain ⟨back, hslot, hback_eq⟩ :=
          reply_slot_none mem s.host.icmp q.owed hinv.owed hadd_c hfull
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with icmp := back none }
        have hh' : h' = s.host := by simp [h', hback_eq]
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } q := by
          rw [hh']; exact hinv
        refine ⟨h', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by simp [h', hback_eq],
          Or.inl ⟨Or.inr (Or.inr hfull), hinv'⟩⟩
        rw [hv4_send_let, hstep_len, bind_ok]; dsimp only
        rw [hadd_len, bind_ok]; simp only [hgt_mtu, ↓reduceIte, hhop, bind_ok, hslot]; rfl
      · have hroom : ReplyRoom s.host.icmp := not_not.mp hfull
        have hlt_c : s.host.icmp.len.val < s.host.icmp.count.val := hroom.lt
        obtain ⟨place, back, hslot0, hplen, hback_all⟩ :=
          slot_push mem hinv.memLaws s.host.icmp q.owed hinv.owed hadd_c hlt_c
        have hslot : icmp.Icmp.reply_slot mem s.host.icmp = ok (some place, back) := by
          rw [reply_slot_room mem s.host.icmp q.owed hinv.owed hadd_c hroom]; exact hslot0
        have hngt : ¬ (lenU > Slice.len place) := by
          have : (Slice.len place).val = s.host.icmp.size.val := by simpa [Slice.len, Slice.length] using hplen
          scalar_tac
        have hlen_le_pl : lenU.val ≤ place.length := by rw [hplen]; simpa [hlenU_val] using hfit_sz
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
        have hsd_eq_d : s_d.length = data.length := by rw [hsd_len, hout0_len, hlenU_val]; omega
        obtain ⟨sd1, hcopy, hsd1_eq⟩ := ok_of_spec (show
            core.slice.Slice.copy_from_slice core.marker.CopyU8 s_d data ⦃ s' => s'.val = data.val ⦄ by
          step as ⟨s', hs'⟩; rw [hs'])
        let out1 := back1 sd1
        have hout1_len : out1.length = 28 + data.length := by
          have : out1.val.length = out0.val.length := by
            simp [out1, hback1, hsd1_eq, List.length_setSlice!]
          simpa [Slice.length, hout0_len, hlenU_val] using this
        have hout1_drop28 : out1.val.drop 28 = data.val := by
          rw [show out1.val = out0.val.setSlice! 28 data.val by simp [out1, hback1, hsd1_eq]]
          have hl0 : out0.val.length = 28 + data.val.length := by
            simpa [Slice.length, hlenU_val] using hout0_len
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
            | V4TimeExceeded code => simp [IcmpWrite.fieldsOf, Wire.beBytes] at hnf; exact hnf
            | _ => simp at hmsg_ok
          | Err err =>
            exfalso
            obtain ⟨o', ho'⟩ := v4_icmp_write_ok msg s2 (by omega) (by
              cases msg with
              | V4EchoReply _ => trivial
              | V4DestinationUnreachable code mtu =>
                cases mtu with | Mtu _ => simp at hmsg_ok | Unused => exact hmsg_ok.1
              | V4TimeExceeded code => exact hmsg_ok.1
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
        let og4 : fictionet_proto_ip.ipv4.Outgoing :=
          { tos := 0#u8, identification := 0#u16, dont_fragment := true,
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
          | V4TimeExceeded code =>
            obtain ⟨_, hxe⟩ := hmsg_ok; subst hxe
            simpa [wire, hd8, hbv8] using henc_i
          | _ => simp at hmsg_ok
        let place1 := back0 out4
        have hplace1_len : place1.length = s.host.icmp.size.val := by
          have : place1.val.length = place.val.length := by simp [place1, hback0, List.length_setSlice!]
          simpa [Slice.length, hplen] using this
        have hplace1_take : place1.val.take lenU.val = out4.val := by
          rw [show place1.val = place.val.setSlice! 0 out4.val by simp [place1, hback0]]
          have hl4 : out4.val.length = lenU.val := by simpa [Slice.length, hlenU_val] using hlen4.trans hout3_len
          unfold List.setSlice!
          have hle_p : lenU.val ≤ place.val.length := hlen_le_pl
          simp only [Nat.zero_add, Nat.sub_zero, List.take_zero, List.nil_append, hl4, Nat.min_eq_left hle_p]
          rw [List.take_append_of_le_length (by simp [hl4]), List.take_take, Nat.min_self,
            List.take_of_length_le (by rw [hl4])]
        obtain ⟨_, _, _, _, _, hpush_fn⟩ := hback_all place1 hplace1_len
        obtain ⟨icmp', hpush, howes', hcnt_eq', hsz_eq'⟩ := hpush_fn lenU
          (.V4 (core.num.U32.to_be_bytes nh)) (by simpa [hlenU_val] using hfit_sz)
        have htake_eq : wire (place1.val.take lenU.val) = wire out4.val := by rw [hplace1_take]
        let f : StackBoundary.Frame := ⟨natBytes 4 nh.val, wire out4.val, 0⟩
        have hf_eq : (⟨addrOf (.V4 (core.num.U32.to_be_bytes nh)), wire (place1.val.take lenU.val), 0⟩ : StackBoundary.Frame) = f := by
          simp [f, addrOf, u32_to_be_bytes_wire, htake_eq]
        rw [hf_eq] at howes'
        have hf_len : f.bytes.length = 28 + data.length := by
          dsimp only [f]; rw [wire_length]; exact hlen4.trans hout3_len
        have hv4_all : byteAt f.bytes 0 / 16 = 4 := by
          have hv4_b : v4Version f.bytes = 4 := by
            by_contra hne
            have h1 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) out4.val).length ≥ 1 := by
              change f.bytes.length ≥ 1; omega
            exact henc4.1 .badVersion ⟨h1, hne⟩
          unfold v4Version at hv4_b; exact hv4_b
        have hnot6 : ¬ (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) := by
          rintro ⟨_, h6⟩; omega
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
        have howed_f : OwedFrameOk c e4 e6 g4 g6 (redirOf s.host) f := by
          unfold OwedFrameOk
          have hdec : decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = false :=
            decide_eq_false hnot6
          refine ⟨by omega, rfl,
            fun _ => ⟨⟨dg, by rw [← ipv4Meaning_sending_eq_recv_no_opts _ hhl_f]; exact henc4.2.2.2.2, hdf4, hmf4, hfo4⟩, hv4_all⟩,
            fun st hst => ?_⟩
          rw [hdec]; simp only [Bool.false_eq_true, ↓reduceIte, hkey4_f]
          have hfh := firstHop4_of_hop4For c e4 e6 g4 g6 (redirOf s.host) st hst from_ to_ 0#u8
          rw [hcase] at hfh
          exact hfh
        let h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe := { s.host with icmp := icmp' }
        have hinv' : IpInv mem c e4 e6 g4 g6 { s with host := h' } (q.owe q.paths (some f)) :=
          { hinv with
            owed := by simpa [State.owe, h'] using howes',
            icmpCountHalf := by simpa [h', hcnt_eq'] using hinv.icmpCountHalf,
            icmpSize := by simpa [h', hsz_eq'] using hinv.icmpSize,
            owedOk := by
              intro fr hfr
              simp only [State.owe, Option.toList_some, List.mem_append, List.mem_singleton] at hfr
              rcases hfr with hm | rfl
              · exact hinv.owedOk fr hm
              · exact howed_f
            frozen := hinv.frozen_of rfl rfl rfl (by simp [h', hcnt_eq']) rfl }
        have hcar4 : Carries4 dg f := ⟨henc4, by dsimp only [f]; rw [htos4]; rfl⟩
        have hwhole_dg : Ipv4Whole dg := ⟨hfo4, hmf4⟩
        have hsend_eq : v4.send mem s.host (from_, to_) msg data = ok h' := by
          have step_bind : ∀ {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β},
              x = ok a → f a = r → (do let y ← x; f y) = r := by
            intro _ _ x a f r hx hf; rw [hx, bind_ok, hf]
          rw [hv4_send_let]
          refine step_bind hstep_len ?_
          refine step_bind hadd_len ?_
          refine Eq.trans (ite_eq_right_iff.mpr (fun h => absurd h hgt_mtu)) ?_
          refine step_bind hhop ?_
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
        refine ⟨h', hsend_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by simpa [h'] using hcnt_eq',
          Or.inr ⟨nh, f, dg, hle_mtu, rfl, hlt_c, hcar4, hwhole_dg,
            hihl4, htos4,
            by rw [htot4, hout3_len], hid4, hdf4, hmf4, hfo4,
            httl4, hpr4,
            BitVec.eq_of_toNat_eq (by simpa using hsrc4),
            BitVec.eq_of_toNat_eq (by simpa using hdst4), hopts4, hx_eq,
            rfl, hf_len, rfl, howed_f, hinv'⟩⟩

/-! ## `v4.datagram`, `v4.quoted`, `v4.reply_target_forbidden`, `v4.on_arrival_net`, `v4.handle_redirect` -/

private theorem acquisition_meaning_fields (p : List UInt8) (d : Ipv4Datagram)
    (read : ipv4Meaning p = some d) :
    d.header.mf = v4MF p ∧
    d.header.fragmentOffset = BitVec.ofNat 13 (v4FragmentOffset p) ∧
    d.header.protocol = BitVec.ofNat 8 (v4Protocol p) ∧
    d.header.src = addr4 (source4 p) ∧ d.header.dst = addr4 (destination4 p) := by
  unfold ipv4Meaning at read
  dsimp only at read
  split at read
  · split at read
    · have eq := Option.some.inj read
      subst d
      simp [addr4, source4, destination4, beNat_slice4, v4Src, v4Dst]
    · cases read
  · cases read

theorem acceptedAcquiring4_not_addressed {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    ¬ Addressed4 cfg p link := by
  obtain ⟨hw, _, d, meaning, takes⟩ := accepted
  obtain ⟨_, _, _, _, dst⟩ := acquisition_meaning_fields p d meaning
  intro addressed
  have destined := ((addressed4_iff cfg p link hw.1).mp addressed).1
  rw [← dst] at destined
  exact takes.2.2.2.2.2.1 destined

theorem acceptedAcquiring4_whole {cfg : HostConfig} {mode : Bool}
    {p : List UInt8} {link : StackBoundary.LinkCast}
    (accepted : AcceptedAcquiring4 cfg mode p link true) :
    Whole4 p := by
  obtain ⟨_, _, d, meaning, takes⟩ := accepted
  obtain ⟨mf, offset, _, _, _⟩ := acquisition_meaning_fields p d meaning
  refine ⟨mf.symm.trans takes.2.2.2.1, ?_⟩
  have off := takes.2.2.2.2.1
  rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt] at off
  · exact off
  · unfold v4FragmentOffset
    exact Nat.mod_lt _ (by decide)

private theorem addr4_from_header (p : List UInt8) (i : Nat) (value : U32)
    (read : value.val = be32 p i) : addr4 (slice p i 4) = value.bv := by
  unfold addr4
  rw [beNat_slice4, ← read]
  apply BitVec.eq_of_toNat_eq
  simp [UScalar.bv_toNat, Nat.mod_eq_of_lt (u32_lt value)]

private theorem unicast_top_iff (a : BitVec 32) :
    a.toNat / 2 ^ 28 < 14 ↔
      ¬ v4IsLimitedBroadcast a ∧ ¬ v4IsMulticast a ∧ ¬ v4IsClassE a := by
  have bound := a.isLt
  simp only [v4IsLimitedBroadcast, v4IsMulticast, v4IsClassE]
  constructor
  · intro high
    refine ⟨by omega, by omega, fun ⟨last, _⟩ => by omega⟩
  · intro ⟨notBig, notGroup, notClassE⟩
    by_contra bad
    have last : a.toNat / 2 ^ 28 = 15 := by omega
    exact notClassE ⟨last, notBig⟩

private theorem acquisition_scan_iff (e4 : List Cidr4) (s d : U32) (cfg : HostConfig)
    (src : (hostAddresses cfg).directedBroadcast s.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = s.val)
    (dst : (hostAddresses cfg).directedBroadcast d.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = d.val) :
    e4.any (fun e => decide
      (e.«prefix».val < 31 ∧ ((directed e).toNat = s.val ∨ (directed e).toNat = d.val))) = false ↔
      ¬ (hostAddresses cfg).directedBroadcast s.bv ∧
      ¬ (hostAddresses cfg).directedBroadcast d.bv := by
  rw [src, dst]
  simp only [List.any_eq_false, decide_eq_true_eq]
  constructor
  · intro clear
    constructor
    · rintro ⟨e, mem, p, eq⟩
      exact clear e mem ⟨p, Or.inl eq⟩
    · rintro ⟨e, mem, p, eq⟩
      exact clear e mem ⟨p, Or.inr eq⟩
  · rintro ⟨left, right⟩ e mem
    rintro ⟨p, eq | eq⟩
    · exact left ⟨e, mem, p, eq⟩
    · exact right ⟨e, mem, p, eq⟩

/-- On the fallback after ordinary address classification, the native
acquisition decision is exactly the IPv4 acquisition rule. -/
theorem acquired4_accepted {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (acquiring : Bool) (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : List UInt8)
    (hw : WellFormed4 p) (clean : Clean4 p)
    (d : Ipv4Datagram) (meaning : ipv4Meaning p = some d)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) p (castOf link))
    (sourceVal : h.source.val = v4Src p) (destVal : h.destination.val = v4Dst p)
    (protocolVal : h.protocol.val = v4Protocol p) (more : h.more_fragments = v4MF p)
    (offsetVal : h.fragment_offset.val = v4FragmentOffset p) :
    v4.Host.acquired4 mem host h link ⦃ b =>
      b = true ↔ AcceptedAcquiring4 (hostOf c e4 e6 g4 g6) acquiring p (castOf link) true ⦄ := by
  rw [acquired4_gate mem host h link addresses read fits]
  simp only [WP.spec_ok, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', list]
  rw [← mode]
  let cfg := hostOf c e4 e6 g4 g6
  obtain ⟨modelMf, modelOffset, modelProtocol, modelSrc, modelDst⟩ :=
    acquisition_meaning_fields p d meaning
  have srcBits : addr4 (source4 p) = h.source.bv :=
    addr4_from_header p 12 h.source sourceVal
  have dstBits : addr4 (destination4 p) = h.destination.bv :=
    addr4_from_header p 16 h.destination destVal
  have proto : d.header.protocol.toNat = h.protocol.val := by
    rw [modelProtocol, ← protocolVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u8_lt h.protocol)]
  have off : d.header.fragmentOffset.toNat = h.fragment_offset.val := by
    rw [modelOffset, BitVec.toNat_ofNat, offsetVal]
    unfold v4FragmentOffset
    omega
  have sourceBc :
      (hostAddresses cfg).directedBroadcast h.source.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.source.val := by
    change cfg.broadcast4 (natBytes 4 h.source.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.source
  have destBc :
      (hostAddresses cfg).directedBroadcast h.destination.bv ↔
      ∃ e ∈ e4, e.«prefix».val < 31 ∧ (directed e).toNat = h.destination.val := by
    change cfg.broadcast4 (natBytes 4 h.destination.bv.toNat) = true ↔ _
    rw [UScalar.bv_toNat]
    exact broadcast4_hostOf_iff c e4 e6 g4 g6 h.destination
  have model : AcceptedAcquiring4 cfg acquiring p (castOf link) true ↔
      Ipv4AcquiringTakes (hostAddresses cfg) acquiring (decide (castOf link = .unicast)) d := by
    constructor
    · rintro ⟨_, _, d', read', take⟩
      have same := Option.some.inj (read'.symm.trans meaning)
      rw [same] at take
      exact take
    · exact fun take => ⟨hw, clean, d, meaning, take⟩
  have linkEq : castOf link = .unicast ↔ link = .Unicast := by cases link <;> simp [castOf]
  have forwardSrc :
      ¬ Ipv4SourceInvalid (hostAddresses cfg) true h.source.bv ↔
      h.source.val / 2 ^ 28 < 14 ∧ h.source.val / 2 ^ 24 ≠ 127 ∧
        ¬ (hostAddresses cfg).directedBroadcast h.source.bv := by
    simp only [Ipv4SourceInvalid, not_or, true_and, v4IsLoopback, UScalar.bv_toNat]
    rw [show h.source.val / 2 ^ 28 < 14 ↔ _ from unicast_top_iff h.source.bv]
    tauto
  change ((_ ∧ _) ↔ AcceptedAcquiring4 cfg acquiring p (castOf link) true)
  rw [model]
  unfold Ipv4AcquiringTakes
  simp only [decide_eq_true_eq, linkEq, proto, off, modelMf, ← more, modelSrc, modelDst,
    srcBits, dstBits, v4IsThisNetwork, v4IsLoopback, UScalar.bv_toNat, forwardSrc]
  change ((_ ∧
      e4.any (fun e => decide (e.«prefix».val < 31 ∧
        ((directed e).toNat = h.source.val ∨ (directed e).toNat = h.destination.val))) = false) ↔ _)
  rw [acquisition_scan_iff e4 h.source h.destination cfg sourceBc destBc]
  constructor
  · rintro ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, srcHi, srcLo⟩, noSrc, _⟩
    have sourceOk := forwardSrc.mpr ⟨srcHi, srcLo, noSrc⟩
    have notDest : ¬ Ipv4DestinedForHost (hostAddresses cfg) true h.destination.bv := by
      intro addressed
      apply ordinary
      apply (addressed4_iff cfg p (castOf link) hw.1).mpr
      rw [srcBits, dstBits]
      exact ⟨addressed, sourceOk, by rw [unit]; simp [castOf]⟩
    have ⟨limited, multicast, classE⟩ := (unicast_top_iff h.destination.bv).mp high
    exact ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, srcHi, srcLo, noSrc⟩
  · rintro ⟨enabled, unit, pr, mf, frag, notDest, network, loop, multicast, limited, classE, srcHi, srcLo, noSrc⟩
    have high := (unicast_top_iff h.destination.bv).mpr ⟨limited, multicast, classE⟩
    have noDst : ¬ (hostAddresses cfg).directedBroadcast h.destination.bv := by
      intro broadcast
      apply notDest
      refine ⟨?_, Or.inr (Or.inr (Or.inr (Or.inl broadcast)))⟩
      simpa only [v4IsLoopback, UScalar.bv_toNat, true_and] using loop
    exact ⟨⟨enabled, unit, pr, mf, frag, network, loop, high, srcHi, srcLo⟩, noSrc, noDst⟩

/-- Acquisition preserves the wire destination without supplying a local
specific address or permitting a reply. -/
theorem datagram_acquiring_native {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : fictionet_proto_ip.ipv4.Header)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8) :
    v4.datagram mem host h .Acquiring link pkt = ok
      { packet := pkt
        start := UScalar.cast .U32 h.header_len
        «end» := UScalar.cast .U32 h.total_len
        specific := .Acquiring
        link := link
        reply_allowed := false
        directed_broadcast := false
        source_directed_broadcast := false
        from_outside := true
        source_anycast := false } := by
  obtain ⟨_, hshift, _, _⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := h.source) (y := 24#i32) (by decide) (by decide))
  unfold v4.datagram v4.may_report4
  cases link <;> simp [hshift, lift]

private theorem datagram4_readback_fields (w : List UInt8) (hw : WellFormed4 w)
    (h : fictionet_proto_ip.ipv4.Header) (hhl : h.header_len.val = v4HeaderLen w)
    (htl : h.total_len.val = v4TotalLength w) :
    source4 (datagram4 w) = source4 w ∧ destination4 (datagram4 w) = destination4 w ∧
    slice (datagram4 w) (v4HeaderLen w) (v4TotalLength w - v4HeaderLen w) = payload4 w ∧
    passedOptions4 (datagram4 w) = passedOptions4 w ∧ v4Tos (datagram4 w) = v4Tos w ∧
    (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w ∧
    (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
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
  have hhl_u32 : (UScalar.cast .U32 h.header_len : U32).val = v4HeaderLen w := by
    rw [UScalar.cast_val_eq, hhl]; exact Nat.mod_eq_of_lt (by
      unfold v4HeaderLen; have : v4Ihl w < 16 := by unfold v4Ihl; omega
      change v4Ihl w * 4 < 4294967296; omega)
  have htl_u32 : (UScalar.cast .U32 h.total_len : U32).val = v4TotalLength w := by
    rw [UScalar.cast_val_eq, htl]; exact Nat.mod_eq_of_lt (by
      have := IpLayerWire.beNat_lt w 2 2; unfold v4TotalLength be16
      change beNat w 2 2 < 4294967296; omega)
  exact ⟨hsrc_w, hdst_w, hpay_w, hopt_w, htos_w, hhl_u32, htl_u32⟩

/-- An acquisition datagram is read with its original address in the IPv4
header and with no host-specific address. -/
theorem datagram_acquiring_readback {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (cfg : HostConfig)
    (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast)
    (pkt : Slice U8) (w : List UInt8) (interfaces : List (List UInt8))
    (hw : WellFormed4 w) (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (dest : (cfg.broadcast4 (destination4 w) || zero4 (destination4 w)) = false)
    (source : cfg.broadcast4 (source4 w) = false) :
    ∃ dg, v4.datagram mem host h .Acquiring link pkt = ok dg ∧ dg.packet = pkt ∧
      ReadDatagram4 dg { received4 cfg w (castOf link) none interfaces with replyAllowed := false } := by
  obtain ⟨hs, hd, hp, ho, ht, hstart, hend⟩ := datagram4_readback_fields w hw h hhl htl
  refine ⟨_, datagram_acquiring_native mem host h link pkt, rfl, ?_⟩
  unfold ReadDatagram4 received4
  exact ⟨by rw [hpkt, hs], by rw [hpkt, hd], rfl,
    by rw [hpkt, hstart, hend, hp], by rw [hpkt, ho], by rw [hpkt, ht],
    rfl, dest, rfl, source, rfl, rfl⟩

/-- An unaddressed IPv4 datagram reaches only the acquisition receiver. The
fallback leaves the host untouched and reports the formal receive result. -/
theorem acquired_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : fictionet_proto_ip.ipv4.Header)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok addresses)
    (fits : host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take host.v4_len.val = e4)
    (acquiring : Bool)
    (mode : acquiring = (match host.acquiring4 with | .No => false | .OnLink => true))
    (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken p = ok (some h))
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, v4.acquired mem host link p = ok a ∧
      Recv4WithAcquiring (hostOf c e4 e6 g4 g6) acquiring (wire p.val) (castOf link) u true ∧
      ((a = .Done ∧ u = .none) ∨
        ∃ up, a = .Up up ∧ ReadUp4 up (.upward u) ∧
          ∀ pr dg, up = .Upward (.Transport pr dg) →
            0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4) := by
  obtain ⟨r, run, valid⟩ := ok_of_spec (taken_spec p)
  rw [taken, Result.ok.injEq] at run
  subst r
  obtain ⟨hw, clean, _, ⟨d, meaning, _⟩, headerLen, totalLen, _, _, _, mf, fo, _, pr, src, dst⟩ := valid
  let w := wire p.val
  let cfg := hostOf c e4 e6 g4 g6
  change WellFormed4 w at hw
  change h.total_len.val = v4TotalLength w at totalLen
  have gate := acquired4_gate mem host h link addresses read fits
  have accept := acquired4_accepted mem host h c e4 e6 g4 g6 addresses read fits list acquiring
    mode link w hw clean d meaning ordinary src dst pr mf fo
  have ordinaryDrop : Recv4 cfg w (castOf link) .none true := fun a => ordinary a.1.2.2.1
  obtain ⟨yes, ran, accepted⟩ := ok_of_spec accept
  cases yes with
  | false =>
    refine ⟨.Done, .none, ?_, ⟨ordinaryDrop, fun accepts => ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    · simp [v4.acquired, taken, ran, bind_ok]
    · exact Bool.false_ne_true (accepted.mpr accepts.1)
  | true =>
    have takes := accepted.mp rfl
    rw [ran, Result.ok.injEq] at gate
    symm at gate
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', list] at gate
    obtain ⟨⟨_, _, udp, _, _, validDest, _, _, _, _⟩, scanClear⟩ := gate
    simp only [List.any_eq_false, acquisitionBroadcast, decide_eq_true_eq] at scanClear
    have slen : 20 ≤ w.length := hw.1
    have hdlen : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    have hslen : (source4 w).length = 4 := by simp [source4, slice]; omega
    have hdBits : addr4 (destination4 w) = h.destination.bv := addr4_from_header w 16 h.destination dst
    have hsBits : addr4 (source4 w) = h.source.bv := addr4_from_header w 12 h.source src
    have dstB : cfg.broadcast4 (destination4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) = true
      rw [← natBytes_addr4 _ hdlen, hdBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember ⟨short, Or.inr hit⟩
    have srcB : cfg.broadcast4 (source4 w) = false := by
      apply Bool.eq_false_iff.mpr
      change ¬ (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = true
      rw [← natBytes_addr4 _ hslen, hsBits, UScalar.bv_toNat, broadcast4_hostOf_iff]
      rintro ⟨e, isMember, short, hit⟩
      exact scanClear e isMember ⟨short, Or.inl hit⟩
    have notZero : zero4 (destination4 w) = false := by
      apply Bool.eq_false_iff.mpr
      intro zero
      change (destination4 w == [0, 0, 0, 0]) = true at zero
      have zeroBits : h.destination.bv = 0 := by
        rw [← hdBits, beq_iff_eq.mp zero]
        decide
      apply validDest
      have value := congrArg BitVec.toNat zeroBits
      rw [UScalar.bv_toNat] at value
      rw [value]
      decide
    obtain ⟨pkt, pktRun, pktVal, pktLen⟩ := ok_of_spec (show
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) p
          { «end» := h.total_len } ⦃ sl => sl.val = p.val.slice 0 h.total_len.val ∧ sl.length = h.total_len.val ⦄ by
      step as ⟨sl, hsl, hsll⟩
      · change h.total_len.val ≤ p.length
        rw [totalLen]
        exact hw.2.2.2.2.1.trans (wire_length p.val).le
      · exact ⟨hsl, hsll⟩)
    have pktWire : wire pkt.val = datagram4 w := by
      rw [pktVal, totalLen]; unfold datagram4; simp [List.slice, w, wire_take]
    let interfaces := e4.map (fun e => natBytes 4 e.address.val)
    have ifaceOk : InterfaceAddresses cfg false interfaces := by
      intro a
      simp only [Bool.false_eq_true, ↓reduceIte, cfg, interfaces, hostOf_local4,
        List.any_eq_true, List.mem_map, beq_iff_eq]
      exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
    obtain ⟨dg, dgRun, dgPkt, dgRead⟩ := datagram_acquiring_readback mem host cfg h link pkt w
      interfaces hw pktWire headerLen totalLen (by simp [dstB, notZero]) srcB
    have upper : cfg.upper4 17 = true := rfl
    let received := { received4 cfg w (castOf link) none interfaces with replyAllowed := false }
    refine ⟨.Up (.Upward (.Transport h.protocol dg)), .transport 17 received, ?_,
      Or.inr ⟨⟨takes, upper⟩, rfl, interfaces, ifaceOk, rfl⟩,
      Or.inr ⟨_, rfl, ⟨udp, dgRead⟩, ?_⟩⟩
    · unfold v4.acquired
      simp only [taken, bind_ok, ran, Bool.true_eq, ↓reduceIte]
      rw [pktRun, bind_ok, dgRun, bind_ok]
    · intro proto dat eq
      injection eq with eq
      injection eq with _ eq
      subst dat
      have minLen : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
      rw [dgPkt]
      refine ⟨by omega, ?_⟩
      rw [pktWire]
      unfold datagram4 byteAt
      rw [List.getElem?_take_of_lt (by omega)]
      exact hw.2.1

/-- The source-route scan answers for a datagram `v4.taken` accepted. -/
theorem source_route_of_taken (p : Slice U8) (h : fictionet_proto_ip.ipv4.Header)
    (taken : v4.taken p = ok (some h)) : ∃ b, v4.has_source_route h.header_len p = ok b := by
  obtain ⟨r, run, valid⟩ := ok_of_spec (taken_spec p)
  rw [taken] at run
  obtain rfl : some h = r := by simpa using run
  obtain ⟨wf, _, _, _, hhl, _⟩ := valid
  have hwl : (wire p.val).length = p.length := by simp [Slice.length]
  apply IpLayerSourceRoute.has_source_route_ok
  · rw [hhl]; unfold v4HeaderLen
    have := wf.2.2.2.1; have := wf.2.2.2.2.1; omega
  · rw [hhl]; unfold v4HeaderLen v4Ihl; omega

/-- IPv4 arrival leaves the state in place on the acquisition fallback and
logs its ordinary receive event. -/
theorem unaddressed4_arrive_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (h : fictionet_proto_ip.ipv4.Header)
    (q : Whole.State)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (addresses : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref s.host.v4 = ok addresses)
    (fits : s.host.v4_len.val ≤ addresses.length)
    (list : addresses.val.take s.host.v4_len.val = e4)
    (mode : q.acquiring4 = (match s.host.acquiring4 with | .No => false | .OnLink => true))
    (now : U64) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (taken : v4.taken p = ok (some h))
    (addressed : v4.Host.addressed4 mem s.host h.source h.destination link = ok .Not)
    (ordinary : ¬ Addressed4 (hostOf c e4 e6 g4 g6) (wire p.val) (castOf link)) :
    ∃ a u, v4.arrive mem s now link p = ok (a, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
        (.recv4 (wire p.val) (castOf link) u) q ∧
      ((a = .Done ∧ u = .none) ∨
        ∃ up, a = .Up up ∧ ReadUp4 up (.upward u) ∧
          ∀ pr dg, up = .Upward (.Transport pr dg) →
            0 < dg.packet.length ∧ byteAt (wire dg.packet.val) 0 / 16 = 4) := by
  let cfg := hostOf c e4 e6 g4 g6
  let w := wire p.val
  have receiveStep (u : FictionetSpec.Ip.Host.Upward)
      (recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) u true) :
      Whole.Step cfg ipChoices q (.recv4 w (castOf link) u) q :=
    ⟨recv, fun icmp => ordinary icmp.2.2.2.1,
      fun frag => absurd frag.2.2.1 ordinary, rfl⟩
  obtain ⟨routed, hroute⟩ := source_route_of_taken p h taken
  cases flag : s.host.acquiring4 with
  | No =>
    have modeOff : q.acquiring4 = false := by simpa only [flag] using mode
    have recv : Recv4WithAcquiring cfg q.acquiring4 w (castOf link) .none true := by
      rw [modeOff, recv4WithAcquiring_disabled]
      exact fun regular => ordinary regular.1.2.2.1
    refine ⟨.Done, .none, ?_, receiveStep .none recv, Or.inl ⟨rfl, rfl⟩⟩
    have unchanged : { s.host with acquiring4 := .No } = s.host := by rw [← flag]
    unfold v4.arrive
    cases routed with
    | true => simp only [taken, hroute, bind_ok, ↓reduceIte]
    | false =>
      simp only [taken, hroute, addressed, flag, bind_ok, Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
      change ok (fictionet_core.layer.Arrival.Done, { s with host := { s.host with acquiring4 := .No } }) = _
      rw [unchanged]
  | OnLink =>
    cases routed with
    | true =>
      -- The datagram carries a source route: `v4::arrive` drops it (Linux, `accept_source_route` 0).
      refine ⟨.Done, .none, ?_, receiveStep .none ?_, Or.inl ⟨rfl, rfl⟩⟩
      · unfold v4.arrive
        simp only [taken, hroute, bind_ok, ↓reduceIte]
      · -- NOT PROVED (false as typed): an acquisition datagram that carries a source route is
        -- dropped (native fix 077eec5862, the Linux way), but the spec's `Recv4WithAcquiring`
        -- delivers every accepted acquisition datagram (`AcceptedAcquiring4` has no source-route rule).
        -- NO CALL IN calls.md (2026-12-03): source-routed datagrams dropped (Linux accept_source_route 0, native 077eec5862); the spec's AcceptedAcquiring4 has no source-route rule. Under the owner's rule (prefer Linux) the spec would take the drop as a profile clause, but Fable did not rule on it: open.
        sorry
    | false =>
      obtain ⟨a, u, run, recv, result⟩ := acquired_spec mem s.host h c e4 e6 g4 g6
        addresses read fits list q.acquiring4 mode link p taken ordinary
      refine ⟨a, u, ?_, receiveStep u recv, result⟩
      have unchanged : { s.host with acquiring4 := .OnLink } = s.host := by rw [← flag]
      unfold v4.arrive
      simp only [taken, hroute, addressed, flag, bind_ok, Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
      change (v4.acquired mem { s.host with acquiring4 := .OnLink } link p >>= fun a' =>
        ok (a', { s with host := { s.host with acquiring4 := .OnLink } })) = _
      rw [unchanged, run, bind_tc_ok]

theorem datagram_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (link : fictionet_interface_packets.LinkCast) (pkt : Slice U8)
    (w : List UInt8) (hw : WellFormed4 w) (hwh : Whole4 w) (hp1 : v4Protocol w ≠ 1)
    (hpkt : wire pkt.val = datagram4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (hcast_ne : cast ≠ .Not) (hcast_acq : cast ≠ .Acquiring)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link))
    (hours : cast = .Ours ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsLocal4 e4 h.destination ∧ link ≠ .Broadcast)
    (hbc : cast = .Broadcast ↔ Addressed4 (hostOf c e4 e6 g4 g6) w (castOf link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    ∃ dg, v4.datagram mem host h cast link pkt = ok dg ∧
      dg.packet = pkt ∧ dg.link = link ∧
      ∃ spec interfaces, SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
        InterfaceAddresses (hostOf c e4 e6 g4 g6) false interfaces ∧
        ReadDatagram4 dg (received4 (hostOf c e4 e6 g4 g6) w (castOf link) spec interfaces) := by
  have hdir_nm : ∀ e ∈ e4, e.«prefix».val < 31 → (directed e).toNat ≠ 4294967295 :=
    fun e he hp => (hok.2.2.2.2.2.1 e he).2.2.2.2.1 hp
  have hgroup4_mc : ∀ d, IsGroup4 g4 d → d.val / 2 ^ 28 = 14 := by
    intro d hd; rcases hd with h1 | h2
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 d h2).1
  obtain ⟨hsrc_w, hdst_w, hpay_w, hopt_w, htos_w, hhl_u32, htl_u32⟩ :=
    datagram4_readback_fields w hw h hhl htl
  have htl_le : v4TotalLength w ≤ w.length := hw.2.2.2.2.1
  have h20_le : 20 ≤ v4TotalLength w := by have := hw.2.2.1; have := hw.2.2.2.1; omega
  have hhl_le : v4HeaderLen w ≤ v4TotalLength w := hw.2.2.2.1
  obtain ⟨mr, hmr, hmr_eq⟩ : ∃ mr, v4.may_report4 h.source cast link = ok mr ∧
      mr = mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) := by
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
    have hsh : singleHost4 (hostOf c e4 e6 g4 g6) (source4 w) = (s24 != 0#u32) := by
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
    have hmay_eq : mayReport4 (hostOf c e4 e6 g4 g6) w (castOf link) =
        (!(broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val)) &&
         !(multicast4 (natBytes 4 h.destination.val)) &&
         (castOf link != .broadcast) && (s24 != 0#u32)) := by
      unfold mayReport4
      rw [hsh, hdst_nb, show (v4Protocol w == 1) = false by simpa using hp1,
        show (v4FragmentOffset w == 0) = true by simpa using hwh.2]
      simp [Bool.and_assoc]
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, hnl⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      cases link with
      | Unicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Multicast => exact ⟨s24 != 0#u32, by simp [hs24], by rw [hmay_eq, hbf, hmf]; rfl⟩
      | Broadcast => exact absurd rfl hnl
    | Broadcast =>
      obtain ⟨_, hbi, _⟩ := hbc.mp rfl
      have hbt : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = true :=
        (broadcastTo4_hostOf_iff c e4 e6 g4 g6 h.destination).mpr hbi
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hbt]⟩
    | Multicast =>
      have hmt : multicast4 (natBytes 4 h.destination.val) = true := by
        have hd_dest := haddr.1
        rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
        have hnl : ¬ IsLocal4 e4 h.destination := by
          intro hl; by_cases hlb : link = .Broadcast
          · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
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
        · rw [multicast4_natBytes]; exact hgroup4_mc h.destination hm
      cases link <;> exact ⟨false, by simp [hs24], by simp [hmay_eq, hmt]⟩
  obtain ⟨sp, hsp, hspec_ok⟩ : ∃ sp, v4.specific mem host (match cast with | .Ours => true | _ => false) = ok sp ∧
      SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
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
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp only [Bool.false_eq_true, ↓reduceIte, hbf, hmf, Bool.or_self]
    | Broadcast | Multicast =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp rfl).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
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
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  let isBc : Bool := match cast with | .Broadcast => true | _ => false
  have hdir_eq : ((hostOf c e4 e6 g4 g6).broadcast4 (destination4 w) || zero4 (destination4 w)) =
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
    | Acquiring => exact absurd rfl hcast_acq
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp rfl
      obtain ⟨hnb, _, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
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
          intro hl; exact (local4_facts c e4 e6 g4 g6 hok h.destination hl).1 hb
        have := hbc.mpr ⟨haddr, hb, hnl⟩; cases this
      simp only [Bool.false_eq_true, false_and, iff_false, not_or]
      exact ⟨fun h => hnb (Or.inr (Or.inr h)), fun h => hnb (Or.inr (Or.inl h))⟩
  have hsdb : (hostOf c e4 e6 g4 g6).broadcast4 (source4 w) = false := by
    have hvs := haddr.2.1
    unfold validSource4 at hvs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvs
    exact hvs.1.1.1.2
  have hifaces : InterfaceAddresses (hostOf c e4 e6 g4 g6) false (e4.map (fun e => natBytes 4 e.address.val)) := by
    intro a; simp only [Bool.false_eq_true, ↓reduceIte, hostOf_local4, List.any_eq_true, List.mem_map, beq_iff_eq]
    exact ⟨fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩, fun ⟨e, he, ha⟩ => ⟨e, he, ha.symm⟩⟩
  let dg : fictionet_interface_datagrams.Datagram (Slice U8) :=
    { packet := pkt, start := UScalar.cast .U32 h.header_len, «end» := UScalar.cast .U32 h.total_len,
      specific := sp, link := link, reply_allowed := mr,
      directed_broadcast := (isBc && (h.destination != core.num.U32.MAX)),
      source_directed_broadcast := false, from_outside := true, source_anycast := false }
  refine ⟨dg, ?_, rfl, rfl, specOf (destination4 w) sp, e4.map (fun e => natBytes 4 e.address.val), hspec_ok, hifaces, ?_⟩
  · unfold v4.datagram
    cases cast with
    | Not => exact absurd rfl hcast_ne
    | Acquiring => exact absurd rfl hcast_acq
    | Ours | Broadcast | Multicast =>
      simp only [bind_ok, lift, hsp, hmr, dg, isBc, Bool.false_eq_true, ↓reduceIte]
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

theorem errorQuote4_icmp4Message_ne (m : Bytes)
    (h3 : byteAt m 0 ≠ 3) (h11 : byteAt m 0 ≠ 11) (h12 : byteAt m 0 ≠ 12) :
    errorQuote4 (icmp4Message m) = none := by
  unfold icmp4Message errorQuote4
  generalize byteAt m 0 = t at h3 h11 h12 ⊢
  match t with
  | 0 | 1 | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 13 | 14 | 15 | 16 | _ + 17 => rfl
  | 3 => exact absurd rfl h3
  | 11 => exact absurd rfl h11
  | 12 => exact absurd rfl h12

theorem icmp4Meaning_cases (m : Bytes) (x : Icmp4Message) (h : icmp4Meaning m = some x) :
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

/-- A delivered IPv4 quote names its quoted protocol. -/
theorem delivered4_some {q : Bytes} {pr : Nat} (h : deliveredQuotedProtocol4 q = some pr) :
    quotedProtocol q = some pr := by
  unfold deliveredQuotedProtocol4 at h
  cases hq : quotedProtocol q with
  | none => rw [hq] at h; cases h
  | some p =>
    rw [hq] at h
    by_cases he : quotedTransportEligible q p (v4HeaderLen q) = true
    · simp [Option.filter, he] at h; rw [h]
    · simp [Option.filter, he] at h

/-- A quote whose transport part is eligible is delivered under its quoted protocol. -/
private theorem delivered4_of_eligible {q : Bytes} {pr : Nat} (hq : quotedProtocol q = some pr)
    (he : quotedTransportEligible q pr (v4HeaderLen q) = true) : deliveredQuotedProtocol4 q = some pr := by
  unfold deliveredQuotedProtocol4; rw [hq]; simp [Option.filter, he]

/-- A TCP quote with fewer than eight octets after its header is not delivered. -/
private theorem delivered4_tcp_short {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hlt : i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = none := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  unfold deliveredQuotedProtocol4 quotedTransportEligible v4HeaderLen
  rw [hq, hp]
  have hn : ¬ (v4Ihl q * 4 + 8 ≤ q.length) := by omega
  simp [Option.filter, hn]

/-- A TCP quote with eight octets after its header is delivered. -/
private theorem delivered4_tcp_long {q : Bytes} {p len hdr i6 : Nat}
    (hq : quotedProtocol q = some p) (hp : p = 6) (hlen : len = q.length)
    (hhdr : hdr = min (v4Ihl q * 4) q.length) (hi6 : i6 = len - hdr) (hge : ¬ i6 < (8#usize : Usize).val) :
    deliveredQuotedProtocol4 q = some p := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible v4HeaderLen
  rw [hp]
  have hy : v4Ihl q * 4 + 8 ≤ q.length := by omega
  simp [hy]

/-- A quote of any protocol but TCP is delivered. -/
private theorem delivered4_not_tcp {q : Bytes} {p : Nat}
    (hq : quotedProtocol q = some p) (hp : p ≠ 6) : deliveredQuotedProtocol4 q = some p := by
  apply delivered4_of_eligible hq
  unfold quotedTransportEligible
  simp [hp]

theorem quoted_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (h : fictionet_proto_ip.ipv4.Header) (arrived : v4.Arrived) (d : Slice U8)
    (w : List UInt8) (hw_eq : w = wire d.val)
    (hw : WellFormed4 w)
    (hhl : h.header_len.val = v4HeaderLen w) (htl : h.total_len.val = v4TotalLength w)
    (httl : h.ttl.val = v4Ttl w) (hsrc : h.source.val = v4Src w) (hdst : h.destination.val = v4Dst w)
    (h8 : 8 ≤ (payload4 w).length)
    (hcast_ne : arrived.cast ≠ .Not)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link))
    (hours : arrived.cast = .Ours ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsLocal4 e4 h.destination ∧ arrived.link ≠ .Broadcast)
    (hbc : arrived.cast = .Broadcast ↔
      Addressed4 (hostOf c e4 e6 g4 g6) w (castOf arrived.link) ∧ IsBcast4 e4 h.destination ∧ ¬ IsLocal4 e4 h.destination) :
    v4.quoted mem host h arrived d ⦃ r =>
      let q := (payload4 w).drop 8
      match r with
      | none => ∀ pr, deliveredQuotedProtocol4 q = some pr → pr = 1
      | some up =>
          ∃ pr spec te,
            deliveredQuotedProtocol4 q = some pr ∧ pr ≠ 1 ∧
            SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
            (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te)) ∧
            ReadUp4 up (.upward (.error pr (error4 w spec q))) ⦄ := by
  have hgroup4_mc : ∀ x, IsGroup4 g4 x → x.val / 2 ^ 28 = 14 := by
    intro x hx; rcases hx with h1 | h2
    · omega
    · exact (hok.2.2.2.2.2.2.2.1 x h2).1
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
  have hqs_wlen : ((payload4 w).drop 8).length = qs.length := by rw [← hqs_w, wire_length]
  by_cases hlt20 : Slice.len qs < 20#usize
  · simp only [hlt20, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    have hq20 : ((payload4 w).drop 8).length < 20 := by
      have : qs.length < 20 := by scalar_tac
      omega
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · omega
  simp only [hlt20, ↓reduceIte]
  have hq20 : 20 ≤ qs.length := by scalar_tac
  step with Slice.index_usize_spec qs 0#usize (by scalar_tac) as ⟨b0, hb0⟩
  have hb0_w : byteAt ((payload4 w).drop 8) 0 = b0.val := by
    rw [← hqs_w, byteAt_wire qs.val 0 (by simpa [Slice.length] using (by omega : 0 < qs.length)), hb0]
  step as ⟨ver, hver, _⟩
  have hver_w : ver.val = v4Version ((payload4 w).drop 8) := by
    rw [hver, Nat.shiftRight_eq_div_pow]; unfold v4Version; rw [hb0_w]
  simp only [lift, bind_ok]
  have hihl_w : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val = v4Ihl ((payload4 w).drop 8) := by
    rw [U8.cast_Usize_val_eq, UScalar.val_and, show (15#u8 : U8).val = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]; unfold v4Ihl; rw [hb0_w]
  by_cases hbad_vh : ((ver != 4#u8) || (UScalar.cast .Usize (b0 &&& 15#u8) < 5#usize)) = true
  · simp only [hbad_vh, ↓reduceIte, WP.spec_ok]
    intro pr hqp
    replace hqp := delivered4_some hqp
    unfold quotedProtocol at hqp
    split_ifs at hqp with hc
    · exfalso
      rw [Bool.or_eq_true] at hbad_vh
      rcases hbad_vh with hv | hi
      · have hne : ver.val ≠ 4 := by
          intro he; have : ver = 4#u8 := UScalar.eq_of_val_eq he; simp [this] at hv
        exact hne (hver_w.trans hc.2.1)
      · have hlt5 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by scalar_tac
        rw [hihl_w] at hlt5; omega
  simp only [hbad_vh, Bool.false_eq_true, ↓reduceIte]
  rw [Bool.or_eq_true, not_or] at hbad_vh
  have hv4_q : v4Version ((payload4 w).drop 8) = 4 := by
    have : ver = 4#u8 := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hbad_vh.1)
    rw [← hver_w, this]; rfl
  have hihl5_q : 5 ≤ v4Ihl ((payload4 w).drop 8) := by
    have : ¬ (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 5 := by
      intro hlt; exact hbad_vh.2 (by scalar_tac)
    rw [← hihl_w]; omega
  step with Slice.index_usize_spec qs 9#usize (by scalar_tac) as ⟨proto, hproto⟩
  have hproto_w : v4Protocol ((payload4 w).drop 8) = proto.val := by
    unfold v4Protocol
    rw [← hqs_w, byteAt_wire qs.val 9 (by simpa [Slice.length] using (by omega : 9 < qs.length)), hproto]
  have hqp : quotedProtocol ((payload4 w).drop 8) = some proto.val := by
    unfold quotedProtocol
    have hc : ((payload4 w).drop 8).length ≥ 20 ∧ v4Version ((payload4 w).drop 8) = 4 ∧
        v4Ihl ((payload4 w).drop 8) ≥ 5 := ⟨by omega, hv4_q, hihl5_q⟩
    simp only [hc, and_self, ↓reduceIte, hproto_w]
  have hicmp_n : v4.ICMP = 1#u8 := by unfold v4.ICMP; rfl
  by_cases hp1 : proto = v4.ICMP
  · simp only [hp1, ↓reduceIte, WP.spec_ok]
    intro pr hqp'
    replace hqp' := delivered4_some hqp'
    rw [hqp] at hqp'; injection hqp' with hpr
    rw [← hpr, hp1, hicmp_n]; rfl
  simp only [hp1, ↓reduceIte]
  have hp1_ne : proto.val ≠ 1 := fun he => hp1 (UScalar.eq_of_val_eq (by rw [he, hicmp_n]; rfl))
  have hihl_lt16 : (UScalar.cast .Usize (b0 &&& 15#u8) : Usize).val < 16 := by
    rw [hihl_w]; unfold v4Ihl; have := Ipv4Decode.byteAt_lt ((payload4 w).drop 8) 0; omega
  obtain ⟨raw_hdr, hraw_op, hraw_v⟩ := ok_of_spec (Usize.mul_spec (x := UScalar.cast .Usize (b0 &&& 15#u8)) (y := 4#usize) (by scalar_tac))
  rw [hraw_op, bind_ok]
  have hraw_eq : raw_hdr.val = v4Ihl ((payload4 w).drop 8) * 4 := by
    rw [hraw_v, hihl_w]; rfl
  let hdrU : Usize := if raw_hdr < Slice.len qs then raw_hdr else Slice.len qs
  have hhdr_op : (if raw_hdr < Slice.len qs then ok raw_hdr else ok (Slice.len qs)) = ok hdrU := by
    dsimp only [hdrU]; split_ifs <;> rfl
  have hhdr_v : hdrU.val = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
    dsimp only [hdrU]; split_ifs with hlt
    · have : raw_hdr.val < qs.length := by scalar_tac
      omega
    · have : qs.length ≤ raw_hdr.val := by scalar_tac
      have hlen_qs : (Slice.len qs).val = qs.length := rfl
      omega
  rw [hhdr_op, bind_ok]
  have h20 : 20 ≤ w.length := hw.1
  have hhl_ge20 : 20 ≤ h.header_len.val := by
    rw [hhl]; unfold v4HeaderLen; have := hw.2.2.1; omega
  have htl_lt : h.total_len.val < 65536 := by
    rw [htl]; unfold v4TotalLength be16; exact beNat_lt w 2 2
  have hi2_le : i8.val + hdrU.val ≤ h.total_len.val := by omega
  obtain ⟨hs_pkt, hpkt_op, hpkt_eq, hpkt_len⟩ := ok_of_spec (show
      core.slice.index.SliceIndexRangeToUsizeSlice.index
        { «end» := h.total_len } d ⦃ s => s.val = d.val.slice 0 h.total_len.val ∧ s.length = h.total_len.val ⦄ by
    step as ⟨s, hs, hsl⟩; exact ⟨hs, hsl⟩)
  obtain ⟨i2, hi2_op, hi2_v⟩ := ok_of_spec (Usize.add_spec (x := i8) (y := hdrU) (by scalar_tac))
  have hcast_u32 : ∀ (u : Usize), u.val < 65536 → (UScalar.cast .U32 u : U32).val = u.val := by
    intro u hu
    rw [UScalar.cast_val_eq]
    have : (65536 : Nat) ≤ 2 ^ UScalarTy.U32.numBits := by decide
    exact Nat.mod_eq_of_lt (by omega)
  have hi1_v : (UScalar.cast .U32 h.header_len : U32).val = h.header_len.val := hcast_u32 h.header_len (by omega)
  have hi3_v : (UScalar.cast .U32 i2 : U32).val = i2.val := hcast_u32 i2 (by omega)
  have hi4_v : (UScalar.cast .U32 h.total_len : U32).val = h.total_len.val := hcast_u32 h.total_len htl_lt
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
  obtain ⟨sp, hsp_eval, hsp_ok⟩ :
      ∃ sp : fictionet_interface_datagrams.Specific,
        (do
          let b ← match arrived.cast with | .Ours => ok true | _ => ok false
          v4.specific mem host b) = ok sp ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) (specOf (destination4 w) sp) := by
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours =>
      obtain ⟨_, hloc, _⟩ := hours.mp hcc
      obtain ⟨hnb, hlt14, _, _⟩ := local4_facts c e4 e6 g4 g6 hok h.destination hloc
      refine ⟨.Destination, by unfold v4.specific; simp, ?_⟩
      unfold SpecDest specOf
      rw [hdst_nb]
      have hbf : broadcastTo4 (hostOf c e4 e6 g4 g6) (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, broadcastTo4_hostOf_iff]; exact hnb)
      have hmf : multicast4 (natBytes 4 h.destination.val) = false :=
        Bool.eq_false_iff.mpr (by rw [ne_eq, multicast4_natBytes]; omega)
      simp [hbf, hmf]
    | Broadcast | Multicast | Acquiring =>
      have hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true := by
        rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes]
        first
        | exact Or.inl (hbc.mp hcc).2.1
        | (have hd_dest := haddr.1
           rw [hdst_nb, destined4_hostOf_iff c e4 e6 g4 g6 hok] at hd_dest
           have hnl : ¬ IsLocal4 e4 h.destination := by
             intro hl; by_cases hlb : arrived.link = .Broadcast
             · have hlt := local4_facts c e4 e6 g4 g6 hok h.destination hl
               have := haddr.2.2 (by rw [hlb]; rfl)
               rw [hdst_nb, Bool.or_eq_true, broadcastTo4_hostOf_iff, multicast4_natBytes] at this
               rcases this with h1 | h2 <;> [exact hlt.1 h1; omega]
             · have := hours.mpr ⟨haddr, hl, hlb⟩; rw [hcc] at this; cases this
           have hnb : ¬ IsBcast4 e4 h.destination := by
             intro hb; have := hbc.mpr ⟨haddr, hb, hnl⟩; rw [hcc] at this; cases this
           rcases hd_dest.2 with hl | hb | hm
           · exact absurd hl hnl
           · exact absurd hb hnb
           · right; exact hgroup4_mc h.destination hm)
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
        simp [hostOf, RfcFormIpReading.ipHostOf, he4_nil]
  have hsrc_w' : source4 (wire hs_pkt.val) = source4 w := by
    rw [hpkt_w]; unfold source4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hdst_w' : destination4 (wire hs_pkt.val) = destination4 w := by
    rw [hpkt_w]; unfold destination4 slice; rw [List.drop_take, List.take_take]; congr 1; omega
  have hb0_w' : byteAt (wire hs_pkt.val) 0 / 16 = 4 := by
    rw [hpkt_w]; unfold byteAt; rw [List.getElem?_take_of_lt (by omega)]; exact hw.2.1
  have hhdr_w' : slice (wire hs_pkt.val) 0 h.header_len.val = header4 w := by
    rw [hpkt_w]; unfold header4 slice; rw [List.drop_zero, List.take_take, hhl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpay_w' : slice (wire hs_pkt.val) h.header_len.val (h.total_len.val - h.header_len.val) = payload4 w := by
    rw [hpkt_w]; unfold payload4 slice; rw [List.drop_take, List.take_take, hhl, htl]
    unfold v4HeaderLen at hhl_tl ⊢; congr 1; omega
  have hpkt_wlen : (wire hs_pkt.val).length = h.total_len.val := by rw [wire_length]; exact hpkt_len
  have hpay_drop : (wire hs_pkt.val).drop h.header_len.val = payload4 w := by
    rw [← hpay_w']; unfold slice; rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen])]
  have hoh_w' : slice (wire hs_pkt.val) (h.header_len.val + 8) (i2.val - (h.header_len.val + 8)) =
      ((payload4 w).drop 8).take (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hlen_sub : i2.val - (h.header_len.val + 8) = min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]; omega
    unfold slice
    rw [hlen_sub, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (le_refl _), List.take_of_length_le (by omega)]
  have hqd_w' : slice (wire hs_pkt.val) i2.val (h.total_len.val - i2.val) =
      ((payload4 w).drop 8).drop (v4Ihl ((payload4 w).drop 8) * 4) := by
    have hi2_eq : i2.val = h.header_len.val + 8 + min (v4Ihl ((payload4 w).drop 8) * 4) ((payload4 w).drop 8).length := by
      rw [hi2_v, hi8, hhdr_v]
    unfold slice
    rw [List.take_of_length_le (by rw [List.length_drop, hpkt_wlen]), hi2_eq, ← List.drop_drop, ← List.drop_drop, hpay_drop]
    by_cases hle : v4Ihl ((payload4 w).drop 8) * 4 ≤ ((payload4 w).drop 8).length
    · rw [Nat.min_eq_left hle]
    · rw [Nat.min_eq_right (by omega), List.drop_of_length_le (le_refl _), List.drop_of_length_le (by omega)]
  have hfinish : ∀ sp' : fictionet_interface_datagrams.Specific, sp' = sp →
      deliveredQuotedProtocol4 ((payload4 w).drop 8) = some proto.val →
      let te : fictionet_interface_datagrams.Errored (Slice U8) :=
        { packet := hs_pkt,
          start := UScalar.cast .U32 h.header_len,
          upper := UScalar.cast .U32 i2,
          «end» := UScalar.cast .U32 h.total_len,
          protocol := proto,
          hop_limit := h.ttl,
          fragment_header := false,
          specific := sp' }
      let up : fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)) :=
        .Upward (.Error proto te)
      (∃ pr spec te',
        deliveredQuotedProtocol4 ((payload4 w).drop 8) = some pr ∧ pr ≠ 1 ∧
        SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
        (∃ pr8 : U8, pr8.val = pr ∧ up = .Upward (.Error pr8 te')) ∧
        ReadUp4 up (.upward (.error pr (error4 w spec ((payload4 w).drop 8))))) := by
    intro sp' hsp' hdq
    subst hsp'
    refine ⟨proto.val, specOf (destination4 w) sp', _, hdq, hp1_ne, hsp_ok, ⟨proto, rfl, rfl⟩, rfl, ?_⟩
    unfold ReadError4 error4 control4
    dsimp only
    rw [hi1_v, hi3_v, hi4_v, hpkt_len, hsrc_w', hdst_w', hhdr_w', hpay_w', hoh_w', hqd_w']
    exact ⟨hhl_ge20, by omega, by omega, rfl, hb0_w', rfl, rfl, rfl, httl.symm, rfl,
      rfl, rfl, rfl, hproto_w, rfl, rfl, rfl⟩
  have hp6 : (fictionet_proto_ip.ip.protocol.TCP : U8).val = 6 := by
    unfold fictionet_proto_ip.ip.protocol.TCP; rfl
  have hlq : (Slice.len qs).val = ((payload4 w).drop 8).length := by rw [hqs_wlen]; rfl
  have hhdr_le : hdrU.val ≤ (Slice.len qs).val := by rw [hlq, hhdr_v]; omega
  by_cases htcp : proto = fictionet_proto_ip.ip.protocol.TCP
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = True := eq_true htcp
    simp only [htcp', ↓reduceIte]
    have hpv : proto.val = 6 := by rw [htcp, hp6]
    obtain ⟨i6, hi6_op, hi6_v, _⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len qs) (y := hdrU) hhdr_le)
    rw [hi6_op, bind_ok]
    by_cases hlt8 : i6 < 8#usize
    · have hlt8' : (i6 < 8#usize) = True := eq_true hlt8
      simp only [hlt8', ↓reduceIte, WP.spec_ok]
      intro pr hdq
      rw [delivered4_tcp_short hqp hpv hlq hhdr_v hi6_v hlt8] at hdq
      cases hdq
    · have hlt8' : (i6 < 8#usize) = False := eq_false hlt8
      simp only [hlt8', ↓reduceIte]
      rw [hpkt_op, bind_ok, hi2_op, bind_ok]
      have hdq := delivered4_tcp_long hqp hpv hlq hhdr_v hi6_v hlt8
      cases hcc : arrived.cast with
      | Not => exact absurd hcc hcast_ne
      | Ours | Broadcast | Multicast | Acquiring =>
        rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
        simp only [bind_ok, hsp_eval, WP.spec_ok]
        exact hfinish sp rfl hdq
  · have htcp' : (proto = fictionet_proto_ip.ip.protocol.TCP) = False := eq_false htcp
    simp only [htcp', ↓reduceIte]
    rw [hpkt_op, bind_ok, hi2_op, bind_ok]
    have hdq := delivered4_not_tcp hqp (fun h6 => htcp (UScalar.eq_of_val_eq (by rw [h6, hp6])))
    cases hcc : arrived.cast with
    | Not => exact absurd hcc hcast_ne
    | Ours | Broadcast | Multicast | Acquiring =>
      rw [hcc] at hsp_eval; simp only [bind_ok] at hsp_eval
      simp only [bind_ok, hsp_eval, WP.spec_ok]
      exact hfinish sp rfl hdq

/-! ## `v4.reply_target_forbidden`, `v4.on_arrival_net`, and `v4.handle_redirect` -/

private theorem reply_target_forbidden_loop_spec (len : Usize) (target : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (bad : Bool), len.val - k.val ≤ n →
      v4.reply_target_forbidden_loop len target s k bad ⦃ b =>
        b = (bad || ((s.val.take len.val).drop k.val).any
          (fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k bad hk
    rw [v4.reply_target_forbidden_loop]
    cases bad with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with broadcast_of_spec e as ⟨ob, hob⟩
        cases ob with
        | none =>
          simp only [bind_ok]
          step as ⟨at1, hat1⟩
          apply WP.spec_mono (ih at1 false (by omega))
          intro b hb
          rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hob]
        | some b0 =>
          obtain ⟨hp, hbv⟩ := hob
          by_cases hbe : b0 = target
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 true (by omega))
            intro b hb
            have hdir : (directed e).toNat = target.val := by rw [← hbv, hbe]; rfl
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
          · simp only [hbe, ↓reduceIte, bind_ok]
            step as ⟨at1, hat1⟩
            apply WP.spec_mono (ih at1 false (by omega))
            intro b hb
            have hdir : (directed e).toNat ≠ target.val := fun h =>
              hbe (UScalar.eq_of_val_eq (by change b0.bv.toNat = target.val; rw [hbv]; exact h))
            rw [hb, hdrop, List.any_cons, ← he, hat1]; simp [hp, hdir]
      · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem reply_target_forbidden_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (target : U32) :
    v4.reply_target_forbidden mem host target ⦃ b =>
      b = true ↔ v4ReplyTargetForbidden (hostAddresses (hostOf c e4 e6 g4 g6)) target.bv ⦄ := by
  unfold v4.reply_target_forbidden
  step as ⟨i24, hi24, _⟩
  step as ⟨i28, hi28, _⟩
  have h24 : i24.val = target.val / 2 ^ 24 := by rw [hi24, Nat.shiftRight_eq_div_pow]
  have h28 : i28.val = target.val / 2 ^ 28 := by rw [hi28, Nat.shiftRight_eq_div_pow]
  have hlt32 := u32_lt target
  have hdir_iff : (e4.any fun e => decide (e.«prefix».val < 31 ∧ (directed e).toNat = target.val)) = true ↔
      (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast target.bv := by
    show _ ↔ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 target.val) = true
    rw [broadcast4_hostOf_iff, List.any_eq_true]
    simp only [decide_eq_true_eq]
  by_cases hhi : (((i24 = 0#u32) || (i24 = 127#u32)) || (i28 >= 14#u32)) = true
  · simp only [hhi, ↓reduceIte, WP.spec_ok, true_iff]
    unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
    simp only [UScalar.bv_toNat]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hhi
    rcases hhi with (h0 | h127) | h14
    · left; have : i24.val = 0 := by rw [h0]; rfl
      omega
    · right; left; have : i24.val = 127 := by rw [h127]; rfl
      omega
    · have : 14 ≤ i28.val := by scalar_tac
      by_cases hm : target.val / 2 ^ 28 = 14
      · right; right; right; right; left; omega
      · by_cases hlim : target.val = 4294967295
        · right; right; left; exact hlim
        · right; right; right; right; right
          have : target.val / 2 ^ 28 < 16 := by omega
          exact ⟨by omega, hlim⟩
  · simp only [hhi, Bool.false_eq_true, ↓reduceIte, hs4, bind_ok]
    simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hhi
    have hne0 : target.val / 2 ^ 24 ≠ 0 := fun h => hhi.1.1 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hne127 : target.val / 2 ^ 24 ≠ 127 := fun h => hhi.1.2 (UScalar.eq_of_val_eq (by rw [h24, h]; rfl))
    have hlt14 : target.val / 2 ^ 28 < 14 := by
      have : ¬ 14 ≤ i28.val := fun h => hhi.2 (by scalar_tac)
      omega
    have hloop := reply_target_forbidden_loop_spec host.v4_len target s4 hs4le host.v4_len.val 0#usize false (by simp)
    apply WP.spec_mono hloop
    intro b hb
    rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl]; simp only [List.drop_zero, Bool.false_or, hdir_iff]
    constructor
    · intro h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · unfold v4ReplyTargetForbidden v4IsThisNetwork v4IsLoopback v4IsLimitedBroadcast v4IsMulticast v4IsClassE
      simp only [UScalar.bv_toNat]
      rintro (h | h | h | h | h | h)
      · omega
      · omega
      · omega
      · exact h
      · omega
      · omega

private theorem on_arrival_net_loop_spec (len : Usize) (gw : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.on_arrival_net_loop len gw s k hit ⦃ b =>
        b = (hit || ((s.val.take len.val).drop k.val).any
          (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val)))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge, Bool.false_and, ↓reduceIte, WP.spec_ok]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.not_false, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with mask4_spec e.«prefix» as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have heq_iff : ((e.address &&& m) = (gw &&& m)) ↔
            (e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val) := by
          constructor
          · intro h; rw [← hm]; exact congrArg UScalar.bv h
          · intro h; exact UScalar.eq_of_val_eq (by show (e.address &&& m).bv.toNat = (gw &&& m).bv.toNat; simpa [UScalar.bv_and, hm] using congrArg BitVec.toNat h)
        let hit1 : Bool := decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val))
        have hite : (if (e.address &&& m) = (gw &&& m) then ok true else ok false) = ok hit1 := by
          by_cases h1 : (e.address &&& m) = (gw &&& m)
          · simp [h1, hit1, heq_iff.mp h1]
          · simp [h1, hit1, mt heq_iff.mpr h1]
        rw [hite, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 hit1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← he, hat1]
        simp [hit1]
      · simp only [hlt, Bool.not_false, Bool.false_and, ↓reduceIte, WP.spec_ok]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem on_arrival_net_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (s4 : Slice Cidr4)
    (hs4 : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (hs4le : host.v4_len.val ≤ s4.length) (hs4eq : s4.val.take host.v4_len.val = e4)
    (gw : U32) :
    v4.on_arrival_net mem host gw ⦃ b =>
      b = false → ¬ ∃ l, (hostOf c e4 e6 g4 g6).local4 l = true ∧
        sameNet4 (hostOf c e4 e6 g4 g6) l (natBytes 4 gw.val) = true ⦄ := by
  unfold v4.on_arrival_net
  rw [hs4, bind_ok]
  have hloop := on_arrival_net_loop_spec host.v4_len gw s4 hs4le host.v4_len.val 0#usize false (by simp)
  apply WP.spec_mono hloop
  intro b hb hbf
  rw [hb, hs4eq, show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Bool.false_or] at hbf
  rintro ⟨l, hloc, hsame⟩
  rw [hostOf_local4, List.any_eq_true] at hloc
  obtain ⟨e, he, hle_eq⟩ := hloc
  simp only [beq_iff_eq] at hle_eq
  subst l
  unfold sameNet4 at hsame
  rw [hostOf_mask4] at hsame
  cases hf : e4.find? (fun x => natBytes 4 e.address.val == natBytes 4 x.address.val) with
  | none =>
    have := List.find?_eq_none.mp hf e he
    simp at this
  | some e' =>
    rw [hf] at hsame
    have he'_mem : e' ∈ e4 := List.mem_of_find?_eq_some hf
    have he'_eq : natBytes 4 e.address.val = natBytes 4 e'.address.val := by
      simpa [beq_iff_eq] using List.find?_some hf
    have haddr_eq : e.address = e'.address := UScalar.eq_of_val_eq
      (natBytes4_inj _ _ (u32_lt _) (u32_lt _) he'_eq)
    have hhit : e4.any (fun x => decide ((x.address.bv &&& maskOf x.«prefix».val) = (gw.bv &&& maskOf x.«prefix».val))) = true := by
      rw [List.any_eq_true]
      refine ⟨e', he'_mem, decide_eq_true ?_⟩
      simp only [beq_iff_eq] at hsame
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat, ← haddr_eq]
      have hb1 : be32 (natBytes 4 gw.val) 0 = gw.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt gw)
      have hb2 : be32 (natBytes 4 e.address.val) 0 = e.address.val := by
        unfold be32; rw [beNat_natBytes]; exact Nat.mod_eq_of_lt (u32_lt e.address)
      rw [hb1, hb2] at hsame
      exact hsame.symm
    rw [hhit] at hbf; cases hbf

/-- Under `PathsInv c redir st`, `FirstHop` on any IPv4 `PathKey` is uniquely
determined by `hop4For c e4 redir`. -/
theorem firstHop4_iff_hop4For (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (redir : Option (U32 × U32 × U8 × U32)) (st : HostPaths)
    (hp : PathsInv c redir st) (src dst : U32) (tos : U8) (hop : List UInt8) :
    FirstHop (hostOf c e4 e6 g4 g6) st ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ hop ↔
      ∃ y, hop4For c e4 redir src dst tos = some y ∧ hop = natBytes 4 y.val := by
  constructor
  · intro hfh
    have hdir_eq : direct (hostOf c e4 e6 g4 g6) false (natBytes 4 src.val) (natBytes 4 dst.val) =
        direct4 (hostOf c e4 [] [] []) (natBytes 4 src.val) (natBytes 4 dst.val) := by
      simp only [direct]; exact direct4_indep c e4 e6 g4 g6 _ _
    obtain ⟨hfl, _, hrt, hred⟩ := hp
    cases hfh with
    | onLink hhere =>
      rw [hdir_eq] at hhere
      exact ⟨dst, by unfold hop4For; simp [hhere], rfl⟩
    | cached e hrem hfound _ =>
      rw [hdir_eq] at hrem
      have he_mem : e ∈ st.routes := List.mem_of_find?_eq_some hfound
      have he_key : e.key = ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
        have := List.find?_some hfound
        simpa [HostPaths.route, beq_iff_eq] using this
      have hre := (hrt e he_mem).2 (by rw [he_key])
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none =>
        rcases hre with ⟨_, _, _, _, hc, _⟩ | ⟨hgnz, hgw⟩
        · rw [hro] at hc; cases hc
        · exact ⟨c.gateway4, by simp [hgnz], hgw⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          rw [hfr.2] at hfound; injection hfound with heq; subst heq
          exact ⟨rg, by simp, rfl⟩
        · rcases hre with ⟨rs', rd', rt', rg', hsome, hkeq, _⟩ | ⟨hgnz, hgw⟩
          · rw [hro] at hsome; injection hsome with htuple
            have hrs : rs' = rs := (congrArg Prod.fst htuple).symm
            have hrd : rd' = rd := (congrArg (fun x => x.2.1) htuple).symm
            have hrt' : rt' = rt := (congrArg (fun x => x.2.2.1) htuple).symm
            subst hrs; subst hrd; subst hrt'
            rw [he_key] at hkeq; injection hkeq with _ hsk hdk htk
            exfalso; apply hm
            exact ⟨UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hsk.symm),
              UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) hdk.symm),
              UScalar.eq_of_val_eq htk.symm⟩
          · exact ⟨c.gateway4, by simp [hm, hgnz], hgw⟩
    | byDefault _ hrem hno hlist _ =>
      rw [hdir_eq] at hrem
      have hnotrep : ∀ x, ¬ Replaceable (hostOf c e4 e6 g4 g6) st false x := by
        intro x hr; unfold Replaceable at hr; rw [hfl] at hr; exact List.not_mem_nil hr.2.1
      have hdg : c.gateway4 ≠ 0#u32 ∧ hop = natBytes 4 c.gateway4.val := by
        unfold defaultGateways hostOf RfcFormIpReading.ipHostOf at hlist
        dsimp only at hlist
        by_cases hg0 : c.gateway4 = 0#u32
        · simp [hg0] at hlist
        · simp only [Bool.false_eq_true, ↓reduceIte, hg0, List.mem_singleton] at hlist
          exact ⟨hg0, hlist⟩
      unfold hop4For; simp only [hrem, Bool.false_eq_true, ↓reduceIte]
      cases hro : redir with
      | none => exact ⟨c.gateway4, by simp [hdg.1], hdg.2⟩
      | some r4 =>
        rcases r4 with ⟨rs, rd, rt, rg⟩
        by_cases hm : rs = src ∧ rd = dst ∧ rt = tos
        · obtain ⟨rfl, rfl, rfl⟩ := hm
          have hfr := hred rs rd rt rg hro
          exact absurd (hno _ hfr.2) (hnotrep _)
        · exact ⟨c.gateway4, by simp [hm, hdg.1], hdg.2⟩
  · rintro ⟨y, hy, rfl⟩
    have := firstHop4_of_hop4For c e4 e6 g4 g6 redir st hp src dst tos
    rw [hy] at this
    exact this.1

/-! ## `v4.arrive` refinement -/

theorem specDest_choice (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6) (w : List UInt8) (hw : 20 ≤ w.length) (link : StackBoundary.LinkCast)
    (haddr : Addressed4 (hostOf c e4 e6 g4 g6) w link) (d : Ipv4Datagram) (hdm : ipv4Meaning w = some d) :
    ∃ spec, SpecDest (hostOf c e4 e6 g4 g6) false (destination4 w) spec ∧
      ((∃ a, (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress a) →
        (hostAddresses (hostOf c e4 e6 g4 g6)).ownAddress (addr4 (spec.getD []))) ∧
      (let dstBM := v4IsLimitedBroadcast d.header.dst ∨ v4IsZeroBroadcast d.header.dst ∨
        (hostAddresses (hostOf c e4 e6 g4 g6)).directedBroadcast d.header.dst ∨ v4IsMulticast d.header.dst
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
  by_cases hbm : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = true
  · cases he4 : e4 with
    | nil =>
      rw [he4] at hbm
      refine ⟨none, ?_, ?_, ?_⟩
      · unfold SpecDest; simp only [Bool.false_eq_true, ↓reduceIte, hbm]
        exact ⟨(fun _ h => by cases h), fun _ a => by simp [hostOf, RfcFormIpReading.ipHostOf]⟩
      · rintro ⟨a, ha⟩
        exfalso; simp [hostAddresses, hostOf, RfcFormIpReading.ipHostOf] at ha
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
          show (hostOf c [] e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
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
        show (hostOf c (e0 :: es) e6 g4 g6).local4 (natBytes 4 (addr4 (natBytes 4 e0.address.val)).toNat) = true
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
          show (hostOf c (e0 :: es) e6 g4 g6).broadcast4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
          rw [hnat]; exact hdir
        · right; right; right; unfold v4IsMulticast
          unfold multicast4 at hmc; simp only [beq_iff_eq] at hmc
          have h0 : (addr4 (destination4 w)).toNat / 2 ^ 24 = byteAt (destination4 w) 0 := by
            have := congrArg (fun l => byteAt l 0) hnat
            rw [show byteAt (natBytes 4 (addr4 (destination4 w)).toNat) 0 = (addr4 (destination4 w)).toNat / 2 ^ 24 from by
              have hlt := (addr4 (destination4 w)).isLt; simp [natBytes, byteAt]; omega] at this
            exact this
          omega
  · have hbm_f : (broadcastTo4 (hostOf c e4 e6 g4 g6) (destination4 w) || multicast4 (destination4 w)) = false :=
      Bool.eq_false_iff.mpr hbm
    have hloc : (hostOf c e4 e6 g4 g6).local4 (destination4 w) = true := by
      have hd := haddr.1
      unfold destined4 at hd
      simp only [Bool.or_eq_false_iff] at hbm_f
      simp [hbm_f.1, hbm_f.2] at hd
      exact hd.2
    refine ⟨some (destination4 w), ?_, ?_, fun _ => hdst_d.symm⟩
    · unfold SpecDest; simp [hbm_f]
    · intro _
      show (hostOf c e4 e6 g4 g6).local4 (natBytes 4 (addr4 (destination4 w)).toNat) = true
      rw [natBytes_addr4 _ hdl]; exact hloc


end IpLayerV4
