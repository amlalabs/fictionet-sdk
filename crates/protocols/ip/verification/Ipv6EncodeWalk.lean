import Ipv6EncodeDefs
import Ipv6EncodeWalk.WithIpsec
import Ip.Facts.Machines
import Ip.Facts.Paths

/-! # The walk over the header chain `ipv6::encode` writes

`walk_chain`: over the octets `chainOctets hs ++ body` that the encoder
writes for the headers `hs` and the octets `body` after them, `rfc/ip`'s
`walkChain`, as a sender's node `cfg` reads it (`withIpsec`), records exactly the headers `hs` describe
(`entries`) with the soft errors of their options and of a first fragment
(`softs`), and ends where the chain ends, as long as every header breaks no
rule the walk stops at (`ChainOk`, what `ipv6::valid` checks). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeWalk

open Ipv6EncodeDefs

/-- A Fragment header that is not an atomic fragment: its data follows it. -/
def fragData : ip.Extension → Bool
  | .Fragment _ o m _ => !(o.val == 0 && !m)
  | _ => false

/-- What follows a chain at `pos` whose last Next Header is `nh`: the walk
goes no further and ends at `t` without an error. -/
def TailOk (cfg : Ipv6Config) (nh pos : Nat) (body : Bytes) (t : Ipv6Tail) : Prop :=
  nh ≠ 0 ∧ nh ≠ 43 ∧ nh ≠ 44 ∧ nh ≠ 60 ∧
  ((nh = 59 ∧ t = .noNext pos) ∨
   (nh = 51 ∧ (ahMeaning true body).isSome = true ∧ t = .ipsec 51 pos) ∨
   (nh = 50 ∧ (espMeaning body).isSome = true ∧ t = .ipsec 50 pos) ∨
   (nh ≠ 59 ∧ nh ≠ 51 ∧ nh ≠ 50 ∧ (nh = 58 ∨ cfg.recognizesUpper nh = true) ∧ t = .upper nh pos))

/-- The header `h` with data `d` at `pos` breaks no rule the walk stops at:
Hop-by-Hop Options first, options that do not stop the walk, a Routing
header with no segments left, a Fragment header in a packet that is no
jumbogram, not naming Hop-by-Hop Options at offset zero, and unless atomic,
the last header with its data `body` aligned and within 65,535 octets. -/
def HeaderOk (cfg : Ipv6Config) (pl base pos : Nat) (first last : Bool) (h : ip.Extension)
    (d body : Bytes) : Prop :=
  match h with
  | .HopByHop .. => first = true ∧ (walkOptions cfg true pos base (pos + 2) d).stop = none
  | .DestinationOptions .. => (walkOptions cfg false pos base (pos + 2) d).stop = none
  | .Routing _ _ sl _ => sl.val = 0
  | .Fragment nh o m _ =>
    pl ≤ 65535 ∧ ¬ (o.val = 0 ∧ nh.val = 0) ∧
      (¬ (o.val = 0 ∧ m = false) → last = true ∧ ¬ (m = true ∧ body.length % 8 ≠ 0) ∧
        (pos - 40) + 8 * o.val + body.length ≤ 65535)
  | .Authentication .. => False

/-- The chain `hs` from `pos`, its first header named by `nh`, with `body`
after it, breaks no rule the walk stops at and ends at `t`. -/
def ChainOk (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail) :
    Nat → Nat → Bool → List (ip.Extension × Bytes) → Prop
  | pos, nh, _, [] => TailOk cfg nh pos body t
  | pos, nh, first, (h, d) :: rest =>
    kindOf h = nh ∧ Shaped h d ∧ HeaderOk cfg pl base pos first rest.isEmpty h d body ∧
    (if fragData h then rest = [] ∧ t = .fragmentData (pos + 8)
     else ChainOk cfg pl base body t (pos + (headerOctets h d).length) (namesOf h) false rest)

/-! ## Octets -/

theorem if_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by split <;> [rfl; exact absurd h ‹_›]

theorem if_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by split <;> [exact absurd ‹_› h; rfl]

theorem dif_t {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by split <;> [rfl; exact absurd h ‹_›]

theorem dif_f {α : Sort _} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := by split <;> [exact absurd ‹_› h; rfl]

theorem toNat_ofNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']; omega

theorem byteAt_zero (x : UInt8) (r : Bytes) : byteAt (x :: r) 0 = x.toNat := by simp [byteAt]

theorem byteAt_one (x y : UInt8) (r : Bytes) : byteAt (x :: y :: r) 1 = y.toNat := by
  simp [byteAt]

theorem be16_natBytes (x : Nat) (r : List UInt8) : be16 (natBytes 2 x ++ r) 0 = x % 2 ^ 16 := by
  simp only [be16, beNat, natBytes, byteAt, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, List.cons_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.map_some, Option.getD_some,
    UInt8.toNat_ofNat', Nat.zero_add]
  omega

theorem be16_at (p : List UInt8) (x : Nat) (r : List UInt8) :
    be16 (p ++ natBytes 2 x ++ r) p.length = x % 2 ^ 16 := by
  rw [List.append_assoc]
  unfold be16
  rw [FictionetSpec.Ip.Host.Witness.beNat_append_left]
  exact be16_natBytes x r

theorem slice_prefix (a d r : Bytes) : slice (a ++ d ++ r) a.length d.length = d := by
  simp [slice, List.append_assoc]

/-- The octets of an options header: its Next Header, its length octet, its
options area, then the rest. -/
theorem options_layout (n : Nat) (d r : Bytes) (hn : n < 256) (h8 : (2 + d.length) % 8 = 0)
    (hmax : 2 + d.length ≤ 2048) :
    byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 0 = n ∧
    8 + 8 * byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 1 =
      2 + d.length ∧
    slice ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 2
      (8 + 8 * byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 1 - 2) = d ∧
    ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r).drop
      (8 + 8 * byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 1) = r ∧
    8 + 8 * byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 1 ≤
      ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r).length := by
  have hb1 : byteAt ([UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ r) 1 =
      (2 + d.length) / 8 - 1 := by
    simp only [List.cons_append, List.nil_append]
    rw [byteAt_one, toNat_ofNat_lt _ (by omega)]
  have hsz : 8 + 8 * ((2 + d.length) / 8 - 1) = 2 + d.length := by omega
  rw [hb1, hsz]
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · simp only [List.cons_append, List.nil_append]
    rw [byteAt_zero, toNat_ofNat_lt _ hn]
  · rw [show 2 + d.length - 2 = d.length by omega]
    exact slice_prefix [UInt8.ofNat n, UInt8.ofNat ((2 + d.length) / 8 - 1)] d r
  · simp
  · simp; omega

/-- The octets of a Routing header: its Next Header, its length octet, the
Routing Type, Segments Left, its data, then the rest. -/
theorem routing_layout (n rt sl : Nat) (d r : Bytes) (hn : n < 256) (hrt : rt < 256)
    (hsl : sl < 256) (h8 : (4 + d.length) % 8 = 0) (hmax : 4 + d.length ≤ 2048) :
    let l := [UInt8.ofNat n, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt,
      UInt8.ofNat sl] ++ d ++ r
    byteAt l 0 = n ∧ 8 + 8 * byteAt l 1 = 4 + d.length ∧
    byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 0 = rt ∧
    byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 = sl ∧
    (slice l 2 (8 + 8 * byteAt l 1 - 2)).drop 2 = d ∧
    l.drop (8 + 8 * byteAt l 1) = r ∧ 8 + 8 * byteAt l 1 ≤ l.length := by
  intro l
  have hb1 : byteAt l 1 = (4 + d.length) / 8 - 1 := by
    simp only [l, List.cons_append, List.nil_append, List.append_assoc]
    rw [byteAt_one, toNat_ofNat_lt _ (by omega)]
  have hsz : 8 + 8 * ((4 + d.length) / 8 - 1) = 4 + d.length := by omega
  have hcontent : slice l 2 (4 + d.length - 2) = [UInt8.ofNat rt, UInt8.ofNat sl] ++ d := by
    rw [show 4 + d.length - 2 = ([UInt8.ofNat rt, UInt8.ofNat sl] ++ d).length by simp; omega]
    have := slice_prefix [UInt8.ofNat n, UInt8.ofNat ((4 + d.length) / 8 - 1)]
      ([UInt8.ofNat rt, UInt8.ofNat sl] ++ d) r
    simpa [l, List.append_assoc] using this
  rw [hb1, hsz, hcontent]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [l, List.cons_append, List.nil_append, List.append_assoc]
    rw [byteAt_zero, toNat_ofNat_lt _ hn]
  · simp only [List.cons_append, List.nil_append]
    rw [byteAt_zero, toNat_ofNat_lt _ hrt]
  · simp only [List.cons_append, List.nil_append]
    rw [byteAt_one, toNat_ofNat_lt _ hsl]
  · simp
  · simp [l, List.append_assoc]
  · simp [l]; omega

/-- The octets of a Fragment header: its Next Header, its reserved octet
zero, the offset and M flag, the Identification, then the rest. -/
theorem fragment_layout (n o : Nat) (m : Bool) (i : Nat) (r : Bytes) (hn : n < 256)
    (ho : o < 8192) (hi : i < 2 ^ 32) :
    let l := [UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++ natBytes 4 i ++ r
    byteAt l 0 = n ∧ be16 l 2 / 8 = o ∧ (be16 l 2 % 2 = 1) = (m = true) ∧
    be32 l 4 = i ∧ 8 ≤ l.length ∧ l.drop 8 = r ∧ l.length - 8 = r.length := by
  intro l
  have hlen2 : (natBytes 2 (8 * o + if m then 1 else 0)).length = 2 := FictionetSpec.Ip.Host.Witness.natBytes_length _ _
  have hlen4 : (natBytes 4 i).length = 4 := FictionetSpec.Ip.Host.Witness.natBytes_length _ _
  have h16 : be16 l 2 = 8 * o + if m then 1 else 0 := by
    have := be16_at [UInt8.ofNat n, 0] (8 * o + if m then 1 else 0) (natBytes 4 i ++ r)
    simp only [List.length_cons, List.length_nil] at this
    rw [show l = [UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++ (natBytes 4 i ++ r)
      by simp [l, List.append_assoc], this]
    split <;> omega
  have h32 : be32 l 4 = i := by
    have := FictionetSpec.Ip.Host.Witness.be32_at
      ([UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0)) i r
    rw [List.length_append, hlen2] at this
    simp only [List.length_cons, List.length_nil] at this
    rw [show l = [UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++ natBytes 4 i ++ r
      from rfl, this]
    omega
  have hl : l.length = 8 + r.length := by
    simp only [l, List.length_append, hlen2, hlen4, List.length_cons, List.length_nil]
  refine ⟨?_, ?_, ?_, h32, by omega, ?_, by omega⟩
  · simp only [l, List.cons_append, List.nil_append, List.append_assoc]
    rw [byteAt_zero, toNat_ofNat_lt _ hn]
  · rw [h16]; split <;> omega
  · rw [h16]; cases m <;> simp <;> omega
  · have : l = ([UInt8.ofNat n, 0] ++ natBytes 2 (8 * o + if m then 1 else 0) ++ natBytes 4 i) ++ r := by
      simp [l, List.append_assoc]
    rw [this, List.drop_append_of_le_length (by simp [hlen2, hlen4])]
    simp [hlen2, hlen4]

/-! ## The walk -/

theorem nhHopByHop_val : nhHopByHop = 0 := rfl
theorem nhRouting_val : nhRouting = 43 := rfl
theorem nhFragment_val : nhFragment = 44 := rfl
theorem nhDestination_val : nhDestination = 60 := rfl
theorem nhNoNext_val : nhNoNext = 59 := rfl
theorem nhIcmpv6_val : nhIcmpv6 = 58 := rfl
theorem nhAuth_val : nhAuth = 51 := rfl

/-- The walk at the end of the chain goes no further. -/
theorem walk_tail (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail)
    (nh nhPos pos : Nat) (first : Bool) (h : TailOk cfg nh pos body t) :
    walkChain cfg.withIpsec pl nh nhPos first pos body base = { exts := [], soft := [], result := .ok t } := by
  obtain ⟨n0, n43, n44, n60, alt⟩ := h
  rw [walkChain.eq_def]
  rcases alt with ⟨e, ht⟩ | ⟨e, ha, ht⟩ | ⟨e, he, ht⟩ | ⟨e59, e51, e50, hu, ht⟩
  · subst e; subst ht; simp [nhNoNext_val]
  · subst e; subst ht
    simp [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val, nhAuth_val,
      Ipv6Config.withIpsec, ha]
  · subst e; subst ht
    simp [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val, nhAuth_val,
      Ipv6Config.withIpsec, he]
  · subst ht
    simp [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val, nhAuth_val, nhIcmpv6_val, n0, n43, n44, n60, e59, e51, e50,
      withIpsec_upper cfg e51 e50, hu]

/-- One options header at `pos` of the octets `l`: the walk records it and
goes on from the header after it. -/
theorem step_options (cfg : Ipv6Config) (pl base nh nhPos pos : Nat) (first : Bool) (l d r : Bytes)
    (n : Nat) (hnh : nh = 0 ∨ nh = 60) (hfirst : nh = 0 → first = true)
    (l0 : byteAt l 0 = n) (l1 : 8 + 8 * byteAt l 1 = 2 + d.length)
    (lc : slice l 2 (8 + 8 * byteAt l 1 - 2) = d) (ld : l.drop (8 + 8 * byteAt l 1) = r)
    (lfit : 8 + 8 * byteAt l 1 ≤ l.length)
    (hstop : (walkOptions cfg (decide (nh = 0)) pos base (pos + 2) d).stop = none) :
    walkChain cfg.withIpsec pl nh nhPos first pos l base =
      { walkChain cfg.withIpsec pl n pos false (pos + (2 + d.length)) r base with
        exts := ⟨pos, if nh = 0 then .hopByHop (walkOptions cfg true pos base (pos + 2) d).options
          else .destination (walkOptions cfg false pos base (pos + 2) d).options, n⟩ ::
          (walkChain cfg.withIpsec pl n pos false (pos + (2 + d.length)) r base).exts
        soft := (walkOptions cfg (decide (nh = 0)) pos base (pos + 2) d).soft ++
          (walkChain cfg.withIpsec pl n pos false (pos + (2 + d.length)) r base).soft } := by
  have hl2 : ¬ l.length < 2 := by omega
  rw [l1] at lc ld lfit
  rw [show 2 + d.length - 2 = d.length by omega] at lc
  rw [walkChain.eq_def]
  simp only [walkOptions_withIpsec]
  rcases hnh with e | e <;> subst e
  · have hf := hfirst rfl
    subst hf
    have hs' : (walkOptions cfg true pos base (pos + 2) d).stop = none := by simpa using hstop
    simp [nhHopByHop_val, nhRouting_val, nhDestination_val, nhNoNext_val, hl2, lfit, l0, ld, l1, lc, hs']
  · have hs' : (walkOptions cfg false pos base (pos + 2) d).stop = none := by simpa using hstop
    simp [nhHopByHop_val, nhRouting_val, nhDestination_val, nhNoNext_val, hl2, lfit, l0, ld, l1, lc, hs']

/-- One Routing header with no segments left at `pos` of `l`: the walk
records it and goes on from the header after it. -/
theorem step_routing (cfg : Ipv6Config) (pl base nhPos pos : Nat) (first : Bool) (l d r : Bytes)
    (n rt : Nat) (l0 : byteAt l 0 = n) (l1 : 8 + 8 * byteAt l 1 = 4 + d.length)
    (lrt : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 0 = rt)
    (lsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 = 0)
    (ldat : (slice l 2 (8 + 8 * byteAt l 1 - 2)).drop 2 = d)
    (ld : l.drop (8 + 8 * byteAt l 1) = r) (lfit : 8 + 8 * byteAt l 1 ≤ l.length) :
    walkChain cfg.withIpsec pl 43 nhPos first pos l base =
      { walkChain cfg.withIpsec pl n pos false (pos + (4 + d.length)) r base with
        exts := ⟨pos, .routing rt 0 d, n⟩ ::
          (walkChain cfg.withIpsec pl n pos false (pos + (4 + d.length)) r base).exts } := by
  have hl2 : ¬ l.length < 2 := by omega
  rw [l1] at lrt lsl ldat ld lfit
  rw [walkChain.eq_def]
  simp only [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val]
  simp only [hl2, lfit, l0, lrt, lsl, ldat, ld, l1, ↓reduceIte, ↓reduceDIte]
  simp

/-- An atomic fragment at `pos` of `l`: the walk records it and goes on from
the header after it. -/
theorem step_atomic (cfg : Ipv6Config) (pl base nhPos pos : Nat) (first : Bool) (l r : Bytes)
    (n : Nat) (ident : Nat) (hpl : pl ≤ 65535) (hn : n ≠ 0) (l0 : byteAt l 0 = n)
    (l16 : be16 l 2 / 8 = 0) (lm : (be16 l 2 % 2 = 1) = False) (l32 : be32 l 4 = ident)
    (l8 : 8 ≤ l.length) (ld : l.drop 8 = r) :
    walkChain cfg.withIpsec pl 44 nhPos first pos l base =
      { walkChain cfg.withIpsec pl n pos false (pos + 8) r base with
        exts := ⟨pos, .fragment 0 false (BitVec.ofNat 32 ident), n⟩ ::
          (walkChain cfg.withIpsec pl n pos false (pos + 8) r base).exts } := by
  have hl8 : ¬ l.length < 8 := by omega
  have hpl' : ¬ pl > 65535 := by omega
  rw [walkChain.eq_def]
  simp only [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val]
  simp only [hl8, hpl', l0, l16, lm, l32, ld, hn, ↓reduceIte, ↓reduceDIte]
  simp

/-- A fragment whose data follows at `pos` of `l`: the walk records it and
ends at its data. -/
theorem step_fragment_end (cfg : Ipv6Config) (pl base nhPos pos : Nat) (first : Bool) (l : Bytes)
    (n o : Nat) (m : Bool) (ident : Nat) (hpl : pl ≤ 65535) (hnot : ¬ (o = 0 ∧ m = false))
    (hn : ¬ (o = 0 ∧ n = 0)) (l0 : byteAt l 0 = n)
    (l16 : be16 l 2 / 8 = o) (lm : (be16 l 2 % 2 = 1) = (m = true)) (l32 : be32 l 4 = ident)
    (l8 : 8 ≤ l.length) (hal : ¬ (m = true ∧ (l.length - 8) % 8 ≠ 0))
    (hlim : (pos - 40) + 8 * o + (l.length - 8) ≤ 65535) :
    walkChain cfg.withIpsec pl 44 nhPos first pos l base =
      { exts := [⟨pos, .fragment o m (BitVec.ofNat 32 ident), n⟩],
        soft := if o = 0 ∧ m = true ∧ chainComplete cfg n (l.drop 8) = false
          then [.firstFragmentIncomplete] else [],
        result := .ok (.fragmentData (pos + 8)) } := by
  have hl8 : ¬ l.length < 8 := by omega
  have hpl' : ¬ pl > 65535 := by omega
  have hdm : decide (be16 l 2 % 2 = 1) = m := by
    by_cases h : be16 l 2 % 2 = 1
    · have : m = true := by rw [← lm]; exact h
      simp [h, this]
    · have : ¬ m = true := by rw [← lm]; exact h
      simp only [h, decide_false]; cases m <;> simp_all
  rw [walkChain.eq_def]
  simp only [chainComplete_withIpsec]
  simp only [nhHopByHop_val, nhRouting_val, nhFragment_val, nhDestination_val, nhNoNext_val]
  simp only [hl8, hpl', l0, l16, l32, ↓reduceIte, ↓reduceDIte]
  rw [if_f (show ¬ (o = 0 ∧ n = 0) from hn)]
  have hna : ¬ (o = 0 ∧ ¬ (be16 l 2 % 2 = 1)) := by
    rw [lm]; intro hc; exact hnot ⟨hc.1, by cases m <;> simp_all⟩
  rw [if_f hna]
  have herrs : ((if (be16 l 2 % 2 = 1) ∧ (l.length - 8) % 8 ≠ 0 then [Ipv6Error.fragmentMisaligned]
      else []) ++ (if pos - 40 + 8 * o + (l.length - 8) > 65535 then
        [Ipv6Error.fragmentTooLong (pos + 2)] else [])) = [] := by
    have hm' : (be16 l 2 % 2 = 1) ↔ m = true := by rw [lm]
    simp only [hm', if_f hal, if_f (show ¬ (pos - 40 + 8 * o + (l.length - 8) > 65535) by omega)]
    rfl
  rw [if_t herrs, hdm]
  by_cases h0 : o = 0
  · have hm1 : m = true := by cases m <;> simp_all
    subst hm1
    simp [h0]
  · simp [h0]

theorem headerOctets_options_length (nh : U8) (sp : fictionet_codec.parse.Span) (d : Bytes) :
    (headerOctets (.HopByHop nh sp) d).length = 2 + d.length ∧
    (headerOctets (.DestinationOptions nh sp) d).length = 2 + d.length := by
  simp [headerOctets]; omega

/-- **The walk over the chain the encoder writes.** For every node `cfg`,
`walkChain` over the octets of the headers `hs` and `body` after them
records the headers `hs` describe with their soft errors and ends at `t`,
when the chain breaks no rule the walk stops at. -/
theorem walk_chain (cfg : Ipv6Config) (pl base : Nat) (body : Bytes) (t : Ipv6Tail) :
    ∀ (hs : List (ip.Extension × Bytes)) (pos nh nhPos : Nat) (first : Bool),
      ChainOk cfg pl base body t pos nh first hs →
      walkChain cfg.withIpsec pl nh nhPos first pos (chainOctets hs ++ body) base =
        { exts := entries cfg base pos hs, soft := softs cfg base body pos hs, result := .ok t } := by
  intro hs
  induction hs with
  | nil =>
    intro pos nh nhPos first h
    simp only [chainOctets, List.nil_append, entries, softs]
    exact walk_tail cfg pl base body t nh nhPos pos first h
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro pos nh nhPos first hok
    obtain ⟨hk, hsh, hhd, hnext⟩ := hok
    simp only [chainOctets, entries, softs]
    cases h with
    | HopByHop nh' sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      obtain ⟨hfirst, hstop⟩ := hhd
      have hn := nh'.hBounds
      obtain ⟨l0, l1, lc, ld, lfit⟩ := options_layout nh'.val d (chainOctets rest ++ body)
        (by scalar_tac) h8 hmax
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hrec := ih (pos + (headerOctets (.HopByHop nh' sp) d).length) nh'.val pos false hnext
      rw [(headerOctets_options_length nh' sp d).1] at hrec
      rw [show headerOctets (.HopByHop nh' sp) d ++ chainOctets rest ++ body =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets rest ++ body)
          by simp [headerOctets]]
      rw [step_options cfg pl base 0 nhPos pos first _ d (chainOctets rest ++ body) nh'.val
        (Or.inl rfl) (fun _ => hfirst) l0 l1 lc ld lfit (by simpa using hstop), hrec,
        (headerOctets_options_length nh' sp d).1]
      simp [entryOf, softOf]
    | DestinationOptions nh' sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      have hn := nh'.hBounds
      obtain ⟨l0, l1, lc, ld, lfit⟩ := options_layout nh'.val d (chainOctets rest ++ body)
        (by scalar_tac) h8 hmax
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hrec := ih (pos + (headerOctets (.DestinationOptions nh' sp) d).length) nh'.val pos false
        hnext
      rw [(headerOctets_options_length nh' sp d).2] at hrec
      rw [show headerOctets (.DestinationOptions nh' sp) d ++ chainOctets rest ++ body =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((2 + d.length) / 8 - 1)] ++ d ++ (chainOctets rest ++ body)
          by simp [headerOctets]]
      rw [step_options cfg pl base 60 nhPos pos first _ d (chainOctets rest ++ body) nh'.val
        (Or.inr rfl) (by omega) l0 l1 lc ld lfit (by simpa [HeaderOk] using hhd), hrec,
        (headerOctets_options_length nh' sp d).2]
      simp [entryOf, softOf]
    | Routing nh' rt sl sp =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨h8, hmax⟩ := hsh
      have hsl0 : sl.val = 0 := hhd
      have hn := nh'.hBounds
      have hrt := rt.hBounds
      have hslb := sl.hBounds
      obtain ⟨l0, l1, lrt, lsl, ldat, ld, lfit⟩ := routing_layout nh'.val rt.val sl.val d
        (chainOctets rest ++ body) (by scalar_tac) (by scalar_tac) (by scalar_tac) h8 hmax
      simp only [fragData, Bool.false_eq_true, ↓reduceIte] at hnext
      have hrec := ih (pos + (headerOctets (.Routing nh' rt sl sp) d).length) nh'.val pos false hnext
      have hlen : (headerOctets (.Routing nh' rt sl sp) d).length = 4 + d.length := by
        simp [headerOctets]; omega
      rw [hlen] at hrec
      rw [show headerOctets (.Routing nh' rt sl sp) d ++ chainOctets rest ++ body =
          [UInt8.ofNat nh'.val, UInt8.ofNat ((4 + d.length) / 8 - 1), UInt8.ofNat rt.val,
            UInt8.ofNat sl.val] ++ d ++ (chainOctets rest ++ body)
          by simp [headerOctets]]
      rw [step_routing cfg pl base nhPos pos first _ d (chainOctets rest ++ body) nh'.val rt.val
        l0 l1 lrt (by rw [lsl]; exact hsl0) ldat ld lfit, hrec, hlen]
      simp [entryOf, softOf, hsl0]
    | Fragment nh' o m i =>
      simp only [kindOf] at hk
      subst hk
      obtain ⟨ho, hd⟩ := hsh
      subst hd
      obtain ⟨hpl, hnot0, hdata⟩ := hhd
      have hn := nh'.hBounds
      have hi := i.hBounds
      have hlen : (headerOctets (.Fragment nh' o m i) []).length = 8 := by
        simp [headerOctets, FictionetSpec.Ip.Host.Witness.natBytes_length]
      by_cases hatom : o.val = 0 ∧ m = false
      · -- an atomic fragment: the walk goes on
        obtain ⟨ho0, hm0⟩ := hatom
        subst hm0
        have hfd : fragData (.Fragment nh' o false i) = false := by simp [fragData, ho0]
        rw [hfd] at hnext
        simp only [Bool.false_eq_true, ↓reduceIte] at hnext
        have hrec := ih (pos + (headerOctets (.Fragment nh' o false i) []).length) nh'.val pos false
          hnext
        rw [hlen] at hrec
        obtain ⟨l0, l16, lm, l32, l8, ld, -⟩ := fragment_layout nh'.val o.val false i.val
          (chainOctets rest ++ body) (by scalar_tac) ho (by scalar_tac)
        rw [show headerOctets (.Fragment nh' o false i) [] ++ chainOctets rest ++ body =
            [UInt8.ofNat nh'.val, 0] ++ natBytes 2 (8 * o.val + if false = true then 1 else 0) ++
              natBytes 4 i.val ++ (chainOctets rest ++ body)
            by simp only [headerOctets, List.append_assoc]]
        rw [step_atomic cfg pl base nhPos pos first _ (chainOctets rest ++ body) nh'.val i.val hpl
          (fun h0 => hnot0 ⟨ho0, h0⟩) l0 (l16.trans ho0) (by rw [lm]; exact eq_false Bool.false_ne_true) l32 l8 ld,
          hrec, hlen]
        simp [entryOf, softOf, ho0]
      · -- a fragment whose data follows: the chain ends here
        have hfd : fragData (.Fragment nh' o m i) = true := by
          simp only [fragData]
          cases m <;> simp_all
        rw [hfd] at hnext
        simp only [↓reduceIte] at hnext
        obtain ⟨hr, ht⟩ := hnext
        subst hr
        subst ht
        obtain ⟨-, hal, hlim⟩ := hdata hatom
        obtain ⟨l0, l16, lm, l32, l8, ld, llen⟩ := fragment_layout nh'.val o.val m i.val
          body (by scalar_tac) ho (by scalar_tac)
        rw [show headerOctets (.Fragment nh' o m i) [] ++ chainOctets [] ++ body =
            [UInt8.ofNat nh'.val, 0] ++ natBytes 2 (8 * o.val + if m = true then 1 else 0) ++
              natBytes 4 i.val ++ body
            by simp only [headerOctets, chainOctets, List.append_assoc, List.nil_append]]
        rw [step_fragment_end cfg pl base nhPos pos first _ nh'.val o.val m i.val hpl hatom hnot0
          l0 l16 lm l32 l8 (by rw [llen]; exact hal) (by rw [llen]; exact hlim), ld]
        simp [entries, softs, entryOf, softOf]
    | Authentication _ _ _ _ => simp [HeaderOk] at hhd

end Ipv6EncodeWalk
