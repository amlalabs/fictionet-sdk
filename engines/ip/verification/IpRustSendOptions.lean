import IpRustSendHead
import IpRustReceive4
import IpRustSizes
import IpRustNextHop

/-! # The options of a send are checked as the spec says

`sendable_options4` walks the padded options area of a send and refuses it
when an option does not frame, breaks a rule in sender mode, is a Stream
Identifier or a Security option of another length or an unassigned level,
repeats a kind that appears at most once, is a second source route, or when
the padding after End of Option List is not zero.

`walkBad`: the walk read as a function of the octets. `sendable_options4_loop_spec`:
the translated loop is that function on every input. `walkBad_spec`: along the
walk the octets frame as `frameIpv4Options` frames them, so the walk finds
nothing exactly when the area meets every sender rule (`Ipv4OptionsError` in
sender mode, the Security clause of `SendOptions4`) and has no Stream
Identifier; and an area that meets the sender rules frames along the walk
(`framedFrom`), so `anyKind_optionList` reads its Strict Source Route and
Stream Identifier clauses for every input. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)
open FictionetSpec.Ip (byteAt frameIpv4Options ipv4OptionErrors RawOption decodeIpv4Option
  Ipv4Option Ipv4OptionsError Ipv4SecurityLevel)

namespace IpRust

/-! ## The checks as numbers, in sender mode -/

section Numbers

/-- `timestamp_rule` in sender mode: a pointer with no room for a whole entry
and a full area are not faults on the wire. -/
def tsNatS (o len ptr flags : Nat) : Nat :=
  if len < 4 then o + 1
  else if ptr < 5 then o + 2
  else if flags % 16 ≠ 0 ∧ flags % 16 ≠ 1 ∧ flags % 16 ≠ 3 then o + 3
  else if ptr ≤ len then
    (if (ptr - 5) % (if flags % 16 = 0 then 4 else 8) ≠ 0 then o + 2 else 0)
  else 0

/-- `option_rule` in sender mode. -/
def ruleNatS (o t len ptr flags : Nat) : Nat :=
  if t = 0 ∨ t = 1 then 0
  else if t = 68 then tsNatS o len ptr flags
  else if t = 131 ∨ t = 137 ∨ t = 7 then routeNat o len ptr
  else if t = 148 ∧ len ≠ 4 then o + 1
  else 0

/-- `security_level`: the sixteen assigned Security levels (RFC 791 3.1). -/
def secNat (x : Nat) : Bool :=
  x = 0x0000 || x = 0xf135 || x = 0x789a || x = 0xbc4d || x = 0x5e26 || x = 0xaf13 ||
  x = 0xd788 || x = 0x6bc5 || x = 0x35e2 || x = 0x9af1 || x = 0x4d78 || x = 0x24bd ||
  x = 0x135e || x = 0x89af || x = 0xc4d6 || x = 0xe26b

/-- `unsendable` of an option of type `t`, length `len` and first two data
octets `a`, `b`. -/
def unsNat (t len a b : Nat) : Bool :=
  t = 136 || (t = 130 && (len ≠ 11 || !secNat (a * 256 + b)))

/-- `once_bit`: one bit per kind that appears at most once. -/
def bitNat (t len : Nat) : Nat :=
  if t = 130 ∧ len = 11 then 1
  else if t = 131 then 2
  else if t = 137 then 4
  else if t = 7 then 8
  else if t = 136 ∧ len = 4 then 16
  else if t = 68 then 32
  else 0

/-- `nonzero`: some octet of `p` from `a` up to `e` is not zero. -/
def nzFrom (p : List UInt8) (e a : Nat) : Bool :=
  if a < e then (byteAt p a != 0) || nzFrom p e (a + 1) else false
termination_by e - a

end Numbers

/-! ## The translated leaves -/

section Translated

variable (h : Slice U8)

@[step]
theorem timestamp_rule_send_step (o len : Usize) (hat : o.val ≤ 60) (hlen : len.val ≤ 255) :
    options.timestamp_rule h o len true ⦃ v => v.val = tsNatS o.val len.val
      (byteAt (octets h.val) (o.val + 2)) (byteAt (octets h.val) (o.val + 3)) ⦄ := by
  unfold options.timestamp_rule
  step* <;> (try (split <;> step*)) <;> simp_all [tsNatS, u_eq] <;> (try split_ifs) <;> omega

@[step]
theorem option_rule_send_step (o : Usize) (hat : o.val ≤ 60) :
    options.option_rule h o true ⦃ v => v.val = ruleNatS o.val (byteAt (octets h.val) o.val)
      (byteAt (octets h.val) (o.val + 1)) (byteAt (octets h.val) (o.val + 2))
      (byteAt (octets h.val) (o.val + 3)) ⦄ := by
  unfold options.option_rule
  step* <;> simp_all [ruleNatS, u_eq]
  split_ifs <;> omega

theorem security_level_spec (level : U16) :
    options.security_level level = ok (secNat level.val) := by
  unfold options.security_level secNat
  simp [u_eq]

@[step]
theorem unsendable_step (o : Usize) (hat : o.val ≤ 60) :
    options.unsendable h o ⦃ v => v = unsNat (byteAt (octets h.val) o.val)
      (byteAt (octets h.val) (o.val + 1)) (byteAt (octets h.val) (o.val + 2))
      (byteAt (octets h.val) (o.val + 3)) ⦄ := by
  unfold options.unsendable
  step*
  all_goals (try simp only [security_level_spec, bind_ok, WP.spec_ok])
  all_goals simp_all [unsNat, u_eq, Nat.add_assoc]

@[step]
theorem once_bit_step (o : Usize) (hat : o.val ≤ 60) :
    options.once_bit h o ⦃ v => v.val = bitNat (byteAt (octets h.val) o.val)
      (byteAt (octets h.val) (o.val + 1)) ⦄ := by
  unfold options.once_bit
  step* <;> simp_all [bitNat, u_eq]
  split_ifs <;> simp_all

theorem nonzero_loop_spec (e : Usize) :
    ∀ n (a : Usize) (any : Bool), e.val - a.val = n →
      options.nonzero_loop h e a any = ok (any || nzFrom (octets h.val) e.val a.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a any hn
  unfold options.nonzero_loop
  rw [nzFrom]
  by_cases lt : a.val < e.val
  · have go : a < e := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte, lt]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (byte_at_step h a)
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
    simp at ha1v
    simp only [hb, ha1, bind_ok]
    rw [ih (e.val - a1.val) (by omega) a1 _ rfl, ha1v, ← hbv, Bool.or_assoc]
    congr 2
  · have stop : ¬ a < e := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp [stop, lt]

end Translated

/-! ## One option, as the spec reads it -/

section Item

/-- The bit `once_bit` gives a kind that appears at most once. -/
def kbit : Option Nat → Nat
  | some 130 => 1
  | some 131 => 2
  | some 137 => 4
  | some 7 => 8
  | some 136 => 16
  | some 68 => 32
  | _ => 0

/-- `SendOptions4`'s third clause, for one option. -/
def SecClause (o : Ipv4Option) : Prop :=
  match o with
  | .security level _ _ _ => Ipv4SecurityLevel level
  | .other 130 _ => False
  | _ => True

/-- The option breaks no sender rule of its own and its Security clause
holds. -/
def LocalOK (it : Nat × RawOption) : Prop :=
  ipv4OptionErrors it.1 it.2 true = [] ∧ SecClause (decodeIpv4Option it.2)

/-- No kind of `K` is in the mask `s`, and `K` is not a source route when
`s` holds one: what `sendable_options4` checks against what it has seen. -/
def Free (s : Nat) (K : Option Nat) : Prop :=
  s &&& kbit K = 0 ∧ ¬ (kbit K &&& 6 ≠ 0 ∧ s &&& 6 ≠ 0)

theorem rule_send_iff (q t len : Nat) (d : List UInt8) (t01 : ¬ (t = 0 ∨ t = 1)) :
    ruleNatS q t len (byteAt d 0) (byteAt d 1) = 0 ↔
      ipv4OptionErrors q (.tlv t len d) true = [] := by
  simp only [ipv4OptionErrors, ruleNatS, t01, ↓reduceIte]
  generalize byteAt d 0 = ptr
  generalize byteAt d 1 = fl
  by_cases t68 : t = 68
  · simp only [t68, ↓reduceIte, tsNatS]
    split_ifs <;> simp_all
  · simp only [t68, ↓reduceIte]
    by_cases r : t = 131 ∨ t = 137 ∨ t = 7
    · simp only [r, ↓reduceIte, routeNat]
      split_ifs <;> simp_all <;> omega
    · simp only [r, ↓reduceIte]
      split_ifs <;> simp_all

theorem single_kind (t : Nat) (t01 : t = 0 ∨ t = 1) :
    (decodeIpv4Option (.single t)).onceKind = none := by
  rcases t01 with rfl | rfl <;> rfl

theorem bitNat_kind (t len : Nat) (d : List UInt8) :
    bitNat t len = kbit (decodeIpv4Option (.tlv t len d)).onceKind := by
  rcases (show t = 130 ∨ t = 131 ∨ t = 137 ∨ t = 7 ∨ t = 136 ∨ t = 148 ∨ t = 68 ∨
      (t ≠ 130 ∧ t ≠ 131 ∧ t ≠ 137 ∧ t ≠ 7 ∧ t ≠ 136 ∧ t ≠ 148 ∧ t ≠ 68) by omega) with
    h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5, h6, h7⟩
  all_goals first
    | (subst h; by_cases l : len = 11 <;> by_cases l4 : len = 4 <;>
        simp [bitNat, decodeIpv4Option, Ipv4Option.onceKind, kbit, l, l4])
    | simp [bitNat, decodeIpv4Option, Ipv4Option.onceKind, kbit, h1, h2, h3, h4, h5, h6, h7]

theorem be16_bytes (d : List UInt8) :
    FictionetSpec.Ip.be16 d 0 = byteAt d 0 * 256 + byteAt d 1 := by
  simp only [FictionetSpec.Ip.be16, FictionetSpec.Ip.beNat, show List.range 2 = [0, 1] from rfl,
    List.foldl, byteAt]
  simp

theorem byteAt_lt (d : List UInt8) (i : Nat) : byteAt d i < 256 := by
  unfold byteAt
  cases d[i]? with
  | none => simp
  | some x => simpa using x.toNat_lt

theorem secNat_iff (x : Nat) (hx : x < 65536) :
    secNat x = true ↔ Ipv4SecurityLevel (BitVec.ofNat 16 x) := by
  simp only [secNat, Ipv4SecurityLevel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  simp [or_assoc]

/-- `unsendable` without its Stream Identifier part is the Security clause:
a Security option of length 11 with an assigned level, or none. `a`, `b`
are the first two data octets when the length is 11. -/
theorem sec_tlv (t len a b : Nat) (d : List UInt8)
    (hd : len = 11 → a = byteAt d 0 ∧ b = byteAt d 1) :
    (t = 130 && (len ≠ 11 || !secNat (a * 256 + b))) = false ↔
      SecClause (decodeIpv4Option (.tlv t len d)) := by
  by_cases t130 : t = 130
  · by_cases l11 : len = 11
    · obtain ⟨rfl, rfl⟩ := hd l11
      have lt : byteAt d 0 * 256 + byteAt d 1 < 65536 := by
        have := byteAt_lt d 0; have := byteAt_lt d 1; omega
      simp only [decodeIpv4Option, t130, l11, and_self, ↓reduceIte, SecClause, be16_bytes]
      rw [← secNat_iff _ lt]
      simp
    · simp only [decodeIpv4Option, t130, l11, and_false, ↓reduceIte, SecClause]
      simp [l11]
  · simp only [t130, decide_false, Bool.false_and, true_iff]
    unfold decodeIpv4Option
    by_cases a : t = 136 ∧ len = 4 <;> by_cases b : t = 148 <;> by_cases c : t = 68 <;>
      by_cases e : t = 131 <;> by_cases f : t = 137 <;> by_cases g : t = 7 <;>
      simp [a, b, c, e, f, g, t130, SecClause]

theorem kind_cases (o : Ipv4Option) :
    o.onceKind = none ∨ o.onceKind = some 130 ∨ o.onceKind = some 131 ∨
      o.onceKind = some 137 ∨ o.onceKind = some 7 ∨ o.onceKind = some 136 ∨
      o.onceKind = some 68 := by
  cases o <;> simp [Ipv4Option.onceKind]

theorem source_route_kind (o : Ipv4Option) :
    o.isSourceRoute = true ↔ (o.onceKind = some 131 ∨ o.onceKind = some 137) := by
  cases o <;> simp [Ipv4Option.isSourceRoute, Ipv4Option.onceKind]

/-- The mask check against one option seen before is `SenderApart`. -/
theorem free_apart (a b : Ipv4Option) :
    Free (kbit a.onceKind) b.onceKind ↔ IpSpec.Interface.SenderApart a b := by
  unfold IpSpec.Interface.SenderApart
  rw [source_route_kind, source_route_kind]
  rcases kind_cases a with ha | ha | ha | ha | ha | ha | ha <;>
    rcases kind_cases b with hb | hb | hb | hb | hb | hb | hb <;>
    simp only [ha, hb] <;> simp [Free, kbit]

theorem free_or (s x : Nat) (K : Option Nat) :
    Free (s ||| x) K ↔ Free s K ∧ Free x K := by
  unfold Free
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  simp only [ne_eq, Nat.or_eq_zero_iff]
  tauto

theorem free_zero (K : Option Nat) : Free 0 K := by
  simp [Free]

/-- The sender rule of a framed option read from its data is the rule read
from the header, as `rule_bytes` for arrival. -/
theorem rule_bytesS (p : List UInt8) (L o t len : Nat) (h2 : 2 ≤ len) (hfit : o + len ≤ L) :
    ruleNatS o t len (byteAt ((area p L (o + 2)).take (len - 2)) 0)
      (byteAt ((area p L (o + 2)).take (len - 2)) 1) =
    ruleNatS o t len (byteAt p (o + 2)) (byteAt p (o + 3)) := by
  by_cases four : 4 ≤ len
  · rw [byteAt_area p L (o + 2) (len - 2) 0 (by omega) (by omega),
      byteAt_area p L (o + 2) (len - 2) 1 (by omega) (by omega)]
  by_cases three : len = 3
  · rw [byteAt_area p L (o + 2) (len - 2) 0 (by omega) (by omega)]
    subst three
    simp [ruleNatS, tsNatS]
  · have two : len = 2 := by omega
    subst two
    simp [ruleNatS, tsNatS, routeNat]

end Item

/-! ## The walk -/

section Walk

/-- What `sendable_options4`'s loop finds wrong from offset `o` of a header
of `L` octets, with `s` the kinds seen before `o`. -/
def walkBad (p : List UInt8) (L o s : Nat) : Bool :=
  if _lt : o < L then
    if faultNat p L o ≠ 0 then true
    else if byteAt p o = 0 then nzFrom p L (o + 1)
    else
      (ruleNatS o (byteAt p o) (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) != 0) ||
      unsNat (byteAt p o) (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) ||
      (s &&& bitNat (byteAt p o) (byteAt p (o + 1)) != 0) ||
      ((bitNat (byteAt p o) (byteAt p (o + 1)) &&& 6 != 0) && (s &&& 6 != 0)) ||
      walkBad p L (endNat p L o) (s ||| bitNat (byteAt p o) (byteAt p (o + 1)))
  else false
termination_by L - o
decreasing_by have := endNat_gt p L o _lt; omega

/-- The sender rules from offset `o` on, as `frameIpv4Options` frames the
rest of the area, with `s` the kinds seen before `o`. -/
def GoodFrom (p : List UInt8) (L o s : Nat) : Prop :=
  (frameIpv4Options o (area p L o)).error = none ∧
  (∀ it ∈ (frameIpv4Options o (area p L o)).items, LocalOK it) ∧
  (frameIpv4Options o (area p L o)).items.Pairwise
    (fun a b => IpSpec.Interface.SenderApart (decodeIpv4Option a.2) (decodeIpv4Option b.2)) ∧
  (∀ it ∈ (frameIpv4Options o (area p L o)).items, Free s (decodeIpv4Option it.2).onceKind) ∧
  (∀ k, k < (frameIpv4Options o (area p L o)).padding.length →
    byteAt (frameIpv4Options o (area p L o)).padding k = 0)

theorem nzFrom_spec (p : List UInt8) (L : Nat) (hL : L ≤ p.length) :
    ∀ n a, L - a = n →
      (nzFrom p L a = false ↔ ∀ k, k < (area p L a).length → byteAt (area p L a) k = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  rw [nzFrom]
  by_cases lt : a < L
  · simp only [lt, ↓reduceIte, Bool.or_eq_false_iff, bne_eq_false_iff_eq]
    rw [ih (L - (a + 1)) (by omega) (a + 1) rfl, area_cons p L a lt hL]
    constructor
    · rintro ⟨h0, rest⟩ k hk
      cases k with
      | zero => simpa [byteAt, List.getElem?_eq_getElem (by omega : a < p.length)] using
          (show byteAt p a = 0 from by simpa using h0)
      | succ k =>
        have := rest k (by simpa using hk)
        simpa [byteAt] using this
    · intro all
      refine ⟨?_, fun k hk => ?_⟩
      · have := all 0 (by simp)
        have e : byteAt p a = 0 := by
          simpa [byteAt, List.getElem?_eq_getElem (by omega : a < p.length)] using this
        simp [e]
      · have := all (k + 1) (by simpa using hk)
        simpa [byteAt] using this
  · simp [lt, area_nil p L a (by omega)]

theorem goodFrom_end (p : List UInt8) (L o s : Nat) (ho : L ≤ o) : GoodFrom p L o s := by
  unfold GoodFrom
  rw [area_nil p L o ho]
  simp [frameIpv4Options]

section Frames

variable (p : List UInt8) (L o : Nat) (lt : o < L) (hL : L ≤ p.length)
include lt hL

theorem frame_zero (t0 : byteAt p o = 0) :
    frameIpv4Options o (area p L o) =
      { items := [(o, .single 0)], padStart := o + 1, padding := area p L (o + 1),
        error := none } := by
  rw [area_cons p L o lt hL, frameIpv4Options.eq_def]
  simp only
  rw [byteAt_head p o (by omega), t0]
  simp

theorem frame_one (t1 : byteAt p o = 1) :
    frameIpv4Options o (area p L o) =
      { frameIpv4Options (o + 1) (area p L (o + 1)) with
        items := (o, .single 1) :: (frameIpv4Options (o + 1) (area p L (o + 1))).items } := by
  rw [area_cons p L o lt hL, frameIpv4Options.eq_def]
  simp only
  rw [byteAt_head p o (by omega), t1]
  simp

theorem frame_fault (t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1)) (f : faultNat p L o ≠ 0) :
    (frameIpv4Options o (area p L o)).error ≠ none := by
  have t0 : byteAt p o ≠ 0 := fun c => t01 (Or.inl c)
  have t1 : byteAt p o ≠ 1 := fun c => t01 (Or.inr c)
  rw [area_cons p L o lt hL, frameIpv4Options.eq_def]
  simp only
  rw [byteAt_head p o (by omega)]
  simp only [t0, t1, ↓reduceIte]
  by_cases last : L ≤ o + 1
  · rw [area_nil _ _ _ last]
    simp
  · rw [area_cons p L (o + 1) (by omega) hL]
    simp only
    rw [byteAt_head p (o + 1) (by omega), area_length p L (o + 1 + 1) hL]
    have bad : byteAt p (o + 1) < 2 ∨ byteAt p (o + 1) - 2 > L - (o + 1 + 1) := by
      unfold faultNat at f
      simp only [t0, t1, or_self, ↓reduceIte, last] at f
      split_ifs at f <;> omega
    have bad' : byteAt p (o + 1) ≤ 1 ∨ L - (o + 1 + 1) < byteAt p (o + 1) - 2 := by omega
    simp [bad']

theorem frame_tlv (o0 : 0 < o) (t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1))
    (f : faultNat p L o = 0) :
    o + 1 < L ∧ 2 ≤ byteAt p (o + 1) ∧ o + byteAt p (o + 1) ≤ L ∧
    endNat p L o = o + byteAt p (o + 1) ∧
    frameIpv4Options o (area p L o) =
      { frameIpv4Options (o + byteAt p (o + 1)) (area p L (o + byteAt p (o + 1))) with
        items := (o, .tlv (byteAt p o) (byteAt p (o + 1))
            ((area p L (o + 2)).take (byteAt p (o + 1) - 2))) ::
          (frameIpv4Options (o + byteAt p (o + 1)) (area p L (o + byteAt p (o + 1)))).items } := by
  have t0 : byteAt p o ≠ 0 := fun c => t01 (Or.inl c)
  have t1 : byteAt p o ≠ 1 := fun c => t01 (Or.inr c)
  have more : o + 1 < L := by
    unfold faultNat at f; simp only [t0, t1, or_self, ↓reduceIte] at f; split_ifs at f <;> omega
  have l2 : 2 ≤ byteAt p (o + 1) := by
    unfold faultNat at f; simp only [t0, t1, or_self, ↓reduceIte] at f; split_ifs at f <;> omega
  have fit : byteAt p (o + 1) ≤ L - o := by
    unfold faultNat at f; simp only [t0, t1, or_self, ↓reduceIte] at f; split_ifs at f <;> omega
  have e : endNat p L o = o + byteAt p (o + 1) := by
    unfold endNat; split_ifs <;> omega
  refine ⟨more, l2, by omega, e, ?_⟩
  rw [area_cons p L o lt hL, frameIpv4Options.eq_def]
  simp only
  rw [byteAt_head p o (by omega)]
  simp only [t0, t1, ↓reduceIte]
  rw [area_cons p L (o + 1) more hL]
  simp only
  rw [byteAt_head p (o + 1) (by omega)]
  have dl := area_length p L (o + 1 + 1) hL
  have framed : ¬ (byteAt p (o + 1) < 2 ∨ byteAt p (o + 1) - 2 > (area p L (o + 1 + 1)).length) := by
    rw [dl]; omega
  simp only [framed, ↓reduceIte]
  rw [area_drop, show o + 1 + 1 = o + 2 by omega,
    show o + 2 + (byteAt p (o + 1) - 2) = o + byteAt p (o + 1) by omega]

end Frames

theorem apart_nop (b : Ipv4Option) :
    IpSpec.Interface.SenderApart (decodeIpv4Option (.single 1)) b := by
  refine ⟨fun k hk => ?_, fun c => ?_⟩
  · simp [decodeIpv4Option, Ipv4Option.onceKind] at hk
  · simp [decodeIpv4Option, Ipv4Option.isSourceRoute] at c

theorem local_single (o t : Nat) (t01 : t = 0 ∨ t = 1) : LocalOK (o, .single t) := by
  refine ⟨rfl, ?_⟩
  rcases t01 with rfl | rfl <;> trivial

/-- Along the walk: it finds nothing exactly when the rest of the area meets
the sender rules with the kinds seen so far and has no Stream Identifier;
and when the rest meets them, the walk frames. -/
theorem walk_spec (p : List UInt8) (L : Nat) (hL : L ≤ p.length) :
    ∀ n o s, L - o = n → 0 < o →
      (walkBad p L o s = false ↔ GoodFrom p L o s ∧ anyKind p L 136 o = false) ∧
      (GoodFrom p L o s → framedFrom p L o) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o s hn o0
  by_cases lt : o < L
  swap
  · have g := goodFrom_end p L o s (by omega)
    rw [walkBad, anyKind, framedFrom]
    simp [lt, g]
  by_cases t0 : byteAt p o = 0
  · have fz : faultNat p L o = 0 := by simp [faultNat, t0]
    have fr := frame_zero p L o lt hL t0
    have e : endNat p L o = L := by simp [endNat, t0]
    have nz := nzFrom_spec p L hL _ (o + 1) rfl
    rw [walkBad, anyKind, framedFrom]
    simp only [lt, ↓reduceDIte, fz, ne_eq, not_true_eq_false, ↓reduceIte, t0, e]
    rw [anyKind, framedFrom]
    simp only [lt_irrefl, ↓reduceDIte, Bool.or_false, and_true]
    unfold GoodFrom
    rw [fr, nz]
    simp only [List.mem_singleton, forall_eq, List.pairwise_singleton, true_and]
    have l0 := local_single o 0 (Or.inl rfl)
    have f0 : Free s (decodeIpv4Option (.single 0)).onceKind := by
      simp [Free, kbit, single_kind 0 (Or.inl rfl)]
    exact ⟨by simp [l0, f0], fun _ => trivial⟩
  by_cases t1 : byteAt p o = 1
  · have fz : faultNat p L o = 0 := by simp [faultNat, t1]
    have fr := frame_one p L o lt hL t1
    have e : endNat p L o = o + 1 := by simp [endNat, t1]
    obtain ⟨ihw, ihf⟩ := ih (L - (o + 1)) (by omega) (o + 1) s rfl (by omega)
    have r0 : ruleNatS o 1 (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) = 0 := by
      simp [ruleNatS]
    have u0 : unsNat 1 (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) = false := by
      simp [unsNat]
    have b0 : bitNat 1 (byteAt p (o + 1)) = 0 := by simp [bitNat]
    have good : GoodFrom p L o s ↔ GoodFrom p L (o + 1) s := by
      unfold GoodFrom
      rw [fr]
      simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
      constructor
      · rintro ⟨h1, ⟨-, h2⟩, ⟨-, h3⟩, ⟨-, h4⟩, h5⟩
        exact ⟨h1, h2, h3, h4, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h1, ⟨local_single o 1 (Or.inr rfl), h2⟩, ⟨fun b _ => apart_nop _, h3⟩,
          ⟨by simp [Free, kbit, single_kind 1 (Or.inr rfl)], h4⟩, h5⟩
    rw [walkBad, anyKind, framedFrom]
    simp only [lt, ↓reduceDIte, fz, ne_eq, not_true_eq_false, ↓reduceIte, t1, e, r0, u0, b0,
      Nat.and_zero, Nat.zero_and, Nat.or_zero, bne_self_eq_false, Bool.false_or, Bool.false_and,
      true_and]
    rw [good]
    have k1 : (1 == 136) = false := by decide
    simp only [k1, Bool.false_or]
    exact ⟨ihw, ihf⟩
  have t01 : ¬ (byteAt p o = 0 ∨ byteAt p o = 1) := fun c => c.elim t0 t1
  by_cases fz : faultNat p L o ≠ 0
  · have fe := frame_fault p L o lt hL t01 fz
    have nog : ¬ GoodFrom p L o s := fun g => fe g.1
    rw [walkBad]
    simp only [lt, ↓reduceDIte, fz, ne_eq, not_false_eq_true, ↓reduceIte, Bool.true_eq_false,
      nog, false_and, not_false_eq_true, IsEmpty.forall_iff, and_self]
  have fz : faultNat p L o = 0 := by omega
  obtain ⟨more, l2, fit, e, fr⟩ := frame_tlv p L o lt hL o0 t01 fz
  obtain ⟨ihw, ihf⟩ := ih (L - (o + byteAt p (o + 1))) (by omega) (o + byteAt p (o + 1))
    (s ||| bitNat (byteAt p o) (byteAt p (o + 1))) rfl (by omega)
  -- The option and what the spec reads of it.
  generalize hd : (area p L (o + 2)).take (byteAt p (o + 1) - 2) = d at fr
  have rule : ruleNatS o (byteAt p o) (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) = 0 ↔
      ipv4OptionErrors o (.tlv (byteAt p o) (byteAt p (o + 1)) d) true = [] := by
    rw [← rule_bytesS p L o (byteAt p o) _ l2 fit, hd]
    exact rule_send_iff o _ _ d t01
  have sec : (byteAt p o = 130 && (byteAt p (o + 1) ≠ 11 ||
        !secNat (byteAt p (o + 2) * 256 + byteAt p (o + 3)))) = false ↔
      SecClause (decodeIpv4Option (.tlv (byteAt p o) (byteAt p (o + 1)) d)) := by
    apply sec_tlv
    intro l11
    rw [← hd, byteAt_area p L (o + 2) _ 0 (by omega) (by omega),
      byteAt_area p L (o + 2) _ 1 (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  have bit := bitNat_kind (byteAt p o) (byteAt p (o + 1)) d
  have good : GoodFrom p L o s ↔
      LocalOK (o, .tlv (byteAt p o) (byteAt p (o + 1)) d) ∧
      Free s (decodeIpv4Option (.tlv (byteAt p o) (byteAt p (o + 1)) d)).onceKind ∧
      GoodFrom p L (o + byteAt p (o + 1)) (s ||| bitNat (byteAt p o) (byteAt p (o + 1))) := by
    unfold GoodFrom
    rw [fr, bit]
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    have fo : ∀ x : Nat × RawOption,
        Free (s ||| kbit (decodeIpv4Option (.tlv (byteAt p o) (byteAt p (o + 1)) d)).onceKind)
          (decodeIpv4Option x.2).onceKind ↔
        Free s (decodeIpv4Option x.2).onceKind ∧
          IpSpec.Interface.SenderApart (decodeIpv4Option (.tlv (byteAt p o) (byteAt p (o + 1)) d))
            (decodeIpv4Option x.2) := by
      intro x
      rw [free_or, free_apart]
    simp only [fo]
    constructor
    · rintro ⟨h1, ⟨l, h2⟩, ⟨a, h3⟩, ⟨f, h4⟩, h5⟩
      exact ⟨l, f, h1, h2, h3, fun x m => ⟨h4 x m, a x m⟩, h5⟩
    · rintro ⟨l, f, h1, h2, h3, h4, h5⟩
      exact ⟨h1, ⟨l, h2⟩, ⟨fun x m => (h4 x m).2, h3⟩, ⟨f, fun x m => (h4 x m).1⟩, h5⟩
  rw [walkBad, anyKind, framedFrom]
  simp only [lt, ↓reduceDIte, fz, ne_eq, not_true_eq_false, ↓reduceIte, t0, e]
  rw [good]
  refine ⟨?_, fun ⟨_, _, g⟩ => ⟨trivial, ihf g⟩⟩
  dsimp only [LocalOK, Free]
  rw [← rule, ← sec, ← bit]
  simp only [Bool.or_eq_false_iff]
  rw [ihw]
  unfold unsNat
  generalize ruleNatS o (byteAt p o) (byteAt p (o + 1)) (byteAt p (o + 2)) (byteAt p (o + 3)) = R
  generalize GoodFrom p L (o + byteAt p (o + 1)) (s ||| bitNat (byteAt p o) (byteAt p (o + 1))) = G
  generalize anyKind p L 136 (o + byteAt p (o + 1)) = K
  generalize secNat (byteAt p (o + 2) * 256 + byteAt p (o + 3)) = c
  generalize bitNat (byteAt p o) (byteAt p (o + 1)) = b
  generalize byteAt p (o + 1) = len
  generalize byteAt p o = t
  cases c <;> cases K <;> by_cases h136 : t = 136 <;> by_cases h130 : t = 130 <;>
    simp [h136, h130]

/-- From offset 20 with nothing seen, the walk's rules are the spec's sender
rules on the area. -/
theorem good_top (p : List UInt8) (L : Nat) :
    GoodFrom p L 20 0 ↔
      (∀ e, ¬ Ipv4OptionsError (area p L 20) e true) ∧ IpSpec.SecurityOk (area p L 20) := by
  unfold GoodFrom
  constructor
  · rintro ⟨h1, h2, h3, -, h5⟩
    refine ⟨IpSpec.Interface.sender_options_no_errors _ h1 (fun it m => (h2 it m).1) h3 h5, ?_⟩
    intro o mo
    obtain ⟨it, m, rfl⟩ := List.mem_map.mp mo
    exact (h2 it m).2
  · rintro ⟨valid, sec⟩
    obtain ⟨framed, clear, apart, padding⟩ := IpSpec.Interface.sender_options_facts _ valid
    exact ⟨framed, fun it m => ⟨clear it m, sec _ (List.mem_map_of_mem m)⟩, apart,
      fun it _ => free_zero _, padding⟩

/-- The whole walk: it finds nothing exactly when the area meets the sender
rules and has no Stream Identifier along it; an area that meets the sender
rules frames along the walk. -/
theorem walk_top (p : List UInt8) (L : Nat) (hL : L ≤ p.length) :
    (walkBad p L 20 0 = false ↔
      ((∀ e, ¬ Ipv4OptionsError (area p L 20) e true) ∧ IpSpec.SecurityOk (area p L 20)) ∧
        anyKind p L 136 20 = false) ∧
    ((∀ e, ¬ Ipv4OptionsError (area p L 20) e true) ∧ IpSpec.SecurityOk (area p L 20) →
      framedFrom p L 20) := by
  obtain ⟨w, f⟩ := walk_spec p L hL _ 20 0 rfl (by omega)
  rw [good_top] at w f
  exact ⟨w, f⟩

theorem loop_at_end (h : Slice U8) (L : Usize) (seen : U8) (bad : Bool) :
    options.sendable_options4_loop h L L seen bad = ok bad := by
  unfold options.sendable_options4_loop
  simp

theorem bne_usize (a : Usize) : (a != 0#usize) = (a.val != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, not_iff_not]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem bne_u8 (a : U8) : (a != 0#u8) = (a.val != 0) := by
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, not_iff_not]
  exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩

theorem area_mid (X A Y : List UInt8) (hX : X.length = 20) :
    area (X ++ A ++ Y) (20 + A.length) 20 = A := by
  unfold area
  rw [List.take_left' (by simp [hX]), List.drop_left' hX]

/-- The translated loop is `walkBad` on every input. -/
theorem sendable_options4_loop_spec (h : Slice U8) (L : Usize) (hL : L.val ≤ 60) :
    ∀ n (o : Usize) (seen : U8) (bad : Bool), L.val - o.val = n → 0 < o.val →
      options.sendable_options4_loop h L o seen bad =
        ok (bad || walkBad (octets h.val) L.val o.val seen.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o seen bad hn o0
  unfold options.sendable_options4_loop
  rw [walkBad]
  by_cases lt : o.val < L.val
  swap
  · have stop : ¬ o < L := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp [stop, lt]
  have go : o < L := (UScalar.lt_equiv _ _).mpr lt
  simp only [go, ↓reduceIte, lt, ↓reduceDIte]
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (framing_fault_step h L o (by omega))
  simp only [hv, bind_ok]
  by_cases vz : v.val = 0
  swap
  · have nv : (v != 0#usize) = true := by simp [bne_usize, vz]
    have fz : faultNat (octets h.val) L.val o.val ≠ 0 := by rw [← hvv]; exact vz
    simp [nv, fz, loop_at_end]
  have nv : (v != 0#usize) = false := by simp [bne_usize, vz]
  have fz : faultNat (octets h.val) L.val o.val = 0 := by rw [← hvv, vz]
  simp only [nv, Bool.false_eq_true, ↓reduceIte, fz, ne_eq, not_true_eq_false]
  obtain ⟨b0, hb0, hb0v⟩ := ok_of_spec (byte_at_step h o)
  simp only [hb0, bind_ok]
  by_cases z : byteAt (octets h.val) o.val = 0
  · have : b0 = 0#u8 := UScalar.eq_of_val_eq (by simp [hb0v, z])
    simp only [this, ↓reduceIte, z]
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (Usize.add_spec (x := o) (y := 1#usize) (by scalar_tac))
    simp at ha1v
    simp only [ha1, bind_ok, options.nonzero]
    rw [nonzero_loop_spec h L _ a1 false rfl, Bool.false_or]
    simp only [bind_ok]
    rw [loop_at_end, ha1v]
  have nz : b0 ≠ 0#u8 := by rintro rfl; simp [← hb0v] at z
  simp only [nz, ↓reduceIte, z]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (option_rule_send_step h o (by omega))
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (unsendable_step h o (by omega))
  obtain ⟨bit, hbit, hbitv⟩ := ok_of_spec (once_bit_step h o (by omega))
  obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h L o (by omega))
  have gt := endNat_gt (octets h.val) L.val o.val lt
  have a1le : a1.val ≤ L.val := by
    rw [ha1v]; unfold endNat; unfold faultNat at fz; split_ifs at fz ⊢ <;> omega
  simp only [hi2, hb, hbit, ha1, lift, bind_ok]
  rw [ih (L.val - a1.val) (by omega) a1 _ _ rfl (by omega), ha1v]
  simp only [bne_usize, bne_u8, UScalar.val_and, UScalar.val_or, hi2v, hbv, hbitv]
  simp only [Bool.or_assoc]
  rfl

/-- `sendable_options4` on any header slice and any end up to 60 within it:
true exactly when the area meets the sender rules (`Ipv4OptionsError` in
sender mode finds nothing, `SecurityOk`) and the walk meets no Stream
Identifier; an area that meets the sender rules frames along the walk. -/
theorem sendable_options4_spec (h : Slice U8) (L : Usize) (hL : L.val ≤ 60)
    (hlen : L.val ≤ h.val.length) :
    ∃ b, options.sendable_options4 h L = ok b ∧
      (b = true ↔
        ((∀ e, ¬ Ipv4OptionsError (area (octets h.val) L.val 20) e true) ∧
          IpSpec.SecurityOk (area (octets h.val) L.val 20)) ∧
        anyKind (octets h.val) L.val 136 20 = false) ∧
      ((∀ e, ¬ Ipv4OptionsError (area (octets h.val) L.val 20) e true) ∧
          IpSpec.SecurityOk (area (octets h.val) L.val 20) →
        framedFrom (octets h.val) L.val 20) := by
  have pl : L.val ≤ (octets h.val).length := by simp [octets]; exact hlen
  obtain ⟨w, f⟩ := walk_top (octets h.val) L.val pl
  refine ⟨!walkBad (octets h.val) L.val 20 0, ?_, ?_, f⟩
  · unfold options.sendable_options4
    rw [sendable_options4_loop_spec h L hL _ 20#usize 0#u8 false rfl (by simp)]
    simp
  · rw [← w]
    simp

end Walk

/-! ## Where the header of a send ends -/

section Header

variable {B : Type}

/-- The options clauses of `Sendable4`: at most 40 octets, `SendOptions4`,
a Strict Source Route only to a directly reachable destination (`reachable4`:
RFC 1122 3.2.1.8(c), RFC 791 3.1, RFC 3927 2.6.2), and no Stream Identifier
(RFC 1122 3.2.1.8(b)). -/
def HeaderOK4 (cfg : IpSpec.Config) (m : IpSpec.Machine) (r : IpSpec.Send) : Prop :=
  r.options.length ≤ 40 ∧ IpSpec.SendOptions4 m r ∧
  ((IpSpec.optionList 40 r.options).any (fun o => byteAt o 0 == 137) = true →
    IpSpec.reachable4 cfg r.source r.destination = true) ∧
  (IpSpec.optionList 40 r.options).all (fun o => byteAt o 0 != 136) = true

theorem any_false_all {α : Type} (l : List α) (f : α → Bool) :
    l.any f = false ↔ l.all (fun x => !f x) = true := by
  simp [List.any_eq_false, List.all_eq_true]

/-- `header_end4` on every input: some exactly when the options clauses of
`Sendable4` hold for the request whose options are `asked` and whose
addresses are `src` and `dst`, and then the header ends at
`20 + 4 * ceil(len / 4)`. -/
theorem header_end4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (asked : Slice U8) (src dst : U32)
    (r : IpSpec.Send) (ho : r.options = octets asked.val) (hs : r.source = a4 src)
    (hd : r.destination = a4 dst) :
    ∃ result, send.Ip.header_end4 inst s asked src dst = ok result ∧
      (result.isSome = true ↔ HeaderOK4 (conf s.config Q S F H) m r) ∧
      ∀ e, result = some e → e.val = 20 + 4 * ((r.options.length + 3) / 4) := by
  have al : (octets asked.val).length = asked.length := octets_length _
  have rl : r.options.length = asked.length := by rw [ho, al]
  have src4 : r.source.length = 4 := by rw [hs]; simp [a4, FictionetSpec.Ip.natBytes]
  have lv : (Slice.len asked).val = asked.length := Slice.len_val asked
  by_cases big : 40 < asked.length
  · unfold send.Ip.header_end4
    have g40 : (40#usize).val < (Slice.len asked).val := by rw [lv]; simpa using big
    have gt : Slice.len asked > 40#usize := (UScalar.lt_equiv _ _).mpr g40
    refine ⟨none, by simp [gt], ?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨h40, -⟩
    omega
  have h40 : asked.length ≤ 40 := by omega
  have ngt : ¬ Slice.len asked > 40#usize := fun c => by
    have := (UScalar.lt_equiv _ _).mp c; scalar_tac
  obtain ⟨e, out', hpad, hev, hout⟩ := pad_options4_spec (Array.repeat 72#usize 0#u8) asked h40
  have X72 : (octets (Array.repeat 72#usize 0#u8).val).length = 72 := by simp [octets]
  have P72 : (octets out'.to_slice.val).length = 72 := by simp [octets]
  have pl := padArea_length (octets asked.val)
  rw [al] at pl
  have eL : e.val = 20 + (padArea (octets asked.val)).length := by rw [pl, hev]
  have hP : octets out'.to_slice.val = (octets (Array.repeat 72#usize 0#u8).val).take 20 ++
      padArea (octets asked.val) ++ (octets (Array.repeat 72#usize 0#u8).val).drop e.val := by
    simpa using hout
  have areaEq : area (octets out'.to_slice.val) e.val 20 = IpSpec.paddedOptions4 r := by
    rw [hP, eL, area_mid _ _ _ (by rw [List.length_take, X72]; rfl)]
    simp [padArea, IpSpec.paddedOptions4, ho]
  have T72 : out'.to_slice.val.length = 72 := by simp
  obtain ⟨b, hb, hbv, hbf⟩ := sendable_options4_spec out'.to_slice e (by omega) (by omega)
  rw [areaEq] at hbv hbf
  have opts := IpSpec.sendOptions4_iff m r src4 (by omega)
  have walk : ∀ k, k ≠ 0 → k ≠ 1 → framedFrom (octets out'.to_slice.val) e.val 20 →
      anyKind (octets out'.to_slice.val) e.val k 20 =
        (IpSpec.optionList 40 r.options).any (fun o => byteAt o 0 == k) := by
    intro k k0 k1 framed
    rw [hP, eL] at framed ⊢
    rw [ho]
    exact anyKind_optionList _ _ _ k k0 k1 (by omega) (by rw [al]; omega) framed
  have run : send.Ip.header_end4 inst s asked src dst =
      (do
        let b ← options.sendable_options4 out'.to_slice e
        if b then
          let b1 ← options.strict_route4 out'.to_slice e
          let b2 ← send.Ip.reachable4 inst s src dst
          if b1 && !b2 then ok none else ok (some e)
        else ok none) := by
    unfold send.Ip.header_end4
    simp [ngt, hpad, full_slice]
  rw [run, hb]
  simp only [bind_ok]
  by_cases bt : b = true
  · obtain ⟨⟨valid, sec⟩, no136⟩ := hbv.mp bt
    have framed := hbf ⟨valid, sec⟩
    rw [walk 136 (by decide) (by decide) framed, any_false_all] at no136
    rw [strict_route4_spec _ _ (by omega), reachable4_spec inst s src dst,
      walk 137 (by decide) (by decide) framed]
    simp only [bt, ↓reduceIte, bind_ok, ← hs, ← hd]
    have ok4 : IpSpec.SendOptions4 m r := opts.mpr ⟨valid, sec⟩
    by_cases strict : (IpSpec.optionList 40 r.options).any (fun o => byteAt o 0 == 137) = true
    · by_cases conn : IpSpec.reachable4 (conf s.config Q S F H) r.source r.destination = true
      · refine ⟨some e, by simp [strict, conn], ?_, ?_⟩
        · simp only [Option.isSome_some, true_iff]
          exact ⟨by omega, ok4, fun _ => conn, by simpa using no136⟩
        · intro x hx; cases hx; rw [hev, rl]
      · refine ⟨none, by simp [strict, conn], ?_, by simp⟩
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rintro ⟨-, -, c, -⟩
        exact conn (c strict)
    · refine ⟨some e, by simp [strict], ?_, ?_⟩
      · simp only [Option.isSome_some, true_iff]
        exact ⟨by omega, ok4, fun c => absurd c strict, by simpa using no136⟩
      · intro x hx; cases hx; rw [hev, rl]
  · have bf : b = false := by simpa using bt
    refine ⟨none, by simp [bf], ?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨-, ok4, -, no136⟩
    obtain ⟨valid, sec⟩ := opts.mp ok4
    have framed := hbf ⟨valid, sec⟩
    apply bt
    apply hbv.mpr
    refine ⟨⟨valid, sec⟩, ?_⟩
    rw [walk 136 (by decide) (by decide) framed, any_false_all]
    simpa using no136

end Header

end IpRust

#print axioms IpRust.option_rule_send_step
#print axioms IpRust.unsendable_step
#print axioms IpRust.nonzero_loop_spec
#print axioms IpRust.walk_top
#print axioms IpRust.sendable_options4_spec
#print axioms IpRust.header_end4_spec
