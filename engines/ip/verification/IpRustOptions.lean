import IpRustStarts
import Table

/-! # The IPv4 option checks are the spec's

`options_fault4_spec`: on a received header of `ihl` octets, the translated
`options::options_fault4` returns the offset `IpSpec.optionsFault4` gives
(the pointer of the Parameter Problem the options call for), or none exactly
when the spec finds no fault. The proof follows the options area one option
at a time, as `FictionetSpec.Ip.frameIpv4Options` frames it: a framing fault
anywhere wins, otherwise the first rule (`ipv4OptionErrors`) of the first
option that breaks one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

theorem octet_toNat (b : U8) : (octet b).toNat = b.val := by
  simp [octet, UInt8.toNat]

theorem byte_at_spec (h : Slice U8) (i : Usize) :
    ∃ b, wire.byte_at h i = ok b ∧ b.val = FictionetSpec.Ip.byteAt (octets h.val) i.val := by
  unfold wire.byte_at core.slice.Slice.get
  simp only [core.slice.index.Usize.get, bind_ok]
  simp only [FictionetSpec.Ip.byteAt, octets, List.getElem?_map]
  cases (h.val)[i.val]? <;> simp [octet_toNat]

@[step]
theorem byte_at_step (h : Slice U8) (i : Usize) :
    wire.byte_at h i ⦃ b => b.val = FictionetSpec.Ip.byteAt (octets h.val) i.val ⦄ := by
  obtain ⟨b, hb, hv⟩ := byte_at_spec h i
  rw [hb]
  simpa using hv

/-! ## The checks as numbers

Each translated check, read as a function of the octets it reads. -/

section Numbers

open FictionetSpec.Ip (byteAt)

/-- `framing_fault`: the pointer of a framing fault of the option at `o`
of a header of `L` octets, or 0. -/
def faultNat (p : List UInt8) (L o : Nat) : Nat :=
  if byteAt p o = 0 ∨ byteAt p o = 1 then 0
  else if L ≤ o + 1 then o
  else if byteAt p (o + 1) < 2 then o + 1
  else if L - o < byteAt p (o + 1) then o + 1
  else 0

/-- `option_end`: where the option after the one at `o` starts. -/
def endNat (p : List UInt8) (L o : Nat) : Nat :=
  if byteAt p o = 0 then L
  else if byteAt p o = 1 then o + 1
  else if byteAt p (o + 1) < 2 then L
  else o + byteAt p (o + 1)

/-- `timestamp_rule` on arrival: the first broken rule of a Timestamp of
length `len`, pointer `ptr` and overflow and flag octet `flags`, or 0. -/
def tsNat (o len ptr flags : Nat) : Nat :=
  if len < 4 then o + 1
  else if ptr < 5 then o + 2
  else if flags % 16 ≠ 0 ∧ flags % 16 ≠ 1 ∧ flags % 16 ≠ 3 then o + 3
  else if ptr ≤ len then
    (if (ptr - 5) % (if flags % 16 = 0 then 4 else 8) ≠ 0 then o + 2
     else if len < ptr + (if flags % 16 = 0 then 4 else 8) - 1 then o + 2
     else 0)
  else if flags / 16 = 15 then o + 3
  else 0

/-- `route_rule`: the first broken rule of a route option, or 0. -/
def routeNat (o len ptr : Nat) : Nat :=
  if len < 3 then o + 1
  else if (len - 3) % 4 ≠ 0 then o + 1
  else if ptr < 4 then o + 2
  else if len < ptr then 0
  else if ptr % 4 ≠ 0 then o + 2
  else if len < ptr + 3 then o + 2
  else 0

/-- `option_rule` on arrival. -/
def ruleNat (o t len ptr flags : Nat) : Nat :=
  if t = 0 ∨ t = 1 then 0
  else if t = 68 then tsNat o len ptr flags
  else if t = 131 ∨ t = 137 ∨ t = 7 then routeNat o len ptr
  else if t = 148 ∧ len ≠ 4 then o + 1
  else 0

end Numbers

section Translated

open FictionetSpec.Ip (byteAt)

variable (h : Slice U8)

@[step]
theorem framing_fault_step (ihl o : Usize) (hat : o.val ≤ 60) :
    options.framing_fault h ihl o ⦃ v => v.val = faultNat (octets h.val) ihl.val o.val ⦄ := by
  unfold options.framing_fault
  step* <;> simp_all [faultNat, u_eq]
  split_ifs <;> omega

@[step]
theorem option_end_step (ihl o : Usize) (hat : o.val ≤ 60) :
    options.option_end h ihl o ⦃ v => v.val = endNat (octets h.val) ihl.val o.val ⦄ := by
  unfold options.option_end
  step* <;> simp_all [endNat, u_eq]

@[step]
theorem timestamp_rule_step (o len : Usize) (hat : o.val ≤ 60) (hlen : len.val ≤ 255) :
    options.timestamp_rule h o len false ⦃ v => v.val = tsNat o.val len.val
      (byteAt (octets h.val) (o.val + 2)) (byteAt (octets h.val) (o.val + 3)) ⦄ := by
  unfold options.timestamp_rule
  step* <;> (try (split <;> step*)) <;> simp_all [tsNat, u_eq] <;> (try split_ifs) <;> omega

@[step]
theorem route_rule_step (o len : Usize) (hat : o.val ≤ 60) (hlen : len.val ≤ 255) :
    options.route_rule h o len ⦃ v => v.val = routeNat o.val len.val
      (byteAt (octets h.val) (o.val + 2)) ⦄ := by
  unfold options.route_rule
  step* <;> simp_all [routeNat, u_eq] <;> (try split_ifs) <;> omega

@[step]
theorem option_rule_step (o : Usize) (hat : o.val ≤ 60) :
    options.option_rule h o false ⦃ v => v.val = ruleNat o.val (byteAt (octets h.val) o.val)
      (byteAt (octets h.val) (o.val + 1)) (byteAt (octets h.val) (o.val + 2))
      (byteAt (octets h.val) (o.val + 3)) ⦄ := by
  unfold options.option_rule
  step* <;> simp_all [ruleNat, u_eq]
  split_ifs <;> omega

@[step]
theorem earlier_step (first fault : Usize) :
    options.earlier first fault ⦃ v => v.val = if first.val ≠ 0 then first.val else fault.val ⦄ := by
  unfold options.earlier
  split <;> simp_all [u_eq]

end Translated

/-! ## The spec, one option at a time -/

section Spec

open FictionetSpec.Ip (byteAt frameIpv4Options interpretAll ipv4OptionErrors Ipv4Error RawOption)

/-- The options area from header offset `o` of a header of `L` octets. -/
def area (p : List UInt8) (L o : Nat) : List UInt8 := (p.take L).drop o

/-- The pointer of a Parameter Problem an option error calls for (every
option error calls for one; 20 is `optionFault`'s fallback). -/
def pt (e : Ipv4Error) : Nat :=
  match e.report with
  | .parameterProblem _ q => q
  | _ => 20

/-- The first error interpreting framed options, if any. -/
def interpErr (items : List (Nat × RawOption)) : Option Ipv4Error :=
  match interpretAll items with
  | .error e => some e
  | .ok _ => none

/-- What the loop returns from offset `o` with `first` the earliest rule
fault so far (0 for none): a framing fault from `o` on wins; else the fault
found so far; else the first rule fault from `o` on. -/
def faultFrom (p : List UInt8) (L o first : Nat) : Option Nat :=
  match (frameIpv4Options o (area p L o)).error with
  | some e => some (pt e)
  | none => if first ≠ 0 then some first else (interpErr (frameIpv4Options o (area p L o)).items).map pt

theorem interp_single (q t : Nat) (rest : List (Nat × RawOption)) :
    interpErr ((q, .single t) :: rest) = interpErr rest := by
  unfold interpErr
  simp only [interpretAll, FictionetSpec.Ip.interpretIpv4Option, ipv4OptionErrors]
  cases interpretAll rest false <;> rfl

theorem interp_tlv (q t len : Nat) (d : List UInt8) (rest : List (Nat × RawOption)) :
    interpErr ((q, .tlv t len d) :: rest) =
      match ipv4OptionErrors q (.tlv t len d) false with
      | [] => interpErr rest
      | e :: _ => some e := by
  unfold interpErr
  simp only [interpretAll, FictionetSpec.Ip.interpretIpv4Option]
  cases ipv4OptionErrors q (.tlv t len d) false <;> cases interpretAll rest false <;> rfl

theorem errors_pt (q t len : Nat) (d : List UInt8) :
    ∀ e ∈ ipv4OptionErrors q (.tlv t len d) false, q < pt e := by
  have all : (ipv4OptionErrors q (.tlv t len d) false).all (fun e => decide (q < pt e)) = true := by
    simp only [ipv4OptionErrors]
    split_ifs <;> simp [pt, FictionetSpec.Ip.Ipv4Error.report]
  simpa using all

/-- The first rule fault of a framed option, as `option_rule` reads it. -/
theorem rule_spec (q t len : Nat) (d : List UInt8) :
    (match ipv4OptionErrors q (.tlv t len d) false with
      | [] => 0
      | e :: _ => pt e) = ruleNat q t len (byteAt d 0) (byteAt d 1) := by
  simp only [ipv4OptionErrors, ruleNat]
  generalize byteAt d 0 = ptr
  generalize byteAt d 1 = fl
  by_cases t68 : t = 68
  · simp only [t68, ↓reduceIte]
    unfold tsNat
    by_cases a : len < 4
    · simp [a, pt, FictionetSpec.Ip.Ipv4Error.report]
    by_cases b : ptr < 5
    · simp [a, b, pt, FictionetSpec.Ip.Ipv4Error.report]
    by_cases c : fl % 16 ≠ 0 ∧ fl % 16 ≠ 1 ∧ fl % 16 ≠ 3
    · simp [a, b, c, pt, FictionetSpec.Ip.Ipv4Error.report]
    have c' : fl % 16 = 0 ∨ fl % 16 = 1 ∨ fl % 16 = 3 := by omega
    have b' : ptr ≥ 5 := by omega
    simp only [a, b, c, c', b', ↓reduceIte, true_and, List.nil_append]
    by_cases e : ptr ≤ len
    · simp only [e, true_and, ↓reduceIte, not_lt.mpr e, false_and, List.append_nil]
      by_cases f : (ptr - 5) % (if fl % 16 = 0 then 4 else 8) ≠ 0
      · simp [f, pt, FictionetSpec.Ip.Ipv4Error.report]
      · simp only [f, ↓reduceIte, List.nil_append]
        by_cases g : len < ptr + (if fl % 16 = 0 then 4 else 8) - 1
        · have g' : ptr + (if fl % 16 = 0 then 4 else 8) - 1 > len := g
          simp [g', pt, FictionetSpec.Ip.Ipv4Error.report]
        · have g' : ¬ptr + (if fl % 16 = 0 then 4 else 8) - 1 > len := g
          simp [g']
    · have e' : len < ptr := by omega
      simp only [e, false_and, ↓reduceIte, List.nil_append, e', true_and]
      by_cases f : fl / 16 = 15
      · simp [f, pt, FictionetSpec.Ip.Ipv4Error.report]
      · simp [f]
  · simp only [t68, ↓reduceIte]
    by_cases r : t = 131 ∨ t = 137 ∨ t = 7
    · have n01 : ¬(t = 0 ∨ t = 1) := by omega
      simp only [r, ↓reduceIte, n01]
      unfold routeNat
      by_cases a : len < 3
      · simp [a, pt, FictionetSpec.Ip.Ipv4Error.report]
      by_cases b : (len - 3) % 4 ≠ 0
      · simp [a, b, pt, FictionetSpec.Ip.Ipv4Error.report]
      by_cases c : ptr < 4
      · simp [a, b, c, pt, FictionetSpec.Ip.Ipv4Error.report]
      have c' : ptr ≥ 4 := by omega
      simp only [a, b, c, c', ↓reduceIte, true_and, List.nil_append, ne_eq]
      by_cases e : len < ptr
      · have e' : ¬ptr ≤ len := by omega
        simp [e, e']
      have e' : ptr ≤ len := by omega
      by_cases f : ptr % 4 ≠ 0
      · simp [e, e', f, pt, FictionetSpec.Ip.Ipv4Error.report]
      by_cases g : len < ptr + 3
      · simp [e, e', f, g, pt, FictionetSpec.Ip.Ipv4Error.report]
      · simp [e, e', f, g]
    · simp only [r, ↓reduceIte]
      by_cases n01 : t = 0 ∨ t = 1
      · have : ¬(t = 148 ∧ len ≠ 4) := by omega
        simp [n01, this]
      · by_cases a : t = 148 ∧ len ≠ 4
        · simp [a, pt, FictionetSpec.Ip.Ipv4Error.report]
        · simp [n01, a]

theorem area_cons (p : List UInt8) (L o : Nat) (ho : o < L) (hL : L ≤ p.length) :
    area p L o = p[o] :: area p L (o + 1) := by
  unfold area
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem area_nil (p : List UInt8) (L o : Nat) (ho : L ≤ o) : area p L o = [] := by
  unfold area
  simp; omega

theorem area_length (p : List UInt8) (L o : Nat) (hL : L ≤ p.length) :
    (area p L o).length = L - o := by
  unfold area
  simp; omega

theorem area_drop (p : List UInt8) (L o k : Nat) :
    (area p L o).drop k = area p L (o + k) := by
  unfold area
  simp [List.drop_drop]

theorem byteAt_area (p : List UInt8) (L o m k : Nat) (hk : k < m) (hL : o + k < L) :
    byteAt ((area p L o).take m) k = byteAt p (o + k) := by
  unfold area byteAt
  simp [List.getElem?_drop, hk, hL]

theorem byteAt_head (p : List UInt8) (o : Nat) (ho : o < p.length) :
    p[o].toNat = byteAt p o := by
  simp [byteAt, List.getElem?_eq_getElem ho]

/-- The rule of a framed option read from its data is the rule read from the
header: a check reads an octet only where the option holds it. -/
theorem rule_bytes (p : List UInt8) (L o t len : Nat) (h2 : 2 ≤ len) (hfit : o + len ≤ L) :
    ruleNat o t len (byteAt ((area p L (o + 2)).take (len - 2)) 0)
      (byteAt ((area p L (o + 2)).take (len - 2)) 1) =
    ruleNat o t len (byteAt p (o + 2)) (byteAt p (o + 3)) := by
  by_cases four : 4 ≤ len
  · rw [byteAt_area p L (o + 2) (len - 2) 0 (by omega) (by omega),
      byteAt_area p L (o + 2) (len - 2) 1 (by omega) (by omega)]
  by_cases three : len = 3
  · rw [byteAt_area p L (o + 2) (len - 2) 0 (by omega) (by omega)]
    subst three
    simp [ruleNat, tsNat]
  · have two : len = 2 := by omega
    subst two
    simp [ruleNat, tsNat, routeNat]

theorem faultFrom_end (p : List UInt8) (L o first : Nat) (ho : L ≤ o) :
    faultFrom p L o first = if first ≠ 0 then some first else none := by
  unfold faultFrom
  rw [area_nil p L o ho]
  simp [frameIpv4Options, interpErr, interpretAll]

end Spec

/-! ## The loop -/

section Loop

open FictionetSpec.Ip (byteAt frameIpv4Options ipv4OptionErrors)

theorem loop_spec (h : Slice U8) (ihl : Usize) (hL : ihl.val ≤ 60)
    (hlen : ihl.val ≤ h.val.length) :
    ∀ n (o first : Usize), ihl.val - o.val = n → o.val ≤ ihl.val → 20 ≤ o.val →
      options.options_fault4_loop h ihl o first ⦃ r =>
        r.map (·.val) = faultFrom (octets h.val) ihl.val o.val first.val ⦄ := by
  have hp : (octets h.val).length = h.val.length := by simp [octets]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o first hn ho h20
  unfold options.options_fault4_loop
  by_cases lt : o.val < ihl.val
  · have go : o < ihl := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte]
    obtain ⟨v, hv, hvv⟩ := ok_of_spec (framing_fault_step h ihl o (by omega))
    simp only [hv, bind_ok]
    have harea := area_cons (octets h.val) ihl.val o.val lt (by omega)
    have ht := byteAt_head (octets h.val) o.val (by omega)
    unfold faultFrom
    rw [harea, frameIpv4Options.eq_def]
    simp only
    rw [ht]
    by_cases vz : v.val = 0
    · -- No framing fault here: the option is framed (or ends the list), and the
      -- loop goes on from the next one.
      have nv : (v != 0#usize) = false := by simp [u_eq, vz]
      simp only [nv, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (option_rule_step h o (by omega))
      obtain ⟨f1, hf1, hf1v⟩ := ok_of_spec (earlier_step first i)
      obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h ihl o (by omega))
      have fz : faultNat (octets h.val) ihl.val o.val = 0 := by rw [← hvv, vz]
      have a1le : a1.val ≤ ihl.val ∧ o.val < a1.val := by
        rw [ha1v]; unfold endNat; unfold faultNat at fz
        split_ifs at fz ⊢ <;> omega
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih (ihl.val - a1.val) (by omega) a1 f1 rfl a1le.1 (by omega))
      simp only [hi, hf1, ha1, hr, bind_ok]
      simp only [WP.spec_ok]
      rw [hrv]
      by_cases t0 : byteAt (octets h.val) o.val = 0
      · have e : a1.val = ihl.val := by rw [ha1v]; simp [endNat, t0]
        have r0 : i.val = 0 := by rw [hiv]; simp [ruleNat, t0]
        rw [e, faultFrom_end _ _ _ _ (le_refl _), hf1v, r0]
        simp only [t0, ↓reduceIte, interp_single]
        by_cases fz : first.val = 0 <;> simp [fz, interpErr, FictionetSpec.Ip.interpretAll]
      by_cases t1 : byteAt (octets h.val) o.val = 1
      · have e : a1.val = o.val + 1 := by rw [ha1v]; simp [endNat, t1]
        have r0 : i.val = 0 := by rw [hiv]; simp [ruleNat, t1]
        rw [e, hf1v, r0]
        unfold faultFrom
        by_cases fz : first.val = 0 <;> simp [fz, t1, interp_single]
      · -- A framed option of type, length and data.
        have more : o.val + 1 < ihl.val := by
          unfold faultNat at fz; split_ifs at fz <;> omega
        have harea1 := area_cons (octets h.val) ihl.val (o.val + 1) more (by omega)
        have hl := byteAt_head (octets h.val) (o.val + 1) (by omega)
        have l2 : 2 ≤ byteAt (octets h.val) (o.val + 1) := by
          unfold faultNat at fz; split_ifs at fz <;> omega
        have lfit : byteAt (octets h.val) (o.val + 1) ≤ ihl.val - o.val := by
          unfold faultNat at fz; split_ifs at fz <;> omega
        have e : a1.val = o.val + byteAt (octets h.val) (o.val + 1) := by
          rw [ha1v]; unfold endNat; split_ifs <;> omega
        have dlen := area_length (octets h.val) ihl.val (o.val + 2) (by omega)
        rw [harea1]
        simp only
        rw [hl]
        have framed : ¬(byteAt (octets h.val) (o.val + 1) < 2 ∨
            byteAt (octets h.val) (o.val + 1) - 2 > (area (octets h.val) ihl.val (o.val + 1 + 1)).length) := by
          rw [show o.val + 1 + 1 = o.val + 2 by omega, dlen]; omega
        simp only [t0, t1, ↓reduceIte, framed]
        rw [area_drop, show o.val + 1 + 1 + (byteAt (octets h.val) (o.val + 1) - 2) =
          a1.val by omega, interp_tlv]
        have rule := rule_spec o.val (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (List.take (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 1 + 1)))
        rw [show o.val + 1 + 1 = o.val + 2 by omega] at rule ⊢
        rw [rule_bytes _ _ _ _ _ l2 (by omega), ← hiv] at rule
        have pos := errors_pt o.val (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (List.take (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 2)))
        unfold faultFrom
        rw [hf1v, show o.val + byteAt (octets h.val) (o.val + 1) = a1.val from e.symm]
        revert rule pos
        cases ipv4OptionErrors o.val (.tlv (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (List.take (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 2)))) false with
        | nil =>
          intro rule _
          simp only at rule
          rw [← rule]
          cases (frameIpv4Options a1.val (area (octets h.val) ihl.val a1.val)).error <;>
            by_cases fz : first.val = 0 <;> simp [fz]
        | cons e rest =>
          intro rule pos
          simp only at rule
          have big := pos e (by simp)
          rw [← rule]
          cases (frameIpv4Options a1.val (area (octets h.val) ihl.val a1.val)).error <;>
            by_cases fz : first.val = 0 <;> simp [fz]
          omega
    · -- A framing fault: the loop stops with its pointer.
      have nv : (v != 0#usize) = true := by simp [vz]
      simp only [nv, ↓reduceIte, WP.spec_ok]
      have fnz : faultNat (octets h.val) ihl.val o.val ≠ 0 := by rw [← hvv]; exact vz
      have t01 : ¬(byteAt (octets h.val) o.val = 0 ∨ byteAt (octets h.val) o.val = 1) := by
        intro c; apply fnz; unfold faultNat; simp [c]
      have t0 : byteAt (octets h.val) o.val ≠ 0 := fun c => t01 (Or.inl c)
      have t1 : byteAt (octets h.val) o.val ≠ 1 := fun c => t01 (Or.inr c)
      simp only [t0, t1, ↓reduceIte]
      by_cases last : ihl.val ≤ o.val + 1
      · rw [area_nil _ _ _ last]
        have : v.val = o.val := by rw [hvv]; simp [faultNat, t0, t1, last]
        simp [this, pt, FictionetSpec.Ip.Ipv4Error.report]
      · have harea1 := area_cons (octets h.val) ihl.val (o.val + 1) (by omega) (by omega)
        have hl := byteAt_head (octets h.val) (o.val + 1) (by omega)
        have dlen := area_length (octets h.val) ihl.val (o.val + 1 + 1) (by omega)
        rw [harea1]
        simp only
        rw [hl, dlen]
        have : v.val = o.val + 1 := by
          rw [hvv]; unfold faultNat at fnz ⊢; split_ifs at fnz ⊢ <;> omega
        have bad : byteAt (octets h.val) (o.val + 1) ≤ 1 ∨
            ihl.val - (o.val + 1 + 1) < byteAt (octets h.val) (o.val + 1) - 2 := by
          unfold faultNat at fnz; split_ifs at fnz <;> omega
        simp [bad, this, pt, FictionetSpec.Ip.Ipv4Error.report]
  · have stop : ¬ o < ihl := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp only [stop, ↓reduceIte]
    rw [faultFrom_end _ _ _ _ (by omega)]
    by_cases z : first.val = 0
    · have : first = 0#usize := (u_eq _ _).mpr z
      simp [this]
    · have : first ≠ 0#usize := fun e => z ((u_eq _ _).mp e)
      simp [this, z]

/-- The loop's answer from the start of the options area is the spec's. -/
theorem faultFrom_spec (p : List UInt8) :
    faultFrom p (FictionetSpec.Ip.v4Ihl p * 4) 20 0 = IpSpec.optionsFault4 p := by
  unfold faultFrom IpSpec.optionsFault4 IpSpec.optionFault IpSpec.header4 area interpErr
  rcases hE : (frameIpv4Options 20 ((p.take (FictionetSpec.Ip.v4Ihl p * 4)).drop 20)).error with
    _ | e <;> simp only [hE, ne_eq, not_true_eq_false, ↓reduceIte, Option.map_some] <;> rfl

/-- `options_fault4` on a received header of `ihl` octets (IHL times four,
at least 20, all present) is `IpSpec.optionsFault4`: the Parameter Problem
pointer for its options, or none when they have no fault. -/
theorem options_fault4_spec (h : Slice U8) (ihl : Usize)
    (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets h.val) * 4) (h20 : 20 ≤ ihl.val)
    (hlen : ihl.val ≤ h.val.length) :
    ∃ r, options.options_fault4 h ihl = ok r ∧
      r.map (·.val) = IpSpec.optionsFault4 (octets h.val) := by
  have small : FictionetSpec.Ip.v4Ihl (octets h.val) < 16 := by
    unfold FictionetSpec.Ip.v4Ihl; omega
  unfold options.options_fault4
  obtain ⟨r, hr, hrv⟩ := ok_of_spec
    (loop_spec h ihl (by omega) hlen (ihl.val - 20) 20#usize 0#usize (by simp) (by simp; omega)
      (by simp))
  refine ⟨r, hr, ?_⟩
  rw [hrv, hihl]
  simpa using faultFrom_spec (octets h.val)

end Loop

/-! ## Incomplete source routes (`route_open4` is `routeOpen4`) -/

section Route

open FictionetSpec.Ip (byteAt frameIpv4Options interpretAll ipv4OptionErrors decodeIpv4Option)

@[step]
theorem open_route_step (h : Slice U8) (o : Usize) (hat : o.val ≤ 60) :
    options.open_route h o ⦃ b => b = decide ((byteAt (octets h.val) o.val = 131 ∨
      byteAt (octets h.val) o.val = 137) ∧
      byteAt (octets h.val) (o.val + 2) ≤ byteAt (octets h.val) (o.val + 1)) ⦄ := by
  unfold options.open_route
  step*

/-- Whether an incomplete source route is among the options from offset `o`. -/
def openFrom (p : List UInt8) (L o : Nat) : Bool :=
  match interpretAll (frameIpv4Options o (area p L o)).items with
  | .ok opts => opts.any (fun x => x.2.incompleteRoute)
  | .error _ => false

/-- A route option that breaks no rule is incomplete exactly when its
pointer is at most its length (RFC 791 3.1). -/
theorem incomplete_spec (q t len : Nat) (d : List UInt8) (hd : d.length = len - 2)
    (herr : ipv4OptionErrors q (.tlv t len d) false = []) :
    (decodeIpv4Option (.tlv t len d)).incompleteRoute =
      decide ((t = 131 ∨ t = 137) ∧ byteAt d 0 ≤ len) := by
  by_cases r : t = 131 ∨ t = 137
  · have ok3 : 3 ≤ len ∧ (len - 3) % 4 = 0 := by
      have : t ≠ 68 := by omega
      simp only [ipv4OptionErrors, this, ↓reduceIte] at herr
      split_ifs at herr with a b <;> simp_all
    have rl : FictionetSpec.Ip.routeLen (FictionetSpec.Ip.addrList d.tail) = len := by
      simp [FictionetSpec.Ip.routeLen, FictionetSpec.Ip.addrList, hd]; omega
    rcases r with r | r <;> subst r <;>
      simp [decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.incompleteRoute, rl]
  · have : ¬(t = 131 ∨ t = 137) := r
    simp only [decodeIpv4Option]
    split_ifs <;> simp_all [FictionetSpec.Ip.Ipv4Option.incompleteRoute]

theorem all_single (q t : Nat) (rest : List (Nat × FictionetSpec.Ip.RawOption)) :
    interpretAll ((q, .single t) :: rest) false =
      (interpretAll rest false).map (fun os => (q, decodeIpv4Option (.single t)) :: os) := by
  simp only [interpretAll, FictionetSpec.Ip.interpretIpv4Option, ipv4OptionErrors]
  cases interpretAll rest false <;> rfl

theorem openFrom_end (p : List UInt8) (L o : Nat) (ho : L ≤ o) : openFrom p L o = false := by
  unfold openFrom
  rw [area_nil p L o ho]
  simp [frameIpv4Options, interpretAll]

/-- On options with no fault from `o` on, the loop of `route_open4` from `o`
finds an incomplete source route exactly when the spec does. -/
theorem open_loop_spec (h : Slice U8) (ihl : Usize) (hL : ihl.val ≤ 60)
    (hlen : ihl.val ≤ h.val.length) :
    ∀ n (o : Usize) (op : Bool), ihl.val - o.val = n → o.val ≤ ihl.val → 20 ≤ o.val →
      faultFrom (octets h.val) ihl.val o.val 0 = none →
      options.route_open4_loop h ihl o op ⦃ b => b = (op || openFrom (octets h.val) ihl.val o.val) ⦄ := by
  have hp : (octets h.val).length = h.val.length := by simp [octets]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro o op hn ho h20 clean
  unfold options.route_open4_loop
  by_cases lt : o.val < ihl.val
  · have go : o < ihl := (UScalar.lt_equiv _ _).mpr lt
    simp only [go, ↓reduceIte]
    obtain ⟨b, hb, hbv⟩ := ok_of_spec (open_route_step h o (by omega))
    obtain ⟨a1, ha1, ha1v⟩ := ok_of_spec (option_end_step h ihl o (by omega))
    simp only [hb, ha1, bind_ok]
    have harea := area_cons (octets h.val) ihl.val o.val lt (by omega)
    have ht := byteAt_head (octets h.val) o.val (by omega)
    unfold faultFrom at clean
    unfold openFrom
    rw [harea, frameIpv4Options.eq_def] at clean ⊢
    simp only at clean ⊢
    rw [ht] at clean ⊢
    by_cases t0 : byteAt (octets h.val) o.val = 0
    · have e : a1.val = ihl.val := by rw [ha1v]; simp [endNat, t0]
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih 0 (by omega) a1 (op || b) (by omega) (by omega) (by omega)
          (by rw [e, faultFrom_end _ _ _ _ (le_refl _)]; simp))
      rw [hr, WP.spec_ok, hrv, e, openFrom_end _ _ _ (le_refl _), hbv]
      simp [t0, interpretAll, FictionetSpec.Ip.interpretIpv4Option, ipv4OptionErrors,
        decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.incompleteRoute, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
    by_cases t1 : byteAt (octets h.val) o.val = 1
    · have e : a1.val = o.val + 1 := by rw [ha1v]; simp [endNat, t1]
      simp only [t1, ↓reduceIte] at clean
      cases hE : (frameIpv4Options (o.val + 1) (area (octets h.val) ihl.val (o.val + 1))).error with
      | some _ => simp [hE] at clean
      | none =>
      simp only [hE] at clean
      have tail : interpErr (frameIpv4Options (o.val + 1)
          (area (octets h.val) ihl.val (o.val + 1))).items = none := by
        rw [← interp_single o.val 1]; simpa using clean
      obtain ⟨r, hr, hrv⟩ := ok_of_spec
        (ih (ihl.val - a1.val) (by omega) a1 (op || b) rfl (by omega) (by omega)
          (by rw [e]; unfold faultFrom; simp [hE, tail]))
      rw [hr, WP.spec_ok, hrv, e, hbv]
      unfold openFrom
      simp only [t1, Nat.one_ne_zero, ↓reduceIte]
      rw [all_single]
      cases hi : interpretAll (frameIpv4Options (o.val + 1) (area (octets h.val) ihl.val (o.val + 1))).items
        false with
      | error _ => simp [interpErr, hi] at tail
      | ok _ => simp [Except.map, decodeIpv4Option, FictionetSpec.Ip.Ipv4Option.incompleteRoute]
    · -- A framed option; no fault from here on means none in it and none after it.
      simp only [t0, t1, ↓reduceIte] at clean ⊢
      by_cases more : o.val + 1 < ihl.val
      · have harea1 := area_cons (octets h.val) ihl.val (o.val + 1) more (by omega)
        have hl := byteAt_head (octets h.val) (o.val + 1) (by omega)
        have dlen := area_length (octets h.val) ihl.val (o.val + 1 + 1) (by omega)
        rw [harea1] at clean ⊢
        simp only at clean ⊢
        rw [hl, dlen] at clean ⊢
        by_cases framed : byteAt (octets h.val) (o.val + 1) < 2 ∨
            byteAt (octets h.val) (o.val + 1) - 2 > ihl.val - (o.val + 1 + 1)
        · simp only [framed, ↓reduceIte] at clean; simp at clean
        simp only [framed, ↓reduceIte] at clean ⊢
        have e : a1.val = o.val + byteAt (octets h.val) (o.val + 1) := by
          rw [ha1v]; unfold endNat; split_ifs <;> omega
        rw [area_drop, show o.val + 1 + 1 + (byteAt (octets h.val) (o.val + 1) - 2) = a1.val by omega,
          show o.val + byteAt (octets h.val) (o.val + 1) = a1.val from e.symm] at clean ⊢
        rw [interp_tlv] at clean
        generalize herr : ipv4OptionErrors o.val (.tlv (byteAt (octets h.val) o.val)
          (byteAt (octets h.val) (o.val + 1)) (List.take (byteAt (octets h.val) (o.val + 1) - 2)
            (area (octets h.val) ihl.val (o.val + 1 + 1)))) false = errs at clean
        cases errs with
        | cons _ _ => split at clean <;> simp at clean
        | nil =>
        have next : faultFrom (octets h.val) ihl.val a1.val 0 = none := by
          unfold faultFrom; simpa using clean
        obtain ⟨r, hr, hrv⟩ := ok_of_spec
          (ih (ihl.val - a1.val) (by omega) a1 (op || b) rfl (by omega) (by omega) next)
        rw [hr, WP.spec_ok, hrv, hbv]
        have inc := incomplete_spec o.val (byteAt (octets h.val) o.val) (byteAt (octets h.val) (o.val + 1))
          (List.take (byteAt (octets h.val) (o.val + 1) - 2) (area (octets h.val) ihl.val (o.val + 1 + 1)))
          (by simp [dlen]; omega) herr
        unfold openFrom
        simp only [interpretAll, FictionetSpec.Ip.interpretIpv4Option, herr]
        unfold interpErr at clean
        cases hi : interpretAll (frameIpv4Options a1.val (area (octets h.val) ihl.val a1.val)).items false with
        | error _ =>
          split at clean <;> simp [hi] at clean
        | ok _ =>
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, List.any_cons, inc]
          by_cases r : byteAt (octets h.val) o.val = 131 ∨ byteAt (octets h.val) o.val = 137
          · by_cases three : 3 ≤ byteAt (octets h.val) (o.val + 1)
            · rw [byteAt_area (octets h.val) ihl.val (o.val + 1 + 1) (byteAt (octets h.val) (o.val + 1) - 2) 0
                (by omega) (by omega)]
              cases op <;> simp [r]
            · -- A route option shorter than 3 breaks a rule: no such option here.
              exfalso
              have : byteAt (octets h.val) o.val ≠ 68 := by omega
              simp only [ipv4OptionErrors, this, ↓reduceIte] at herr
              split_ifs at herr <;> simp_all
          · simp [r]
      · have last : ihl.val ≤ o.val + 1 := by omega
        rw [area_nil _ _ _ last] at clean
        simp at clean
  · have stop : ¬ o < ihl := fun h => lt ((UScalar.lt_equiv _ _).mp h)
    simp only [stop, ↓reduceIte, WP.spec_ok]
    rw [openFrom_end _ _ _ (by omega)]
    simp

/-- `route_open4` on a header whose options have no fault
(`optionsFault4` none) is `IpSpec.routeOpen4`. -/
theorem route_open4_spec (h : Slice U8) (ihl : Usize)
    (hihl : ihl.val = FictionetSpec.Ip.v4Ihl (octets h.val) * 4) (h20 : 20 ≤ ihl.val)
    (hlen : ihl.val ≤ h.val.length) (clean : IpSpec.optionsFault4 (octets h.val) = none) :
    options.route_open4 h ihl = ok (IpSpec.routeOpen4 (octets h.val)) := by
  have small : FictionetSpec.Ip.v4Ihl (octets h.val) < 16 := by
    unfold FictionetSpec.Ip.v4Ihl; omega
  unfold options.route_open4
  have none : faultFrom (octets h.val) ihl.val 20 0 = none := by
    rw [hihl, faultFrom_spec]; exact clean
  obtain ⟨r, hr, hrv⟩ := ok_of_spec
    (open_loop_spec h ihl (by omega) hlen (ihl.val - 20) 20#usize false (by simp) (by simp; omega)
      (by simp) (by simpa using none))
  rw [hr, hrv]
  simp only [Bool.false_or]
  unfold openFrom IpSpec.routeOpen4 IpSpec.header4 area
  rw [hihl]
  rfl

end Route

end IpRust
