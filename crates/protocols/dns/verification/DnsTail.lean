import FictionetProtoDns
import Library
import Dns.Facts.ProtoSpec
import Dns.Facts.Wire
import DnsName
import DnsFraming

/-! # RDATA tails: the translated checkers against the RFC spec

After the name fields of NSEC RDATA come its type bit maps (RFC 4034
4.1.2), and after SVCB's target its SvcParams (RFC 9460 2.2). The reader
checks each tail one octet at a time with `TailRule::byte`, and at the end
of RDATA with `TailRule::finish`; the spec checks them with
`Dns.typeBitmaps` and `Dns.svcParams` inside `decodeExtension`.

* `bitmaps_rfc`: wherever the tail sits in the message, folding its octets
  through `TailRule::byte` from `TailRule::new(Tail::Bitmaps)` until one is
  refused, then `finish`, accepts exactly when the tail is not empty and
  `Dns.typeBitmaps` holds of it: the windows rise, each holds 1 to 32
  octets, and none ends in a zero octet.
* `svc_params_rfc`: the same for `Tail::SvcParams` and `Dns.svcParams`:
  every parameter's key and length fit, its value fits, and the keys rise
  strictly. -/

open Aeneas Aeneas.Std Result fictionet_proto_dns

namespace DnsTail

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Translated octets as the spec's octets. -/
local macro "wire(" l:term ")" : term =>
  `(List.map (fun b : U8 => UInt8.ofBitVec b.bv) $l)

/-- One tail octet: `TailRule::byte`, until it refuses one. -/
def tstep : core.result.Result dns_message.TailRule dns_message.Error → U8 →
    Result (core.result.Result dns_message.TailRule dns_message.Error)
  | .Ok t, b => do
    let (r, t') ← dns_message.TailRule.byte t b
    ok (match r with | .Ok _ => .Ok t' | .Err e => .Err e)
  | .Err e, _ => ok (.Err e)

theorem tstep_eq : tstep = fun (st : core.result.Result dns_message.TailRule dns_message.Error)
    (b : U8) => match st with
      | .Ok t => do
        let (r, t') ← dns_message.TailRule.byte t b
        ok (match r with | .Ok _ => .Ok t' | .Err e => .Err e)
      | .Err e => ok (.Err e) := by
  funext st b
  cases st <;> rfl

theorem fold_err (e : dns_message.Error) :
    ∀ l : List U8, List.foldlM tstep (.Err e) l = ok (.Err e) := by
  intro l
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, tstep, bind_tc_ok, ih]

theorem fold_step (t t' : dns_message.TailRule) (b : U8) (l : List U8)
    (h : dns_message.TailRule.byte t b = ok (.Ok (), t')) :
    List.foldlM tstep (.Ok t) (b :: l) = List.foldlM tstep (.Ok t') l := by
  simp [List.foldlM_cons, tstep, h, bind_ok, bind_tc_ok]

theorem fold_refuse (t t' : dns_message.TailRule) (b : U8) (l : List U8) (e : dns_message.Error)
    (h : dns_message.TailRule.byte t b = ok (.Err e, t')) :
    List.foldlM tstep (.Ok t) (b :: l) = ok (.Err e) := by
  simp [List.foldlM_cons, tstep, h, bind_ok, bind_tc_ok, fold_err]

/-! ## Type bit maps (RFC 4034 4.1.2) -/

/-- `Bitmaps::byte` as a choice on its stage. -/
theorem bitmaps_byte_eq (bm : dns_message.Bitmaps) (b : U8) :
    dns_message.Bitmaps.byte bm b =
      if bm.head = 0#u8 then
        (match bm.previous with
        | some before =>
          if b.val ≤ before.val then ok (.Err .Rdata, bm)
          else ok (.Ok (), { bm with head := 1#u8, window := b })
        | none => ok (.Ok (), { bm with head := 1#u8, window := b }))
      else if bm.head = 1#u8 then
        (if b.val = 0 ∨ 32 < b.val then ok (.Err .Rdata, bm)
        else ok (.Ok (), { bm with head := 2#u8, left := b }))
      else if bm.left.val ≤ 1 then
        (if b.val = 0 then ok (.Err .Rdata, { bm with left := 0#u8 })
        else ok (.Ok (), { bm with previous := some bm.window, head := 0#u8, left := 0#u8 }))
      else ok (.Ok (), { bm with left := core.num.U8.saturating_sub bm.left 1#u8 }) := by
  have hsub := DnsName.u8_sat_sub_val bm.left 1#u8
  unfold dns_message.Bitmaps.byte
  split
  · rename_i h0
    have h0' : bm.head = 0#u8 := h0
    rw [ite_eq_left h0']
    cases bm.previous with
    | none => rfl
    | some before =>
      simp only
      by_cases hle : b.val ≤ before.val
      · have : b ≤ before := by rw [UScalar.le_equiv]; exact hle
        simp [this, hle]
      · have : ¬ b ≤ before := by rw [UScalar.le_equiv]; exact hle
        simp [this, hle]
  · rename_i h1
    have h1' : bm.head = 1#u8 := h1
    have h0' : ¬ bm.head = 0#u8 := by rw [h1']; decide
    rw [ite_eq_right h0', ite_eq_left h1']
    by_cases hz : b = 0#u8
    · subst hz; simp
    · have hz' : b.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
      by_cases hg : 32 < b.val
      · have : b > 32#u8 := by rw [GT.gt, UScalar.lt_equiv]; simpa using hg
        simp [hz, this, hg]
      · have : ¬ b > 32#u8 := by rw [GT.gt, UScalar.lt_equiv]; simpa using hg
        simp [hz, this, hg, hz']
  · rename_i hd h0 h1
    have h0' : ¬ bm.head = 0#u8 := h0
    have h1' : ¬ bm.head = 1#u8 := h1
    rw [ite_eq_right h0', ite_eq_right h1']
    simp only [lift, bind_ok]
    by_cases hl : bm.left.val ≤ 1
    · have hz : core.num.U8.saturating_sub bm.left 1#u8 = 0#u8 := by
        apply UScalar.eq_of_val_eq; rw [hsub]; simp; omega
      simp only [hz, ↓reduceIte, hl]
      by_cases hb : b = 0#u8
      · subst hb; simp
      · have hb' : b.val ≠ 0 := fun h => hb (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp [hb, hb']
    · have hz : core.num.U8.saturating_sub bm.left 1#u8 ≠ 0#u8 := by
        intro h; have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
      simp [hz, hl]

theorem tail_bitmaps (bm : dns_message.Bitmaps) (b : U8) :
    dns_message.TailRule.byte (.Bitmaps bm) b = (do
      let (r, bm') ← dns_message.Bitmaps.byte bm b
      ok (r, .Bitmaps bm')) := by
  simp [dns_message.TailRule.byte]

theorem tstep_bm (bm bm' : dns_message.Bitmaps) (b : U8)
    (r : core.result.Result Unit dns_message.Error)
    (h : dns_message.Bitmaps.byte bm b = ok (r, bm')) :
    tstep (.Ok (.Bitmaps bm)) b =
      ok (match r with | .Ok _ => .Ok (.Bitmaps bm') | .Err e => .Err e) := by
  simp [tstep, tail_bitmaps, h, bind_ok, bind_tc_ok]
  cases r <;> rfl

/-- The octets of one window's bitmap: all of them read, the last checked. -/
theorem bitmap_run : ∀ (l : List U8) (bm : dns_message.Bitmaps), bm.head = 2#u8 →
    1 ≤ bm.left.val →
    if bm.left.val ≤ l.length then
      (l[bm.left.val - 1]!.val = 0 → List.foldlM tstep (.Ok (.Bitmaps bm)) l = ok (.Err .Rdata)) ∧
      (l[bm.left.val - 1]!.val ≠ 0 → List.foldlM tstep (.Ok (.Bitmaps bm)) l =
        List.foldlM tstep (.Ok (.Bitmaps { bm with previous := some bm.window, head := 0#u8, left := 0#u8 })) (l.drop bm.left.val))
    else ∃ bm', List.foldlM tstep (.Ok (.Bitmaps bm)) l = ok (.Ok (.Bitmaps bm')) ∧
      bm'.head = 2#u8 := by
  intro l
  induction l with
  | nil =>
    intro bm h2 hl
    rw [ite_eq_right (by simp; omega)]
    exact ⟨bm, rfl, h2⟩
  | cons x l ih =>
    intro bm h2 hl
    have hbyte := bitmaps_byte_eq bm x
    rw [ite_eq_right (by rw [h2]; decide), ite_eq_right (by rw [h2]; decide)] at hbyte
    by_cases hl1 : bm.left.val ≤ 1
    · have hl1' : bm.left.val = 1 := by omega
      rw [ite_eq_left hl1] at hbyte
      rw [ite_eq_left (by simp; omega)]
      simp only [hl1', Nat.sub_self, List.getElem!_cons_zero, List.drop_succ_cons, List.drop_zero]
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · rw [ite_eq_left hx] at hbyte
        rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte, bind_tc_ok]
        exact fold_err _ _
      · rw [ite_eq_right hx] at hbyte
        rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte, bind_tc_ok]
    · rw [ite_eq_right hl1] at hbyte
      have hsub : (core.num.U8.saturating_sub bm.left 1#u8).val = bm.left.val - 1 := by
        rw [DnsName.u8_sat_sub_val]; rfl
      have hih := ih { bm with left := core.num.U8.saturating_sub bm.left 1#u8 } h2
        (by simp only [hsub]; omega)
      simp only [hsub] at hih
      have hfold : List.foldlM tstep (.Ok (.Bitmaps bm)) (x :: l) =
          List.foldlM tstep (.Ok (.Bitmaps { bm with left := core.num.U8.saturating_sub bm.left 1#u8 })) l := by
        rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte, bind_tc_ok]
      rw [hfold]
      by_cases hfit : bm.left.val ≤ (x :: l).length
      · rw [ite_eq_left hfit]
        rw [ite_eq_left (by simp at hfit ⊢; omega)] at hih
        obtain ⟨h1, h2'⟩ := hih
        have hidx : (x :: l)[bm.left.val - 1]! = l[bm.left.val - 1 - 1]! := by
          rw [show bm.left.val - 1 = (bm.left.val - 1 - 1) + 1 by omega]
          simp
        rw [hidx]
        refine ⟨h1, fun hx => ?_⟩
        rw [h2' hx]
        rw [show bm.left.val = (bm.left.val - 1) + 1 by omega, List.drop_succ_cons]
        rfl
      · rw [ite_eq_right hfit]
        rw [ite_eq_right (by simp at hfit ⊢; omega)] at hih
        exact hih

/-- The tail is accepted at the end of RDATA. -/
def Accepts (fin : core.result.Result dns_message.TailRule dns_message.Error) : Prop :=
  ∃ t, fin = .Ok t ∧ dns_message.TailRule.finish t = ok (.Ok ())

theorem finish_bitmaps (bm : dns_message.Bitmaps) :
    dns_message.TailRule.finish (.Bitmaps bm) =
      ok (if bm.head = 0#u8 ∧ bm.previous.isSome then .Ok () else .Err .Rdata) := by
  simp only [dns_message.TailRule.finish, dns_message.Bitmaps.whole, dns_message.whole]
  by_cases h : bm.head = 0#u8
  · simp only [h, ↓reduceIte, true_and, bind_ok, Library.option_is_some]
    cases bm.previous <;> simp
  · simp [h]

theorem accepts_bitmaps (bm : dns_message.Bitmaps) :
    Accepts (.Ok (.Bitmaps bm)) ↔ bm.head = 0#u8 ∧ bm.previous.isSome := by
  simp only [Accepts, finish_bitmaps]
  constructor
  · rintro ⟨t, ht, hf⟩
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht
    rw [finish_bitmaps] at hf
    by_contra hc
    rw [ite_eq_right hc] at hf
    simp at hf
  · intro h
    exact ⟨_, rfl, by rw [finish_bitmaps, ite_eq_left h]⟩

theorem not_accepts_err (e : dns_message.Error) : ¬ Accepts (.Err e) := by
  rintro ⟨t, ht, -⟩; cases ht

theorem bitmaps_from (x : List U8) : ∀ (n q : Nat) (bm : dns_message.Bitmaps),
    x.length - q = n → q ≤ x.length → bm.head = 0#u8 →
    ∃ fin, List.foldlM tstep (.Ok (.Bitmaps bm)) (x.drop q) = ok fin ∧
      (Accepts fin ↔ ((bm.previous.isSome ∨ q < x.length) ∧
        Dns.typeBitmaps wire(x) x.length q (bm.previous.map (·.val)) = true)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q bm hn hqx h0
  by_cases hq : q < x.length
  · have hdrop : x.drop q = x[q]! :: x.drop (q + 1) := by
      rw [List.drop_eq_getElem_cons hq, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq]
      rfl
    obtain ⟨w, hw⟩ : ∃ w, x[q]! = w := ⟨_, rfl⟩
    rw [hw] at hdrop
    have ow : Dns.octet wire(x) q = w.val := by rw [← hw]; exact DnsName.octet_wire x q hq
    rw [hdrop, Dns.typeBitmaps]
    simp only [List.length_map, hq, ↓reduceDIte, ow]
    have hbyte := bitmaps_byte_eq bm w
    rw [ite_eq_left h0] at hbyte
    -- A window number at or below the one before.
    by_cases hdown : ∃ before, bm.previous = some before ∧ w.val ≤ before.val
    · obtain ⟨before, hpv, hle⟩ := hdown
      rw [hpv] at hbyte
      simp only [hle, ↓reduceIte] at hbyte
      refine ⟨_, by rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte, bind_tc_ok, fold_err], ?_⟩
      simp only [not_accepts_err, false_iff, not_and]
      intro _
      split
      · simp [hpv]; omega
      · simp
    · have hup : ∀ before, bm.previous = some before → before.val < w.val := by
        intro before hb; by_contra hc; exact hdown ⟨before, hb, by omega⟩
      have hb1 : dns_message.Bitmaps.byte bm w = ok (.Ok (), { bm with head := 1#u8, window := w }) := by
        rw [hbyte]
        cases hpv : bm.previous with
        | none => rfl
        | some before =>
          have := hup before hpv
          simp only [show ¬ w.val ≤ before.val by omega, ↓reduceIte]
      have hall : (bm.previous.map (·.val)).all (fun v => v < w.val) = true := by
        cases hpv : bm.previous with
        | none => rfl
        | some before => simp [hup before hpv]
      rw [List.foldlM_cons, tstep_bm _ _ _ _ hb1, bind_tc_ok]
      by_cases hq1 : q + 1 < x.length
      · have hdrop1 : x.drop (q + 1) = x[q + 1]! :: x.drop (q + 2) := by
          rw [List.drop_eq_getElem_cons hq1, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hq1]
          rfl
        obtain ⟨nb, hnb⟩ : ∃ nb, x[q + 1]! = nb := ⟨_, rfl⟩
        rw [hnb] at hdrop1
        have onb : Dns.octet wire(x) (q + 1) = nb.val := by
          rw [← hnb]; exact DnsName.octet_wire x (q + 1) hq1
        rw [hdrop1, onb]
        have hbyte1 := bitmaps_byte_eq { bm with head := 1#u8, window := w } nb
        rw [ite_eq_right (show ¬ (1#u8 : U8) = 0#u8 by decide), ite_eq_left rfl] at hbyte1
        by_cases hbad : nb.val = 0 ∨ 32 < nb.val
        · rw [ite_eq_left hbad] at hbyte1
          refine ⟨_, by rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte1, bind_tc_ok, fold_err], ?_⟩
          simp only [not_accepts_err, false_iff, not_and]
          intro _
          rw [ite_eq_right (by omega)]
          simp
        · rw [ite_eq_right hbad] at hbyte1
          obtain ⟨hnb0, hnb32⟩ := not_or.mp hbad
          rw [List.foldlM_cons, tstep_bm _ _ _ _ hbyte1, bind_tc_ok]
          have hrun := bitmap_run (x.drop (q + 2)) { { bm with head := 1#u8, window := w } with head := 2#u8, left := nb } rfl (show 1 ≤ nb.val by omega)
          by_cases hfit : nb.val ≤ (x.drop (q + 2)).length
          · rw [ite_eq_left hfit] at hrun
            obtain ⟨hz, hnz⟩ := hrun
            have hlast : (x.drop (q + 2))[nb.val - 1]!.val =
                Dns.octet wire(x) (q + 1 + nb.val) := by
              rw [DnsName.octet_wire x _ (by simp at hfit; omega)]
              rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
              congr 3; omega
            have hcond : q + 2 ≤ x.length ∧ 1 ≤ nb.val ∧ nb.val ≤ 32 ∧ q + 2 + nb.val ≤ x.length := by
              simp at hfit; omega
            rw [ite_eq_left hcond, hall, Bool.true_and]
            by_cases hl0 : (x.drop (q + 2))[nb.val - 1]!.val = 0
            · refine ⟨_, hz hl0, ?_⟩
              simp only [not_accepts_err, false_iff, not_and]
              intro _
              rw [← hlast, hl0]; simp
            · rw [hnz hl0, List.drop_drop]
              have hne : (Dns.octet wire(x) (q + 1 + nb.val) != 0) = true := by
                rw [← hlast]; simpa using hl0
              rw [hne, Bool.true_and]
              obtain ⟨fin, hfin, hacc⟩ := ih (x.length - (q + 2 + nb.val)) (by omega)
                (q + 2 + nb.val) ⟨some w, 0#u8, w, 0#u8⟩ rfl (by omega) rfl
              refine ⟨fin, hfin, ?_⟩
              rw [hacc]
              simp [hq]
          · rw [ite_eq_right hfit] at hrun
            obtain ⟨bm', hf, hh⟩ := hrun
            refine ⟨_, hf, ?_⟩
            rw [accepts_bitmaps, hh]
            simp only [show ¬ (2#u8 : U8) = 0#u8 by decide, false_and, false_iff, not_and]
            intro _
            rw [ite_eq_right (by simp at hfit; omega)]
            simp
      · have hq1e : q + 1 = x.length := by omega
        refine ⟨_, by rw [hq1e, List.drop_length]; rfl, ?_⟩
        rw [accepts_bitmaps]
        simp only [show ¬ (1#u8 : U8) = 0#u8 by decide, false_and, false_iff, not_and]
        intro _
        rw [ite_eq_right (by omega)]
        simp
  · have hqe : q = x.length := by omega
    subst hqe
    refine ⟨_, by rw [List.drop_length]; rfl, ?_⟩
    rw [accepts_bitmaps, Dns.typeBitmaps]
    simp [h0]

/-- **NSEC's type bit maps: `TailRule` accepts what the spec's
`typeBitmaps` accepts** (RFC 4034 4.1.2). Wherever the tail `x` sits in the
message (`msg.drop s` starts with it), folding its octets through
`TailRule::byte` from `TailRule::new(Tail::Bitmaps)` until one is refused,
then `TailRule::finish`, accepts exactly when the tail is not empty and
`Dns.typeBitmaps` holds of it: window numbers rise, each window holds 1 to
32 octets, and none ends in a zero octet (the spec's `decodeExtension`
for `.nsec`). -/
theorem bitmaps_rfc (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) :
    ∃ t0, dns_message.TailRule.new .Bitmaps = ok t0 ∧
    ∃ fin : core.result.Result dns_message.TailRule dns_message.Error, List.foldlM
        (fun (st : core.result.Result dns_message.TailRule dns_message.Error) (b : U8) =>
          match st with
          | .Ok t => do
            let (r, t') ← dns_message.TailRule.byte t b
            ok (match r with | .Ok _ => .Ok t' | .Err e => .Err e)
          | .Err e => ok (.Err e))
        (.Ok t0) x = ok fin ∧
      ((∃ t, fin = .Ok t ∧ dns_message.TailRule.finish t = ok (.Ok ())) ↔
        (s ≠ s + x.length ∧ Dns.typeBitmaps msg (s + x.length) s = true)) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨fin, hfin, hacc⟩ := bitmaps_from x x.length 0 ⟨none, 0#u8, 0#u8, 0#u8⟩ (by simp)
    (by omega) rfl
  rw [List.drop_zero, tstep_eq] at hfin
  refine ⟨fin, hfin, ?_⟩
  have hin := Dns.Wire.typeBitmaps_in (msg := msg) (s := s) (x := wire(x)) ⟨post, hm⟩
    (wire(x)).length 0 (by simp) none
  simp only [List.length_map, Nat.add_zero] at hin
  rw [hin]
  change Accepts fin ↔ _
  rw [hacc]
  simp only [Option.isSome_none, Bool.false_eq_true, false_or, Option.map_none, ne_eq,
    Nat.left_eq_add]
  cases x <;> simp

/-! ## SvcParams (RFC 9460 2.2) -/

theorem u16_sat_sub_val (x y : U16) : (core.num.U16.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 65536 := by scalar_tac
  simp only [core.num.U16.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  simp only [UScalar.val] at hx
  simp only [UScalarTy.U16_numBits_eq]
  omega

/-- An octet moved up eight bits. -/
theorem shift8 (x : U16) (hx : x.val < 256) :
    ∃ z : U16, x <<< 8#i32 = ok z ∧ z.val = x.val * 256 := by
  obtain ⟨z, hz, hzv, -⟩ := Library.ok_of_spec (U16.ShiftLeft_IScalar_spec x 8#i32 (by decide) (by decide))
  refine ⟨z, hz, ?_⟩
  rw [hzv]
  simp only [show (8#i32).toNat = 8 from rfl, Nat.shiftLeft_eq, U16.size]
  have : x.val * 2 ^ 8 < 2 ^ U16.numBits := by simp [U16.numBits]; omega
  rw [Nat.mod_eq_of_lt this]
  rfl

/-- The low octet joined under a shifted high one. -/
theorem or_low (z : U16) (lo : U8) (n : Nat) (hz : z.val = n * 256) :
    (z ||| core.convert.num.FromU16U8.from lo).val = n * 256 + lo.val := by
  have hlo : lo.val < 256 := by scalar_tac
  rw [UScalar.val_or, hz, core.convert.num.FromU16U8.from_val_eq]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by simpa using hlo) n
  rw [Nat.shiftLeft_eq] at this
  simp only [show (2 : Nat) ^ 8 = 256 from rfl] at this
  omega

/-- `SvcParams::byte` as a choice on its stage. -/
theorem svc_byte_eq (sp : dns_message.SvcParams) (b : U8) :
    dns_message.SvcParams.byte sp b =
      if sp.head = 0#u8 then ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with head := 1#u8, key := core.convert.num.FromU16U8.from b })
      else if sp.head = 1#u8 then (do
        let i ← sp.key <<< 8#i32
        ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with head := 2#u8, key := i ||| core.convert.num.FromU16U8.from b }))
      else if sp.head = 2#u8 then (do
        let i ← core.convert.num.FromU16U8.from b <<< 8#i32
        ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with head := 3#u8, left := i }))
      else if sp.head = 3#u8 then
        (if (∃ before, sp.previous = some before ∧ sp.key.val ≤ before.val) then
          ok ((core.result.Result.Err .Rdata : core.result.Result Unit dns_message.Error), { sp with left := sp.left ||| core.convert.num.FromU16U8.from b })
        else if (sp.left ||| core.convert.num.FromU16U8.from b) = 0#u16 then
          ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with previous := some sp.key, head := 0#u8, left := sp.left ||| core.convert.num.FromU16U8.from b })
        else ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with previous := some sp.key, head := 4#u8, left := sp.left ||| core.convert.num.FromU16U8.from b }))
      else if core.num.U16.saturating_sub sp.left 1#u16 = 0#u16 then
        ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with head := 0#u8, left := core.num.U16.saturating_sub sp.left 1#u16 })
      else ok ((core.result.Result.Ok () : core.result.Result Unit dns_message.Error), { sp with left := core.num.U16.saturating_sub sp.left 1#u16 }) := by
  unfold dns_message.SvcParams.byte
  split
  · rename_i h0
    rw [ite_eq_left (show sp.head = 0#u8 from h0)]
    simp [lift]
  · rename_i h1
    have h1' : sp.head = 1#u8 := h1
    rw [ite_eq_right (by rw [h1']; decide), ite_eq_left h1']
    simp [lift]
  · rename_i h2
    have h2' : sp.head = 2#u8 := h2
    rw [ite_eq_right (by rw [h2']; decide), ite_eq_right (by rw [h2']; decide), ite_eq_left h2']
    simp [lift]
  · rename_i h3
    have h3' : sp.head = 3#u8 := h3
    rw [ite_eq_right (by rw [h3']; decide), ite_eq_right (by rw [h3']; decide),
      ite_eq_right (by rw [h3']; decide), ite_eq_left h3']
    simp only [lift, bind_ok]
    cases hp : sp.previous with
    | none => simp
    | some before =>
      by_cases hle : sp.key.val ≤ before.val
      · have : sp.key ≤ before := by rw [UScalar.le_equiv]; exact hle
        simp [this, hle]
      · have : ¬ sp.key ≤ before := by rw [UScalar.le_equiv]; exact hle
        simp [this, hle]
  · rename_i hd h0 h1 h2 h3
    rw [ite_eq_right (show ¬ sp.head = 0#u8 from h0), ite_eq_right (show ¬ sp.head = 1#u8 from h1),
      ite_eq_right (show ¬ sp.head = 2#u8 from h2), ite_eq_right (show ¬ sp.head = 3#u8 from h3)]
    simp only [lift, bind_ok]

theorem tstep_svc (sp sp' : dns_message.SvcParams) (b : U8)
    (r : core.result.Result Unit dns_message.Error)
    (h : dns_message.SvcParams.byte sp b = ok (r, sp')) :
    tstep (.Ok (.SvcParams sp)) b =
      ok (match r with | .Ok _ => .Ok (.SvcParams sp') | .Err e => .Err e) := by
  simp [tstep, dns_message.TailRule.byte, h, bind_ok, bind_tc_ok]
  cases r <;> rfl

theorem finish_svc (sp : dns_message.SvcParams) :
    Accepts (.Ok (.SvcParams sp)) ↔ sp.head = 0#u8 := by
  simp only [Accepts, dns_message.TailRule.finish, dns_message.whole]
  constructor
  · rintro ⟨t, ht, hf⟩
    simp only [core.result.Result.Ok.injEq] at ht
    subst ht
    simp only [dns_message.TailRule.finish, dns_message.whole] at hf
    by_contra hc
    simp [hc] at hf
  · intro h
    exact ⟨_, rfl, by simp [dns_message.TailRule.finish, dns_message.whole, h]⟩

/-- The octets of one parameter's value: all of them read. -/
theorem value_run : ∀ (l : List U8) (sp : dns_message.SvcParams),
    ¬ sp.head = 0#u8 → ¬ sp.head = 1#u8 → ¬ sp.head = 2#u8 → ¬ sp.head = 3#u8 →
    1 ≤ sp.left.val →
    if sp.left.val ≤ l.length then
      List.foldlM tstep (.Ok (.SvcParams sp)) l =
        List.foldlM tstep (.Ok (.SvcParams { sp with head := 0#u8, left := 0#u16 })) (l.drop sp.left.val)
    else ∃ sp', List.foldlM tstep (.Ok (.SvcParams sp)) l = ok (.Ok (.SvcParams sp')) ∧
      ¬ sp'.head = 0#u8 := by
  intro l
  induction l with
  | nil =>
    intro sp h0 _ _ _ hl
    rw [ite_eq_right (by simp; omega)]
    exact ⟨sp, rfl, h0⟩
  | cons x l ih =>
    intro sp h0 h1 h2 h3 hl
    have hbyte := svc_byte_eq sp x
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hbyte
    have hsub := u16_sat_sub_val sp.left 1#u16
    by_cases hl1 : sp.left.val ≤ 1
    · have hz : core.num.U16.saturating_sub sp.left 1#u16 = 0#u16 := by
        apply UScalar.eq_of_val_eq; rw [hsub]; simp; omega
      rw [ite_eq_left hz, hz] at hbyte
      rw [ite_eq_left (by simp; omega), List.foldlM_cons, tstep_svc _ _ _ _ hbyte, bind_tc_ok]
      rw [show sp.left.val = 1 by omega, List.drop_succ_cons, List.drop_zero]
    · have hz : core.num.U16.saturating_sub sp.left 1#u16 ≠ 0#u16 := by
        intro h; have := congrArg UScalar.val h; rw [hsub] at this; simp at this; omega
      rw [ite_eq_right hz] at hbyte
      rw [List.foldlM_cons, tstep_svc _ _ _ _ hbyte, bind_tc_ok]
      have hih := ih { sp with left := core.num.U16.saturating_sub sp.left 1#u16 } h0 h1 h2 h3
        (by simp only [hsub]; simp; omega)
      simp only [hsub] at hih
      by_cases hfit : sp.left.val ≤ (x :: l).length
      · rw [ite_eq_left hfit]
        rw [ite_eq_left (by simp at hfit ⊢; omega)] at hih
        rw [hih, show sp.left.val = (sp.left.val - 1) + 1 by omega, List.drop_succ_cons]
        simp
      · rw [ite_eq_right hfit]
        rw [ite_eq_right (by simp at hfit ⊢; omega)] at hih
        exact hih

theorem get_cons (x : List U8) (q : Nat) (h : q < x.length) :
    x.drop q = x[q]! :: x.drop (q + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem svc_from (x : List U8) : ∀ (n q : Nat) (sp : dns_message.SvcParams),
    x.length - q = n → q ≤ x.length → sp.head = 0#u8 →
    ∃ fin, List.foldlM tstep (.Ok (.SvcParams sp)) (x.drop q) = ok fin ∧
      (Accepts fin ↔ Dns.svcParams wire(x) x.length q (sp.previous.map (·.val)) = true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro q sp hn hqx h0
  by_cases hq : q < x.length
  · rw [Dns.svcParams]
    simp only [List.length_map, hq, ↓reduceDIte]
    rw [get_cons x q hq]
    have hb0 := svc_byte_eq sp x[q]!
    rw [ite_eq_left h0] at hb0
    rw [List.foldlM_cons, tstep_svc _ _ _ _ hb0, bind_tc_ok]
    by_cases h4 : q + 4 ≤ x.length
    · rw [get_cons x (q + 1) (by omega)]
      have hk0 : (core.convert.num.FromU16U8.from x[q]!).val < 256 := by
        rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
      obtain ⟨z, hz, hzv⟩ := shift8 _ hk0
      have hb1 := svc_byte_eq { sp with head := 1#u8, key := core.convert.num.FromU16U8.from x[q]! } x[q + 1]!
      rw [ite_eq_right (show ¬ (1#u8 : U8) = 0#u8 by decide), ite_eq_left rfl] at hb1
      simp only [hz, bind_ok] at hb1
      rw [List.foldlM_cons, tstep_svc _ _ _ _ hb1, bind_tc_ok, get_cons x (q + 2) (by omega)]
      have hl0 : (core.convert.num.FromU16U8.from x[q + 2]!).val < 256 := by
        rw [core.convert.num.FromU16U8.from_val_eq]; scalar_tac
      obtain ⟨z2, hz2, hz2v⟩ := shift8 _ hl0
      have hb2 := svc_byte_eq { { sp with head := 1#u8, key := core.convert.num.FromU16U8.from x[q]! } with
        head := 2#u8, key := z ||| core.convert.num.FromU16U8.from x[q + 1]! } x[q + 2]!
      rw [ite_eq_right (show ¬ (2#u8 : U8) = 0#u8 by decide), ite_eq_right (show ¬ (2#u8 : U8) = 1#u8 by decide),
        ite_eq_left rfl] at hb2
      simp only [hz2, bind_ok] at hb2
      rw [List.foldlM_cons, tstep_svc _ _ _ _ hb2, bind_tc_ok, get_cons x (q + 3) (by omega)]
      have hb3 := svc_byte_eq { { { sp with head := 1#u8, key := core.convert.num.FromU16U8.from x[q]! } with
        head := 2#u8, key := z ||| core.convert.num.FromU16U8.from x[q + 1]! } with head := 3#u8, left := z2 } x[q + 3]!
      rw [ite_eq_right (show ¬ (3#u8 : U8) = 0#u8 by decide), ite_eq_right (show ¬ (3#u8 : U8) = 1#u8 by decide),
        ite_eq_right (show ¬ (3#u8 : U8) = 2#u8 by decide), ite_eq_left rfl] at hb3
      simp only at hb3
      have hkey : (z ||| core.convert.num.FromU16U8.from x[q + 1]!).val = Dns.be16 wire(x) q := by
        rw [or_low z _ _ (by rw [hzv, core.convert.num.FromU16U8.from_val_eq]),
          DnsFraming.be16_at x q (by omega)]
      have hlen : (z2 ||| core.convert.num.FromU16U8.from x[q + 3]!).val = Dns.be16 wire(x) (q + 2) := by
        rw [or_low z2 _ _ (by rw [hz2v, core.convert.num.FromU16U8.from_val_eq]),
          DnsFraming.be16_at x (q + 2) (by omega)]
      have hall : ∀ before, sp.previous = some before →
          ((sp.previous.map (·.val)).all (fun k => k < Dns.be16 wire(x) q) = true ↔
            ¬ (z ||| core.convert.num.FromU16U8.from x[q + 1]!).val ≤ before.val) := by
        intro before hb; rw [hb, ← hkey]; simp
      by_cases hdown : ∃ before, sp.previous = some before ∧
          (z ||| core.convert.num.FromU16U8.from x[q + 1]!).val ≤ before.val
      · rw [ite_eq_left hdown] at hb3
        refine ⟨_, by rw [List.foldlM_cons, tstep_svc _ _ _ _ hb3, bind_tc_ok, fold_err], ?_⟩
        simp only [not_accepts_err, false_iff]
        obtain ⟨before, hb, hle⟩ := hdown
        have := (hall before hb).not.mpr (by simpa using hle)
        split
        · simp [this]
        · simp
      · rw [ite_eq_right hdown] at hb3
        have hallT : (sp.previous.map (·.val)).all (fun k => k < Dns.be16 wire(x) q) = true := by
          by_cases hpv : sp.previous = none
          · rw [hpv]; rfl
          · obtain ⟨before, hb⟩ := Option.ne_none_iff_exists'.mp hpv
            exact (hall before hb).mpr (fun h => hdown ⟨before, hb, h⟩)
        by_cases hz0 : (z2 ||| core.convert.num.FromU16U8.from x[q + 3]!) = 0#u16
        · rw [ite_eq_left hz0] at hb3
          rw [List.foldlM_cons, tstep_svc _ _ _ _ hb3, bind_tc_ok]
          have hn0 : Dns.be16 wire(x) (q + 2) = 0 := by rw [← hlen, hz0]; rfl
          obtain ⟨fin, hfin, hacc⟩ := ih (x.length - (q + 4)) (by omega) (q + 4)
            ⟨some (z ||| core.convert.num.FromU16U8.from x[q + 1]!), 0#u8,
              z ||| core.convert.num.FromU16U8.from x[q + 1]!, z2 ||| core.convert.num.FromU16U8.from x[q + 3]!⟩
            rfl (by omega) rfl
          refine ⟨fin, hfin, ?_⟩
          rw [hacc, hn0, ite_eq_left (by omega), hallT, Bool.true_and, Nat.add_zero]
          simp only [Option.map_some, hkey]
        · rw [ite_eq_right hz0] at hb3
          rw [List.foldlM_cons, tstep_svc _ _ _ _ hb3, bind_tc_ok]
          have hn1 : 1 ≤ (z2 ||| core.convert.num.FromU16U8.from x[q + 3]!).val := by
            by_contra hc
            exact hz0 (UScalar.eq_of_val_eq (by simp at hc ⊢; omega))
          have hrun := value_run (x.drop (q + 4))
            ⟨some (z ||| core.convert.num.FromU16U8.from x[q + 1]!), 4#u8,
              z ||| core.convert.num.FromU16U8.from x[q + 1]!, z2 ||| core.convert.num.FromU16U8.from x[q + 3]!⟩
            (show ¬ (4#u8 : U8) = 0#u8 by decide) (show ¬ (4#u8 : U8) = 1#u8 by decide)
            (show ¬ (4#u8 : U8) = 2#u8 by decide) (show ¬ (4#u8 : U8) = 3#u8 by decide) hn1
          simp only [hlen] at hrun
          have hdl : (x.drop (q + 4)).length = x.length - (q + 4) := by simp
          by_cases hfit : Dns.be16 wire(x) (q + 2) ≤ (x.drop (q + 4)).length
          · rw [ite_eq_left hfit] at hrun
            rw [hrun, List.drop_drop]
            obtain ⟨fin, hfin, hacc⟩ := ih (x.length - (q + 4 + Dns.be16 wire(x) (q + 2))) (by omega)
              (q + 4 + Dns.be16 wire(x) (q + 2))
              ⟨some (z ||| core.convert.num.FromU16U8.from x[q + 1]!), 0#u8,
                z ||| core.convert.num.FromU16U8.from x[q + 1]!, 0#u16⟩
              rfl (by omega) rfl
            refine ⟨fin, hfin, ?_⟩
            rw [hacc, ite_eq_left (by omega), hallT, Bool.true_and]
            simp only [Option.map_some, hkey]
          · rw [ite_eq_right hfit] at hrun
            obtain ⟨sp', hf, hh⟩ := hrun
            refine ⟨_, hf, ?_⟩
            rw [finish_svc]
            simp only [hh, false_iff]
            rw [ite_eq_right (by omega)]
            simp
    · -- Fewer than the four octets of a parameter's key and length.
      have hneq : ¬ (q + 4 ≤ x.length ∧ q + 4 + Dns.be16 wire(x) (q + 2) ≤ x.length) := by omega
      rw [ite_eq_right hneq]
      simp only [Bool.false_eq_true, iff_false]
      have hfew : ∀ (sp1 : dns_message.SvcParams) (l : List U8), sp1.head = 1#u8 → l.length < 3 →
          ∃ fin, List.foldlM tstep (.Ok (.SvcParams sp1)) l = ok fin ∧ ¬ Accepts fin := by
        intro sp1 l h1 hl
        match l with
        | [] => exact ⟨_, rfl, by rw [finish_svc, h1]; decide⟩
        | [a] =>
          have hk : (sp1.key).val < 256 ∨ True := Or.inr trivial
          have hb := svc_byte_eq sp1 a
          rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1] at hb
          obtain ⟨z, hz⟩ : ∃ z, sp1.key <<< 8#i32 = ok z := by
            obtain ⟨z, hz, -⟩ := Library.ok_of_spec (U16.ShiftLeft_IScalar_spec sp1.key 8#i32 (by decide) (by decide))
            exact ⟨z, hz⟩
          simp only [hz, bind_ok] at hb
          refine ⟨_, by rw [List.foldlM_cons, tstep_svc _ _ _ _ hb, bind_tc_ok]; rfl, ?_⟩
          rw [finish_svc]; exact (show ¬ (2#u8 : U8) = 0#u8 by decide)
        | [a, c] =>
          have hb := svc_byte_eq sp1 a
          rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1] at hb
          obtain ⟨z, hz⟩ : ∃ z, sp1.key <<< 8#i32 = ok z := by
            obtain ⟨z, hz, -⟩ := Library.ok_of_spec (U16.ShiftLeft_IScalar_spec sp1.key 8#i32 (by decide) (by decide))
            exact ⟨z, hz⟩
          simp only [hz, bind_ok] at hb
          have hb' := svc_byte_eq { sp1 with head := 2#u8, key := z ||| core.convert.num.FromU16U8.from a } c
          rw [ite_eq_right (show ¬ (2#u8 : U8) = 0#u8 by decide), ite_eq_right (show ¬ (2#u8 : U8) = 1#u8 by decide),
            ite_eq_left rfl] at hb'
          obtain ⟨z2, hz2⟩ : ∃ z2, core.convert.num.FromU16U8.from c <<< 8#i32 = ok z2 := by
            obtain ⟨z2, hz2, -⟩ := Library.ok_of_spec (U16.ShiftLeft_IScalar_spec (core.convert.num.FromU16U8.from c) 8#i32 (by decide) (by decide))
            exact ⟨z2, hz2⟩
          simp only [hz2, bind_ok] at hb'
          refine ⟨_, by rw [List.foldlM_cons, tstep_svc _ _ _ _ hb, bind_tc_ok, List.foldlM_cons,
            tstep_svc _ _ _ _ hb', bind_tc_ok]; rfl, ?_⟩
          rw [finish_svc]; exact (show ¬ (3#u8 : U8) = 0#u8 by decide)
        | _ :: _ :: _ :: _ => simp at hl; omega
      exact hfew _ _ rfl (by simp; omega)
  · have hqe : q = x.length := by omega
    subst hqe
    refine ⟨_, by rw [List.drop_length]; rfl, ?_⟩
    rw [finish_svc, Dns.svcParams]
    simp [h0]

/-- **SVCB's SvcParams: `TailRule` accepts what the spec's `svcParams`
accepts** (RFC 9460 2.2). Wherever the parameters `x` sit in the message
(`msg.drop s` starts with them), folding their octets through
`TailRule::byte` from `TailRule::new(Tail::SvcParams)` until one is
refused, then `TailRule::finish`, accepts exactly when `Dns.svcParams`
holds: each parameter's two-octet key and two-octet length are there, its
value fits, and the keys rise strictly (the spec's `decodeExtension` for
`.svcb`). -/
theorem svc_params_rfc (x : List U8) (msg : Dns.Bytes) (s : Nat) (post : Dns.Bytes)
    (hm : msg.drop s = wire(x) ++ post) :
    ∃ t0, dns_message.TailRule.new .SvcParams = ok t0 ∧
    ∃ fin : core.result.Result dns_message.TailRule dns_message.Error, List.foldlM
        (fun (st : core.result.Result dns_message.TailRule dns_message.Error) (b : U8) =>
          match st with
          | .Ok t => do
            let (r, t') ← dns_message.TailRule.byte t b
            ok (match r with | .Ok _ => .Ok t' | .Err e => .Err e)
          | .Err e => ok (.Err e))
        (.Ok t0) x = ok fin ∧
      ((∃ t, fin = .Ok t ∧ dns_message.TailRule.finish t = ok (.Ok ())) ↔
        Dns.svcParams msg (s + x.length) s = true) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨fin, hfin, hacc⟩ := svc_from x x.length 0 ⟨none, 0#u8, 0#u16, 0#u16⟩ (by simp)
    (by omega) rfl
  rw [List.drop_zero, tstep_eq] at hfin
  refine ⟨fin, hfin, ?_⟩
  have hin := Dns.Wire.svcParams_in (msg := msg) (s := s) (x := wire(x)) ⟨post, hm⟩
    (wire(x)).length 0 (by simp) none
  simp only [List.length_map, Nat.add_zero] at hin
  rw [hin]
  change Accepts fin ↔ _
  rw [hacc]
  rfl

theorem whole_eq (b : Bool) :
    dns_message.whole b = ok (if b then .Ok () else .Err .Rdata) := by
  cases b <;> rfl

theorem bitmaps_whole_eq (bm : dns_message.Bitmaps) :
    dns_message.Bitmaps.whole bm =
      ok (if bm.head = 0#u8 then core.option.Option.is_some bm.previous else false) := by
  unfold dns_message.Bitmaps.whole
  split <;> rfl

theorem tailRule_new_eq (t : dns_message.Tail) :
    dns_message.TailRule.new t = match t with
      | .Fixed count => ok (.Fixed count)
      | .Rest => ok .Rest
      | .Bitmaps => ok (.Bitmaps { previous := none, head := 0#u8, window := 0#u8, left := 0#u8 })
      | .SvcParams => ok (.SvcParams { previous := none, head := 0#u8, key := 0#u16, left := 0#u16 })
      | .Tsig => ok (.Tsig { part := .Head, «have» := 0#u8, left := 0#u16 })
      | .Nxt => ok (.Nxt { count := 0#u16, first := 0#u8, fourth := 0#u8, last := 0#u8 })
      | .Caa => ok (.Caa { head := 0#u8, left := 0#u8 }) := by
  cases t <;> rfl

theorem nxt_byte_eq (n : dns_message.Nxt) (byte : U8) :
    dns_message.Nxt.byte n byte = ok
      { count := core.num.U16.saturating_add n.count 1#u16
        first := if n.count = 0#u16 then byte else n.first
        fourth := if n.count = 3#u16 then byte else n.fourth
        last := byte } := by
  unfold dns_message.Nxt.byte
  by_cases h0 : n.count = 0#u16 <;> by_cases h3 : n.count = 3#u16 <;> simp [h0, h3, lift]

theorem nxt_whole_eq (n : dns_message.Nxt) :
    dns_message.Nxt.whole n = (do
      if n.count != 0#u16 then
        if n.first ≥ 128#u8 then ok true
        else if n.count ≥ 4#u16 then
          if n.count ≤ 16#u16 then
            if n.last != 0#u8 then
              let i ← n.fourth >>> 1#i32
              let i1 ← lift (i &&& 1#u8)
              ok (i1 = 1#u8)
            else ok false
          else ok false
        else ok false
      else ok false) := rfl

theorem ascii_alphanumeric_eq (byte : U8) :
    dns_message.ascii_alphanumeric byte =
      ok ((decide (48#u8 ≤ byte) && decide (byte ≤ 57#u8)) ||
          (decide (65#u8 ≤ byte) && decide (byte ≤ 90#u8)) ||
          (decide (97#u8 ≤ byte) && decide (byte ≤ 122#u8))) := by
  unfold dns_message.ascii_alphanumeric
  by_cases h1 : 48#u8 ≤ byte <;> by_cases h2 : byte ≤ 57#u8 <;>
    by_cases h3 : 65#u8 ≤ byte <;> by_cases h4 : byte ≤ 90#u8 <;>
    by_cases h5 : 97#u8 ≤ byte <;> by_cases h6 : byte ≤ 122#u8 <;>
    simp [h1, h2, h3, h4, h5, h6]

theorem caa_byte_eq (c : dns_message.Caa) (byte : U8) :
    dns_message.Caa.byte c byte =
      if c.head = 0#u8 then ok (core.result.Result.Ok (), { c with head := 1#u8 })
      else if c.head = 1#u8 then
        if byte = 0#u8 then ok (core.result.Result.Err dns_message.Error.Rdata, c)
        else ok (core.result.Result.Ok (), { head := 2#u8, left := byte })
      else if c.head = 2#u8 then (do
        let b ← dns_message.ascii_alphanumeric byte
        if b then
          let i := core.num.U8.saturating_sub c.left 1#u8
          if i = 0#u8 then ok (core.result.Result.Ok (), { head := 3#u8, left := i })
          else ok (core.result.Result.Ok (), { c with left := i })
        else ok (core.result.Result.Err dns_message.Error.Rdata, c))
      else ok (core.result.Result.Ok (), c) := by
  unfold dns_message.Caa.byte
  split
  · rename_i h; change c.head = 0#u8 at h; rw [ite_eq_left h]
  · rename_i h; change c.head = 1#u8 at h; rw [ite_eq_right (show ¬ c.head = 0#u8 by rw [h]; decide), ite_eq_left h]
  · rename_i h; change c.head = 2#u8 at h
    rw [ite_eq_right (show ¬ c.head = 0#u8 by rw [h]; decide),
        ite_eq_right (show ¬ c.head = 1#u8 by rw [h]; decide), ite_eq_left h]
    congr 1; funext b; cases b <;> simp [lift]
  · rename_i h0 h1 h2
    change c.head ≠ 0#u8 at h0; change c.head ≠ 1#u8 at h1; change c.head ≠ 2#u8 at h2
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]

theorem tsig_byte_eq (t : dns_message.Tsig) (byte : U8) :
    dns_message.Tsig.byte t byte = match t.part with
      | .Head => (do
        let i ← t.have + 1#u8
        if i = 9#u8 then
          let i2 ← (core.convert.num.FromU16U8.from byte) <<< 8#i32
          ok (.Ok (), { part := .Head, «have» := i, left := i2 })
        else if i = 10#u8 then
          let i2 := t.left ||| core.convert.num.FromU16U8.from byte
          if i2 = 0#u16 then ok (.Ok (), { part := .Trailer, «have» := 0#u8, left := i2 })
          else ok (.Ok (), { part := .Mac, «have» := 0#u8, left := i2 })
        else ok (.Ok (), { t with «have» := i }))
      | .Mac =>
        let i := core.num.U16.saturating_sub t.left 1#u16
        if i = 0#u16 then ok (.Ok (), { t with part := .Trailer, left := i })
        else ok (.Ok (), { t with left := i })
      | .Trailer => (do
        let i ← t.have + 1#u8
        if i = 5#u8 then
          let i2 ← (core.convert.num.FromU16U8.from byte) <<< 8#i32
          ok (.Ok (), { part := .Trailer, «have» := i, left := i2 })
        else if i = 6#u8 then
          let i2 := t.left ||| core.convert.num.FromU16U8.from byte
          if i2 = 0#u16 then ok (.Ok (), { part := .Done, «have» := 0#u8, left := i2 })
          else ok (.Ok (), { part := .Other, «have» := 0#u8, left := i2 })
        else ok (.Ok (), { t with «have» := i }))
      | .Other =>
        let i := core.num.U16.saturating_sub t.left 1#u16
        if i = 0#u16 then ok (.Ok (), { t with part := .Done, left := i })
        else ok (.Ok (), { t with left := i })
      | .Done => ok (.Err .Rdata, t) := by
  rcases t with ⟨part, hv, lf⟩
  cases part <;> unfold dns_message.Tsig.byte <;> simp [lift]

theorem tailRule_byte_eq (t : dns_message.TailRule) (byte : U8) :
    dns_message.TailRule.byte t byte = match t with
      | .Fixed left =>
        if left = 0#u8 then ok (.Err .Rdata, .Fixed left)
        else (do let left1 ← left - 1#u8; ok (.Ok (), .Fixed left1))
      | .Rest => ok (.Ok (), .Rest)
      | .Bitmaps bm => (do let (r, bm1) ← dns_message.Bitmaps.byte bm byte; ok (r, .Bitmaps bm1))
      | .SvcParams sp => (do let (r, sp1) ← dns_message.SvcParams.byte sp byte; ok (r, .SvcParams sp1))
      | .Tsig ts => (do let (r, ts1) ← dns_message.Tsig.byte ts byte; ok (r, .Tsig ts1))
      | .Nxt nx => (do let nx1 ← dns_message.Nxt.byte nx byte; ok (.Ok (), .Nxt nx1))
      | .Caa c => (do let (r, c1) ← dns_message.Caa.byte c byte; ok (r, .Caa c1)) := by
  cases t <;> rfl

theorem tailRule_finish_eq (t : dns_message.TailRule) :
    dns_message.TailRule.finish t = match t with
      | .Fixed left => dns_message.whole (left = 0#u8)
      | .Rest => ok (.Ok ())
      | .Bitmaps bm => (do let b ← dns_message.Bitmaps.whole bm; dns_message.whole b)
      | .SvcParams sp => dns_message.whole (sp.head = 0#u8)
      | .Tsig ts => dns_message.whole (match ts.part with | .Done => true | _ => false)
      | .Nxt nx => (do let b ← dns_message.Nxt.whole nx; dns_message.whole b)
      | .Caa c => dns_message.whole (c.head = 3#u8) := by
  cases t with
  | Tsig ts =>
    rcases ts with ⟨part, _, _⟩
    cases part <;> (unfold dns_message.TailRule.finish; simp)
  | _ => rfl

theorem tailRule_run_length_eq (t : dns_message.TailRule) :
    dns_message.TailRule.run_length t = match t with
      | .Fixed count => ok (if count != 0#u8 then UScalar.cast .Usize count else 1#usize)
      | .Rest => ok core.num.Usize.MAX
      | .Bitmaps b => ok (if b.head = 2#u8 ∧ b.left != 0#u8 then UScalar.cast .Usize b.left else 1#usize)
      | .SvcParams sp => ok (if sp.head = 4#u8 ∧ sp.left != 0#u16 then UScalar.cast .Usize sp.left else 1#usize)
      | .Tsig ts => match ts.part with
        | .Mac => ok (if ts.left != 0#u16 then UScalar.cast .Usize ts.left else 1#usize)
        | .Other => ok (if ts.left != 0#u16 then UScalar.cast .Usize ts.left else 1#usize)
        | _ => ok 1#usize
      | .Nxt _ => ok 1#usize
      | .Caa c => ok (if c.head = 3#u8 then core.num.Usize.MAX else 1#usize) := by
  cases t with
  | Fixed count => unfold dns_message.TailRule.run_length; by_cases h : count != 0#u8 <;> simp [h]
  | Rest => rfl
  | Bitmaps b =>
    unfold dns_message.TailRule.run_length; dsimp only
    split
    · rename_i h; change b.head = 2#u8 at h; by_cases hl : b.left != 0#u8 <;> simp [h, hl]
    · rename_i h; change b.head ≠ 2#u8 at h; simp [h]
  | SvcParams sp =>
    unfold dns_message.TailRule.run_length; dsimp only
    split
    · rename_i h; change sp.head = 4#u8 at h; by_cases hl : sp.left != 0#u16 <;> simp [h, hl]
    · rename_i h; change sp.head ≠ 4#u8 at h; simp [h]
  | Tsig ts =>
    rcases ts with ⟨part, hv, lf⟩
    cases part with
    | Mac => unfold dns_message.TailRule.run_length; dsimp only; by_cases hl : lf != 0#u16 <;> simp [hl]
    | Other => unfold dns_message.TailRule.run_length; dsimp only; by_cases hl : lf != 0#u16 <;> simp [hl]
    | _ => rfl
  | Nxt _ => rfl
  | Caa c =>
    unfold dns_message.TailRule.run_length; dsimp only
    split
    · rename_i h; change c.head = 3#u8 at h; simp [h]
    · rename_i h; change c.head ≠ 3#u8 at h; simp [h]

theorem tailRule_skip_eq (t : dns_message.TailRule) (count : Usize) :
    dns_message.TailRule.skip t count = match t with
      | .Fixed left => ok (.Fixed (core.num.U8.saturating_sub left (UScalar.cast .U8 count)))
      | .Rest => ok .Rest
      | .Bitmaps b => ok (.Bitmaps { b with left := core.num.U8.saturating_sub b.left (UScalar.cast .U8 count) })
      | .SvcParams sp => ok (.SvcParams { sp with left := core.num.U16.saturating_sub sp.left (UScalar.cast .U16 count) })
      | .Tsig ts => ok (.Tsig { ts with left := core.num.U16.saturating_sub ts.left (UScalar.cast .U16 count) })
      | .Nxt nx => ok (.Nxt nx)
      | .Caa c => ok (.Caa c) := by
  cases t <;> unfold dns_message.TailRule.skip <;> simp [lift]

end DnsTail
